import Lean.Replay

open Lean

/-- Recheck the imported project constants with the Lean kernel, starting
from the external dependencies alone. Keep proof terms between modules. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let targets := #[`AFEquality.paper_unconditional, `AFEquality.loritz_positive_actual,
    `AFEquality.proportional_areas_common_translation, `AFEquality.ball_point_zero_branch]
  let original ← importModules #[{module := `AFEquality.ProportionalAreas}] {}
  let modules := original.header.moduleNames.zip original.header.moduleData
  for target in targets do
    unless original.toKernelEnv.constants.contains target do
      throw (IO.userError s!"Missing in original import: {target}")
  let mut imports : Array Import := #[]
  for (name, data) in modules do
    if (`AFEquality).isPrefixOf name then
      for imp in data.imports do
        unless (`AFEquality).isPrefixOf imp.module || imports.any (fun i => i.module == imp.module) do
          imports := imports.push imp
  let mut checked ← importModules imports {}
  if checked.header.moduleNames.any (fun n => (`AFEquality).isPrefixOf n) then
    throw (IO.userError "Project declarations already present in the dependency environment")
  let mut moduleCount := 0
  let mut theoremCount := 0
  for (name, data) in modules do
    if (`AFEquality).isPrefixOf name then
      moduleCount := moduleCount+1
      let mut batch : Std.HashMap Name ConstantInfo := {}
      for decl in data.constants do
        if let some prior := checked.toKernelEnv.constants.find? decl.name then
          unless prior.type == decl.type && prior.levelParams == decl.levelParams && prior.value? == decl.value? do
            throw (IO.userError s!"Overlapping imports differ at {decl.name}")
        else
          batch := batch.insert decl.name decl
          if decl matches .thmInfo .. then theoremCount := theoremCount+1
      let fresh := (Environment.ofKernelEnv checked.toKernelEnv).setMainModule name
      try
        checked ← Lean.Environment.replay batch fresh
      catch e => throw (IO.userError s!"{name}: {e}")
  for target in targets do
    let some ci := checked.toKernelEnv.constants.find? target
      | throw (IO.userError s!"Missing after replaying {moduleCount} modules, {theoremCount} theorems: {target}")
    unless (ci matches .thmInfo ..) do throw (IO.userError s!"Target is not a theorem: {target}")
  IO.println s!"Kernel replay passed: {moduleCount} project modules, {theoremCount} theorem declarations."
  for target in targets do IO.println s!"Checked: {target}"
