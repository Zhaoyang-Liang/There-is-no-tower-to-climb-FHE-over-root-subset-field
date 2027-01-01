import Artifact
import Lean.Util.CollectAxioms

/-! Check all local declarations and the complete list of indexed names. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut localNames : NameSet := {}
  let mut modules : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Artifact).isPrefixOf mod then
      modules := modules + 1
      for n in data.constNames do
        for ax in ← collectAxioms n do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "Unexpected axiom {ax} in {n}"
        localNames := localNames.insert n
  let mut count : Nat := 0
  for line in (← IO.FS.readFile "Declarations.txt").splitOn "\n" do
    if !line.isEmpty then
      unless localNames.contains line.toName do
        throwError "Declaration not found in the artifact: {line}"
      count := count + 1
  unless count == 1046 do throwError "Incomplete declaration list"
  logInfo m!"Checked {modules} modules and {count} indexed names."
