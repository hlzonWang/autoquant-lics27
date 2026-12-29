import Lean
import AutoQuant

open Lean

/-- Audits every kernel-checked constant across all 8 compiled `AutoQuant` modules,
    failing if any constant depends on `sorryAx` or any axiom outside the three standard
    Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
def auditAll : CoreM Unit := do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut modCount := 0
  let mut constCount := 0
  let mut sorryConsts : Array Name := #[]
  let mut extraAxioms : Array (Name × Name) := #[]
  let mut usedAxioms : NameSet := {}
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    if modName == `AutoQuant || (`AutoQuant).isPrefixOf modName then
      modCount := modCount + 1
      let modData := env.header.moduleData[idx]!
      for cname in modData.constNames do
        constCount := constCount + 1
        let axioms ← collectAxioms cname
        for ax in axioms do
          usedAxioms := usedAxioms.insert ax
          if ax == `sorryAx then
            sorryConsts := sorryConsts.push cname
          else if !allowed.contains ax then
            extraAxioms := extraAxioms.push (cname, ax)
  let axList := usedAxioms.toList.mergeSort (fun a b => a.toString < b.toString)
  IO.println s!"Audited modules : {modCount}"
  IO.println s!"Kernel constants: {constCount}"
  IO.println s!"Axioms used     : {axList}"
  IO.println s!"sorryAx hits    : {sorryConsts.size}"
  IO.println s!"Extra axioms    : {extraAxioms.size}"
  if sorryConsts.size > 0 || extraAxioms.size > 0 then
    throwError m!"AUDIT FAILED: sorryAx={sorryConsts}, extraAxioms={extraAxioms}"
  IO.println "AUDIT PASSED: zero sorryAx and strictly standard axioms."

#eval auditAll
