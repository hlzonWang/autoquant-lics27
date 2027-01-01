import Lean
import AutoQuant

open Lean

/-- Audits every kernel-checked constant across all 11 compiled `AutoQuant` modules,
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

-- Explicit axiom verification on the flagship theorems of the three newly mechanized modules
#print axioms AutoQuant.combNBTA_sound
#print axioms AutoQuant.combNBTA_complete_of_comb
#print axioms AutoQuant.combNBTA_complete_of_clique
#print axioms AutoQuant.combNBTA_exists_iff_clique
#print axioms AutoQuant.rawCombNBTA_exists_iff_clique
#print axioms AutoQuant.combStateList_nodup
#print axioms AutoQuant.combHashTransList_nodup
#print axioms AutoQuant.combNodeTransList_nodup
#print axioms AutoQuant.combNodeTransList_complete
#print axioms AutoQuant.combNodeTransList_sound
#print axioms AutoQuant.combTransMatches_unique
#print axioms AutoQuant.chainState_card_le
#print axioms AutoQuant.ternary_counterexample_accepted
#print axioms AutoQuant.ternaryDTA_has_ramsey
#print axioms AutoQuant.lemma18_stockmeyer_local
#print axioms AutoQuant.initDFARun_accepts_iff
#print axioms AutoQuant.lemma27_global_soundness
#print axioms AutoQuant.theorem3_succinct_bglz_iff
#print axioms AutoQuant.theorem3_pure_ramsey_pad_iff
#print axioms AutoQuant.bpt_lemma_3_1
#print axioms AutoQuant.view2_exact
#print axioms AutoQuant.almostConstView_iff
#print axioms AutoQuant.phiUndec_inSigma8
#print axioms AutoQuant.phiUndecPure_inSigma8
#print axioms AutoQuant.prop28_minsky_iff_phiUndec
#print axioms AutoQuant.prop28_pure_ramsey_iff
#print axioms AutoQuant.view4StateList_length
#print axioms AutoQuant.view4Aut_unique_and_exact
#print axioms AutoQuant.view5StateList_length
#print axioms AutoQuant.view5Aut_unique_and_exact
