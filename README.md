# AutoQuant: Mechanized Lean 4 Core & Adversarial Verification Suite

Companion artifact for the paper:

> **The Exact Complexity of Generalized Quantifiers in Word-, Tree-, and $\omega$-Automatic Structures**  
> Honglin Wang and Weiqiang Wang (University of Chinese Academy of Sciences)

## Overview

This repository contains two zero-dependency verification components:

1. **`lean/` — Zero-Mathlib Lean 4.37.1 Formalization (`AutoQuant`)**  
   30,633 LOC across 11 compiled modules, 1,184 user declarations, 7,917 kernel-checked constants, **zero `sorry`**, **zero compiler warnings**, and solely the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **`verify/` — Pure-Python Adversarial Verification Suite**  
   89,894 passing checks across 819 finite-state, tree, $\omega$-word, Stockmeyer/ATM, lookahead-view, and Minsky-reduction instances using only the Python 3 standard library.

### Mechanized Scope vs. Paper Proofs

As stated in Section 6 and Appendix C of the paper:

- **Mechanized in Lean 4**:
  - Exact finite cardinalities (`Combinatorics.lean`): `FinType` enforces `nodup : elems.Nodup`, so `(FinType.elems).length` equals the exact set cardinality $|Q|$ across all state-count theorems.
  - Semantic definability (`FullFormula.lean`): word and tree compilation (with non-vacuous inductive fringe-automaton certificate `TreeClosedCert` for closed $k = 0$ sentences and `SyncNFTA` for open $k \ge 1$ via `TreeFormulaSpec`) for $\mathrm{FO}[\exists,\exists^\infty,\exists^{\mathrm{ram}}]$ (`NoUncMod`), exact `ExistsMod` bounds ($r < q \wedge 2 \le q$), $\omega$-word compilation for $\Sigma_n[\exists,\exists^\infty,\exists^{>\aleph_0}]$ parameterized by `NBAComplementer` and `HasTier`, and the alternating negated-$\exists^\infty$ chain (with quantifier-free matrix) to $\Sigma_1[\mathrm{MOD}]$ translation (`translateAltInfToMod_equiv`).
  - Word and tree quantifier elimination (`WordRamsey.lean`, `TreeQuantifiers.lean`), non-injective word normalization (`ReductionsAndNonInj.lean`), and the one-shot Chain-of-Spines collapse (`OmegaChain.lean`, independent of `NBAComplementer`, including the exact state-count upper bound `chainState_card_le`).
  - Full unbounded-rank $\mathrm{D{\uparrow}TA}$ comb-NBTA equivalence (`UnboundedRankNBTA.lean`, Appendix A.5 / Lemma 16): explicit duplicate-free polynomial state and `#`-transition lists plus candidate $4$-tuple transition superset (`combStateList_length`, `combStateList_nodup`, `combHashTransList_nodup`, `combNodeTransList_length`, `combNodeTransList_nodup`, `combNodeTransList_complete`, `combNodeTransList_sound`, `combTransMatches_unique`) independent of $r_{\max}$, soundness and completeness both on structured comb generators (`combNBTA_exists_iff_clique`) and directly on raw infinite $\Omega$-trees in $B \cap \mathrm{Enc}_\Gamma$ (`rawCombNBTA_exists_iff_clique`), unconditional clique-to-comb extraction from arbitrary infinite cliques over arbitrary finite ranked alphabets (`combNBTA_complete_of_clique`), and ternary multi-child witness (`ternary_counterexample_accepted`).
  - Semantic Theorem 3 ATM reduction over typed decorated trees (`TreeLowerBound.lean`): $9$-state bottom-up carry DTA, dual-carry Level-$k$ Stockmeyer trees (Lemma 18), $(m+1)$-state bottom-up reverse initial-configuration DFA (`initDFARun_accepts_iff`, Appendix A.2) wired directly into `SubNoBug` with explicit `w.length = m` and `blank`-disjointness hypotheses, $3$-cell neighborhood checker DTA (Appendix A.3) with strictly local Clause (ii)/(iii) counter propagation across root and parent-to-child configuration edges, non-circular $5$-step global soundness (Lemma 27), ATM acceptance equivalence, and two-sorted $S^\infty$-padding transfer of the outer $\exists z$ (`theorem3_pure_ramsey_pad_iff`; single-sorted arbitrary-alternation $S^\infty/S^{\mathfrak{c}}$ padding over `Formula` ASTs is mechanized separately as `pad_irreflRamsey_iff` in `ReductionsAndNonInj.lean`).
  - Relational Theorem 8 / Proposition 28 $\omega$-Ramsey non-regularity and fixed $\Sigma_8$ undecidability (`OmegaRamseyUndec.lean` + `OmegaUndecFull.lean`, both independent of `NBAComplementer`): $9$- and $12$-state Büchi gadgets (Lemmas 25–26), BPT16 Lemmas 2.1, 2.2, and 3.1 from scratch, exact Appendix B.2 definitions of `ViewSubRel` and `selLimViewRel`, explicit $3$-state View 2 tracker (`view2_exact`), unambiguous $9$-state View $4_b$ lookahead (`view4Aut_unique_and_exact`) and $5$-state View $5\mathrm{a}_b/5\mathrm{b}_b$ lookahead (`view5Aut_unique_and_exact`), all $9$ derived depth-$3$ views over sparse-$Z$ truncated blocks, fixed machine-independent $\Sigma_8[\exists,\exists^{\mathrm{ram}}]$ and pure $\Sigma_8[\exists^{\mathrm{ram}}]$ sentences, and bidirectional Minsky-machine halting equivalence over `minskyStruct M`.
- **Proved analytically on paper**: ranked/$\omega$-automatic presentation synthesis ($P_w$ and remaining regular-guard/Minsky NBA tables), Büchi complementation, and all asymptotic Turing-machine time/space complexity bounds (Sections 3–5 and Appendices A–B).

## Repository Layout

| Path | Paper Coverage | Key Declarations | LOC |
|---|---|---|---|
| `lean/AutoQuant/Combinatorics.lean` | Ramsey, Cantor compactness, $\sim_e$, `FinType.nodup` | `ramsey2`, `seq_compact`, `exists_not_eventuallyEq_list` | 808 |
| `lean/AutoQuant/WordRamsey.lean` | Lemmas 10, 11 | `existsRam_and_right`, `prefixRamseyNFA_iff` | 648 |
| `lean/AutoQuant/TreeQuantifiers.lean` | Lemmas 15, 16 | `treeExistsNFTA_iff`, `treeInfNFTA_iff`, `treeRamNFTA_iff` | 2,395 |
| `lean/AutoQuant/OmegaChain.lean` | Lemma 20, Theorem 21, Corollary 22 | `coarsening_stability`, `chain_collapse_iff`, `chainNBA_accepts_iff`, `chainState_card_le` | 4,015 |
| `lean/AutoQuant/OmegaRamseyUndec.lean` | Lemmas 25, 26 | `limNBA_accepts_iff`, `not_omegaRegular_limInf`, `exists_existsRam_selLim_iff_unbounded` | 2,859 |
| `lean/AutoQuant/FullFormula.lean` | $\mathrm{FO}[\exists,\exists^\infty,\exists^{\mathrm{ram}}]$ / $\Sigma_n[\exists,\exists^\infty,\exists^{>\aleph_0}]$ def., $\mathrm{MOD}$ chain | `toBlockPrenex_sound`, `translateAltInfToMod_equiv`, `TreeClosedCert`, `word_`/`tree_`/`omega_fullFormula_compile` | 4,379 |
| `lean/AutoQuant/ReductionsAndNonInj.lean` | Cor. 13; Lem. 18, Thms. 3, 8 (cores) | `nonMinNFA_accepts_conv`, `noninj_word_lrep_eval_iff`, `stockmeyer_modSucc_iff`, `pad_irreflRamsey_iff`, `minsky_step_iff` | 1,837 |
| `lean/AutoQuant/UnboundedRankNBTA.lean` | App. A.5, Lemma 16 (unbounded rank) | `combNodeTransList_complete`, `combNodeTransList_nodup`, `combNBTA_sound`, `combNBTA_exists_iff_clique`, `rawCombNBTA_exists_iff_clique`, `ternary_counterexample_accepted` | 3,555 |
| `lean/AutoQuant/TreeLowerBound.lean` | Thm. 3, Lemmas 18 & 27, App. A.1–A.4 | `carryOutAccepts_iff`, `initDFARun_accepts_iff`, `lemma18_stockmeyer_local`, `lemma27_global_soundness`, `theorem3_succinct_bglz_iff`, `theorem3_pure_ramsey_pad_iff` | 3,008 |
| `lean/AutoQuant/OmegaUndecFull.lean` | Thm. 8(2), Prop. 28, BPT16, App. B | `bpt_lemma_3_1`, `view2_exact`, `view4Aut_unique_and_exact`, `view5Aut_unique_and_exact`, `almostConstView_iff`, `phiUndec_inSigma8`, `prop28_minsky_iff_phiUndec`, `prop28_pure_ramsey_iff` | 7,118 |
| `lean/AutoQuant.lean` | Root library import | Imports all 10 submodules above | 11 |
| `lean/audit_axioms.lean` | Standalone kernel axiom auditor | Checks all 7,917 constants for `sorryAx` and non-standard axioms | — |
| `verify/run_all.py` | Adversarial test driver (Suites 1–5) | Runs all 89,894 checks across 819 instances | — |

## Reproduction

### 1. Build and Axiom-Audit the Lean 4 Library

Requires [elan](https://github.com/leanprover/elan) (`leanprover/lean4:v4.37.1` is pinned in `lean/lean-toolchain`; no Mathlib download is needed):

```bash
cd lean
lake build
lake env lean audit_axioms.lean
```

Expected output of `audit_axioms.lean`:
- 11 audited `AutoQuant` modules, 7,917 kernel constants
- `sorryAx` count: `0`
- No axioms outside `{propext, Classical.choice, Quot.sound}`

### 2. Run the Python Adversarial Verification Suite

Requires Python 3.8+ (standard library only, no `pip install` needed):

```bash
python3 verify/run_all.py
```

Expected output: `89894 checks in passing suites, 0 failed suites` across Suites 1–5 (819 instances: 342 word, 276 tree, 168 $\omega$-chain, 17 tree-gadget [incl. $M_S$, L1/L2 Stockmeyer dual-carry, reverse init-DFA, 3-cell ATM DTA], and 16 $\omega$-undec/non-inj [incl. $M_{\lim}/M_{\lim}^{\mathrm{sel}}$, $<_{\mathrm{llex}}/L_{\mathrm{rep}}$, 3/9/5-state views, $R_{\mathrm{chain}}$, and 6 distinct halting/non-halting Minsky machines]).

## License

MIT License — see [LICENSE](LICENSE).
