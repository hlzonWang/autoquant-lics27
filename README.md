# AutoQuant: Mechanized Lean 4 Core & Adversarial Verification Suite

Companion artifact for the paper:

> **The Exact Complexity of Generalized Quantifiers in Word-, Tree-, and $\omega$-Automatic Structures**  
> Honglin Wang and Weiqiang Wang (University of Chinese Academy of Sciences)

## Overview

This repository contains two zero-dependency verification components:

1. **`lean/` — Zero-Mathlib Lean 4.37.1 Formalization (`AutoQuant`)**  
   26,238 LOC across 11 compiled modules, 1,041 user declarations, 6,875 kernel-checked constants, **zero `sorry`**, **zero compiler warnings**, and solely the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **`verify/` — Pure-Python Adversarial Verification Suite**  
   84,749 passing checks across 796 finite-state, tree, $\omega$-word, counter, and Minsky-reduction instances using only the Python 3 standard library.

### Mechanized Scope vs. Paper Proofs

As stated in Section 6 and Appendix C of the paper:

- **Mechanized in Lean 4**:
  - Semantic definability (`FullFormula.lean`): word and open ($k \ge 1$) tree compilation for $\mathrm{FO}[\exists,\exists^\infty,\exists^{\mathrm{ram}}]$ (`NoUncMod`, with closed tree sentences reduced via fringe sets), $\omega$-word compilation for $\Sigma_n[\exists,\exists^\infty,\exists^{>\aleph_0}]$ parameterized by `NBAComplementer` and `HasTier`, and the alternating negated-$\exists^\infty$ chain (with quantifier-free matrix) to $\Sigma_1[\mathrm{MOD}]$ translation (`translateAltInfToMod_equiv`).
  - Word and tree quantifier elimination (`WordRamsey.lean`, `TreeQuantifiers.lean`), non-injective word normalization (`ReductionsAndNonInj.lean`), and the one-shot Chain-of-Spines collapse (`OmegaChain.lean`, independent of `NBAComplementer`).
  - Unbounded-rank $\mathrm{D{\uparrow}TA}$ comb-NBTA soundness for `CombGen` generators, explicit state/transition list cardinalities, completeness for layer-consistent `CombGen` generators, and ternary multi-child witness for Appendix A.5 / Lemma 16 (`UnboundedRankNBTA.lean`).
  - Semantic Theorem 3 ATM reduction over typed decorated trees (`TreeLowerBound.lean`): $9$-state bottom-up carry DTA, dual-carry Level-$k$ Stockmeyer trees (Lemma 18), $3$-cell neighborhood checker DTA, non-circular $5$-step global soundness (Lemma 27), ATM acceptance equivalence, and $S^\infty$-padding transfer to pure $\Sigma_n[\exists^{\mathrm{ram}}]$.
  - Relational Theorem 8 / Proposition 28 $\omega$-Ramsey non-regularity and fixed $\Sigma_8$ undecidability (`OmegaRamseyUndec.lean` + `OmegaUndecFull.lean`, both independent of `NBAComplementer`): $9$- and $12$-state Büchi gadgets (Lemmas 25–26), BPT16 Lemmas 2.1, 2.2, and 3.1 from scratch, explicit $3$-state View 2 automaton, all $9$ derived depth-$3$ views over sparse-$Z$ truncated blocks, fixed machine-independent $\Sigma_8[\exists,\exists^{\mathrm{ram}}]$ and pure $\Sigma_8[\exists^{\mathrm{ram}}]$ sentences, and bidirectional Minsky-machine halting equivalence over `minskyStruct M`.
- **Proved analytically on paper**: ranked/$\omega$-automatic presentation synthesis ($P_w$ and NBA tables for the nine views and Minsky predicates), comb extraction from arbitrary cliques (BGLZ Section 5), Büchi complementation, and all asymptotic Turing-machine time/space complexity bounds (Sections 3–5 and Appendices A–B).

## Repository Layout

| Path | Paper Coverage | Key Declarations | LOC |
|---|---|---|---|
| `lean/AutoQuant/Combinatorics.lean` | Ramsey, Cantor compactness, $\sim_e$ | `ramsey2`, `seq_compact`, `exists_not_eventuallyEq_list` | 686 |
| `lean/AutoQuant/WordRamsey.lean` | Lemmas 10, 11 | `existsRam_and_right`, `prefixRamseyNFA_iff` | 648 |
| `lean/AutoQuant/TreeQuantifiers.lean` | Lemmas 15, 16 | `treeExistsNFTA_iff`, `treeInfNFTA_iff`, `treeRamNFTA_iff` | 2,360 |
| `lean/AutoQuant/OmegaChain.lean` | Lemma 20, Theorem 21, Corollary 22 | `coarsening_stability`, `chain_collapse_iff`, `chainNBA_accepts_iff` | 3,897 |
| `lean/AutoQuant/OmegaRamseyUndec.lean` | Lemmas 25, 26 | `limNBA_accepts_iff`, `not_omegaRegular_limInf`, `exists_existsRam_selLim_iff_unbounded` | 2,859 |
| `lean/AutoQuant/FullFormula.lean` | $\mathrm{FO}[\exists,\exists^\infty,\exists^{\mathrm{ram}}]$ / $\Sigma_n[\exists,\exists^\infty,\exists^{>\aleph_0}]$ def., $\mathrm{MOD}$ chain | `toBlockPrenex_sound`, `translateAltInfToMod_equiv`, `word_`/`tree_`/`omega_fullFormula_compile` | 4,333 |
| `lean/AutoQuant/ReductionsAndNonInj.lean` | Cor. 13; Lem. 18, Thms. 3, 8 (cores) | `nonMinNFA_accepts_conv`, `noninj_word_lrep_eval_iff`, `stockmeyer_modSucc_iff`, `pad_irreflRamsey_iff`, `minsky_step_iff` | 1,836 |
| `lean/AutoQuant/UnboundedRankNBTA.lean` | App. A.5, Lemma 16 (unbounded rank) | `combStateList_length`, `combNBTA_sound`, `combNBTA_complete_of_comb`, `ternary_counterexample_accepted`, `ternaryDTA_has_ramsey` | 1,172 |
| `lean/AutoQuant/TreeLowerBound.lean` | Thm. 3, Lemmas 18 & 27, App. A.1–A.4 | `carryOutAccepts_iff`, `lemma18_stockmeyer_local`, `lemma27_global_soundness`, `theorem3_succinct_bglz_iff`, `theorem3_pure_ramsey_pad_iff` | 2,650 |
| `lean/AutoQuant/OmegaUndecFull.lean` | Thm. 8(2), Prop. 28, BPT16, App. B | `bpt_lemma_3_1`, `view2_exact`, `almostConstView_iff`, `phiUndec_inSigma8`, `prop28_minsky_iff_phiUndec`, `prop28_pure_ramsey_iff` | 5,786 |
| `lean/AutoQuant.lean` | Root library import | Imports all 10 submodules above | 11 |
| `lean/audit_axioms.lean` | Standalone kernel axiom auditor | Checks all 6,875 constants for `sorryAx` and non-standard axioms | — |
| `verify/run_all.py` | Adversarial test driver (Suites 1–5) | Runs all 84,749 checks across 796 instances | — |

## Reproduction

### 1. Build and Axiom-Audit the Lean 4 Library

Requires [elan](https://github.com/leanprover/elan) (`leanprover/lean4:v4.37.1` is pinned in `lean/lean-toolchain`; no Mathlib download is needed):

```bash
cd lean
lake build
lake env lean audit_axioms.lean
```

Expected output of `audit_axioms.lean`:
- 11 audited `AutoQuant` modules, 6,875 kernel constants
- `sorryAx` count: `0`
- No axioms outside `{propext, Classical.choice, Quot.sound}`

### 2. Run the Python Adversarial Verification Suite

Requires Python 3.8+ (standard library only, no `pip install` needed):

```bash
python3 verify/run_all.py
```

Expected output: `84749 checks in passing suites, 0 failed suites` across Suites 1–5.

## License

MIT License — see [LICENSE](LICENSE).
