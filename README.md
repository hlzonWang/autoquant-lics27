# AutoQuant: Mechanized Lean 4 Semantic Core & Verification Suite

Companion artifact for the paper:

> **The Exact Complexity of Generalized Quantifiers in Word-, Tree-, and $\omega$-Automatic Structures**  
> Honglin Wang and Weiqiang Wang (University of Chinese Academy of Sciences)

## Overview

This repository contains two zero-dependency verification components:

1. **`lean/` — Zero-Mathlib Lean 4.37.1 Semantic Core (`AutoQuant`)**  
   16,577 LOC, 557 user declarations, 3,419 kernel-checked constants, **zero `sorry`**, **zero compiler warnings**, and solely the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
2. **`verify/` — Pure-Python Adversarial Verification Suite**  
   84,749 passing checks across 796 finite-state, tree, $\omega$-word, counter, and Minsky-reduction instances using only the Python 3 standard library.

### Mechanized Scope vs. Paper Proofs

As stated in Section 6 and Appendix C of the paper:

- **Mechanized in Lean 4**: full-formula semantic compilation (self-contained on finite words and finite trees; parameterized by an explicit `NBAComplementer` hypothesis on $\omega$-words in `FullFormula.lean`), word/tree quantifier elimination, the one-shot Chain-of-Spines collapse (`OmegaChain.lean`, independent of `NBAComplementer`), non-injective word normalization (`ReductionsAndNonInj.lean`), the $9$- and $12$-state $\omega$-Ramsey gadgets (`OmegaRamseyUndec.lean`, independent of `NBAComplementer`), and the dual-carry Stockmeyer, $S^{\mathfrak{c}}$ padding, and Minsky single-step cores.
- **Proved on paper**: asymptotic complexity bounds, BGLZ oracle reductions, and full ATM / BPT16 global encodings (Sections 3–5 and Appendices A–B).

## Repository Layout

| Path | Paper Coverage | Key Declarations | LOC |
|---|---|---|---|
| `lean/AutoQuant/Combinatorics.lean` | Ramsey, Cantor compactness, $\sim_e$ | `ramsey2`, `seq_compact`, `exists_not_eventuallyEq_list` | 686 |
| `lean/AutoQuant/WordRamsey.lean` | Lemmas 10, 11 | `existsRam_and_right`, `prefixRamseyNFA_iff` | 648 |
| `lean/AutoQuant/TreeQuantifiers.lean` | Lemmas 15, 16 | `treeExistsNFTA_iff`, `treeInfNFTA_iff`, `treeRamNFTA_iff` | 2,360 |
| `lean/AutoQuant/OmegaChain.lean` | Lemma 20, Theorem 21, Corollary 22 | `coarsening_stability`, `chain_collapse_iff`, `chainNBA_accepts_iff` | 3,847 |
| `lean/AutoQuant/OmegaRamseyUndec.lean` | Lemmas 25, 26 | `limNBA_accepts_iff`, `not_omegaRegular_limInf`, `exists_existsRam_selLim_iff_unbounded` | 2,859 |
| `lean/AutoQuant/FullFormula.lean` | Full $\mathrm{FO}[\mathcal{Q}]$, Thms. 1–7 (def./$\mathrm{MOD}$) | `toBlockPrenex_sound`, `translateAltInfToMod_equiv`, `word_`/`tree_`/`omega_fullFormula_compile` | 4,333 |
| `lean/AutoQuant/ReductionsAndNonInj.lean` | Cor. 13; Lem. 18, Thms. 3, 8 (cores) | `nonMinNFA_accepts_conv`, `noninj_word_lrep_eval_iff`, `stockmeyer_modSucc_iff`, `pad_irreflRamsey_iff`, `minsky_step_iff` | 1,836 |
| `lean/AutoQuant.lean` | Root library import | Imports all 7 modules above | 8 |
| `lean/audit_axioms.lean` | Standalone kernel axiom auditor | Checks all 3,419 constants for `sorryAx` and non-standard axioms | — |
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
- 8 audited `AutoQuant` modules, 3,419 kernel constants
- `sorryAx` count: `0`
- Axioms used: strictly a subset of `{propext, Classical.choice, Quot.sound}`

### 2. Run the Python Adversarial Verification Suite

Requires Python 3.8+ (standard library only, no `pip install` needed):

```bash
python3 verify/run_all.py
```

Expected output: `84749 checks in passing suites, 0 failed suites` across Suites 1–5.

## License

MIT License — see [LICENSE](LICENSE).
