import AutoQuant.Combinatorics
import AutoQuant.WordRamsey
import AutoQuant.TreeQuantifiers
import AutoQuant.OmegaChain

/-!
# Part V: Full-Formula Semantics, Block-Prenex Normalization, `MOD` Reduction,
# and End-to-End Recursive Automata Compilation

Self-contained (zero-Mathlib, zero-`sorry`) Lean 4 formalization extending our
automata-theoretic elimination lemmas to **arbitrary full formulas** across the
entire quantifier-alternation hierarchy `Σ_n[Q]`:

1. **Full Logic `FO[∃, ∃∞, ∃^ram, ∃^{>ℵ_0}, MOD]`** (`Formula`, `Formula.eval`,
   variable reindexing `Formula.mapVars`, `eval_mapVars`) and exact hierarchy
   predicates `IsQF`, `InBoolComb`, `InSigma`, `InPi`.
2. **Full-Formula Block-Prenex Normalization (`toBlockPrenex_sound`)**:
   for every cardinality tier (finite / countably infinite / uncountable) and every
   `φ ∈ Σ_n[Q]` (`Q ⊆ {∃, ∃∞, ∃^ram, ∃^{>ℵ_0}}`), produces a semantically equivalent
   block-prenex formula `Q_1 ⋯ Q_ℓ : ψ` with `ψ ∈ BΣ_{n-1}[Q]` (`Σ_0` if `n = 1`).
3. **Alternating `¬∃∞` to `Σ_1[MOD]` Reduction (`not_existsInf_iff_mod2`,
   `translateAltInfToMod_equiv`)**: mechanizes the core logical equivalence driving
   non-elementarity of `Σ_1[MOD]` on trees and `ω`-words.
4. **End-to-End Full-Formula Compilation (Semantic Definability)**:
   - **Finite Words (`word_fullFormula_compile`)**:
     compiles EVERY formula `φ ∈ FO[∃, ∃∞, ∃^ram]` (arbitrary alternation depth)
     into an exact finite-state synchronous NFA, with `⋄`-stuttering on projected
     variable subsets, domain enforcement `M_U`, powerset complementation, and
     same-state-set quantifier eliminators (`wordExistsNFA`, `wordInfNFA`,
     `prefixRamseyNFA_iff`).
   - **Finite Trees (`tree_fullFormula_compile`)**:
     compiles EVERY formula `φ ∈ FO[∃, ∃∞, ∃^ram]` (arbitrary alternation depth)
     into an exact finite-state synchronous NFTA (or truth value for `k = 0`), with
     `none`-sentinel (`⊥`) lifting on padded subtrees, bottom-up powerset
     complementation, and `2|Q|` fringe eliminators (`treeExistsNFTA_iff`,
     `treeInfNFTA_iff`, `treeRamNFTA_iff`).
   - **Injective `ω`-Words (`omega_fullFormula_compile`)**:
     compiles EVERY formula `φ ∈ Σ_n[∃, ∃∞, ∃^{>ℵ_0}]` (parameterized explicitly by
     an abstract `NBAComplementer`, zero custom axioms) by converting each
     alternation level to block-prenex form via `toBlockPrenex_sound` and compiling
     the entire mixed quantifier block in one shot via `chainNBA_accepts_iff`.
-/

namespace AutoQuant
open Classical
noncomputable section

private theorem ite_pos {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)
private theorem ite_neg {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)
private theorem dite_pos {α : Sort u} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := dite_eq_left_of_eq_true (eq_true h)
private theorem dite_neg {α : Sort u} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    (if hc : c then a hc else b hc) = b h := dite_eq_right_of_eq_false (eq_false h)

/-! ## 1. Full Logic Syntax, Semantics, and Variable Reindexing -/

/-- A relational `τ`-structure over a non-empty universe `U`. -/
structure RelStruct (τ : Type u) (arity : τ → Nat) (U : Type v) where
  nonempty : Nonempty U
  interp : (R : τ) → (Fin (arity R) → U) → Prop

/-- Finite modulo-counting quantifier `∃^{(r, q)} x : P x` (with `0 ≤ r < q`, `q ≥ 2`):
    `{x ∈ U | P x}` is finite and has cardinality `≡ r (mod q)`. -/
def ExistsMod (U : Type v) (r q : Nat) (P : U → Prop) : Prop :=
  r < q ∧ 2 ≤ q ∧ ∃ L : List U, L.Nodup ∧ (∀ x : U, P x ↔ x ∈ L) ∧ L.length % q = r

/-- Full syntax of `FO[∃, ∃∞, ∃^ram, ∃^{>ℵ_0}, MOD]` indexed by free-variable count `k`.
    Bound variables are appended at the right (`snoc1` / `snoc2`), matching the track
    conventions of `WordRamsey.lean` and `TreeQuantifiers.lean`. -/
inductive Formula {τ : Type u} (arity : τ → Nat) : Nat → Type u where
  | bot : Formula arity k
  | eq (i j : Fin k) : Formula arity k
  | rel (R : τ) (args : Fin (arity R) → Fin k) : Formula arity k
  | or (φ ψ : Formula arity k) : Formula arity k
  | and (φ ψ : Formula arity k) : Formula arity k
  | neg (φ : Formula arity k) : Formula arity k
  | ex (φ : Formula arity (k + 1)) : Formula arity k
  | exInf (φ : Formula arity (k + 1)) : Formula arity k
  | exRam (φ : Formula arity (k + 2)) : Formula arity k
  | exUnc (φ : Formula arity (k + 1)) : Formula arity k
  | exMod (r q : Nat) (φ : Formula arity (k + 1)) : Formula arity k

/-- Tarskian satisfaction of `φ : Formula arity k` in structure `S` under assignment `env`. -/
def Formula.eval {τ : Type u} {arity : τ → Nat} {U : Type v}
    (S : RelStruct τ arity U) : {k : Nat} → Formula arity k → (Fin k → U) → Prop
  | _, .bot, _ => False
  | _, .eq i j, env => env i = env j
  | _, .rel R args, env => S.interp R (fun l => env (args l))
  | _, .or φ ψ, env => φ.eval S env ∨ ψ.eval S env
  | _, .and φ ψ, env => φ.eval S env ∧ ψ.eval S env
  | _, .neg φ, env => ¬ φ.eval S env
  | _, .ex φ, env => ∃ x : U, φ.eval S (snoc1 env x)
  | _, .exInf φ, env => ExistsInf U (fun x => φ.eval S (snoc1 env x))
  | _, .exRam φ, env => ExistsRam U (fun x y => φ.eval S (snoc2 env x y))
  | _, .exUnc φ, env => UncountablePred (fun x : U => φ.eval S (snoc1 env x))
  | _, .exMod r q φ, env => ExistsMod U r q (fun x => φ.eval S (snoc1 env x))

/-- Lift a variable renaming `f : Fin k → Fin k'` across 1 bound variable. -/
def liftVar1 {k k' : Nat} (f : Fin k → Fin k') : Fin (k + 1) → Fin (k' + 1) :=
  fun i => if h : i.val < k then ⟨(f ⟨i.val, h⟩).val, Nat.lt_succ_of_lt (f _).isLt⟩
           else ⟨k', Nat.lt_succ_self k'⟩

/-- Lift a variable renaming `f : Fin k → Fin k'` across 2 bound variables. -/
def liftVar2 {k k' : Nat} (f : Fin k → Fin k') : Fin (k + 2) → Fin (k' + 2) :=
  fun i =>
    if h1 : i.val < k then ⟨(f ⟨i.val, h1⟩).val, by have := (f ⟨i.val, h1⟩).isLt; omega⟩
    else if i.val = k then ⟨k', by omega⟩
    else ⟨k' + 1, by omega⟩

theorem snoc1_comp_liftVar1 {U : Type v} {k k' : Nat}
    (f : Fin k → Fin k') (env : Fin k' → U) (x : U) :
    (fun i => snoc1 env x (liftVar1 f i)) = snoc1 (fun i => env (f i)) x := by
  funext i
  dsimp only [liftVar1, snoc1]
  by_cases h : i.val < k
  · rw [dite_pos h, dite_pos h]
    have hlt : (f ⟨i.val, h⟩).val < k' := (f ⟨i.val, h⟩).isLt
    rw [dite_pos hlt]
  · rw [dite_neg h, dite_neg h, dite_neg (Nat.lt_irrefl k')]

theorem snoc2_comp_liftVar2 {U : Type v} {k k' : Nat}
    (f : Fin k → Fin k') (env : Fin k' → U) (x y : U) :
    (fun i => snoc2 env x y (liftVar2 f i)) = snoc2 (fun i => env (f i)) x y := by
  funext i
  dsimp only [liftVar2, snoc2]
  by_cases h1 : i.val < k
  · rw [dite_pos h1, dite_pos h1]
    have hlt : (f ⟨i.val, h1⟩).val < k' := (f ⟨i.val, h1⟩).isLt
    rw [dite_pos hlt]
  · rw [dite_neg h1, dite_neg h1]
    by_cases h2 : i.val = k
    · rw [ite_pos h2, ite_pos h2, dite_neg (Nat.lt_irrefl k'), ite_pos rfl]
    · rw [ite_neg h2, ite_neg h2]
      have hnk1 : ¬ (k' + 1 < k') := by omega
      have hne1 : k' + 1 ≠ k' := by omega
      rw [dite_neg hnk1, ite_neg hne1]

/-- Capture-avoiding variable renaming on `Formula`. -/
def Formula.mapVars {τ : Type u} {arity : τ → Nat} :
    {k k' : Nat} → (Fin k → Fin k') → Formula arity k → Formula arity k'
  | _, _, _, .bot => .bot
  | _, _, f, .eq i j => .eq (f i) (f j)
  | _, _, f, .rel R args => .rel R (fun l => f (args l))
  | _, _, f, .or φ ψ => .or (φ.mapVars f) (ψ.mapVars f)
  | _, _, f, .and φ ψ => .and (φ.mapVars f) (ψ.mapVars f)
  | _, _, f, .neg φ => .neg (φ.mapVars f)
  | _, _, f, .ex φ => .ex (φ.mapVars (liftVar1 f))
  | _, _, f, .exInf φ => .exInf (φ.mapVars (liftVar1 f))
  | _, _, f, .exRam φ => .exRam (φ.mapVars (liftVar2 f))
  | _, _, f, .exUnc φ => .exUnc (φ.mapVars (liftVar1 f))
  | _, _, f, .exMod r q φ => .exMod r q (φ.mapVars (liftVar1 f))

/-- Exact semantic substitution lemma for `Formula.mapVars`. -/
theorem Formula.eval_mapVars {τ : Type u} {arity : τ → Nat} {U : Type v}
    (S : RelStruct τ arity U) :
    ∀ {k k' : Nat} (f : Fin k → Fin k') (φ : Formula arity k) (env : Fin k' → U),
      (φ.mapVars f).eval S env ↔ φ.eval S (fun i => env (f i))
  | _, _, _, .bot, _ => Iff.rfl
  | _, _, _, .eq _ _, _ => Iff.rfl
  | _, _, _, .rel _ _, _ => Iff.rfl
  | _, _, f, .or φ ψ, env =>
    or_congr (Formula.eval_mapVars S f φ env) (Formula.eval_mapVars S f ψ env)
  | _, _, f, .and φ ψ, env =>
    and_congr (Formula.eval_mapVars S f φ env) (Formula.eval_mapVars S f ψ env)
  | _, _, f, .neg φ, env =>
    not_congr (Formula.eval_mapVars S f φ env)
  | _, _, f, .ex φ, env => by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      have h := (Formula.eval_mapVars S (liftVar1 f) φ (snoc1 env x)).mp hx
      rwa [snoc1_comp_liftVar1] at h
    · rintro ⟨x, hx⟩
      refine ⟨x, (Formula.eval_mapVars S (liftVar1 f) φ (snoc1 env x)).mpr ?_⟩
      rw [snoc1_comp_liftVar1]; exact hx
  | _, _, f, .exInf φ, env => by
    constructor
    · rintro ⟨u, hinj, hu⟩
      refine ⟨u, hinj, fun n => ?_⟩
      have h := (Formula.eval_mapVars S (liftVar1 f) φ (snoc1 env (u n))).mp (hu n)
      rwa [snoc1_comp_liftVar1] at h
    · rintro ⟨u, hinj, hu⟩
      refine ⟨u, hinj, fun n => (Formula.eval_mapVars S (liftVar1 f) φ (snoc1 env (u n))).mpr ?_⟩
      rw [snoc1_comp_liftVar1]; exact hu n
  | _, _, f, .exRam φ, env => by
    constructor
    · rintro ⟨u, hinj, hu⟩
      refine ⟨u, hinj, fun i j hij => ?_⟩
      have h := (Formula.eval_mapVars S (liftVar2 f) φ (snoc2 env (u i) (u j))).mp (hu i j hij)
      rwa [snoc2_comp_liftVar2] at h
    · rintro ⟨u, hinj, hu⟩
      refine ⟨u, hinj, fun i j hij =>
        (Formula.eval_mapVars S (liftVar2 f) φ (snoc2 env (u i) (u j))).mpr ?_⟩
      rw [snoc2_comp_liftVar2]; exact hu i j hij
  | _, _, f, .exUnc φ, env => by
    have hEq : (fun x : U => (φ.mapVars (liftVar1 f)).eval S (snoc1 env x)) =
        (fun x : U => φ.eval S (snoc1 (fun i => env (f i)) x)) := by
      funext x; apply propext
      rw [Formula.eval_mapVars S (liftVar1 f) φ (snoc1 env x), snoc1_comp_liftVar1]
    simp only [Formula.eval, Formula.mapVars, hEq]
  | _, _, f, .exMod r q φ, env => by
    have hEq : (fun x : U => (φ.mapVars (liftVar1 f)).eval S (snoc1 env x)) =
        (fun x : U => φ.eval S (snoc1 (fun i => env (f i)) x)) := by
      funext x; apply propext
      rw [Formula.eval_mapVars S (liftVar1 f) φ (snoc1 env x), snoc1_comp_liftVar1]
    simp only [Formula.eval, Formula.mapVars, hEq]

/-- Standard weakening embedding `Fin k → Fin (k + d)` (preserving indices `0 .. k-1`). -/
def wkLeft (k d : Nat) : Fin k → Fin (k + d) :=
  fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right k d)⟩

theorem snoc1_comp_wkLeft1 {U : Type v} {k : Nat} (env : Fin k → U) (x : U) :
    (fun i : Fin k => snoc1 env x (wkLeft k 1 i)) = env := by
  funext i; simp [snoc1, wkLeft, i.isLt]

theorem snoc2_comp_wkLeft2 {U : Type v} {k : Nat} (env : Fin k → U) (x y : U) :
    (fun i : Fin k => snoc2 env x y (wkLeft k 2 i)) = env := by
  funext i; simp [snoc2, wkLeft, i.isLt]

/-! ## 2. Exact Quantifier Alternation Hierarchy & Full Block-Prenex Normalization -/

/-- Allowed quantifier set `Q ⊆ {∃, ∃∞, ∃^ram, ∃^{>ℵ_0}, MOD}`. -/
structure QAllow where
  hasEx  : Bool := false
  hasInf : Bool := false
  hasRam : Bool := false
  hasUnc : Bool := false
  hasMod : Bool := false

/-- Quantifier-free formulas `Σ_0`. -/
inductive IsQF {τ : Type u} {arity : τ → Nat} : {k : Nat} → Formula arity k → Prop where
  | bot : IsQF .bot
  | eq (i j : Fin k) : IsQF (.eq i j)
  | rel (R : τ) (args : Fin (arity R) → Fin k) : IsQF (.rel R args)
  | or {φ ψ} : IsQF φ → IsQF ψ → IsQF (.or φ ψ)
  | and {φ ψ} : IsQF φ → IsQF ψ → IsQF (.and φ ψ)
  | neg {φ} : IsQF φ → IsQF (.neg φ)

/-- Finite Boolean combinations `B F` of a formula class `F`. -/
inductive InBoolComb {τ : Type u} {arity : τ → Nat}
    (F : {k : Nat} → Formula arity k → Prop) : {k : Nat} → Formula arity k → Prop where
  | base {φ} : F φ → InBoolComb F φ
  | bot : InBoolComb F .bot
  | or {φ ψ} : InBoolComb F φ → InBoolComb F ψ → InBoolComb F (.or φ ψ)
  | and {φ ψ} : InBoolComb F φ → InBoolComb F ψ → InBoolComb F (.and φ ψ)
  | neg {φ} : InBoolComb F φ → InBoolComb F (.neg φ)

/-- Closure of `F` under `∧`, `∨`, and allowed quantifiers in `Q`. -/
inductive SigmaStep {τ : Type u} {arity : τ → Nat} (Q : QAllow)
    (F : {k : Nat} → Formula arity k → Prop) : {k : Nat} → Formula arity k → Prop where
  | base {φ} : F φ → SigmaStep Q F φ
  | or {φ ψ} : SigmaStep Q F φ → SigmaStep Q F ψ → SigmaStep Q F (.or φ ψ)
  | and {φ ψ} : SigmaStep Q F φ → SigmaStep Q F ψ → SigmaStep Q F (.and φ ψ)
  | ex {φ} : Q.hasEx = true → SigmaStep Q F φ → SigmaStep Q F (.ex φ)
  | exInf {φ} : Q.hasInf = true → SigmaStep Q F φ → SigmaStep Q F (.exInf φ)
  | exRam {φ} : Q.hasRam = true → SigmaStep Q F φ → SigmaStep Q F (.exRam φ)
  | exUnc {φ} : Q.hasUnc = true → SigmaStep Q F φ → SigmaStep Q F (.exUnc φ)
  | exMod {r q φ} : Q.hasMod = true → r < q → 2 ≤ q → SigmaStep Q F φ → SigmaStep Q F (.exMod r q φ)

/-- Exact quantifier-alternation hierarchy `Σ_n[Q]` matching Section 2 verbatim. -/
def InSigma {τ : Type u} {arity : τ → Nat} :
    Nat → QAllow → {k : Nat} → Formula arity k → Prop
  | 0, _, _, φ => IsQF φ
  | n + 1, Q, _, φ => SigmaStep Q (InBoolComb (InSigma n Q)) φ

/-- `Π_n[Q] := {¬φ | φ ∈ Σ_n[Q]}`. -/
def InPi {τ : Type u} {arity : τ → Nat} (n : Nat) (Q : QAllow) {k : Nat}
    (φ : Formula arity k) : Prop :=
  ∃ ψ : Formula arity k, InSigma n Q ψ ∧ φ = .neg ψ

theorem isQF_mapVars {τ : Type u} {arity : τ → Nat} :
    ∀ {k k' : Nat} {f : Fin k → Fin k'} {φ : Formula arity k},
      IsQF φ → IsQF (φ.mapVars f)
  | _, _, _, _, .bot => .bot
  | _, _, _, _, .eq _ _ => .eq _ _
  | _, _, _, _, .rel _ _ => .rel _ _
  | _, _, _, _, .or h1 h2 => .or (isQF_mapVars h1) (isQF_mapVars h2)
  | _, _, _, _, .and h1 h2 => .and (isQF_mapVars h1) (isQF_mapVars h2)
  | _, _, _, _, .neg h => .neg (isQF_mapVars h)

theorem inBoolComb_mapVars {τ : Type u} {arity : τ → Nat}
    {F : {k : Nat} → Formula arity k → Prop}
    (hF : ∀ {k k'} (f : Fin k → Fin k') (φ : Formula arity k), F φ → F (φ.mapVars f)) :
    ∀ {k k' : Nat} (f : Fin k → Fin k') {φ : Formula arity k},
      InBoolComb F φ → InBoolComb F (φ.mapVars f)
  | _, _, f, _, .base h => .base (hF f _ h)
  | _, _, _, _, .bot => .bot
  | _, _, f, _, .or h1 h2 => .or (inBoolComb_mapVars hF f h1) (inBoolComb_mapVars hF f h2)
  | _, _, f, _, .and h1 h2 => .and (inBoolComb_mapVars hF f h1) (inBoolComb_mapVars hF f h2)
  | _, _, f, _, .neg h => .neg (inBoolComb_mapVars hF f h)

theorem sigmaStep_mapVars {τ : Type u} {arity : τ → Nat} {Q : QAllow}
    {F : {k : Nat} → Formula arity k → Prop}
    (hF : ∀ {k k'} (f : Fin k → Fin k') (φ : Formula arity k), F φ → F (φ.mapVars f)) :
    ∀ {k k' : Nat} (f : Fin k → Fin k') {φ : Formula arity k},
      SigmaStep Q F φ → SigmaStep Q F (φ.mapVars f)
  | _, _, f, _, .base h => .base (hF f _ h)
  | _, _, f, _, .or h1 h2 => .or (sigmaStep_mapVars hF f h1) (sigmaStep_mapVars hF f h2)
  | _, _, f, _, .and h1 h2 => .and (sigmaStep_mapVars hF f h1) (sigmaStep_mapVars hF f h2)
  | _, _, f, _, .ex hQ h => .ex hQ (sigmaStep_mapVars hF (liftVar1 f) h)
  | _, _, f, _, .exInf hQ h => .exInf hQ (sigmaStep_mapVars hF (liftVar1 f) h)
  | _, _, f, _, .exRam hQ h => .exRam hQ (sigmaStep_mapVars hF (liftVar2 f) h)
  | _, _, f, _, .exUnc hQ h => .exUnc hQ (sigmaStep_mapVars hF (liftVar1 f) h)
  | _, _, f, _, .exMod hQ hr hq h => .exMod hQ hr hq (sigmaStep_mapVars hF (liftVar1 f) h)

theorem inSigma_mapVars {τ : Type u} {arity : τ → Nat} :
    ∀ (n : Nat) (Q : QAllow) {k k' : Nat} (f : Fin k → Fin k') {φ : Formula arity k},
      InSigma n Q φ → InSigma n Q (φ.mapVars f)
  | 0, _, _, _, _, _, h => isQF_mapVars h
  | n + 1, Q, _, _, f, _, h =>
    sigmaStep_mapVars (inBoolComb_mapVars (fun g _ hg => inSigma_mapVars n Q g hg)) f h

/-- Universe cardinality tiers for Lemma `lem:prenex`. -/
inductive CardTier where
  | fin    -- finite non-empty
  | count  -- countably infinite
  | uncnt  -- uncountable
  deriving DecidableEq

/-- Semantic characterization of each cardinality tier. -/
def HasTier (U : Type v) : CardTier → Prop
  | .fin   => Nonempty U ∧ ∃ L : List U, ∀ x : U, x ∈ L
  | .count => InfiniteUniverse U ∧ CountablePred (fun _ : U => True)
  | .uncnt => UncountablePred (fun _ : U => True)

theorem hasTier_infinite_of_uncnt {U : Type v} (h : HasTier U .uncnt) :
    InfiniteUniverse U := by
  have hAvoid : ∀ L : List U, ∃ x : U, x ∉ L := by
    intro L
    apply Classical.byContradiction
    intro hall
    have hcov : ∀ x : U, x ∈ L := fun x =>
      Classical.byContradiction fun hne => hall ⟨x, hne⟩
    apply h
    refine ⟨fun n => L[n]?, fun x _ => ?_⟩
    rcases list_mem_get (hcov x) with ⟨idx, hidx⟩
    exact ⟨idx.val, by dsimp only; rw [List.getElem?_eq_getElem idx.isLt]; exact congrArg some hidx⟩
  let seq : Nat → List U := Nat.rec [] fun _ prev =>
    prev ++ [Classical.choose (hAvoid prev)]
  let f : Nat → U := fun n => Classical.choose (hAvoid (seq n))
  have hf_not_mem : ∀ n, f n ∉ seq n := fun n => Classical.choose_spec (hAvoid (seq n))
  have hmem_of_lt : ∀ i j, i < j → f i ∈ seq j := by
    intro i j hij
    induction j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ j ih =>
      simp only [seq, List.mem_append, List.mem_singleton]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
      · exact Or.inl (ih hlt)
      · exact Or.inr rfl
  refine ⟨f, fun i j hij => ?_⟩
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exfalso; have := hmem_of_lt i j hlt; rw [hij] at this; exact hf_not_mem j this
  · exact heq
  · exfalso; have := hmem_of_lt j i hgt; rw [← hij] at this; exact hf_not_mem i this

/-- Quantifier distribution for `∃^{>ℵ_0}` over `∧` and `∨`. -/
theorem existsUnc_and_right {U : Type v} (P : U → Prop) (β : Prop) :
    (UncountablePred P ∧ β) ↔ UncountablePred (fun x => P x ∧ β) := by
  constructor
  · rintro ⟨hP, hβ⟩ hcnt
    exact hP (countable_mono (fun x hx => ⟨hx, hβ⟩) hcnt)
  · intro h
    have hβ : β := Classical.byContradiction fun hnβ =>
      h ⟨fun _ => none, fun _ hx => absurd hx.2 hnβ⟩
    exact ⟨fun hcnt => h (countable_mono (fun x hx => hx.1) hcnt), hβ⟩

theorem existsUnc_or_right {U : Type v} (hU : HasTier U .uncnt) (P : U → Prop) (β : Prop) :
    (UncountablePred P ∨ β) ↔ UncountablePred (fun x => P x ∨ β) := by
  constructor
  · intro h hcnt
    rcases h with hP | hβ
    · exact hP (countable_mono (fun _ hx => Or.inl hx) hcnt)
    · exact hU (countable_mono (fun _ _ => Or.inr hβ) hcnt)
  · intro h
    by_cases hβ : β
    · exact Or.inr hβ
    · left
      intro hcnt
      exact h (countable_mono (fun x hx => hx.elim id (fun hb => absurd hb hβ)) hcnt)

theorem not_existsInf_of_fin {U : Type v} (hfin : HasTier U .fin) (P : U → Prop) :
    ¬ ExistsInf U P := by
  rcases hfin with ⟨_, L, hL⟩
  rintro ⟨u, hinj, _⟩
  rcases list_dup_of_lt_length L (fun i : Fin (L.length + 1) => u i.val)
    (Nat.lt_succ_self L.length) (fun i => hL (u i.val)) with ⟨i, j, hij, heq⟩
  have := hinj heq; omega

theorem not_existsRam_of_fin {U : Type v} (hfin : HasTier U .fin) (R : U → U → Prop) :
    ¬ ExistsRam U R := by
  rcases hfin with ⟨_, L, hL⟩
  rintro ⟨u, hinj, _⟩
  rcases list_dup_of_lt_length L (fun i : Fin (L.length + 1) => u i.val)
    (Nat.lt_succ_self L.length) (fun i => hL (u i.val)) with ⟨i, j, hij, heq⟩
  have := hinj heq; omega

theorem not_existsUnc_of_fin {U : Type v} (hfin : HasTier U .fin) (P : U → Prop) :
    ¬ UncountablePred P := by
  rcases hfin with ⟨_, L, hL⟩
  intro hunc
  apply hunc
  refine ⟨fun n => L[n]?, fun x _ => ?_⟩
  rcases list_mem_get (hL x) with ⟨idx, hidx⟩
  exact ⟨idx.val, by dsimp only; rw [List.getElem?_eq_getElem idx.isLt]; exact congrArg some hidx⟩

theorem not_existsUnc_of_count {U : Type v} (hcnt : HasTier U .count) (P : U → Prop) :
    ¬ UncountablePred P := by
  intro hunc
  exact hunc (countable_mono (fun _ _ => trivial) hcnt.2)

/-- Block-prenex generalized quantifier tokens (excluding `MOD`). -/
inductive GenQ where
  | ex    : GenQ
  | exInf : GenQ
  | exRam : GenQ
  | exUnc : GenQ
  deriving DecidableEq

/-- Number of variables bound by a single `GenQ` token. -/
def GenQ.arity : GenQ → Nat
  | .ex    => 1
  | .exInf => 1
  | .exRam => 2
  | .exUnc => 1

/-- Total variables bound by a quantifier prefix `qs`. -/
def prefixArity : List GenQ → Nat
  | [] => 0
  | q :: qs => q.arity + prefixArity qs

theorem prefixArity_append (qs1 qs2 : List GenQ) :
    prefixArity (qs1 ++ qs2) = prefixArity qs1 + prefixArity qs2 := by
  induction qs1 with
  | nil => simp [prefixArity]
  | cons q qs1 ih => simp [prefixArity, ih, Nat.add_assoc]

/-- Whether a `GenQ` is permitted by `QAllow` and non-vacuous for `CardTier`. -/
def GenQ.Allowed (Q : QAllow) (tier : CardTier) : GenQ → Prop
  | .ex    => Q.hasEx = true
  | .exInf => Q.hasInf = true ∧ (tier = .count ∨ tier = .uncnt)
  | .exRam => Q.hasRam = true ∧ (tier = .count ∨ tier = .uncnt)
  | .exUnc => Q.hasUnc = true ∧ tier = .uncnt

/-- Cast a `Formula arity n1` across `n1 = n2` via `mapVars`. -/
def castFormula {τ : Type u} {arity : τ → Nat} {n1 n2 : Nat} (h : n1 = n2)
    (φ : Formula arity n1) : Formula arity n2 :=
  φ.mapVars (fun i => ⟨i.val, h ▸ i.isLt⟩)

theorem eval_castFormula {τ : Type u} {arity : τ → Nat} {U : Type v}
    (S : RelStruct τ arity U) {n1 n2 : Nat} (h : n1 = n2)
    (φ : Formula arity n1) (env : Fin n2 → U) :
    (castFormula h φ).eval S env ↔ φ.eval S (fun i => env ⟨i.val, h ▸ i.isLt⟩) :=
  Formula.eval_mapVars S _ φ env

/-- Apply a prefix `qs` to a matrix formula `body` (outermost quantifier first). -/
def applyPrefix {τ : Type u} {arity : τ → Nat} :
    {k : Nat} → (qs : List GenQ) → Formula arity (k + prefixArity qs) → Formula arity k
  | _, [], body => body
  | k, .ex :: qs, body =>
    .ex (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega) body))
  | k, .exInf :: qs, body =>
    .exInf (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega) body))
  | k, .exRam :: qs, body =>
    .exRam (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega) body))
  | k, .exUnc :: qs, body =>
    .exUnc (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega) body))

/-- Reusable congruence lemma for `applyPrefix`. -/
theorem applyPrefix_congr {τ : Type u} {arity : τ → Nat} {U : Type v}
    (S : RelStruct τ arity U) :
    ∀ {k : Nat} (qs : List GenQ) (b1 b2 : Formula arity (k + prefixArity qs)),
      (∀ e : Fin (k + prefixArity qs) → U, b1.eval S e ↔ b2.eval S e) →
      ∀ env : Fin k → U, (applyPrefix qs b1).eval S env ↔ (applyPrefix qs b2).eval S env
  | _, [], _, _, h, env => h env
  | k, q :: qs, b1, b2, h, env => by
    have hstep : ∀ (d : Nat) (heq : k + prefixArity (q :: qs) = (k + d) + prefixArity qs)
        (e : Fin ((k + d) + prefixArity qs) → U),
        (castFormula heq b1).eval S e ↔ (castFormula heq b2).eval S e := fun d heq e => by
      rw [eval_castFormula, eval_castFormula]; exact h _
    cases q with
    | ex =>
      dsimp only [applyPrefix, Formula.eval]
      exact exists_congr fun x => applyPrefix_congr S qs _ _ (hstep 1 _) (snoc1 env x)
    | exInf =>
      dsimp only [applyPrefix, Formula.eval]
      constructor
      · rintro ⟨u, hinj, hu⟩
        exact ⟨u, hinj, fun i => (applyPrefix_congr S qs _ _ (hstep 1 _) (snoc1 env (u i))).mp (hu i)⟩
      · rintro ⟨u, hinj, hu⟩
        exact ⟨u, hinj, fun i => (applyPrefix_congr S qs _ _ (hstep 1 _) (snoc1 env (u i))).mpr (hu i)⟩
    | exRam =>
      dsimp only [applyPrefix, Formula.eval]
      constructor
      · rintro ⟨u, hinj, hu⟩
        exact ⟨u, hinj, fun i j hij =>
          (applyPrefix_congr S qs _ _ (hstep 2 _) (snoc2 env (u i) (u j))).mp (hu i j hij)⟩
      · rintro ⟨u, hinj, hu⟩
        exact ⟨u, hinj, fun i j hij =>
          (applyPrefix_congr S qs _ _ (hstep 2 _) (snoc2 env (u i) (u j))).mpr (hu i j hij)⟩
    | exUnc =>
      dsimp only [applyPrefix, Formula.eval]
      have hEq : (fun x => (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega) b1)).eval S (snoc1 env x)) =
          (fun x => (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega) b2)).eval S (snoc1 env x)) := by
        funext x; exact propext (applyPrefix_congr S qs _ _ (hstep 1 _) (snoc1 env x))
      simp only [hEq]

/-- Shift a variable map `g : Fin m1 → Fin m2` past `d` appended bound variables. -/
def shiftMap {m1 m2 : Nat} (g : Fin m1 → Fin m2) (d : Nat) : Fin (m1 + d) → Fin (m2 + d) :=
  fun i => if h : i.val < m1 then ⟨(g ⟨i.val, h⟩).val, by have := (g ⟨i.val, h⟩).isLt; omega⟩
           else ⟨i.val - m1 + m2, by omega⟩

/-- Reusable variable-renaming lemma for `applyPrefix`. -/
theorem existsInf_congr {U : Type v} {P Q : U → Prop} (h : ∀ x, P x ↔ Q x) :
    ExistsInf U P ↔ ExistsInf U Q :=
  ⟨fun ⟨u, hi, hp⟩ => ⟨u, hi, fun i => (h (u i)).mp (hp i)⟩,
   fun ⟨u, hi, hq⟩ => ⟨u, hi, fun i => (h (u i)).mpr (hq i)⟩⟩

theorem existsRam_congr {U : Type v} {P Q : U → U → Prop} (h : ∀ x y, P x y ↔ Q x y) :
    ExistsRam U P ↔ ExistsRam U Q :=
  ⟨fun ⟨u, hi, hp⟩ => ⟨u, hi, fun i j hij => (h (u i) (u j)).mp (hp i j hij)⟩,
   fun ⟨u, hi, hq⟩ => ⟨u, hi, fun i j hij => (h (u i) (u j)).mpr (hq i j hij)⟩⟩

theorem existsUnc_congr {U : Type v} {P Q : U → Prop} (h : ∀ x, P x ↔ Q x) :
    UncountablePred P ↔ UncountablePred Q := by
  have heq : P = Q := funext fun x => propext (h x)
  rw [heq]

theorem applyPrefix_shift {τ : Type u} {arity : τ → Nat} {U : Type v}
    (S : RelStruct τ arity U) :
    ∀ {m1 m2 : Nat} (qs : List GenQ) (g : Fin m1 → Fin m2)
      (b : Formula arity (m1 + prefixArity qs)) (e : Fin m2 → U),
      (applyPrefix qs (b.mapVars (shiftMap g (prefixArity qs)))).eval S e ↔
      (applyPrefix qs b).eval S (fun i => e (g i))
  | m1, m2, [], g, b, e => by
    dsimp only [applyPrefix]
    have hfun : (fun i : Fin (m1 + prefixArity []) => e (shiftMap g (prefixArity []) i)) =
        (fun i => e (g i)) := by
      funext i
      have hlt : i.val < m1 := by have := i.isLt; dsimp [prefixArity] at this; omega
      dsimp only [shiftMap]
      rw [dite_pos hlt]
      rfl
    exact (Formula.eval_mapVars S (shiftMap g (prefixArity [])) b e).trans (by rw [hfun]; exact Iff.rfl)
  | m1, m2, q :: qs, g, b, e => by
    have hshift1 : ∀ (heq1 : m1 + prefixArity (q :: qs) = (m1 + 1) + prefixArity qs)
        (heq2 : m2 + prefixArity (q :: qs) = (m2 + 1) + prefixArity qs)
        (e' : Fin ((m2 + 1) + prefixArity qs) → U),
        (castFormula heq2 (b.mapVars (shiftMap g (prefixArity (q :: qs))))).eval S e' ↔
        ((castFormula heq1 b).mapVars (shiftMap (liftVar1 g) (prefixArity qs))).eval S e' := by
      intro heq1 heq2 e'
      rw [eval_castFormula, Formula.eval_mapVars, Formula.eval_mapVars, eval_castFormula]
      have hfun : (fun i : Fin (m1 + prefixArity (q :: qs)) =>
          e' ⟨(shiftMap g (prefixArity (q :: qs)) i).val, heq2 ▸ (shiftMap g _ i).isLt⟩) =
          (fun i : Fin (m1 + prefixArity (q :: qs)) =>
          e' (shiftMap (liftVar1 g) (prefixArity qs) ⟨i.val, heq1 ▸ i.isLt⟩)) := by
        funext i; congr 1; apply Fin.ext
        dsimp only [shiftMap, liftVar1]
        by_cases h1 : i.val < m1
        · simp [h1, show i.val < m1 + 1 by omega]
        · by_cases h2 : i.val = m1
          · simp [h2]
          · simp [h1, show ¬ (i.val < m1 + 1) by omega]; omega
      rw [hfun]
    have hshift2 : ∀ (heq1 : m1 + prefixArity (q :: qs) = (m1 + 2) + prefixArity qs)
        (heq2 : m2 + prefixArity (q :: qs) = (m2 + 2) + prefixArity qs)
        (e' : Fin ((m2 + 2) + prefixArity qs) → U),
        (castFormula heq2 (b.mapVars (shiftMap g (prefixArity (q :: qs))))).eval S e' ↔
        ((castFormula heq1 b).mapVars (shiftMap (liftVar2 g) (prefixArity qs))).eval S e' := by
      intro heq1 heq2 e'
      rw [eval_castFormula, Formula.eval_mapVars, Formula.eval_mapVars, eval_castFormula]
      have hfun : (fun i : Fin (m1 + prefixArity (q :: qs)) =>
          e' ⟨(shiftMap g (prefixArity (q :: qs)) i).val, heq2 ▸ (shiftMap g _ i).isLt⟩) =
          (fun i : Fin (m1 + prefixArity (q :: qs)) =>
          e' (shiftMap (liftVar2 g) (prefixArity qs) ⟨i.val, heq1 ▸ i.isLt⟩)) := by
        funext i; congr 1; apply Fin.ext
        dsimp only [shiftMap, liftVar2]
        by_cases h1 : i.val < m1
        · simp [h1, show i.val < m1 + 2 by omega]
        · by_cases h2 : i.val = m1
          · simp [h2]
          · by_cases h3 : i.val = m1 + 1
            · simp [h1, h2, show i.val < m1 + 2 by omega]; omega
            · simp [h1, show ¬ (i.val < m1 + 2) by omega]; omega
      rw [hfun]
    cases q with
    | ex =>
      dsimp only [applyPrefix, Formula.eval]
      apply exists_congr; intro x
      rw [applyPrefix_congr S qs _ _ (hshift1 _ _), applyPrefix_shift S qs (liftVar1 g), snoc1_comp_liftVar1]
    | exInf =>
      dsimp only [applyPrefix, Formula.eval]
      apply existsInf_congr; intro x
      rw [applyPrefix_congr S qs _ _ (hshift1 _ _), applyPrefix_shift S qs (liftVar1 g), snoc1_comp_liftVar1]
    | exRam =>
      dsimp only [applyPrefix, Formula.eval]
      apply existsRam_congr; intro x y
      rw [applyPrefix_congr S qs _ _ (hshift2 _ _), applyPrefix_shift S qs (liftVar2 g), snoc2_comp_liftVar2]
    | exUnc =>
      dsimp only [applyPrefix, Formula.eval]
      apply existsUnc_congr; intro x
      rw [applyPrefix_congr S qs _ _ (hshift1 _ _), applyPrefix_shift S qs (liftVar1 g), snoc1_comp_liftVar1]

/-- Prefix concatenation equivalence for `applyPrefix`. -/
theorem applyPrefix_append_iff {τ : Type u} {arity : τ → Nat} {U : Type v}
    (S : RelStruct τ arity U) :
    ∀ {k : Nat} (qs1 qs2 : List GenQ) (body : Formula arity (k + prefixArity (qs1 ++ qs2)))
      (env : Fin k → U),
      (applyPrefix (qs1 ++ qs2) body).eval S env ↔
      (applyPrefix qs1 (applyPrefix qs2 (castFormula (by rw [prefixArity_append, Nat.add_assoc]) body))).eval S env
  | k, [], qs2, body, env => by
    dsimp only [List.nil_append, applyPrefix]
    refine applyPrefix_congr S qs2 body _ (fun e' => ?_) env
    exact (eval_castFormula S _ body e').symm
  | k, q :: qs1, qs2, body, env => by
    have hEq2 : ∀ (d : Nat)
        (hA : k + prefixArity (q :: (qs1 ++ qs2)) = (k + d) + prefixArity (qs1 ++ qs2))
        (hB : (k + d) + prefixArity (qs1 ++ qs2) = ((k + d) + prefixArity qs1) + prefixArity qs2)
        (hC : k + prefixArity (q :: (qs1 ++ qs2)) = (k + prefixArity (q :: qs1)) + prefixArity qs2)
        (hD : k + prefixArity (q :: qs1) = (k + d) + prefixArity qs1)
        (e1 : Fin ((k + d) + prefixArity qs1) → U),
        (applyPrefix qs2 (castFormula hB (castFormula hA body))).eval S e1 ↔
        (castFormula hD (applyPrefix qs2 (castFormula hC body))).eval S e1 := by
      intro d hA hB hC hD e1
      rw [eval_castFormula]
      let g : Fin (k + prefixArity (q :: qs1)) → Fin ((k + d) + prefixArity qs1) :=
        fun i => ⟨i.val, hD ▸ i.isLt⟩
      have hsh := (applyPrefix_shift S qs2 g (castFormula hC body) e1).symm
      rw [hsh]
      apply applyPrefix_congr S qs2
      intro e2
      rw [eval_castFormula, eval_castFormula, Formula.eval_mapVars, eval_castFormula]
      have hfun : (fun i : Fin (k + prefixArity (q :: (qs1 ++ qs2))) => e2 ⟨i.val, hB ▸ hA ▸ i.isLt⟩) =
          (fun i : Fin (k + prefixArity (q :: (qs1 ++ qs2))) =>
            e2 (shiftMap g (prefixArity qs2) ⟨i.val, hC ▸ i.isLt⟩)) := by
        funext i; congr 1; apply Fin.ext
        dsimp only [shiftMap, g]
        by_cases h1 : i.val < k + prefixArity (q :: qs1)
        · simp [h1]
        · simp [h1]; omega
      rw [hfun]
    cases q with
    | ex =>
      dsimp only [List.cons_append, applyPrefix, Formula.eval]
      apply exists_congr; intro x
      rw [applyPrefix_append_iff S qs1 qs2]
      exact applyPrefix_congr S qs1 _ _ (hEq2 1 _ _ _ _) (snoc1 env x)
    | exInf =>
      dsimp only [List.cons_append, applyPrefix, Formula.eval]
      apply existsInf_congr; intro x
      rw [applyPrefix_append_iff S qs1 qs2]
      exact applyPrefix_congr S qs1 _ _ (hEq2 1 _ _ _ _) (snoc1 env x)
    | exRam =>
      dsimp only [List.cons_append, applyPrefix, Formula.eval]
      apply existsRam_congr; intro x y
      rw [applyPrefix_append_iff S qs1 qs2]
      exact applyPrefix_congr S qs1 _ _ (hEq2 2 _ _ _ _) (snoc2 env x y)
    | exUnc =>
      dsimp only [List.cons_append, applyPrefix, Formula.eval]
      apply existsUnc_congr; intro x
      rw [applyPrefix_append_iff S qs1 qs2]
      exact applyPrefix_congr S qs1 _ _ (hEq2 1 _ _ _ _) (snoc1 env x)

/-- Pull a quantifier prefix out from the LEFT side of `∧`. -/
theorem applyPrefix_and_right {τ : Type u} {arity : τ → Nat} {U : Type v}
    (S : RelStruct τ arity U) {Q : QAllow} {tier : CardTier} (hTier : HasTier U tier) :
    ∀ {k : Nat} (qs : List GenQ), (∀ q ∈ qs, q.Allowed Q tier) →
      ∀ (α : Formula arity (k + prefixArity qs)) (β : Formula arity k) (env : Fin k → U),
        ((applyPrefix qs α).eval S env ∧ β.eval S env) ↔
        (applyPrefix qs (.and α (β.mapVars (wkLeft k (prefixArity qs))))).eval S env
  | _, [], _, α, β, env => by
    simp only [applyPrefix, prefixArity, Formula.eval, Formula.eval_mapVars]
    have : (fun i : Fin _ => env (wkLeft _ 0 i)) = env := by funext i; rfl
    rw [this]
  | k, q :: qs, hall, α, β, env => by
    have hqs : ∀ q' ∈ qs, q'.Allowed Q tier := fun q' h' => hall q' (List.mem_cons_of_mem q h')
    have hand_cast : ∀ (d : Nat) (h : k + prefixArity (q :: qs) = (k + d) + prefixArity qs)
        (e' : Fin ((k + d) + prefixArity qs) → U),
        (castFormula h (.and α (β.mapVars (wkLeft k (prefixArity (q :: qs)))))).eval S e' ↔
        (Formula.and (castFormula h α) ((β.mapVars (wkLeft k d)).mapVars (wkLeft (k + d) (prefixArity qs)))).eval S e' := by
      intro d h e'
      simp only [castFormula, Formula.mapVars, Formula.eval, Formula.eval_mapVars]
      rfl
    cases q with
    | ex =>
      dsimp only [applyPrefix, Formula.eval]
      have h1 : (∃ x, (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega) α)).eval S (snoc1 env x)) ∧ β.eval S env ↔
          ∃ x, (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega) α)).eval S (snoc1 env x) ∧ β.eval S env :=
        ⟨fun ⟨⟨x, hx⟩, hβ⟩ => ⟨x, hx, hβ⟩, fun ⟨x, hx, hβ⟩ => ⟨⟨x, hx⟩, hβ⟩⟩
      rw [h1]
      apply exists_congr; intro x
      have hβiff : β.eval S env ↔ (β.mapVars (wkLeft k 1)).eval S (snoc1 env x) := by
        rw [Formula.eval_mapVars, snoc1_comp_wkLeft1]
      rw [hβiff, applyPrefix_and_right S hTier qs hqs]
      exact (applyPrefix_congr S qs _ _ (hand_cast 1 _) (snoc1 env x)).symm
    | exInf =>
      dsimp only [applyPrefix, Formula.eval]
      rw [existsInf_and_right]
      have hpt : ∀ x, ((applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega) α)).eval S (snoc1 env x) ∧ β.eval S env) ↔
          (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega)
            (.and α (β.mapVars (wkLeft k (prefixArity (.exInf :: qs))))))).eval S (snoc1 env x) := fun x => by
        have hβiff : β.eval S env ↔ (β.mapVars (wkLeft k 1)).eval S (snoc1 env x) := by
          rw [Formula.eval_mapVars, snoc1_comp_wkLeft1]
        rw [hβiff, applyPrefix_and_right S hTier qs hqs]
        exact (applyPrefix_congr S qs _ _ (hand_cast 1 _) (snoc1 env x)).symm
      exact ⟨fun ⟨u, hi, hu⟩ => ⟨u, hi, fun i => (hpt (u i)).mp (hu i)⟩,
             fun ⟨u, hi, hu⟩ => ⟨u, hi, fun i => (hpt (u i)).mpr (hu i)⟩⟩
    | exRam =>
      dsimp only [applyPrefix, Formula.eval]
      rw [existsRam_and_right]
      have hpt : ∀ x y, ((applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega) α)).eval S (snoc2 env x y) ∧ β.eval S env) ↔
          (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega)
            (.and α (β.mapVars (wkLeft k (prefixArity (.exRam :: qs))))))).eval S (snoc2 env x y) := fun x y => by
        have hβiff : β.eval S env ↔ (β.mapVars (wkLeft k 2)).eval S (snoc2 env x y) := by
          rw [Formula.eval_mapVars, snoc2_comp_wkLeft2]
        rw [hβiff, applyPrefix_and_right S hTier qs hqs]
        exact (applyPrefix_congr S qs _ _ (hand_cast 2 _) (snoc2 env x y)).symm
      exact ⟨fun ⟨u, hi, hu⟩ => ⟨u, hi, fun i j hij => (hpt (u i) (u j)).mp (hu i j hij)⟩,
             fun ⟨u, hi, hu⟩ => ⟨u, hi, fun i j hij => (hpt (u i) (u j)).mpr (hu i j hij)⟩⟩
    | exUnc =>
      dsimp only [applyPrefix, Formula.eval]
      rw [existsUnc_and_right]
      have hEq : (fun x => (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega) α)).eval S (snoc1 env x) ∧ β.eval S env) =
          (fun x => (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega)
            (.and α (β.mapVars (wkLeft k (prefixArity (.exUnc :: qs))))))).eval S (snoc1 env x)) := by
        funext x; apply propext
        have hβiff : β.eval S env ↔ (β.mapVars (wkLeft k 1)).eval S (snoc1 env x) := by
          rw [Formula.eval_mapVars, snoc1_comp_wkLeft1]
        rw [hβiff, applyPrefix_and_right S hTier qs hqs]
        exact (applyPrefix_congr S qs _ _ (hand_cast 1 _) (snoc1 env x)).symm
      simp only [hEq]

/-- Pull a quantifier prefix out from the LEFT side of `∨`. -/
theorem applyPrefix_or_right {τ : Type u} {arity : τ → Nat} {U : Type v}
    (S : RelStruct τ arity U) {Q : QAllow} {tier : CardTier} (hTier : HasTier U tier) :
    ∀ {k : Nat} (qs : List GenQ), (∀ q ∈ qs, q.Allowed Q tier) →
      ∀ (α : Formula arity (k + prefixArity qs)) (β : Formula arity k) (env : Fin k → U),
        ((applyPrefix qs α).eval S env ∨ β.eval S env) ↔
        (applyPrefix qs (.or α (β.mapVars (wkLeft k (prefixArity qs))))).eval S env
  | _, [], _, α, β, env => by
    simp only [applyPrefix, prefixArity, Formula.eval, Formula.eval_mapVars]
    have : (fun i : Fin _ => env (wkLeft _ 0 i)) = env := by funext i; rfl
    rw [this]
  | k, q :: qs, hall, α, β, env => by
    have hq : q.Allowed Q tier := hall q List.mem_cons_self
    have hqs : ∀ q' ∈ qs, q'.Allowed Q tier := fun q' h' => hall q' (List.mem_cons_of_mem q h')
    have hor_cast : ∀ (d : Nat) (h : k + prefixArity (q :: qs) = (k + d) + prefixArity qs)
        (e' : Fin ((k + d) + prefixArity qs) → U),
        (castFormula h (.or α (β.mapVars (wkLeft k (prefixArity (q :: qs)))))).eval S e' ↔
        (Formula.or (castFormula h α) ((β.mapVars (wkLeft k d)).mapVars (wkLeft (k + d) (prefixArity qs)))).eval S e' := by
      intro d h e'
      simp only [castFormula, Formula.mapVars, Formula.eval, Formula.eval_mapVars]
      rfl
    cases q with
    | ex =>
      dsimp only [applyPrefix, Formula.eval]
      have hExOr : ∀ (P : U → Prop) (B : Prop), (∃ x, P x) ∨ B ↔ ∃ x, P x ∨ B := fun P B =>
        ⟨fun h => h.elim (fun ⟨x, hx⟩ => ⟨x, Or.inl hx⟩) (fun hB => let ⟨x0⟩ := S.nonempty; ⟨x0, Or.inr hB⟩),
         fun ⟨x, hx⟩ => hx.elim (fun h => Or.inl ⟨x, h⟩) Or.inr⟩
      rw [hExOr]
      apply exists_congr; intro x
      have hβiff : β.eval S env ↔ (β.mapVars (wkLeft k 1)).eval S (snoc1 env x) := by
        rw [Formula.eval_mapVars, snoc1_comp_wkLeft1]
      rw [hβiff, applyPrefix_or_right S hTier qs hqs]
      exact (applyPrefix_congr S qs _ _ (hor_cast 1 _) (snoc1 env x)).symm
    | exInf =>
      dsimp only [applyPrefix, Formula.eval]
      have hInfU : InfiniteUniverse U := by
        rcases hq.2 with rfl | rfl; exact hTier.1; exact hasTier_infinite_of_uncnt hTier
      rw [existsInf_or_right hInfU]
      have hpt : ∀ x, ((applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega) α)).eval S (snoc1 env x) ∨ β.eval S env) ↔
          (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega)
            (.or α (β.mapVars (wkLeft k (prefixArity (.exInf :: qs))))))).eval S (snoc1 env x) := fun x => by
        have hβiff : β.eval S env ↔ (β.mapVars (wkLeft k 1)).eval S (snoc1 env x) := by
          rw [Formula.eval_mapVars, snoc1_comp_wkLeft1]
        rw [hβiff, applyPrefix_or_right S hTier qs hqs]
        exact (applyPrefix_congr S qs _ _ (hor_cast 1 _) (snoc1 env x)).symm
      exact ⟨fun ⟨u, hi, hu⟩ => ⟨u, hi, fun i => (hpt (u i)).mp (hu i)⟩,
             fun ⟨u, hi, hu⟩ => ⟨u, hi, fun i => (hpt (u i)).mpr (hu i)⟩⟩
    | exRam =>
      dsimp only [applyPrefix, Formula.eval]
      have hInfU : InfiniteUniverse U := by
        rcases hq.2 with rfl | rfl; exact hTier.1; exact hasTier_infinite_of_uncnt hTier
      rw [existsRam_or_right hInfU]
      have hpt : ∀ x y, ((applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega) α)).eval S (snoc2 env x y) ∨ β.eval S env) ↔
          (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega)
            (.or α (β.mapVars (wkLeft k (prefixArity (.exRam :: qs))))))).eval S (snoc2 env x y) := fun x y => by
        have hβiff : β.eval S env ↔ (β.mapVars (wkLeft k 2)).eval S (snoc2 env x y) := by
          rw [Formula.eval_mapVars, snoc2_comp_wkLeft2]
        rw [hβiff, applyPrefix_or_right S hTier qs hqs]
        exact (applyPrefix_congr S qs _ _ (hor_cast 2 _) (snoc2 env x y)).symm
      exact ⟨fun ⟨u, hi, hu⟩ => ⟨u, hi, fun i j hij => (hpt (u i) (u j)).mp (hu i j hij)⟩,
             fun ⟨u, hi, hu⟩ => ⟨u, hi, fun i j hij => (hpt (u i) (u j)).mpr (hu i j hij)⟩⟩
    | exUnc =>
      dsimp only [applyPrefix, Formula.eval]
      have hUncU : HasTier U .uncnt := by rcases hq.2 with rfl; exact hTier
      rw [existsUnc_or_right hUncU]
      have hEq : (fun x => (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega) α)).eval S (snoc1 env x) ∨ β.eval S env) =
          (fun x => (applyPrefix qs (castFormula (by dsimp [prefixArity, GenQ.arity]; omega)
            (.or α (β.mapVars (wkLeft k (prefixArity (.exUnc :: qs))))))).eval S (snoc1 env x)) := by
        funext x; apply propext
        have hβiff : β.eval S env ↔ (β.mapVars (wkLeft k 1)).eval S (snoc1 env x) := by
          rw [Formula.eval_mapVars, snoc1_comp_wkLeft1]
        rw [hβiff, applyPrefix_or_right S hTier qs hqs]
        exact (applyPrefix_congr S qs _ _ (hor_cast 1 _) (snoc1 env x)).symm
      simp only [hEq]

theorem applyPrefix_and_left {τ : Type u} {arity : τ → Nat} {U : Type v}
    (S : RelStruct τ arity U) {Q : QAllow} {tier : CardTier} (hTier : HasTier U tier)
    {k : Nat} (qs : List GenQ) (hall : ∀ q ∈ qs, q.Allowed Q tier)
    (α : Formula arity k) (β : Formula arity (k + prefixArity qs)) (env : Fin k → U) :
    (α.eval S env ∧ (applyPrefix qs β).eval S env) ↔
    (applyPrefix qs (.and (α.mapVars (wkLeft k (prefixArity qs))) β)).eval S env := by
  rw [and_comm, applyPrefix_and_right S hTier qs hall β α env]
  exact applyPrefix_congr S qs _ _ (fun _ => by dsimp only [Formula.eval]; exact and_comm) env

theorem applyPrefix_or_left {τ : Type u} {arity : τ → Nat} {U : Type v}
    (S : RelStruct τ arity U) {Q : QAllow} {tier : CardTier} (hTier : HasTier U tier)
    {k : Nat} (qs : List GenQ) (hall : ∀ q ∈ qs, q.Allowed Q tier)
    (α : Formula arity k) (β : Formula arity (k + prefixArity qs)) (env : Fin k → U) :
    (α.eval S env ∨ (applyPrefix qs β).eval S env) ↔
    (applyPrefix qs (.or (α.mapVars (wkLeft k (prefixArity qs))) β)).eval S env := by
  rw [or_comm, applyPrefix_or_right S hTier qs hall β α env]
  exact applyPrefix_congr S qs _ _ (fun _ => by dsimp only [Formula.eval]; exact or_comm) env

/-- **Full-Formula Block-Prenex Normalization Theorem (Lemma `lem:prenex` lifted to full `Σ_n[Q]`)**:
    For ANY non-empty structure `S` of cardinality tier `tier`, ANY `n ≥ 1`, ANY `Q` without `MOD`,
    and ANY formula `φ ∈ Σ_n[Q]`, there exist a block prefix `qs` (using only non-vacuous
    quantifiers from `Q`) and a matrix `ψ ∈ BΣ_{n-1}[Q]` such that
    `(applyPrefix qs ψ).eval S env ↔ φ.eval S env` for all assignments `env`. -/
theorem toBlockPrenex_sound {τ : Type u} {arity : τ → Nat} {U : Type v}
    (S : RelStruct τ arity U) {tier : CardTier} (hTier : HasTier U tier)
    {n : Nat} {Q : QAllow} (hNoMod : Q.hasMod = false) :
    ∀ {k : Nat} {φ : Formula arity k}, InSigma (n + 1) Q φ →
      ∃ (qs : List GenQ) (ψ : Formula arity (k + prefixArity qs)),
        (∀ q ∈ qs, q.Allowed Q tier) ∧
        InBoolComb (InSigma n Q) ψ ∧
        ∀ env : Fin k → U, (applyPrefix qs ψ).eval S env ↔ φ.eval S env := by
  intro k φ hSig
  induction hSig with
  | @base k φ hB =>
    exact ⟨[], φ, fun _ h => absurd h List.not_mem_nil, hB, fun _ => Iff.rfl⟩
  | @and k φ1 φ2 _ _ ih1 ih2 =>
    rcases ih1 with ⟨qs1, ψ1, hA1, hB1, hE1⟩
    rcases ih2 with ⟨qs2, ψ2, hA2, hB2, hE2⟩
    let d1 := prefixArity qs1
    let d2 := prefixArity qs2
    let f1 : Fin (k + d1) → Fin (k + prefixArity (qs1 ++ qs2)) :=
      fun i => ⟨i.val, by rw [prefixArity_append]; omega⟩
    let f2 : Fin (k + d2) → Fin (k + prefixArity (qs1 ++ qs2)) :=
      fun i => if h : i.val < k then ⟨i.val, by rw [prefixArity_append]; omega⟩
               else ⟨i.val + d1, by rw [prefixArity_append]; omega⟩
    let ψ : Formula arity (k + prefixArity (qs1 ++ qs2)) := .and (ψ1.mapVars f1) (ψ2.mapVars f2)
    refine ⟨qs1 ++ qs2, ψ,
      fun q hq => (List.mem_append.mp hq).elim (hA1 q) (hA2 q),
      .and (inBoolComb_mapVars (fun g _ hg => inSigma_mapVars n Q g hg) f1 hB1)
           (inBoolComb_mapVars (fun g _ hg => inSigma_mapVars n Q g hg) f2 hB2),
      fun env => ?_⟩
    rw [applyPrefix_append_iff S qs1 qs2 ψ env]
    have hInner : ∀ e1 : Fin (k + d1) → U,
        (applyPrefix qs2 (castFormula (by rw [prefixArity_append, Nat.add_assoc]) ψ)).eval S e1 ↔
        (Formula.and ψ1 ((applyPrefix qs2 ψ2).mapVars (wkLeft k d1))).eval S e1 := by
      intro e1
      have hcast : ∀ e2 : Fin ((k + d1) + d2) → U,
          (castFormula (by rw [prefixArity_append, Nat.add_assoc]) ψ).eval S e2 ↔
          (Formula.and (ψ1.mapVars (wkLeft (k + d1) d2)) (ψ2.mapVars (shiftMap (wkLeft k d1) d2))).eval S e2 := by
        intro e2
        rw [eval_castFormula]
        simp only [ψ, Formula.eval, Formula.eval_mapVars]
        apply and_congr
        · rfl
        · have hfun : (fun i : Fin (k + d2) => e2 ⟨(f2 i).val, by
              have hlt := (f2 i).isLt
              have hpa := prefixArity_append qs1 qs2
              omega⟩) =
              (fun i : Fin (k + d2) => e2 (shiftMap (wkLeft k d1) d2 i)) := by
            funext i; congr 1; apply Fin.ext; dsimp only [f2, shiftMap, wkLeft]
            by_cases h : i.val < k
            · simp [h]
            · simp [h]; omega
          rw [hfun]
      rw [applyPrefix_congr S qs2 _ _ hcast e1, ← applyPrefix_and_left S hTier qs2 hA2,
          applyPrefix_shift S qs2 (wkLeft k d1) ψ2 e1, Formula.eval, Formula.eval_mapVars]
    rw [applyPrefix_congr S qs1 _ _ hInner env, ← applyPrefix_and_right S hTier qs1 hA1, hE1, hE2]
    rfl
  | @or k φ1 φ2 _ _ ih1 ih2 =>
    rcases ih1 with ⟨qs1, ψ1, hA1, hB1, hE1⟩
    rcases ih2 with ⟨qs2, ψ2, hA2, hB2, hE2⟩
    let d1 := prefixArity qs1
    let d2 := prefixArity qs2
    let f1 : Fin (k + d1) → Fin (k + prefixArity (qs1 ++ qs2)) :=
      fun i => ⟨i.val, by rw [prefixArity_append]; omega⟩
    let f2 : Fin (k + d2) → Fin (k + prefixArity (qs1 ++ qs2)) :=
      fun i => if h : i.val < k then ⟨i.val, by rw [prefixArity_append]; omega⟩
               else ⟨i.val + d1, by rw [prefixArity_append]; omega⟩
    let ψ : Formula arity (k + prefixArity (qs1 ++ qs2)) := .or (ψ1.mapVars f1) (ψ2.mapVars f2)
    refine ⟨qs1 ++ qs2, ψ,
      fun q hq => (List.mem_append.mp hq).elim (hA1 q) (hA2 q),
      .or (inBoolComb_mapVars (fun g _ hg => inSigma_mapVars n Q g hg) f1 hB1)
          (inBoolComb_mapVars (fun g _ hg => inSigma_mapVars n Q g hg) f2 hB2),
      fun env => ?_⟩
    rw [applyPrefix_append_iff S qs1 qs2 ψ env]
    have hInner : ∀ e1 : Fin (k + d1) → U,
        (applyPrefix qs2 (castFormula (by rw [prefixArity_append, Nat.add_assoc]) ψ)).eval S e1 ↔
        (Formula.or ψ1 ((applyPrefix qs2 ψ2).mapVars (wkLeft k d1))).eval S e1 := by
      intro e1
      have hcast : ∀ e2 : Fin ((k + d1) + d2) → U,
          (castFormula (by rw [prefixArity_append, Nat.add_assoc]) ψ).eval S e2 ↔
          (Formula.or (ψ1.mapVars (wkLeft (k + d1) d2)) (ψ2.mapVars (shiftMap (wkLeft k d1) d2))).eval S e2 := by
        intro e2
        rw [eval_castFormula]
        simp only [ψ, Formula.eval, Formula.eval_mapVars]
        apply or_congr
        · rfl
        · have hfun : (fun i : Fin (k + d2) => e2 ⟨(f2 i).val, by
              have hlt := (f2 i).isLt
              have hpa := prefixArity_append qs1 qs2
              omega⟩) =
              (fun i : Fin (k + d2) => e2 (shiftMap (wkLeft k d1) d2 i)) := by
            funext i; congr 1; apply Fin.ext; dsimp only [f2, shiftMap, wkLeft]
            by_cases h : i.val < k
            · simp [h]
            · simp [h]; omega
          rw [hfun]
      rw [applyPrefix_congr S qs2 _ _ hcast e1, ← applyPrefix_or_left S hTier qs2 hA2,
          applyPrefix_shift S qs2 (wkLeft k d1) ψ2 e1, Formula.eval, Formula.eval_mapVars]
    rw [applyPrefix_congr S qs1 _ _ hInner env, ← applyPrefix_or_right S hTier qs1 hA1, hE1, hE2]
    rfl
  | @ex k φ hQ _ ih =>
    rcases ih with ⟨qs, ψ, hA, hB, hE⟩
    refine ⟨.ex :: qs, castFormula (by dsimp [prefixArity, GenQ.arity]; omega) ψ,
      fun q hq => (List.mem_cons.mp hq).elim (fun he => he ▸ hQ) (hA q),
      inBoolComb_mapVars (fun g _ hg => inSigma_mapVars n Q g hg) _ hB, fun env => ?_⟩
    dsimp only [applyPrefix, Formula.eval]
    apply exists_congr; intro x
    rw [← hE (snoc1 env x)]
    exact applyPrefix_congr S qs _ _ (fun e' => by rw [eval_castFormula, eval_castFormula]) (snoc1 env x)
  | @exInf k φ hQ _ ih =>
    cases tier with
    | fin =>
      refine ⟨[], (Formula.bot : Formula arity (k + 0)), fun _ h => absurd h List.not_mem_nil, InBoolComb.bot, fun env => ?_⟩
      exact ⟨False.elim, fun h => not_existsInf_of_fin hTier _ h⟩
    | count | uncnt =>
      rcases ih with ⟨qs, ψ, hA, hB, hE⟩
      refine ⟨.exInf :: qs, castFormula (by dsimp [prefixArity, GenQ.arity]; omega) ψ,
        fun q hq => (List.mem_cons.mp hq).elim (fun he => he ▸ ⟨hQ, by simp⟩) (hA q),
        inBoolComb_mapVars (fun g _ hg => inSigma_mapVars n Q g hg) _ hB, fun env => ?_⟩
      dsimp only [applyPrefix, Formula.eval]
      apply existsInf_congr; intro x
      rw [← hE (snoc1 env x)]
      exact applyPrefix_congr S qs _ _ (fun e' => by rw [eval_castFormula, eval_castFormula]) (snoc1 env x)
  | @exRam k φ hQ _ ih =>
    cases tier with
    | fin =>
      refine ⟨[], (Formula.bot : Formula arity (k + 0)), fun _ h => absurd h List.not_mem_nil, InBoolComb.bot, fun env => ?_⟩
      exact ⟨False.elim, fun h => not_existsRam_of_fin hTier _ h⟩
    | count | uncnt =>
      rcases ih with ⟨qs, ψ, hA, hB, hE⟩
      refine ⟨.exRam :: qs, castFormula (by dsimp [prefixArity, GenQ.arity]; omega) ψ,
        fun q hq => (List.mem_cons.mp hq).elim (fun he => he ▸ ⟨hQ, by simp⟩) (hA q),
        inBoolComb_mapVars (fun g _ hg => inSigma_mapVars n Q g hg) _ hB, fun env => ?_⟩
      dsimp only [applyPrefix, Formula.eval]
      apply existsRam_congr; intro x y
      rw [← hE (snoc2 env x y)]
      exact applyPrefix_congr S qs _ _ (fun e' => by rw [eval_castFormula, eval_castFormula]) (snoc2 env x y)
  | @exUnc k φ hQ _ ih =>
    cases tier with
    | fin =>
      refine ⟨[], (Formula.bot : Formula arity (k + 0)), fun _ h => absurd h List.not_mem_nil, InBoolComb.bot, fun env => ?_⟩
      exact ⟨False.elim, fun h => not_existsUnc_of_fin hTier _ h⟩
    | count =>
      refine ⟨[], (Formula.bot : Formula arity (k + 0)), fun _ h => absurd h List.not_mem_nil, InBoolComb.bot, fun env => ?_⟩
      exact ⟨False.elim, fun h => not_existsUnc_of_count hTier _ h⟩
    | uncnt =>
      rcases ih with ⟨qs, ψ, hA, hB, hE⟩
      refine ⟨.exUnc :: qs, castFormula (by dsimp [prefixArity, GenQ.arity]; omega) ψ,
        fun q hq => (List.mem_cons.mp hq).elim (fun he => he ▸ ⟨hQ, rfl⟩) (hA q),
        inBoolComb_mapVars (fun g _ hg => inSigma_mapVars n Q g hg) _ hB, fun env => ?_⟩
      dsimp only [applyPrefix, Formula.eval]
      apply existsUnc_congr; intro x
      rw [← hE (snoc1 env x)]
      exact applyPrefix_congr S qs _ _ (fun e' => by rw [eval_castFormula, eval_castFormula]) (snoc1 env x)
  | exMod hQ _ _ _ =>
    rw [hNoMod] at hQ; exact absurd hQ (by decide)

/-! ## 3. Exact `¬∃∞` to `Σ_1[MOD]` Translation (Theorems `thm:tree-mod` & `thm:omega-mod`) -/

/-- Exact equivalence `¬∃∞ x : P x ↔ ∃^{(0,2)} x : P x ∨ ∃^{(1,2)} x : P x`. -/
theorem not_existsInf_iff_mod2 {U : Type v} (P : U → Prop) :
    ¬ ExistsInf U P ↔ ExistsMod U 0 2 P ∨ ExistsMod U 1 2 P := by
  constructor
  · intro hNotInf
    -- If `P` is not infinite, some finite `Nodup` list enumerates all `x` satisfying `P`.
    have hFin : ∃ L : List U, L.Nodup ∧ ∀ x, P x ↔ x ∈ L := by
      apply Classical.byContradiction
      intro hNoFin
      have hExt : ∀ L : List U, L.Nodup → (∀ x ∈ L, P x) → ∃ y : U, P y ∧ y ∉ L := by
        intro L hnd hsub
        apply Classical.byContradiction
        intro hNone
        apply hNoFin
        refine ⟨L, hnd, fun x => ⟨fun hPx => Classical.byContradiction fun hnm => hNone ⟨x, hPx, hnm⟩, hsub x⟩⟩
      let build : Nat → { L : List U // L.Nodup ∧ ∀ x ∈ L, P x } :=
        Nat.rec ⟨[], List.nodup_nil, fun _ h => nomatch h⟩ fun _ ⟨L, hnd, hsub⟩ =>
          let ex := hExt L hnd hsub
          let y := Classical.choose ex
          let hy := Classical.choose_spec ex
          ⟨y :: L, List.nodup_cons.mpr ⟨hy.2, hnd⟩, fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hm
            · exact hy.1
            · exact hsub x hm⟩
      let u : Nat → U := fun n =>
        Classical.choose (hExt (build n).1 (build n).2.1 (build n).2.2)
      have huP : ∀ n, P (u n) := fun n =>
        (Classical.choose_spec (hExt (build n).1 (build n).2.1 (build n).2.2)).1
      have huNotMem : ∀ n, u n ∉ (build n).1 := fun n =>
        (Classical.choose_spec (hExt (build n).1 (build n).2.1 (build n).2.2)).2
      have huMemGt : ∀ i j, i < j → u i ∈ (build j).1 := by
        intro i j hij
        induction j with
        | zero => exact absurd hij (Nat.not_lt_zero _)
        | succ j ih =>
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
          · exact List.mem_cons_of_mem _ (ih hlt)
          · exact List.mem_cons_self
      apply hNotInf
      refine ⟨u, fun i j hij => ?_, huP⟩
      rcases Nat.lt_trichotomy i j with hlt | heq | hgt
      · exfalso; have := huMemGt i j hlt; rw [hij] at this; exact huNotMem j this
      · exact heq
      · exfalso; have := huMemGt j i hgt; rw [← hij] at this; exact huNotMem i this
    rcases hFin with ⟨L, hnd, hmem⟩
    have hmod : L.length % 2 = 0 ∨ L.length % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · exact Or.inl ⟨by decide, by decide, L, hnd, hmem, h0⟩
    · exact Or.inr ⟨by decide, by decide, L, hnd, hmem, h1⟩
  · rintro (⟨_, _, L, _, hmem, _⟩ | ⟨_, _, L, _, hmem, _⟩) ⟨u, hinj, huP⟩
    · rcases list_dup_of_lt_length L (fun i : Fin (L.length + 1) => u i.val)
        (Nat.lt_succ_self L.length) (fun i => (hmem (u i.val)).mp (huP i.val)) with ⟨i, j, hij, heq⟩
      have := hinj heq; omega
    · rcases list_dup_of_lt_length L (fun i : Fin (L.length + 1) => u i.val)
        (Nat.lt_succ_self L.length) (fun i => (hmem (u i.val)).mp (huP i.val)) with ⟨i, j, hij, heq⟩
      have := hinj heq; omega

/-- Build an alternating `¬∃∞ y_1 ¬∃∞ y_2 ⋯ ¬∃∞ y_n : ψ` chain. -/
def altNegInfChain {τ : Type u} {arity : τ → Nat} :
    {k : Nat} → (n : Nat) → Formula arity (k + n) → Formula arity k
  | _, 0, ψ => ψ
  | k, n + 1, ψ =>
    .neg (.exInf (altNegInfChain n (castFormula (by omega) ψ)))

/-- Translate `¬∃∞ y_1 ⋯ ¬∃∞ y_n : ψ` directly into `Σ_1[MOD]` by replacing every `¬∃∞`
    with `∃^{(0,2)} ∨ ∃^{(1,2)}` inductively from inside out. -/
def translateAltInfToMod {τ : Type u} {arity : τ → Nat} :
    {k : Nat} → (n : Nat) → Formula arity (k + n) → Formula arity k
  | _, 0, ψ => ψ
  | k, n + 1, ψ =>
    let inner := translateAltInfToMod n (castFormula (by omega) ψ)
    .or (.exMod 0 2 inner) (.exMod 1 2 inner)

def QModOnly : QAllow := { hasMod := true }

/-- **Theorem (`Σ_1[MOD]` Membership & Exact Equivalence)**:
    For EVERY `n ≥ 1` and EVERY quantifier-free `ψ`, `translateAltInfToMod n ψ` lies in
    `Σ_1[MOD]` and is semantically equivalent to `¬∃∞ y_1 ⋯ ¬∃∞ y_n : ψ` on EVERY structure. -/
theorem translateAltInfToMod_inSigma1 {τ : Type u} {arity : τ → Nat} :
    ∀ {k : Nat} (n : Nat) (ψ : Formula arity (k + n)),
      IsQF ψ → InSigma 1 QModOnly (translateAltInfToMod n ψ)
  | _, 0, _, hQF => .base (.base hQF)
  | _, n + 1, ψ, hQF =>
    let ih := translateAltInfToMod_inSigma1 n (castFormula (by omega) ψ) (isQF_mapVars hQF)
    .or (.exMod rfl (by decide) (by decide) ih) (.exMod rfl (by decide) (by decide) ih)

theorem translateAltInfToMod_equiv {τ : Type u} {arity : τ → Nat} {U : Type v}
    (S : RelStruct τ arity U) :
    ∀ {k : Nat} (n : Nat) (ψ : Formula arity (k + n)) (env : Fin k → U),
      (translateAltInfToMod n ψ).eval S env ↔ (altNegInfChain n ψ).eval S env
  | _, 0, _, _ => Iff.rfl
  | _, n + 1, ψ, env => by
    dsimp only [translateAltInfToMod, altNegInfChain, Formula.eval]
    rw [not_existsInf_iff_mod2]
    have hEq : (fun x => (translateAltInfToMod n (castFormula (by omega) ψ)).eval S (snoc1 env x)) =
        (fun x => (altNegInfChain n (castFormula (by omega) ψ)).eval S (snoc1 env x)) := by
      funext x; exact propext (translateAltInfToMod_equiv S n _ (snoc1 env x))
    simp only [hEq]

/-! ## 4. Full-Formula Compilation for Word-Automatic Structures (`FO[∃, ∃∞, ∃^ram]`) -/

/-- Convenience 1-tape word convolution. -/
def conv1 {Γ : Type u} (w : List Γ) : List (Fin 1 → Option Γ) :=
  conv (fun _ : Fin 1 => w)

/-- An injective word-automatic presentation over finite alphabet `Γ`. -/
structure WordPres (τ : Type u) (arity : τ → Nat) (Γ : Type v) [FinType Γ] where
  QU : Type v
  finQU : FinType QU
  M_U : SyncNFA Γ QU 1
  nonemptyU : ∃ w : List Γ, M_U.Accepts (conv1 w)
  QR : τ → Type v
  finQR : ∀ R, FinType (QR R)
  M_R : (R : τ) → SyncNFA Γ (QR R) (arity R)

/-- Universe subtype of a word-automatic presentation. -/
def WordPres.Univ {τ : Type u} {arity : τ → Nat} {Γ : Type v} [FinType Γ]
    (P : WordPres τ arity Γ) : Type v :=
  { w : List Γ // P.M_U.Accepts (conv1 w) }

/-- Induced relational structure `S(P)` of a word-automatic presentation. -/
def WordPres.toStruct {τ : Type u} {arity : τ → Nat} {Γ : Type v} [FinType Γ]
    (P : WordPres τ arity Γ) : RelStruct τ arity P.Univ where
  nonempty := let ⟨w, hw⟩ := P.nonemptyU; ⟨⟨w, hw⟩⟩
  interp := fun R ws => P.M_R R |>.Accepts (conv (fun l => (ws l).val))

/-- Exact `conv` projection onto a variable map `args : Fin m → Fin k` (dropping trailing `⋄^m`). -/
def projWordTuple {Γ : Type v} {m k : Nat} (args : Fin m → Fin k)
    (w : List (Fin k → Option Γ)) : List (Fin m → Option Γ) :=
  w.filterMap fun a =>
    let a' : Fin m → Option Γ := fun j => a (args j)
    if ValidLetter a' then some a' else none

theorem projWordTuple_conv {Γ : Type v} {m k : Nat} (args : Fin m → Fin k)
    (z : Fin k → List Γ) :
    projWordTuple args (conv z) = conv (fun j => z (args j)) := by
  let z' : Fin m → List Γ := fun j => z (args j)
  have hle : maxLen z' ≤ maxLen z := maxLen_le z' (maxLen z) (fun j => le_maxLen z (args j))
  -- Split `conv z` into prefix of length `maxLen z'` (all valid on `args`) and suffix (all `none` on `args`).
  have htake : ∀ t, t < maxLen z' → ValidLetter (fun j => (z (args j))[t]?) := by
    intro t ht
    apply Classical.byContradiction
    intro hnv
    have hle' : maxLen z' ≤ t := maxLen_le z' t fun j => by
      apply Classical.byContradiction fun hgt => hnv ⟨j, ?_⟩
      have hlt : t < (z (args j)).length := Nat.lt_of_not_ge hgt
      dsimp only
      rw [List.getElem?_eq_getElem hlt]
      exact Option.some_ne_none _
    omega
  have hdrop : ∀ t, maxLen z' ≤ t → ¬ ValidLetter (fun j => (z (args j))[t]?) := by
    intro t ht ⟨j, hj⟩
    have hlen : (z (args j)).length ≤ t := Nat.le_trans (le_maxLen z' j) ht
    exact hj (List.getElem?_eq_none hlen)
  suffices hgen : ∀ (N : Nat), maxLen z' ≤ N →
      ((List.range N).map (fun t (i : Fin k) => (z i)[t]?)).filterMap
        (fun a => let a' := fun j => a (args j); if ValidLetter a' then some a' else none) =
      (List.range (maxLen z')).map (fun t (j : Fin m) => (z (args j))[t]?) from
    hgen (maxLen z) hle
  intro N hN
  induction N with
  | zero =>
    have h0 : maxLen z' = 0 := by omega
    simp [h0]
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.filterMap_append, List.map_singleton, List.filterMap_cons, List.filterMap_nil]
    by_cases hlt : N < maxLen z'
    · have hEq : maxLen z' = N + 1 := by omega
      rw [hEq, List.range_succ, List.map_append, List.map_singleton]
      rw [ite_pos (htake N hlt)]
      have hpref : ∀ L, L ≤ maxLen z' →
          ((List.range L).map (fun t (i : Fin k) => (z i)[t]?)).filterMap
            (fun a => let a' := fun j => a (args j); if ValidLetter a' then some a' else none) =
          (List.range L).map (fun t (j : Fin m) => (z (args j))[t]?) := by
        intro L hL
        induction L with
        | zero => simp
        | succ L ihL =>
          rw [List.range_succ, List.map_append, List.filterMap_append, List.map_singleton,
              List.filterMap_cons, List.filterMap_nil, ite_pos (htake L (by omega)),
              ihL (by omega), List.map_append, List.map_singleton]
      rw [hpref N (by omega)]
    · have hge : maxLen z' ≤ N := by omega
      rw [ite_neg (hdrop N hge), List.append_nil]
      exact ih hge

private theorem nodup_getElem_inj {α : Type u} :
    ∀ {L : List α}, L.Nodup → ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length),
      L[i]'hi = L[j]'hj → i = j
  | [], _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: _, hnd, 0, _ + 1, _, _, h => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
    exact absurd (by rw [h]; exact List.getElem_mem _) (List.nodup_cons.mp hnd).1
  | _ :: _, hnd, _ + 1, 0, _, _, h => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h
    exact absurd (by rw [← h]; exact List.getElem_mem _) (List.nodup_cons.mp hnd).1
  | _ :: _, hnd, _ + 1, _ + 1, hi, hj, h =>
    congrArg Nat.succ (nodup_getElem_inj (List.nodup_cons.mp hnd).2
      (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by simpa using h))

/-- General finite function space `FinType (α → β)` for arbitrary finite types `α, β`. -/
noncomputable instance instFinTypeFun {α : Type u} {β : Type v} [FinType α] [FinType β] :
    FinType (α → β) := by
  let L : List α := FinType.elems (α := α)
  have hmem : ∀ a : α, ∃ i : Fin L.length, L[i.val]'i.isLt = a := fun a => list_mem_get (FinType.complete a)
  let idx : α → Fin L.length := fun a => Classical.choose (hmem a)
  let ofFin : (Fin L.length → β) → (α → β) := fun g a => g (idx a)
  have hidx_get : ∀ i : Fin L.length, idx (L[i.val]'i.isLt) = i := fun i => by
    have hspec : L[(idx (L[i.val]'i.isLt)).val]'(idx (L[i.val]'i.isLt)).isLt = L[i.val]'i.isLt :=
      Classical.choose_spec (hmem (L[i.val]'i.isLt))
    exact Fin.ext (nodup_getElem_inj (FinType.nodup (α := α)) _ _ hspec)
  have hofFin_inj : ∀ g1 g2, ofFin g1 = ofFin g2 → g1 = g2 := fun g1 g2 heq => by
    funext i
    have h := congrFun heq (L[i.val]'i.isLt)
    dsimp only [ofFin] at h
    rwa [hidx_get i] at h
  refine ⟨(FinType.elems (α := Fin L.length → β)).map ofFin, fun f => ?_,
    nodup_map_of_inj hofFin_inj FinType.nodup⟩
  rw [List.mem_map]
  refine ⟨fun i => f (L[i.val]'i.isLt), FinType.complete _, ?_⟩
  funext a
  dsimp only [ofFin]
  rw [Classical.choose_spec (hmem a)]

/-- Synchronous `k`-tape NFA recognizing `U^k` (valid convolutions with every track in `L(M_U)`). -/
@[reducible] def wordUnivNFA {Γ QU : Type v} (M_U : SyncNFA Γ QU 1) (k : Nat) :
    SyncNFA Γ (Fin k → QU × Bool) k where
  init := fun s => ∀ i, M_U.init (s i).1 ∧ (s i).2 = false
  step := fun p a q =>
    ValidLetter a ∧ ∀ i : Fin k,
      match a i with
      | none => (q i).1 = (p i).1 ∧ (q i).2 = true
      | some c => (p i).2 = false ∧ (q i).2 = false ∧ M_U.step (p i).1 (fun _ => some c) (q i).1
  acc := fun s => ∀ i, M_U.acc (s i).1
  step_valid := fun _ _ _ h => h.1
  sync := by
    -- Every accepted word has valid letters and no `some` after `none` on any track!
    rintro w ⟨q0, qF, hinit, _, hrun⟩
    have hinv : ∀ (win : List (Fin k → Option Γ)) (p q : Fin k → QU × Bool),
        nfaRun (fun p a q => ValidLetter a ∧ ∀ i : Fin k,
          match a i with
          | none => (q i).1 = (p i).1 ∧ (q i).2 = true
          | some c => (p i).2 = false ∧ (q i).2 = false ∧ M_U.step (p i).1 (fun _ => some c) (q i).1) p win q →
        (∀ a ∈ win, ValidLetter a) ∧
        ∀ i : Fin k, ∀ t1 t2 (h1 : t1 < win.length) (h2 : t2 < win.length),
          t1 < t2 → win[t1] i = none → win[t2] i = none := by
      intro win
      induction win with
      | nil =>
        intro p q _; exact ⟨fun _ h => (nomatch h), fun _ _ _ h1 => absurd h1 (Nat.not_lt_zero _)⟩
      | cons a rest ih =>
        intro p q ⟨r, ⟨hva, htr⟩, hrest⟩
        rcases ih r q hrest with ⟨hvr, hmono⟩
        have hstayNone : ∀ (l : List (Fin k → Option Γ)) (s1 s2 : Fin k → QU × Bool) (i : Fin k),
            (s1 i).2 = true →
            nfaRun (fun p a q => ValidLetter a ∧ ∀ i : Fin k,
              match a i with
              | none => (q i).1 = (p i).1 ∧ (q i).2 = true
              | some c => (p i).2 = false ∧ (q i).2 = false ∧ M_U.step (p i).1 (fun _ => some c) (q i).1) s1 l s2 →
            ∀ t (ht : t < l.length), l[t] i = none := by
          intro l
          induction l with
          | nil => intro _ _ _ _ _ _ ht; exact absurd ht (Nat.not_lt_zero _)
          | cons b bs ihb =>
            intro s1 s2 i hs1 ⟨sMid, ⟨_, hstepB⟩, hrunB⟩ t ht
            have hbi : b i = none ∧ (sMid i).2 = true := by
              have hb := hstepB i
              cases h : b i with
              | none => rw [h] at hb; exact ⟨rfl, hb.2⟩
              | some c => rw [h] at hb; rw [hs1] at hb; exact absurd hb.1 (by decide)
            cases t with
            | zero => exact hbi.1
            | succ t' => exact ihb sMid s2 i hbi.2 hrunB t' (Nat.lt_of_succ_lt_succ ht)
        refine ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hva) (hvr x),
          fun i t1 t2 h1 h2 hlt hnone => ?_⟩
        cases t1 with
        | zero =>
          cases t2 with
          | zero => omega
          | succ t2' =>
            have hri : (r i).2 = true := by
              dsimp at hnone
              have ha := htr i; rw [hnone] at ha; exact ha.2
            exact hstayNone rest r q i hri hrest t2' (Nat.lt_of_succ_lt_succ h2)
        | succ t1' =>
          cases t2 with
          | zero => omega
          | succ t2' =>
            exact hmono i t1' t2' (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
              (Nat.lt_of_succ_lt_succ hlt) hnone
    rcases hinv w q0 qF hrun with ⟨hval, hmono⟩
    -- Reconstruct each track word `z i` by filtering out `none`!
    let z : Fin k → List Γ := fun i => w.filterMap (fun a => a i)
    have hget : ∀ (i : Fin k) (t : Nat) (ht : t < w.length), (z i)[t]? = w[t] i := by
      intro i
      suffices hfm : ∀ (l : List (Fin k → Option Γ)),
          (∀ t1 t2 (h1 : t1 < l.length) (h2 : t2 < l.length), t1 < t2 → l[t1] i = none → l[t2] i = none) →
          ∀ t (ht : t < l.length), (l.filterMap (fun a => a i))[t]? = l[t] i from
        hfm w (hmono i)
      intro l
      induction l with
      | nil => intro _ _ ht; exact absurd ht (Nat.not_lt_zero _)
      | cons a rest ih =>
        intro hm t ht
        cases h : a i with
        | some c =>
          simp only [List.filterMap_cons, h]
          cases t with
          | zero => simp [h]
          | succ t' =>
            simp only [List.getElem?_cons_succ, List.getElem_cons_succ]
            exact ih (fun t1 t2 h1 h2 hlt hn =>
              hm (t1 + 1) (t2 + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2) (Nat.succ_lt_succ hlt) hn)
              t' (Nat.lt_of_succ_lt_succ ht)
        | none =>
          have hallNone : ∀ x ∈ rest, x i = none := by
            intro x hx
            rcases list_mem_get hx with ⟨idx, hidx⟩
            have h0 := hm 0 (idx.val + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ idx.isLt) (Nat.zero_lt_succ _) h
            simp only [List.getElem_cons_succ] at h0
            rw [← hidx]; exact h0
          have hnil : rest.filterMap (fun b => b i) = [] := by
            clear ih hm h t ht
            induction rest with
            | nil => rfl
            | cons b bs ihb =>
              rw [List.filterMap_cons, hallNone b List.mem_cons_self]
              exact ihb (fun x hx => hallNone x (List.mem_cons_of_mem b hx))
          simp only [List.filterMap_cons, h, hnil, List.getElem?_nil]
          cases t with
          | zero => exact h.symm
          | succ t' =>
            exact (hm 0 (t' + 1) (Nat.zero_lt_succ _) ht (Nat.zero_lt_succ _) h).symm
    have hmax : maxLen z = w.length := by
      apply Nat.le_antisymm
      · apply maxLen_le; intro i
        exact List.length_filterMap_le (fun a => a i) w
      · cases hw : w.length with
        | zero => exact Nat.zero_le _
        | succ m =>
          have hm : m < w.length := by omega
          rcases hval (w[m]'hm) (List.getElem_mem hm) with ⟨i, hi⟩
          rw [← hget i m hm] at hi
          have hlti : m < (z i).length :=
            Classical.byContradiction fun hge => hi (List.getElem?_eq_none (Nat.le_of_not_lt hge))
          have hle := le_maxLen z i
          omega
    refine ⟨z, ?_⟩
    apply List.ext_getElem?
    intro t
    by_cases ht : t < w.length
    · rw [List.getElem?_eq_getElem ht, conv, List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.some.injEq]
      funext i; exact (hget i t ht).symm
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt ht),
          List.getElem?_eq_none (by rw [conv_length, hmax]; exact Nat.le_of_not_lt ht)]

theorem wordUnivNFA_accepts_conv {Γ QU : Type v} (M_U : SyncNFA Γ QU 1) {k : Nat}
    (z : Fin k → List Γ) :
    (wordUnivNFA M_U k).Accepts (conv z) ↔ ∀ i : Fin k, M_U.Accepts (conv1 (z i)) := by
  -- Track-by-track equivalence on `conv z`!
  have hrun_track : ∀ (i : Fin k) (p q : QU) (b : Bool) (L : Nat), (z i).length ≤ L →
      (nfaRun (fun (s1 : QU × Bool) (a : Option Γ) (s2 : QU × Bool) =>
        match a with
        | none => s2.1 = s1.1 ∧ s2.2 = true
        | some c => s1.2 = false ∧ s2.2 = false ∧ M_U.step s1.1 (fun _ => some c) s2.1)
        (p, false) ((List.range L).map (fun t => (z i)[t]?)) (q, b) ↔
      (b = decide ((z i).length < L)) ∧ nfaRun M_U.step p (conv1 (z i)) q) := by
    intro i p q b L hL
    suffices h1 : ∀ (u : List Γ) (p q : QU) (b : Bool) (L : Nat), u.length ≤ L →
        (nfaRun (fun (s1 : QU × Bool) (a : Option Γ) (s2 : QU × Bool) =>
          match a with
          | none => s2.1 = s1.1 ∧ s2.2 = true
          | some c => s1.2 = false ∧ s2.2 = false ∧ M_U.step s1.1 (fun _ => some c) s2.1)
          (p, false) ((List.range L).map (fun t => u[t]?)) (q, b) ↔
        (b = decide (u.length < L)) ∧ nfaRun M_U.step p (conv1 u) q) from
      h1 (z i) p q b L hL
    intro u
    induction u with
    | nil =>
      intro p q b L _
      have hconvNil : conv1 ([] : List Γ) = [] := by simp [conv1, conv, maxLen]
      rw [hconvNil]
      cases L with
      | zero =>
        simp only [List.range_zero, List.map_nil, nfaRun, List.length_nil, Nat.lt_irrefl,
          decide_false, Prod.mk.injEq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
      | succ L' =>
        suffices hnone : ∀ (n : Nat) (s : QU × Bool) (q : QU) (b : Bool),
            nfaRun (fun (s1 : QU × Bool) (a : Option Γ) (s2 : QU × Bool) =>
              match a with
              | none => s2.1 = s1.1 ∧ s2.2 = true
              | some c => s1.2 = false ∧ s2.2 = false ∧ M_U.step s1.1 (fun _ => some c) s2.1)
              s ((List.range (n + 1)).map (fun _ => (none : Option Γ))) (q, b) ↔
            b = true ∧ s.1 = q by
          have hmap : ((List.range (L' + 1)).map (fun t => ([] : List Γ)[t]?)) =
              (List.range (L' + 1)).map (fun _ => (none : Option Γ)) := by
            simp
          rw [hmap, hnone L' (p, false) q b]
          simp [nfaRun]
        intro n
        induction n with
        | zero =>
          intro s q b
          simp only [List.range_succ, List.range_zero, List.nil_append, List.map_singleton, nfaRun]
          constructor
          · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩; exact ⟨hr2, hr1.symm⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨(s.1, true), ⟨rfl, rfl⟩, rfl⟩
        | succ n ihn =>
          intro s q b
          have hsplit : (List.range (n + 2)).map (fun _ => (none : Option Γ)) =
              (none : Option Γ) :: (List.range (n + 1)).map (fun _ => (none : Option Γ)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
          rw [hsplit]
          constructor
          · rintro ⟨r, ⟨hr1, hr2⟩, hrest⟩
            rcases (ihn r q b).mp hrest with ⟨hb, hrq⟩
            exact ⟨hb, hr1.symm.trans hrq⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨(s.1, true), ⟨rfl, rfl⟩, (ihn (s.1, true) s.1 true).mpr ⟨rfl, rfl⟩⟩
    | cons c u ih =>
      intro p q b L hL
      cases L with
      | zero => simp at hL
      | succ L' =>
        have hL' : u.length ≤ L' := by simp at hL; omega
        have hmap : (List.range (L' + 1)).map (fun t => (c :: u)[t]?) =
            some c :: (List.range L').map (fun t => u[t]?) := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
        have hconv : conv1 (c :: u) = (fun _ : Fin 1 => some c) :: conv1 u := by
          simp only [conv1, conv, maxLen, List.length_cons, Nat.max_eq_right (Nat.zero_le _)]
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          rfl
        rw [hmap, hconv]
        constructor
        · rintro ⟨r, ⟨_, hr2, hstep⟩, hrest⟩
          have hr : r = (r.1, false) := Prod.ext rfl hr2
          rw [hr] at hrest
          rcases (ih r.1 q b L' hL').mp hrest with ⟨hb, hrun⟩
          have hdec : decide ((c :: u).length < L' + 1) = decide (u.length < L') := by
            simp [List.length_cons]
          exact ⟨by rw [hdec]; exact hb, ⟨r.1, hstep, hrun⟩⟩
        · rintro ⟨hb, ⟨r1, hstep, hrun⟩⟩
          have hdec : decide ((c :: u).length < L' + 1) = decide (u.length < L') := by
            simp [List.length_cons]
          rw [hdec] at hb
          exact ⟨(r1, false), ⟨rfl, rfl, hstep⟩, (ih r1 q b L' hL').mpr ⟨hb, hrun⟩⟩
  -- Factor product runs of `wordUnivNFA` across coordinates `i : Fin k`
  have hprod : ∀ (L : Nat) (p q : Fin k → QU × Bool),
      (∀ t < L, ValidLetter (fun i => (z i)[t]?)) →
      (nfaRun (wordUnivNFA M_U k).step p ((List.range L).map (fun t i => (z i)[t]?)) q ↔
       ∀ i : Fin k, nfaRun (fun (s1 : QU × Bool) (a : Option Γ) (s2 : QU × Bool) =>
         match a with
         | none => s2.1 = s1.1 ∧ s2.2 = true
         | some c => s1.2 = false ∧ s2.2 = false ∧ M_U.step s1.1 (fun _ => some c) s2.1)
         (p i) ((List.range L).map (fun t => (z i)[t]?)) (q i)) := by
    intro L
    induction L with
    | zero =>
      intro p q _
      simp only [List.range_zero, List.map_nil, nfaRun]
      exact ⟨fun h i => congrFun h i, fun h => funext h⟩
    | succ L ih =>
      intro p q hval
      rw [List.range_succ, List.map_append, List.map_singleton, nfaRun_append]
      constructor
      · rintro ⟨r, hpre, hlast⟩ i
        rw [List.map_append, List.map_singleton, nfaRun_append]
        rcases hlast with ⟨r', hstep, rfl⟩
        dsimp only [wordUnivNFA] at hstep
        exact ⟨r i, (ih p r (fun t ht => hval t (Nat.lt_succ_of_lt ht))).mp hpre i,
               ⟨r' i, hstep.2 i, rfl⟩⟩
      · intro hall
        have hex : ∀ i, ∃ ri : QU × Bool,
            nfaRun (fun (s1 : QU × Bool) (a : Option Γ) (s2 : QU × Bool) =>
              match a with
              | none => s2.1 = s1.1 ∧ s2.2 = true
              | some c => s1.2 = false ∧ s2.2 = false ∧ M_U.step s1.1 (fun _ => some c) s2.1)
              (p i) ((List.range L).map (fun t => (z i)[t]?)) ri ∧
            (match (z i)[L]? with
             | none => (q i).1 = ri.1 ∧ (q i).2 = true
             | some c => ri.2 = false ∧ (q i).2 = false ∧ M_U.step ri.1 (fun _ => some c) (q i).1) := by
          intro i
          have hi := hall i
          rw [List.map_append, List.map_singleton, nfaRun_append] at hi
          rcases hi with ⟨ri, h1, ⟨r', h2, rfl⟩⟩
          exact ⟨ri, h1, h2⟩
        let r : Fin k → QU × Bool := fun i => Classical.choose (hex i)
        refine ⟨r, (ih p r (fun t ht => hval t (Nat.lt_succ_of_lt ht))).mpr
            (fun i => (Classical.choose_spec (hex i)).1),
          ⟨q, ?_, rfl⟩⟩
        exact ⟨hval L (Nat.lt_succ_self L), fun i => (Classical.choose_spec (hex i)).2⟩
  have hvalConv : ∀ t < maxLen z, ValidLetter (fun i => (z i)[t]?) := fun t ht => by
    have hmem : (fun i => (z i)[t]?) ∈ conv z := by
      simp only [conv, List.mem_map, List.mem_range]
      exact ⟨t, ht, rfl⟩
    exact conv_validLetters z _ hmem
  constructor
  · rintro ⟨q0, qF, hinit, hacc, hrun⟩ i
    dsimp only [wordUnivNFA] at hinit hacc
    have htr := (hprod (maxLen z) q0 qF hvalConv).mp hrun i
    have hq0 : q0 i = ((q0 i).1, false) := Prod.ext rfl (hinit i).2
    rw [hq0] at htr
    have hrec := (hrun_track i (q0 i).1 (qF i).1 (qF i).2 (maxLen z) (le_maxLen z i)).mp htr
    exact ⟨(q0 i).1, (qF i).1, (hinit i).1, hacc i, hrec.2⟩
  · intro hall
    let q0 : Fin k → QU × Bool := fun i => (Classical.choose (hall i), false)
    let qF : Fin k → QU × Bool := fun i =>
      (Classical.choose (Classical.choose_spec (hall i)), decide ((z i).length < maxLen z))
    refine ⟨q0, qF, ?_, ?_, (hprod (maxLen z) q0 qF hvalConv).mpr fun i => ?_⟩
    · intro i; exact ⟨(Classical.choose_spec (Classical.choose_spec (hall i))).1, rfl⟩
    · intro i; exact (Classical.choose_spec (Classical.choose_spec (hall i))).2.1
    · exact (hrun_track i (q0 i).1 (qF i).1 (qF i).2 (maxLen z) (le_maxLen z i)).mpr
        ⟨rfl, (Classical.choose_spec (Classical.choose_spec (hall i))).2.2⟩

/-- Lift a synchronous `m`-tape NFA `M` along `args : Fin m → Fin k` (with exact `⋄^m` stuttering!),
    intersected with `wordUnivNFA M_U k` so synchronicity and domain membership hold automatically. -/
def wordLiftNFA {Γ QU Q : Type v} (M_U : SyncNFA Γ QU 1) {m k : Nat}
    (M : SyncNFA Γ Q m) (args : Fin m → Fin k) :
    SyncNFA Γ ((Fin k → QU × Bool) × Q) k where
  init := fun s => (wordUnivNFA M_U k).init s.1 ∧ M.init s.2
  step := fun p a q =>
    (wordUnivNFA M_U k).step p.1 a q.1 ∧
    let a' : Fin m → Option Γ := fun j => a (args j)
    if ValidLetter a' then M.step p.2 a' q.2 else q.2 = p.2
  acc := fun s => (wordUnivNFA M_U k).acc s.1 ∧ M.acc s.2
  step_valid := fun _ _ _ h => (wordUnivNFA M_U k).step_valid _ _ _ h.1
  sync := by
    rintro w ⟨q0, qF, hinit, hacc, hrun⟩
    have hrunU : nfaRun (wordUnivNFA M_U k).step q0.1 w qF.1 := by
      clear hinit hacc
      induction w generalizing q0 with
      | nil => exact congrArg Prod.fst hrun
      | cons a rest ih =>
        rcases hrun with ⟨r, ⟨h1, _⟩, hr⟩
        exact ⟨r.1, h1, ih r hr⟩
    exact (wordUnivNFA M_U k).sync w ⟨q0.1, qF.1, hinit.1, hacc.1, hrunU⟩

theorem wordLiftNFA_accepts_conv {Γ QU Q : Type v} (M_U : SyncNFA Γ QU 1) {m k : Nat}
    (M : SyncNFA Γ Q m) (args : Fin m → Fin k) (z : Fin k → List Γ) :
    (wordLiftNFA M_U M args).Accepts (conv z) ↔
      (∀ i, M_U.Accepts (conv1 (z i))) ∧ M.Accepts (conv (fun j => z (args j))) := by
  have hstut : ∀ (w : List (Fin k → Option Γ)) (p q : Q),
      nfaRun (fun p a q => let a' := fun j => a (args j); if ValidLetter a' then M.step p a' q else q = p) p w q ↔
      nfaRun M.step p (projWordTuple args w) q := by
    intro w
    induction w with
    | nil => intro p q; simp [projWordTuple, nfaRun]
    | cons a rest ih =>
      intro p q
      dsimp only [projWordTuple, List.filterMap_cons]
      by_cases hv : ValidLetter (fun j => a (args j))
      · rw [ite_pos hv]
        constructor
        · rintro ⟨r, hst, hrest⟩
          rw [ite_pos hv] at hst
          exact ⟨r, hst, (ih r q).mp hrest⟩
        · rintro ⟨r, hst, hrest⟩
          exact ⟨r, by dsimp only; rw [ite_pos hv]; exact hst, (ih r q).mpr hrest⟩
      · rw [ite_neg hv]
        constructor
        · rintro ⟨r, hst, hrest⟩
          rw [ite_neg hv] at hst; subst hst
          exact (ih r q).mp hrest
        · intro hrun
          exact ⟨p, by dsimp only; rw [ite_neg hv], (ih p q).mpr hrun⟩
  have hprod : ∀ (w : List (Fin k → Option Γ)) (p q : (Fin k → QU × Bool) × Q),
      nfaRun (wordLiftNFA M_U M args).step p w q ↔
      nfaRun (wordUnivNFA M_U k).step p.1 w q.1 ∧ nfaRun M.step p.2 (projWordTuple args w) q.2 := by
    intro w
    induction w with
    | nil =>
      intro p q
      simp only [projWordTuple, List.filterMap_nil, nfaRun]
      exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun ⟨h1, h2⟩ => Prod.ext h1 h2⟩
    | cons a rest ih =>
      intro p q
      constructor
      · rintro ⟨r, ⟨h1, h2⟩, hr⟩
        rcases (ih r q).mp hr with ⟨hr1, hr2⟩
        refine ⟨⟨r.1, h1, hr1⟩, ?_⟩
        exact (hstut (a :: rest) p.2 q.2).mp ⟨r.2, h2, (hstut rest r.2 q.2).mpr hr2⟩
      · rintro ⟨⟨r1, h1, hr1⟩, h2⟩
        rcases (hstut (a :: rest) p.2 q.2).mpr h2 with ⟨r2, hst2, hrest2⟩
        exact ⟨(r1, r2), ⟨h1, hst2⟩, (ih (r1, r2) q).mpr ⟨hr1, (hstut rest r2 q.2).mp hrest2⟩⟩
  rw [← wordUnivNFA_accepts_conv M_U z, ← projWordTuple_conv args z]
  constructor
  · rintro ⟨q0, qF, hinit, hacc, hrun⟩
    rcases (hprod (conv z) q0 qF).mp hrun with ⟨h1, h2⟩
    exact ⟨⟨q0.1, qF.1, hinit.1, hacc.1, h1⟩, ⟨q0.2, qF.2, hinit.2, hacc.2, h2⟩⟩
  · rintro ⟨⟨u0, uF, hu0, huF, huRun⟩, ⟨m0, mF, hm0, hmF, hmRun⟩⟩
    exact ⟨(u0, m0), (uF, mF), ⟨hu0, hm0⟩, ⟨huF, hmF⟩, (hprod (conv z) (u0, m0) (uF, mF)).mpr ⟨huRun, hmRun⟩⟩

/-- Powerset determinization + complementation of a synchronous `k`-tape NFA inside `U^k`. -/
def wordComplNFA {Γ QU Q : Type v} [FinType Q] (M_U : SyncNFA Γ QU 1) {k : Nat}
    (M : SyncNFA Γ Q k) : SyncNFA Γ ((Fin k → QU × Bool) × (Q → Bool)) k where
  init := fun s => (wordUnivNFA M_U k).init s.1 ∧ s.2 = (fun q => decide (M.init q))
  step := fun p a q =>
    (wordUnivNFA M_U k).step p.1 a q.1 ∧
    q.2 = (fun r => decide (∃ s, p.2 s = true ∧ M.step s a r))
  acc := fun s => (wordUnivNFA M_U k).acc s.1 ∧ ∀ r, s.2 r = true → ¬ M.acc r
  step_valid := fun _ _ _ h => (wordUnivNFA M_U k).step_valid _ _ _ h.1
  sync := by
    rintro w ⟨q0, qF, hinit, hacc, hrun⟩
    have hrunU : nfaRun (wordUnivNFA M_U k).step q0.1 w qF.1 := by
      clear hinit hacc
      induction w generalizing q0 with
      | nil => exact congrArg Prod.fst hrun
      | cons a rest ih => rcases hrun with ⟨r, ⟨h1, _⟩, hr⟩; exact ⟨r.1, h1, ih r hr⟩
    exact (wordUnivNFA M_U k).sync w ⟨q0.1, qF.1, hinit.1, hacc.1, hrunU⟩

theorem wordComplNFA_accepts_conv {Γ QU Q : Type v} [FinType Q] (M_U : SyncNFA Γ QU 1) {k : Nat}
    (M : SyncNFA Γ Q k) (z : Fin k → List Γ) :
    (wordComplNFA M_U M).Accepts (conv z) ↔
      (∀ i, M_U.Accepts (conv1 (z i))) ∧ ¬ M.Accepts (conv z) := by
  let detStep : (Q → Bool) → (Fin k → Option Γ) → (Q → Bool) :=
    fun X a r => decide (∃ s, X s = true ∧ M.step s a r)
  let detRun : (Q → Bool) → List (Fin k → Option Γ) → (Q → Bool) :=
    List.foldl detStep
  have hdet_spec : ∀ (w : List (Fin k → Option Γ)) (X : Q → Bool) (r : Q),
      detRun X w r = true ↔ ∃ s, X s = true ∧ nfaRun M.step s w r := by
    intro w
    induction w with
    | nil =>
      intro X r; simp [detRun, nfaRun]
    | cons a rest ih =>
      intro X r
      simp only [detRun, List.foldl_cons]
      rw [ih (detStep X a) r]
      constructor
      · rintro ⟨s1, hs1, hrun⟩
        have hstep : ∃ s0, X s0 = true ∧ M.step s0 a s1 := of_decide_eq_true hs1
        rcases hstep with ⟨s0, hs0, hst⟩
        exact ⟨s0, hs0, s1, hst, hrun⟩
      · rintro ⟨s0, hs0, s1, hst, hrun⟩
        exact ⟨s1, decide_eq_true ⟨s0, hs0, hst⟩, hrun⟩
  have hprod : ∀ (w : List (Fin k → Option Γ)) (p q : (Fin k → QU × Bool) × (Q → Bool)),
      nfaRun (wordComplNFA M_U M).step p w q ↔
      nfaRun (wordUnivNFA M_U k).step p.1 w q.1 ∧ q.2 = detRun p.2 w := by
    intro w
    induction w with
    | nil =>
      intro p q; simp only [detRun, List.foldl_nil, nfaRun]
      exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h |>.symm⟩, fun ⟨h1, h2⟩ => Prod.ext h1 h2.symm⟩
    | cons a rest ih =>
      intro p q
      simp only [detRun, List.foldl_cons]
      constructor
      · rintro ⟨r, ⟨h1, h2⟩, hr⟩
        rcases (ih r q).mp hr with ⟨hr1, hr2⟩
        exact ⟨⟨r.1, h1, hr1⟩, by rw [hr2, h2]⟩
      · rintro ⟨⟨r1, h1, hr1⟩, hq2⟩
        exact ⟨(r1, detStep p.2 a), ⟨h1, rfl⟩, (ih (r1, detStep p.2 a) q).mpr ⟨hr1, hq2⟩⟩
  rw [← wordUnivNFA_accepts_conv M_U z]
  constructor
  · rintro ⟨q0, qF, ⟨hu0, hd0⟩, ⟨huF, hnotF⟩, hrun⟩
    rcases (hprod (conv z) q0 qF).mp hrun with ⟨h1, h2⟩
    refine ⟨⟨q0.1, qF.1, hu0, huF, h1⟩, ?_⟩
    rintro ⟨m0, mF, hm0, hmF, hmRun⟩
    have hmem : qF.2 mF = true := by
      rw [h2, hdet_spec]
      exact ⟨m0, by rw [hd0]; exact decide_eq_true hm0, hmRun⟩
    exact hnotF mF hmem hmF
  · rintro ⟨⟨u0, uF, hu0, huF, huRun⟩, hnotM⟩
    let initX : Q → Bool := fun q => decide (M.init q)
    let finX : Q → Bool := detRun initX (conv z)
    refine ⟨(u0, initX), (uF, finX), ⟨hu0, rfl⟩, ⟨huF, fun r hr haccR => ?_⟩,
      (hprod (conv z) (u0, initX) (uF, finX)).mpr ⟨huRun, rfl⟩⟩
    rcases (hdet_spec (conv z) initX r).mp hr with ⟨m0, hm0, hmRun⟩
    exact hnotM ⟨m0, r, of_decide_eq_true hm0, haccR, hmRun⟩

/-- Synchronous intersection of two `k`-tape NFAs. -/
def wordAndNFA {Γ Q1 Q2 : Type v} {k : Nat} (M1 : SyncNFA Γ Q1 k) (M2 : SyncNFA Γ Q2 k) :
    SyncNFA Γ (Q1 × Q2) k where
  init := fun s => M1.init s.1 ∧ M2.init s.2
  step := fun p a q => M1.step p.1 a q.1 ∧ M2.step p.2 a q.2
  acc := fun s => M1.acc s.1 ∧ M2.acc s.2
  step_valid := fun _ _ _ h => M1.step_valid _ _ _ h.1
  sync := by
    rintro w ⟨q0, qF, hinit, hacc, hrun⟩
    have h1 : nfaRun M1.step q0.1 w qF.1 := by
      clear hinit hacc
      induction w generalizing q0 with
      | nil => exact congrArg Prod.fst hrun
      | cons a rest ih => rcases hrun with ⟨r, ⟨h, _⟩, hr⟩; exact ⟨r.1, h, ih r hr⟩
    exact M1.sync w ⟨q0.1, qF.1, hinit.1, hacc.1, h1⟩

theorem wordAndNFA_accepts {Γ Q1 Q2 : Type v} {k : Nat}
    (M1 : SyncNFA Γ Q1 k) (M2 : SyncNFA Γ Q2 k) (w : List (Fin k → Option Γ)) :
    (wordAndNFA M1 M2).Accepts w ↔ M1.Accepts w ∧ M2.Accepts w := by
  have hprod : ∀ (l : List (Fin k → Option Γ)) (p q : Q1 × Q2),
      nfaRun (wordAndNFA M1 M2).step p l q ↔ nfaRun M1.step p.1 l q.1 ∧ nfaRun M2.step p.2 l q.2 := by
    intro l
    induction l with
    | nil =>
      intro p q; simp [nfaRun]
      exact ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun ⟨h1, h2⟩ => Prod.ext h1 h2⟩
    | cons a rest ih =>
      intro p q
      constructor
      · rintro ⟨r, ⟨h1, h2⟩, hr⟩
        rcases (ih r q).mp hr with ⟨hr1, hr2⟩
        exact ⟨⟨r.1, h1, hr1⟩, ⟨r.2, h2, hr2⟩⟩
      · rintro ⟨⟨r1, h1, hr1⟩, ⟨r2, h2, hr2⟩⟩
        exact ⟨(r1, r2), ⟨h1, h2⟩, (ih (r1, r2) q).mpr ⟨hr1, hr2⟩⟩
  constructor
  · rintro ⟨q0, qF, h0, hF, hrun⟩
    rcases (hprod w q0 qF).mp hrun with ⟨h1, h2⟩
    exact ⟨⟨q0.1, qF.1, h0.1, hF.1, h1⟩, ⟨q0.2, qF.2, h0.2, hF.2, h2⟩⟩
  · rintro ⟨⟨p1, q1, hp1, hq1, hr1⟩, ⟨p2, q2, hp2, hq2, hr2⟩⟩
    exact ⟨(p1, p2), (q1, q2), ⟨hp1, hp2⟩, ⟨hq1, hq2⟩, (hprod w (p1, p2) (q1, q2)).mpr ⟨hr1, hr2⟩⟩

/-- Synchronous union of two `k`-tape NFAs. -/
def wordOrNFA {Γ Q1 Q2 : Type v} {k : Nat} (M1 : SyncNFA Γ Q1 k) (M2 : SyncNFA Γ Q2 k) :
    SyncNFA Γ (Q1 ⊕ Q2) k where
  init := fun s => match s with | .inl q => M1.init q | .inr q => M2.init q
  step := fun p a q => match p, q with
    | .inl p1, .inl q1 => M1.step p1 a q1
    | .inr p2, .inr q2 => M2.step p2 a q2
    | _, _ => False
  acc := fun s => match s with | .inl q => M1.acc q | .inr q => M2.acc q
  step_valid := by
    intro p a q h; cases p <;> cases q
    · exact M1.step_valid _ _ _ h
    · exact nomatch h
    · exact nomatch h
    · exact M2.step_valid _ _ _ h
  sync := by
    rintro w ⟨q0, qF, hinit, hacc, hrun⟩
    let orStep : (Q1 ⊕ Q2) → (Fin k → Option Γ) → (Q1 ⊕ Q2) → Prop :=
      fun p a q => match p, q with
        | .inl p1, .inl q1 => M1.step p1 a q1
        | .inr p2, .inr q2 => M2.step p2 a q2
        | _, _ => False
    cases q0 with
    | inl p1 =>
      have hstay : ∀ l (p : Q1) (q : Q1 ⊕ Q2),
          nfaRun orStep (.inl p) l q → ∃ q1, q = .inl q1 ∧ nfaRun M1.step p l q1 := by
        intro l; induction l with
        | nil => intro p q h; exact ⟨p, h.symm, rfl⟩
        | cons a rest ih =>
          intro p q ⟨r, hr, hrest⟩
          cases r with
          | inl r1 => rcases ih r1 q hrest with ⟨q1, rfl, h1⟩; exact ⟨q1, rfl, ⟨r1, hr, h1⟩⟩
          | inr _ => exact nomatch hr
      rcases hstay w p1 qF hrun with ⟨q1, rfl, h1⟩
      exact M1.sync w ⟨p1, q1, hinit, hacc, h1⟩
    | inr p2 =>
      have hstay : ∀ l (p : Q2) (q : Q1 ⊕ Q2),
          nfaRun orStep (.inr p) l q → ∃ q2, q = .inr q2 ∧ nfaRun M2.step p l q2 := by
        intro l; induction l with
        | nil => intro p q h; exact ⟨p, h.symm, rfl⟩
        | cons a rest ih =>
          intro p q ⟨r, hr, hrest⟩
          cases r with
          | inr r2 => rcases ih r2 q hrest with ⟨q2, rfl, h2⟩; exact ⟨q2, rfl, ⟨r2, hr, h2⟩⟩
          | inl _ => exact nomatch hr
      rcases hstay w p2 qF hrun with ⟨q2, rfl, h2⟩
      exact M2.sync w ⟨p2, q2, hinit, hacc, h2⟩

theorem wordOrNFA_accepts {Γ Q1 Q2 : Type v} {k : Nat}
    (M1 : SyncNFA Γ Q1 k) (M2 : SyncNFA Γ Q2 k) (w : List (Fin k → Option Γ)) :
    (wordOrNFA M1 M2).Accepts w ↔ M1.Accepts w ∨ M2.Accepts w := by
  have hl : ∀ l (p q : Q1), nfaRun M1.step p l q → nfaRun (wordOrNFA M1 M2).step (.inl p) l (.inl q) := by
    intro l; induction l with
    | nil => intro p q h; exact congrArg Sum.inl h
    | cons a rest ih => intro p q ⟨r, h, hr⟩; exact ⟨.inl r, h, ih r q hr⟩
  have hr : ∀ l (p q : Q2), nfaRun M2.step p l q → nfaRun (wordOrNFA M1 M2).step (.inr p) l (.inr q) := by
    intro l; induction l with
    | nil => intro p q h; exact congrArg Sum.inr h
    | cons a rest ih => intro p q ⟨r, h, hr⟩; exact ⟨.inr r, h, ih r q hr⟩
  constructor
  · rintro ⟨q0, qF, h0, hF, hrun⟩
    cases q0 with
    | inl p1 =>
      have hstay : ∀ l (p : Q1) (q : Q1 ⊕ Q2),
          nfaRun (wordOrNFA M1 M2).step (.inl p) l q → ∃ q1, q = .inl q1 ∧ nfaRun M1.step p l q1 := by
        intro l; induction l with
        | nil => intro p q h; exact ⟨p, h.symm, rfl⟩
        | cons a rest ih =>
          intro p q ⟨r, hst, hrest⟩
          dsimp only [wordOrNFA] at hst
          cases r with
          | inl r1 => rcases ih r1 q hrest with ⟨q1, rfl, h1⟩; exact ⟨q1, rfl, ⟨r1, hst, h1⟩⟩
          | inr _ => exact nomatch hst
      rcases hstay w p1 qF hrun with ⟨q1, rfl, h1⟩
      exact Or.inl ⟨p1, q1, h0, hF, h1⟩
    | inr p2 =>
      have hstay : ∀ l (p : Q2) (q : Q1 ⊕ Q2),
          nfaRun (wordOrNFA M1 M2).step (.inr p) l q → ∃ q2, q = .inr q2 ∧ nfaRun M2.step p l q2 := by
        intro l; induction l with
        | nil => intro p q h; exact ⟨p, h.symm, rfl⟩
        | cons a rest ih =>
          intro p q ⟨r, hst, hrest⟩
          dsimp only [wordOrNFA] at hst
          cases r with
          | inr r2 => rcases ih r2 q hrest with ⟨q2, rfl, h2⟩; exact ⟨q2, rfl, ⟨r2, hst, h2⟩⟩
          | inl _ => exact nomatch hst
      rcases hstay w p2 qF hrun with ⟨q2, rfl, h2⟩
      exact Or.inr ⟨p2, q2, h0, hF, h2⟩
  · rintro (⟨p1, q1, h0, hF, h1⟩ | ⟨p2, q2, h0, hF, h2⟩)
    · exact ⟨.inl p1, .inl q1, h0, hF, hl w p1 q1 h1⟩
    · exact ⟨.inr p2, .inr q2, h0, hF, hr w p2 q2 h2⟩

/-- Synchronous empty-language NFA (for `⊥`). -/
def wordBotNFA (Γ : Type v) (k : Nat) : SyncNFA Γ PUnit k where
  init := fun _ => False
  step := fun _ _ _ => False
  acc := fun _ => False
  step_valid := fun _ _ _ h => nomatch h
  sync := fun _ ⟨_, _, h, _, _⟩ => nomatch h

/-- Synchronous equality NFA (`y_i = y_j`) intersected with `U^k`. -/
def wordEqNFA {Γ QU : Type v} (M_U : SyncNFA Γ QU 1) {k : Nat} (i j : Fin k) :
    SyncNFA Γ (Fin k → QU × Bool) k where
  init := (wordUnivNFA M_U k).init
  step := fun p a q => (wordUnivNFA M_U k).step p a q ∧ a i = a j
  acc := (wordUnivNFA M_U k).acc
  step_valid := fun _ _ _ h => (wordUnivNFA M_U k).step_valid _ _ _ h.1
  sync := by
    rintro w ⟨q0, qF, h0, hF, hrun⟩
    have h1 : nfaRun (wordUnivNFA M_U k).step q0 w qF := by
      clear h0 hF
      induction w generalizing q0 with
      | nil => exact hrun
      | cons a rest ih => rcases hrun with ⟨r, ⟨h, _⟩, hr⟩; exact ⟨r, h, ih r hr⟩
    exact (wordUnivNFA M_U k).sync w ⟨q0, qF, h0, hF, h1⟩

theorem wordEqNFA_accepts_conv {Γ QU : Type v} (M_U : SyncNFA Γ QU 1) {k : Nat}
    (i j : Fin k) (z : Fin k → List Γ) :
    (wordEqNFA M_U i j).Accepts (conv z) ↔ (∀ l, M_U.Accepts (conv1 (z l))) ∧ z i = z j := by
  have hrun_eq : ∀ (w : List (Fin k → Option Γ)) (p q : Fin k → QU × Bool),
      nfaRun (wordEqNFA M_U i j).step p w q ↔
      nfaRun (wordUnivNFA M_U k).step p w q ∧ ∀ a ∈ w, a i = a j := by
    intro w
    induction w with
    | nil => intro p q; simp [nfaRun]
    | cons a rest ih =>
      intro p q
      constructor
      · rintro ⟨r, ⟨h1, heq⟩, hr⟩
        rcases (ih r q).mp hr with ⟨hr1, hrest⟩
        exact ⟨⟨r, h1, hr1⟩, fun b hb => (List.mem_cons.mp hb).elim (fun h => h ▸ heq) (hrest b)⟩
      · rintro ⟨⟨r, h1, hr1⟩, hall⟩
        exact ⟨r, ⟨h1, hall a List.mem_cons_self⟩,
          (ih r q).mpr ⟨hr1, fun b hb => hall b (List.mem_cons_of_mem a hb)⟩⟩
  rw [← wordUnivNFA_accepts_conv M_U z]
  constructor
  · rintro ⟨q0, qF, h0, hF, hrun⟩
    rcases (hrun_eq (conv z) q0 qF).mp hrun with ⟨hu, hall⟩
    refine ⟨⟨q0, qF, h0, hF, hu⟩, ?_⟩
    apply List.ext_getElem?
    intro t
    by_cases ht : t < maxLen z
    · have hmem : (fun l => (z l)[t]?) ∈ conv z := by
        simp only [conv, List.mem_map, List.mem_range]; exact ⟨t, ht, rfl⟩
      exact hall _ hmem
    · have hi : (z i).length ≤ t := Nat.le_trans (le_maxLen z i) (Nat.le_of_not_lt ht)
      have hj : (z j).length ≤ t := Nat.le_trans (le_maxLen z j) (Nat.le_of_not_lt ht)
      rw [List.getElem?_eq_none hi, List.getElem?_eq_none hj]
  · rintro ⟨⟨q0, qF, h0, hF, hu⟩, heq⟩
    refine ⟨q0, qF, h0, hF, (hrun_eq (conv z) q0 qF).mpr ⟨hu, ?_⟩⟩
    intro a ha
    simp only [conv, List.mem_map, List.mem_range] at ha
    rcases ha with ⟨t, _, rfl⟩
    dsimp only; rw [heq]

/-- Same-state-set `∃` elimination for synchronous `(k+1)`-tape NFAs (Klimmer–Kuske–Pfau Lemma 4.5). -/
def padEmpty1 {Γ : Type v} (k : Nat) (s : List Γ) : Fin (k + 1) → List Γ :=
  fun i => if i.val < k then [] else s

def overlay1 {Γ : Type v} {k : Nat} :
    List (Fin k → Option Γ) → List (Option Γ) → List (Fin (k + 1) → Option Γ)
  | [], _ => []
  | _, [] => []
  | a :: win, c :: cs => snoc1 a c :: overlay1 win cs

theorem overlay1_length {Γ : Type v} {k : Nat} :
    ∀ (win : List (Fin k → Option Γ)) (cs : List (Option Γ)),
      cs.length = win.length → (overlay1 win cs).length = win.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: rest, _ :: cs', h => by
    simp only [overlay1, List.length_cons]
    exact congrArg Nat.succ (overlay1_length rest cs' (Nat.succ.inj h))

theorem overlay1_getElem? {Γ : Type v} {k : Nat} :
    ∀ (win : List (Fin k → Option Γ)) (cs : List (Option Γ)) (t : Nat)
      (h1 : t < win.length) (h2 : t < cs.length),
      (overlay1 win cs)[t]? = some (snoc1 (win[t]'h1) (cs[t]'h2))
  | [], _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h2 => absurd h2 (Nat.not_lt_zero _)
  | _ :: _, _ :: _, 0, _, _ => rfl
  | _ :: rest, _ :: cs', t + 1, h1, h2 =>
    overlay1_getElem? rest cs' t (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)

@[reducible] def wordExistsNFA {Γ Q : Type v} {k : Nat} (M : SyncNFA Γ Q (k + 1)) : SyncNFA Γ Q k where
  init := M.init
  step := fun p a q => ValidLetter a ∧ ∃ c : Option Γ, M.step p (snoc1 a c) q
  acc := fun q => ∃ s : List Γ, M.AcceptsFrom q (conv (padEmpty1 k s))
  step_valid := fun _ _ _ h => h.1
  sync := by
    rintro win ⟨q0, qStar, h0, ⟨s, qF, hF, hsuf⟩, hrun⟩
    have hlift : ∀ (l : List (Fin k → Option Γ)) (p q : Q),
        nfaRun (fun p a q => ValidLetter a ∧ ∃ c : Option Γ, M.step p (snoc1 a c) q) p l q →
        (∀ a ∈ l, ValidLetter a) ∧ ∃ cs : List (Option Γ), cs.length = l.length ∧ nfaRun M.step p (overlay1 l cs) q := by
      intro l; induction l with
      | nil => intro p q h; exact ⟨fun _ hm => (nomatch hm), [], rfl, h⟩
      | cons a rest ih =>
        intro p q ⟨r, ⟨hva, c, hst⟩, hr⟩
        rcases ih r q hr with ⟨hvr, cs, hlen, hrun'⟩
        exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hva) (hvr x),
          c :: cs, by simp [hlen], ⟨r, hst, hrun'⟩⟩
    rcases hlift win q0 qStar hrun with ⟨hval, cs, hlen, hrunM⟩
    have haccM : M.Accepts (overlay1 win cs ++ conv (padEmpty1 k s)) :=
      ⟨q0, qF, h0, hF, nfaRun_append.mpr ⟨qStar, hrunM, hsuf⟩⟩
    rcases M.sync _ haccM with ⟨ws, hconv⟩
    let z : Fin k → List Γ := fun i => ws ⟨i.val, by omega⟩
    have hovLen : (overlay1 win cs).length = win.length := overlay1_length win cs hlen
    have hgetLt : ∀ t (ht : t < win.length) (i : Fin k), (z i)[t]? = win[t] i := by
      intro t ht i
      have htot : t < (overlay1 win cs ++ conv (padEmpty1 k s)).length := by
        rw [List.length_append, hovLen]; omega
      have h1 := congrArg (fun l => l[t]?) hconv
      rw [List.getElem?_append_left (by rw [hovLen]; exact ht),
          overlay1_getElem? win cs t ht (by omega)] at h1
      have htot' : t < (conv ws).length := by rw [← hconv]; exact htot
      rw [conv_length] at htot'
      have hR : (conv ws)[t]? = some (fun j => (ws j)[t]?) := by
        rw [conv, List.getElem?_map, List.getElem?_range htot']; rfl
      rw [hR] at h1
      simp only [Option.some.injEq] at h1
      have hi := congrFun h1 ⟨i.val, by omega⟩
      simp only [snoc1, dite_pos i.isLt] at hi
      exact hi.symm
    have hgetGe : ∀ t, win.length ≤ t → ∀ i : Fin k, (z i)[t]? = none := by
      intro t ht i
      by_cases htot : t < (conv ws).length
      · have h1 := congrArg (fun l => l[t]?) hconv
        have htotL : t < (overlay1 win cs ++ conv (padEmpty1 k s)).length := by rw [hconv]; exact htot
        rw [List.getElem?_eq_getElem htotL, List.getElem_append_right (by rw [hovLen]; exact ht)] at h1
        rw [conv_length] at htot
        have hR : (conv ws)[t]? = some (fun j => (ws j)[t]?) := by
          rw [conv, List.getElem?_map, List.getElem?_range htot]; rfl
        rw [hR] at h1
        simp only [Option.some.injEq] at h1
        have hi := congrFun h1 ⟨i.val, by omega⟩
        rw [conv_getElem _ (by rw [List.length_append, hovLen] at htotL; omega)] at hi
        dsimp only [padEmpty1] at hi
        rw [ite_pos i.isLt] at hi
        simpa using hi.symm
      · rw [conv_length] at htot
        exact List.getElem?_eq_none (Nat.le_trans (le_maxLen ws ⟨i.val, by omega⟩) (Nat.le_of_not_lt htot))
    have hmax : maxLen z = win.length := by
      apply Nat.le_antisymm
      · apply maxLen_le; intro i
        exact Classical.byContradiction fun hgt =>
          Option.some_ne_none _ (by
            have h := hgetGe win.length (Nat.le_refl _) i
            rw [List.getElem?_eq_getElem (Nat.lt_of_not_ge hgt)] at h; exact h)
      · cases hw : win.length with
        | zero => exact Nat.zero_le _
        | succ m =>
          have hm : m < win.length := by omega
          rcases hval (win[m]'hm) (List.getElem_mem hm) with ⟨i, hi⟩
          rw [← hgetLt m hm i] at hi
          have hlti : m < (z i).length :=
            Classical.byContradiction fun hge => hi (List.getElem?_eq_none (Nat.le_of_not_lt hge))
          have := le_maxLen z i; omega
    refine ⟨z, ?_⟩
    apply List.ext_getElem?
    intro t
    by_cases ht : t < win.length
    · rw [List.getElem?_eq_getElem ht, conv, List.getElem?_map, List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.some.injEq]; funext i; exact (hgetLt t ht i).symm
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt ht),
          List.getElem?_eq_none (by rw [conv_length, hmax]; exact Nat.le_of_not_lt ht)]

theorem wordExistsNFA_accepts_conv {Γ Q : Type v} {k : Nat}
    (M : SyncNFA Γ Q (k + 1)) (z : Fin k → List Γ) :
    (wordExistsNFA M).Accepts (conv z) ↔
      ∃ u : List Γ, M.Accepts (conv (snoc1 z u)) := by
  have hmax1 : ∀ u : List Γ, maxLen (snoc1 z u) = max (maxLen z) u.length := by
    intro u
    apply Nat.le_antisymm
    · apply maxLen_le; intro i; dsimp only [snoc1]
      by_cases h : i.val < k
      · rw [dite_pos h]; exact Nat.le_trans (le_maxLen z ⟨i.val, h⟩) (Nat.le_max_left _ _)
      · rw [dite_neg h]; exact Nat.le_max_right _ _
    · apply Nat.max_le.mpr
      exact ⟨maxLen_le z _ (fun i => by
        have h := le_maxLen (snoc1 z u) ⟨i.val, by omega⟩
        simp [snoc1, i.isLt] at h; exact h),
        by have h := le_maxLen (snoc1 z u) ⟨k, by omega⟩
           simp [snoc1] at h; exact h⟩
  have hconv_split : ∀ u : List Γ,
      conv (snoc1 z u) =
      overlay1 (conv z) ((List.range (maxLen z)).map (fun t => u[t]?)) ++
      conv (padEmpty1 k (u.drop (maxLen z))) := by
    intro u
    let L := maxLen z
    let cs := (List.range L).map (fun t => u[t]?)
    have hovLen : (overlay1 (conv z) cs).length = L := by
      rw [overlay1_length (conv z) cs (by simp [cs, conv_length, L]), conv_length]
    have hpadLen : maxLen (padEmpty1 k (u.drop L)) = (u.drop L).length := by
      apply Nat.le_antisymm
      · apply maxLen_le; intro i; dsimp only [padEmpty1]
        by_cases h : i.val < k
        · rw [ite_pos h]; exact Nat.zero_le _
        · rw [ite_neg h]; exact Nat.le_refl _
      · have h := le_maxLen (padEmpty1 k (u.drop L)) ⟨k, by omega⟩
        simp [padEmpty1] at h; rw [List.length_drop]; omega
    have htotLen : maxLen (snoc1 z u) = L + (u.drop L).length := by
      rw [hmax1 u, List.length_drop]; omega
    apply List.ext_getElem?
    intro t
    by_cases ht1 : t < L
    · have htTot : t < maxLen (snoc1 z u) := by omega
      rw [conv, List.getElem?_map, List.getElem?_range htTot,
          List.getElem?_append_left (by rw [hovLen]; exact ht1),
          overlay1_getElem? (conv z) cs t (by rw [conv_length]; exact ht1) (by simp [cs, ht1])]
      simp only [Option.map_some, Option.some.injEq]
      funext i; dsimp only [snoc1]
      by_cases hi : i.val < k
      · rw [dite_pos hi, dite_pos hi, conv_getElem z (by rw [conv_length]; exact ht1)]
      · rw [dite_neg hi, dite_neg hi]; simp [cs]
    · by_cases ht2 : t < L + (u.drop L).length
      · have htTot : t < maxLen (snoc1 z u) := by omega
        rw [conv, List.getElem?_map, List.getElem?_range htTot,
            List.getElem?_append_right (by rw [hovLen]; omega), hovLen]
        rw [conv, List.getElem?_map, List.getElem?_range (by rw [hpadLen]; omega)]
        simp only [Option.map_some, Option.some.injEq]
        funext i; dsimp only [snoc1, padEmpty1]
        by_cases hi : i.val < k
        · rw [dite_pos hi, ite_pos hi]
          exact List.getElem?_eq_none (Nat.le_trans (le_maxLen z ⟨i.val, hi⟩) (Nat.le_of_not_lt ht1))
        · rw [dite_neg hi, ite_neg hi, List.getElem?_drop]
          congr 1; omega
      · rw [List.getElem?_eq_none (by rw [conv_length, htotLen]; omega),
            List.getElem?_eq_none (by rw [List.length_append, hovLen, conv_length, hpadLen]; omega)]
  have hlift_iff : ∀ (win : List (Fin k → Option Γ)) (p q : Q),
      nfaRun (wordExistsNFA M).step p win q ↔
      (∀ a ∈ win, ValidLetter a) ∧ ∃ cs : List (Option Γ), cs.length = win.length ∧ nfaRun M.step p (overlay1 win cs) q := by
    intro win; induction win with
    | nil =>
      intro p q; constructor
      · intro h; exact ⟨fun _ hm => (nomatch hm), [], rfl, h⟩
      · rintro ⟨_, cs, hlen, hrun⟩; cases cs with | nil => exact hrun | cons _ _ => simp at hlen
    | cons a rest ih =>
      intro p q; constructor
      · rintro ⟨r, hst0, hr⟩
        dsimp only [wordExistsNFA] at hst0
        rcases hst0 with ⟨hva, c, hst⟩
        rcases (ih r q).mp hr with ⟨hvr, cs, hlen, hrun⟩
        exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hva) (hvr x),
          c :: cs, by simp [hlen], ⟨r, hst, hrun⟩⟩
      · rintro ⟨hval, cs, hlen, hrun⟩
        cases cs with
        | nil => simp at hlen
        | cons c cs' =>
          rcases hrun with ⟨r, hst, hrun'⟩
          refine ⟨r, ?_, (ih r q).mpr ⟨fun x hx => hval x (List.mem_cons_of_mem a hx), cs', Nat.succ.inj hlen, hrun'⟩⟩
          exact ⟨hval a List.mem_cons_self, c, hst⟩
  constructor
  · rintro ⟨q0, qStar, h0, haccStar, hrun⟩
    dsimp only [wordExistsNFA] at haccStar
    rcases haccStar with ⟨s, qF, hF, hsuf⟩
    rcases (hlift_iff (conv z) q0 qStar).mp hrun with ⟨_, cs, hlen, hrunM⟩
    have haccM : M.Accepts (overlay1 (conv z) cs ++ conv (padEmpty1 k s)) :=
      ⟨q0, qF, h0, hF, nfaRun_append.mpr ⟨qStar, hrunM, hsuf⟩⟩
    rcases M.sync _ haccM with ⟨ws, hconv⟩
    have hwsEq : ws = snoc1 z (ws ⟨k, by omega⟩) := by
      funext i; dsimp only [snoc1]
      by_cases hi : i.val < k
      · rw [dite_pos hi]
        apply List.ext_getElem?
        intro t
        have hovLen : (overlay1 (conv z) cs).length = maxLen z := by
          rw [overlay1_length (conv z) cs hlen, conv_length]
        by_cases ht : t < maxLen z
        · have htot : t < (overlay1 (conv z) cs ++ conv (padEmpty1 k s)).length := by
            rw [List.length_append, hovLen]; omega
          have h1 := congrArg (fun l => l[t]?) hconv
          rw [List.getElem?_append_left (by rw [hovLen]; exact ht),
              overlay1_getElem? (conv z) cs t (by rw [conv_length]; exact ht) (by rw [hlen, conv_length]; exact ht)] at h1
          have htot' : t < maxLen ws := by rw [← conv_length, ← hconv]; exact htot
          have hR : (conv ws)[t]? = some (fun j => (ws j)[t]?) := by
            rw [conv, List.getElem?_map, List.getElem?_range htot']; rfl
          rw [hR] at h1
          simp only [Option.some.injEq] at h1
          have hgi := congrFun h1 i
          simp only [snoc1, dite_pos hi] at hgi
          rw [conv_getElem z (by rw [conv_length]; exact ht)] at hgi
          exact hgi.symm
        · have hzNone : (z ⟨i.val, hi⟩)[t]? = none :=
            List.getElem?_eq_none (Nat.le_trans (le_maxLen z ⟨i.val, hi⟩) (Nat.le_of_not_lt ht))
          rw [hzNone]
          by_cases htot : t < (conv ws).length
          · have h1 := congrArg (fun l => l[t]?) hconv
            have htotL : t < (overlay1 (conv z) cs ++ conv (padEmpty1 k s)).length := by rw [hconv]; exact htot
            rw [List.getElem?_eq_getElem htotL, List.getElem_append_right (by rw [hovLen]; omega)] at h1
            rw [conv_length] at htot
            have hR : (conv ws)[t]? = some (fun j => (ws j)[t]?) := by
              rw [conv, List.getElem?_map, List.getElem?_range htot]; rfl
            rw [hR] at h1
            simp only [Option.some.injEq] at h1
            have hgi := congrFun h1 i
            rw [conv_getElem _ (by rw [List.length_append, hovLen] at htotL; omega)] at hgi
            dsimp only [padEmpty1] at hgi; rw [ite_pos hi] at hgi; simpa using hgi.symm
          · rw [conv_length] at htot
            exact List.getElem?_eq_none (Nat.le_trans (le_maxLen ws i) (Nat.le_of_not_lt htot))
      · rw [dite_neg hi]
        congr 1; apply Fin.ext; dsimp; have := i.isLt; omega
    rw [hwsEq] at hconv
    rw [hconv] at haccM
    exact ⟨ws ⟨k, by omega⟩, haccM⟩
  · rintro ⟨u, q0, qF, h0, hF, hrun⟩
    rw [hconv_split u] at hrun
    rcases nfaRun_append.mp hrun with ⟨qMid, h1, h2⟩
    refine ⟨q0, qMid, h0, ?_, ?_⟩
    · exact ⟨u.drop (maxLen z), qF, hF, h2⟩
    · exact (hlift_iff (conv z) q0 qMid).mpr
        ⟨conv_validLetters z, (List.range (maxLen z)).map (fun t => u[t]?),
         by simp [conv_length], h1⟩

/-- Same-state-set `∃∞` elimination on finite words (`wordInfNFA`). -/
@[reducible] def wordInfNFA {Γ Q : Type v} {k : Nat} (M : SyncNFA Γ Q (k + 1)) : SyncNFA Γ Q k where
  init := M.init
  step := fun p a q => ValidLetter a ∧ ∃ c : Γ, M.step p (snoc1 a (some c)) q
  acc := fun q => ExistsInf (List Γ) (fun s => M.AcceptsFrom q (conv (padEmpty1 k s)))
  step_valid := fun _ _ _ h => h.1
  sync := by
    rintro win ⟨q0, qStar, h0, ⟨s, _, hs⟩, hrun⟩
    have hEx : nfaRun (wordExistsNFA M).step q0 win qStar := by
      clear h0 hs
      induction win generalizing q0 with
      | nil => exact hrun
      | cons a rest ih =>
        rcases hrun with ⟨r, ⟨hva, c, hst⟩, hr⟩
        refine ⟨r, ?_, ih r hr⟩
        exact ⟨hva, some c, hst⟩
    refine (wordExistsNFA M).sync win ⟨q0, qStar, h0, ?_, hEx⟩
    exact ⟨s 0, hs 0⟩

theorem wordInfNFA_accepts_conv {Γ Q : Type v} [FinType Γ] [FinType Q] {k : Nat}
    (M : SyncNFA Γ Q (k + 1)) (z : Fin k → List Γ) :
    (wordInfNFA M).Accepts (conv z) ↔
      ExistsInf (List Γ) (fun u => M.Accepts (conv (snoc1 z u))) := by
  have hlift : ∀ (win : List (Fin k → Option Γ)) (p q : Q),
      nfaRun (wordInfNFA M).step p win q ↔
      (∀ a ∈ win, ValidLetter a) ∧ ∃ w : List Γ, w.length = win.length ∧
        nfaRun M.step p (overlay1 win (w.map some)) q := by
    intro win; induction win with
    | nil =>
      intro p q; constructor
      · intro h; exact ⟨fun _ hm => (nomatch hm), [], rfl, h⟩
      · rintro ⟨_, w, hw, hrun⟩; cases w with | nil => exact hrun | cons _ _ => simp at hw
    | cons a rest ih =>
      intro p q; constructor
      · rintro ⟨r, hst0, hr⟩
        dsimp only [wordInfNFA] at hst0
        rcases hst0 with ⟨hva, c, hst⟩
        rcases (ih r q).mp hr with ⟨hvr, w, hw, hrun⟩
        exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hva) (hvr x),
          c :: w, by simp [hw], ⟨r, hst, hrun⟩⟩
      · rintro ⟨hval, w, hw, hrun⟩
        cases w with
        | nil => simp at hw
        | cons c w' =>
          rcases hrun with ⟨r, hst, hrun'⟩
          refine ⟨r, ?_, (ih r q).mpr ⟨fun x hx => hval x (List.mem_cons_of_mem a hx), w', Nat.succ.inj hw, hrun'⟩⟩
          exact ⟨hval a List.mem_cons_self, c, hst⟩
  have hconv_app : ∀ (w s : List Γ), w.length = maxLen z →
      conv (snoc1 z (w ++ s)) = overlay1 (conv z) (w.map some) ++ conv (padEmpty1 k s) := by
    intro w s hw
    let L := maxLen z
    have hmax1 : maxLen (snoc1 z (w ++ s)) = L + s.length := by
      apply Nat.le_antisymm
      · apply maxLen_le; intro i; dsimp only [snoc1]
        by_cases h : i.val < k
        · rw [dite_pos h]; exact Nat.le_trans (le_maxLen z ⟨i.val, h⟩) (Nat.le_add_right L _)
        · rw [dite_neg h, List.length_append, hw]; exact Nat.le_refl _
      · have h := le_maxLen (snoc1 z (w ++ s)) ⟨k, by omega⟩
        simp [snoc1, List.length_append, hw] at h; exact h
    have hovLen : (overlay1 (conv z) (w.map some)).length = L := by
      rw [overlay1_length (conv z) (w.map some) (by simp [conv_length, hw]), conv_length]
    have hpadLen : maxLen (padEmpty1 k s) = s.length := by
      apply Nat.le_antisymm
      · apply maxLen_le; intro i; dsimp only [padEmpty1]
        by_cases h : i.val < k; rw [ite_pos h]; exact Nat.zero_le _; rw [ite_neg h]; exact Nat.le_refl _
      · have h := le_maxLen (padEmpty1 k s) ⟨k, by omega⟩; simp [padEmpty1] at h; exact h
    apply List.ext_getElem?
    intro t
    by_cases ht1 : t < L
    · rw [conv, List.getElem?_map, List.getElem?_range (by omega),
          List.getElem?_append_left (by rw [hovLen]; exact ht1),
          overlay1_getElem? (conv z) (w.map some) t (by rw [conv_length]; exact ht1) (by simp [hw]; exact ht1)]
      simp only [Option.map_some, Option.some.injEq]
      funext i; dsimp only [snoc1]
      by_cases hi : i.val < k
      · rw [dite_pos hi, dite_pos hi, conv_getElem z (by rw [conv_length]; exact ht1)]
      · rw [dite_neg hi, dite_neg hi, List.getElem?_append_left (by omega),
            List.getElem?_eq_getElem (by omega : t < w.length)]
        simp
    · by_cases ht2 : t < L + s.length
      · rw [conv, List.getElem?_map, List.getElem?_range (by omega),
            List.getElem?_append_right (by rw [hovLen]; omega), hovLen,
            conv, List.getElem?_map, List.getElem?_range (by rw [hpadLen]; omega)]
        simp only [Option.map_some, Option.some.injEq]
        funext i; dsimp only [snoc1, padEmpty1]
        by_cases hi : i.val < k
        · rw [dite_pos hi, ite_pos hi]
          exact List.getElem?_eq_none (Nat.le_trans (le_maxLen z ⟨i.val, hi⟩) (Nat.le_of_not_lt ht1))
        · rw [dite_neg hi, ite_neg hi, List.getElem?_append_right (by omega), hw]
      · rw [List.getElem?_eq_none (by rw [conv_length, hmax1]; omega),
            List.getElem?_eq_none (by rw [List.length_append, hovLen, conv_length, hpadLen]; omega)]
  constructor
  · rintro ⟨q0, qStar, h0, haccStar, hrun⟩
    dsimp only [wordInfNFA] at haccStar
    rcases haccStar with ⟨s, hinj, hs⟩
    rcases (hlift (conv z) q0 qStar).mp hrun with ⟨_, w, hw, hrunM⟩
    have hwL : w.length = maxLen z := by simpa [conv_length] using hw
    refine ⟨fun i => w ++ s i, fun i j hij => hinj (List.append_cancel_left hij), fun i => ?_⟩
    rcases hs i with ⟨qF, hF, hsuf⟩
    refine ⟨q0, qF, h0, hF, ?_⟩
    rw [hconv_app w (s i) hwL]
    exact nfaRun_append.mpr ⟨qStar, hrunM, hsuf⟩
  · rintro ⟨u, hinj, hu⟩
    let L := maxLen z
    have hgeL : ∀ N, ∃ n ≥ N, L ≤ (u n).length := fun N =>
      Classical.byContradiction fun h => by
        have hall : ∀ n ≥ N, (u n).length < L := fun n hn =>
          Nat.lt_of_not_ge fun hge => h ⟨n, hn, hge⟩
        let enc : Nat → Fin L × (Fin L → Option Γ) := fun n =>
          (⟨(u (N + n)).length, hall (N + n) (Nat.le_add_right N n)⟩,
           fun i : Fin L => (u (N + n))[i.val]?)
        apply not_injective_of_finType enc
        intro a b hab
        have hgetEq : ∀ i : Fin L, (u (N + a))[i.val]? = (u (N + b))[i.val]? :=
          fun i => congrFun (congrArg Prod.snd hab) i
        have huEq : u (N + a) = u (N + b) := by
          apply List.ext_getElem?
          intro t
          by_cases ht : t < L
          · exact hgetEq ⟨t, ht⟩
          · rw [List.getElem?_eq_none (Nat.le_trans (Nat.le_of_lt (hall (N + a) (Nat.le_add_right N a))) (Nat.le_of_not_lt ht)),
                List.getElem?_eq_none (Nat.le_trans (Nat.le_of_lt (hall (N + b) (Nat.le_add_right N b))) (Nat.le_of_not_lt ht))]
        have := hinj huEq; omega
    rcases strictMono_of_unbounded (fun n => L ≤ (u n).length) hgeL with ⟨sub1, hsub1_mono, hsub1_ge⟩
    let pref : Nat → {l : List Γ // l.length = L} := fun n =>
      ⟨(u (sub1 n)).take L, by rw [List.length_take, Nat.min_eq_left (hsub1_ge n)]⟩
    rcases pigeonhole_subseq pref with ⟨⟨w, hw⟩, sub2, hsub2_mono, hsub2_pref⟩
    let idx : Nat → Nat := fun n => sub1 (sub2 n)
    have hidx_mono : StrictMonoNat idx := hsub1_mono.comp hsub2_mono
    let s : Nat → List Γ := fun n => (u (idx n)).drop L
    have hu_split : ∀ n, u (idx n) = w ++ s n := fun n => by
      have htake : (u (idx n)).take L = w := congrArg Subtype.val (hsub2_pref n)
      rw [← htake]; exact (List.take_append_drop L (u (idx n))).symm
    have hs_inj : Function.Injective s := fun a b hab =>
      hidx_mono.inj a b (hinj (by rw [hu_split a, hu_split b, hab]))
    have hsplit : ∀ n, ∃ q0 qMid qF, M.init q0 ∧ M.acc qF ∧
        nfaRun M.step q0 (overlay1 (conv z) (w.map some)) qMid ∧
        nfaRun M.step qMid (conv (padEmpty1 k (s n))) qF := by
      intro n
      rcases hu (idx n) with ⟨q0, qF, h0, hF, hrun⟩
      rw [hu_split n, hconv_app w (s n) hw] at hrun
      rcases nfaRun_append.mp hrun with ⟨qMid, h1, h2⟩
      exact ⟨q0, qMid, qF, h0, hF, h1, h2⟩
    let qMidOf : Nat → Q × Q := fun n =>
      (Classical.choose (hsplit n), Classical.choose (Classical.choose_spec (hsplit n)))
    rcases pigeonhole_subseq qMidOf with ⟨⟨q0Star, qStar⟩, sub3, hsub3_mono, hsub3_eq⟩
    have hspec : ∀ n, M.init q0Star ∧
        nfaRun M.step q0Star (overlay1 (conv z) (w.map some)) qStar ∧
        M.AcceptsFrom qStar (conv (padEmpty1 k (s (sub3 n)))) := by
      intro n
      have heq := hsub3_eq n
      have hq0 : Classical.choose (hsplit (sub3 n)) = q0Star := congrArg Prod.fst heq
      have hqm : Classical.choose (Classical.choose_spec (hsplit (sub3 n))) = qStar := congrArg Prod.snd heq
      rcases Classical.choose_spec (Classical.choose_spec (hsplit (sub3 n))) with ⟨qF, h0, hF, h1, h2⟩
      rw [hqm] at h1 h2
      rw [hq0] at h0 h1
      exact ⟨h0, h1, qF, hF, h2⟩
    refine ⟨q0Star, qStar, (hspec 0).1, ?_,
      (hlift (conv z) q0Star qStar).mpr ⟨conv_validLetters z, w, by simpa [conv_length] using hw, (hspec 0).2.1⟩⟩
    exact ⟨fun n => s (sub3 n), fun a b hab => hsub3_mono.inj a b (hs_inj hab), fun n => (hspec n).2.2⟩

/-- **End-to-End Full-Formula Compilation Theorem for Word-Automatic Structures**:
    For ANY injective word-automatic presentation `P` and ANY full formula `φ : Formula arity k`
    in `FO[∃, ∃∞, ∃^ram]` (arbitrary alternation depth!), there exists a finite-state synchronous
    `k`-tape NFA `M` recognizing `{(z_1,...,z_k) ∈ U^k | S(P) ⊨ φ(z_1,...,z_k)}`. -/
def NoUncMod {τ : Type u} {arity : τ → Nat} : {k : Nat} → Formula arity k → Prop
  | _, .bot => True
  | _, .eq _ _ => True
  | _, .rel _ _ => True
  | _, .or φ ψ => NoUncMod φ ∧ NoUncMod ψ
  | _, .and φ ψ => NoUncMod φ ∧ NoUncMod ψ
  | _, .neg φ => NoUncMod φ
  | _, .ex φ => NoUncMod φ
  | _, .exInf φ => NoUncMod φ
  | _, .exRam φ => NoUncMod φ
  | _, .exUnc _ => False
  | _, .exMod _ _ _ => False

theorem word_fullFormula_compile {τ : Type u} {arity : τ → Nat} {Γ : Type v} [FinType Γ]
    (P : WordPres τ arity Γ) :
    ∀ {k : Nat} (φ : Formula arity k), NoUncMod φ →
      ∃ (Q : Type v) (_ : FinType Q) (M : SyncNFA Γ Q k),
        ∀ z : Fin k → List Γ,
          M.Accepts (conv z) ↔
            ∃ hU : (∀ i, P.M_U.Accepts (conv1 (z i))),
              φ.eval P.toStruct (fun i => ⟨z i, hU i⟩) := by
  letI : FinType P.QU := P.finQU
  letI : ∀ R, FinType (P.QR R) := P.finQR
  intro k φ hNo
  induction φ with
  | bot =>
    refine ⟨PUnit, ⟨[PUnit.unit], fun x => by cases x; simp, by simp⟩, wordBotNFA Γ _, fun z => ?_⟩
    constructor
    · rintro ⟨_, _, h, _, _⟩; exact nomatch h
    · rintro ⟨_, h⟩; exact nomatch h
  | eq i j =>
    refine ⟨Fin _ → P.QU × Bool, inferInstance, wordEqNFA P.M_U i j, fun z => ?_⟩
    rw [wordEqNFA_accepts_conv]
    constructor
    · rintro ⟨hU, heq⟩; exact ⟨hU, Subtype.ext heq⟩
    · rintro ⟨hU, heq⟩; exact ⟨hU, congrArg Subtype.val heq⟩
  | rel R args =>
    refine ⟨(Fin _ → P.QU × Bool) × P.QR R, inferInstance, wordLiftNFA P.M_U (P.M_R R) args, fun z => ?_⟩
    rw [wordLiftNFA_accepts_conv]
    exact ⟨fun ⟨hU, hR⟩ => ⟨hU, hR⟩, fun ⟨hU, hR⟩ => ⟨hU, hR⟩⟩
  | or φ ψ ih1 ih2 =>
    rcases ih1 hNo.1 with ⟨Q1, fQ1, M1, hM1⟩
    rcases ih2 hNo.2 with ⟨Q2, fQ2, M2, hM2⟩
    letI : FinType Q1 := fQ1
    letI : FinType Q2 := fQ2
    refine ⟨Q1 ⊕ Q2, inferInstance, wordOrNFA M1 M2, fun z => ?_⟩
    rw [wordOrNFA_accepts, hM1, hM2]
    constructor
    · rintro (⟨hU, h1⟩ | ⟨hU, h2⟩)
      · exact ⟨hU, Or.inl h1⟩
      · exact ⟨hU, Or.inr h2⟩
    · rintro ⟨hU, h1 | h2⟩
      · exact Or.inl ⟨hU, h1⟩
      · exact Or.inr ⟨hU, h2⟩
  | and φ ψ ih1 ih2 =>
    rcases ih1 hNo.1 with ⟨Q1, fQ1, M1, hM1⟩
    rcases ih2 hNo.2 with ⟨Q2, fQ2, M2, hM2⟩
    letI : FinType Q1 := fQ1
    letI : FinType Q2 := fQ2
    refine ⟨Q1 × Q2, inferInstance, wordAndNFA M1 M2, fun z => ?_⟩
    rw [wordAndNFA_accepts, hM1, hM2]
    constructor
    · rintro ⟨⟨hU, h1⟩, ⟨_, h2⟩⟩; exact ⟨hU, h1, h2⟩
    · rintro ⟨hU, h1, h2⟩; exact ⟨⟨hU, h1⟩, ⟨hU, h2⟩⟩
  | neg φ ih =>
    rcases ih hNo with ⟨Q1, fQ1, M1, hM1⟩
    letI : FinType Q1 := fQ1
    refine ⟨(Fin _ → P.QU × Bool) × (Q1 → Bool), inferInstance, wordComplNFA P.M_U M1, fun z => ?_⟩
    rw [wordComplNFA_accepts_conv, hM1]
    constructor
    · rintro ⟨hU, hnot⟩; exact ⟨hU, fun h => hnot ⟨hU, h⟩⟩
    · rintro ⟨hU, hnot⟩; exact ⟨hU, fun ⟨_, h⟩ => hnot h⟩
  | @ex k φ ih =>
    rcases ih hNo with ⟨Q1, fQ1, M1, hM1⟩
    refine ⟨Q1, fQ1, wordExistsNFA M1, fun z => ?_⟩
    rw [wordExistsNFA_accepts_conv]
    constructor
    · rintro ⟨u, hu⟩
      rcases (hM1 (snoc1 z u)).mp hu with ⟨hU, hev⟩
      have hUz : ∀ i : Fin k, P.M_U.Accepts (conv1 (z i)) := fun i => by
        have := hU ⟨i.val, by omega⟩; simp [snoc1, i.isLt] at this; exact this
      have hUu : P.M_U.Accepts (conv1 u) := by
        have := hU ⟨k, by omega⟩; simp [snoc1] at this; exact this
      refine ⟨hUz, ⟨u, hUu⟩, ?_⟩
      have hsn : snoc1 (fun i : Fin k => (⟨z i, hUz i⟩ : P.Univ)) ⟨u, hUu⟩ =
          (fun i : Fin (k + 1) => ⟨snoc1 z u i, hU i⟩) := by
        funext i; apply Subtype.ext; dsimp only [snoc1]
        by_cases h : i.val < k <;> simp [h]
      exact hsn.symm ▸ hev
    · rintro ⟨hUz, ⟨u, hUu⟩, hev⟩
      refine ⟨u, (hM1 (snoc1 z u)).mpr ?_⟩
      have hU : ∀ i : Fin (k + 1), P.M_U.Accepts (conv1 (snoc1 z u i)) := fun i => by
        dsimp only [snoc1]; by_cases h : i.val < k; rw [dite_pos h]; exact hUz _; rw [dite_neg h]; exact hUu
      refine ⟨hU, ?_⟩
      have hsn : (fun i : Fin (k + 1) => (⟨snoc1 z u i, hU i⟩ : P.Univ)) =
          snoc1 (fun i : Fin k => (⟨z i, hUz i⟩ : P.Univ)) ⟨u, hUu⟩ := by
        funext i; apply Subtype.ext; dsimp only [snoc1]
        by_cases h : i.val < k <;> simp [h]
      exact hsn.symm ▸ hev
  | @exInf k φ ih =>
    rcases ih hNo with ⟨Q1, fQ1, M1, hM1⟩
    letI : FinType Q1 := fQ1
    refine ⟨Q1, fQ1, wordInfNFA M1, fun z => ?_⟩
    rw [wordInfNFA_accepts_conv]
    constructor
    · rintro ⟨u, hinj, hu⟩
      have hU0 : ∀ n, ∀ i : Fin (k + 1), P.M_U.Accepts (conv1 (snoc1 z (u n) i)) :=
        fun n => ((hM1 (snoc1 z (u n))).mp (hu n)).1
      have hUz : ∀ i : Fin k, P.M_U.Accepts (conv1 (z i)) := fun i => by
        have := hU0 0 ⟨i.val, by omega⟩; simp [snoc1, i.isLt] at this; exact this
      have hUu : ∀ n, P.M_U.Accepts (conv1 (u n)) := fun n => by
        have := hU0 n ⟨k, by omega⟩; simp [snoc1] at this; exact this
      refine ⟨hUz, fun n => ⟨u n, hUu n⟩, fun a b hab => hinj (congrArg Subtype.val hab), fun n => ?_⟩
      dsimp only
      have hev := ((hM1 (snoc1 z (u n))).mp (hu n)).2
      have hsn : snoc1 (fun i : Fin k => (⟨z i, hUz i⟩ : P.Univ)) ⟨u n, hUu n⟩ =
          (fun i : Fin (k + 1) => ⟨snoc1 z (u n) i, hU0 n i⟩) := by
        funext i; apply Subtype.ext; dsimp only [snoc1]
        by_cases h : i.val < k <;> simp [h]
      exact hsn.symm ▸ hev
    · rintro ⟨hUz, u, hinj, hu⟩
      refine ⟨fun n => (u n).val, fun a b hab => hinj (Subtype.ext hab), fun n => (hM1 (snoc1 z (u n).val)).mpr ?_⟩
      have hU : ∀ i : Fin (k + 1), P.M_U.Accepts (conv1 (snoc1 z (u n).val i)) := fun i => by
        dsimp only [snoc1]; by_cases h : i.val < k; rw [dite_pos h]; exact hUz _; rw [dite_neg h]; exact (u n).2
      refine ⟨hU, ?_⟩
      have hsn : (fun i : Fin (k + 1) => (⟨snoc1 z (u n).val i, hU i⟩ : P.Univ)) =
          snoc1 (fun i : Fin k => (⟨z i, hUz i⟩ : P.Univ)) (u n) := by
        funext i; apply Subtype.ext; dsimp only [snoc1]
        by_cases h : i.val < k <;> simp [h]
      exact hsn.symm ▸ hu n
  | @exRam k φ ih =>
    rcases ih hNo with ⟨Q1, fQ1, M1, hM1⟩
    letI : FinType Q1 := fQ1
    refine ⟨Q1, fQ1, prefixRamseyNFA M1, fun z => ?_⟩
    rw [prefixRamseyNFA_iff]
    constructor
    · rintro ⟨u, hinj, hclique⟩
      have hUij : ∀ i j, i < j → ∀ l : Fin (k + 2), P.M_U.Accepts (conv1 (snoc2 z (u i) (u j) l)) :=
        fun i j hij => ((hM1 (snoc2 z (u i) (u j))).mp (hclique i j hij)).1
      have hUz : ∀ l : Fin k, P.M_U.Accepts (conv1 (z l)) := fun l => by
        have := hUij 0 1 (Nat.lt_succ_self 0) ⟨l.val, by omega⟩; simp [snoc2, l.isLt] at this; exact this
      have hUu : ∀ n, P.M_U.Accepts (conv1 (u n)) := fun n => by
        have := hUij n (n + 1) (Nat.lt_succ_self n) ⟨k, by omega⟩; simp [snoc2] at this; exact this
      refine ⟨hUz, fun n => ⟨u n, hUu n⟩, fun a b hab => hinj (congrArg Subtype.val hab), fun i j hij => ?_⟩
      dsimp only
      have hev := ((hM1 (snoc2 z (u i) (u j))).mp (hclique i j hij)).2
      have hsn : snoc2 (fun l : Fin k => (⟨z l, hUz l⟩ : P.Univ)) ⟨u i, hUu i⟩ ⟨u j, hUu j⟩ =
          (fun l : Fin (k + 2) => ⟨snoc2 z (u i) (u j) l, hUij i j hij l⟩) := by
        funext l; apply Subtype.ext; dsimp only [snoc2]
        by_cases h1 : l.val < k
        · simp [h1]
        · by_cases h2 : l.val = k <;> simp [h1, h2]
      exact hsn.symm ▸ hev
    · rintro ⟨hUz, u, hinj, hclique⟩
      refine ⟨fun n => (u n).val, fun a b hab => hinj (Subtype.ext hab), fun i j hij => (hM1 (snoc2 z (u i).val (u j).val)).mpr ?_⟩
      have hU : ∀ l : Fin (k + 2), P.M_U.Accepts (conv1 (snoc2 z (u i).val (u j).val l)) := fun l => by
        dsimp only [snoc2]
        by_cases h1 : l.val < k
        · rw [dite_pos h1]; exact hUz _
        · rw [dite_neg h1]
          by_cases h2 : l.val = k
          · rw [ite_pos h2]; exact (u i).2
          · rw [ite_neg h2]; exact (u j).2
      refine ⟨hU, ?_⟩
      have hsn : (fun l : Fin (k + 2) => (⟨snoc2 z (u i).val (u j).val l, hU l⟩ : P.Univ)) =
          snoc2 (fun l : Fin k => (⟨z l, hUz l⟩ : P.Univ)) (u i) (u j) := by
        funext l; apply Subtype.ext; dsimp only [snoc2]
        by_cases h1 : l.val < k
        · simp [h1]
        · by_cases h2 : l.val = k <;> simp [h1, h2]
      exact hsn.symm ▸ hclique i j hij
  | exUnc _ => exact nomatch hNo
  | exMod _ _ _ => exact nomatch hNo

/-! ## 5. Full-Formula Compilation for Tree-Automatic Structures (`FO[∃, ∃∞, ∃^ram]`) -/

/-- Convenience 1-tape tree convolution. -/
def tconv1 {Γ : Type v} {rk : Γ → Nat} (t : RTree Γ rk) :
    RTree (Fin 1 → Option Γ) (tupleRk rk) :=
  tconvFull (fun _ : Fin 1 => t)

/-- An injective tree-automatic presentation over a finite ranked alphabet `(Γ, rk)`. -/
structure TreePres (τ : Type u) (arity : τ → Nat) (Γ : Type v) (rk : Γ → Nat) [FinType Γ] where
  QU : Type v
  finQU : FinType QU
  M_U : SyncNFTA Γ rk QU 1
  nonemptyU : ∃ t : RTree Γ rk, M_U.Accepts (tconv1 t)
  QR : τ → Type v
  finQR : ∀ R, FinType (QR R)
  M_R : (R : τ) → SyncNFTA Γ rk (QR R) (arity R)

def TreePres.Univ {τ : Type u} {arity : τ → Nat} {Γ : Type v} {rk : Γ → Nat} [FinType Γ]
    (P : TreePres τ arity Γ rk) : Type v :=
  { t : RTree Γ rk // P.M_U.Accepts (tconv1 t) }

def TreePres.toStruct {τ : Type u} {arity : τ → Nat} {Γ : Type v} {rk : Γ → Nat} [FinType Γ]
    (P : TreePres τ arity Γ rk) : RelStruct τ arity P.Univ where
  nonempty := let ⟨t, ht⟩ := P.nonemptyU; ⟨⟨t, ht⟩⟩
  interp := fun R ts => P.M_R R |>.Accepts (tconvFull (fun l => (ts l).val))

/-- Exact bottom-up tree projection along `args : Fin m → Fin k` (returns `none` on pure-`⋄` subtrees!). -/
def projTreeOpt {Γ : Type v} {rk : Γ → Nat} {m k : Nat} (args : Fin m → Fin k) :
    RTree (Fin k → Option Γ) (tupleRk rk) → Option (RTree (Fin m → Option Γ) (tupleRk rk))
  | .node a ch =>
    let a' : Fin m → Option Γ := fun j => a (args j)
    if ValidLetter a' then
      let r' := tupleRk rk a'
      have hle : r' ≤ tupleRk rk a := maxFin_le _ _ (fun j => le_tupleRk rk a (args j))
      match seqOptionFin (fun j : Fin r' => projTreeOpt args (ch ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩)) with
      | some ch' => some (.node a' ch')
      | none => none
    else none

theorem tupleRk_one {Γ : Type v} (rk : Γ → Nat) (c : Γ) :
    tupleRk rk (fun _ : Fin 1 => some c) = rk c := by
  apply Nat.le_antisymm
  · exact maxFin_le _ _ (fun _ => Nat.le_refl _)
  · exact le_maxFin (fun _ : Fin 1 => optRk rk (some c)) ⟨0, Nat.zero_lt_succ 0⟩

theorem exists_optChild_of_lt_tupleRk {Γ : Type v} {rk : Γ → Nat} {m : Nat}
    (ts : Fin m → Option (RTree Γ rk)) {j : Nat}
    (hj : j < tupleRk rk (fun i => optRoot (ts i))) :
    ∃ i : Fin m, optChild (ts i) j ≠ none := by
  apply Classical.byContradiction
  intro hnone
  have hle : tupleRk rk (fun i => optRoot (ts i)) ≤ j := by
    apply maxFin_le; intro i
    have hni : optChild (ts i) j = none := Classical.byContradiction fun h => hnone ⟨i, h⟩
    dsimp only
    cases hti : ts i with
    | none => simp [optRoot, optRk]
    | some t =>
      cases t with
      | node c ch =>
        rw [hti] at hni; dsimp only [optChild] at hni
        by_cases hlt : j < rk c
        · rw [dite_pos hlt] at hni; exact nomatch hni
        · dsimp only [optRoot, optRk]; omega
  omega

theorem seqOptionFin_get {α : Type v} :
    ∀ {r : Nat} (g : Fin r → Option α) (f : Fin r → α),
      seqOptionFin g = some f → ∀ l : Fin r, g l = some (f l)
  | 0, _, _, _, l => absurd l.isLt (Nat.not_lt_zero _)
  | r + 1, g, f, hsf, l => by
    dsimp only [seqOptionFin] at hsf
    cases hg0 : g ⟨0, Nat.zero_lt_succ r⟩ with
    | none => rw [hg0] at hsf; exact nomatch hsf
    | some x =>
      rw [hg0] at hsf
      cases hrest : seqOptionFin (fun j : Fin r => g j.succ) with
      | none => rw [hrest] at hsf; exact nomatch hsf
      | some f' =>
        rw [hrest] at hsf
        have hfEq := Option.some.inj hsf
        rw [← hfEq]
        dsimp only
        by_cases h0 : l.val = 0
        · rw [dite_pos h0]
          have : l = ⟨0, Nat.zero_lt_succ r⟩ := Fin.ext h0
          rw [this, hg0]
        · rw [dite_neg h0]
          have hrec := seqOptionFin_get (fun j : Fin r => g j.succ) f' hrest ⟨l.val - 1, by omega⟩
          have : (⟨l.val - 1, by omega⟩ : Fin r).succ = l := Fin.ext (by dsimp [Fin.succ]; omega)
          rwa [this] at hrec

theorem projTreeOpt_tconv {Γ : Type v} {rk : Γ → Nat} {m k : Nat} (args : Fin m → Fin k)
    (ts : Fin k → Option (RTree Γ rk)) :
    projTreeOpt args (tconv ts) =
    if ∃ j : Fin m, ts (args j) ≠ none then some (tconv (fun j => ts (args j))) else none := by
  suffices hgen : ∀ (N : Nat) (ts : Fin k → Option (RTree Γ rk)),
      maxFin (fun i => optHeight (ts i)) ≤ N →
      projTreeOpt args (tconv ts) =
      if ∃ j : Fin m, ts (args j) ≠ none then some (tconv (fun j => ts (args j))) else none from
    hgen (maxFin (fun i => optHeight (ts i))) ts (Nat.le_refl _)
  intro N
  induction N with
  | zero =>
    intro ts hle
    have hnone : ¬ ∃ j : Fin m, ts (args j) ≠ none := by
      rintro ⟨j, hj⟩
      cases h : ts (args j) with
      | none => exact hj h
      | some t =>
        have h1 := le_maxFin (fun i => optHeight (ts i)) (args j)
        rw [h] at h1
        have h0 : optHeight (some t) = t.height := rfl
        rw [h0] at h1
        have := t.height_pos; omega
    have hnv : ¬ ValidLetter (fun j => optRoot (ts (args j))) := by
      rintro ⟨j, hj⟩
      apply hnone; refine ⟨j, fun h => ?_⟩
      dsimp only at hj; rw [h] at hj; exact hj rfl
    rw [tconv_unfold]; unfold projTreeOpt
    rw [ite_neg hnv, ite_neg hnone]
  | succ N ih =>
    intro ts hle
    rw [tconv_unfold]
    unfold projTreeOpt
    have hval_iff : ValidLetter (fun j => optRoot (ts (args j))) ↔ ∃ j : Fin m, ts (args j) ≠ none := by
      constructor
      · rintro ⟨j, hj⟩; refine ⟨j, fun h => ?_⟩; dsimp only at hj; rw [h] at hj; exact hj rfl
      · rintro ⟨j, hj⟩; refine ⟨j, ?_⟩
        dsimp only
        cases h : ts (args j) with
        | none => exact absurd h hj
        | some t => cases t; exact Option.some_ne_none _
    by_cases hm : ∃ j : Fin m, ts (args j) ≠ none
    · have hv : ValidLetter (fun j => optRoot (ts (args j))) := hval_iff.mpr hm
      rw [ite_pos hv, ite_pos hm]
      have hchEq : ∀ j : Fin (tupleRk rk (fun l => optRoot (ts (args l)))),
          projTreeOpt args (tconv (fun i => optChild (ts i) j.val)) =
          some (tconv (fun l => optChild (ts (args l)) j.val)) := by
        intro j
        have hjK : j.val < tupleRk rk (fun i => optRoot (ts i)) :=
          Nat.lt_of_lt_of_le j.isLt (maxFin_le _ _ (fun l => le_tupleRk rk (fun i => optRoot (ts i)) (args l)))
        have hlt := optHeight_child_lt ts hjK
        rw [ih (fun i => optChild (ts i) j.val) (by omega),
            ite_pos (exists_optChild_of_lt_tupleRk (fun l => ts (args l)) j.isLt)]
      have hseq : seqOptionFin (fun j : Fin (tupleRk rk (fun l => optRoot (ts (args l)))) =>
          projTreeOpt args (tconv (fun i => optChild (ts i) j.val))) =
          some (fun j => tconv (fun l => optChild (ts (args l)) j.val)) := by
        have hfun : (fun j : Fin (tupleRk rk (fun l => optRoot (ts (args l)))) =>
            projTreeOpt args (tconv (fun i => optChild (ts i) j.val))) =
            (fun j => some (tconv (fun l => optChild (ts (args l)) j.val))) :=
          funext hchEq
        rw [hfun, seqOptionFin_some]
      dsimp only
      rw [hseq]
      congr 1
      rw [tconv_unfold]
    · have hnv : ¬ ValidLetter (fun j => optRoot (ts (args j))) := fun h => hm (hval_iff.mp h)
      rw [ite_neg hnv, ite_neg hm]

theorem extractTrack_none {Γ : Type v} {rk : Γ → Nat} {k : Nat}
    {a : Fin k → Option Γ} {ch : Fin (tupleRk rk a) → RTree (Fin k → Option Γ) (tupleRk rk)}
    {i : Fin k} (ha : a i = none) :
    extractTrack (.node a ch) i = none := by
  unfold extractTrack; split <;> simp_all

theorem extractTrack_some {Γ : Type v} {rk : Γ → Nat} {k : Nat}
    {a : Fin k → Option Γ} {ch : Fin (tupleRk rk a) → RTree (Fin k → Option Γ) (tupleRk rk)}
    {i : Fin k} {c : Γ} (ha : a i = some c) :
    extractTrack (.node a ch) i =
      (seqOptionFin fun j : Fin (rk c) =>
        extractTrack (ch ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by have := le_tupleRk rk a i; rw [ha] at this; exact this)⟩) i).map
      (.node c) := by
  conv => lhs; unfold extractTrack
  split
  · rename_i h; rw [ha] at h; exact nomatch h
  · rename_i c' h; cases Option.some.inj (ha.symm.trans h); rfl

/-- Universal synchronous `k`-tape NFTA recognizing `U^k` (valid tree convolutions with every track in `L(M_U)`),
    using `Option QU` per track (`none` = pure `⋄`-subtree, `some q` = valid `M_U` state!). -/
@[reducible] def treeUnivNFTA {Γ : Type v} {rk : Γ → Nat} {QU : Type v}
    (M_U : SyncNFTA Γ rk QU 1) (k : Nat) :
    SyncNFTA Γ rk (Fin k → Option QU) k where
  step := fun a cs q =>
    ValidLetter a ∧ ∀ i : Fin k,
      match a i with
      | none => q i = none ∧ ∀ j : Fin (tupleRk rk a), cs j i = none
      | some c =>
        ∃ (qU : QU) (chU : Fin (tupleRk rk (fun _ : Fin 1 => some c)) → QU),
          q i = some qU ∧
          (∀ j : Fin (tupleRk rk a),
            if h : j.val < tupleRk rk (fun _ : Fin 1 => some c) then cs j i = some (chU ⟨j.val, h⟩) else cs j i = none) ∧
          M_U.step (fun _ => some c) chU qU
  acc := fun s => ∀ i : Fin k, ∃ qU : QU, s i = some qU ∧ M_U.acc qU
  step_valid := fun _ _ _ h => h.1
  sync := by
    rintro t ⟨q, hacc, hrun⟩
    let stepU : (a : Fin k → Option Γ) → (Fin (tupleRk rk a) → Fin k → Option QU) → (Fin k → Option QU) → Prop :=
      fun a cs q =>
        ValidLetter a ∧ ∀ i : Fin k,
          match a i with
          | none => q i = none ∧ ∀ j : Fin (tupleRk rk a), cs j i = none
          | some c =>
            ∃ (qU : QU) (chU : Fin (tupleRk rk (fun _ : Fin 1 => some c)) → QU),
              q i = some qU ∧
              (∀ j : Fin (tupleRk rk a),
                if h : j.val < tupleRk rk (fun _ : Fin 1 => some c) then cs j i = some (chU ⟨j.val, h⟩) else cs j i = none) ∧
              M_U.step (fun _ => some c) chU qU
    have hinv : ∀ (b : RTree (Fin k → Option Γ) (tupleRk rk)) (q : Fin k → Option QU),
        nftaRunAt stepU b q →
        (∀ i : Fin k,
          match q i with
          | none => extractTrack b i = none
          | some qU => ∃ ti : RTree Γ rk, extractTrack b i = some ti ∧ M_U.RunAt (tconv1 ti) qU) ∧
        TreeAllValid b := by
      intro b
      induction b with
      | node a ch ih =>
        intro q ⟨cs, hchs, ⟨hva, htr⟩⟩
        have hchInv : ∀ j : Fin (tupleRk rk a),
            (∀ i : Fin k, match cs j i with
              | none => extractTrack (ch j) i = none
              | some qU => ∃ ti, extractTrack (ch j) i = some ti ∧ M_U.RunAt (tconv1 ti) qU) ∧
            TreeAllValid (ch j) := fun j => ih j (cs j) (hchs j)
        refine ⟨fun i => ?_, ⟨hva, fun j => (hchInv j).2⟩⟩
        have hi := htr i
        cases ha : a i with
        | none =>
          rw [ha] at hi
          rw [hi.1]
          exact extractTrack_none ha
        | some c =>
          rw [ha] at hi
          rcases hi with ⟨qU, chU, hqi, hcsSpec, hstepU⟩
          rw [hqi]
          have hrk1 : tupleRk rk (fun _ : Fin 1 => some c) = rk c := tupleRk_one rk c
          have hsub : ∀ j : Fin (rk c), ∃ tj : RTree Γ rk,
              extractTrack (ch ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by
                have := le_tupleRk rk a i; rw [ha] at this; exact this)⟩) i = some tj ∧
              M_U.RunAt (tconv1 tj) (chU ⟨j.val, by rw [hrk1]; exact j.isLt⟩) := by
            intro j
            let j' : Fin (tupleRk rk a) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by
              have := le_tupleRk rk a i; rw [ha] at this; exact this)⟩
            have hspec := hcsSpec j'
            rw [dite_pos (by rw [hrk1]; exact j.isLt)] at hspec
            have hinvJ := (hchInv j').1 i
            rw [hspec] at hinvJ
            exact hinvJ
          let tCh : Fin (rk c) → RTree Γ rk := fun j => Classical.choose (hsub j)
          refine ⟨.node c tCh, ?_, ?_⟩
          · rw [extractTrack_some ha]
            have hseq : seqOptionFin (fun j : Fin (rk c) =>
                extractTrack (ch ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by have := le_tupleRk rk a i; rw [ha] at this; exact this)⟩) i) =
                some tCh := by
              have hfun : (fun j : Fin (rk c) =>
                  extractTrack (ch ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by have := le_tupleRk rk a i; rw [ha] at this; exact this)⟩) i) =
                  (fun j => some (tCh j)) := funext (fun j => (Classical.choose_spec (hsub j)).1)
              rw [hfun, seqOptionFin_some]
            rw [hseq]; rfl
          · dsimp only [tconv1, tconvFull]
            rw [tconv_unfold]
            refine ⟨chU, fun j => ?_, hstepU⟩
            have hj : j.val < rk c := by rw [← hrk1]; exact j.isLt
            have hchild : (fun _ : Fin 1 => optChild (some (RTree.node c tCh)) j.val) =
                (fun _ => some (tCh ⟨j.val, hj⟩)) := by
              funext _; dsimp only [optChild]; rw [dite_pos hj]
            have hr := (Classical.choose_spec (hsub ⟨j.val, hj⟩)).2
            have hr' : M_U.RunAt (tconv1 (tCh ⟨j.val, hj⟩)) (chU j) :=
              Eq.mp (congrArg (M_U.RunAt (tconv1 (tCh ⟨j.val, hj⟩))) (congrArg chU (Fin.ext rfl))) hr
            simpa only [tconv1, tconvFull, hchild] using hr'
    rcases hinv t q hrun with ⟨htr, _⟩
    have hex : ∀ i : Fin k, ∃ ti : RTree Γ rk, extractTrack t i = some ti := by
      intro i
      rcases hacc i with ⟨qU, hqi, _⟩
      have hi := htr i; rw [hqi] at hi
      rcases hi with ⟨ti, hti, _⟩; exact ⟨ti, hti⟩
    let ts : Fin k → RTree Γ rk := fun i => Classical.choose (hex i)
    refine ⟨ts, ?_⟩
    have hts : ∀ i : Fin k, extractTrack t i = some (ts i) := fun i => Classical.choose_spec (hex i)
    have hrec : ∀ (b : RTree (Fin k → Option Γ) (tupleRk rk)) (q : Fin k → Option QU),
        nftaRunAt stepU b q → b = tconv (fun i => extractTrack b i) := by
      intro b
      induction b with
      | node a ch ih =>
        intro q ⟨cs, hchs, ⟨hva, htr'⟩⟩
        rw [tconv_unfold]
        have hlab : a = fun i => optRoot (extractTrack (RTree.node a ch) i) := by
          funext i
          have hqi := htr' i
          cases ha : a i with
          | none => rw [extractTrack_none ha]; rfl
          | some c =>
            rw [ha] at hqi
            rcases hqi with ⟨qU, _, hqEq, _, _⟩
            have hi2 := (hinv (RTree.node a ch) q ⟨cs, hchs, ⟨hva, htr'⟩⟩).1 i
            rw [hqEq] at hi2
            rcases hi2 with ⟨ti, hti, _⟩
            rw [hti]
            rw [extractTrack_some ha] at hti
            cases hs : seqOptionFin (fun j : Fin (rk c) =>
                extractTrack (ch ⟨j.val, Nat.lt_of_lt_of_le j.isLt (by have := le_tupleRk rk a i; rw [ha] at this; exact this)⟩) i) with
            | none => rw [hs] at hti; exact nomatch hti
            | some f => rw [hs] at hti; cases Option.some.inj hti; rfl
        apply rtree_node_eq_of_heq hlab
        intro j
        have hrecJ := ih j (cs j) (hchs j)
        have hoptEq : (fun i => extractTrack (ch j) i) =
            (fun i => optChild (extractTrack (RTree.node a ch) i) j.val) := by
          funext i
          have hqi := htr' i
          cases ha : a i with
          | none =>
            rw [ha] at hqi
            have hcsN := hqi.2 j
            have htrJ := (hinv (ch j) (cs j) (hchs j)).1 i
            rw [hcsN] at htrJ
            rw [htrJ, extractTrack_none ha]; rfl
          | some c =>
            rw [ha] at hqi
            rcases hqi with ⟨qU, chU, hqEq, hcsSpec, _⟩
            have hi2 := (hinv (RTree.node a ch) q ⟨cs, hchs, ⟨hva, htr'⟩⟩).1 i
            rw [hqEq] at hi2
            rcases hi2 with ⟨ti, hti, _⟩
            rw [hti]
            rw [extractTrack_some ha] at hti
            cases hs : seqOptionFin (fun l : Fin (rk c) =>
                extractTrack (ch ⟨l.val, Nat.lt_of_lt_of_le l.isLt (by have := le_tupleRk rk a i; rw [ha] at this; exact this)⟩) i) with
            | none => rw [hs] at hti; exact nomatch hti
            | some f =>
              rw [hs] at hti
              have htiEq : RTree.node c f = ti := Option.some.inj hti
              rw [← htiEq]
              dsimp only [optChild]
              by_cases hlt : j.val < rk c
              · rw [dite_pos hlt]
                have hg := seqOptionFin_get _ f hs ⟨j.val, hlt⟩
                have hfinEq : (⟨j.val, Nat.lt_of_lt_of_le hlt (by have := le_tupleRk rk a i; rw [ha] at this; exact this)⟩ : Fin (tupleRk rk a)) = j := Fin.ext rfl
                rw [hfinEq] at hg
                exact hg
              · rw [dite_neg hlt]
                have hrk1 : tupleRk rk (fun _ : Fin 1 => some c) = rk c := tupleRk_one rk c
                have hcsN := hcsSpec j
                rw [dite_neg (by rw [hrk1]; exact hlt)] at hcsN
                have htrJ := (hinv (ch j) (cs j) (hchs j)).1 i
                rw [hcsN] at htrJ
                exact htrJ
        rw [hrecJ, hoptEq]
    have htEq := hrec t q hrun
    have hfun : (fun i => extractTrack t i) = (fun i => some (ts i)) := funext hts
    simpa only [tconvFull, hfun] using htEq

theorem treeUnivNFTA_accepts_tconv {Γ : Type v} {rk : Γ → Nat} {QU : Type v}
    (M_U : SyncNFTA Γ rk QU 1) {k : Nat} (hk : 0 < k) (ts : Fin k → RTree Γ rk) :
    (treeUnivNFTA M_U k).Accepts (tconvFull ts) ↔ ∀ i : Fin k, M_U.Accepts (tconv1 (ts i)) := by
  have hrun_iff : ∀ (N : Nat) (optTs : Fin k → Option (RTree Γ rk))
      (hval : ∃ i, optTs i ≠ none) (q : Fin k → Option QU),
      maxFin (fun i => optHeight (optTs i)) ≤ N →
      (SyncNFTA.RunAt (treeUnivNFTA M_U k) (tconv optTs) q ↔
       ∀ i : Fin k, match optTs i with
         | none => q i = none
         | some ti => ∃ qU, q i = some qU ∧ M_U.RunAt (tconv1 ti) qU) := by
    intro N
    induction N with
    | zero =>
      intro optTs hval _ hle
      exfalso; rcases hval with ⟨i, hi⟩
      cases h : optTs i with
      | none => exact hi h
      | some t =>
        have h1 := le_maxFin (fun l => optHeight (optTs l)) i
        rw [h] at h1
        have h0 : optHeight (some t) = t.height := rfl
        rw [h0] at h1
        have := t.height_pos; omega
    | succ N ih =>
      intro optTs hval q hle
      rw [tconv_unfold]
      constructor
      · rintro ⟨cs, hchs, ⟨_, htr⟩⟩ i
        have hi := htr i
        dsimp only at hi
        cases hti : optTs i with
        | none =>
          have hrt : optRoot (optTs i) = none := by rw [hti]; rfl
          rw [hrt] at hi; exact hi.1
        | some t =>
          cases t with
          | node c chT =>
            have hrt : optRoot (optTs i) = some c := by rw [hti]; rfl
            rw [hrt] at hi
            rcases hi with ⟨qU, chU, hqi, hcsSpec, hstepU⟩
            refine ⟨qU, hqi, ?_⟩
            dsimp only [tconv1, tconvFull]; rw [tconv_unfold]
            have hrk1 : tupleRk rk (fun _ : Fin 1 => some c) = rk c := tupleRk_one rk c
            refine ⟨chU, fun j => ?_, hstepU⟩
            have hj : j.val < rk c := by rw [← hrk1]; exact j.isLt
            let j' : Fin (tupleRk rk (fun l => optRoot (optTs l))) :=
              ⟨j.val, Nat.lt_of_lt_of_le hj (by have := le_tupleRk rk (fun l => optRoot (optTs l)) i; rw [hrt] at this; exact this)⟩
            have hrec := (ih (fun l => optChild (optTs l) j'.val)
              (exists_optChild_of_lt_tupleRk optTs j'.isLt) (cs j')
              (by have := optHeight_child_lt optTs j'.isLt; omega)).mp (hchs j') i
            have hoc : optChild (optTs i) j'.val = some (chT ⟨j.val, hj⟩) := by
              rw [hti]; dsimp only [optChild]; rw [dite_pos hj]
            rw [hoc] at hrec
            rcases hrec with ⟨qU', hcsEq, hrunSub⟩
            have hspec := hcsSpec j'
            have hj1 : j'.val < tupleRk rk (fun _ : Fin 1 => some c) := by dsimp [j']; rw [hrk1]; exact hj
            rw [dite_pos hj1] at hspec
            have hqEq : qU' = chU ⟨j.val, hj1⟩ := Option.some.inj (hcsEq.symm.trans hspec)
            have hchEq : chU ⟨j.val, hj1⟩ = chU j := congrArg chU (Fin.ext rfl)
            rw [hqEq, hchEq] at hrunSub
            have hchild1 : (fun _ : Fin 1 => optChild (some (RTree.node c chT)) j.val) =
                (fun _ => some (chT ⟨j.val, hj⟩)) := by
              funext _; dsimp only [optChild]; rw [dite_pos hj]
            simpa only [tconv1, tconvFull, hchild1] using hrunSub
      · intro hall
        have hexTrack : ∀ i : Fin k, ∃ csi : Fin (tupleRk rk (fun l => optRoot (optTs l))) → Option QU,
            (match optRoot (optTs i) with
             | none => q i = none ∧ ∀ j, csi j = none
             | some c => ∃ (qU : QU) (chU : Fin (tupleRk rk (fun _ : Fin 1 => some c)) → QU),
                 q i = some qU ∧
                 (∀ j, if h : j.val < tupleRk rk (fun _ : Fin 1 => some c) then csi j = some (chU ⟨j.val, h⟩) else csi j = none) ∧
                 M_U.step (fun _ => some c) chU qU) ∧
            ∀ j : Fin (tupleRk rk (fun l => optRoot (optTs l))),
              match optChild (optTs i) j.val with
              | none => csi j = none
              | some ti => ∃ qU, csi j = some qU ∧ M_U.RunAt (tconv1 ti) qU := by
          intro i
          have hi := hall i
          cases hti : optTs i with
          | none =>
            rw [hti] at hi
            exact ⟨fun _ => none, ⟨hi, fun _ => rfl⟩, fun _ => rfl⟩
          | some t =>
            cases t with
            | node c chT =>
              rw [hti] at hi
              rcases hi with ⟨qU, hqi, hrunU⟩
              dsimp only [tconv1, tconvFull] at hrunU
              rw [tconv_unfold] at hrunU
              rcases hrunU with ⟨csU, hchsU, hstU⟩
              have hrk1 := tupleRk_one rk c
              refine ⟨fun j => if h : j.val < tupleRk rk (fun _ : Fin 1 => some c) then some (csU ⟨j.val, h⟩) else none,
                ⟨qU, csU, hqi, fun j => by
                  by_cases h : j.val < tupleRk rk (fun _ : Fin 1 => some c)
                  · simp [h]; rfl
                  · simp [h], hstU⟩,
                fun j => ?_⟩
              dsimp only [optChild]
              by_cases hlt : j.val < rk c
              · have hlt1 : j.val < tupleRk rk (fun _ : Fin 1 => some c) := by rw [hrk1]; exact hlt
                rw [dite_pos hlt, dite_pos hlt1]
                have hchild1 : (fun _ : Fin 1 => optChild (some (RTree.node c chT)) j.val) =
                    (fun _ => some (chT ⟨j.val, hlt⟩)) := by
                  funext _; dsimp only [optChild]; rw [dite_pos hlt]
                have hsub := hchsU ⟨j.val, hlt1⟩
                exact ⟨csU ⟨j.val, hlt1⟩, rfl, by simpa only [tconv1, tconvFull, hchild1] using hsub⟩
              · have hlt1 : ¬ (j.val < tupleRk rk (fun _ : Fin 1 => some c)) := by rw [hrk1]; exact hlt
                rw [dite_neg hlt, dite_neg hlt1]
        let cs : Fin (tupleRk rk (fun l => optRoot (optTs l))) → Fin k → Option QU :=
          fun j i => Classical.choose (hexTrack i) j
        refine ⟨cs, fun j => ?_, ⟨?_, fun i => (Classical.choose_spec (hexTrack i)).1⟩⟩
        · exact (ih (fun l => optChild (optTs l) j.val)
            (exists_optChild_of_lt_tupleRk optTs j.isLt) (cs j)
            (by have := optHeight_child_lt optTs j.isLt; omega)).mpr
            (fun i => (Classical.choose_spec (hexTrack i)).2 j)
        · rcases hval with ⟨i, hi⟩
          refine ⟨i, ?_⟩
          dsimp only
          cases h : optTs i with
          | none => exact absurd h hi
          | some t => cases t; exact Option.some_ne_none _
  have hval : ∃ i : Fin k, (some (ts i) : Option (RTree Γ rk)) ≠ none :=
    ⟨⟨0, hk⟩, Option.some_ne_none _⟩
  constructor
  · rintro ⟨q, hacc, hrun⟩ i
    have hi := (hrun_iff (maxFin (fun l => optHeight (some (ts l)))) (fun l => some (ts l)) hval q (Nat.le_refl _)).mp hrun i
    rcases hi with ⟨qU, hqi, hrunU⟩
    rcases hacc i with ⟨qU', hqi', haccU⟩
    have hEq : qU = qU' := Option.some.inj (hqi.symm.trans hqi')
    rw [hEq] at hrunU
    exact ⟨qU', haccU, hrunU⟩
  · intro hall
    let q : Fin k → Option QU := fun i => some (Classical.choose (hall i))
    refine ⟨q, fun i => ⟨Classical.choose (hall i), rfl, (Classical.choose_spec (hall i)).1⟩,
      (hrun_iff (maxFin (fun l => optHeight (some (ts l)))) (fun l => some (ts l)) hval q (Nat.le_refl _)).mpr
        (fun i => ⟨Classical.choose (hall i), rfl, (Classical.choose_spec (hall i)).2⟩)⟩

/-- Lift a synchronous `m`-tape NFTA `M` along `args : Fin m → Fin k` using the exact
    `Option Q` (`⊥` sentinel on padded subtrees where all tracks of `args` read `⋄`!),
    intersected with `treeUnivNFTA M_U k`. -/
@[reducible] def treeLiftNFTA {Γ : Type v} {rk : Γ → Nat} {QU Q : Type v}
    (M_U : SyncNFTA Γ rk QU 1) {m k : Nat} (M : SyncNFTA Γ rk Q m) (args : Fin m → Fin k) :
    SyncNFTA Γ rk ((Fin k → Option QU) × Option Q) k where
  step := fun a cs q =>
    (treeUnivNFTA M_U k).step a (fun j => (cs j).1) q.1 ∧
    let a' : Fin m → Option Γ := fun l => a (args l)
    if ValidLetter a' then
      let r' := tupleRk rk a'
      have hle : r' ≤ tupleRk rk a := maxFin_le _ _ (fun l => le_tupleRk rk a (args l))
      ∃ (qM : Q) (csM : Fin r' → Q),
        q.2 = some qM ∧
        (∀ j : Fin r', (cs ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩).2 = some (csM j)) ∧
        M.step a' csM qM
    else q.2 = none
  acc := fun s => (treeUnivNFTA M_U k).acc s.1 ∧ ∃ qM : Q, s.2 = some qM ∧ M.acc qM
  step_valid := fun _ _ _ h => h.1.1
  sync := by
    rintro t ⟨q, hacc, hrun⟩
    have hrunU : SyncNFTA.RunAt (treeUnivNFTA M_U k) t q.1 := by
      clear hacc
      induction t generalizing q with
      | node a ch ih =>
        rcases hrun with ⟨cs, hchs, ⟨h1, _⟩⟩
        exact ⟨fun j => (cs j).1, fun j => ih j (cs j) (hchs j), h1⟩
    exact (treeUnivNFTA M_U k).sync t ⟨q.1, hacc.1, hrunU⟩

theorem treeLiftNFTA_accepts_tconv {Γ : Type v} {rk : Γ → Nat} {QU Q : Type v}
    (M_U : SyncNFTA Γ rk QU 1) {m k : Nat} (hm : 0 < m) (hk : 0 < k)
    (M : SyncNFTA Γ rk Q m) (args : Fin m → Fin k) (ts : Fin k → RTree Γ rk) :
    (treeLiftNFTA M_U M args).Accepts (tconvFull ts) ↔
      (∀ i, M_U.Accepts (tconv1 (ts i))) ∧ M.Accepts (tconvFull (fun l => ts (args l))) := by
  have hrun_fwd : ∀ (t : RTree (Fin k → Option Γ) (tupleRk rk)) (q : (Fin k → Option QU) × Option Q),
      SyncNFTA.RunAt (treeLiftNFTA M_U M args) t q →
      SyncNFTA.RunAt (treeUnivNFTA M_U k) t q.1 ∧
      match projTreeOpt args t with
      | none => q.2 = none
      | some t' => ∃ qM : Q, q.2 = some qM ∧ M.RunAt t' qM := by
    intro t
    induction t with
    | node a ch ih =>
      intro q ⟨cs, hchs, ⟨h1, h2⟩⟩
      have hchU : ∀ j, SyncNFTA.RunAt (treeUnivNFTA M_U k) (ch j) (cs j).1 :=
        fun j => (ih j (cs j) (hchs j)).1
      have hchM : ∀ j, match projTreeOpt args (ch j) with
          | none => (cs j).2 = none
          | some t' => ∃ qM, (cs j).2 = some qM ∧ M.RunAt t' qM :=
        fun j => (ih j (cs j) (hchs j)).2
      refine ⟨⟨fun j => (cs j).1, hchU, h1⟩, ?_⟩
      unfold projTreeOpt
      by_cases hv : ValidLetter (fun l => a (args l))
      · rw [ite_pos hv] at h2
        rw [ite_pos hv]
        rcases h2 with ⟨qM, csM, hq2, hcsM, hstepM⟩
        have hsub : ∀ j : Fin (tupleRk rk (fun l => a (args l))),
            ∃ t' : RTree (Fin m → Option Γ) (tupleRk rk),
              projTreeOpt args (ch ⟨j.val, Nat.lt_of_lt_of_le j.isLt (maxFin_le _ _ (fun l => le_tupleRk rk a (args l)))⟩) = some t' ∧
              M.RunAt t' (csM j) := by
          intro j
          let j' : Fin (tupleRk rk a) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (maxFin_le _ _ (fun l => le_tupleRk rk a (args l)))⟩
          have hmj := hchM j'
          have hcj := hcsM j
          cases hp : projTreeOpt args (ch j') with
          | none => rw [hp] at hmj; rw [hmj] at hcj; exact nomatch hcj
          | some t' =>
            rw [hp] at hmj
            rcases hmj with ⟨qM', hqEq, hrun'⟩
            have : qM' = csM j := Option.some.inj (hqEq.symm.trans hcj)
            rw [this] at hrun'
            exact ⟨t', rfl, hrun'⟩
        let ch' : Fin (tupleRk rk (fun l => a (args l))) → RTree (Fin m → Option Γ) (tupleRk rk) :=
          fun j => Classical.choose (hsub j)
        have hseq : seqOptionFin (fun j : Fin (tupleRk rk (fun l => a (args l))) =>
            projTreeOpt args (ch ⟨j.val, Nat.lt_of_lt_of_le j.isLt (maxFin_le _ _ (fun l => le_tupleRk rk a (args l)))⟩)) = some ch' := by
          have hfun : (fun j : Fin (tupleRk rk (fun l => a (args l))) =>
              projTreeOpt args (ch ⟨j.val, Nat.lt_of_lt_of_le j.isLt (maxFin_le _ _ (fun l => le_tupleRk rk a (args l)))⟩)) =
              (fun j => some (ch' j)) := funext (fun j => (Classical.choose_spec (hsub j)).1)
          rw [hfun, seqOptionFin_some]
        dsimp only
        rw [hseq]
        exact ⟨qM, hq2, csM, fun j => (Classical.choose_spec (hsub j)).2, hstepM⟩
      · rw [ite_neg hv] at h2
        rw [ite_neg hv]; exact h2
  have hrun_bwd : ∀ (N : Nat) (optTs : Fin k → Option (RTree Γ rk))
      (hval : ∃ i, optTs i ≠ none) (qU : Fin k → Option QU) (qM : Option Q),
      maxFin (fun i => optHeight (optTs i)) ≤ N →
      SyncNFTA.RunAt (treeUnivNFTA M_U k) (tconv optTs) qU →
      (if ∃ l : Fin m, optTs (args l) ≠ none then
         ∃ q0, qM = some q0 ∧ M.RunAt (tconv (fun l => optTs (args l))) q0
       else qM = none) →
      SyncNFTA.RunAt (treeLiftNFTA M_U M args) (tconv optTs) (qU, qM) := by
    intro N
    induction N with
    | zero =>
      intro optTs hval _ _ hle _ _
      exfalso; rcases hval with ⟨i, hi⟩
      cases h : optTs i with
      | none => exact hi h
      | some t =>
        have h1 := le_maxFin (fun l => optHeight (optTs l)) i
        rw [h] at h1
        have h0 : optHeight (some t) = t.height := rfl
        rw [h0] at h1
        have := t.height_pos; omega
    | succ N ih =>
      intro optTs hval qU qM hle hrunU hrunM
      rw [tconv_unfold] at hrunU ⊢
      rcases hrunU with ⟨csU, hchsU, hstU⟩
      have hval_iff : ValidLetter (fun l => optRoot (optTs (args l))) ↔ ∃ l : Fin m, optTs (args l) ≠ none := by
        constructor
        · rintro ⟨l, hl⟩; refine ⟨l, fun h => ?_⟩; dsimp only at hl; rw [h] at hl; exact hl rfl
        · rintro ⟨l, hl⟩; refine ⟨l, ?_⟩
          dsimp only
          cases h : optTs (args l) with
          | none => exact absurd h hl
          | some t => cases t; exact Option.some_ne_none _
      by_cases hm' : ∃ l : Fin m, optTs (args l) ≠ none
      · have hv : ValidLetter (fun l => optRoot (optTs (args l))) := hval_iff.mpr hm'
        rw [ite_pos hm'] at hrunM
        rcases hrunM with ⟨q0, rfl, hMrun⟩
        rw [tconv_unfold] at hMrun
        rcases hMrun with ⟨csM, hchsM, hstM⟩
        let r' := tupleRk rk (fun l => optRoot (optTs (args l)))
        let cs : Fin (tupleRk rk (fun i => optRoot (optTs i))) → (Fin k → Option QU) × Option Q :=
          fun j => (csU j, if h : j.val < r' then some (csM ⟨j.val, h⟩) else none)
        refine ⟨cs, fun j => ?_, ⟨hstU, ?_⟩⟩
        · apply ih (fun i => optChild (optTs i) j.val)
            (exists_optChild_of_lt_tupleRk optTs j.isLt) (cs j).1 (cs j).2
            (by have := optHeight_child_lt optTs j.isLt; omega) (hchsU j)
          dsimp only [cs]
          by_cases hj : j.val < r'
          · rw [dite_pos hj]
            have hmJ : ∃ l : Fin m, optChild (optTs (args l)) j.val ≠ none :=
              exists_optChild_of_lt_tupleRk (fun l => optTs (args l)) hj
            rw [ite_pos hmJ]
            exact ⟨csM ⟨j.val, hj⟩, rfl, hchsM ⟨j.val, hj⟩⟩
          · rw [dite_neg hj]
            have hnmJ : ¬ ∃ l : Fin m, optChild (optTs (args l)) j.val ≠ none := by
              rintro ⟨l, hl⟩
              have hlt : j.val < optRk rk (optRoot (optTs (args l))) := by
                cases h : optTs (args l) with
                | none => rw [h] at hl; exact absurd rfl hl
                | some t =>
                  cases t with
                  | node c chT =>
                    rw [h] at hl; dsimp only [optChild] at hl
                    by_cases hlt' : j.val < rk c
                    · exact hlt'
                    · rw [dite_neg hlt'] at hl; exact absurd rfl hl
              have hle' := le_tupleRk rk (fun l => optRoot (optTs (args l))) l
              omega
            rw [ite_neg hnmJ]
        · rw [ite_pos hv]
          refine ⟨q0, csM, rfl, fun j => ?_, hstM⟩
          dsimp only [cs]; rw [dite_pos j.isLt]
      · have hnv : ¬ ValidLetter (fun l => optRoot (optTs (args l))) := fun h => hm' (hval_iff.mp h)
        rw [ite_neg hm'] at hrunM
        subst hrunM
        let cs : Fin (tupleRk rk (fun i => optRoot (optTs i))) → (Fin k → Option QU) × Option Q :=
          fun j => (csU j, none)
        refine ⟨cs, fun j => ?_, ⟨hstU, by rw [ite_neg hnv]⟩⟩
        apply ih (fun i => optChild (optTs i) j.val)
          (exists_optChild_of_lt_tupleRk optTs j.isLt) (csU j) none
          (by have := optHeight_child_lt optTs j.isLt; omega) (hchsU j)
        have hnmJ : ¬ ∃ l : Fin m, optChild (optTs (args l)) j.val ≠ none := by
          rintro ⟨l, hl⟩
          have : optTs (args l) ≠ none := fun h => by rw [h] at hl; exact hl rfl
          exact hm' ⟨l, this⟩
        rw [ite_neg hnmJ]
  have hvalK : ∃ i : Fin k, (some (ts i) : Option (RTree Γ rk)) ≠ none := ⟨⟨0, hk⟩, Option.some_ne_none _⟩
  have hvalM : ∃ l : Fin m, (some (ts (args l)) : Option (RTree Γ rk)) ≠ none := ⟨⟨0, hm⟩, Option.some_ne_none _⟩
  rw [← treeUnivNFTA_accepts_tconv M_U hk ts]
  constructor
  · rintro ⟨q, ⟨haccU, qM, hqM, haccM⟩, hrun⟩
    rcases hrun_fwd (tconvFull ts) q hrun with ⟨hU, hM⟩
    dsimp only [tconvFull] at hM
    rw [projTreeOpt_tconv args (fun i => some (ts i)), ite_pos hvalM] at hM
    rcases hM with ⟨qM', hqM', hrunM⟩
    have hEq : qM' = qM := Option.some.inj (hqM'.symm.trans hqM)
    rw [hEq] at hrunM
    exact ⟨⟨q.1, haccU, hU⟩, ⟨qM, haccM, hrunM⟩⟩
  · rintro ⟨⟨qU, haccU, hrunU⟩, ⟨qM, haccM, hrunM⟩⟩
    refine ⟨(qU, some qM), ⟨haccU, qM, rfl, haccM⟩, ?_⟩
    exact hrun_bwd (maxFin (fun i => optHeight (some (ts i)))) (fun i => some (ts i)) hvalK qU (some qM)
      (Nat.le_refl _) hrunU (by rw [ite_pos hvalM]; exact ⟨qM, rfl, hrunM⟩)

/-- Bottom-up powerset determinization + complementation of a synchronous `k`-tape NFTA inside `U^k`
    (mechanizing Lemma `lem:tree-bool`!). -/
@[reducible] def treeComplNFTA {Γ : Type v} {rk : Γ → Nat} {QU Q : Type v} [FinType Q]
    (M_U : SyncNFTA Γ rk QU 1) {k : Nat} (M : SyncNFTA Γ rk Q k) :
    SyncNFTA Γ rk ((Fin k → Option QU) × (Q → Bool)) k where
  step := fun a cs q =>
    (treeUnivNFTA M_U k).step a (fun j => (cs j).1) q.1 ∧
    q.2 = (fun r => decide (∃ csM : Fin (tupleRk rk a) → Q,
      (∀ j, (cs j).2 (csM j) = true) ∧ M.step a csM r))
  acc := fun s => (treeUnivNFTA M_U k).acc s.1 ∧ ∀ r, s.2 r = true → ¬ M.acc r
  step_valid := fun _ _ _ h => h.1.1
  sync := by
    rintro t ⟨q, hacc, hrun⟩
    have hrunU : SyncNFTA.RunAt (treeUnivNFTA M_U k) t q.1 := by
      clear hacc
      induction t generalizing q with
      | node a ch ih =>
        rcases hrun with ⟨cs, hchs, ⟨h1, _⟩⟩
        exact ⟨fun j => (cs j).1, fun j => ih j (cs j) (hchs j), h1⟩
    exact (treeUnivNFTA M_U k).sync t ⟨q.1, hacc.1, hrunU⟩

theorem treeComplNFTA_accepts_tconv {Γ : Type v} {rk : Γ → Nat} {QU Q : Type v} [FinType Q]
    (M_U : SyncNFTA Γ rk QU 1) {k : Nat} (hk : 0 < k) (M : SyncNFTA Γ rk Q k)
    (ts : Fin k → RTree Γ rk) :
    (treeComplNFTA M_U M).Accepts (tconvFull ts) ↔
      (∀ i, M_U.Accepts (tconv1 (ts i))) ∧ ¬ M.Accepts (tconvFull ts) := by
  let detEval : RTree (Fin k → Option Γ) (tupleRk rk) → (Q → Bool) :=
    fun t => fun r => decide (M.RunAt t r)
  have hdet : ∀ (t : RTree (Fin k → Option Γ) (tupleRk rk)) (q : (Fin k → Option QU) × (Q → Bool)),
      SyncNFTA.RunAt (treeComplNFTA M_U M) t q ↔
      SyncNFTA.RunAt (treeUnivNFTA M_U k) t q.1 ∧ q.2 = detEval t := by
    intro t
    induction t with
    | node a ch ih =>
      intro q
      constructor
      · rintro ⟨cs, hchs, ⟨h1, h2⟩⟩
        have hch : ∀ j, SyncNFTA.RunAt (treeUnivNFTA M_U k) (ch j) (cs j).1 ∧ (cs j).2 = detEval (ch j) :=
          fun j => (ih j (cs j)).mp (hchs j)
        refine ⟨⟨fun j => (cs j).1, fun j => (hch j).1, h1⟩, ?_⟩
        rw [h2]
        funext r
        apply Bool.eq_iff_iff.mpr
        simp only [detEval, decide_eq_true_eq]
        constructor
        · rintro ⟨csM, hcsM, hst⟩
          refine ⟨csM, fun j => ?_, hst⟩
          have hj := hcsM j; rw [(hch j).2] at hj
          exact of_decide_eq_true hj
        · rintro ⟨csM, hruns, hst⟩
          refine ⟨csM, fun j => ?_, hst⟩
          rw [(hch j).2]; exact decide_eq_true (hruns j)
      · rintro ⟨⟨csU, hchsU, hstU⟩, hq2⟩
        let cs : Fin (tupleRk rk a) → (Fin k → Option QU) × (Q → Bool) :=
          fun j => (csU j, detEval (ch j))
        refine ⟨cs, fun j => (ih j (cs j)).mpr ⟨hchsU j, rfl⟩, ⟨hstU, ?_⟩⟩
        rw [hq2]
        funext r
        apply Bool.eq_iff_iff.mpr
        simp only [detEval, cs, decide_eq_true_eq]
        exact Iff.rfl
  rw [← treeUnivNFTA_accepts_tconv M_U hk ts]
  constructor
  · rintro ⟨q, ⟨haccU, hnotAcc⟩, hrun⟩
    rcases (hdet (tconvFull ts) q).mp hrun with ⟨hrunU, hq2⟩
    refine ⟨⟨q.1, haccU, hrunU⟩, ?_⟩
    rintro ⟨r, haccR, hrunR⟩
    exact hnotAcc r (by rw [hq2]; exact decide_eq_true hrunR) haccR
  · rintro ⟨⟨qU, haccU, hrunU⟩, hnotM⟩
    refine ⟨(qU, detEval (tconvFull ts)), ⟨haccU, fun r hr haccR => hnotM ⟨r, haccR, of_decide_eq_true hr⟩⟩,
      (hdet (tconvFull ts) (qU, detEval (tconvFull ts))).mpr ⟨hrunU, rfl⟩⟩

/-- Synchronous intersection of two `k`-tape NFTAs. -/
@[reducible] def treeAndNFTA {Γ : Type v} {rk : Γ → Nat} {Q1 Q2 : Type v} {k : Nat}
    (M1 : SyncNFTA Γ rk Q1 k) (M2 : SyncNFTA Γ rk Q2 k) : SyncNFTA Γ rk (Q1 × Q2) k where
  step := fun a cs q => M1.step a (fun j => (cs j).1) q.1 ∧ M2.step a (fun j => (cs j).2) q.2
  acc := fun s => M1.acc s.1 ∧ M2.acc s.2
  step_valid := fun _ _ _ h => M1.step_valid _ _ _ h.1
  sync := by
    rintro t ⟨q, hacc, hrun⟩
    have h1 : M1.RunAt t q.1 := by
      clear hacc
      induction t generalizing q with
      | node a ch ih => rcases hrun with ⟨cs, hchs, ⟨h, _⟩⟩; exact ⟨fun j => (cs j).1, fun j => ih j (cs j) (hchs j), h⟩
    exact M1.sync t ⟨q.1, hacc.1, h1⟩

theorem treeAndNFTA_accepts {Γ : Type v} {rk : Γ → Nat} {Q1 Q2 : Type v} {k : Nat}
    (M1 : SyncNFTA Γ rk Q1 k) (M2 : SyncNFTA Γ rk Q2 k) (t : RTree (Fin k → Option Γ) (tupleRk rk)) :
    (treeAndNFTA M1 M2).Accepts t ↔ M1.Accepts t ∧ M2.Accepts t := by
  have hprod : ∀ (b : RTree (Fin k → Option Γ) (tupleRk rk)) (q : Q1 × Q2),
      SyncNFTA.RunAt (treeAndNFTA M1 M2) b q ↔ M1.RunAt b q.1 ∧ M2.RunAt b q.2 := by
    intro b; induction b with
    | node a ch ih =>
      intro q; constructor
      · rintro ⟨cs, hchs, ⟨h1, h2⟩⟩
        exact ⟨⟨fun j => (cs j).1, fun j => ((ih j (cs j)).mp (hchs j)).1, h1⟩,
               ⟨fun j => (cs j).2, fun j => ((ih j (cs j)).mp (hchs j)).2, h2⟩⟩
      · rintro ⟨⟨cs1, hchs1, h1⟩, ⟨cs2, hchs2, h2⟩⟩
        exact ⟨fun j => (cs1 j, cs2 j), fun j => (ih j (cs1 j, cs2 j)).mpr ⟨hchs1 j, hchs2 j⟩, ⟨h1, h2⟩⟩
  constructor
  · rintro ⟨q, hacc, hrun⟩
    rcases (hprod t q).mp hrun with ⟨h1, h2⟩
    exact ⟨⟨q.1, hacc.1, h1⟩, ⟨q.2, hacc.2, h2⟩⟩
  · rintro ⟨⟨q1, h1, hr1⟩, ⟨q2, h2, hr2⟩⟩
    exact ⟨(q1, q2), ⟨h1, h2⟩, (hprod t (q1, q2)).mpr ⟨hr1, hr2⟩⟩

/-- Synchronous union of two `k`-tape NFTAs. -/
@[reducible] def treeOrNFTA {Γ : Type v} {rk : Γ → Nat} {Q1 Q2 : Type v} {k : Nat}
    (M1 : SyncNFTA Γ rk Q1 k) (M2 : SyncNFTA Γ rk Q2 k) : SyncNFTA Γ rk (Q1 ⊕ Q2) k where
  step := fun a cs q =>
    match q with
    | .inl q1 => ∃ cs1 : Fin (tupleRk rk a) → Q1, (∀ j, cs j = .inl (cs1 j)) ∧ M1.step a cs1 q1
    | .inr q2 => ∃ cs2 : Fin (tupleRk rk a) → Q2, (∀ j, cs j = .inr (cs2 j)) ∧ M2.step a cs2 q2
  acc := fun s => match s with | .inl q1 => M1.acc q1 | .inr q2 => M2.acc q2
  step_valid := by
    intro a cs q h; cases q with
    | inl q1 => rcases h with ⟨_, _, h1⟩; exact M1.step_valid _ _ _ h1
    | inr q2 => rcases h with ⟨_, _, h2⟩; exact M2.step_valid _ _ _ h2
  sync := by
    rintro t ⟨q, hacc, hrun⟩
    let orStep : (a : Fin k → Option Γ) → (Fin (tupleRk rk a) → Q1 ⊕ Q2) → (Q1 ⊕ Q2) → Prop :=
      fun a cs q => match q with
        | .inl q1 => ∃ cs1 : Fin (tupleRk rk a) → Q1, (∀ j, cs j = .inl (cs1 j)) ∧ M1.step a cs1 q1
        | .inr q2 => ∃ cs2 : Fin (tupleRk rk a) → Q2, (∀ j, cs j = .inr (cs2 j)) ∧ M2.step a cs2 q2
    have hl : ∀ (b : RTree (Fin k → Option Γ) (tupleRk rk)) (q1 : Q1),
        nftaRunAt orStep b (.inl q1) → M1.RunAt b q1 := by
      intro b; induction b with
      | node a ch ih =>
        intro q1 ⟨cs, hchs, ⟨cs1, hcs, hst⟩⟩
        exact ⟨cs1, fun j => ih j (cs1 j) (by rw [← hcs j]; exact hchs j), hst⟩
    have hr : ∀ (b : RTree (Fin k → Option Γ) (tupleRk rk)) (q2 : Q2),
        nftaRunAt orStep b (.inr q2) → M2.RunAt b q2 := by
      intro b; induction b with
      | node a ch ih =>
        intro q2 ⟨cs, hchs, ⟨cs2, hcs, hst⟩⟩
        exact ⟨cs2, fun j => ih j (cs2 j) (by rw [← hcs j]; exact hchs j), hst⟩
    cases q with
    | inl q1 => exact M1.sync t ⟨q1, hacc, hl t q1 hrun⟩
    | inr q2 => exact M2.sync t ⟨q2, hacc, hr t q2 hrun⟩

theorem treeOrNFTA_accepts {Γ : Type v} {rk : Γ → Nat} {Q1 Q2 : Type v} {k : Nat}
    (M1 : SyncNFTA Γ rk Q1 k) (M2 : SyncNFTA Γ rk Q2 k) (t : RTree (Fin k → Option Γ) (tupleRk rk)) :
    (treeOrNFTA M1 M2).Accepts t ↔ M1.Accepts t ∨ M2.Accepts t := by
  have hl : ∀ (b : RTree (Fin k → Option Γ) (tupleRk rk)) (q1 : Q1),
      SyncNFTA.RunAt (treeOrNFTA M1 M2) b (.inl q1) ↔ M1.RunAt b q1 := by
    intro b; induction b with
    | node a ch ih =>
      intro q1; constructor
      · rintro ⟨cs, hchs, ⟨cs1, hcs, hst⟩⟩
        exact ⟨cs1, fun j => (ih j (cs1 j)).mp (by rw [← hcs j]; exact hchs j), hst⟩
      · rintro ⟨cs1, hchs, hst⟩
        exact ⟨fun j => .inl (cs1 j), fun j => (ih j (cs1 j)).mpr (hchs j), ⟨cs1, fun _ => rfl, hst⟩⟩
  have hr : ∀ (b : RTree (Fin k → Option Γ) (tupleRk rk)) (q2 : Q2),
      SyncNFTA.RunAt (treeOrNFTA M1 M2) b (.inr q2) ↔ M2.RunAt b q2 := by
    intro b; induction b with
    | node a ch ih =>
      intro q2; constructor
      · rintro ⟨cs, hchs, ⟨cs2, hcs, hst⟩⟩
        exact ⟨cs2, fun j => (ih j (cs2 j)).mp (by rw [← hcs j]; exact hchs j), hst⟩
      · rintro ⟨cs2, hchs, hst⟩
        exact ⟨fun j => .inr (cs2 j), fun j => (ih j (cs2 j)).mpr (hchs j), ⟨cs2, fun _ => rfl, hst⟩⟩
  constructor
  · rintro ⟨q, hacc, hrun⟩
    cases q with
    | inl q1 => exact Or.inl ⟨q1, hacc, (hl t q1).mp hrun⟩
    | inr q2 => exact Or.inr ⟨q2, hacc, (hr t q2).mp hrun⟩
  · rintro (⟨q1, hacc, hrun⟩ | ⟨q2, hacc, hrun⟩)
    · exact ⟨.inl q1, hacc, (hl t q1).mpr hrun⟩
    · exact ⟨.inr q2, hacc, (hr t q2).mpr hrun⟩

/-- Empty-language `k`-tape NFTA (for `⊥`). -/
@[reducible] def treeBotNFTA (Γ : Type v) (rk : Γ → Nat) (k : Nat) : SyncNFTA Γ rk PUnit k where
  step := fun _ _ _ => False
  acc := fun _ => False
  step_valid := fun _ _ _ h => nomatch h
  sync := fun _ ⟨_, h, _⟩ => nomatch h

/-- Synchronous equality NFTA (`y_i = y_j`) intersected with `U^k`. -/
@[reducible] def treeEqNFTA {Γ : Type v} {rk : Γ → Nat} {QU : Type v}
    (M_U : SyncNFTA Γ rk QU 1) {k : Nat} (i j : Fin k) :
    SyncNFTA Γ rk (Fin k → Option QU) k where
  step := fun a cs q => (treeUnivNFTA M_U k).step a cs q ∧ a i = a j
  acc := (treeUnivNFTA M_U k).acc
  step_valid := fun _ _ _ h => h.1.1
  sync := by
    rintro t ⟨q, hacc, hrun⟩
    have h1 : SyncNFTA.RunAt (treeUnivNFTA M_U k) t q := by
      clear hacc; induction t generalizing q with
      | node a ch ih => rcases hrun with ⟨cs, hchs, ⟨h, _⟩⟩; exact ⟨cs, fun l => ih l (cs l) (hchs l), h⟩
    exact (treeUnivNFTA M_U k).sync t ⟨q, hacc, h1⟩

theorem treeEqNFTA_accepts_tconv {Γ : Type v} {rk : Γ → Nat} {QU : Type v}
    (M_U : SyncNFTA Γ rk QU 1) {k : Nat} (hk : 0 < k) (i j : Fin k) (ts : Fin k → RTree Γ rk) :
    (treeEqNFTA M_U i j).Accepts (tconvFull ts) ↔
      (∀ l, M_U.Accepts (tconv1 (ts l))) ∧ ts i = ts j := by
  have hrun_eq : ∀ (N : Nat) (optTs : Fin k → Option (RTree Γ rk))
      (hval : ∃ l, optTs l ≠ none) (q : Fin k → Option QU),
      maxFin (fun r => optHeight (optTs r)) ≤ N →
      (SyncNFTA.RunAt (treeEqNFTA M_U i j) (tconv optTs) q ↔
       SyncNFTA.RunAt (treeUnivNFTA M_U k) (tconv optTs) q ∧ optTs i = optTs j) := by
    intro N
    induction N with
    | zero =>
      intro optTs hval _ hle
      exfalso; rcases hval with ⟨l, hl⟩
      cases h : optTs l with
      | none => exact hl h
      | some t =>
        have h1 := le_maxFin (fun r => optHeight (optTs r)) l
        rw [h] at h1
        have h0 : optHeight (some t) = t.height := rfl
        rw [h0] at h1
        have := t.height_pos; omega
    | succ N ih =>
      intro optTs hval q hle
      rw [tconv_unfold]
      constructor
      · rintro ⟨cs, hchs, ⟨hstU, hrootEq⟩⟩
        dsimp only at hrootEq
        have hch : ∀ l : Fin (tupleRk rk (fun r => optRoot (optTs r))),
            SyncNFTA.RunAt (treeUnivNFTA M_U k) (tconv (fun r => optChild (optTs r) l.val)) (cs l) ∧
            optChild (optTs i) l.val = optChild (optTs j) l.val := fun l =>
          (ih (fun r => optChild (optTs r) l.val) (exists_optChild_of_lt_tupleRk optTs l.isLt) (cs l)
            (by have := optHeight_child_lt optTs l.isLt; omega)).mp (hchs l)
        refine ⟨⟨cs, fun l => (hch l).1, hstU⟩, ?_⟩
        cases hi : optTs i with
        | none =>
          cases hj : optTs j with
          | none => rfl
          | some tj =>
            cases tj; rw [hi, hj] at hrootEq; exact nomatch hrootEq
        | some ti =>
          cases hj : optTs j with
          | none => cases ti; rw [hi, hj] at hrootEq; exact nomatch hrootEq
          | some tj =>
            cases ti with
            | node ci chi =>
              cases tj with
              | node cj chj =>
                rw [hi, hj] at hrootEq
                have hcEq : ci = cj := Option.some.inj hrootEq
                subst hcEq
                congr 1; congr 1
                funext l
                have hl : l.val < tupleRk rk (fun r => optRoot (optTs r)) :=
                  Nat.lt_of_lt_of_le l.isLt (by have := le_tupleRk rk (fun r => optRoot (optTs r)) i; rw [hi] at this; exact this)
                have hchl := (hch ⟨l.val, hl⟩).2
                rw [hi, hj] at hchl
                simp only [optChild, dite_pos l.isLt, Option.some.injEq] at hchl
                exact hchl
      · rintro ⟨⟨cs, hchs, hstU⟩, heq⟩
        refine ⟨cs, fun l => ?_, ⟨hstU, by dsimp only; rw [heq]⟩⟩
        exact (ih (fun r => optChild (optTs r) l.val) (exists_optChild_of_lt_tupleRk optTs l.isLt) (cs l)
          (by have := optHeight_child_lt optTs l.isLt; omega)).mpr ⟨hchs l, by rw [heq]⟩
  have hval : ∃ l : Fin k, (some (ts l) : Option (RTree Γ rk)) ≠ none := ⟨⟨0, hk⟩, Option.some_ne_none _⟩
  rw [← treeUnivNFTA_accepts_tconv M_U hk ts]
  constructor
  · rintro ⟨q, hacc, hrun⟩
    rcases (hrun_eq (maxFin (fun l => optHeight (some (ts l)))) (fun l => some (ts l)) hval q (Nat.le_refl _)).mp hrun with ⟨hU, heq⟩
    exact ⟨⟨q, hacc, hU⟩, Option.some.inj heq⟩
  · rintro ⟨⟨q, hacc, hU⟩, heq⟩
    exact ⟨q, hacc, (hrun_eq (maxFin (fun l => optHeight (some (ts l)))) (fun l => some (ts l)) hval q (Nat.le_refl _)).mpr ⟨hU, congrArg some heq⟩⟩

/-- Non-vacuous automaton certificate for a closed tree sentence `φ : Formula arity 0`:
    every closed quantifier subformula (`∃`, `∃∞`, `∃^ram`) carries an explicit compiled
    finite-state `SyncNFTA` whose fringe set (`E_exists`, `E_inf`, `E_ram`) decides its truth value. -/
inductive TreeClosedCert {τ : Type u} {arity : τ → Nat} {Γ : Type v} {rk : Γ → Nat} [FinType Γ]
    (P : TreePres τ arity Γ rk) : Formula arity 0 → Prop where
  | bot : TreeClosedCert P .bot
  | or {φ ψ : Formula arity 0} : TreeClosedCert P φ → TreeClosedCert P ψ → TreeClosedCert P (.or φ ψ)
  | and {φ ψ : Formula arity 0} : TreeClosedCert P φ → TreeClosedCert P ψ → TreeClosedCert P (.and φ ψ)
  | neg {φ : Formula arity 0} : TreeClosedCert P φ → TreeClosedCert P (.neg φ)
  | ex {φ : Formula arity 1} (Q : Type v) [FinType Q] (M : SyncNFTA Γ rk Q 1) :
      (∀ ts : Fin 1 → RTree Γ rk, M.Accepts (tconvFull ts) ↔
        ∃ hU : (∀ i, P.M_U.Accepts (tconv1 (ts i))), φ.eval P.toStruct (fun i => ⟨ts i, hU i⟩)) →
      ((∃ q : Q, M.acc q ∧ E_exists M q) ↔
        (Formula.ex φ).eval P.toStruct (fun i => absurd i.isLt (Nat.not_lt_zero _))) →
      TreeClosedCert P (.ex φ)
  | exInf {φ : Formula arity 1} (Q : Type v) [FinType Q] (M : SyncNFTA Γ rk Q 1) :
      (∀ ts : Fin 1 → RTree Γ rk, M.Accepts (tconvFull ts) ↔
        ∃ hU : (∀ i, P.M_U.Accepts (tconv1 (ts i))), φ.eval P.toStruct (fun i => ⟨ts i, hU i⟩)) →
      ((∃ q : Q, M.acc q ∧ E_inf M q) ↔
        (Formula.exInf φ).eval P.toStruct (fun i => absurd i.isLt (Nat.not_lt_zero _))) →
      TreeClosedCert P (.exInf φ)
  | exRam {φ : Formula arity 2} (Q : Type v) [FinType Q] (M : SyncNFTA Γ rk Q 2) :
      (∀ ts : Fin 2 → RTree Γ rk, M.Accepts (tconvFull ts) ↔
        ∃ hU : (∀ i, P.M_U.Accepts (tconv1 (ts i))), φ.eval P.toStruct (fun i => ⟨ts i, hU i⟩)) →
      ((∃ q : Q, M.acc q ∧ E_ram M q) ↔
        (Formula.exRam φ).eval P.toStruct (fun i => absurd i.isLt (Nat.not_lt_zero _))) →
      TreeClosedCert P (.exRam φ)

/-- Compiled form of a `k`-variable formula over a tree-automatic presentation:
    a non-vacuous fringe-automaton certificate (`TreeClosedCert`) when `k = 0`,
    or a finite-state `SyncNFTA` when `k ≥ 1`. -/
def TreeFormulaSpec {τ : Type u} {arity : τ → Nat} {Γ : Type v} {rk : Γ → Nat} [FinType Γ]
    (P : TreePres τ arity Γ rk) : {k : Nat} → Formula arity k → Prop
  | 0, φ => TreeClosedCert P φ
  | k + 1, φ =>
    ∃ (Q : Type v) (_ : FinType Q) (M : SyncNFTA Γ rk Q (k + 1)),
      ∀ ts : Fin (k + 1) → RTree Γ rk,
        M.Accepts (tconvFull ts) ↔
          ∃ hU : (∀ i, P.M_U.Accepts (tconv1 (ts i))),
            φ.eval P.toStruct (fun i => ⟨ts i, hU i⟩)

/-- **End-to-End Full-Formula Compilation Theorem for Tree-Automatic Structures (`prop:tree-upper`)**:
    For ANY injective tree-automatic presentation `P` (with non-zero relation arities) and ANY
    full formula `φ : Formula arity k` in `FO[∃, ∃∞, ∃^ram]` (arbitrary alternation depth!),
    `φ` compiles to an exact finite-state `SyncNFTA` (for `k ≥ 1`) or a non-vacuous fringe-automaton
    certificate `TreeClosedCert P φ` (for `k = 0`), wired directly into `treeExistsNFTA_iff`,
    `treeInfNFTA_iff`, `treeRamNFTA_iff`, and their closed forms. -/
theorem tree_fullFormula_compile {τ : Type u} {arity : τ → Nat} {Γ : Type v} {rk : Γ → Nat}
    [FinType Γ] (P : TreePres τ arity Γ rk) (hArity : ∀ R : τ, 0 < arity R) :
    ∀ {k : Nat} (φ : Formula arity k), NoUncMod φ → TreeFormulaSpec P φ := by
  letI : FinType P.QU := P.finQU
  letI : ∀ R, FinType (P.QR R) := P.finQR
  intro k φ hNo
  induction φ with
  | @bot k =>
    cases k with
    | zero => exact .bot
    | succ k' =>
      refine ⟨PUnit, ⟨[PUnit.unit], fun x => by cases x; simp, by simp⟩, treeBotNFTA Γ rk (k' + 1), fun ts => ?_⟩
      constructor
      · rintro ⟨_, h, _⟩; exact nomatch h
      · rintro ⟨_, h⟩; exact nomatch h
  | @eq k i j =>
    cases k with
    | zero => exact absurd i.isLt (Nat.not_lt_zero _)
    | succ k' =>
      refine ⟨Fin (k' + 1) → Option P.QU, inferInstance, treeEqNFTA P.M_U i j, fun ts => ?_⟩
      rw [treeEqNFTA_accepts_tconv P.M_U (Nat.zero_lt_succ k') i j ts]
      exact ⟨fun ⟨hU, heq⟩ => ⟨hU, Subtype.ext heq⟩, fun ⟨hU, heq⟩ => ⟨hU, congrArg Subtype.val heq⟩⟩
  | @rel k R args =>
    cases k with
    | zero => exact absurd (args ⟨0, hArity R⟩).isLt (Nat.not_lt_zero _)
    | succ k' =>
      refine ⟨(Fin (k' + 1) → Option P.QU) × Option (P.QR R), inferInstance,
        treeLiftNFTA P.M_U (P.M_R R) args, fun ts => ?_⟩
      rw [treeLiftNFTA_accepts_tconv P.M_U (hArity R) (Nat.zero_lt_succ k') (P.M_R R) args ts]
      exact ⟨fun ⟨hU, hR⟩ => ⟨hU, hR⟩, fun ⟨hU, hR⟩ => ⟨hU, hR⟩⟩
  | @or k φ ψ ih1 ih2 =>
    cases k with
    | zero => exact .or (ih1 hNo.1) (ih2 hNo.2)
    | succ k' =>
      rcases ih1 hNo.1 with ⟨Q1, fQ1, M1, hM1⟩
      rcases ih2 hNo.2 with ⟨Q2, fQ2, M2, hM2⟩
      letI : FinType Q1 := fQ1
      letI : FinType Q2 := fQ2
      refine ⟨Q1 ⊕ Q2, inferInstance, treeOrNFTA M1 M2, fun ts => ?_⟩
      rw [treeOrNFTA_accepts, hM1, hM2]
      exact ⟨fun h => h.elim (fun ⟨hU, h1⟩ => ⟨hU, Or.inl h1⟩) (fun ⟨hU, h2⟩ => ⟨hU, Or.inr h2⟩),
             fun ⟨hU, h⟩ => h.elim (fun h1 => Or.inl ⟨hU, h1⟩) (fun h2 => Or.inr ⟨hU, h2⟩)⟩
  | @and k φ ψ ih1 ih2 =>
    cases k with
    | zero => exact .and (ih1 hNo.1) (ih2 hNo.2)
    | succ k' =>
      rcases ih1 hNo.1 with ⟨Q1, fQ1, M1, hM1⟩
      rcases ih2 hNo.2 with ⟨Q2, fQ2, M2, hM2⟩
      letI : FinType Q1 := fQ1
      letI : FinType Q2 := fQ2
      refine ⟨Q1 × Q2, inferInstance, treeAndNFTA M1 M2, fun ts => ?_⟩
      rw [treeAndNFTA_accepts, hM1, hM2]
      exact ⟨fun ⟨⟨hU, h1⟩, ⟨_, h2⟩⟩ => ⟨hU, h1, h2⟩, fun ⟨hU, h1, h2⟩ => ⟨⟨hU, h1⟩, ⟨hU, h2⟩⟩⟩
  | @neg k φ ih =>
    cases k with
    | zero => exact .neg (ih hNo)
    | succ k' =>
      rcases ih hNo with ⟨Q1, fQ1, M1, hM1⟩
      letI : FinType Q1 := fQ1
      refine ⟨(Fin (k' + 1) → Option P.QU) × (Q1 → Bool), inferInstance, treeComplNFTA P.M_U M1, fun ts => ?_⟩
      rw [treeComplNFTA_accepts_tconv P.M_U (Nat.zero_lt_succ k') M1 ts, hM1]
      exact ⟨fun ⟨hU, hnot⟩ => ⟨hU, fun h => hnot ⟨hU, h⟩⟩, fun ⟨hU, hnot⟩ => ⟨hU, fun ⟨_, h⟩ => hnot h⟩⟩
  | @ex k φ ih =>
    rcases ih hNo with ⟨Q1, fQ1, M1, hM1⟩
    letI : FinType Q1 := fQ1
    cases k with
    | zero =>
      refine TreeClosedCert.ex Q1 M1 hM1 ?_
      rw [← tree_exists_closed_iff M1]
      constructor
      · rintro ⟨s, hs⟩
        have hpad : padTree1 0 s = tconvFull (fun _ : Fin 1 => s) := by
          dsimp only [padTree1, tconvFull]; congr 1
        rw [hpad] at hs
        rcases (hM1 (fun _ => s)).mp hs with ⟨hU, hev⟩
        refine ⟨⟨s, hU ⟨0, Nat.zero_lt_succ 0⟩⟩, ?_⟩
        have hsn : snoc1 (fun i : Fin 0 => (absurd i.isLt (Nat.not_lt_zero _) : P.Univ)) ⟨s, hU ⟨0, Nat.zero_lt_succ 0⟩⟩ =
            (fun i : Fin 1 => ⟨s, hU i⟩) := by
          funext i; apply Subtype.ext; simp [snoc1]
        exact hsn.symm ▸ hev
      · rintro ⟨⟨s, hUs⟩, hev⟩
        refine ⟨s, ?_⟩
        have hpad : padTree1 0 s = tconvFull (fun _ : Fin 1 => s) := by
          dsimp only [padTree1, tconvFull]; congr 1
        rw [hpad]
        refine (hM1 (fun _ => s)).mpr ⟨fun _ => hUs, ?_⟩
        have hsn : (fun i : Fin 1 => (⟨s, hUs⟩ : P.Univ)) =
            snoc1 (fun i : Fin 0 => (absurd i.isLt (Nat.not_lt_zero _) : P.Univ)) ⟨s, hUs⟩ := by
          funext i; apply Subtype.ext; simp [snoc1]
        exact hsn.symm ▸ hev
    | succ k' =>
      refine ⟨Q1, fQ1, treeExistsNFTA M1, fun ts => ?_⟩
      rw [treeExistsNFTA_iff (Nat.zero_lt_succ k') M1 ts]
      constructor
      · rintro ⟨s, hs⟩
        rcases (hM1 (snoc1 ts s)).mp hs with ⟨hU, hev⟩
        have hUts : ∀ i : Fin (k' + 1), P.M_U.Accepts (tconv1 (ts i)) := fun i => by
          have := hU ⟨i.val, by omega⟩; simp [snoc1, i.isLt] at this; exact this
        have hUs : P.M_U.Accepts (tconv1 s) := by
          have := hU ⟨k' + 1, by omega⟩; simp [snoc1] at this; exact this
        refine ⟨hUts, ⟨s, hUs⟩, ?_⟩
        have hsn : snoc1 (fun i : Fin (k' + 1) => (⟨ts i, hUts i⟩ : P.Univ)) ⟨s, hUs⟩ =
            (fun i : Fin (k' + 2) => ⟨snoc1 ts s i, hU i⟩) := by
          funext i; apply Subtype.ext; dsimp only [snoc1]
          by_cases h : i.val < k' + 1 <;> simp [h]
        exact hsn.symm ▸ hev
      · rintro ⟨hUts, ⟨s, hUs⟩, hev⟩
        refine ⟨s, (hM1 (snoc1 ts s)).mpr ?_⟩
        have hU : ∀ i : Fin (k' + 2), P.M_U.Accepts (tconv1 (snoc1 ts s i)) := fun i => by
          dsimp only [snoc1]; by_cases h : i.val < k' + 1; rw [dite_pos h]; exact hUts _; rw [dite_neg h]; exact hUs
        refine ⟨hU, ?_⟩
        have hsn : (fun i : Fin (k' + 2) => (⟨snoc1 ts s i, hU i⟩ : P.Univ)) =
            snoc1 (fun i : Fin (k' + 1) => (⟨ts i, hUts i⟩ : P.Univ)) ⟨s, hUs⟩ := by
          funext i; apply Subtype.ext; dsimp only [snoc1]
          by_cases h : i.val < k' + 1 <;> simp [h]
        exact hsn.symm ▸ hev
  | @exInf k φ ih =>
    rcases ih hNo with ⟨Q1, fQ1, M1, hM1⟩
    letI : FinType Q1 := fQ1
    cases k with
    | zero =>
      refine TreeClosedCert.exInf Q1 M1 hM1 ?_
      rw [← tree_inf_closed_iff M1]
      constructor
      · rintro ⟨s, hinj, hs⟩
        have hpad : ∀ n, padTree1 0 (s n) = tconvFull (fun _ : Fin 1 => s n) := fun n => by
          dsimp only [padTree1, tconvFull]; congr 1
        have hUn : ∀ n, ∀ i : Fin 1, P.M_U.Accepts (tconv1 (s n)) := fun n => by
          have h := hs n; dsimp only at h; rw [hpad n] at h; exact ((hM1 (fun _ => s n)).mp h).1
        refine ⟨fun n => ⟨s n, hUn n ⟨0, Nat.zero_lt_succ 0⟩⟩,
          fun a b hab => hinj (congrArg Subtype.val hab), fun n => ?_⟩
        dsimp only
        have h := hs n; dsimp only at h; rw [hpad n] at h
        have hev := ((hM1 (fun _ => s n)).mp h).2
        have hsn : snoc1 (fun i : Fin 0 => (absurd i.isLt (Nat.not_lt_zero _) : P.Univ)) ⟨s n, hUn n ⟨0, Nat.zero_lt_succ 0⟩⟩ =
            (fun i : Fin 1 => ⟨s n, hUn n i⟩) := by
          funext i; apply Subtype.ext; simp [snoc1]
        exact hsn.symm ▸ hev
      · rintro ⟨s, hinj, hs⟩
        refine ⟨fun n => (s n).val, fun a b hab => hinj (Subtype.ext hab), fun n => ?_⟩
        dsimp only
        have hpad : padTree1 0 (s n).val = tconvFull (fun _ : Fin 1 => (s n).val) := by
          dsimp only [padTree1, tconvFull]; congr 1
        rw [hpad]
        refine (hM1 (fun _ => (s n).val)).mpr ⟨fun _ => (s n).2, ?_⟩
        have hsn : (fun i : Fin 1 => (⟨(s n).val, (s n).2⟩ : P.Univ)) =
            snoc1 (fun i : Fin 0 => (absurd i.isLt (Nat.not_lt_zero _) : P.Univ)) (s n) := by
          funext i; apply Subtype.ext; simp [snoc1]
        exact hsn.symm ▸ hs n
    | succ k' =>
      refine ⟨Q1 × Bool, inferInstance, treeInfNFTA M1, fun ts => ?_⟩
      rw [treeInfNFTA_iff (Nat.zero_lt_succ k') M1 ts]
      constructor
      · rintro ⟨s, hinj, hs⟩
        have hU0 : ∀ n, ∀ i : Fin (k' + 2), P.M_U.Accepts (tconv1 (snoc1 ts (s n) i)) :=
          fun n => ((hM1 (snoc1 ts (s n))).mp (hs n)).1
        have hUts : ∀ i : Fin (k' + 1), P.M_U.Accepts (tconv1 (ts i)) := fun i => by
          have := hU0 0 ⟨i.val, by omega⟩; simp [snoc1, i.isLt] at this; exact this
        have hUs : ∀ n, P.M_U.Accepts (tconv1 (s n)) := fun n => by
          have := hU0 n ⟨k' + 1, by omega⟩; simp [snoc1] at this; exact this
        refine ⟨hUts, fun n => ⟨s n, hUs n⟩, fun a b hab => hinj (congrArg Subtype.val hab), fun n => ?_⟩
        dsimp only
        have hev := ((hM1 (snoc1 ts (s n))).mp (hs n)).2
        have hsn : snoc1 (fun i : Fin (k' + 1) => (⟨ts i, hUts i⟩ : P.Univ)) ⟨s n, hUs n⟩ =
            (fun i : Fin (k' + 2) => ⟨snoc1 ts (s n) i, hU0 n i⟩) := by
          funext i; apply Subtype.ext; dsimp only [snoc1]
          by_cases h : i.val < k' + 1 <;> simp [h]
        exact hsn.symm ▸ hev
      · rintro ⟨hUts, s, hinj, hs⟩
        refine ⟨fun n => (s n).val, fun a b hab => hinj (Subtype.ext hab), fun n => (hM1 (snoc1 ts (s n).val)).mpr ?_⟩
        have hU : ∀ i : Fin (k' + 2), P.M_U.Accepts (tconv1 (snoc1 ts (s n).val i)) := fun i => by
          dsimp only [snoc1]; by_cases h : i.val < k' + 1; rw [dite_pos h]; exact hUts _; rw [dite_neg h]; exact (s n).2
        refine ⟨hU, ?_⟩
        have hsn : (fun i : Fin (k' + 2) => (⟨snoc1 ts (s n).val i, hU i⟩ : P.Univ)) =
            snoc1 (fun i : Fin (k' + 1) => (⟨ts i, hUts i⟩ : P.Univ)) (s n) := by
          funext i; apply Subtype.ext; dsimp only [snoc1]
          by_cases h : i.val < k' + 1 <;> simp [h]
        exact hsn.symm ▸ hs n
  | @exRam k φ ih =>
    rcases ih hNo with ⟨Q1, fQ1, M1, hM1⟩
    letI : FinType Q1 := fQ1
    cases k with
    | zero =>
      refine TreeClosedCert.exRam Q1 M1 hM1 ?_
      rw [← tree_ram_closed_iff M1]
      have hpad : ∀ s1 s2 : RTree Γ rk,
          padTree2 0 s1 s2 = tconvFull (snoc2 (fun i : Fin 0 => absurd i.isLt (Nat.not_lt_zero _)) s1 s2) := by
        intro s1 s2; dsimp only [padTree2, tconvFull]; congr 1
        funext i; dsimp only [snoc2]
        by_cases h1 : i.val < 0
        · exact absurd h1 (Nat.not_lt_zero _)
        · by_cases h2 : i.val = 0 <;> simp [h1, h2]
      constructor
      · rintro ⟨s, hinj, hcl⟩
        have hUij : ∀ i j, i < j → ∀ l : Fin 2, P.M_U.Accepts (tconv1 (snoc2 (fun i : Fin 0 => absurd i.isLt (Nat.not_lt_zero _)) (s i) (s j) l)) :=
          fun i j hij => by have h := hcl i j hij; dsimp only at h; rw [hpad] at h; exact ((hM1 _).mp h).1
        have hUs : ∀ n, P.M_U.Accepts (tconv1 (s n)) := fun n => by
          have := hUij n (n + 1) (Nat.lt_succ_self n) ⟨0, Nat.zero_lt_succ 1⟩
          simp [snoc2] at this; exact this
        refine ⟨fun n => ⟨s n, hUs n⟩, fun a b hab => hinj (congrArg Subtype.val hab), fun i j hij => ?_⟩
        dsimp only
        have h := hcl i j hij; dsimp only at h; rw [hpad] at h
        have hev := ((hM1 _).mp h).2
        have hsn : snoc2 (fun l : Fin 0 => (absurd l.isLt (Nat.not_lt_zero _) : P.Univ)) ⟨s i, hUs i⟩ ⟨s j, hUs j⟩ =
            (fun l : Fin 2 => ⟨snoc2 (fun r : Fin 0 => absurd r.isLt (Nat.not_lt_zero _)) (s i) (s j) l, hUij i j hij l⟩) := by
          funext l; apply Subtype.ext; dsimp only [snoc2]
          by_cases h1 : l.val < 0; exact absurd h1 (Nat.not_lt_zero _)
          by_cases h2 : l.val = 0 <;> simp [h1, h2]
        exact hsn.symm ▸ hev
      · rintro ⟨s, hinj, hcl⟩
        refine ⟨fun n => (s n).val, fun a b hab => hinj (Subtype.ext hab), fun i j hij => ?_⟩
        dsimp only; rw [hpad]
        have hU : ∀ l : Fin 2, P.M_U.Accepts (tconv1 (snoc2 (fun r : Fin 0 => absurd r.isLt (Nat.not_lt_zero _)) (s i).val (s j).val l)) := fun l => by
          dsimp only [snoc2]; by_cases h1 : l.val < 0; exact absurd h1 (Nat.not_lt_zero _)
          by_cases h2 : l.val = 0
          · rw [dite_neg h1, ite_pos h2]; exact (s i).2
          · rw [dite_neg h1, ite_neg h2]; exact (s j).2
        refine (hM1 _).mpr ⟨hU, ?_⟩
        have hsn : (fun l : Fin 2 => (⟨snoc2 (fun r : Fin 0 => absurd r.isLt (Nat.not_lt_zero _)) (s i).val (s j).val l, hU l⟩ : P.Univ)) =
            snoc2 (fun r : Fin 0 => (absurd r.isLt (Nat.not_lt_zero _) : P.Univ)) (s i) (s j) := by
          funext l; apply Subtype.ext; dsimp only [snoc2]
          by_cases h1 : l.val < 0; exact absurd h1 (Nat.not_lt_zero _)
          by_cases h2 : l.val = 0 <;> simp [h1, h2]
        exact hsn.symm ▸ hcl i j hij
    | succ k' =>
      refine ⟨Q1 × Bool, inferInstance, treeRamNFTA M1, fun ts => ?_⟩
      rw [treeRamNFTA_iff (Nat.zero_lt_succ k') M1 ts]
      constructor
      · rintro ⟨s, hinj, hcl⟩
        have hUij : ∀ i j, i < j → ∀ l : Fin (k' + 3), P.M_U.Accepts (tconv1 (snoc2 ts (s i) (s j) l)) :=
          fun i j hij => ((hM1 (snoc2 ts (s i) (s j))).mp (hcl i j hij)).1
        have hUts : ∀ l : Fin (k' + 1), P.M_U.Accepts (tconv1 (ts l)) := fun l => by
          have := hUij 0 1 (Nat.lt_succ_self 0) ⟨l.val, by omega⟩; simp [snoc2, l.isLt] at this; exact this
        have hUs : ∀ n, P.M_U.Accepts (tconv1 (s n)) := fun n => by
          have := hUij n (n + 1) (Nat.lt_succ_self n) ⟨k' + 1, by omega⟩; simp [snoc2] at this; exact this
        refine ⟨hUts, fun n => ⟨s n, hUs n⟩, fun a b hab => hinj (congrArg Subtype.val hab), fun i j hij => ?_⟩
        dsimp only
        have hev := ((hM1 (snoc2 ts (s i) (s j))).mp (hcl i j hij)).2
        have hsn : snoc2 (fun l : Fin (k' + 1) => (⟨ts l, hUts l⟩ : P.Univ)) ⟨s i, hUs i⟩ ⟨s j, hUs j⟩ =
            (fun l : Fin (k' + 3) => ⟨snoc2 ts (s i) (s j) l, hUij i j hij l⟩) := by
          funext l; apply Subtype.ext; dsimp only [snoc2]
          by_cases h1 : l.val < k' + 1; simp [h1]
          by_cases h2 : l.val = k' + 1 <;> simp [h1, h2]
        exact hsn.symm ▸ hev
      · rintro ⟨hUts, s, hinj, hcl⟩
        refine ⟨fun n => (s n).val, fun a b hab => hinj (Subtype.ext hab), fun i j hij => (hM1 (snoc2 ts (s i).val (s j).val)).mpr ?_⟩
        have hU : ∀ l : Fin (k' + 3), P.M_U.Accepts (tconv1 (snoc2 ts (s i).val (s j).val l)) := fun l => by
          dsimp only [snoc2]
          by_cases h1 : l.val < k' + 1
          · rw [dite_pos h1]; exact hUts _
          · rw [dite_neg h1]
            by_cases h2 : l.val = k' + 1
            · rw [ite_pos h2]; exact (s i).2
            · rw [ite_neg h2]; exact (s j).2
        refine ⟨hU, ?_⟩
        have hsn : (fun l : Fin (k' + 3) => (⟨snoc2 ts (s i).val (s j).val l, hU l⟩ : P.Univ)) =
            snoc2 (fun l : Fin (k' + 1) => (⟨ts l, hUts l⟩ : P.Univ)) (s i) (s j) := by
          funext l; apply Subtype.ext; dsimp only [snoc2]
          by_cases h1 : l.val < k' + 1; simp [h1]
          by_cases h2 : l.val = k' + 1 <;> simp [h1, h2]
        exact hsn.symm ▸ hcl i j hij
  | exUnc _ => exact nomatch hNo
  | exMod _ _ _ => exact nomatch hNo

/-! ## 6. Full-Formula Compilation for Injective `ω`-Automatic Structures (`Σ_n[∃, ∃∞, ∃^{>ℵ_0}]`) -/

/-- Well-ordering principle on `Nat` (zero-Mathlib helper for generalized-Büchi flag proofs). -/
private theorem natMinOf {P : Nat → Prop} : ∀ n, P n → ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hlt : ∃ k < n, P k
    · rcases hlt with ⟨k, hk, hPk⟩; exact ih k hk hPk
    · exact ⟨n, hn, fun k hk hPk => hlt ⟨k, hk, hPk⟩⟩

/-- A `k`-tape NBA with parameter alphabet `Fin k → Γ` and `0` witness tracks (matches `chainNBA`!). -/
abbrev OmegaNBA (Γ : Type v) (Q : Type v) (k : Nat) := NBA (Fin k → Γ) Unit Q 0

/-- Acceptance of a `k`-tuple of `ω`-words `u : Fin k → Nat → Γ` by `M : OmegaNBA Γ Q k`. -/
def OmegaNBA.AcceptsTuple {Γ Q : Type v} {k : Nat} (M : OmegaNBA Γ Q k)
    (u : Fin k → Nat → Γ) : Prop :=
  M.Accepts (fun t i => u i t) (fun i => absurd i.isLt (Nat.not_lt_zero _))

/-- An injective `ω`-automatic presentation over finite alphabet `Γ`. -/
structure OmegaPres (τ : Type u) (arity : τ → Nat) (Γ : Type v) [FinType Γ] where
  QU : Type v
  finQU : FinType QU
  M_U : OmegaNBA Γ QU 1
  nonemptyU : ∃ w : Nat → Γ, M_U.AcceptsTuple (fun _ => w)
  QR : τ → Type v
  finQR : ∀ R, FinType (QR R)
  M_R : (R : τ) → OmegaNBA Γ (QR R) (arity R)

def OmegaPres.Univ {τ : Type u} {arity : τ → Nat} {Γ : Type v} [FinType Γ]
    (P : OmegaPres τ arity Γ) : Type v :=
  { w : Nat → Γ // P.M_U.AcceptsTuple (fun _ => w) }

def OmegaPres.toStruct {τ : Type u} {arity : τ → Nat} {Γ : Type v} [FinType Γ]
    (P : OmegaPres τ arity Γ) : RelStruct τ arity P.Univ where
  nonempty := let ⟨w, hw⟩ := P.nonemptyU; ⟨⟨w, hw⟩⟩
  interp := fun R ws => (P.M_R R).AcceptsTuple (fun l => (ws l).val)

/-- 2-flag generalized-Büchi intersection of two `k`-tape NBAs (`Q1 × Q2 × Bool`). -/
def omegaAndNBA {Γ Q1 Q2 : Type v} {k : Nat}
    (M1 : OmegaNBA Γ Q1 k) (M2 : OmegaNBA Γ Q2 k) : OmegaNBA Γ (Q1 × Q2 × Bool) k where
  init := fun s => M1.init s.1 ∧ M2.init s.2.1 ∧ s.2.2 = false
  step := fun p a _ q =>
    M1.step p.1 a (fun i => absurd i.isLt (Nat.not_lt_zero _)) q.1 ∧
    M2.step p.2.1 a (fun i => absurd i.isLt (Nat.not_lt_zero _)) q.2.1 ∧
    q.2.2 = if p.2.2 = false then decide (M1.acc p.1) else !decide (M2.acc p.2.1)
  acc := fun s => s.2.2 = true ∧ M2.acc s.2.1

theorem omegaAndNBA_accepts {Γ Q1 Q2 : Type v} {k : Nat}
    (M1 : OmegaNBA Γ Q1 k) (M2 : OmegaNBA Γ Q2 k) (u : Fin k → Nat → Γ) :
    (omegaAndNBA M1 M2).AcceptsTuple u ↔ M1.AcceptsTuple u ∧ M2.AcceptsTuple u := by
  constructor
  · rintro ⟨ρ, ⟨h0, htr⟩, hinf⟩
    refine ⟨⟨fun t => (ρ t).1, ⟨h0.1, fun t => (htr t).1⟩, ?_⟩,
            ⟨fun t => (ρ t).2.1, ⟨h0.2.1, fun t => (htr t).2.1⟩, ?_⟩⟩
    · intro N
      rcases hinf N with ⟨t1, ht1N, hacc1⟩
      have hnextF : (ρ (t1 + 1)).2.2 = false := by
        have hstep := (htr t1).2.2
        rw [hacc1.1] at hstep; simp [hacc1.2] at hstep; exact hstep
      rcases hinf (t1 + 1) with ⟨t2, ht2, hacc2⟩
      have hex : (ρ (t1 + 1 + (t2 - (t1 + 1)))).2.2 = true := by
        have : t1 + 1 + (t2 - (t1 + 1)) = t2 := by omega
        rw [this]; exact hacc2.1
      rcases natMinOf (P := fun d => (ρ (t1 + 1 + d)).2.2 = true) (t2 - (t1 + 1)) hex with ⟨dMin, hdT, hdMin⟩
      have hdPos : 0 < dMin := by
        cases hd : dMin with
        | zero => rw [hd, Nat.add_zero] at hdT; rw [hnextF] at hdT; exact absurd hdT (by decide)
        | succ _ => exact Nat.zero_lt_succ _
      have hprevF : (ρ (t1 + 1 + (dMin - 1))).2.2 = false := by
        have hnot := hdMin (dMin - 1) (by omega)
        cases hb : (ρ (t1 + 1 + (dMin - 1))).2.2
        · rfl
        · exact absurd hb hnot
      have hstep := (htr (t1 + 1 + (dMin - 1))).2.2
      rw [hprevF] at hstep
      have hidx : t1 + 1 + (dMin - 1) + 1 = t1 + 1 + dMin := by omega
      rw [hidx, hdT] at hstep
      simp only [ite_true] at hstep
      exact ⟨t1 + 1 + (dMin - 1), by omega, of_decide_eq_true hstep.symm⟩
    · intro N; rcases hinf N with ⟨t, ht, hacc⟩; exact ⟨t, ht, hacc.2⟩
  · rintro ⟨⟨ρ1, ⟨h01, htr1⟩, hinf1⟩, ⟨ρ2, ⟨h02, htr2⟩, hinf2⟩⟩
    let flag : Nat → Bool := Nat.rec (motive := fun _ => Bool) false fun t prev =>
      if prev = false then decide (M1.acc (ρ1 t)) else !decide (M2.acc (ρ2 t))
    have hflagSucc : ∀ t, flag (t + 1) =
        if flag t = false then decide (M1.acc (ρ1 t)) else !decide (M2.acc (ρ2 t)) := fun _ => rfl
    refine ⟨fun t => (ρ1 t, ρ2 t, flag t), ⟨⟨h01, h02, rfl⟩,
      fun t => ⟨htr1 t, htr2 t, hflagSucc t⟩⟩, fun N => ?_⟩
    have hreachT : ∀ M, ∃ t ≥ M, flag t = true := by
      intro M
      rcases hinf1 M with ⟨t1, ht1, hacc1⟩
      cases hf : flag t1 with
      | true => exact ⟨t1, ht1, hf⟩
      | false =>
        refine ⟨t1 + 1, by omega, ?_⟩
        rw [hflagSucc, hf]; simp [hacc1]
    rcases hreachT N with ⟨t0, ht0, hfl0⟩
    rcases hinf2 t0 with ⟨t2, ht2, hacc2⟩
    have hex2 : M2.acc (ρ2 (t0 + (t2 - t0))) := by
      have : t0 + (t2 - t0) = t2 := by omega
      rw [this]; exact hacc2
    rcases natMinOf (P := fun d => M2.acc (ρ2 (t0 + d))) (t2 - t0) hex2 with ⟨dMin, hd2, hdMin⟩
    have hstayT : ∀ d ≤ dMin, flag (t0 + d) = true := by
      intro d
      induction d with
      | zero => intro _; simpa using hfl0
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hnot2 : ¬ M2.acc (ρ2 (t0 + d)) := hdMin d (by omega)
        have hidx : t0 + (d + 1) = (t0 + d) + 1 := by omega
        rw [hidx, hflagSucc, hprev]
        simp [hnot2]
    exact ⟨t0 + dMin, by omega, hstayT dMin (Nat.le_refl _), hd2⟩

/-- Disjoint-sum union of two `k`-tape NBAs. -/
def omegaOrNBA {Γ Q1 Q2 : Type v} {k : Nat}
    (M1 : OmegaNBA Γ Q1 k) (M2 : OmegaNBA Γ Q2 k) : OmegaNBA Γ (Q1 ⊕ Q2) k where
  init := fun s => match s with | .inl q => M1.init q | .inr q => M2.init q
  step := fun p a _ q => match p, q with
    | .inl p1, .inl q1 => M1.step p1 a (fun i => absurd i.isLt (Nat.not_lt_zero _)) q1
    | .inr p2, .inr q2 => M2.step p2 a (fun i => absurd i.isLt (Nat.not_lt_zero _)) q2
    | _, _ => False
  acc := fun s => match s with | .inl q => M1.acc q | .inr q => M2.acc q

theorem omegaOrNBA_accepts {Γ Q1 Q2 : Type v} {k : Nat}
    (M1 : OmegaNBA Γ Q1 k) (M2 : OmegaNBA Γ Q2 k) (u : Fin k → Nat → Γ) :
    (omegaOrNBA M1 M2).AcceptsTuple u ↔ M1.AcceptsTuple u ∨ M2.AcceptsTuple u := by
  constructor
  · rintro ⟨ρ, ⟨h0, htr⟩, hinf⟩
    cases h00 : ρ 0 with
    | inl q1 =>
      have hallL : ∀ t, ∃ q : Q1, ρ t = .inl q := by
        intro t; induction t with
        | zero => exact ⟨q1, h00⟩
        | succ t ih =>
          rcases ih with ⟨qt, hqt⟩
          have hs := htr t; rw [hqt] at hs
          cases hn : ρ (t + 1) with
          | inl qn => exact ⟨qn, rfl⟩
          | inr _ => rw [hn] at hs; exact nomatch hs
      let ρ1 : Nat → Q1 := fun t => Classical.choose (hallL t)
      have hρ1 : ∀ t, ρ t = .inl (ρ1 t) := fun t => Classical.choose_spec (hallL t)
      left
      refine ⟨ρ1, ⟨?_, fun t => ?_⟩, fun N => ?_⟩
      · have h := h0; rw [hρ1 0] at h; exact h
      · have h := htr t; rw [hρ1 t, hρ1 (t + 1)] at h; exact h
      · rcases hinf N with ⟨t, ht, hacc⟩; rw [hρ1 t] at hacc; exact ⟨t, ht, hacc⟩
    | inr q2 =>
      have hallR : ∀ t, ∃ q : Q2, ρ t = .inr q := by
        intro t; induction t with
        | zero => exact ⟨q2, h00⟩
        | succ t ih =>
          rcases ih with ⟨qt, hqt⟩
          have hs := htr t; rw [hqt] at hs
          cases hn : ρ (t + 1) with
          | inr qn => exact ⟨qn, rfl⟩
          | inl _ => rw [hn] at hs; exact nomatch hs
      let ρ2 : Nat → Q2 := fun t => Classical.choose (hallR t)
      have hρ2 : ∀ t, ρ t = .inr (ρ2 t) := fun t => Classical.choose_spec (hallR t)
      right
      refine ⟨ρ2, ⟨?_, fun t => ?_⟩, fun N => ?_⟩
      · have h := h0; rw [hρ2 0] at h; exact h
      · have h := htr t; rw [hρ2 t, hρ2 (t + 1)] at h; exact h
      · rcases hinf N with ⟨t, ht, hacc⟩; rw [hρ2 t] at hacc; exact ⟨t, ht, hacc⟩
  · rintro (⟨ρ1, ⟨h0, htr⟩, hinf⟩ | ⟨ρ2, ⟨h0, htr⟩, hinf⟩)
    · exact ⟨fun t => .inl (ρ1 t), ⟨h0, htr⟩, hinf⟩
    · exact ⟨fun t => .inr (ρ2 t), ⟨h0, htr⟩, hinf⟩

/-- Empty-language `k`-tape NBA (for `⊥`). -/
def omegaBotNBA (Γ : Type v) (k : Nat) : OmegaNBA Γ PUnit k where
  init := fun _ => False
  step := fun _ _ _ _ => False
  acc := fun _ => False

/-- 1-state synchronous equality `k`-tape NBA (`y_i = y_j`). -/
def omegaEqNBA (Γ : Type v) {k : Nat} (i j : Fin k) : OmegaNBA Γ PUnit k where
  init := fun _ => True
  step := fun _ a _ _ => a i = a j
  acc := fun _ => True

theorem omegaEqNBA_accepts (Γ : Type v) {k : Nat} (i j : Fin k) (u : Fin k → Nat → Γ) :
    (omegaEqNBA Γ i j).AcceptsTuple u ↔ u i = u j := by
  constructor
  · rintro ⟨_, ⟨_, htr⟩, _⟩; funext t; exact htr t
  · intro heq; exact ⟨fun _ => PUnit.unit, ⟨trivial, fun t => by dsimp only [omegaEqNBA]; rw [heq]⟩, fun N => ⟨N, Nat.le_refl N, trivial⟩⟩

/-- Lift an `m`-tape NBA along variable map `args : Fin m → Fin k` (zero padding on `ω`-words!). -/
def omegaLiftNBA {Γ Q : Type v} {m k : Nat} (M : OmegaNBA Γ Q m) (args : Fin m → Fin k) :
    OmegaNBA Γ Q k where
  init := M.init
  step := fun p a _ q => M.step p (fun l => a (args l)) (fun i => absurd i.isLt (Nat.not_lt_zero _)) q
  acc := M.acc

theorem omegaLiftNBA_accepts {Γ Q : Type v} {m k : Nat} (M : OmegaNBA Γ Q m)
    (args : Fin m → Fin k) (u : Fin k → Nat → Γ) :
    (omegaLiftNBA M args).AcceptsTuple u ↔ M.AcceptsTuple (fun l => u (args l)) :=
  Iff.rfl

/-- Generalized-Büchi `k`-fold domain NBA recognizing `U^k = L(M_U)^k`! -/
@[reducible] def omegaUnivNBA {Γ QU : Type v} (M_U : OmegaNBA Γ QU 1) : (k : Nat) →
    Σ Q : Type v, OmegaNBA Γ Q k
  | 0 => ⟨PUnit, { init := fun _ => True, step := fun _ _ _ _ => True, acc := fun _ => True }⟩
  | k + 1 =>
    let rest := omegaUnivNBA M_U k
    let Mrest : OmegaNBA Γ rest.1 (k + 1) :=
      omegaLiftNBA rest.2 (fun i : Fin k => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let Mlast : OmegaNBA Γ QU (k + 1) :=
      omegaLiftNBA M_U (fun _ : Fin 1 => ⟨k, Nat.lt_succ_self k⟩)
    ⟨rest.1 × QU × Bool, omegaAndNBA Mrest Mlast⟩

instance omegaUnivNBA_finType {Γ QU : Type v} [FinType QU] (M_U : OmegaNBA Γ QU 1) :
    (k : Nat) → FinType (omegaUnivNBA M_U k).1
  | 0 => ⟨[PUnit.unit], fun x => by cases x; exact List.mem_cons_self, by simp⟩
  | k + 1 =>
    letI : FinType (omegaUnivNBA M_U k).1 := omegaUnivNBA_finType M_U k
    inferInstance

theorem omegaUnivNBA_accepts {Γ QU : Type v} (M_U : OmegaNBA Γ QU 1) :
    ∀ {k : Nat} (u : Fin k → Nat → Γ),
      (omegaUnivNBA M_U k).2.AcceptsTuple u ↔ ∀ i : Fin k, M_U.AcceptsTuple (fun _ => u i)
  | 0, _ => by
    constructor
    · intro _ i; exact absurd i.isLt (Nat.not_lt_zero _)
    · intro _; exact ⟨fun _ => PUnit.unit, ⟨trivial, fun _ => trivial⟩, fun N => ⟨N, Nat.le_refl N, trivial⟩⟩
  | k + 1, u => by
    dsimp only [omegaUnivNBA]
    rw [omegaAndNBA_accepts, omegaLiftNBA_accepts, omegaLiftNBA_accepts, omegaUnivNBA_accepts M_U]
    constructor
    · rintro ⟨h1, h2⟩ i
      by_cases h : i.val < k
      · exact h1 ⟨i.val, h⟩
      · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        subst heq; exact h2
    · intro hall
      exact ⟨fun i => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hall ⟨k, Nat.lt_succ_self k⟩⟩

/-- Convert a Ramsey-free `GenQ` prefix into a `List QKind` for our One-Shot `chainNBA`! -/
def genQToQKind : GenQ → QKind
  | .ex    => .ex
  | .exInf => .inf
  | .exUnc => .unc
  | .exRam => .ex

def prefixToQKinds : List GenQ → List QKind
  | [] => []
  | q :: qs => genQToQKind q :: prefixToQKinds qs

theorem prefixToQKinds_length (qs : List GenQ) (hNoRam : ∀ q ∈ qs, q ≠ .exRam) :
    (prefixToQKinds qs).length = prefixArity qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have hq : q ≠ .exRam := hNoRam q List.mem_cons_self
    have hqs : ∀ q' ∈ qs, q' ≠ .exRam := fun q' h' => hNoRam q' (List.mem_cons_of_mem q h')
    cases q with
    | ex => simp [prefixToQKinds, prefixArity, GenQ.arity, ih hqs, Nat.add_comm]
    | exInf => simp [prefixToQKinds, prefixArity, GenQ.arity, ih hqs, Nat.add_comm]
    | exUnc => simp [prefixToQKinds, prefixArity, GenQ.arity, ih hqs, Nat.add_comm]
    | exRam => exact absurd rfl hq

/-- Split a `(k + ℓ)`-tape `OmegaNBA` into an `NBA (Fin k → Γ) Γ Q ℓ` ready for `chainNBA`! -/
def splitOmegaNBA {Γ Q : Type v} {k ℓ : Nat} (M : OmegaNBA Γ Q (k + ℓ)) :
    NBA (Fin k → Γ) Γ Q ℓ where
  init := M.init
  step := fun p u y q =>
    M.step p (fun i : Fin (k + ℓ) => if h : i.val < k then u ⟨i.val, h⟩ else y ⟨i.val - k, by omega⟩)
      (fun j => absurd j.isLt (Nat.not_lt_zero _)) q
  acc := M.acc

theorem splitOmegaNBA_accepts {Γ Q : Type v} {k ℓ : Nat} (M : OmegaNBA Γ Q (k + ℓ))
    (u : Fin k → Nat → Γ) (ys : Fin ℓ → Nat → Γ) :
    (splitOmegaNBA M).Accepts (fun t i => u i t) ys ↔
    M.AcceptsTuple (fun i : Fin (k + ℓ) => if h : i.val < k then u ⟨i.val, h⟩ else ys ⟨i.val - k, by omega⟩) := by
  have htr : ∀ (p q : Q) (t : Nat),
      (splitOmegaNBA M).step p (fun i => u i t) (fun j => ys j t) q ↔
      M.step p (fun i : Fin (k + ℓ) => (if h : i.val < k then u ⟨i.val, h⟩ else ys ⟨i.val - k, by omega⟩) t)
        (fun j => absurd j.isLt (Nat.not_lt_zero _)) q := by
    intro p q t
    dsimp only [splitOmegaNBA]
    have hfun : (fun i : Fin (k + ℓ) => if h : i.val < k then u ⟨i.val, h⟩ t else ys ⟨i.val - k, by omega⟩ t) =
        (fun i : Fin (k + ℓ) => (if h : i.val < k then u ⟨i.val, h⟩ else ys ⟨i.val - k, by omega⟩) t) := by
      funext i; by_cases h : i.val < k <;> simp [h]
    rw [hfun]
  constructor
  · rintro ⟨ρ, ⟨h0, hstep⟩, hinf⟩; exact ⟨ρ, ⟨h0, fun t => (htr _ _ t).mp (hstep t)⟩, hinf⟩
  · rintro ⟨ρ, ⟨h0, hstep⟩, hinf⟩; exact ⟨ρ, ⟨h0, fun t => (htr _ _ t).mpr (hstep t)⟩, hinf⟩

/-- Exact equivalence between `EvalPrefix (prefixToQKinds qs)` and `applyPrefix qs`
    when the inner predicate enforces domain membership `U` on all tracks! -/
theorem evalPrefix_iff_applyPrefix {τ : Type u} {arity : τ → Nat} {Γ : Type v} [FinType Γ]
    (P : OmegaPres τ arity Γ) :
    ∀ {k : Nat} (qs : List GenQ) (hNoRam : ∀ q ∈ qs, q ≠ .exRam)
      (ψ : Formula arity (k + prefixArity qs)) (u : Fin k → Nat → Γ),
      (∀ i, P.M_U.AcceptsTuple (fun _ => u i)) →
      ((EvalPrefix (prefixToQKinds qs) (fun ys =>
        let full : Fin (k + prefixArity qs) → Nat → Γ := fun i =>
          if h : i.val < k then u ⟨i.val, h⟩
          else ys ⟨i.val - k, by rw [prefixToQKinds_length qs hNoRam]; omega⟩
        ∃ hU : (∀ i, P.M_U.AcceptsTuple (fun _ => full i)),
          ψ.eval P.toStruct (fun i => ⟨full i, hU i⟩))) ↔
      (∃ hU : (∀ i, P.M_U.AcceptsTuple (fun _ => u i)),
        (applyPrefix qs ψ).eval P.toStruct (fun i => ⟨u i, hU i⟩))) := by
  intro k qs
  induction qs generalizing k with
  | nil =>
    intro _ ψ u hUu
    simp only [prefixToQKinds, EvalPrefix, applyPrefix, prefixArity]
    constructor
    · rintro ⟨hU, hev⟩
      refine ⟨hUu, ?_⟩
      have hfun : (fun i : Fin k => (⟨u i, hUu i⟩ : P.Univ)) =
          (fun i : Fin (k + 0) => ⟨if h : i.val < k then u ⟨i.val, h⟩ else _, hU i⟩) := by
        funext i; apply Subtype.ext; dsimp only; rw [dite_pos i.isLt]
      exact hfun.symm ▸ hev
    · rintro ⟨_, hev⟩
      have hU : ∀ i : Fin (k + 0), P.M_U.AcceptsTuple (fun _ =>
          if h : i.val < k then u ⟨i.val, h⟩
          else (fun j : Fin 0 => absurd j.isLt (Nat.not_lt_zero _)) ⟨i.val - k, by omega⟩) :=
        fun i => by have hlt : i.val < k := i.isLt; simp only [dite_pos hlt]; exact hUu ⟨i.val, hlt⟩
      refine ⟨hU, ?_⟩
      have hfun : (fun i : Fin (k + 0) => (⟨if h : i.val < k then u ⟨i.val, h⟩
          else (fun j : Fin 0 => absurd j.isLt (Nat.not_lt_zero _)) ⟨i.val - k, by omega⟩, hU i⟩ : P.Univ)) =
          (fun i : Fin k => ⟨u i, hUu i⟩) := by
        funext i; apply Subtype.ext; dsimp only; have hlt : i.val < k := i.isLt; rw [dite_pos hlt]; rfl
      exact hfun.symm ▸ hev
  | cons q qs ih =>
    intro hNoRam ψ u hUu
    have hq : q ≠ .exRam := hNoRam q List.mem_cons_self
    have hqs : ∀ q' ∈ qs, q' ≠ .exRam := fun q' h' => hNoRam q' (List.mem_cons_of_mem q h')
    have hstep_valid : ∀ (y : Nat → Γ) (hUy : P.M_U.AcceptsTuple (fun _ => y)),
        let u1 := snoc1 u y
        let hUu1 : ∀ i : Fin (k + 1), P.M_U.AcceptsTuple (fun _ => u1 i) := fun i => by
          dsimp only [u1, snoc1]; by_cases h : i.val < k; rw [dite_pos h]; exact hUu _; rw [dite_neg h]; exact hUy
        let ψ1 : Formula arity ((k + 1) + prefixArity qs) :=
          castFormula (by cases q with | exRam => exact absurd rfl hq | _ => dsimp [prefixArity, GenQ.arity]; omega) ψ
        EvalPrefix (prefixToQKinds qs) (fun ys =>
          let full : Fin (k + prefixArity (q :: qs)) → Nat → Γ := fun i =>
            if h : i.val < k then u ⟨i.val, h⟩
            else finCons y ys ⟨i.val - k, by have := prefixToQKinds_length (q :: qs) hNoRam; dsimp [prefixToQKinds] at this; omega⟩
          ∃ hU : (∀ i, P.M_U.AcceptsTuple (fun _ => full i)),
            ψ.eval P.toStruct (fun i => ⟨full i, hU i⟩)) ↔
        (applyPrefix qs ψ1).eval P.toStruct (snoc1 (fun i => ⟨u i, hUu i⟩) ⟨y, hUy⟩) := by
      intro y hUy u1 hUu1 ψ1
      have hih := ih hqs ψ1 u1 hUu1
      have hsnEq : (fun i : Fin (k + 1) => (⟨u1 i, hUu1 i⟩ : P.Univ)) =
          snoc1 (fun i : Fin k => (⟨u i, hUu i⟩ : P.Univ)) ⟨y, hUy⟩ := by
        funext i; apply Subtype.ext; dsimp only [u1, snoc1]
        by_cases h : i.val < k <;> simp [h]
      have hpred : (fun ys : Fin (prefixToQKinds qs).length → Nat → Γ =>
          let full : Fin (k + prefixArity (q :: qs)) → Nat → Γ := fun i =>
            if h : i.val < k then u ⟨i.val, h⟩
            else finCons y ys ⟨i.val - k, by have := prefixToQKinds_length (q :: qs) hNoRam; dsimp [prefixToQKinds] at this; omega⟩
          ∃ hU : (∀ i, P.M_U.AcceptsTuple (fun _ => full i)),
            ψ.eval P.toStruct (fun i => ⟨full i, hU i⟩)) =
          (fun ys : Fin (prefixToQKinds qs).length → Nat → Γ =>
          let full1 : Fin ((k + 1) + prefixArity qs) → Nat → Γ := fun i =>
            if h : i.val < k + 1 then u1 ⟨i.val, h⟩
            else ys ⟨i.val - (k + 1), by rw [prefixToQKinds_length qs hqs]; omega⟩
          ∃ hU : (∀ i, P.M_U.AcceptsTuple (fun _ => full1 i)),
            ψ1.eval P.toStruct (fun i => ⟨full1 i, hU i⟩)) := by
        funext ys; apply propext
        have hidx : ∀ (i : Fin (k + prefixArity (q :: qs))),
            (if h : i.val < k then u ⟨i.val, h⟩
             else finCons y ys ⟨i.val - k, by have := prefixToQKinds_length (q :: qs) hNoRam; dsimp [prefixToQKinds] at this; omega⟩) =
            (let j : Fin ((k + 1) + prefixArity qs) :=
               ⟨i.val, by cases q with | exRam => exact absurd rfl hq | _ => dsimp [prefixArity, GenQ.arity] at i ⊢; omega⟩
             if h : j.val < k + 1 then u1 ⟨j.val, h⟩
             else ys ⟨j.val - (k + 1), by rw [prefixToQKinds_length qs hqs]; omega⟩) := by
          intro i
          by_cases h1 : i.val < k
          · have h1' : i.val < k + 1 := by omega
            rw [dite_pos h1, dite_pos h1']; simp [u1, snoc1, h1]
          · rw [dite_neg h1]
            by_cases h2 : i.val = k
            · have h2' : i.val < k + 1 := by omega
              rw [dite_pos h2']; dsimp only [u1, snoc1, finCons]
              rw [dite_neg h1, dite_pos (by omega : i.val - k = 0)]
            · have h2' : ¬ (i.val < k + 1) := by omega
              rw [dite_neg h2']; dsimp only [finCons]
              rw [dite_neg (by omega : i.val - k ≠ 0)]
              exact congrArg ys (Fin.ext (by dsimp; omega))
        constructor
        · rintro ⟨hU, hev⟩
          have hU1 : ∀ j : Fin ((k + 1) + prefixArity qs), P.M_U.AcceptsTuple (fun _ =>
              if h : j.val < k + 1 then u1 ⟨j.val, h⟩ else ys ⟨j.val - (k + 1), by rw [prefixToQKinds_length qs hqs]; omega⟩) := by
            intro j
            let i : Fin (k + prefixArity (q :: qs)) :=
              ⟨j.val, by cases q with | exRam => exact absurd rfl hq | _ => dsimp [prefixArity, GenQ.arity] at j ⊢; omega⟩
            rw [← hidx i]; exact hU i
          refine ⟨hU1, (eval_castFormula P.toStruct _ ψ _).mpr ?_⟩
          have hfun : (fun i : Fin (k + prefixArity (q :: qs)) =>
              (⟨if h : i.val < k + 1 then u1 ⟨i.val, h⟩ else ys ⟨i.val - (k + 1), by
                  have hiLt := i.isLt
                  rw [prefixToQKinds_length qs hqs]
                  cases q with | exRam => exact absurd rfl hq | _ => dsimp [prefixArity, GenQ.arity] at hiLt; omega⟩,
                hU1 ⟨i.val, by have hiLt := i.isLt; cases q with | exRam => exact absurd rfl hq | _ => dsimp [prefixArity, GenQ.arity] at hiLt; omega⟩⟩ : P.Univ)) =
              (fun i => ⟨if h : i.val < k then u ⟨i.val, h⟩ else finCons y ys ⟨i.val - k, by have := prefixToQKinds_length (q :: qs) hNoRam; dsimp [prefixToQKinds] at this; omega⟩, hU i⟩) := by
            funext i; apply Subtype.ext; exact (hidx i).symm
          exact hfun.symm ▸ hev
        · rintro ⟨hU1, hev⟩
          have hev' := (eval_castFormula P.toStruct _ ψ _).mp hev
          have hU : ∀ i : Fin (k + prefixArity (q :: qs)), P.M_U.AcceptsTuple (fun _ =>
              if h : i.val < k then u ⟨i.val, h⟩ else finCons y ys ⟨i.val - k, by have := prefixToQKinds_length (q :: qs) hNoRam; dsimp [prefixToQKinds] at this; omega⟩) :=
            fun i => by rw [hidx i]; exact hU1 ⟨i.val, by have hiLt := i.isLt; cases q with | exRam => exact absurd rfl hq | _ => dsimp [prefixArity, GenQ.arity] at hiLt; omega⟩
          refine ⟨hU, ?_⟩
          have hfun : (fun i : Fin (k + prefixArity (q :: qs)) =>
              (⟨if h : i.val < k then u ⟨i.val, h⟩ else finCons y ys ⟨i.val - k, by have := prefixToQKinds_length (q :: qs) hNoRam; dsimp [prefixToQKinds] at this; omega⟩, hU i⟩ : P.Univ)) =
              (fun i => ⟨if h : i.val < k + 1 then u1 ⟨i.val, h⟩ else ys ⟨i.val - (k + 1), by
                  have hiLt := i.isLt
                  rw [prefixToQKinds_length qs hqs]
                  cases q with | exRam => exact absurd rfl hq | _ => dsimp [prefixArity, GenQ.arity] at hiLt; omega⟩,
                hU1 ⟨i.val, by have hiLt := i.isLt; cases q with | exRam => exact absurd rfl hq | _ => dsimp [prefixArity, GenQ.arity] at hiLt; omega⟩⟩) := by
            funext i; apply Subtype.ext; exact hidx i
          exact hfun.symm ▸ hev'
      rw [hpred, hih]
      exact ⟨fun ⟨_, h⟩ => hsnEq ▸ h, fun h => ⟨hUu1, hsnEq.symm ▸ h⟩⟩
    have hdom_y : ∀ y : Nat → Γ,
        EvalPrefix (prefixToQKinds qs) (fun ys =>
          let full : Fin (k + prefixArity (q :: qs)) → Nat → Γ := fun i =>
            if h : i.val < k then u ⟨i.val, h⟩
            else finCons y ys ⟨i.val - k, by have := prefixToQKinds_length (q :: qs) hNoRam; dsimp [prefixToQKinds] at this; omega⟩
          ∃ hU : (∀ i, P.M_U.AcceptsTuple (fun _ => full i)),
            ψ.eval P.toStruct (fun i => ⟨full i, hU i⟩)) →
        P.M_U.AcceptsTuple (fun _ => y) := by
      intro y hEv
      have hEx : ∃ ys : Fin (prefixToQKinds qs).length → Nat → Γ,
          (let full : Fin (k + prefixArity (q :: qs)) → Nat → Γ := fun i =>
            if h : i.val < k then u ⟨i.val, h⟩
            else finCons y ys ⟨i.val - k, by have := prefixToQKinds_length (q :: qs) hNoRam; dsimp [prefixToQKinds] at this; omega⟩
          ∃ hU : (∀ i, P.M_U.AcceptsTuple (fun _ => full i)),
            ψ.eval P.toStruct (fun i => ⟨full i, hU i⟩)) := by
        suffices hex : ∀ (l : List QKind) (R : (Fin l.length → Nat → Γ) → Prop),
            EvalPrefix l R → ∃ ys, R ys from hex (prefixToQKinds qs) _ hEv
        intro l; induction l with
        | nil => intro R hR; exact ⟨fun i => absurd i.isLt (Nat.not_lt_zero _), hR⟩
        | cons ql l' ihl =>
          intro R hR
          cases ql with
          | ex => rcases hR with ⟨z, hz⟩; rcases ihl _ hz with ⟨zs, hzs⟩; exact ⟨finCons z zs, hzs⟩
          | inf => rcases hR with ⟨f, _, hf⟩; rcases ihl _ (hf 0) with ⟨zs, hzs⟩; exact ⟨finCons (f 0) zs, hzs⟩
          | unc =>
            have hne : ∃ z, EvalPrefix l' (fun zs => R (finCons z zs)) :=
              Classical.byContradiction fun hnone =>
                hR ⟨fun _ => none, fun z hz => absurd ⟨z, hz⟩ hnone⟩
            rcases hne with ⟨z, hz⟩; rcases ihl _ hz with ⟨zs, hzs⟩; exact ⟨finCons z zs, hzs⟩
      rcases hEx with ⟨ys, hU, _⟩
      have hkLt : k < k + prefixArity (q :: qs) := by
        cases q with | exRam => exact absurd rfl hq | _ => dsimp [prefixArity, GenQ.arity]; omega
      have hUk := hU ⟨k, hkLt⟩
      have hnk : ¬ (k < k) := Nat.lt_irrefl k
      have hk0 : k - k = 0 := Nat.sub_self k
      simp only [dite_neg hnk, finCons, dite_pos hk0] at hUk
      exact hUk
    cases q with
    | exRam => exact absurd rfl hq
    | ex =>
      simp only [prefixToQKinds, genQToQKind, EvalPrefix, applyPrefix, Formula.eval]
      constructor
      · rintro ⟨y, hy⟩
        have hUy := hdom_y y hy
        exact ⟨hUu, ⟨y, hUy⟩, (hstep_valid y hUy).mp hy⟩
      · rintro ⟨_, ⟨y, hUy⟩, hev⟩
        exact ⟨y, (hstep_valid y hUy).mpr hev⟩
    | exInf =>
      simp only [prefixToQKinds, genQToQKind, EvalPrefix, applyPrefix, Formula.eval]
      constructor
      · rintro ⟨f, hinj, hf⟩
        have hUf : ∀ n, P.M_U.AcceptsTuple (fun _ => f n) := fun n => hdom_y (f n) (hf n)
        exact ⟨hUu, fun n => ⟨f n, hUf n⟩, fun a b hab => hinj (congrArg Subtype.val hab),
          fun n => (hstep_valid (f n) (hUf n)).mp (hf n)⟩
      · rintro ⟨_, f, hinj, hf⟩
        exact ⟨fun n => (f n).val, fun a b hab => hinj (Subtype.ext hab),
          fun n => (hstep_valid (f n).val (f n).2).mpr (hf n)⟩
    | exUnc =>
      simp only [prefixToQKinds, genQToQKind, EvalPrefix, applyPrefix, Formula.eval]
      constructor
      · intro hunc
        refine ⟨hUu, fun hcnt => hunc ?_⟩
        rcases hcnt with ⟨e, he⟩
        refine ⟨fun n => (e n).map Subtype.val, fun y hy => ?_⟩
        have hUy := hdom_y y hy
        rcases he ⟨y, hUy⟩ ((hstep_valid y hUy).mp hy) with ⟨n, hn⟩
        exact ⟨n, by dsimp only; rw [hn]; rfl⟩
      · rintro ⟨_, hunc⟩ hcnt
        apply hunc
        rcases hcnt with ⟨e, he⟩
        refine ⟨fun n => match e n with
          | none => none
          | some w => if h : P.M_U.AcceptsTuple (fun _ => w) then some ⟨w, h⟩ else none,
          fun ⟨y, hUy⟩ hy => ?_⟩
        rcases he y ((hstep_valid y hUy).mpr hy) with ⟨n, hn⟩
        refine ⟨n, ?_⟩
        dsimp only; rw [hn]; simp [hUy]

/-- Standard Büchi complementation hypothesis (Kupferman–Vardi 2001 / Schewe 2009),
    supplied as an explicit theorem parameter (zero axioms!). -/
def NBAComplementer (Γ : Type v) [FinType Γ] : Prop :=
  ∀ {k : Nat} {Q : Type v} [FinType Q] (M : OmegaNBA Γ Q k),
    ∃ (Q' : Type v) (_ : FinType Q') (M' : OmegaNBA Γ Q' k),
      ∀ u : Fin k → Nat → Γ, M'.AcceptsTuple u ↔ ¬ M.AcceptsTuple u

/-- Allowed quantifier set `{∃, ∃∞, ∃^{>ℵ_0}}` for injective `ω`-automatic structures. -/
def QOmega : QAllow := { hasEx := true, hasInf := true, hasUnc := true }

/-- **End-to-End Full-Formula Compilation Theorem for Injective `ω`-Automatic Structures (`prop:omega-upper`)**:
    Given ANY Büchi complementation operator (Kupferman–Vardi / Schewe), EVERY full formula
    `φ ∈ Σ_n[∃, ∃∞, ∃^{>ℵ_0}]` (at ANY alternation depth `n ≥ 0`!) compiles to an exact
    finite-state `k`-tape `OmegaNBA` by converting each level via `toBlockPrenex_sound`,
    assembling its `BΣ_{n-1}` matrix, and eliminating the ENTIRE mixed quantifier block
    `Q_1 ⋯ Q_ℓ` in **one shot** via `chainNBA_accepts_iff`! -/
theorem omega_fullFormula_compile {τ : Type u} {arity : τ → Nat} {Γ : Type v} [FinType Γ]
    (P : OmegaPres τ arity Γ) (hCompl : NBAComplementer Γ)
    {tier : CardTier} (hTier : HasTier P.Univ tier) :
    ∀ (n : Nat) {k : Nat} (φ : Formula arity k), InSigma n QOmega φ →
      ∃ (Q : Type v) (_ : FinType Q) (M : OmegaNBA Γ Q k),
        ∀ u : Fin k → Nat → Γ,
          M.AcceptsTuple u ↔
            ∃ hU : (∀ i, P.M_U.AcceptsTuple (fun _ => u i)),
              φ.eval P.toStruct (fun i => ⟨u i, hU i⟩) := by
  letI : FinType P.QU := P.finQU
  letI : ∀ R, FinType (P.QR R) := P.finQR
  letI : FinType PUnit := ⟨[PUnit.unit], fun x => by cases x; simp, by simp⟩
  have compileBool : ∀ (F : {k : Nat} → Formula arity k → Prop),
      (∀ {k : Nat} (φ : Formula arity k), F φ →
        ∃ (Q : Type v) (_ : FinType Q) (M : OmegaNBA Γ Q k),
          ∀ u : Fin k → Nat → Γ,
            M.AcceptsTuple u ↔
              ∃ hU : (∀ i, P.M_U.AcceptsTuple (fun _ => u i)),
                φ.eval P.toStruct (fun i => ⟨u i, hU i⟩)) →
      ∀ {k : Nat} (ψ : Formula arity k), InBoolComb F ψ →
        ∃ (Q : Type v) (_ : FinType Q) (M : OmegaNBA Γ Q k),
          ∀ u : Fin k → Nat → Γ,
            M.AcceptsTuple u ↔
              ∃ hU : (∀ i, P.M_U.AcceptsTuple (fun _ => u i)),
                ψ.eval P.toStruct (fun i => ⟨u i, hU i⟩) := by
    intro F hF k ψ hB
    induction hB with
    | base h => exact hF _ h
    | bot =>
      refine ⟨PUnit, inferInstance, omegaBotNBA Γ k, fun u => ?_⟩
      exact ⟨fun ⟨_, ⟨h, _⟩, _⟩ => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩
    | or _ _ ih1 ih2 =>
      rcases ih1 with ⟨Q1, fQ1, M1, hM1⟩
      rcases ih2 with ⟨Q2, fQ2, M2, hM2⟩
      letI : FinType Q1 := fQ1
      letI : FinType Q2 := fQ2
      refine ⟨Q1 ⊕ Q2, inferInstance, omegaOrNBA M1 M2, fun u => ?_⟩
      rw [omegaOrNBA_accepts, hM1, hM2]
      exact ⟨fun h => h.elim (fun ⟨hU, h1⟩ => ⟨hU, Or.inl h1⟩) (fun ⟨hU, h2⟩ => ⟨hU, Or.inr h2⟩),
             fun ⟨hU, h⟩ => h.elim (fun h1 => Or.inl ⟨hU, h1⟩) (fun h2 => Or.inr ⟨hU, h2⟩)⟩
    | and _ _ ih1 ih2 =>
      rcases ih1 with ⟨Q1, fQ1, M1, hM1⟩
      rcases ih2 with ⟨Q2, fQ2, M2, hM2⟩
      letI : FinType Q1 := fQ1
      letI : FinType Q2 := fQ2
      refine ⟨Q1 × Q2 × Bool, inferInstance, omegaAndNBA M1 M2, fun u => ?_⟩
      rw [omegaAndNBA_accepts, hM1, hM2]
      exact ⟨fun ⟨⟨hU, h1⟩, ⟨_, h2⟩⟩ => ⟨hU, h1, h2⟩, fun ⟨hU, h1, h2⟩ => ⟨⟨hU, h1⟩, ⟨hU, h2⟩⟩⟩
    | neg _ ih1 =>
      rcases ih1 with ⟨Q1, fQ1, M1, hM1⟩
      letI : FinType Q1 := fQ1
      rcases hCompl M1 with ⟨Q1', fQ1', M1', hM1'⟩
      letI : FinType Q1' := fQ1'
      letI : FinType (omegaUnivNBA P.M_U k).1 := omegaUnivNBA_finType P.M_U k
      refine ⟨(omegaUnivNBA P.M_U k).1 × Q1' × Bool, inferInstance, omegaAndNBA (omegaUnivNBA P.M_U k).2 M1', fun u => ?_⟩
      rw [omegaAndNBA_accepts, omegaUnivNBA_accepts P.M_U, hM1', hM1]
      exact ⟨fun ⟨hU, hnot⟩ => ⟨hU, fun h => hnot ⟨hU, h⟩⟩, fun ⟨hU, hnot⟩ => ⟨hU, fun ⟨_, h⟩ => hnot h⟩⟩
  intro n
  induction n with
  | zero =>
    intro k φ hQF
    induction hQF with
    | bot =>
      refine ⟨PUnit, inferInstance, omegaBotNBA Γ k, fun u => ?_⟩
      exact ⟨fun ⟨_, ⟨h, _⟩, _⟩ => (nomatch h), fun ⟨_, h⟩ => (nomatch h)⟩
    | eq i j =>
      letI : FinType (omegaUnivNBA P.M_U k).1 := omegaUnivNBA_finType P.M_U k
      refine ⟨(omegaUnivNBA P.M_U k).1 × PUnit × Bool, inferInstance, omegaAndNBA (omegaUnivNBA P.M_U k).2 (omegaEqNBA Γ i j), fun u => ?_⟩
      rw [omegaAndNBA_accepts, omegaUnivNBA_accepts P.M_U, omegaEqNBA_accepts]
      exact ⟨fun ⟨hU, heq⟩ => ⟨hU, Subtype.ext heq⟩, fun ⟨hU, heq⟩ => ⟨hU, congrArg Subtype.val heq⟩⟩
    | rel R args =>
      letI : FinType (omegaUnivNBA P.M_U k).1 := omegaUnivNBA_finType P.M_U k
      refine ⟨(omegaUnivNBA P.M_U k).1 × P.QR R × Bool, inferInstance,
        omegaAndNBA (omegaUnivNBA P.M_U k).2 (omegaLiftNBA (P.M_R R) args), fun u => ?_⟩
      rw [omegaAndNBA_accepts, omegaUnivNBA_accepts P.M_U, omegaLiftNBA_accepts]
      exact ⟨fun ⟨hU, hR⟩ => ⟨hU, hR⟩, fun ⟨hU, hR⟩ => ⟨hU, hR⟩⟩
    | or _ _ ih1 ih2 =>
      rcases ih1 with ⟨Q1, fQ1, M1, hM1⟩; rcases ih2 with ⟨Q2, fQ2, M2, hM2⟩
      letI : FinType Q1 := fQ1
      letI : FinType Q2 := fQ2
      refine ⟨Q1 ⊕ Q2, inferInstance, omegaOrNBA M1 M2, fun u => ?_⟩
      rw [omegaOrNBA_accepts, hM1, hM2]
      exact ⟨fun h => h.elim (fun ⟨hU, h1⟩ => ⟨hU, Or.inl h1⟩) (fun ⟨hU, h2⟩ => ⟨hU, Or.inr h2⟩),
             fun ⟨hU, h⟩ => h.elim (fun h1 => Or.inl ⟨hU, h1⟩) (fun h2 => Or.inr ⟨hU, h2⟩)⟩
    | and _ _ ih1 ih2 =>
      rcases ih1 with ⟨Q1, fQ1, M1, hM1⟩; rcases ih2 with ⟨Q2, fQ2, M2, hM2⟩
      letI : FinType Q1 := fQ1
      letI : FinType Q2 := fQ2
      refine ⟨Q1 × Q2 × Bool, inferInstance, omegaAndNBA M1 M2, fun u => ?_⟩
      rw [omegaAndNBA_accepts, hM1, hM2]
      exact ⟨fun ⟨⟨hU, h1⟩, ⟨_, h2⟩⟩ => ⟨hU, h1, h2⟩, fun ⟨hU, h1, h2⟩ => ⟨⟨hU, h1⟩, ⟨hU, h2⟩⟩⟩
    | neg _ ih1 =>
      rcases ih1 with ⟨Q1, fQ1, M1, hM1⟩
      letI : FinType Q1 := fQ1
      rcases hCompl M1 with ⟨Q1', fQ1', M1', hM1'⟩
      letI : FinType Q1' := fQ1'
      letI : FinType (omegaUnivNBA P.M_U k).1 := omegaUnivNBA_finType P.M_U k
      refine ⟨(omegaUnivNBA P.M_U k).1 × Q1' × Bool, inferInstance, omegaAndNBA (omegaUnivNBA P.M_U k).2 M1', fun u => ?_⟩
      rw [omegaAndNBA_accepts, omegaUnivNBA_accepts P.M_U, hM1', hM1]
      exact ⟨fun ⟨hU, hnot⟩ => ⟨hU, fun h => hnot ⟨hU, h⟩⟩, fun ⟨hU, hnot⟩ => ⟨hU, fun ⟨_, h⟩ => hnot h⟩⟩
  | succ n ih =>
    intro k φ hSig
    rcases toBlockPrenex_sound P.toStruct hTier (Q := QOmega) rfl hSig with
      ⟨qs, ψ, hAllowed, hBool, hPrenex⟩
    have hNoRam : ∀ q ∈ qs, q ≠ .exRam := by
      intro q hq heq; subst heq
      have hA := hAllowed .exRam hq
      exact absurd hA.1 (by decide)
    rcases compileBool (InSigma n QOmega) (fun _ h => ih _ h) ψ hBool with ⟨Qψ, fQψ, Mψ, hMψ⟩
    letI : FinType Qψ := fQψ
    let qk := prefixToQKinds qs
    have hlen : qk.length = prefixArity qs := prefixToQKinds_length qs hNoRam
    let Msplit : NBA (Fin k → Γ) Γ Qψ qk.length :=
      { init := Mψ.init
        step := fun p u y q =>
          Mψ.step p (fun i : Fin (k + prefixArity qs) =>
            if h : i.val < k then u ⟨i.val, h⟩ else y ⟨i.val - k, by omega⟩)
            (fun j => absurd j.isLt (Nat.not_lt_zero _)) q
        acc := Mψ.acc }
    let Mchain : OmegaNBA Γ (ChainState qk Qψ) k := chainNBA qk Msplit
    letI : FinType (omegaUnivNBA P.M_U k).1 := omegaUnivNBA_finType P.M_U k
    refine ⟨(omegaUnivNBA P.M_U k).1 × ChainState qk Qψ × Bool, inferInstance, omegaAndNBA (omegaUnivNBA P.M_U k).2 Mchain, fun u => ?_⟩
    rw [omegaAndNBA_accepts, omegaUnivNBA_accepts P.M_U]
    have hChainEq : ∀ (hUu : ∀ i, P.M_U.AcceptsTuple (fun _ => u i)),
        Mchain.AcceptsTuple u ↔ (applyPrefix qs ψ).eval P.toStruct (fun i => ⟨u i, hUu i⟩) := by
      intro hUu
      dsimp only [Mchain, OmegaNBA.AcceptsTuple]
      rw [chainNBA_accepts_iff qk Msplit (fun t i => u i t)]
      have hpred : (fun ys : Fin qk.length → Nat → Γ => Msplit.Accepts (fun t i => u i t) ys) =
          (fun ys : Fin qk.length → Nat → Γ =>
            let full : Fin (k + prefixArity qs) → Nat → Γ := fun i =>
              if h : i.val < k then u ⟨i.val, h⟩ else ys ⟨i.val - k, by omega⟩
            ∃ hU : (∀ i, P.M_U.AcceptsTuple (fun _ => full i)),
              ψ.eval P.toStruct (fun i => ⟨full i, hU i⟩)) := by
        funext ys; apply propext
        rw [← hMψ]
        have hstepEq : ∀ (p q : Qψ) (t : Nat),
            Msplit.step p (fun i => u i t) (fun j => ys j t) q ↔
            Mψ.step p (fun i : Fin (k + prefixArity qs) =>
              (if h : i.val < k then u ⟨i.val, h⟩ else ys ⟨i.val - k, by omega⟩) t)
              (fun j => absurd j.isLt (Nat.not_lt_zero _)) q := by
          intro p q t; dsimp only [Msplit]
          have hf : (fun i : Fin (k + prefixArity qs) => if h : i.val < k then u ⟨i.val, h⟩ t else ys ⟨i.val - k, by omega⟩ t) =
              (fun i : Fin (k + prefixArity qs) => (if h : i.val < k then u ⟨i.val, h⟩ else ys ⟨i.val - k, by omega⟩) t) := by
            funext i; by_cases h : i.val < k <;> simp [h]
          rw [hf]
        exact ⟨fun ⟨ρ, ⟨h0, hs⟩, hi⟩ => ⟨ρ, ⟨h0, fun t => (hstepEq _ _ t).mp (hs t)⟩, hi⟩,
               fun ⟨ρ, ⟨h0, hs⟩, hi⟩ => ⟨ρ, ⟨h0, fun t => (hstepEq _ _ t).mpr (hs t)⟩, hi⟩⟩
      rw [hpred]
      have hEv := evalPrefix_iff_applyPrefix P qs hNoRam ψ u hUu
      exact ⟨fun h => (hEv.mp h).2, fun h => hEv.mpr ⟨hUu, h⟩⟩
    constructor
    · rintro ⟨hUu, hch⟩
      exact ⟨hUu, (hPrenex _).mp ((hChainEq hUu).mp hch)⟩
    · rintro ⟨hUu, hev⟩
      exact ⟨hUu, (hChainEq hUu).mpr ((hPrenex _).mpr hev)⟩

end
end AutoQuant



