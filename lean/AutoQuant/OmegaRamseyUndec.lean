import AutoQuant.OmegaChain

/-!
# Part IV: Failure of `ω`-Regularity and Unbounding Bridge for Ramsey Quantifiers on `ω`-Words

Self-contained (zero-Mathlib, zero-`sorry`) Lean 4 formalization of:
1. **Explicit 9-state synchronous 3-tape NBA `limNBA`** recognizing the strict partial order
   `limRel u x y` on `ω`-words over `Bool` (`{0, 1}`).
2. **Strict Irreflexivity & Transitivity (`limNBA_irrefl`, `limNBA_trans`)**:
   - Transitivity shows that parameterized recurrent reachability over transitive `ω`-automatic
     relations coincides with `∃^ram` on `limNBA`.
   - Irreflexivity ensures that `S^{\mathfrak{c}}`-padding preserves `∃^ram` on `limNBA` / `selLimNBA`,
     enabling elimination of `∃` in favor of pure `Σ_8[∃^ram]`.
3. **Exact Limit Characterization (`existsRam_limNBA_iff`)**:
   `ExistsRam (Nat → Bool) (limNBA.Accepts u) ↔ u ∈ (1 0⁺)^ω ∧ lim_{k → ∞} n_k = ∞`.
4. **Failure of `ω`-Regularity (`not_omegaRegular_limInf`)**:
   Via a mechanized Büchi lasso extraction lemma (`nba_nonempty_ultimately_periodic`), no finite-state
   Büchi automaton recognizes `{u | ∃^ram x, y : limNBA.Accepts u (x, y)}` (answering Kuske's
   STACS 2010 open question in the negative). Equivalence with the same limit language is also
   proved for the symmetric/undirected variant `limNeRel` (`existsRamUndir_limNe_iff`).
5. **Unbounding Bridge Theorem (`exists_existsRam_selLim_iff_unbounded`)**:
   With an explicit 12-state synchronous NBA `selLimNBA`,
   `(∃ S, ∃^ram x, y : selLimNBA.Accepts (M, A, S) (x, y)) ↔ sup_k |A ∩ [m_k, m_{k+1})| = ∞`,
   capturing the exact unbounding primitive needed to interpret Bojańczyk–Parys–Toruńczyk's
   MSO+U Minsky-machine undecidability reduction inside `Σ_8[∃, ∃^ram]` and pure `Σ_8[∃^ram]`.
-/

namespace AutoQuant
open Classical

private theorem ite_pos {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)
private theorem ite_neg {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)
private theorem dite_pos {α : Sort u} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := dite_eq_left_of_eq_true (eq_true h)
private theorem dite_neg {α : Sort u} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    (if hc : c then a hc else b hc) = b h := dite_eq_right_of_eq_false (eq_false h)

/-! ## 1. Auxiliary Combinatorial and Counting Helpers -/

/-- Number of positions `p` with `lo ≤ p < lo + len` satisfying `A p = true`. -/
def countTrueLen (A : Nat → Bool) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countTrueLen A lo n + if A (lo + n) = true then 1 else 0

/-- Number of positions `p ∈ [lo, hi)` with `A p = true`. -/
def countTrue (A : Nat → Bool) (lo hi : Nat) : Nat :=
  countTrueLen A lo (hi - lo)

/-- Extract the `r`-th (0-indexed) `true` position of `A` inside `[lo, lo + len)`. -/
def nthTrueLen (A : Nat → Bool) (lo : Nat) : Nat → Nat → Nat
  | 0, _ => lo
  | n + 1, r =>
    if r < countTrueLen A lo n then nthTrueLen A lo n r
    else lo + n

theorem countTrueLen_add (A : Nat → Bool) (lo a b : Nat) :
    countTrueLen A lo (a + b) = countTrueLen A lo a + countTrueLen A (lo + a) b := by
  induction b with
  | zero => simp [countTrueLen]
  | succ b ih =>
    rw [← Nat.add_assoc, countTrueLen, countTrueLen, ih]
    have hEq : lo + (a + b) = lo + a + b := by omega
    rw [hEq]
    omega

theorem countTrueLen_mono (A : Nat → Bool) (lo : Nat) {a b : Nat} (h : a ≤ b) :
    countTrueLen A lo a ≤ countTrueLen A lo b := by
  have hb : b = a + (b - a) := by omega
  rw [hb, countTrueLen_add]
  omega

theorem countTrueLen_le_len (A : Nat → Bool) (lo n : Nat) :
    countTrueLen A lo n ≤ n := by
  induction n with
  | zero => simp [countTrueLen]
  | succ n ih =>
    simp only [countTrueLen]
    cases A (lo + n) <;> simp <;> omega

theorem nthTrueLen_spec (A : Nat → Bool) (lo n r : Nat) (hr : r < countTrueLen A lo n) :
    lo ≤ nthTrueLen A lo n r ∧ nthTrueLen A lo n r < lo + n ∧ A (nthTrueLen A lo n r) = true := by
  induction n generalizing r with
  | zero => simp [countTrueLen] at hr
  | succ n ih =>
    simp only [nthTrueLen]
    split
    · rename_i hlt
      rcases ih r hlt with ⟨h1, h2, h3⟩
      exact ⟨h1, by omega, h3⟩
    · rename_i hge
      simp only [countTrueLen] at hr
      cases hA : A (lo + n)
      · rw [hA] at hr; simp at hr; omega
      · exact ⟨by omega, by omega, rfl⟩

theorem nthTrueLen_strictMono (A : Nat → Bool) (lo n : Nat) {r1 r2 : Nat}
    (h12 : r1 < r2) (h2 : r2 < countTrueLen A lo n) :
    nthTrueLen A lo n r1 < nthTrueLen A lo n r2 := by
  induction n generalizing r1 r2 with
  | zero => simp [countTrueLen] at h2
  | succ n ih =>
    simp only [nthTrueLen]
    split
    · rename_i h1lt
      split
      · rename_i h2lt
        exact ih h12 h2lt
      · have hspec := nthTrueLen_spec A lo n r1 h1lt
        exact hspec.2.1
    · rename_i h1ge
      have h2ge : ¬ (r2 < countTrueLen A lo n) := by omega
      simp only [countTrueLen] at h2
      cases hA : A (lo + n)
      · rw [hA] at h2; simp at h2; omega
      · rw [hA] at h2; simp at h2; omega

/-- If `f : Fin (B + 1) → Nat` is strictly increasing into `[lo, lo + n)` and every value has
    `A (f i) = true`, then `B < countTrueLen A lo n`. -/
theorem countTrueLen_gt_of_strictMono (A : Nat → Bool) (lo : Nat) :
    ∀ (n B : Nat) (f : Nat → Nat),
      (∀ i j, i < j → j ≤ B → f i < f j) →
      (∀ i, i ≤ B → lo ≤ f i ∧ f i < lo + n ∧ A (f i) = true) →
      B < countTrueLen A lo n := by
  intro n
  induction n with
  | zero =>
    intro B f _ hmem
    have h0 := hmem 0 (Nat.zero_le B)
    omega
  | succ n ih =>
    intro B f hmono hmem
    simp only [countTrueLen]
    by_cases htop : f B = lo + n
    · have hA : A (lo + n) = true := by rw [← htop]; exact (hmem B (Nat.le_refl B)).2.2
      rw [hA]; simp only [ite_true]
      cases B with
      | zero => omega
      | succ B' =>
        have hlt : B' < countTrueLen A lo n := by
          apply ih B' f
          · intro i j hij hj; exact hmono i j hij (by omega)
          · intro i hi
            have hi' := hmem i (by omega)
            have hfi : f i < f (B' + 1) := hmono i (B' + 1) (by omega) (Nat.le_refl _)
            exact ⟨hi'.1, by omega, hi'.2.2⟩
        omega
    · have hlt : B < countTrueLen A lo n := by
        apply ih B f hmono
        intro i hi
        have hi' := hmem i hi
        by_cases heq : i = B
        · subst heq; exact ⟨hi'.1, by omega, hi'.2.2⟩
        · have hfi : f i < f B := hmono i B (by omega) (Nat.le_refl B)
          have hB' := hmem B (Nat.le_refl B)
          exact ⟨hi'.1, by omega, hi'.2.2⟩
      omega

/-- Maximum of a `Nat`-valued function over all pairs `i < j ≤ N`. -/
def maxPair (f : Nat → Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let rec maxRow : Nat → Nat
      | 0 => 0
      | i + 1 => Nat.max (maxRow i) (f i (n + 1))
    Nat.max (maxPair f n) (maxRow (n + 1))

theorem le_maxPair_row (f : Nat → Nat → Nat) (n : Nat) :
    ∀ k i, i < k → f i (n + 1) ≤ maxPair.maxRow f n k := by
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    simp only [maxPair.maxRow]
    by_cases heq : i = k
    · subst heq; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih i (by omega)) (Nat.le_max_left _ _)

theorem le_maxPair (f : Nat → Nat → Nat) :
    ∀ N i j, i < j → j ≤ N → f i j ≤ maxPair f N := by
  intro N
  induction N with
  | zero => intro i j hij hj; omega
  | succ N ih =>
    intro i j hij hj
    simp only [maxPair]
    by_cases heq : j = N + 1
    · subst heq
      exact Nat.le_trans (le_maxPair_row f N (N + 1) i hij) (Nat.le_max_right _ _)
    · exact Nat.le_trans (ih i j hij (by omega)) (Nat.le_max_left _ _)

/-! ## 2. Büchi Lasso Extraction: Every Non-Empty NBA Accepts an Ultimately Periodic Word -/

/-- An `ω`-word `v` is ultimately periodic with prefix `p0` and period `P > 0`. -/
def UltimatelyPeriodic {A : Type u} (v : Nat → A) : Prop :=
  ∃ p0 P : Nat, 0 < P ∧ ∀ t, p0 ≤ t → v (t + P) = v t

/-- Every non-empty 0-quantifier-track finite-state NBA accepts an ultimately periodic `ω`-word. -/
theorem nba_nonempty_ultimately_periodic {A Q : Type} [FinType Q]
    (M : NBA A Unit Q 0) (u : Nat → A)
    (hacc : M.Accepts u (fun i => absurd i.isLt (Nat.not_lt_zero _))) :
    ∃ v : Nat → A, UltimatelyPeriodic v ∧
      M.Accepts v (fun i => absurd i.isLt (Nat.not_lt_zero _)) := by
  rcases hacc with ⟨ρ, ⟨hinit, hstep⟩, hinf⟩
  -- Build a strictly increasing sequence of accepting times `t_0 < t_1 < ...`.
  have hnext : ∀ n : Nat, ∃ m, n < m ∧ M.acc (ρ m) := by
    intro n
    rcases hinf (n + 1) with ⟨m, hm, hma⟩
    exact ⟨m, by omega, hma⟩
  let nextAcc : Nat → Nat := fun n => Classical.choose (hnext n)
  let seq : Nat → Nat := fun k =>
    Nat.rec (motive := fun _ => Nat) (nextAcc 0) (fun _ prev => nextAcc prev) k
  have hseq_acc : ∀ k, M.acc (ρ (seq k)) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hnext 0)).2
    | succ k => exact (Classical.choose_spec (hnext (seq k))).2
  have hseq_step : ∀ k, seq k < seq (k + 1) := fun k =>
    (Classical.choose_spec (hnext (seq k))).1
  have hseq_mono : ∀ i j, i < j → seq i < seq j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases heq : i = j
      · subst heq; exact hseq_step i
      · exact Nat.lt_trans (ih (by omega)) (hseq_step j)
  -- Pigeonhole on `[FinType Q]` finds `i < j` with `ρ (seq i) = ρ (seq j)`.
  have hnotinj : ¬ Function.Injective (fun k => ρ (seq k)) :=
    not_injective_of_finType (fun k => ρ (seq k))
  have hcoll : ∃ i j, i < j ∧ ρ (seq i) = ρ (seq j) := by
    have hne : ∃ a b, ρ (seq a) = ρ (seq b) ∧ a ≠ b := by
      apply Classical.byContradiction
      intro h; apply hnotinj; intro a b hab
      apply Classical.byContradiction; intro hneq
      exact h ⟨a, b, hab, hneq⟩
    rcases hne with ⟨a, b, hab, hneq⟩
    rcases Nat.lt_trichotomy a b with hlt | heq | hgt
    · exact ⟨a, b, hlt, hab⟩
    · exact absurd heq hneq
    · exact ⟨b, a, hgt, hab.symm⟩
  rcases hcoll with ⟨i, j, hij, hqeq⟩
  let t1 := seq i
  let t2 := seq j
  have ht12 : t1 < t2 := hseq_mono i j hij
  let P := t2 - t1
  have hPpos : 0 < P := by omega
  let idx : Nat → Nat := fun t => if t < t1 then t else t1 + (t - t1) % P
  let v : Nat → A := fun t => u (idx t)
  let ρ' : Nat → Q := fun t => ρ (idx t)
  refine ⟨v, ⟨t1, P, hPpos, ?_⟩, ρ', ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    show u (idx (t + P)) = u (idx t)
    dsimp only [idx]
    have h1 : ¬ (t + P < t1) := by omega
    have h2 : ¬ (t < t1) := by omega
    rw [ite_neg h1, ite_neg h2]
    have hmod : (t + P - t1) % P = (t - t1) % P := by
      have hEq : t + P - t1 = (t - t1) + P := by omega
      rw [hEq, Nat.add_mod_right]
    rw [hmod]
  · show M.init (ρ (idx 0))
    dsimp only [idx]
    by_cases h0 : 0 < t1
    · rw [ite_pos h0]; exact hinit
    · have ht1z : t1 = 0 := by omega
      rw [ite_neg h0, ht1z]; simp [hinit]
  · intro t
    show M.step (ρ (idx t)) (u (idx t)) (fun k => absurd k.isLt (Nat.not_lt_zero _)) (ρ (idx (t + 1)))
    dsimp only [idx]
    by_cases ht : t < t1
    · rw [ite_pos ht]
      by_cases ht' : t + 1 < t1
      · rw [ite_pos ht']
        exact hstep t
      · have heq : t + 1 = t1 := by omega
        rw [ite_neg ht', heq]
        simp only [Nat.sub_self, Nat.zero_mod, Nat.add_zero]
        rw [← heq]
        exact hstep t
    · rw [ite_neg ht]
      have ht' : ¬ (t + 1 < t1) := by omega
      rw [ite_neg ht']
      let r := (t - t1) % P
      have hrlt : r < P := Nat.mod_lt (t - t1) hPpos
      have hstep_r := hstep (t1 + r)
      have hsucc : t + 1 - t1 = (t - t1) + 1 := by omega
      rw [hsucc]
      by_cases hwrap : r + 1 < P
      · have hmod' : ((t - t1) + 1) % P = r + 1 := by
          have hdiv : t - t1 = P * ((t - t1) / P) + r := (Nat.div_add_mod (t - t1) P).symm
          have h1 : (t - t1) + 1 = (r + 1) + P * ((t - t1) / P) := by omega
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwrap]
        rw [hmod']
        have hEq : t1 + (r + 1) = (t1 + r) + 1 := by omega
        rw [hEq]
        exact hstep_r
      · have hreq : r + 1 = P := by omega
        have hmod' : ((t - t1) + 1) % P = 0 := by
          have hdiv : t - t1 = P * ((t - t1) / P) + r := (Nat.div_add_mod (t - t1) P).symm
          have h1 : (t - t1) + 1 = P * ((t - t1) / P + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [h1, Nat.mul_mod_right]
        rw [hmod', Nat.add_zero]
        have ht2eq : (t1 + r) + 1 = t2 := by omega
        rw [ht2eq] at hstep_r
        rw [← hqeq] at hstep_r
        exact hstep_r
  · intro N
    refine ⟨t1 + N * P, by
      have hNP : N ≤ N * P := by simpa using Nat.mul_le_mul_left N hPpos
      omega, ?_⟩
    show M.acc (ρ (idx (t1 + N * P)))
    dsimp only [idx]
    have hge : ¬ (t1 + N * P < t1) := by omega
    rw [ite_neg hge]
    have hsub : t1 + N * P - t1 = N * P := by omega
    rw [hsub, Nat.mul_mod_left, Nat.add_zero]
    exact hseq_acc i

/-! ## 3. Explicit 9-State Synchronous 3-Tape NBA `limNBA` and Limit Characterization -/

/-- States of the 9-state synchronous 3-tape NBA `limNBA` recognizing `limRel u x y`. -/
inductive LimState where
  | init
  | pre00
  | pre10
  | pre01
  | pre11
  | postU1
  | post00
  | post10
  | post11
  deriving DecidableEq

/-- The 9-state synchronous 3-tape NBA recognizing `limRel u x y`.
    Parameter track: `u : Nat → Bool`; quantified tracks: `ys 0 = x`, `ys 1 = y`. -/
def limNBA : NBA Bool Bool LimState 2 where
  init q := q = .init
  acc  q := q = .postU1
  step q u ys q' :=
    let x := ys ⟨0, by decide⟩
    let y := ys ⟨1, by decide⟩
    match q with
    | .init =>
      u = true ∧ x = false ∧ y = false ∧ (q' = .pre00 ∨ q' = .postU1)
    | .pre00 =>
      u = false ∧
        ((x = false ∧ y = false ∧ q' = .pre00) ∨
         (x = true  ∧ y = false ∧ q' = .pre10) ∨
         (x = false ∧ y = true  ∧ q' = .pre01) ∨
         (x = true  ∧ y = true  ∧ q' = .pre11))
    | .pre10 =>
      u = false ∧ x = false ∧
        ((y = false ∧ q' = .pre10) ∨ (y = true ∧ q' = .pre11))
    | .pre01 =>
      u = false ∧ y = false ∧
        ((x = false ∧ q' = .pre01) ∨ (x = true ∧ q' = .pre11))
    | .pre11 =>
      (u = false ∧ x = false ∧ y = false ∧ q' = .pre11) ∨
      (u = true  ∧ x = false ∧ y = false ∧ (q' = .pre00 ∨ q' = .postU1))
    | .postU1 =>
      u = false ∧ y = false ∧
        ((x = false ∧ q' = .post00) ∨ (x = true ∧ q' = .post10))
    | .post00 =>
      u = false ∧ y = false ∧
        ((x = false ∧ q' = .post00) ∨ (x = true ∧ q' = .post10))
    | .post10 =>
      u = false ∧ x = false ∧
        ((y = false ∧ q' = .post10) ∨ (y = true ∧ q' = .post11))
    | .post11 =>
      (u = false ∧ x = false ∧ y = false ∧ q' = .post11) ∨
      (u = true  ∧ x = false ∧ y = false ∧ q' = .postU1)

/-- Pair-of-words wrapper into `Fin 2 → Nat → Bool` (definitionally reduces on `0` and `1`). -/
def pairTracks (x y : Nat → Bool) : Fin 2 → Nat → Bool
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

/-- `BlockStarts u b` states that `b : Nat → Nat` enumerates all `true` positions of
    `u ∈ (1 0⁺)^ω` in strictly increasing order with `b 0 = 0` and non-empty `0`-blocks. -/
def BlockStarts (u : Nat → Bool) (b : Nat → Nat) : Prop :=
  b 0 = 0 ∧ (∀ k, b k + 1 < b (k + 1)) ∧ (∀ t, u t = true ↔ ∃ k, t = b k)

theorem blockStarts_strictMono {u : Nat → Bool} {b : Nat → Nat} (hb : BlockStarts u b) :
    ∀ i j, i < j → b i < b j := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := hb.2.1 j
    by_cases heq : i = j
    · subst heq; omega
    · have := ih (by omega); omega

theorem blockStarts_unique {u : Nat → Bool} {b1 b2 : Nat → Nat}
    (h1 : BlockStarts u b1) (h2 : BlockStarts u b2) : ∀ k, b1 k = b2 k := by
  intro k
  induction k with
  | zero => rw [h1.1, h2.1]
  | succ k ih =>
    have hgt1 : b1 k < b1 (k + 1) := by have := h1.2.1 k; omega
    have hgt2 : b2 k < b2 (k + 1) := by have := h2.2.1 k; omega
    have hmem1 : ∃ j, b1 (k + 1) = b2 j := (h2.2.2 _).mp ((h1.2.2 _).mpr ⟨k + 1, rfl⟩)
    have hmem2 : ∃ j, b2 (k + 1) = b1 j := (h1.2.2 _).mp ((h2.2.2 _).mpr ⟨k + 1, rfl⟩)
    rcases hmem1 with ⟨j1, hj1⟩
    rcases hmem2 with ⟨j2, hj2⟩
    have hj1ge : k + 1 ≤ j1 := by
      apply Classical.byContradiction; intro hlt
      have hle : b2 j1 ≤ b2 k := by
        by_cases heq : j1 = k
        · subst heq; exact Nat.le_refl _
        · exact Nat.le_of_lt (blockStarts_strictMono h2 j1 k (by omega))
      omega
    have hj2ge : k + 1 ≤ j2 := by
      apply Classical.byContradiction; intro hlt
      have hle : b1 j2 ≤ b1 k := by
        by_cases heq : j2 = k
        · subst heq; exact Nat.le_refl _
        · exact Nat.le_of_lt (blockStarts_strictMono h1 j2 k (by omega))
      omega
    have hle1 : b2 (k + 1) ≤ b1 (k + 1) := by
      rw [hj1]
      by_cases heq : k + 1 = j1
      · subst heq; exact Nat.le_refl _
      · exact Nat.le_of_lt (blockStarts_strictMono h2 (k + 1) j1 (by omega))
    have hle2 : b1 (k + 1) ≤ b2 (k + 1) := by
      rw [hj2]
      by_cases heq : k + 1 = j2
      · subst heq; exact Nat.le_refl _
      · exact Nat.le_of_lt (blockStarts_strictMono h1 (k + 1) j2 (by omega))
    omega

/-- Unique `true` position of `x` in the open interval `(lo, hi)`. -/
def HasUniqueIn (x : Nat → Bool) (lo hi : Nat) : Prop :=
  ∃ p, lo < p ∧ p < hi ∧ x p = true ∧ ∀ q, lo < q → q < hi → x q = true → q = p

/-- Semantic relation recognized by `limNBA`: `u ∈ (1 0⁺)^ω`, `x` and `y` each place
    a unique `1` in every `0`-block of `u` (and `0` at every `1` of `u`), and eventually
    `x`'s `1` strictly precedes `y`'s `1` in every block. -/
def limRel (u x y : Nat → Bool) : Prop :=
  ∃ b, BlockStarts u b ∧
    (∀ t, u t = true → x t = false ∧ y t = false) ∧
    (∀ k, HasUniqueIn x (b k) (b (k + 1)) ∧ HasUniqueIn y (b k) (b (k + 1))) ∧
    (∃ K, ∀ k, K ≤ k → ∀ px py,
      (b k < px ∧ px < b (k + 1) ∧ x px = true) →
      (b k < py ∧ py < b (k + 1) ∧ y py = true) →
      px < py)

/-- Extract block starts from any word `u` with `u 0 = true`, infinitely many `true`s,
    and no two adjacent `true`s. -/
theorem exists_blockStarts {u : Nat → Bool}
    (h0 : u 0 = true)
    (hinf : ∀ t, ∃ t', t < t' ∧ u t' = true)
    (hsep : ∀ t, u t = true → u (t + 1) = false) :
    ∃ b, BlockStarts u b := by
  have hexNext : ∀ a, ∃ c, a < c ∧ u c = true ∧ ∀ d, a < d → d < c → u d = false := by
    intro a
    rcases hinf a with ⟨c0, hc0, hu0⟩
    -- Least `c > a` with `u c = true` by strong induction on `c0 - a`.
    have hleast : ∀ m c, c - a ≤ m → a < c → u c = true →
        ∃ c', a < c' ∧ u c' = true ∧ ∀ d, a < d → d < c' → u d = false := by
      intro m
      induction m with
      | zero => intro c hle hgt; omega
      | succ m ih =>
        intro c hle hgt hu
        by_cases hall : ∀ d, a < d → d < c → u d = false
        · exact ⟨c, hgt, hu, hall⟩
        · have hex : ∃ d, a < d ∧ d < c ∧ u d = true := by
            apply Classical.byContradiction; intro h
            apply hall; intro d h1 h2
            cases hd : u d
            · rfl
            · exact absurd ⟨d, h1, h2, hd⟩ h
          rcases hex with ⟨d, h1, h2, hud⟩
          exact ih d (by omega) h1 hud
    exact hleast (c0 - a) c0 (Nat.le_refl _) hc0 hu0
  let nextOne : Nat → Nat := fun a => Classical.choose (hexNext a)
  let b : Nat → Nat := fun k => Nat.rec (motive := fun _ => Nat) 0 (fun _ prev => nextOne prev) k
  have hb_true : ∀ k, u (b k) = true := by
    intro k
    cases k with
    | zero => exact h0
    | succ k => exact (Classical.choose_spec (hexNext (b k))).2.1
  have hb_step : ∀ k, b k + 1 < b (k + 1) := by
    intro k
    have hspec := Classical.choose_spec (hexNext (b k))
    have hgt : b k < b (k + 1) := hspec.1
    have hne : b (k + 1) ≠ b k + 1 := by
      intro heq
      have h1 := hsep (b k) (hb_true k)
      have h2 := hb_true (k + 1)
      rw [heq] at h2; rw [h1] at h2; exact Bool.noConfusion h2
    omega
  have hb_gap : ∀ k d, b k < d → d < b (k + 1) → u d = false :=
    fun k => (Classical.choose_spec (hexNext (b k))).2.2
  have hb_mono : ∀ k, k ≤ b k := by
    intro k
    induction k with
    | zero => exact Nat.le_refl 0
    | succ k ih => have := hb_step k; omega
  refine ⟨b, rfl, hb_step, ?_⟩
  intro t
  constructor
  · intro hut
    -- Find largest `k` with `b k ≤ t`.
    have hex : ∃ k, b k ≤ t ∧ t < b (k + 1) := by
      have hbound : t < b (t + 1) := by have := hb_mono (t + 1); omega
      have haux : ∀ m, t < b m → ∃ k, b k ≤ t ∧ t < b (k + 1) := by
        intro m
        induction m with
        | zero => intro h; change t < 0 at h; omega
        | succ m ih =>
          intro hm
          by_cases hle : b m ≤ t
          · exact ⟨m, hle, hm⟩
          · exact ih (by omega)
      exact haux (t + 1) hbound
    rcases hex with ⟨k, hle, hlt⟩
    by_cases heq : t = b k
    · exact ⟨k, heq⟩
    · have hf := hb_gap k t (by omega) hlt
      rw [hf] at hut; exact Bool.noConfusion hut
  · rintro ⟨k, rfl⟩; exact hb_true k

/-- Helper: characterize the state machine of `limNBA` along a single block `[a, c)` where
    `u a = true`, `u c = true`, and `u d = false` for all `a < d < c`. -/
theorem limNBA_block_pre {u x y : Nat → Bool} {ρ : Nat → LimState}
    (hstep : ∀ t, limNBA.step (ρ t) (u t) (pairTracks x y · t) (ρ (t + 1)))
    {a c : Nat} (hac : a + 1 < c)
    (hstart : ρ (a + 1) = .pre00)
    (hzeros : ∀ d, a < d → d < c → u d = false)
    (huc : u c = true) :
    HasUniqueIn x a c ∧ HasUniqueIn y a c ∧
    x c = false ∧ y c = false ∧ (ρ (c + 1) = .pre00 ∨ ρ (c + 1) = .postU1) := by
  -- Track the invariant for `d ∈ [a + 1, c]`:
  -- `ρ d` is one of `pre00, pre10, pre01, pre11`, recording exact counts of `x=true` and `y=true` in `(a, d)`.
  have hinv : ∀ d, a + 1 ≤ d → d ≤ c →
      (ρ d = .pre00 ∧ (∀ p, a < p → p < d → x p = false ∧ y p = false)) ∨
      (ρ d = .pre10 ∧ HasUniqueIn x a d ∧ (∀ p, a < p → p < d → y p = false)) ∨
      (ρ d = .pre01 ∧ (∀ p, a < p → p < d → x p = false) ∧ HasUniqueIn y a d) ∨
      (ρ d = .pre11 ∧ HasUniqueIn x a d ∧ HasUniqueIn y a d) := by
    intro d hge hle
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hbase : d + 1 = a + 1
      · left
        rw [hbase]
        exact ⟨hstart, fun p h1 h2 => by omega⟩
      · have hPrev := ih (by omega) (by omega)
        have hdlt : d < c := by omega
        have hud : u d = false := hzeros d (by omega) hdlt
        have hst := hstep d
        simp only [limNBA, pairTracks] at hst
        rcases hPrev with ⟨hq, hall⟩ | ⟨hq, hx, hy⟩ | ⟨hq, hx, hy⟩ | ⟨hq, hx, hy⟩
        · rw [hq] at hst
          rcases hst with ⟨_, hbr⟩
          rcases hbr with ⟨hxd, hyd, hq'⟩ | ⟨hxd, hyd, hq'⟩ | ⟨hxd, hyd, hq'⟩ | ⟨hxd, hyd, hq'⟩
          · left; refine ⟨hq', fun p h1 h2 => ?_⟩
            by_cases hp : p = d
            · subst hp; exact ⟨hxd, hyd⟩
            · exact hall p h1 (by omega)
          · right; left; refine ⟨hq', ⟨d, by omega, by omega, hxd, ?_⟩, ?_⟩
            · intro q h1 h2 hxq
              by_cases hqd : q = d
              · exact hqd
              · have := (hall q h1 (by omega)).1; rw [this] at hxq; exact Bool.noConfusion hxq
            · intro p h1 h2
              by_cases hp : p = d
              · subst hp; exact hyd
              · exact (hall p h1 (by omega)).2
          · right; right; left; refine ⟨hq', ?_, ⟨d, by omega, by omega, hyd, ?_⟩⟩
            · intro p h1 h2
              by_cases hp : p = d
              · subst hp; exact hxd
              · exact (hall p h1 (by omega)).1
            · intro q h1 h2 hyq
              by_cases hqd : q = d
              · exact hqd
              · have := (hall q h1 (by omega)).2; rw [this] at hyq; exact Bool.noConfusion hyq
          · right; right; right
            refine ⟨hq', ⟨d, by omega, by omega, hxd, ?_⟩, ⟨d, by omega, by omega, hyd, ?_⟩⟩
            · intro q h1 h2 hxq
              by_cases hqd : q = d
              · exact hqd
              · have := (hall q h1 (by omega)).1; rw [this] at hxq; exact Bool.noConfusion hxq
            · intro q h1 h2 hyq
              by_cases hqd : q = d
              · exact hqd
              · have := (hall q h1 (by omega)).2; rw [this] at hyq; exact Bool.noConfusion hyq
        · rw [hq] at hst
          rcases hst with ⟨_, hxd, hbr⟩
          rcases hx with ⟨px, hpx1, hpx2, hpxt, hpxu⟩
          have hx' : HasUniqueIn x a (d + 1) := ⟨px, hpx1, by omega, hpxt, fun q h1 h2 hxq => by
            by_cases hqd : q = d
            · subst hqd; rw [hxd] at hxq; exact Bool.noConfusion hxq
            · exact hpxu q h1 (by omega) hxq⟩
          rcases hbr with ⟨hyd, hq'⟩ | ⟨hyd, hq'⟩
          · right; left; refine ⟨hq', hx', fun p h1 h2 => ?_⟩
            by_cases hp : p = d
            · subst hp; exact hyd
            · exact hy p h1 (by omega)
          · right; right; right
            refine ⟨hq', hx', ⟨d, by omega, by omega, hyd, fun q h1 h2 hyq => ?_⟩⟩
            by_cases hqd : q = d
            · exact hqd
            · have := hy q h1 (by omega); rw [this] at hyq; exact Bool.noConfusion hyq
        · rw [hq] at hst
          rcases hst with ⟨_, hyd, hbr⟩
          rcases hy with ⟨py, hpy1, hpy2, hpyt, hpyu⟩
          have hy' : HasUniqueIn y a (d + 1) := ⟨py, hpy1, by omega, hpyt, fun q h1 h2 hyq => by
            by_cases hqd : q = d
            · subst hqd; rw [hyd] at hyq; exact Bool.noConfusion hyq
            · exact hpyu q h1 (by omega) hyq⟩
          rcases hbr with ⟨hxd, hq'⟩ | ⟨hxd, hq'⟩
          · right; right; left; refine ⟨hq', ?_, hy'⟩
            intro p h1 h2
            by_cases hp : p = d
            · subst hp; exact hxd
            · exact hx p h1 (by omega)
          · right; right; right
            refine ⟨hq', ⟨d, by omega, by omega, hxd, fun q h1 h2 hxq => ?_⟩, hy'⟩
            by_cases hqd : q = d
            · exact hqd
            · have := hx q h1 (by omega); rw [this] at hxq; exact Bool.noConfusion hxq
        · rw [hq] at hst
          rcases hst with ⟨_, hxd, hyd, hq'⟩ | ⟨huc', _⟩
          · rcases hx with ⟨px, hpx1, hpx2, hpxt, hpxu⟩
            rcases hy with ⟨py, hpy1, hpy2, hpyt, hpyu⟩
            right; right; right
            refine ⟨hq', ⟨px, hpx1, by omega, hpxt, fun q h1 h2 hxq => ?_⟩,
                         ⟨py, hpy1, by omega, hpyt, fun q h1 h2 hyq => ?_⟩⟩
            · by_cases hqd : q = d
              · subst hqd; rw [hxd] at hxq; exact Bool.noConfusion hxq
              · exact hpxu q h1 (by omega) hxq
            · by_cases hqd : q = d
              · subst hqd; rw [hyd] at hyq; exact Bool.noConfusion hyq
              · exact hpyu q h1 (by omega) hyq
          · rw [hud] at huc'; exact Bool.noConfusion huc'
  have hc := hinv c (by omega) (Nat.le_refl c)
  have hstc := hstep c
  simp only [limNBA, pairTracks] at hstc
  rcases hc with ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, hx, hy⟩
  · rw [hq] at hstc; rw [huc] at hstc; exact Bool.noConfusion hstc.1
  · rw [hq] at hstc; rw [huc] at hstc; exact Bool.noConfusion hstc.1
  · rw [hq] at hstc; rw [huc] at hstc; exact Bool.noConfusion hstc.1
  · rw [hq] at hstc
    rcases hstc with ⟨huf, _⟩ | ⟨_, hxc, hyc, hq'⟩
    · rw [huc] at huf; exact Bool.noConfusion huf
    · exact ⟨hx, hy, hxc, hyc, hq'⟩

/-- Helper: characterize the state machine of `limNBA` along a single post-phase block `[a, c)`
    starting at `ρ (a + 1) = .postU1`. -/
theorem limNBA_block_post {u x y : Nat → Bool} {ρ : Nat → LimState}
    (hstep : ∀ t, limNBA.step (ρ t) (u t) (pairTracks x y · t) (ρ (t + 1)))
    {a c : Nat} (hac : a + 1 < c)
    (hstart : ρ (a + 1) = .postU1)
    (hzeros : ∀ d, a < d → d < c → u d = false)
    (huc : u c = true) :
    HasUniqueIn x a c ∧ HasUniqueIn y a c ∧
    (∀ px py, (a < px ∧ px < c ∧ x px = true) → (a < py ∧ py < c ∧ y py = true) → px < py) ∧
    x c = false ∧ y c = false ∧ ρ (c + 1) = .postU1 := by
  have hinv : ∀ d, a + 1 ≤ d → d ≤ c →
      ((ρ d = .postU1 ∨ ρ d = .post00) ∧ (∀ p, a < p → p < d → x p = false ∧ y p = false)) ∨
      (ρ d = .post10 ∧ HasUniqueIn x a d ∧ (∀ p, a < p → p < d → y p = false)) ∨
      (ρ d = .post11 ∧ HasUniqueIn x a d ∧ HasUniqueIn y a d ∧
        ∀ px py, (a < px ∧ px < d ∧ x px = true) → (a < py ∧ py < d ∧ y py = true) → px < py) := by
    intro d hge hle
    induction d with
    | zero => omega
    | succ d ih =>
      by_cases hbase : d + 1 = a + 1
      · left; rw [hbase]
        exact ⟨Or.inl hstart, fun p h1 h2 => by omega⟩
      · have hPrev := ih (by omega) (by omega)
        have hud : u d = false := hzeros d (by omega) (by omega)
        have hst := hstep d
        simp only [limNBA, pairTracks] at hst
        rcases hPrev with ⟨hq, hall⟩ | ⟨hq, hx, hy⟩ | ⟨hq, hx, hy, hord⟩
        · have hbr : y d = false ∧ ((x d = false ∧ ρ (d + 1) = .post00) ∨ (x d = true ∧ ρ (d + 1) = .post10)) := by
            rcases hq with hq | hq <;> (rw [hq] at hst; exact hst.2)
          rcases hbr with ⟨hyd, ⟨hxd, hq'⟩ | ⟨hxd, hq'⟩⟩
          · left; refine ⟨Or.inr hq', fun p h1 h2 => ?_⟩
            by_cases hp : p = d
            · subst hp; exact ⟨hxd, hyd⟩
            · exact hall p h1 (by omega)
          · right; left; refine ⟨hq', ⟨d, by omega, by omega, hxd, ?_⟩, ?_⟩
            · intro q h1 h2 hxq
              by_cases hqd : q = d
              · exact hqd
              · have := (hall q h1 (by omega)).1; rw [this] at hxq; exact Bool.noConfusion hxq
            · intro p h1 h2
              by_cases hp : p = d
              · subst hp; exact hyd
              · exact (hall p h1 (by omega)).2
        · rw [hq] at hst
          rcases hst with ⟨_, hxd, hbr⟩
          rcases hx with ⟨px, hpx1, hpx2, hpxt, hpxu⟩
          have hx' : HasUniqueIn x a (d + 1) := ⟨px, hpx1, by omega, hpxt, fun q h1 h2 hxq => by
            by_cases hqd : q = d
            · subst hqd; rw [hxd] at hxq; exact Bool.noConfusion hxq
            · exact hpxu q h1 (by omega) hxq⟩
          rcases hbr with ⟨hyd, hq'⟩ | ⟨hyd, hq'⟩
          · right; left; refine ⟨hq', hx', fun p h1 h2 => ?_⟩
            by_cases hp : p = d
            · subst hp; exact hyd
            · exact hy p h1 (by omega)
          · right; right
            refine ⟨hq', hx', ⟨d, by omega, by omega, hyd, fun q h1 h2 hyq => ?_⟩, ?_⟩
            · by_cases hqd : q = d
              · exact hqd
              · have := hy q h1 (by omega); rw [this] at hyq; exact Bool.noConfusion hyq
            · intro px' py' ⟨hpx'1, hpx'2, hpx't⟩ ⟨hpy'1, hpy'2, hpy't⟩
              have hpxeq : px' = px := by
                by_cases hqd : px' = d
                · subst hqd; rw [hxd] at hpx't; exact Bool.noConfusion hpx't
                · exact hpxu px' hpx'1 (by omega) hpx't
              have hpyeq : py' = d := by
                by_cases hqd : py' = d
                · exact hqd
                · have := hy py' hpy'1 (by omega); rw [this] at hpy't; exact Bool.noConfusion hpy't
              omega
        · rw [hq] at hst
          rcases hst with ⟨_, hxd, hyd, hq'⟩ | ⟨huc', _⟩
          · rcases hx with ⟨px, hpx1, hpx2, hpxt, hpxu⟩
            rcases hy with ⟨py, hpy1, hpy2, hpyt, hpyu⟩
            right; right
            refine ⟨hq', ⟨px, hpx1, by omega, hpxt, fun q h1 h2 hxq => ?_⟩,
                         ⟨py, hpy1, by omega, hpyt, fun q h1 h2 hyq => ?_⟩, ?_⟩
            · by_cases hqd : q = d
              · subst hqd; rw [hxd] at hxq; exact Bool.noConfusion hxq
              · exact hpxu q h1 (by omega) hxq
            · by_cases hqd : q = d
              · subst hqd; rw [hyd] at hyq; exact Bool.noConfusion hyq
              · exact hpyu q h1 (by omega) hyq
            · intro px' py' ⟨hpx'1, hpx'2, hpx't⟩ ⟨hpy'1, hpy'2, hpy't⟩
              have h1 : px' < d := by
                by_cases hqd : px' = d
                · subst hqd; rw [hxd] at hpx't; exact Bool.noConfusion hpx't
                · omega
              have h2 : py' < d := by
                by_cases hqd : py' = d
                · subst hqd; rw [hyd] at hpy't; exact Bool.noConfusion hpy't
                · omega
              exact hord px' py' ⟨hpx'1, h1, hpx't⟩ ⟨hpy'1, h2, hpy't⟩
          · rw [hud] at huc'; exact Bool.noConfusion huc'
  have hc := hinv c (by omega) (Nat.le_refl c)
  have hstc := hstep c
  simp only [limNBA, pairTracks] at hstc
  rcases hc with ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, hx, hy, hord⟩
  · rcases hq with hq | hq <;> (rw [hq] at hstc; rw [huc] at hstc; exact Bool.noConfusion hstc.1)
  · rw [hq] at hstc; rw [huc] at hstc; exact Bool.noConfusion hstc.1
  · rw [hq] at hstc
    rcases hstc with ⟨huf, _⟩ | ⟨_, hxc, hyc, hq'⟩
    · rw [huc] at huf; exact Bool.noConfusion huf
    · exact ⟨hx, hy, hord, hxc, hyc, hq'⟩

/-- **Theorem 1**: The explicit 9-state synchronous NBA `limNBA` recognizes `limRel` exactly. -/
theorem limNBA_accepts_iff (u x y : Nat → Bool) :
    limNBA.Accepts u (pairTracks x y) ↔ limRel u x y := by
  constructor
  · rintro ⟨ρ, ⟨hinit, hstep⟩, hinf⟩
    have hρ0 : ρ 0 = .init := hinit
    have h0 := hstep 0
    simp only [limNBA, pairTracks, hρ0] at h0
    rcases h0 with ⟨hu0, hx0, hy0, hρ1⟩
    -- Any `t` with `ρ (t + 1) = .postU1` must have `u t = true`, so `u` has infinitely many `true`s.
    have hpost_u : ∀ t, ρ (t + 1) = .postU1 → u t = true := by
      intro t hpt
      have hst := hstep t
      simp only [limNBA, pairTracks] at hst
      cases hqt : ρ t <;> rw [hqt] at hst <;> rw [hpt] at hst
      · exact hst.1
      · rcases hst.2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact LimState.noConfusion h
      · rcases hst.2.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact LimState.noConfusion h
      · rcases hst.2.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact LimState.noConfusion h
      · rcases hst with ⟨_, _, _, h⟩ | ⟨hu, _⟩
        · exact LimState.noConfusion h
        · exact hu
      · rcases hst.2.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact LimState.noConfusion h
      · rcases hst.2.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact LimState.noConfusion h
      · rcases hst.2.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> exact LimState.noConfusion h
      · rcases hst with ⟨_, _, _, h⟩ | ⟨hu, _⟩
        · exact LimState.noConfusion h
        · exact hu
    have hu_inf : ∀ t, ∃ t', t < t' ∧ u t' = true := by
      intro t
      rcases hinf (t + 2) with ⟨m, hm, hma⟩
      cases m with
      | zero => omega
      | succ m' =>
        exact ⟨m', by omega, hpost_u m' hma⟩
    have hu_sep : ∀ t, u t = true → u (t + 1) = false := by
      intro t hut
      have hst := hstep t
      have hst1 := hstep (t + 1)
      simp only [limNBA, pairTracks] at hst hst1
      have hnext_q : ρ (t + 1) = .pre00 ∨ ρ (t + 1) = .postU1 := by
        cases hqt : ρ t <;> rw [hqt] at hst
        · exact hst.2.2.2
        · rw [hut] at hst; exact Bool.noConfusion hst.1
        · rw [hut] at hst; exact Bool.noConfusion hst.1
        · rw [hut] at hst; exact Bool.noConfusion hst.1
        · rcases hst with ⟨hf, _⟩ | ⟨_, _, _, hq'⟩
          · rw [hut] at hf; exact Bool.noConfusion hf
          · exact hq'
        · rw [hut] at hst; exact Bool.noConfusion hst.1
        · rw [hut] at hst; exact Bool.noConfusion hst.1
        · rw [hut] at hst; exact Bool.noConfusion hst.1
        · rcases hst with ⟨hf, _⟩ | ⟨_, _, _, hq'⟩
          · rw [hut] at hf; exact Bool.noConfusion hf
          · exact Or.inr hq'
      rcases hnext_q with hq' | hq' <;> (rw [hq'] at hst1; exact hst1.1)
    rcases exists_blockStarts hu0 hu_inf hu_sep with ⟨b, hb⟩
    -- Prove by induction on `k` that `ρ (b k + 1) ∈ {pre00, postU1}`, and once `.postU1`, stays `.postU1`.
    have hstate : ∀ k, (ρ (b k + 1) = .pre00 ∨ ρ (b k + 1) = .postU1) ∧
        x (b k) = false ∧ y (b k) = false := by
      intro k
      induction k with
      | zero => rw [hb.1]; exact ⟨hρ1, hx0, hy0⟩
      | succ k ih =>
        have hzeros : ∀ d, b k < d → d < b (k + 1) → u d = false := by
          intro d h1 h2
          cases hd : u d
          · rfl
          · rcases (hb.2.2 d).mp hd with ⟨j, rfl⟩
            rcases Nat.lt_trichotomy j k with hlt | heq | hgt
            · have := blockStarts_strictMono hb j k hlt; omega
            · subst heq; omega
            · have hge : k + 1 ≤ j := by omega
              have hle : b (k + 1) ≤ b j := by
                by_cases hj : k + 1 = j
                · subst hj; exact Nat.le_refl _
                · exact Nat.le_of_lt (blockStarts_strictMono hb (k + 1) j (by omega))
              omega
        have huc : u (b (k + 1)) = true := (hb.2.2 _).mpr ⟨k + 1, rfl⟩
        rcases ih.1 with hpre | hpost
        · have hb1 := limNBA_block_pre hstep (hb.2.1 k) hpre hzeros huc
          exact ⟨hb1.2.2.2.2, hb1.2.2.1, hb1.2.2.2.1⟩
        · have hb2 := limNBA_block_post hstep (hb.2.1 k) hpost hzeros huc
          exact ⟨Or.inr hb2.2.2.2.2.2, hb2.2.2.2.1, hb2.2.2.2.2.1⟩
    -- Find some `K` with `ρ (b K + 1) = .postU1`.
    rcases hinf 1 with ⟨m, hm, hma⟩
    cases m with
    | zero => omega
    | succ m' =>
      have hum : u m' = true := hpost_u m' hma
      rcases (hb.2.2 m').mp hum with ⟨K, rfl⟩
      have hpost_all : ∀ k, K ≤ k → ρ (b k + 1) = .postU1 := by
        intro k hk
        induction k with
        | zero =>
          have hKz : K = 0 := by omega
          subst hKz; exact hma
        | succ k ih =>
          by_cases heq : K = k + 1
          · subst heq; exact hma
          · have hprev := ih (by omega)
            have hzeros : ∀ d, b k < d → d < b (k + 1) → u d = false := by
              intro d h1 h2
              cases hd : u d
              · rfl
              · rcases (hb.2.2 d).mp hd with ⟨j, rfl⟩
                rcases Nat.lt_trichotomy j k with hlt | heq' | hgt
                · have := blockStarts_strictMono hb j k hlt; omega
                · subst heq'; omega
                · have hle : b (k + 1) ≤ b j := by
                    by_cases hj : k + 1 = j
                    · subst hj; exact Nat.le_refl _
                    · exact Nat.le_of_lt (blockStarts_strictMono hb (k + 1) j (by omega))
                  omega
            have huc : u (b (k + 1)) = true := (hb.2.2 _).mpr ⟨k + 1, rfl⟩
            exact (limNBA_block_post hstep (hb.2.1 k) hprev hzeros huc).2.2.2.2.2
      refine ⟨b, hb, ?_, ?_, ⟨K, ?_⟩⟩
      · intro t hut
        rcases (hb.2.2 t).mp hut with ⟨k, rfl⟩
        exact (hstate k).2
      · intro k
        have hzeros : ∀ d, b k < d → d < b (k + 1) → u d = false := by
          intro d h1 h2
          cases hd : u d
          · rfl
          · rcases (hb.2.2 d).mp hd with ⟨j, rfl⟩
            rcases Nat.lt_trichotomy j k with hlt | heq | hgt
            · have := blockStarts_strictMono hb j k hlt; omega
            · subst heq; omega
            · have hle : b (k + 1) ≤ b j := by
                by_cases hj : k + 1 = j
                · subst hj; exact Nat.le_refl _
                · exact Nat.le_of_lt (blockStarts_strictMono hb (k + 1) j (by omega))
              omega
        have huc : u (b (k + 1)) = true := (hb.2.2 _).mpr ⟨k + 1, rfl⟩
        rcases (hstate k).1 with hpre | hpost
        · have hb1 := limNBA_block_pre hstep (hb.2.1 k) hpre hzeros huc
          exact ⟨hb1.1, hb1.2.1⟩
        · have hb2 := limNBA_block_post hstep (hb.2.1 k) hpost hzeros huc
          exact ⟨hb2.1, hb2.2.1⟩
      · intro k hk
        have hzeros : ∀ d, b k < d → d < b (k + 1) → u d = false := by
          intro d h1 h2
          cases hd : u d
          · rfl
          · rcases (hb.2.2 d).mp hd with ⟨j, rfl⟩
            rcases Nat.lt_trichotomy j k with hlt | heq | hgt
            · have := blockStarts_strictMono hb j k hlt; omega
            · subst heq; omega
            · have hle : b (k + 1) ≤ b j := by
                by_cases hj : k + 1 = j
                · subst hj; exact Nat.le_refl _
                · exact Nat.le_of_lt (blockStarts_strictMono hb (k + 1) j (by omega))
              omega
        have huc : u (b (k + 1)) = true := (hb.2.2 _).mpr ⟨k + 1, rfl⟩
        exact (limNBA_block_post hstep (hb.2.1 k) (hpost_all k hk) hzeros huc).2.2.1
  · -- Completeness: build an explicit accepting run `ρ` of `limNBA` from `limRel u x y`.
    rintro ⟨b, hb, hxy0, huniq, ⟨K, hord⟩⟩
    have hb_ge : ∀ k, k ≤ b k := by
      intro k; induction k with
      | zero => omega
      | succ k ih => have := hb.2.1 k; omega
    -- For every `t ≥ 1`, find the unique block index `k` with `b k < t ≤ b (k + 1)`.
    have hblk : ∀ t, 0 < t → ∃ k, b k < t ∧ t ≤ b (k + 1) := by
      intro t ht
      have hbound : t ≤ b t := hb_ge t
      have haux : ∀ m, t ≤ b m → ∃ k, b k < t ∧ t ≤ b (k + 1) := by
        intro m
        induction m with
        | zero => rw [hb.1]; omega
        | succ m ih =>
          intro hm
          by_cases hlt : b m < t
          · exact ⟨m, hlt, hm⟩
          · exact ih (by omega)
      exact haux t hbound
    -- Choose unique positions `px k, py k ∈ (b k, b (k + 1))`.
    let px : Nat → Nat := fun k => Classical.choose (huniq k).1
    let py : Nat → Nat := fun k => Classical.choose (huniq k).2
    have hpx : ∀ k, b k < px k ∧ px k < b (k + 1) ∧ x (px k) = true ∧
        ∀ q, b k < q → q < b (k + 1) → x q = true → q = px k :=
      fun k => Classical.choose_spec (huniq k).1
    have hpy : ∀ k, b k < py k ∧ py k < b (k + 1) ∧ y (py k) = true ∧
        ∀ q, b k < q → q < b (k + 1) → y q = true → q = py k :=
      fun k => Classical.choose_spec (huniq k).2
    have hpx_lt_py : ∀ k, K ≤ k → px k < py k := fun k hk =>
      hord k hk (px k) (py k) ⟨(hpx k).1, (hpx k).2.1, (hpx k).2.2.1⟩
                               ⟨(hpy k).1, (hpy k).2.1, (hpy k).2.2.1⟩
    -- Define the run `ρ t` cleanly from block index `k` of `t` (for `t ≥ 1`):
    let stateAt (k t : Nat) : LimState :=
      if k < K then
        if t ≤ px k then
          if t ≤ py k then .pre00 else .pre01
        else
          if t ≤ py k then .pre10 else .pre11
      else
        if t = b k + 1 then .postU1
        else if t ≤ px k then .post00
        else if t ≤ py k then .post10
        else .post11
    let ρ : Nat → LimState := fun t =>
      if ht : 0 < t then stateAt (Classical.choose (hblk t ht)) t else .init
    have hblk_eq : ∀ t (ht : 0 < t) k, b k < t → t ≤ b (k + 1) →
        Classical.choose (hblk t ht) = k := by
      intro t ht k h1 h2
      have hspec := Classical.choose_spec (hblk t ht)
      rcases Nat.lt_trichotomy (Classical.choose (hblk t ht)) k with hlt | heq | hgt
      · have hle : b (Classical.choose (hblk t ht) + 1) ≤ b k := by
          by_cases h' : Classical.choose (hblk t ht) + 1 = k
          · rw [h']; exact Nat.le_refl _
          · exact Nat.le_of_lt (blockStarts_strictMono hb _ _ (by omega))
        omega
      · exact heq
      · have hle : b (k + 1) ≤ b (Classical.choose (hblk t ht)) := by
          by_cases h' : k + 1 = Classical.choose (hblk t ht)
          · rw [h']; exact Nat.le_refl _
          · exact Nat.le_of_lt (blockStarts_strictMono hb _ _ (by omega))
        omega
    have hρ_at : ∀ k t, b k < t → t ≤ b (k + 1) → ρ t = stateAt k t := by
      intro k t h1 h2
      have ht : 0 < t := by omega
      simp only [ρ, dite_pos ht, hblk_eq t ht k h1 h2]
    have hx_false : ∀ k t, b k < t → t < b (k + 1) → t ≠ px k → x t = false := by
      intro k t h1 h2 hne
      cases hx : x t
      · rfl
      · exact absurd ((hpx k).2.2.2 t h1 h2 hx) hne
    have hy_false : ∀ k t, b k < t → t < b (k + 1) → t ≠ py k → y t = false := by
      intro k t h1 h2 hne
      cases hy : y t
      · rfl
      · exact absurd ((hpy k).2.2.2 t h1 h2 hy) hne
    have hu_false : ∀ k t, b k < t → t < b (k + 1) → u t = false := by
      intro k t h1 h2
      cases hu : u t
      · rfl
      · rcases (hb.2.2 t).mp hu with ⟨j, rfl⟩
        rcases Nat.lt_trichotomy j k with hlt | heq | hgt
        · have := blockStarts_strictMono hb j k hlt; omega
        · subst heq; omega
        · have hle : b (k + 1) ≤ b j := by
            by_cases h' : k + 1 = j
            · rw [h']; exact Nat.le_refl _
            · exact Nat.le_of_lt (blockStarts_strictMono hb (k + 1) j (by omega))
          omega
    refine ⟨ρ, ⟨by simp [ρ, limNBA], ?_⟩, ?_⟩
    · intro t
      cases t with
      | zero =>
        have h0u : u 0 = true := (hb.2.2 0).mpr ⟨0, hb.1.symm⟩
        have h0xy := hxy0 0 h0u
        have h0b := hb.1
        have hstep0 := hb.2.1 0
        have h1 : b 0 < 1 := by omega
        have h2 : 1 ≤ b 1 := by change 1 ≤ b (0 + 1); omega
        have hρ0 : ρ 0 = .init := by simp [ρ]
        have hρ1 : ρ 1 = stateAt 0 1 := hρ_at 0 1 h1 h2
        show limNBA.step (ρ 0) (u 0) (pairTracks x y · 0) (ρ 1)
        rw [hρ0, hρ1]
        dsimp only [limNBA, pairTracks]
        refine ⟨h0u, h0xy.1, h0xy.2, ?_⟩
        dsimp only [stateAt]
        by_cases hK : 0 < K
        · rw [ite_pos hK]
          have h1x : 1 ≤ px 0 := by have := (hpx 0).1; omega
          have h1y : 1 ≤ py 0 := by have := (hpy 0).1; omega
          rw [ite_pos h1x, ite_pos h1y]; exact Or.inl rfl
        · rw [ite_neg hK, h0b]; simp
      | succ t' =>
        have ht : 0 < t' + 1 := Nat.zero_lt_succ t'
        let k := Classical.choose (hblk (t' + 1) ht)
        have hkspec := Classical.choose_spec (hblk (t' + 1) ht)
        have hk1 : b k < t' + 1 := hkspec.1
        have hk2 : t' + 1 ≤ b (k + 1) := hkspec.2
        have hρt : ρ (t' + 1) = stateAt k (t' + 1) := hρ_at k (t' + 1) hk1 hk2
        by_cases hend : t' + 1 = b (k + 1)
        · -- Boundary step at `t' + 1 = b (k + 1)`: transition to block `k + 1`.
          have hut : u (t' + 1) = true := (hb.2.2 _).mpr ⟨k + 1, hend⟩
          have hxy := hxy0 (t' + 1) hut
          have hρn : ρ (t' + 2) = stateAt (k + 1) (t' + 2) := by
            apply hρ_at (k + 1) (t' + 2)
            · omega
            · have := hb.2.1 (k + 1); omega
          show limNBA.step (ρ (t' + 1)) (u (t' + 1)) (pairTracks x y · (t' + 1)) (ρ (t' + 2))
          rw [hρt, hρn]
          dsimp only [stateAt]
          have hpxlt : ¬ (t' + 1 ≤ px k) := by have := (hpx k).2.1; omega
          have hpylt : ¬ (t' + 1 ≤ py k) := by have := (hpy k).2.1; omega
          have hne1 : ¬ (t' + 1 = b k + 1) := by have := hb.2.1 k; omega
          by_cases hkK : k < K
          · rw [ite_pos hkK, ite_neg hpxlt, ite_neg hpylt]
            simp only [limNBA, pairTracks]
            right
            refine ⟨hut, hxy.1, hxy.2, ?_⟩
            by_cases hk1K : k + 1 < K
            · rw [ite_pos hk1K]
              have h1x : t' + 2 ≤ px (k + 1) := by have := (hpx (k + 1)).1; omega
              have h1y : t' + 2 ≤ py (k + 1) := by have := (hpy (k + 1)).1; omega
              rw [ite_pos h1x, ite_pos h1y]; exact Or.inl rfl
            · rw [ite_neg hk1K, ite_pos (by omega : t' + 2 = b (k + 1) + 1)]
              exact Or.inr rfl
          · rw [ite_neg hkK, ite_neg hne1, ite_neg hpxlt, ite_neg hpylt]
            simp only [limNBA, pairTracks]
            right
            have hk1K : ¬ (k + 1 < K) := by omega
            rw [ite_neg hk1K, ite_pos (by omega : t' + 2 = b (k + 1) + 1)]
            exact ⟨hut, hxy.1, hxy.2, rfl⟩
        · -- Interior step `b k < t' + 1 < b (k + 1)`.
          have hlt : t' + 1 < b (k + 1) := by omega
          have hut : u (t' + 1) = false := hu_false k (t' + 1) hk1 hlt
          have hρn : ρ (t' + 2) = stateAt k (t' + 2) :=
            hρ_at k (t' + 2) (by omega) (by omega)
          show limNBA.step (ρ (t' + 1)) (u (t' + 1)) (pairTracks x y · (t' + 1)) (ρ (t' + 2))
          rw [hρt, hρn]
          dsimp only [stateAt]
          by_cases hkK : k < K
          · rw [ite_pos hkK, ite_pos hkK]
            by_cases h1 : t' + 1 ≤ px k
            · by_cases h2 : t' + 1 ≤ py k
              · rw [ite_pos h1, ite_pos h2]
                simp only [limNBA, pairTracks]
                refine ⟨hut, ?_⟩
                by_cases hxeq : t' + 1 = px k
                · by_cases hyeq : t' + 1 = py k
                  · rw [ite_neg (by omega), ite_neg (by omega)]
                    right; right; right
                    exact ⟨by rw [hxeq]; exact (hpx k).2.2.1, by rw [hyeq]; exact (hpy k).2.2.1, rfl⟩
                  · rw [ite_neg (by omega), ite_pos (by omega)]
                    right; left
                    exact ⟨by rw [hxeq]; exact (hpx k).2.2.1, hy_false k _ hk1 hlt hyeq, rfl⟩
                · by_cases hyeq : t' + 1 = py k
                  · rw [ite_pos (by omega), ite_neg (by omega)]
                    right; right; left
                    exact ⟨hx_false k _ hk1 hlt hxeq, by rw [hyeq]; exact (hpy k).2.2.1, rfl⟩
                  · rw [ite_pos (by omega), ite_pos (by omega)]
                    left
                    exact ⟨hx_false k _ hk1 hlt hxeq, hy_false k _ hk1 hlt hyeq, rfl⟩
              · rw [ite_pos h1, ite_neg h2]
                simp only [limNBA, pairTracks]
                have hyf : y (t' + 1) = false := hy_false k _ hk1 hlt (by omega)
                refine ⟨hut, hyf, ?_⟩
                by_cases hxeq : t' + 1 = px k
                · rw [ite_neg (by omega), ite_neg (by omega)]
                  right; exact ⟨by rw [hxeq]; exact (hpx k).2.2.1, rfl⟩
                · rw [ite_pos (by omega), ite_neg (by omega)]
                  left; exact ⟨hx_false k _ hk1 hlt hxeq, rfl⟩
            · by_cases h2 : t' + 1 ≤ py k
              · rw [ite_neg h1, ite_pos h2]
                simp only [limNBA, pairTracks]
                have hxf : x (t' + 1) = false := hx_false k _ hk1 hlt (by omega)
                refine ⟨hut, hxf, ?_⟩
                by_cases hyeq : t' + 1 = py k
                · rw [ite_neg (by omega), ite_neg (by omega)]
                  right; exact ⟨by rw [hyeq]; exact (hpy k).2.2.1, rfl⟩
                · rw [ite_neg (by omega), ite_pos (by omega)]
                  left; exact ⟨hy_false k _ hk1 hlt hyeq, rfl⟩
              · rw [ite_neg h1, ite_neg h2, ite_neg (by omega), ite_neg (by omega)]
                simp only [limNBA, pairTracks]
                left
                exact ⟨hut, hx_false k _ hk1 hlt (by omega), hy_false k _ hk1 hlt (by omega), trivial⟩
          · -- Post-phase interior step: `K ≤ k`, so `px k < py k`.
            have hlt_xy : px k < py k := hpx_lt_py k (by omega)
            rw [ite_neg hkK, ite_neg hkK]
            have hne_next : ¬ (t' + 2 = b k + 1) := by omega
            by_cases hfirst : t' + 1 = b k + 1
            · rw [ite_pos hfirst, ite_neg hne_next]
              have hyf : y (t' + 1) = false := hy_false k _ hk1 hlt (by have := (hpx k).1; omega)
              simp only [limNBA, pairTracks]
              refine ⟨hut, hyf, ?_⟩
              by_cases hxeq : t' + 1 = px k
              · rw [ite_neg (by omega), ite_pos (by omega)]
                right; exact ⟨by rw [hxeq]; exact (hpx k).2.2.1, rfl⟩
              · rw [ite_pos (by have := (hpx k).1; omega)]
                left; exact ⟨hx_false k _ hk1 hlt hxeq, rfl⟩
            · rw [ite_neg hfirst, ite_neg hne_next]
              by_cases h1 : t' + 1 ≤ px k
              · rw [ite_pos h1]
                have hyf : y (t' + 1) = false := hy_false k _ hk1 hlt (by omega)
                simp only [limNBA, pairTracks]
                refine ⟨hut, hyf, ?_⟩
                by_cases hxeq : t' + 1 = px k
                · rw [ite_neg (by omega), ite_pos (by omega)]
                  right; exact ⟨by rw [hxeq]; exact (hpx k).2.2.1, rfl⟩
                · rw [ite_pos (by omega)]
                  left; exact ⟨hx_false k _ hk1 hlt hxeq, rfl⟩
              · have h1n : ¬ (t' + 2 ≤ px k) := by omega
                rw [ite_neg h1, ite_neg h1n]
                by_cases h2 : t' + 1 ≤ py k
                · rw [ite_pos h2]
                  have hxf : x (t' + 1) = false := hx_false k _ hk1 hlt (by omega)
                  simp only [limNBA, pairTracks]
                  refine ⟨hut, hxf, ?_⟩
                  by_cases hyeq : t' + 1 = py k
                  · rw [ite_neg (by omega)]
                    right; exact ⟨by rw [hyeq]; exact (hpy k).2.2.1, rfl⟩
                  · rw [ite_pos (by omega)]
                    left; exact ⟨hy_false k _ hk1 hlt hyeq, rfl⟩
                · have h2n : ¬ (t' + 2 ≤ py k) := by omega
                  rw [ite_neg h2, ite_neg h2n]
                  simp only [limNBA, pairTracks]
                  left
                  exact ⟨hut, hx_false k _ hk1 hlt (by omega), hy_false k _ hk1 hlt (by omega), trivial⟩
    · -- Büchi acceptance: visits `.postU1` at `t = b k + 1` for every `k ≥ K`.
      intro N
      let k := max K N
      have hge : N ≤ b k + 1 := by have := hb_ge k; omega
      refine ⟨b k + 1, hge, ?_⟩
      have h1 : b k < b k + 1 := by omega
      have h2 : b k + 1 ≤ b (k + 1) := by have := hb.2.1 k; omega
      rw [hρ_at k (b k + 1) h1 h2]
      dsimp only [stateAt]
      rw [ite_neg (by omega : ¬ (k < K)), ite_pos rfl]
      rfl

/-- **Theorem 2a**: `limNBA` defines a strictly irreflexive relation for every parameter `u`. -/
theorem limNBA_irrefl (u x : Nat → Bool) : ¬ limNBA.Accepts u (pairTracks x x) := by
  intro h
  rcases (limNBA_accepts_iff u x x).mp h with ⟨b, _, _, huniq, ⟨K, hord⟩⟩
  rcases (huniq K).1 with ⟨p, hp1, hp2, hpt, _⟩
  have hlt := hord K (Nat.le_refl K) p p ⟨hp1, hp2, hpt⟩ ⟨hp1, hp2, hpt⟩
  omega

/-- **Theorem 2b**: `limNBA` defines a transitive relation for every parameter `u`. -/
theorem limNBA_trans (u x y z : Nat → Bool) :
    limNBA.Accepts u (pairTracks x y) →
    limNBA.Accepts u (pairTracks y z) →
    limNBA.Accepts u (pairTracks x z) := by
  intro h1 h2
  rw [limNBA_accepts_iff] at h1 h2 ⊢
  rcases h1 with ⟨b1, hb1, hxy0, huniq1, ⟨K1, hord1⟩⟩
  rcases h2 with ⟨b2, hb2, hyz0, huniq2, ⟨K2, hord2⟩⟩
  have hbeq := blockStarts_unique hb1 hb2
  refine ⟨b1, hb1, fun t hut => ⟨(hxy0 t hut).1, (hyz0 t hut).2⟩, ?_, ⟨max K1 K2, ?_⟩⟩
  · intro k
    refine ⟨(huniq1 k).1, ?_⟩
    have hu2 := (huniq2 k).2
    rw [← hbeq k, ← hbeq (k + 1)] at hu2
    exact hu2
  · intro k hk px pz hpx hpz
    rcases (huniq1 k).2 with ⟨py, hpy1, hpy2, hpyt, _⟩
    have hlt1 : px < py := hord1 k (by omega) px py hpx ⟨hpy1, hpy2, hpyt⟩
    have hlt2 : py < pz := by
      have h1' : b2 k < py ∧ py < b2 (k + 1) ∧ y py = true := by
        rw [← hbeq k, ← hbeq (k + 1)]; exact ⟨hpy1, hpy2, hpyt⟩
      have h2' : b2 k < pz ∧ pz < b2 (k + 1) ∧ z pz = true := by
        rw [← hbeq k, ← hbeq (k + 1)]; exact hpz
      exact hord2 k (by omega) py pz h1' h2'
    omega

/-- The non-`ω`-regular target language `L_lim = {1 0^{n_1} 1 0^{n_2} ⋯ | lim_{k→∞} n_k = ∞}`. -/
def LimInfLang (u : Nat → Bool) : Prop :=
  ∃ b, BlockStarts u b ∧ ∀ B : Nat, ∃ K : Nat, ∀ k, K ≤ k → B < b (k + 1) - b k - 1

/-- **Theorem 3 (Exact Limit Characterization of `∃^ram` on `limNBA`)**:
    `u` satisfies `∃^ram x, y : limNBA.Accepts u (x, y)` iff `u ∈ L_lim`. -/
theorem existsRam_limNBA_iff (u : Nat → Bool) :
    ExistsRam (Nat → Bool) (fun x y => limNBA.Accepts u (pairTracks x y)) ↔ LimInfLang u := by
  constructor
  · rintro ⟨f, _, hclique⟩
    have h01 := (limNBA_accepts_iff u (f 0) (f 1)).mp (hclique 0 1 (by decide))
    rcases h01 with ⟨b, hb, _, _, _⟩
    refine ⟨b, hb, ?_⟩
    intro B
    -- For every pair `i < j ≤ B`, extract threshold `K_{i,j}`.
    have hKpair : ∀ i j, ∃ K, i < j → ∀ k, K ≤ k → ∀ px py,
        (b k < px ∧ px < b (k + 1) ∧ f i px = true) →
        (b k < py ∧ py < b (k + 1) ∧ f j py = true) → px < py := by
      intro i j
      by_cases hij : i < j
      · rcases (limNBA_accepts_iff u (f i) (f j)).mp (hclique i j hij) with ⟨b', hb', _, _, ⟨K, hord⟩⟩
        have hbeq := blockStarts_unique hb hb'
        refine ⟨K, fun _ k hk px py hpx hpy => ?_⟩
        rw [hbeq k, hbeq (k + 1)] at hpx hpy
        exact hord k hk px py hpx hpy
      · exact ⟨0, fun h => absurd h hij⟩
    let Kfn : Nat → Nat → Nat := fun i j => Classical.choose (hKpair i j)
    let Kmax := maxPair Kfn B
    refine ⟨Kmax, fun k hk => ?_⟩
    -- For every `i ≤ B`, extract `f i`'s unique `1` in block `k`.
    have hpos : ∀ i, i ≤ B → ∃ p, b k < p ∧ p < b (k + 1) ∧ f i p = true := by
      intro i _
      have hrel := (limNBA_accepts_iff u (f i) (f (i + 1))).mp (hclique i (i + 1) (by omega))
      rcases hrel with ⟨b', hb', _, huniq', _⟩
      have hbeq := blockStarts_unique hb hb'
      rcases (huniq' k).1 with ⟨p, hp1, hp2, hpt, _⟩
      rw [← hbeq k] at hp1
      rw [← hbeq (k + 1)] at hp2
      exact ⟨p, hp1, hp2, hpt⟩
    let pos : Nat → Nat := fun i => if hi : i ≤ B then Classical.choose (hpos i hi) else 0
    have hpos_spec : ∀ i, i ≤ B → b k < pos i ∧ pos i < b (k + 1) ∧ f i (pos i) = true := by
      intro i hi
      simp only [pos, dite_pos hi]
      exact Classical.choose_spec (hpos i hi)
    have hmono : ∀ i j, i < j → j ≤ B → pos i < pos j := by
      intro i j hij hj
      have hKle : Kfn i j ≤ Kmax := le_maxPair Kfn B i j hij hj
      exact Classical.choose_spec (hKpair i j) hij k (Nat.le_trans hKle hk)
        (pos i) (pos j) (hpos_spec i (by omega)) (hpos_spec j hj)
    -- `B + 1` strictly increasing integers inside `(b k, b (k + 1))` force `B < b (k + 1) - b k - 1`.
    have hlb : ∀ i, i ≤ B → b k + 1 + i ≤ pos i := by
      intro i
      induction i with
      | zero => intro h0; have := (hpos_spec 0 h0).1; omega
      | succ i ih =>
        intro hi
        have h1 := ih (by omega)
        have h2 := hmono i (i + 1) (by omega) hi
        omega
    have hB1 := hlb B (Nat.le_refl B)
    have hB2 := (hpos_spec B (Nat.le_refl B)).2.1
    omega
  · rintro ⟨b, hb, hlim⟩
    -- Build clique `f i` placing `1` at `b k + 1 + min i (n_k - 1)` in block `k`.
    let nLen (k : Nat) : Nat := b (k + 1) - b k - 1
    let posOf (i k : Nat) : Nat := b k + 1 + Nat.min i (nLen k - 1)
    let f : Nat → Nat → Bool := fun i t =>
      if ∃ k, t = posOf i k then true else false
    have hpos_in : ∀ i k, b k < posOf i k ∧ posOf i k < b (k + 1) := by
      intro i k
      have hstep := hb.2.1 k
      have hmin : Nat.min i (b (k + 1) - b k - 1 - 1) ≤ b (k + 1) - b k - 1 - 1 := Nat.min_le_right _ _
      dsimp only [posOf, nLen]
      omega
    have hpos_inj : ∀ i k1 k2, posOf i k1 = posOf i k2 → k1 = k2 := by
      intro i k1 k2 heq
      rcases Nat.lt_trichotomy k1 k2 with hlt | hsame | hgt
      · have h1 := (hpos_in i k1).2
        have h2 := (hpos_in i k2).1
        have hle : b (k1 + 1) ≤ b k2 := by
          by_cases h' : k1 + 1 = k2
          · rw [h']; exact Nat.le_refl _
          · exact Nat.le_of_lt (blockStarts_strictMono hb (k1 + 1) k2 (by omega))
        omega
      · exact hsame
      · have h1 := (hpos_in i k2).2
        have h2 := (hpos_in i k1).1
        have hle : b (k2 + 1) ≤ b k1 := by
          by_cases h' : k2 + 1 = k1
          · rw [h']; exact Nat.le_refl _
          · exact Nat.le_of_lt (blockStarts_strictMono hb (k2 + 1) k1 (by omega))
        omega
    have hf_true : ∀ i t, f i t = true ↔ ∃ k, t = posOf i k := by
      intro i t
      dsimp only [f]
      split
      · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
      · rename_i h; exact ⟨fun hc => Bool.noConfusion hc, fun hex => absurd hex h⟩
    have hf_clique : ∀ i j, i < j → limNBA.Accepts u (pairTracks (f i) (f j)) := by
      intro i j hij
      rw [limNBA_accepts_iff]
      rcases hlim j with ⟨K, hK⟩
      refine ⟨b, hb, ?_, ?_, ⟨K, ?_⟩⟩
      · intro t hut
        rcases (hb.2.2 t).mp hut with ⟨k0, rfl⟩
        have hne : ∀ m, f m (b k0) = false := by
          intro m
          cases hfm : f m (b k0)
          · rfl
          · rcases (hf_true m (b k0)).mp hfm with ⟨k, hk⟩
            have hin := hpos_in m k
            rcases Nat.lt_trichotomy k k0 with hlt | heq | hgt
            · have hle : b (k + 1) ≤ b k0 := by
                by_cases h' : k + 1 = k0
                · rw [h']; exact Nat.le_refl _
                · exact Nat.le_of_lt (blockStarts_strictMono hb (k + 1) k0 (by omega))
              omega
            · subst heq; omega
            · have := blockStarts_strictMono hb k0 k hgt; omega
        exact ⟨hne i, hne j⟩
      · intro k
        have huniq_m : ∀ m, HasUniqueIn (f m) (b k) (b (k + 1)) := by
          intro m
          refine ⟨posOf m k, (hpos_in m k).1, (hpos_in m k).2, (hf_true m _).mpr ⟨k, rfl⟩, ?_⟩
          intro q h1 h2 hqm
          rcases (hf_true m q).mp hqm with ⟨k', rfl⟩
          have hin := hpos_in m k'
          rcases Nat.lt_trichotomy k' k with hlt | heq | hgt
          · have hle : b (k' + 1) ≤ b k := by
              by_cases h' : k' + 1 = k
              · rw [h']; exact Nat.le_refl _
              · exact Nat.le_of_lt (blockStarts_strictMono hb (k' + 1) k (by omega))
            omega
          · subst heq; rfl
          · have hle : b (k + 1) ≤ b k' := by
              by_cases h' : k + 1 = k'
              · rw [h']; exact Nat.le_refl _
              · exact Nat.le_of_lt (blockStarts_strictMono hb (k + 1) k' (by omega))
            omega
        exact ⟨huniq_m i, huniq_m j⟩
      · intro k hk px py ⟨hpx1, hpx2, hpxt⟩ ⟨hpy1, hpy2, hpyt⟩
        have hpxeq : px = posOf i k := by
          rcases (hf_true i px).mp hpxt with ⟨k', rfl⟩
          have hin := hpos_in i k'
          rcases Nat.lt_trichotomy k' k with hlt | heq | hgt
          · have hle : b (k' + 1) ≤ b k := by
              by_cases h' : k' + 1 = k
              · rw [h']; exact Nat.le_refl _
              · exact Nat.le_of_lt (blockStarts_strictMono hb (k' + 1) k (by omega))
            omega
          · subst heq; rfl
          · have hle : b (k + 1) ≤ b k' := by
              by_cases h' : k + 1 = k'
              · rw [h']; exact Nat.le_refl _
              · exact Nat.le_of_lt (blockStarts_strictMono hb (k + 1) k' (by omega))
            omega
        have hpyeq : py = posOf j k := by
          rcases (hf_true j py).mp hpyt with ⟨k', rfl⟩
          have hin := hpos_in j k'
          rcases Nat.lt_trichotomy k' k with hlt | heq | hgt
          · have hle : b (k' + 1) ≤ b k := by
              by_cases h' : k' + 1 = k
              · rw [h']; exact Nat.le_refl _
              · exact Nat.le_of_lt (blockStarts_strictMono hb (k' + 1) k (by omega))
            omega
          · subst heq; rfl
          · have hle : b (k + 1) ≤ b k' := by
              by_cases h' : k + 1 = k'
              · rw [h']; exact Nat.le_refl _
              · exact Nat.le_of_lt (blockStarts_strictMono hb (k + 1) k' (by omega))
            omega
        rw [hpxeq, hpyeq]
        have hnk : j < nLen k := hK k hk
        dsimp only [posOf]
        have hmin_i : Nat.min i (nLen k - 1) = i := Nat.min_eq_left (by omega)
        have hmin_j : Nat.min j (nLen k - 1) = j := Nat.min_eq_left (by omega)
        rw [hmin_i, hmin_j]
        omega
    refine ⟨f, ?_, hf_clique⟩
    intro i j heq
    rcases Nat.lt_trichotomy i j with hlt | hsame | hgt
    · have hacc := hf_clique i j hlt
      rw [heq] at hacc
      exact absurd hacc (limNBA_irrefl u (f j))
    · exact hsame
    · have hacc := hf_clique j i hgt
      rw [heq] at hacc
      exact absurd hacc (limNBA_irrefl u (f j))

/-! ## 4. Non-`ω`-Regularity of `L_lim` (Solving Kuske STACS 2010 Open Question 2) -/

/-- Explicit witness word `u_grow = 1 0 1 00 1 000 1 0000 ⋯ ∈ L_lim`. -/
def growStart (k : Nat) : Nat := k * (k + 3) / 2

theorem growStart_step (k : Nat) : growStart (k + 1) = growStart k + (k + 2) := by
  dsimp only [growStart]
  have h2 : (k + 1) * (k + 4) = k * (k + 3) + 2 * (k + 2) := by
    calc (k + 1) * (k + 4)
        = k * (k + 4) + 1 * (k + 4) := Nat.add_mul k 1 (k + 4)
      _ = (k * (k + 3) + k) + (k + 4) := by rw [Nat.mul_succ, Nat.one_mul]
      _ = k * (k + 3) + 2 * (k + 2) := by omega
  have h3 : k + 1 + 3 = k + 4 := by omega
  rw [h3, h2, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

noncomputable def uGrow : Nat → Bool := fun t => if ∃ k, t = growStart k then true else false

theorem uGrow_in_LimInfLang : LimInfLang uGrow := by
  refine ⟨growStart, ⟨rfl, ?_, ?_⟩, ?_⟩
  · intro k; rw [growStart_step k]; omega
  · intro t; dsimp only [uGrow]; split
    · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
    · rename_i h; exact ⟨fun hc => Bool.noConfusion hc, fun hex => absurd hex h⟩
  · intro B
    refine ⟨B, fun k hk => ?_⟩
    rw [growStart_step k]; omega

/-- No ultimately periodic word can belong to `LimInfLang`. -/
theorem not_ultimatelyPeriodic_of_LimInfLang {v : Nat → Bool}
    (hlim : LimInfLang v) (hup : UltimatelyPeriodic v) : False := by
  rcases hlim with ⟨b, hb, hgrow⟩
  rcases hup with ⟨p0, P, hPpos, hper⟩
  rcases hgrow P with ⟨K, hK⟩
  let k := max K p0
  have hbk_ge : p0 ≤ b k := by
    have hmono : ∀ n, n ≤ b n := by
      intro n; induction n with
      | zero => omega
      | succ n ih => have := hb.2.1 n; omega
    have := hmono k; omega
  have hv1 : v (b k) = true := (hb.2.2 _).mpr ⟨k, rfl⟩
  have hv2 : v (b k + P) = true := by rw [hper (b k) hbk_ge]; exact hv1
  rcases (hb.2.2 (b k + P)).mp hv2 with ⟨j, hj⟩
  have hkj : k < j := by
    rcases Nat.lt_trichotomy k j with hlt | heq | hgt
    · exact hlt
    · subst heq; omega
    · have := blockStarts_strictMono hb j k hgt; omega
  have hle : b (k + 1) ≤ b j := by
    by_cases heq : k + 1 = j
    · rw [heq]; exact Nat.le_refl _
    · exact Nat.le_of_lt (blockStarts_strictMono hb (k + 1) j (by omega))
  have hbig : P < b (k + 1) - b k - 1 := hK k (Nat.le_max_left K p0)
  omega

/-- **Theorem 4 (Failure of `ω`-Regularity under `∃^ram`)**:
    No finite-state Büchi automaton recognizes `{u | ∃^ram x, y : limNBA.Accepts u (x, y)}`. -/
theorem not_omegaRegular_limInf {Q : Type} [FinType Q] (A : NBA Bool Unit Q 0) :
    ¬ (∀ u : Nat → Bool,
        A.Accepts u (fun i => absurd i.isLt (Nat.not_lt_zero _)) ↔
        ExistsRam (Nat → Bool) (fun x y => limNBA.Accepts u (pairTracks x y))) := by
  intro hrec
  have hacc : A.Accepts uGrow (fun i => absurd i.isLt (Nat.not_lt_zero _)) :=
    (hrec uGrow).mpr ((existsRam_limNBA_iff uGrow).mpr uGrow_in_LimInfLang)
  rcases nba_nonempty_ultimately_periodic A uGrow hacc with ⟨v, hup, hvacc⟩
  have hvlim : LimInfLang v := (existsRam_limNBA_iff v).mp ((hrec v).mp hvacc)
  exact not_ultimatelyPeriodic_of_LimInfLang hvlim hup

/-- Symmetric/undirected variant `limNeRel` (for Kuske STACS 2010 undirected graph anticliques):
    eventually `x` and `y` disagree in every block. -/
def limNeRel (u x y : Nat → Bool) : Prop :=
  ∃ b, BlockStarts u b ∧
    (∀ t, u t = true → x t = false ∧ y t = false) ∧
    (∀ k, HasUniqueIn x (b k) (b (k + 1)) ∧ HasUniqueIn y (b k) (b (k + 1))) ∧
    (∃ K, ∀ k, K ≤ k → ∀ px py,
      (b k < px ∧ px < b (k + 1) ∧ x px = true) →
      (b k < py ∧ py < b (k + 1) ∧ y py = true) →
      px ≠ py)

/-- **Theorem 4b (Undirected Graph Variant)**: `∃^ram_u x, y : limNeRel u x y ↔ LimInfLang u`. -/
theorem existsRamUndir_limNe_iff (u : Nat → Bool) :
    ExistsRamUndir (Nat → Bool) (limNeRel u) ↔ LimInfLang u := by
  constructor
  · rintro ⟨f, _, hclique⟩
    rcases hclique 0 1 (by decide) with ⟨b, hb, _, _, _⟩
    refine ⟨b, hb, ?_⟩
    intro B
    have hKpair : ∀ i j, ∃ K, i < j → ∀ k, K ≤ k → ∀ px py,
        (b k < px ∧ px < b (k + 1) ∧ f i px = true) →
        (b k < py ∧ py < b (k + 1) ∧ f j py = true) → px ≠ py := by
      intro i j
      by_cases hij : i < j
      · rcases hclique i j (Nat.ne_of_lt hij) with ⟨b', hb', _, _, ⟨K, hne⟩⟩
        have hbeq := blockStarts_unique hb hb'
        refine ⟨K, fun _ k hk px py hpx hpy => ?_⟩
        rw [hbeq k, hbeq (k + 1)] at hpx hpy
        exact hne k hk px py hpx hpy
      · exact ⟨0, fun h => absurd h hij⟩
    let Kfn : Nat → Nat → Nat := fun i j => Classical.choose (hKpair i j)
    let Kmax := maxPair Kfn B
    refine ⟨Kmax, fun k hk => ?_⟩
    have hpos : ∀ i, i ≤ B → ∃ p, b k < p ∧ p < b (k + 1) ∧ f i p = true := by
      intro i _
      rcases hclique i (i + 1) (by omega) with ⟨b', hb', _, huniq', _⟩
      have hbeq := blockStarts_unique hb hb'
      rcases (huniq' k).1 with ⟨p, hp1, hp2, hpt, _⟩
      rw [← hbeq k] at hp1
      rw [← hbeq (k + 1)] at hp2
      exact ⟨p, hp1, hp2, hpt⟩
    let pos : Nat → Nat := fun i => if hi : i ≤ B then Classical.choose (hpos i hi) else 0
    have hpos_spec : ∀ i, i ≤ B → b k < pos i ∧ pos i < b (k + 1) ∧ f i (pos i) = true := by
      intro i hi; simp only [pos, dite_pos hi]; exact Classical.choose_spec (hpos i hi)
    -- `B + 1` pairwise distinct values in `(b k, b (k + 1))` force `B < b (k + 1) - b k - 1`
    -- via pigeonhole on `Fin (b (k + 1) - b k - 1)`.
    apply Classical.byContradiction
    intro hle
    let N := b (k + 1) - b k - 1
    have hNB : N ≤ B := by omega
    let g : Fin (B + 1) → Fin N := fun i =>
      ⟨pos i.val - (b k + 1), by
        have hs := hpos_spec i.val (by omega)
        dsimp only [N]; omega⟩
    -- Pigeonhole: `N < B + 1`, so `g` cannot be injective.
    have hcoll : ∃ i j : Fin (B + 1), i.val < j.val ∧ g i = g j := by
      have hle_fin : ∀ (m n : Nat) (h : Fin m → Fin n), n < m →
          ∃ a b : Fin m, a.val < b.val ∧ h a = h b := by
        intro m
        induction m with
        | zero => intro n _ hlt; omega
        | succ m ih =>
          intro n h hlt
          by_cases hhit : ∃ a : Fin m, h ⟨a.val, by omega⟩ = h ⟨m, Nat.lt_succ_self m⟩
          · rcases hhit with ⟨a, ha⟩
            exact ⟨⟨a.val, by omega⟩, ⟨m, Nat.lt_succ_self m⟩, a.isLt, ha⟩
          · -- Map `Fin m` into `Fin (n - 1)` by skipping `h ⟨m, _⟩`.
            have hn : 0 < n := by
              have := (h ⟨m, Nat.lt_succ_self m⟩).isLt; omega
            let top := (h ⟨m, Nat.lt_succ_self m⟩).val
            let h' : Fin m → Fin (n - 1) := fun a =>
              let v := (h ⟨a.val, by omega⟩).val
              if hlt' : v < top then ⟨v, by have := (h ⟨m, Nat.lt_succ_self m⟩).isLt; omega⟩
              else ⟨v - 1, by
                have hne : v ≠ top := fun heq => hhit ⟨a, Fin.ext heq⟩
                have hv := (h ⟨a.val, by omega⟩).isLt
                omega⟩
            rcases ih (n - 1) h' (by omega) with ⟨a, b, hab, heq⟩
            refine ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, hab, Fin.ext ?_⟩
            have hval := congrArg Fin.val heq
            dsimp only [h'] at hval
            have hnea : (h ⟨a.val, by omega⟩).val ≠ top := fun h0 => hhit ⟨a, Fin.ext h0⟩
            have hneb : (h ⟨b.val, by omega⟩).val ≠ top := fun h0 => hhit ⟨b, Fin.ext h0⟩
            by_cases ha : (h ⟨a.val, by omega⟩).val < top <;>
            by_cases hb' : (h ⟨b.val, by omega⟩).val < top
            · rw [dite_pos ha, dite_pos hb'] at hval; exact hval
            · rw [dite_pos ha, dite_neg hb'] at hval; dsimp only at hval; omega
            · rw [dite_neg ha, dite_pos hb'] at hval; dsimp only at hval; omega
            · rw [dite_neg ha, dite_neg hb'] at hval; dsimp only at hval; omega
      exact hle_fin (B + 1) N g (by omega)
    rcases hcoll with ⟨i, j, hij, hge⟩
    have hval := congrArg Fin.val hge
    dsimp only [g] at hval
    have hsi := hpos_spec i.val (by omega)
    have hsj := hpos_spec j.val (by omega)
    have hposeq : pos i.val = pos j.val := by omega
    have hKle : Kfn i.val j.val ≤ Kmax := le_maxPair Kfn B i.val j.val hij (by omega)
    exact Classical.choose_spec (hKpair i.val j.val) hij k (Nat.le_trans hKle hk)
      (pos i.val) (pos j.val) hsi hsj hposeq
  · intro hlim
    rcases (existsRam_limNBA_iff u).mpr hlim with ⟨f, hinj, hclique⟩
    refine ⟨f, hinj, fun i j hne => ?_⟩
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · rcases (limNBA_accepts_iff u (f i) (f j)).mp (hclique i j hlt) with ⟨b, hb, h0, hu, ⟨K, hord⟩⟩
      exact ⟨b, hb, h0, hu, ⟨K, fun k hk px py hpx hpy => Nat.ne_of_lt (hord k hk px py hpx hpy)⟩⟩
    · exact absurd heq hne
    · rcases (limNBA_accepts_iff u (f j) (f i)).mp (hclique j i hgt) with ⟨b, hb, h0, hu, ⟨K, hord⟩⟩
      exact ⟨b, hb, fun t ht => ⟨(h0 t ht).2, (h0 t ht).1⟩, fun k => ⟨(hu k).2, (hu k).1⟩,
        ⟨K, fun k hk px py hpx hpy => Nat.ne_of_gt (hord k hk py px hpy hpx)⟩⟩

/-! ## 5. Unbounding Bridge Theorem (`Σ_1[∃, ∃^ram]` Captures `sup_k |A ∩ [m_k, m_{k+1})| = ∞`) -/

/-- `SelStarts M m` states that `m : Nat → Nat` strictly enumerates all `true` positions of `M`. -/
def SelStarts (M : Nat → Bool) (m : Nat → Nat) : Prop :=
  (∀ k, m k < m (k + 1)) ∧ (∀ t, M t = true ↔ ∃ k, t = m k)

theorem selStarts_strictMono {M : Nat → Bool} {m : Nat → Nat} (hm : SelStarts M m) :
    ∀ i j, i < j → m i < m j := by
  intro i j hij
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases heq : i = j
    · subst heq; exact hm.1 i
    · exact Nat.lt_trans (ih (by omega)) (hm.1 j)

theorem selStarts_mono {M : Nat → Bool} {m : Nat → Nat} (hm : SelStarts M m) :
    ∀ i j, i ≤ j → m i ≤ m j := by
  intro i j hij
  by_cases heq : i = j
  · subst heq; exact Nat.le_refl _
  · exact Nat.le_of_lt (selStarts_strictMono hm i j (by omega))

/-- Unique `true` position of `x` in the half-open interval `[lo, hi)`, required to lie in `A`. -/
def HasUniqueInA (A x : Nat → Bool) (lo hi : Nat) : Prop :=
  ∃ p, lo ≤ p ∧ p < hi ∧ A p = true ∧ x p = true ∧
    ∀ q, lo ≤ q → q < hi → x q = true → q = p

/-- Semantic relation for the unbounding bridge: `S ⊆ M` selects infinitely many intervals
    `[m k, m (k + 1))`; on each selected interval, `x` and `y` each pick a unique position
    inside `A ∩ [m k, m (k + 1))` (and are `false` outside selected intervals); eventually
    on all selected intervals `x`'s chosen position strictly precedes `y`'s. -/
def selLimRel (M A S x y : Nat → Bool) : Prop :=
  ∃ m, SelStarts M m ∧
    (∀ t, S t = true → M t = true) ∧
    (∀ t, ∃ k, t ≤ k ∧ S (m k) = true) ∧
    (∀ p, p < m 0 → x p = false ∧ y p = false) ∧
    (∀ k, if S (m k) = true then
            HasUniqueInA A x (m k) (m (k + 1)) ∧ HasUniqueInA A y (m k) (m (k + 1))
          else
            ∀ p, m k ≤ p → p < m (k + 1) → x p = false ∧ y p = false) ∧
    (∃ K, ∀ k, K ≤ k → S (m k) = true → ∀ px py,
      (m k ≤ px ∧ px < m (k + 1) ∧ x px = true) →
      (m k ≤ py ∧ py < m (k + 1) ∧ y py = true) → px < py)

/-- States of the 12-state synchronous NBA `selLimNBA` recognizing `selLimRel`.
    - `init`: before first `M = true` (reads `M = 0, S = 0, x = 0, y = 0`)
    - `preSkip` / `pre00` / `pre10` / `pre01` / `pre11`: pre-threshold phase
    - `postSkip` / `post00` / `post10` / `post11` / `post00Acc` / `post10Acc`: post-threshold phase
      (`post00Acc`, `post10Acc` accept right when a selected post-threshold interval starts). -/
inductive SelLimState where
  | init
  | preSkip | pre00 | pre10 | pre01 | pre11
  | postSkip | post00 | post10 | post11 | post00Acc | post10Acc
  deriving DecidableEq

/-- Helper: valid starting transition of a new interval at step `t` in `pre` or `post` mode. -/
def selStartNext (isPost : Bool) (a s x y : Bool) (q' : SelLimState) : Prop :=
  if s = false then
    x = false ∧ y = false ∧ q' = (if isPost then .postSkip else .preSkip)
  else
    if isPost = false then
      (x = false ∧ y = false ∧ q' = .pre00) ∨
      (a = true ∧ x = true  ∧ y = false ∧ q' = .pre10) ∨
      (a = true ∧ x = false ∧ y = true  ∧ q' = .pre01) ∨
      (a = true ∧ x = true  ∧ y = true  ∧ q' = .pre11)
    else
      y = false ∧
      ((x = false ∧ q' = .post00Acc) ∨ (a = true ∧ x = true ∧ q' = .post10Acc))

/-- Explicit 12-state synchronous NBA recognizing `selLimRel M A S x y`. -/
def selLimNBA : NBA (Bool × Bool × Bool) Bool SelLimState 2 where
  init q := q = .init
  acc  q := q = .post00Acc ∨ q = .post10Acc
  step q mas ys q' :=
    let m := mas.1
    let a := mas.2.1
    let s := mas.2.2
    let x := ys ⟨0, by decide⟩
    let y := ys ⟨1, by decide⟩
    match q with
    | .init =>
      (m = false ∧ s = false ∧ x = false ∧ y = false ∧ q' = .init) ∨
      (m = true ∧ (selStartNext false a s x y q' ∨ selStartNext true a s x y q'))
    | .preSkip =>
      (m = false ∧ s = false ∧ x = false ∧ y = false ∧ q' = .preSkip) ∨
      (m = true ∧ (selStartNext false a s x y q' ∨ selStartNext true a s x y q'))
    | .pre00 =>
      m = false ∧ s = false ∧
      ((x = false ∧ y = false ∧ q' = .pre00) ∨
       (a = true ∧ x = true  ∧ y = false ∧ q' = .pre10) ∨
       (a = true ∧ x = false ∧ y = true  ∧ q' = .pre01) ∨
       (a = true ∧ x = true  ∧ y = true  ∧ q' = .pre11))
    | .pre10 =>
      m = false ∧ s = false ∧ x = false ∧
      ((y = false ∧ q' = .pre10) ∨ (a = true ∧ y = true ∧ q' = .pre11))
    | .pre01 =>
      m = false ∧ s = false ∧ y = false ∧
      ((x = false ∧ q' = .pre01) ∨ (a = true ∧ x = true ∧ q' = .pre11))
    | .pre11 =>
      (m = false ∧ s = false ∧ x = false ∧ y = false ∧ q' = .pre11) ∨
      (m = true ∧ (selStartNext false a s x y q' ∨ selStartNext true a s x y q'))
    | .postSkip =>
      (m = false ∧ s = false ∧ x = false ∧ y = false ∧ q' = .postSkip) ∨
      (m = true ∧ selStartNext true a s x y q')
    | .post00 | .post00Acc =>
      m = false ∧ s = false ∧ y = false ∧
      ((x = false ∧ q' = .post00) ∨ (a = true ∧ x = true ∧ q' = .post10))
    | .post10 | .post10Acc =>
      m = false ∧ s = false ∧ x = false ∧
      ((y = false ∧ q' = .post10) ∨ (a = true ∧ y = true ∧ q' = .post11))
    | .post11 =>
      (m = false ∧ s = false ∧ x = false ∧ y = false ∧ q' = .post11) ∨
      (m = true ∧ selStartNext true a s x y q')

/-- `selLimRel` is strictly irreflexive for every `(M, A, S)`. -/
theorem selLimRel_irrefl (M A S x : Nat → Bool) : ¬ selLimRel M A S x x := by
  rintro ⟨m, _, _, hSinf, _, hblk, ⟨K, hord⟩⟩
  rcases hSinf K with ⟨k, hk, hSk⟩
  have hbk := hblk k
  rw [ite_pos hSk] at hbk
  rcases hbk.1 with ⟨p, hp1, hp2, _, hpt, _⟩
  have hlt := hord k hk hSk p p ⟨hp1, hp2, hpt⟩ ⟨hp1, hp2, hpt⟩
  omega

/-- `selLimRel` is transitive for every `(M, A, S)`. -/
theorem selLimRel_trans (M A S x y z : Nat → Bool) :
    selLimRel M A S x y → selLimRel M A S y z → selLimRel M A S x z := by
  rintro ⟨m1, hm1, hSM, hSinf, hpre1, hblk1, ⟨K1, hord1⟩⟩
        ⟨m2, hm2, _, _, hpre2, hblk2, ⟨K2, hord2⟩⟩
  -- `m1 = m2` by uniqueness of strictly increasing enumeration of `M`.
  have hmeq : ∀ k, m1 k = m2 k := by
    intro k
    induction k with
    | zero =>
      have h1 : ∃ j, m1 0 = m2 j := (hm2.2 _).mp ((hm1.2 _).mpr ⟨0, rfl⟩)
      have h2 : ∃ j, m2 0 = m1 j := (hm1.2 _).mp ((hm2.2 _).mpr ⟨0, rfl⟩)
      rcases h1 with ⟨j1, hj1⟩; rcases h2 with ⟨j2, hj2⟩
      have hle1 : m2 0 ≤ m1 0 := by
        rw [hj1]; cases j1 with
        | zero => exact Nat.le_refl _
        | succ j' => exact Nat.le_of_lt (selStarts_strictMono hm2 0 (j' + 1) (Nat.zero_lt_succ _))
      have hle2 : m1 0 ≤ m2 0 := by
        rw [hj2]; cases j2 with
        | zero => exact Nat.le_refl _
        | succ j' => exact Nat.le_of_lt (selStarts_strictMono hm1 0 (j' + 1) (Nat.zero_lt_succ _))
      omega
    | succ k ih =>
      have h1 : ∃ j, m1 (k + 1) = m2 j := (hm2.2 _).mp ((hm1.2 _).mpr ⟨k + 1, rfl⟩)
      have h2 : ∃ j, m2 (k + 1) = m1 j := (hm1.2 _).mp ((hm2.2 _).mpr ⟨k + 1, rfl⟩)
      rcases h1 with ⟨j1, hj1⟩; rcases h2 with ⟨j2, hj2⟩
      have hgt1 := hm1.1 k; have hgt2 := hm2.1 k
      have hj1ge : k + 1 ≤ j1 := by
        apply Classical.byContradiction; intro hlt
        have hle : m2 j1 ≤ m2 k := by
          by_cases h' : j1 = k
          · rw [h']; exact Nat.le_refl _
          · exact Nat.le_of_lt (selStarts_strictMono hm2 j1 k (by omega))
        omega
      have hj2ge : k + 1 ≤ j2 := by
        apply Classical.byContradiction; intro hlt
        have hle : m1 j2 ≤ m1 k := by
          by_cases h' : j2 = k
          · rw [h']; exact Nat.le_refl _
          · exact Nat.le_of_lt (selStarts_strictMono hm1 j2 k (by omega))
        omega
      have hle1 : m2 (k + 1) ≤ m1 (k + 1) := by
        rw [hj1]; by_cases h' : k + 1 = j1
        · rw [h']; exact Nat.le_refl _
        · exact Nat.le_of_lt (selStarts_strictMono hm2 (k + 1) j1 (by omega))
      have hle2 : m1 (k + 1) ≤ m2 (k + 1) := by
        rw [hj2]; by_cases h' : k + 1 = j2
        · rw [h']; exact Nat.le_refl _
        · exact Nat.le_of_lt (selStarts_strictMono hm1 (k + 1) j2 (by omega))
      omega
  refine ⟨m1, hm1, hSM, hSinf, fun p hp => ⟨(hpre1 p hp).1, (hpre2 p (by rw [← hmeq 0]; exact hp)).2⟩,
          ?_, ⟨max K1 K2, ?_⟩⟩
  · intro k
    have hb1 := hblk1 k; have hb2 := hblk2 k
    rw [← hmeq k, ← hmeq (k + 1)] at hb2
    by_cases hSk : S (m1 k) = true
    · rw [ite_pos hSk] at hb1 hb2 ⊢; exact ⟨hb1.1, hb2.2⟩
    · rw [ite_neg hSk] at hb1 hb2 ⊢; exact fun p h1 h2 => ⟨(hb1 p h1 h2).1, (hb2 p h1 h2).2⟩
  · intro k hk hSk px pz hpx hpz
    have hb1 := hblk1 k; rw [ite_pos hSk] at hb1
    rcases hb1.2 with ⟨py, hpy1, hpy2, _, hpyt, _⟩
    have hlt1 := hord1 k (by omega) hSk px py hpx ⟨hpy1, hpy2, hpyt⟩
    have hlt2 : py < pz := by
      have hSk2 : S (m2 k) = true := by rw [← hmeq k]; exact hSk
      have h1' : m2 k ≤ py ∧ py < m2 (k + 1) ∧ y py = true := by
        rw [← hmeq k, ← hmeq (k + 1)]; exact ⟨hpy1, hpy2, hpyt⟩
      have h2' : m2 k ≤ pz ∧ pz < m2 (k + 1) ∧ z pz = true := by
        rw [← hmeq k, ← hmeq (k + 1)]; exact hpz
      exact hord2 k (by omega) hSk2 py pz h1' h2'
    omega

/-- **Theorem 5a**: The explicit 12-state synchronous NBA `selLimNBA` recognizes `selLimRel` exactly. -/
theorem selLimNBA_accepts_iff (M A S x y : Nat → Bool) :
    selLimNBA.Accepts (fun t => (M t, A t, S t)) (pairTracks x y) ↔ selLimRel M A S x y := by
  let mas : Nat → Bool × Bool × Bool := fun t => (M t, A t, S t)
  -- Helper: any step of `selLimNBA` enforces `S t = true → M t = true`, and accepting states imply `M t = true ∧ S t = true`.
  have hstep_SM : ∀ q t q', selLimNBA.step q (mas t) (pairTracks x y · t) q' →
      (S t = true → M t = true) ∧
      ((q' = .post00Acc ∨ q' = .post10Acc) → M t = true ∧ S t = true) := by
    intro q t q' hst
    dsimp only [selLimNBA, mas, pairTracks] at hst
    have hstart_fact : ∀ b, selStartNext b (A t) (S t) (x t) (y t) q' →
        (q' = .post00Acc ∨ q' = .post10Acc) → S t = true := by
      intro b hsn hq'
      dsimp only [selStartNext] at hsn
      by_cases hS : S t = false
      · rw [ite_pos hS] at hsn
        cases b <;> simp at hsn <;> rcases hq' with h | h <;> rw [hsn.2.2] at h <;> exact SelLimState.noConfusion h
      · cases hSv : S t
        · exact absurd hSv hS
        · rfl
    cases q <;> simp only at hst
    · rcases hst with ⟨_, hsf, _, _, hq'⟩ | ⟨hmt, hsn | hsn⟩
      · exact ⟨fun hst' => by rw [hsf] at hst'; exact Bool.noConfusion hst',
               fun h => by rcases h with h | h <;> rw [hq'] at h <;> exact SelLimState.noConfusion h⟩
      · exact ⟨fun _ => hmt, fun h => ⟨hmt, hstart_fact false hsn h⟩⟩
      · exact ⟨fun _ => hmt, fun h => ⟨hmt, hstart_fact true hsn h⟩⟩
    · rcases hst with ⟨_, hsf, _, _, hq'⟩ | ⟨hmt, hsn | hsn⟩
      · exact ⟨fun hst' => by rw [hsf] at hst'; exact Bool.noConfusion hst',
               fun h => by rcases h with h | h <;> rw [hq'] at h <;> exact SelLimState.noConfusion h⟩
      · exact ⟨fun _ => hmt, fun h => ⟨hmt, hstart_fact false hsn h⟩⟩
      · exact ⟨fun _ => hmt, fun h => ⟨hmt, hstart_fact true hsn h⟩⟩
    · rcases hst with ⟨_, hsf, hbr⟩
      refine ⟨fun hst' => by rw [hsf] at hst'; exact Bool.noConfusion hst', fun h => ?_⟩
      rcases hbr with ⟨_, _, hq'⟩ | ⟨_, _, _, hq'⟩ | ⟨_, _, _, hq'⟩ | ⟨_, _, _, hq'⟩ <;>
        (rcases h with h | h <;> rw [hq'] at h <;> exact SelLimState.noConfusion h)
    · rcases hst with ⟨_, hsf, _, hbr⟩
      refine ⟨fun hst' => by rw [hsf] at hst'; exact Bool.noConfusion hst', fun h => ?_⟩
      rcases hbr with ⟨_, hq'⟩ | ⟨_, _, hq'⟩ <;>
        (rcases h with h | h <;> rw [hq'] at h <;> exact SelLimState.noConfusion h)
    · rcases hst with ⟨_, hsf, _, hbr⟩
      refine ⟨fun hst' => by rw [hsf] at hst'; exact Bool.noConfusion hst', fun h => ?_⟩
      rcases hbr with ⟨_, hq'⟩ | ⟨_, _, hq'⟩ <;>
        (rcases h with h | h <;> rw [hq'] at h <;> exact SelLimState.noConfusion h)
    · rcases hst with ⟨_, hsf, _, _, hq'⟩ | ⟨hmt, hsn | hsn⟩
      · exact ⟨fun hst' => by rw [hsf] at hst'; exact Bool.noConfusion hst',
               fun h => by rcases h with h | h <;> rw [hq'] at h <;> exact SelLimState.noConfusion h⟩
      · exact ⟨fun _ => hmt, fun h => ⟨hmt, hstart_fact false hsn h⟩⟩
      · exact ⟨fun _ => hmt, fun h => ⟨hmt, hstart_fact true hsn h⟩⟩
    · rcases hst with ⟨_, hsf, _, _, hq'⟩ | ⟨hmt, hsn⟩
      · exact ⟨fun hst' => by rw [hsf] at hst'; exact Bool.noConfusion hst',
               fun h => by rcases h with h | h <;> rw [hq'] at h <;> exact SelLimState.noConfusion h⟩
      · exact ⟨fun _ => hmt, fun h => ⟨hmt, hstart_fact true hsn h⟩⟩
    · rcases hst with ⟨_, hsf, _, hbr⟩
      refine ⟨fun hst' => by rw [hsf] at hst'; exact Bool.noConfusion hst', fun h => ?_⟩
      rcases hbr with ⟨_, hq'⟩ | ⟨_, _, hq'⟩ <;>
        (rcases h with h | h <;> rw [hq'] at h <;> exact SelLimState.noConfusion h)
    · rcases hst with ⟨_, hsf, _, hbr⟩
      refine ⟨fun hst' => by rw [hsf] at hst'; exact Bool.noConfusion hst', fun h => ?_⟩
      rcases hbr with ⟨_, hq'⟩ | ⟨_, _, hq'⟩ <;>
        (rcases h with h | h <;> rw [hq'] at h <;> exact SelLimState.noConfusion h)
    · rcases hst with ⟨_, hsf, _, _, hq'⟩ | ⟨hmt, hsn⟩
      · exact ⟨fun hst' => by rw [hsf] at hst'; exact Bool.noConfusion hst',
               fun h => by rcases h with h | h <;> rw [hq'] at h <;> exact SelLimState.noConfusion h⟩
      · exact ⟨fun _ => hmt, fun h => ⟨hmt, hstart_fact true hsn h⟩⟩
    · rcases hst with ⟨_, hsf, _, hbr⟩
      refine ⟨fun hst' => by rw [hsf] at hst'; exact Bool.noConfusion hst', fun h => ?_⟩
      rcases hbr with ⟨_, hq'⟩ | ⟨_, _, hq'⟩ <;>
        (rcases h with h | h <;> rw [hq'] at h <;> exact SelLimState.noConfusion h)
    · rcases hst with ⟨_, hsf, _, hbr⟩
      refine ⟨fun hst' => by rw [hsf] at hst'; exact Bool.noConfusion hst', fun h => ?_⟩
      rcases hbr with ⟨_, hq'⟩ | ⟨_, _, hq'⟩ <;>
        (rcases h with h | h <;> rw [hq'] at h <;> exact SelLimState.noConfusion h)
  -- Helper: extract strictly increasing `SelStarts M m` from any infinite `M`.
  have hexSelStarts : (∀ t, ∃ t', t < t' ∧ M t' = true) → ∃ m, SelStarts M m := by
    intro hMinf
    have hleast : ∀ a, ∃ c, a ≤ c ∧ M c = true ∧ ∀ d, a ≤ d → d < c → M d = false := by
      intro a
      rcases hMinf a with ⟨c0, hc0, hM0⟩
      have haux : ∀ n c, c - a ≤ n → a ≤ c → M c = true →
          ∃ c', a ≤ c' ∧ M c' = true ∧ ∀ d, a ≤ d → d < c' → M d = false := by
        intro n; induction n with
        | zero => intro c hle hge hMc; exact ⟨c, hge, hMc, fun d h1 h2 => by omega⟩
        | succ n ih =>
          intro c hle hge hMc
          by_cases hall : ∀ d, a ≤ d → d < c → M d = false
          · exact ⟨c, hge, hMc, hall⟩
          · have hex : ∃ d, a ≤ d ∧ d < c ∧ M d = true := by
              apply Classical.byContradiction; intro h
              apply hall; intro d h1 h2
              cases hMd : M d
              · rfl
              · exact absurd ⟨d, h1, h2, hMd⟩ h
            rcases hex with ⟨d, h1, h2, hMd⟩
            exact ih d (by omega) h1 hMd
      exact haux (c0 - a) c0 (Nat.le_refl _) (by omega) hM0
    let m0 : Nat := Classical.choose (hleast 0)
    let m : Nat → Nat := fun k => Nat.rec (motive := fun _ => Nat) m0 (fun _ prev => Classical.choose (hleast (prev + 1))) k
    have hm_true : ∀ k, M (m k) = true := by
      intro k; cases k with
      | zero => exact (Classical.choose_spec (hleast 0)).2.1
      | succ k => exact (Classical.choose_spec (hleast (m k + 1))).2.1
    have hm_step : ∀ k, m k < m (k + 1) := by
      intro k
      change m k < Classical.choose (hleast (m k + 1))
      have := (Classical.choose_spec (hleast (m k + 1))).1
      omega
    have hm_gap0 : ∀ d, d < m 0 → M d = false := fun d hd =>
      (Classical.choose_spec (hleast 0)).2.2 d (Nat.zero_le d) hd
    have hm_gap : ∀ k d, m k < d → d < m (k + 1) → M d = false := fun k d h1 h2 =>
      (Classical.choose_spec (hleast (m k + 1))).2.2 d (by omega) h2
    have hm_mono : ∀ k, k ≤ m k := by
      intro k; induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => have := hm_step k; omega
    refine ⟨m, hm_step, ?_⟩
    intro t; constructor
    · intro hMt
      rcases Nat.lt_or_ge t (m 0) with hlt0 | hge0
      · rw [hm_gap0 t hlt0] at hMt; exact Bool.noConfusion hMt
      · have hex : ∃ k, m k ≤ t ∧ t < m (k + 1) := by
          have hbound : t < m (t + 1) := by have := hm_mono (t + 1); omega
          have haux : ∀ n, t < m n → ∃ k, m k ≤ t ∧ t < m (k + 1) := by
            intro n; induction n with
            | zero => omega
            | succ n ih =>
              intro hn
              rcases Nat.lt_or_ge t (m n) with hgt | hle
              · exact ih hgt
              · exact ⟨n, hle, hn⟩
          exact haux (t + 1) hbound
        rcases hex with ⟨k, h1, h2⟩
        rcases Nat.eq_or_lt_of_le h1 with heq | hlt
        · exact ⟨k, heq.symm⟩
        · rw [hm_gap k t hlt h2] at hMt; exact Bool.noConfusion hMt
    · rintro ⟨k, rfl⟩; exact hm_true k
  -- Helper: track one interval `[lo, hi)` of `selLimNBA` where `M lo = true`, `M hi = true`,
  -- and `M d = false` for `lo < d < hi`, given `selStartNext isPost ... (ρ (lo + 1))`.
  have hinterval : ∀ (ρ : Nat → SelLimState),
      (∀ t, selLimNBA.step (ρ t) (mas t) (pairTracks x y · t) (ρ (t + 1))) →
      ∀ (isPost : Bool) (lo hi : Nat), lo < hi →
        selStartNext isPost (A lo) (S lo) (x lo) (y lo) (ρ (lo + 1)) →
        (∀ d, lo < d → d < hi → M d = false) → M hi = true →
        (if S lo = true then
          HasUniqueInA A x lo hi ∧ HasUniqueInA A y lo hi ∧
          (isPost = true → ∀ px py, (lo ≤ px ∧ px < hi ∧ x px = true) →
            (lo ≤ py ∧ py < hi ∧ y py = true) → px < py)
         else
          ∀ p, lo ≤ p → p < hi → x p = false ∧ y p = false) ∧
        (if isPost = false then
          selStartNext false (A hi) (S hi) (x hi) (y hi) (ρ (hi + 1)) ∨
          selStartNext true  (A hi) (S hi) (x hi) (y hi) (ρ (hi + 1))
         else
          selStartNext true (A hi) (S hi) (x hi) (y hi) (ρ (hi + 1))) := by
    intro ρ hstep isPost lo hi hlohi hstart hMzero hMhi
    by_cases hS : S lo = false
    · have hSnot : ¬ (S lo = true) := by rw [hS]; decide
      rw [ite_neg hSnot]
      dsimp only [selStartNext] at hstart
      rw [ite_pos hS] at hstart
      rcases hstart with ⟨hxlo, hylo, hq1⟩
      have hskip : ∀ d, lo + 1 ≤ d → d ≤ hi →
          ρ d = (if isPost then .postSkip else .preSkip) ∧
          ∀ p, lo ≤ p → p < d → x p = false ∧ y p = false := by
        intro d hge hle
        induction d with
        | zero => omega
        | succ d ih =>
          by_cases hb : d + 1 = lo + 1
          · rw [hb]
            refine ⟨hq1, fun p h1 h2 => ?_⟩
            have hpl : p = lo := by omega
            rw [hpl]; exact ⟨hxlo, hylo⟩
          · rcases ih (by omega) (by omega) with ⟨hqd, hall⟩
            have hMd : M d = false := hMzero d (by omega) (by omega)
            have hst := hstep d
            dsimp only [selLimNBA, mas, pairTracks] at hst
            cases isPost <;> simp only [Bool.false_eq_true, ↓reduceIte] at hqd ⊢ <;> rw [hqd] at hst
            · rcases hst with ⟨_, _, hxd, hyd, hq'⟩ | ⟨hMt, _⟩
              · refine ⟨hq', fun p h1 h2 => ?_⟩
                by_cases hp : p = d
                · subst hp; exact ⟨hxd, hyd⟩
                · exact hall p h1 (by omega)
              · rw [hMd] at hMt; exact Bool.noConfusion hMt
            · rcases hst with ⟨_, _, hxd, hyd, hq'⟩ | ⟨hMt, _⟩
              · refine ⟨hq', fun p h1 h2 => ?_⟩
                by_cases hp : p = d
                · subst hp; exact ⟨hxd, hyd⟩
                · exact hall p h1 (by omega)
              · rw [hMd] at hMt; exact Bool.noConfusion hMt
      rcases hskip hi (by omega) (Nat.le_refl hi) with ⟨hqhi, hall⟩
      refine ⟨hall, ?_⟩
      have hst := hstep hi
      dsimp only [selLimNBA, mas, pairTracks] at hst
      cases isPost <;> simp only [Bool.false_eq_true, ↓reduceIte] at hqhi ⊢ <;> rw [hqhi] at hst
      · rcases hst with ⟨hMf, _⟩ | ⟨_, hres⟩
        · rw [hMhi] at hMf; exact Bool.noConfusion hMf
        · exact hres
      · rcases hst with ⟨hMf, _⟩ | ⟨_, hres⟩
        · rw [hMhi] at hMf; exact Bool.noConfusion hMf
        · exact hres
    · have hSt : S lo = true := by cases h : S lo; exact absurd h hS; rfl
      rw [ite_pos hSt]
      dsimp only [selStartNext] at hstart
      rw [ite_neg hS] at hstart
      cases isPost
      · -- Pre-phase selected interval
        simp only [↓reduceIte] at hstart ⊢
        have hinv : ∀ d, lo + 1 ≤ d → d ≤ hi →
            (ρ d = .pre00 ∧ (∀ p, lo ≤ p → p < d → x p = false ∧ y p = false)) ∨
            (ρ d = .pre10 ∧ HasUniqueInA A x lo d ∧ (∀ p, lo ≤ p → p < d → y p = false)) ∨
            (ρ d = .pre01 ∧ (∀ p, lo ≤ p → p < d → x p = false) ∧ HasUniqueInA A y lo d) ∨
            (ρ d = .pre11 ∧ HasUniqueInA A x lo d ∧ HasUniqueInA A y lo d) := by
          intro d hge hle
          induction d with
          | zero => omega
          | succ d ih =>
            by_cases hb : d + 1 = lo + 1
            · rw [hb]
              rcases hstart with ⟨h1, h2, hq⟩ | ⟨ha, h1, h2, hq⟩ | ⟨ha, h1, h2, hq⟩ | ⟨ha, h1, h2, hq⟩
              · left; refine ⟨hq, fun p hp1 hp2 => ?_⟩
                have hpl : p = lo := by omega
                rw [hpl]; exact ⟨h1, h2⟩
              · right; left
                refine ⟨hq, ⟨lo, Nat.le_refl _, by omega, ha, h1, fun q hq1 hq2 _ => by omega⟩, fun p hp1 hp2 => ?_⟩
                have hpl : p = lo := by omega
                rw [hpl]; exact h2
              · right; right; left
                refine ⟨hq, fun p hp1 hp2 => ?_, ⟨lo, Nat.le_refl _, by omega, ha, h2, fun q hq1 hq2 _ => by omega⟩⟩
                have hpl : p = lo := by omega
                rw [hpl]; exact h1
              · right; right; right
                exact ⟨hq, ⟨lo, Nat.le_refl _, by omega, ha, h1, fun q hq1 hq2 _ => by omega⟩,
                  ⟨lo, Nat.le_refl _, by omega, ha, h2, fun q hq1 hq2 _ => by omega⟩⟩
            · have hPrev := ih (by omega) (by omega)
              have hMd : M d = false := hMzero d (by omega) (by omega)
              have hst := hstep d
              dsimp only [selLimNBA, mas, pairTracks] at hst
              rcases hPrev with ⟨hq, hall⟩ | ⟨hq, hx, hy⟩ | ⟨hq, hx, hy⟩ | ⟨hq, hx, hy⟩
              · rw [hq] at hst
                rcases hst.2.2 with ⟨hxd, hyd, hq'⟩ | ⟨had, hxd, hyd, hq'⟩ | ⟨had, hxd, hyd, hq'⟩ | ⟨had, hxd, hyd, hq'⟩
                · left; exact ⟨hq', fun p h1 h2 => by by_cases hp : p = d; subst hp; exact ⟨hxd, hyd⟩; exact hall p h1 (by omega)⟩
                · right; left; refine ⟨hq', ⟨d, by omega, by omega, had, hxd, fun q h1 h2 hxq => ?_⟩, fun p h1 h2 => ?_⟩
                  · by_cases hqd : q = d; exact hqd; have := (hall q h1 (by omega)).1; rw [this] at hxq; exact Bool.noConfusion hxq
                  · by_cases hp : p = d; subst hp; exact hyd; exact (hall p h1 (by omega)).2
                · right; right; left; refine ⟨hq', fun p h1 h2 => ?_, ⟨d, by omega, by omega, had, hyd, fun q h1 h2 hyq => ?_⟩⟩
                  · by_cases hp : p = d; subst hp; exact hxd; exact (hall p h1 (by omega)).1
                  · by_cases hqd : q = d; exact hqd; have := (hall q h1 (by omega)).2; rw [this] at hyq; exact Bool.noConfusion hyq
                · right; right; right
                  refine ⟨hq', ⟨d, by omega, by omega, had, hxd, fun q h1 h2 hxq => ?_⟩,
                               ⟨d, by omega, by omega, had, hyd, fun q h1 h2 hyq => ?_⟩⟩
                  · by_cases hqd : q = d; exact hqd; have := (hall q h1 (by omega)).1; rw [this] at hxq; exact Bool.noConfusion hxq
                  · by_cases hqd : q = d; exact hqd; have := (hall q h1 (by omega)).2; rw [this] at hyq; exact Bool.noConfusion hyq
              · rw [hq] at hst
                rcases hst with ⟨_, _, hxd, hbr⟩
                rcases hx with ⟨px, h1, h2, ha, hxt, hu⟩
                have hx' : HasUniqueInA A x lo (d + 1) := ⟨px, h1, by omega, ha, hxt, fun q hq1 hq2 hxq => by
                  by_cases hqd : q = d; subst hqd; rw [hxd] at hxq; exact Bool.noConfusion hxq; exact hu q hq1 (by omega) hxq⟩
                rcases hbr with ⟨hyd, hq'⟩ | ⟨had, hyd, hq'⟩
                · right; left; exact ⟨hq', hx', fun p hp1 hp2 => by by_cases hp : p = d; subst hp; exact hyd; exact hy p hp1 (by omega)⟩
                · right; right; right
                  refine ⟨hq', hx', ⟨d, by omega, by omega, had, hyd, fun q hq1 hq2 hyq => ?_⟩⟩
                  by_cases hqd : q = d; exact hqd; have := hy q hq1 (by omega); rw [this] at hyq; exact Bool.noConfusion hyq
              · rw [hq] at hst
                rcases hst with ⟨_, _, hyd, hbr⟩
                rcases hy with ⟨py, h1, h2, ha, hyt, hu⟩
                have hy' : HasUniqueInA A y lo (d + 1) := ⟨py, h1, by omega, ha, hyt, fun q hq1 hq2 hyq => by
                  by_cases hqd : q = d; subst hqd; rw [hyd] at hyq; exact Bool.noConfusion hyq; exact hu q hq1 (by omega) hyq⟩
                rcases hbr with ⟨hxd, hq'⟩ | ⟨had, hxd, hq'⟩
                · right; right; left; exact ⟨hq', fun p hp1 hp2 => by by_cases hp : p = d; subst hp; exact hxd; exact hx p hp1 (by omega), hy'⟩
                · right; right; right
                  refine ⟨hq', ⟨d, by omega, by omega, had, hxd, fun q hq1 hq2 hxq => ?_⟩, hy'⟩
                  by_cases hqd : q = d; exact hqd; have := hx q hq1 (by omega); rw [this] at hxq; exact Bool.noConfusion hxq
              · rw [hq] at hst
                rcases hst with ⟨_, _, hxd, hyd, hq'⟩ | ⟨hMt, _⟩
                · rcases hx with ⟨px, h1, h2, ha1, hxt, hu1⟩
                  rcases hy with ⟨py, h3, h4, ha2, hyt, hu2⟩
                  right; right; right
                  refine ⟨hq', ⟨px, h1, by omega, ha1, hxt, fun q hq1 hq2 hxq => ?_⟩,
                               ⟨py, h3, by omega, ha2, hyt, fun q hq1 hq2 hyq => ?_⟩⟩
                  · by_cases hqd : q = d; subst hqd; rw [hxd] at hxq; exact Bool.noConfusion hxq; exact hu1 q hq1 (by omega) hxq
                  · by_cases hqd : q = d; subst hqd; rw [hyd] at hyq; exact Bool.noConfusion hyq; exact hu2 q hq1 (by omega) hyq
                · rw [hMd] at hMt; exact Bool.noConfusion hMt
        have hhi := hinv hi (by omega) (Nat.le_refl hi)
        have hst := hstep hi
        dsimp only [selLimNBA, mas, pairTracks] at hst
        rcases hhi with ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, hx, hy⟩
        · rw [hq] at hst; rw [hMhi] at hst; exact Bool.noConfusion hst.1
        · rw [hq] at hst; rw [hMhi] at hst; exact Bool.noConfusion hst.1
        · rw [hq] at hst; rw [hMhi] at hst; exact Bool.noConfusion hst.1
        · rw [hq] at hst
          rcases hst with ⟨hMf, _⟩ | ⟨_, hres⟩
          · rw [hMhi] at hMf; exact Bool.noConfusion hMf
          · exact ⟨⟨hx, hy, fun hc => Bool.noConfusion hc⟩, hres⟩
      · -- Post-phase selected interval
        simp only [Bool.true_eq_false, ↓reduceIte] at hstart ⊢
        have hinv : ∀ d, lo + 1 ≤ d → d ≤ hi →
            ((ρ d = .post00 ∨ ρ d = .post00Acc) ∧ (∀ p, lo ≤ p → p < d → x p = false ∧ y p = false)) ∨
            ((ρ d = .post10 ∨ ρ d = .post10Acc) ∧ HasUniqueInA A x lo d ∧ (∀ p, lo ≤ p → p < d → y p = false)) ∨
            (ρ d = .post11 ∧ HasUniqueInA A x lo d ∧ HasUniqueInA A y lo d ∧
              ∀ px py, (lo ≤ px ∧ px < d ∧ x px = true) → (lo ≤ py ∧ py < d ∧ y py = true) → px < py) := by
          intro d hge hle
          induction d with
          | zero => omega
          | succ d ih =>
            by_cases hb : d + 1 = lo + 1
            · rw [hb]
              rcases hstart with ⟨hylo, ⟨hxlo, hq⟩ | ⟨halo, hxlo, hq⟩⟩
              · left; refine ⟨Or.inr hq, fun p hp1 hp2 => ?_⟩
                have hpl : p = lo := by omega
                rw [hpl]; exact ⟨hxlo, hylo⟩
              · right; left
                refine ⟨Or.inr hq, ⟨lo, Nat.le_refl _, by omega, halo, hxlo, fun q _ _ _ => by omega⟩, fun p hp1 hp2 => ?_⟩
                have hpl : p = lo := by omega
                rw [hpl]; exact hylo
            · have hPrev := ih (by omega) (by omega)
              have hMd : M d = false := hMzero d (by omega) (by omega)
              have hst := hstep d
              dsimp only [selLimNBA, mas, pairTracks] at hst
              rcases hPrev with ⟨hq, hall⟩ | ⟨hq, hx, hy⟩ | ⟨hq, hx, hy, hord⟩
              · have hbr : y d = false ∧ ((x d = false ∧ ρ (d + 1) = .post00) ∨ (A d = true ∧ x d = true ∧ ρ (d + 1) = .post10)) := by
                  rcases hq with hq | hq <;> (rw [hq] at hst; exact hst.2.2)
                rcases hbr with ⟨hyd, ⟨hxd, hq'⟩ | ⟨had, hxd, hq'⟩⟩
                · left; exact ⟨Or.inl hq', fun p h1 h2 => by by_cases hp : p = d; subst hp; exact ⟨hxd, hyd⟩; exact hall p h1 (by omega)⟩
                · right; left; refine ⟨Or.inl hq', ⟨d, by omega, by omega, had, hxd, fun q h1 h2 hxq => ?_⟩, fun p h1 h2 => ?_⟩
                  · by_cases hqd : q = d; exact hqd; have := (hall q h1 (by omega)).1; rw [this] at hxq; exact Bool.noConfusion hxq
                  · by_cases hp : p = d; subst hp; exact hyd; exact (hall p h1 (by omega)).2
              · have hbr : x d = false ∧ ((y d = false ∧ ρ (d + 1) = .post10) ∨ (A d = true ∧ y d = true ∧ ρ (d + 1) = .post11)) := by
                  rcases hq with hq | hq <;> (rw [hq] at hst; exact hst.2.2)
                rcases hbr with ⟨hxd, hbr'⟩
                rcases hx with ⟨px, h1, h2, ha1, hxt, hu1⟩
                have hx' : HasUniqueInA A x lo (d + 1) := ⟨px, h1, by omega, ha1, hxt, fun q hq1 hq2 hxq => by
                  by_cases hqd : q = d; subst hqd; rw [hxd] at hxq; exact Bool.noConfusion hxq; exact hu1 q hq1 (by omega) hxq⟩
                rcases hbr' with ⟨hyd, hq'⟩ | ⟨had, hyd, hq'⟩
                · right; left; exact ⟨Or.inl hq', hx', fun p hp1 hp2 => by by_cases hp : p = d; subst hp; exact hyd; exact hy p hp1 (by omega)⟩
                · right; right
                  refine ⟨hq', hx', ⟨d, by omega, by omega, had, hyd, fun q hq1 hq2 hyq => ?_⟩, ?_⟩
                  · by_cases hqd : q = d; exact hqd; have := hy q hq1 (by omega); rw [this] at hyq; exact Bool.noConfusion hyq
                  · intro px' py' ⟨hpx'1, hpx'2, hpx't⟩ ⟨hpy'1, hpy'2, hpy't⟩
                    have hpxeq : px' = px := by
                      by_cases hqd : px' = d; subst hqd; rw [hxd] at hpx't; exact Bool.noConfusion hpx't
                      exact hu1 px' hpx'1 (by omega) hpx't
                    have hpyeq : py' = d := by
                      by_cases hqd : py' = d; exact hqd
                      have := hy py' hpy'1 (by omega); rw [this] at hpy't; exact Bool.noConfusion hpy't
                    omega
              · rw [hq] at hst
                rcases hst with ⟨_, _, hxd, hyd, hq'⟩ | ⟨hMt, _⟩
                · rcases hx with ⟨px, h1, h2, ha1, hxt, hu1⟩
                  rcases hy with ⟨py, h3, h4, ha2, hyt, hu2⟩
                  right; right
                  refine ⟨hq', ⟨px, h1, by omega, ha1, hxt, fun q hq1 hq2 hxq => ?_⟩,
                               ⟨py, h3, by omega, ha2, hyt, fun q hq1 hq2 hyq => ?_⟩, ?_⟩
                  · by_cases hqd : q = d; subst hqd; rw [hxd] at hxq; exact Bool.noConfusion hxq; exact hu1 q hq1 (by omega) hxq
                  · by_cases hqd : q = d; subst hqd; rw [hyd] at hyq; exact Bool.noConfusion hyq; exact hu2 q hq1 (by omega) hyq
                  · intro px' py' ⟨hpx'1, hpx'2, hpx't⟩ ⟨hpy'1, hpy'2, hpy't⟩
                    have h1' : px' < d := by by_cases hqd : px' = d; subst hqd; rw [hxd] at hpx't; exact Bool.noConfusion hpx't; omega
                    have h2' : py' < d := by by_cases hqd : py' = d; subst hqd; rw [hyd] at hpy't; exact Bool.noConfusion hpy't; omega
                    exact hord px' py' ⟨hpx'1, h1', hpx't⟩ ⟨hpy'1, h2', hpy't⟩
                · rw [hMd] at hMt; exact Bool.noConfusion hMt
        have hhi := hinv hi (by omega) (Nat.le_refl hi)
        have hst := hstep hi
        dsimp only [selLimNBA, mas, pairTracks] at hst
        rcases hhi with ⟨hq, _⟩ | ⟨hq, _⟩ | ⟨hq, hx, hy, hord⟩
        · rcases hq with hq | hq <;> (rw [hq] at hst; rw [hMhi] at hst; exact Bool.noConfusion hst.1)
        · rcases hq with hq | hq <;> (rw [hq] at hst; rw [hMhi] at hst; exact Bool.noConfusion hst.1)
        · rw [hq] at hst
          rcases hst with ⟨hMf, _⟩ | ⟨_, hres⟩
          · rw [hMhi] at hMf; exact Bool.noConfusion hMf
          · exact ⟨⟨hx, hy, fun _ => hord⟩, hres⟩
  constructor
  · -- Soundness: accepting run of `selLimNBA` → `selLimRel`.
    rintro ⟨ρ, ⟨hinit, hstep⟩, hinf⟩
    have hSM : ∀ t, S t = true → M t = true := fun t => (hstep_SM (ρ t) t (ρ (t + 1)) (hstep t)).1
    have hMinf : ∀ t, ∃ t', t < t' ∧ M t' = true := by
      intro t
      rcases hinf (t + 2) with ⟨p, hp, hpa⟩
      cases p with
      | zero => omega
      | succ p' => exact ⟨p', by omega, ((hstep_SM (ρ p') p' (ρ (p' + 1)) (hstep p')).2 hpa).1⟩
    rcases hexSelStarts hMinf with ⟨m, hm⟩
    have hSinf_k : ∀ t, ∃ k, t ≤ k ∧ S (m k) = true := by
      intro t
      rcases hinf (m t + 1) with ⟨p, hp, hpa⟩
      cases p with
      | zero => omega
      | succ p' =>
        have hMS := (hstep_SM (ρ p') p' (ρ (p' + 1)) (hstep p')).2 hpa
        rcases (hm.2 p').mp hMS.1 with ⟨k, rfl⟩
        have hkge : t ≤ k := by
          apply Classical.byContradiction; intro hlt
          have := selStarts_strictMono hm k t (by omega); omega
        exact ⟨k, hkge, hMS.2⟩
    -- Prefix `[0, m 0)` stays in `.init` with `x = false, y = false`, then starts interval 0 at `m 0`.
    have hpre : ∀ d, d ≤ m 0 → ρ d = .init ∧ ∀ p, p < d → x p = false ∧ y p = false := by
      intro d hd
      induction d with
      | zero => exact ⟨hinit, fun p hp => by omega⟩
      | succ d ih =>
        rcases ih (by omega) with ⟨hqd, hall⟩
        have hMd : M d = false := by
          cases hM : M d
          · rfl
          · rcases (hm.2 d).mp hM with ⟨j, rfl⟩
            cases j with
            | zero => omega
            | succ j' => have := selStarts_strictMono hm 0 (j' + 1) (Nat.zero_lt_succ _); omega
        have hst := hstep d
        dsimp only [selLimNBA, mas, pairTracks] at hst
        rw [hqd] at hst
        rcases hst with ⟨_, _, hxd, hyd, hq'⟩ | ⟨hMt, _⟩
        · refine ⟨hq', fun p hp => ?_⟩
          by_cases hpd : p = d
          · subst hpd; exact ⟨hxd, hyd⟩
          · exact hall p (by omega)
        · rw [hMd] at hMt; exact Bool.noConfusion hMt
    rcases hpre (m 0) (Nat.le_refl _) with ⟨hqm0, hxy_pre⟩
    have hstart0 : selStartNext false (A (m 0)) (S (m 0)) (x (m 0)) (y (m 0)) (ρ (m 0 + 1)) ∨
        selStartNext true (A (m 0)) (S (m 0)) (x (m 0)) (y (m 0)) (ρ (m 0 + 1)) := by
      have hst := hstep (m 0)
      dsimp only [selLimNBA, mas, pairTracks] at hst
      rw [hqm0] at hst
      rcases hst with ⟨hMf, _⟩ | ⟨_, hres⟩
      · have hMt : M (m 0) = true := (hm.2 _).mpr ⟨0, rfl⟩
        rw [hMt] at hMf; exact Bool.noConfusion hMf
      · exact hres
    have hgap : ∀ k d, m k < d → d < m (k + 1) → M d = false := by
      intro k d h1 h2
      cases hMd : M d
      · rfl
      · rcases (hm.2 d).mp hMd with ⟨j, rfl⟩
        rcases Nat.lt_trichotomy j k with hlt | heq | hgt
        · have := selStarts_strictMono hm j k hlt; omega
        · subst heq; omega
        · have hle : m (k + 1) ≤ m j := by
            by_cases h' : k + 1 = j
            · rw [h']; exact Nat.le_refl _
            · exact Nat.le_of_lt (selStarts_strictMono hm (k + 1) j (by omega))
          omega
    -- Induction on `k`: every interval starts in `pre` or `post`.
    have hst_all : ∀ k, selStartNext false (A (m k)) (S (m k)) (x (m k)) (y (m k)) (ρ (m k + 1)) ∨
        selStartNext true (A (m k)) (S (m k)) (x (m k)) (y (m k)) (ρ (m k + 1)) := by
      intro k
      induction k with
      | zero => exact hstart0
      | succ k ih =>
        have hMhi : M (m (k + 1)) = true := (hm.2 _).mpr ⟨k + 1, rfl⟩
        rcases ih with hpre_k | hpost_k
        · exact (hinterval ρ hstep false (m k) (m (k + 1)) (hm.1 k) hpre_k (hgap k) hMhi).2
        · exact Or.inr (hinterval ρ hstep true (m k) (m (k + 1)) (hm.1 k) hpost_k (hgap k) hMhi).2
    -- Find threshold `K` where `selStartNext true` holds (from an accepting visit).
    rcases hinf 1 with ⟨p, hp, hpa⟩
    cases p with
    | zero => omega
    | succ p' =>
      have hMS := (hstep_SM (ρ p') p' (ρ (p' + 1)) (hstep p')).2 hpa
      rcases (hm.2 p').mp hMS.1 with ⟨K, rfl⟩
      have hpost_K : selStartNext true (A (m K)) (S (m K)) (x (m K)) (y (m K)) (ρ (m K + 1)) := by
        rcases hst_all K with hpre_K | hpost_K
        · dsimp only [selStartNext] at hpre_K
          have hSnf : ¬ (S (m K) = false) := by rw [hMS.2]; decide
          rw [ite_neg hSnf] at hpre_K
          simp only [↓reduceIte] at hpre_K
          rcases hpre_K with ⟨_, _, hq⟩ | ⟨_, _, _, hq⟩ | ⟨_, _, _, hq⟩ | ⟨_, _, _, hq⟩ <;>
            (rcases hpa with h | h <;> rw [hq] at h <;> exact SelLimState.noConfusion h)
        · exact hpost_K
      have hpost_all : ∀ k, K ≤ k →
          selStartNext true (A (m k)) (S (m k)) (x (m k)) (y (m k)) (ρ (m k + 1)) := by
        intro k hk
        induction k with
        | zero =>
          have hKz : K = 0 := by omega
          subst hKz; exact hpost_K
        | succ k ih =>
          by_cases heq : K = k + 1
          · subst heq; exact hpost_K
          · have hMhi : M (m (k + 1)) = true := (hm.2 _).mpr ⟨k + 1, rfl⟩
            exact (hinterval ρ hstep true (m k) (m (k + 1)) (hm.1 k) (ih (by omega)) (hgap k) hMhi).2
      refine ⟨m, hm, hSM, hSinf_k, hxy_pre, ?_, ⟨K, ?_⟩⟩
      · intro k
        have hMhi : M (m (k + 1)) = true := (hm.2 _).mpr ⟨k + 1, rfl⟩
        rcases hst_all k with hpre_k | hpost_k
        · have hr := (hinterval ρ hstep false (m k) (m (k + 1)) (hm.1 k) hpre_k (hgap k) hMhi).1
          by_cases hSk : S (m k) = true
          · rw [ite_pos hSk] at hr ⊢; exact ⟨hr.1, hr.2.1⟩
          · rw [ite_neg hSk] at hr ⊢; exact hr
        · have hr := (hinterval ρ hstep true (m k) (m (k + 1)) (hm.1 k) hpost_k (hgap k) hMhi).1
          by_cases hSk : S (m k) = true
          · rw [ite_pos hSk] at hr ⊢; exact ⟨hr.1, hr.2.1⟩
          · rw [ite_neg hSk] at hr ⊢; exact hr
      · intro k hk hSk
        have hMhi : M (m (k + 1)) = true := (hm.2 _).mpr ⟨k + 1, rfl⟩
        have hr := (hinterval ρ hstep true (m k) (m (k + 1)) (hm.1 k) (hpost_all k hk) (hgap k) hMhi).1
        rw [ite_pos hSk] at hr
        exact hr.2.2 rfl
  · -- Completeness: build accepting run `ρ` of `selLimNBA` from `selLimRel`.
    rintro ⟨m, hm, hSM, hSinf, hpre, hblk, ⟨K, hord⟩⟩
    have hm_ge : ∀ k, k ≤ m k := by
      intro k; induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => have := hm.1 k; omega
    have hidx : ∀ t, m 0 < t → ∃ k, m k < t ∧ t ≤ m (k + 1) := by
      intro t ht
      have hbound : t ≤ m t := hm_ge t
      have haux : ∀ n, t ≤ m n → ∃ k, m k < t ∧ t ≤ m (k + 1) := by
        intro n; induction n with
        | zero => omega
        | succ n ih =>
          intro hn; by_cases hlt : m n < t
          · exact ⟨n, hlt, hn⟩
          · exact ih (by omega)
      exact haux t hbound
    -- For each selected `k`, choose unique `px k, py k ∈ [m k, m (k + 1))`.
    let px (k : Nat) : Nat :=
      if h : S (m k) = true then Classical.choose (by have := hblk k; rw [ite_pos h] at this; exact this.1) else 0
    let py (k : Nat) : Nat :=
      if h : S (m k) = true then Classical.choose (by have := hblk k; rw [ite_pos h] at this; exact this.2) else 0
    have hpx_spec : ∀ k (h : S (m k) = true),
        m k ≤ px k ∧ px k < m (k + 1) ∧ A (px k) = true ∧ x (px k) = true ∧
        ∀ q, m k ≤ q → q < m (k + 1) → x q = true → q = px k := by
      intro k h; dsimp only [px]; rw [dite_pos h]
      exact Classical.choose_spec (by have := hblk k; rw [ite_pos h] at this; exact this.1)
    have hpy_spec : ∀ k (h : S (m k) = true),
        m k ≤ py k ∧ py k < m (k + 1) ∧ A (py k) = true ∧ y (py k) = true ∧
        ∀ q, m k ≤ q → q < m (k + 1) → y q = true → q = py k := by
      intro k h; dsimp only [py]; rw [dite_pos h]
      exact Classical.choose_spec (by have := hblk k; rw [ite_pos h] at this; exact this.2)
    let stateAt (k t : Nat) : SelLimState :=
      if S (m k) = false then
        if k < K then .preSkip else .postSkip
      else if k < K then
        if t ≤ px k then (if t ≤ py k then .pre00 else .pre01)
        else (if t ≤ py k then .pre10 else .pre11)
      else if t = m k + 1 then
        if t ≤ px k then .post00Acc else .post10Acc
      else if t ≤ px k then .post00
      else if t ≤ py k then .post10
      else .post11
    let ρ : Nat → SelLimState := fun t =>
      if ht : m 0 < t then stateAt (Classical.choose (hidx t ht)) t else .init
    have hidx_eq : ∀ t (ht : m 0 < t) k, m k < t → t ≤ m (k + 1) →
        Classical.choose (hidx t ht) = k := by
      intro t ht k h1 h2
      have hspec := Classical.choose_spec (hidx t ht)
      rcases Nat.lt_trichotomy (Classical.choose (hidx t ht)) k with hlt | heq | hgt
      · have hle : m (Classical.choose (hidx t ht) + 1) ≤ m k := by
          by_cases h' : Classical.choose (hidx t ht) + 1 = k; (rw [h']; exact Nat.le_refl _)
          exact Nat.le_of_lt (selStarts_strictMono hm _ _ (by omega))
        omega
      · exact heq
      · have hle : m (k + 1) ≤ m (Classical.choose (hidx t ht)) := by
          by_cases h' : k + 1 = Classical.choose (hidx t ht); (rw [h']; exact Nat.le_refl _)
          exact Nat.le_of_lt (selStarts_strictMono hm _ _ (by omega))
        omega
    have hρ_at : ∀ k t, m k < t → t ≤ m (k + 1) → ρ t = stateAt k t := by
      intro k t h1 h2
      have ht : m 0 < t := by
        cases k with
        | zero => exact h1
        | succ k' => have := selStarts_strictMono hm 0 (k' + 1) (Nat.zero_lt_succ _); omega
      simp only [ρ, dite_pos ht, hidx_eq t ht k h1 h2]
    -- Helper: entering interval `k` at `t = m k` satisfies `selStartNext (¬ k < K) ... (stateAt k (m k + 1))`.
    have hstart_mk : ∀ k, selStartNext (decide (K ≤ k)) (A (m k)) (S (m k)) (x (m k)) (y (m k)) (stateAt k (m k + 1)) := by
      intro k
      dsimp only [selStartNext, stateAt]
      by_cases hSf : S (m k) = false
      · have hSn : ¬ (S (m k) = true) := by rw [hSf]; decide
        have hbk := hblk k; rw [ite_neg hSn] at hbk
        have hxy0 := hbk (m k) (Nat.le_refl _) (hm.1 k)
        rw [ite_pos hSf, ite_pos hSf]
        by_cases hkK : k < K
        · have hd : decide (K ≤ k) = false := by simp; omega
          rw [hd, ite_pos hkK]; exact ⟨hxy0.1, hxy0.2, rfl⟩
        · have hd : decide (K ≤ k) = true := by simp; omega
          rw [hd, ite_neg hkK]; exact ⟨hxy0.1, hxy0.2, rfl⟩
      · have hSt : S (m k) = true := by cases h : S (m k); exact absurd h hSf; rfl
        rw [ite_neg hSf, ite_neg hSf]
        have hpxs := hpx_spec k hSt
        have hpys := hpy_spec k hSt
        have hx0_false : m k ≠ px k → x (m k) = false := fun hne => by
          cases hx : x (m k); rfl; exact absurd (hpxs.2.2.2.2 _ (Nat.le_refl _) (hm.1 k) hx) hne
        have hy0_false : m k ≠ py k → y (m k) = false := fun hne => by
          cases hy : y (m k); rfl; exact absurd (hpys.2.2.2.2 _ (Nat.le_refl _) (hm.1 k) hy) hne
        by_cases hkK : k < K
        · have hd : decide (K ≤ k) = false := by simp; omega
          rw [hd, ite_pos hkK]; simp only [↓reduceIte]
          by_cases hxe : m k = px k
          · by_cases hye : m k = py k
            · rw [ite_neg (by omega), ite_neg (by omega)]
              right; right; right
              exact ⟨by rw [hxe]; exact hpxs.2.2.1, by rw [hxe]; exact hpxs.2.2.2.1, by rw [hye]; exact hpys.2.2.2.1, rfl⟩
            · rw [ite_neg (by omega), ite_pos (by omega)]
              right; left
              exact ⟨by rw [hxe]; exact hpxs.2.2.1, by rw [hxe]; exact hpxs.2.2.2.1, hy0_false hye, rfl⟩
          · by_cases hye : m k = py k
            · rw [ite_pos (by omega), ite_neg (by omega)]
              right; right; left
              exact ⟨by rw [hye]; exact hpys.2.2.1, hx0_false hxe, by rw [hye]; exact hpys.2.2.2.1, rfl⟩
            · rw [ite_pos (by omega), ite_pos (by omega)]
              left
              exact ⟨hx0_false hxe, hy0_false hye, rfl⟩
        · have hd : decide (K ≤ k) = true := by simp; omega
          have hlt_xy : px k < py k :=
            hord k (by omega) hSt (px k) (py k) ⟨hpxs.1, hpxs.2.1, hpxs.2.2.2.1⟩ ⟨hpys.1, hpys.2.1, hpys.2.2.2.1⟩
          rw [hd, ite_neg hkK, ite_pos rfl]; simp only [Bool.true_eq_false, ↓reduceIte]
          refine ⟨hy0_false (by omega), ?_⟩
          by_cases hxe : m k = px k
          · rw [ite_neg (by omega)]; right
            exact ⟨by rw [hxe]; exact hpxs.2.2.1, by rw [hxe]; exact hpxs.2.2.2.1, rfl⟩
          · rw [ite_pos (by omega)]; left
            exact ⟨hx0_false hxe, rfl⟩
    -- Helper: `M t = false` and `S t = false` for `t` strictly between `m k` and `m (k + 1)` or `< m 0`.
    have hM_false_gap : ∀ k t, m k < t → t < m (k + 1) → M t = false ∧ S t = false := by
      intro k t h1 h2
      have hMt : M t = false := by
        cases hM : M t; rfl
        rcases (hm.2 t).mp hM with ⟨j, rfl⟩
        rcases Nat.lt_trichotomy j k with hlt | heq | hgt
        · have := selStarts_strictMono hm j k hlt; omega
        · subst heq; omega
        · have hle : m (k + 1) ≤ m j := by
            by_cases h' : k + 1 = j
            · rw [h']; exact Nat.le_refl _
            · exact Nat.le_of_lt (selStarts_strictMono hm (k + 1) j (by omega))
          omega
      have hSt : S t = false := by
        cases hS : S t; rfl; have := hSM t hS; rw [hMt] at this; exact Bool.noConfusion this
      exact ⟨hMt, hSt⟩
    refine ⟨ρ, ⟨by simp [ρ, selLimNBA], ?_⟩, ?_⟩
    · intro t
      by_cases hlt0 : t < m 0
      · have hρt : ρ t = .init := by simp [ρ, show ¬ (m 0 < t) by omega]
        have hρn : ρ (t + 1) = .init := by simp [ρ, show ¬ (m 0 < t + 1) by omega]
        have hMt : M t = false := by
          cases hM : M t; rfl
          rcases (hm.2 t).mp hM with ⟨j, rfl⟩
          cases j with
          | zero => omega
          | succ j' => have := selStarts_strictMono hm 0 (j' + 1) (Nat.zero_lt_succ _); omega
        have hSt : S t = false := by cases hS : S t; rfl; have := hSM t hS; rw [hMt] at this; exact Bool.noConfusion this
        show selLimNBA.step (ρ t) (mas t) (pairTracks x y · t) (ρ (t + 1))
        rw [hρt, hρn]; dsimp only [selLimNBA, mas, pairTracks]
        exact Or.inl ⟨hMt, hSt, (hpre t hlt0).1, (hpre t hlt0).2, rfl⟩
      · by_cases heq0 : t = m 0
        · subst heq0
          have hρt : ρ (m 0) = .init := by simp [ρ]
          have hρn : ρ (m 0 + 1) = stateAt 0 (m 0 + 1) := hρ_at 0 (m 0 + 1) (by omega) (by have := hm.1 0; omega)
          have hMt : M (m 0) = true := (hm.2 _).mpr ⟨0, rfl⟩
          show selLimNBA.step (ρ (m 0)) (mas (m 0)) (pairTracks x y · (m 0)) (ρ (m 0 + 1))
          rw [hρt, hρn]; dsimp only [selLimNBA, mas, pairTracks]
          right; refine ⟨hMt, ?_⟩
          have h0 := hstart_mk 0
          by_cases hK : K ≤ 0
          · rw [show decide (K ≤ 0) = true by simp [hK]] at h0; exact Or.inr h0
          · rw [show decide (K ≤ 0) = false by simp [hK]] at h0; exact Or.inl h0
        · have htgt : m 0 < t := by omega
          let k := Classical.choose (hidx t htgt)
          have hkspec := Classical.choose_spec (hidx t htgt)
          have hk1 : m k < t := hkspec.1
          have hk2 : t ≤ m (k + 1) := hkspec.2
          have hρt : ρ t = stateAt k t := hρ_at k t hk1 hk2
          by_cases hend : t = m (k + 1)
          · -- Boundary at `t = m (k + 1)`: transition from end of block `k` to start of block `k + 1`.
            have hMt : M t = true := (hm.2 t).mpr ⟨k + 1, hend⟩
            have hρn : ρ (t + 1) = stateAt (k + 1) (t + 1) :=
              hρ_at (k + 1) (t + 1) (by omega) (by have := hm.1 (k + 1); omega)
            show selLimNBA.step (ρ t) (mas t) (pairTracks x y · t) (ρ (t + 1))
            rw [hρt, hρn]; dsimp only [stateAt]
            have hstart' := hstart_mk (k + 1)
            rw [← hend] at hstart'
            by_cases hSf : S (m k) = false
            · rw [ite_pos hSf]
              by_cases hkK : k < K
              · rw [ite_pos hkK]; dsimp only [selLimNBA, mas, pairTracks]; right; refine ⟨hMt, ?_⟩
                by_cases hk1 : K ≤ k + 1
                · rw [show decide (K ≤ k + 1) = true by simp [hk1]] at hstart'; exact Or.inr hstart'
                · rw [show decide (K ≤ k + 1) = false by simp [hk1]] at hstart'; exact Or.inl hstart'
              · rw [ite_neg hkK]; dsimp only [selLimNBA, mas, pairTracks]; right
                have hk1 : K ≤ k + 1 := by omega
                rw [show decide (K ≤ k + 1) = true by simp [hk1]] at hstart'
                exact ⟨hMt, hstart'⟩
            · have hSt : S (m k) = true := by cases h : S (m k); exact absurd h hSf; rfl
              rw [ite_neg hSf]
              have hpxlt : ¬ (t ≤ px k) := by have := (hpx_spec k hSt).2.1; omega
              have hpylt : ¬ (t ≤ py k) := by have := (hpy_spec k hSt).2.1; omega
              by_cases hkK : k < K
              · rw [ite_pos hkK, ite_neg hpxlt, ite_neg hpylt]
                dsimp only [selLimNBA, mas, pairTracks]; right; refine ⟨hMt, ?_⟩
                by_cases hk1 : K ≤ k + 1
                · rw [show decide (K ≤ k + 1) = true by simp [hk1]] at hstart'; exact Or.inr hstart'
                · rw [show decide (K ≤ k + 1) = false by simp [hk1]] at hstart'; exact Or.inl hstart'
              · have hne1 : ¬ (t = m k + 1) := by
                  have hlt := hord k (by omega) hSt (px k) (py k)
                    ⟨(hpx_spec k hSt).1, (hpx_spec k hSt).2.1, (hpx_spec k hSt).2.2.2.1⟩
                    ⟨(hpy_spec k hSt).1, (hpy_spec k hSt).2.1, (hpy_spec k hSt).2.2.2.1⟩
                  have := (hpx_spec k hSt).1; have := (hpy_spec k hSt).2.1; omega
                rw [ite_neg hkK, ite_neg hne1, ite_neg hpxlt, ite_neg hpylt]
                dsimp only [selLimNBA, mas, pairTracks]; right
                have hk1 : K ≤ k + 1 := by omega
                rw [show decide (K ≤ k + 1) = true by simp [hk1]] at hstart'
                exact ⟨hMt, hstart'⟩
          · -- Interior step `m k < t < m (k + 1)`.
            have hlt : t < m (k + 1) := by omega
            have hMS := hM_false_gap k t hkspec.1 hlt
            have hρn : ρ (t + 1) = stateAt k (t + 1) := hρ_at k (t + 1) (by omega) (by omega)
            show selLimNBA.step (ρ t) (mas t) (pairTracks x y · t) (ρ (t + 1))
            rw [hρt, hρn]; dsimp only [stateAt]
            by_cases hSf : S (m k) = false
            · have hSn : ¬ (S (m k) = true) := by rw [hSf]; decide
              have hbk := hblk k; rw [ite_neg hSn] at hbk
              have hxy0 := hbk t (by omega) hlt
              rw [ite_pos hSf, ite_pos hSf]
              by_cases hkK : k < K
              · rw [ite_pos hkK]; dsimp only [selLimNBA, mas, pairTracks]
                exact Or.inl ⟨hMS.1, hMS.2, hxy0.1, hxy0.2, rfl⟩
              · rw [ite_neg hkK]; dsimp only [selLimNBA, mas, pairTracks]
                exact Or.inl ⟨hMS.1, hMS.2, hxy0.1, hxy0.2, rfl⟩
            · have hSt : S (m k) = true := by cases h : S (m k); exact absurd h hSf; rfl
              rw [ite_neg hSf, ite_neg hSf]
              have hpxs := hpx_spec k hSt
              have hpys := hpy_spec k hSt
              have hxf : t ≠ px k → x t = false := fun hne => by
                cases hx : x t; rfl; exact absurd (hpxs.2.2.2.2 t (by omega) hlt hx) hne
              have hyf : t ≠ py k → y t = false := fun hne => by
                cases hy : y t; rfl; exact absurd (hpys.2.2.2.2 t (by omega) hlt hy) hne
              by_cases hkK : k < K
              · rw [ite_pos hkK, ite_pos hkK]
                by_cases h1 : t ≤ px k
                · by_cases h2 : t ≤ py k
                  · rw [ite_pos h1, ite_pos h2]; dsimp only [selLimNBA, mas, pairTracks]
                    refine ⟨hMS.1, hMS.2, ?_⟩
                    by_cases hxe : t = px k
                    · by_cases hye : t = py k
                      · rw [ite_neg (by omega), ite_neg (by omega)]; right; right; right
                        exact ⟨by rw [hxe]; exact hpxs.2.2.1, by rw [hxe]; exact hpxs.2.2.2.1, by rw [hye]; exact hpys.2.2.2.1, rfl⟩
                      · rw [ite_neg (by omega), ite_pos (by omega)]; right; left
                        exact ⟨by rw [hxe]; exact hpxs.2.2.1, by rw [hxe]; exact hpxs.2.2.2.1, hyf hye, rfl⟩
                    · by_cases hye : t = py k
                      · rw [ite_pos (by omega), ite_neg (by omega)]; right; right; left
                        exact ⟨by rw [hye]; exact hpys.2.2.1, hxf hxe, by rw [hye]; exact hpys.2.2.2.1, rfl⟩
                      · rw [ite_pos (by omega), ite_pos (by omega)]; left
                        exact ⟨hxf hxe, hyf hye, rfl⟩
                  · rw [ite_pos h1, ite_neg h2]; dsimp only [selLimNBA, mas, pairTracks]
                    refine ⟨hMS.1, hMS.2, hyf (by omega), ?_⟩
                    by_cases hxe : t = px k
                    · rw [ite_neg (by omega), ite_neg (by omega)]; right
                      exact ⟨by rw [hxe]; exact hpxs.2.2.1, by rw [hxe]; exact hpxs.2.2.2.1, rfl⟩
                    · rw [ite_pos (by omega), ite_neg (by omega)]; left
                      exact ⟨hxf hxe, rfl⟩
                · by_cases h2 : t ≤ py k
                  · rw [ite_neg h1, ite_pos h2]; dsimp only [selLimNBA, mas, pairTracks]
                    refine ⟨hMS.1, hMS.2, hxf (by omega), ?_⟩
                    by_cases hye : t = py k
                    · rw [ite_neg (by omega), ite_neg (by omega)]; right
                      exact ⟨by rw [hye]; exact hpys.2.2.1, by rw [hye]; exact hpys.2.2.2.1, rfl⟩
                    · rw [ite_neg (by omega), ite_pos (by omega)]; left
                      exact ⟨hyf hye, rfl⟩
                  · rw [ite_neg h1, ite_neg h2, ite_neg (by omega), ite_neg (by omega)]
                    dsimp only [selLimNBA, mas, pairTracks]
                    exact Or.inl ⟨hMS.1, hMS.2, hxf (by omega), hyf (by omega), rfl⟩
              · -- Post-phase interior step: `K ≤ k`, so `px k < py k`.
                have hlt_xy : px k < py k := hord k (by omega) hSt (px k) (py k)
                  ⟨hpxs.1, hpxs.2.1, hpxs.2.2.2.1⟩ ⟨hpys.1, hpys.2.1, hpys.2.2.2.1⟩
                rw [ite_neg hkK, ite_neg hkK]
                have hne_next : ¬ (t + 1 = m k + 1) := by omega
                rw [ite_neg hne_next]
                by_cases hfirst : t = m k + 1
                · rw [ite_pos hfirst]
                  by_cases h1 : t ≤ px k
                  · rw [ite_pos h1]; dsimp only [selLimNBA, mas, pairTracks]
                    refine ⟨hMS.1, hMS.2, hyf (by omega), ?_⟩
                    by_cases hxe : t = px k
                    · rw [ite_neg (by omega), ite_pos (by omega)]; right
                      exact ⟨by rw [hxe]; exact hpxs.2.2.1, by rw [hxe]; exact hpxs.2.2.2.1, rfl⟩
                    · rw [ite_pos (by omega)]; left
                      exact ⟨hxf hxe, rfl⟩
                  · rw [ite_neg h1, ite_neg (by omega)]; dsimp only [selLimNBA, mas, pairTracks]
                    refine ⟨hMS.1, hMS.2, hxf (by omega), ?_⟩
                    by_cases hye : t = py k
                    · rw [ite_neg (by omega)]; right
                      exact ⟨by rw [hye]; exact hpys.2.2.1, by rw [hye]; exact hpys.2.2.2.1, rfl⟩
                    · rw [ite_pos (by omega)]; left
                      exact ⟨hyf hye, rfl⟩
                · rw [ite_neg hfirst]
                  by_cases h1 : t ≤ px k
                  · rw [ite_pos h1]; dsimp only [selLimNBA, mas, pairTracks]
                    refine ⟨hMS.1, hMS.2, hyf (by omega), ?_⟩
                    by_cases hxe : t = px k
                    · rw [ite_neg (by omega), ite_pos (by omega)]; right
                      exact ⟨by rw [hxe]; exact hpxs.2.2.1, by rw [hxe]; exact hpxs.2.2.2.1, rfl⟩
                    · rw [ite_pos (by omega)]; left
                      exact ⟨hxf hxe, rfl⟩
                  · have h1n : ¬ (t + 1 ≤ px k) := by omega
                    rw [ite_neg h1, ite_neg h1n]
                    by_cases h2 : t ≤ py k
                    · rw [ite_pos h2]; dsimp only [selLimNBA, mas, pairTracks]
                      refine ⟨hMS.1, hMS.2, hxf (by omega), ?_⟩
                      by_cases hye : t = py k
                      · rw [ite_neg (by omega)]; right
                        exact ⟨by rw [hye]; exact hpys.2.2.1, by rw [hye]; exact hpys.2.2.2.1, rfl⟩
                      · rw [ite_pos (by omega)]; left
                        exact ⟨hyf hye, rfl⟩
                    · have h2n : ¬ (t + 1 ≤ py k) := by omega
                      rw [ite_neg h2, ite_neg h2n]; dsimp only [selLimNBA, mas, pairTracks]
                      exact Or.inl ⟨hMS.1, hMS.2, hxf (by omega), hyf (by omega), rfl⟩
    · -- Büchi acceptance: visits `post00Acc` or `post10Acc` at `t = m k + 1` for every selected `k ≥ K`.
      intro N
      rcases hSinf (max K N) with ⟨k, hk, hSk⟩
      have hge : N ≤ m k + 1 := by have := hm_ge k; omega
      refine ⟨m k + 1, hge, ?_⟩
      rw [hρ_at k (m k + 1) (by omega) (by have := hm.1 k; omega)]
      dsimp only [stateAt]
      have hSnf : ¬ (S (m k) = false) := by rw [hSk]; decide
      rw [ite_neg hSnf, ite_neg (by omega : ¬ (k < K)), ite_pos rfl]
      by_cases h1 : m k + 1 ≤ px k
      · rw [ite_pos h1]; exact Or.inl rfl
      · rw [ite_neg h1]; exact Or.inr rfl

/-- **Theorem 5b (Unbounding Bridge Theorem)**:
    For any `M, A : Nat → Bool` where `M` has infinitely many `true`s enumerated by `m`,
    `∃ S, ∃^ram x, y : selLimNBA.Accepts (M, A, S) (x, y)` holds **if and only if**
    the interval counts `|A ∩ [m k, m (k + 1))|` are unbounded (`sup_k = ∞`). -/
theorem exists_existsRam_selLim_iff_unbounded (M A : Nat → Bool) (m : Nat → Nat)
    (hm : SelStarts M m) :
    (∃ S : Nat → Bool, ExistsRam (Nat → Bool)
      (fun x y => selLimNBA.Accepts (fun t => (M t, A t, S t)) (pairTracks x y))) ↔
    (∀ B : Nat, ∃ k : Nat, B < countTrue A (m k) (m (k + 1))) := by
  -- Helper: uniqueness of `SelStarts M`.
  have hm_uniq : ∀ m', SelStarts M m' → ∀ k, m k = m' k := by
    intro m' hm' k
    induction k with
    | zero =>
      rcases (hm'.2 _).mp ((hm.2 _).mpr ⟨0, rfl⟩) with ⟨j1, hj1⟩
      rcases (hm.2 _).mp ((hm'.2 _).mpr ⟨0, rfl⟩) with ⟨j2, hj2⟩
      have hle1 : m' 0 ≤ m 0 := by
        rw [hj1]; cases j1 with
        | zero => exact Nat.le_refl _
        | succ j' => exact Nat.le_of_lt (selStarts_strictMono hm' 0 (j' + 1) (Nat.zero_lt_succ _))
      have hle2 : m 0 ≤ m' 0 := by
        rw [hj2]; cases j2 with
        | zero => exact Nat.le_refl _
        | succ j' => exact Nat.le_of_lt (selStarts_strictMono hm 0 (j' + 1) (Nat.zero_lt_succ _))
      omega
    | succ k ih =>
      rcases (hm'.2 _).mp ((hm.2 _).mpr ⟨k + 1, rfl⟩) with ⟨j1, hj1⟩
      rcases (hm.2 _).mp ((hm'.2 _).mpr ⟨k + 1, rfl⟩) with ⟨j2, hj2⟩
      have hgt1 := hm.1 k; have hgt2 := hm'.1 k
      have hj1ge : k + 1 ≤ j1 := by
        apply Classical.byContradiction; intro hlt
        have hle : m' j1 ≤ m' k := selStarts_mono hm' j1 k (by omega)
        omega
      have hj2ge : k + 1 ≤ j2 := by
        apply Classical.byContradiction; intro hlt
        have hle : m j2 ≤ m k := selStarts_mono hm j2 k (by omega)
        omega
      have hle1 : m' (k + 1) ≤ m (k + 1) := by
        rw [hj1]; exact selStarts_mono hm' (k + 1) j1 hj1ge
      have hle2 : m (k + 1) ≤ m' (k + 1) := by
        rw [hj2]; exact selStarts_mono hm (k + 1) j2 hj2ge
      omega
  constructor
  · rintro ⟨S, f, _, hclique⟩ B
    have h01 := (selLimNBA_accepts_iff M A S (f 0) (f 1)).mp (hclique 0 1 (by decide))
    rcases h01 with ⟨m', hm', _, hSinf, _, _, _⟩
    have hmeq := hm_uniq m' hm'
    have hKpair : ∀ i j, ∃ K, i < j → ∀ k, K ≤ k → S (m k) = true → ∀ px py,
        (m k ≤ px ∧ px < m (k + 1) ∧ f i px = true) →
        (m k ≤ py ∧ py < m (k + 1) ∧ f j py = true) → px < py := by
      intro i j
      by_cases hij : i < j
      · rcases (selLimNBA_accepts_iff M A S (f i) (f j)).mp (hclique i j hij) with ⟨m'', hm'', _, _, _, _, ⟨K, hord⟩⟩
        have hmeq' := hm_uniq m'' hm''
        refine ⟨K, fun _ k hk hSk px py hpx hpy => ?_⟩
        rw [hmeq' k] at hSk; rw [hmeq' k, hmeq' (k + 1)] at hpx hpy
        exact hord k hk hSk px py hpx hpy
      · exact ⟨0, fun h => absurd h hij⟩
    let Kfn : Nat → Nat → Nat := fun i j => Classical.choose (hKpair i j)
    let Kmax := maxPair Kfn B
    rcases hSinf Kmax with ⟨k, hk, hSk'⟩
    have hSk : S (m k) = true := by rw [hmeq k]; exact hSk'
    refine ⟨k, ?_⟩
    have hpos : ∀ i, i ≤ B → ∃ p, m k ≤ p ∧ p < m (k + 1) ∧ A p = true ∧ f i p = true := by
      intro i _
      rcases (selLimNBA_accepts_iff M A S (f i) (f (i + 1))).mp (hclique i (i + 1) (by omega)) with
        ⟨m'', hm'', _, _, _, hblk'', _⟩
      have hmeq' := hm_uniq m'' hm''
      have hbk := hblk'' k
      rw [← hmeq' k, ← hmeq' (k + 1)] at hbk
      rw [ite_pos hSk] at hbk
      rcases hbk.1 with ⟨p, hp1, hp2, hpa, hpt, _⟩
      exact ⟨p, hp1, hp2, hpa, hpt⟩
    let pos : Nat → Nat := fun i => if hi : i ≤ B then Classical.choose (hpos i hi) else 0
    have hpos_spec : ∀ i, i ≤ B → m k ≤ pos i ∧ pos i < m (k + 1) ∧ A (pos i) = true ∧ f i (pos i) = true := by
      intro i hi; simp only [pos, dite_pos hi]; exact Classical.choose_spec (hpos i hi)
    have hmono : ∀ i j, i < j → j ≤ B → pos i < pos j := by
      intro i j hij hj
      have hKle : Kfn i j ≤ Kmax := le_maxPair Kfn B i j hij hj
      have hsi := hpos_spec i (by omega); have hsj := hpos_spec j hj
      exact Classical.choose_spec (hKpair i j) hij k (Nat.le_trans hKle hk) hSk
        (pos i) (pos j) ⟨hsi.1, hsi.2.1, hsi.2.2.2⟩ ⟨hsj.1, hsj.2.1, hsj.2.2.2⟩
    dsimp only [countTrue]
    apply countTrueLen_gt_of_strictMono A (m k) (m (k + 1) - m k) B pos hmono
    intro i hi
    have hs := hpos_spec i hi
    have hlt := hm.1 k
    exact ⟨hs.1, by omega, hs.2.2.1⟩
  · intro hunb
    -- Extract a strictly increasing sequence of interval indices `idx 0 < idx 1 < ...`
    -- with `countTrue A (m (idx r)) (m (idx r + 1)) > r`.
    have hexNext : ∀ prev B, ∃ k, prev < k ∧ B < countTrue A (m k) (m (k + 1)) := by
      intro prev B
      -- Bound the finite prefix `[0, prev]` to force a witness `k > prev`.
      let maxPref : Nat → Nat := fun n =>
        Nat.rec (motive := fun _ => Nat) (countTrue A (m 0) (m 1))
          (fun n' acc => max acc (countTrue A (m (n' + 1)) (m (n' + 2)))) n
      have hle_pref : ∀ n k, k ≤ n → countTrue A (m k) (m (k + 1)) ≤ maxPref n := by
        intro n; induction n with
        | zero =>
          intro k hk
          have hk0 : k = 0 := by omega
          subst hk0; exact Nat.le_refl _
        | succ n ih =>
          intro k hk
          change countTrue A (m k) (m (k + 1)) ≤ max (maxPref n) (countTrue A (m (n + 1)) (m (n + 2)))
          by_cases heq : k = n + 1
          · subst heq; exact Nat.le_max_right _ _
          · exact Nat.le_trans (ih k (by omega)) (Nat.le_max_left _ _)
      rcases hunb (max B (maxPref prev)) with ⟨k, hk⟩
      have hgt : prev < k := by
        apply Classical.byContradiction; intro hle
        have h1 := hle_pref prev k (by omega)
        have h2 : maxPref prev ≤ max B (maxPref prev) := Nat.le_max_right _ _
        omega
      exact ⟨k, hgt, by have : B ≤ max B (maxPref prev) := Nat.le_max_left _ _; omega⟩
    let idx : Nat → Nat := fun r =>
      Nat.rec (motive := fun _ => Nat) (Classical.choose (hunb 0))
        (fun r' prev => Classical.choose (hexNext prev (r' + 1))) r
    have hidx_cnt : ∀ r, r < countTrue A (m (idx r)) (m (idx r + 1)) := by
      intro r; cases r with
      | zero => exact Classical.choose_spec (hunb 0)
      | succ r' => exact (Classical.choose_spec (hexNext (idx r') (r' + 1))).2
    have hidx_step : ∀ r, idx r < idx (r + 1) :=
      fun r => (Classical.choose_spec (hexNext (idx r) (r + 1))).1
    have hidx_mono : ∀ r1 r2, r1 < r2 → idx r1 < idx r2 := by
      intro r1 r2 h12; induction r2 with
      | zero => omega
      | succ r2 ih =>
        by_cases heq : r1 = r2
        · subst heq; exact hidx_step r1
        · exact Nat.lt_trans (ih (by omega)) (hidx_step r2)
    have hidx_ge : ∀ r, r ≤ idx r := by
      intro r; induction r with
      | zero => exact Nat.zero_le _
      | succ r ih => have := hidx_step r; omega
    let S : Nat → Bool := fun t => if ∃ r, t = m (idx r) then true else false
    have hS_iff : ∀ t, S t = true ↔ ∃ r, t = m (idx r) := by
      intro t; dsimp only [S]; split
      · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
      · rename_i h; exact ⟨fun hc => Bool.noConfusion hc, fun hex => absurd hex h⟩
    have hS_mk : ∀ k, S (m k) = true ↔ ∃ r, k = idx r := by
      intro k; rw [hS_iff]
      constructor
      · rintro ⟨r, hr⟩
        refine ⟨r, ?_⟩
        rcases Nat.lt_trichotomy k (idx r) with hlt | heq | hgt
        · have := selStarts_strictMono hm k (idx r) hlt; omega
        · exact heq
        · have := selStarts_strictMono hm (idx r) k hgt; omega
      · rintro ⟨r, rfl⟩; exact ⟨r, rfl⟩
    let posOf (i r : Nat) : Nat :=
      let k := idx r
      let cnt := countTrue A (m k) (m (k + 1))
      nthTrueLen A (m k) (m (k + 1) - m k) (Nat.min i (cnt - 1))
    let f : Nat → Nat → Bool := fun i t => if ∃ r, t = posOf i r then true else false
    have hf_iff : ∀ i t, f i t = true ↔ ∃ r, t = posOf i r := by
      intro i t; dsimp only [f]; split
      · rename_i h; exact ⟨fun _ => h, fun _ => rfl⟩
      · rename_i h; exact ⟨fun hc => Bool.noConfusion hc, fun hex => absurd hex h⟩
    have hpos_spec : ∀ i r, m (idx r) ≤ posOf i r ∧ posOf i r < m (idx r + 1) ∧ A (posOf i r) = true := by
      intro i r
      have hcnt : 0 < countTrue A (m (idx r)) (m (idx r + 1)) := by have := hidx_cnt r; omega
      have hrlt : Nat.min i (countTrue A (m (idx r)) (m (idx r + 1)) - 1) <
          countTrueLen A (m (idx r)) (m (idx r + 1) - m (idx r)) := by
        dsimp only [countTrue] at hcnt ⊢
        have h1 : Nat.min i (countTrueLen A (m (idx r)) (m (idx r + 1) - m (idx r)) - 1) ≤
            countTrueLen A (m (idx r)) (m (idx r + 1) - m (idx r)) - 1 := Nat.min_le_right _ _
        exact Nat.lt_of_le_of_lt h1 (Nat.sub_lt hcnt (by decide))
      have hsp := nthTrueLen_spec A (m (idx r)) (m (idx r + 1) - m (idx r)) _ hrlt
      have hlt := hm.1 (idx r)
      dsimp only [posOf]
      exact ⟨hsp.1, by omega, hsp.2.2⟩
    have hf_clique : ∀ i j, i < j →
        selLimNBA.Accepts (fun t => (M t, A t, S t)) (pairTracks (f i) (f j)) := by
      intro i j hij
      rw [selLimNBA_accepts_iff]
      refine ⟨m, hm, ?_, ?_, ?_, ?_, ⟨idx j, ?_⟩⟩
      · intro t hSt
        rcases (hS_iff t).mp hSt with ⟨r, rfl⟩
        exact (hm.2 _).mpr ⟨idx r, rfl⟩
      · intro t
        exact ⟨idx t, hidx_ge t, (hS_mk (idx t)).mpr ⟨t, rfl⟩⟩
      · intro p hp
        have hne : ∀ c, f c p = false := by
          intro c; cases hfc : f c p; rfl
          rcases (hf_iff c p).mp hfc with ⟨r, rfl⟩
          have hs := (hpos_spec c r).1
          have hle : m 0 ≤ m (idx r) := by
            cases h0 : idx r with
            | zero => exact Nat.le_refl _
            | succ n' => exact Nat.le_of_lt (selStarts_strictMono hm 0 (n' + 1) (Nat.zero_lt_succ _))
          omega
        exact ⟨hne i, hne j⟩
      · intro k
        by_cases hSk : S (m k) = true
        · rw [ite_pos hSk]
          rcases (hS_mk k).mp hSk with ⟨r, rfl⟩
          have huniq_c : ∀ c, HasUniqueInA A (f c) (m (idx r)) (m (idx r + 1)) := by
            intro c
            have hsp := hpos_spec c r
            refine ⟨posOf c r, hsp.1, hsp.2.1, hsp.2.2, (hf_iff c _).mpr ⟨r, rfl⟩, ?_⟩
            intro q hq1 hq2 hqc
            rcases (hf_iff c q).mp hqc with ⟨r', rfl⟩
            have hsp' := hpos_spec c r'
            rcases Nat.lt_trichotomy r' r with hlt | heq | hgt
            · have hle : m (idx r' + 1) ≤ m (idx r) := selStarts_mono hm _ _ (hidx_mono r' r hlt)
              omega
            · subst heq; rfl
            · have hle : m (idx r + 1) ≤ m (idx r') := selStarts_mono hm _ _ (hidx_mono r r' hgt)
              omega
          exact ⟨huniq_c i, huniq_c j⟩
        · rw [ite_neg hSk]
          intro p hp1 hp2
          have hne : ∀ c, f c p = false := by
            intro c; cases hfc : f c p; rfl
            rcases (hf_iff c p).mp hfc with ⟨r, rfl⟩
            have hsp := hpos_spec c r
            rcases Nat.lt_trichotomy (idx r) k with hlt | heq | hgt
            · have hle : m (idx r + 1) ≤ m k := selStarts_mono hm _ _ hlt
              omega
            · exact absurd ((hS_mk k).mpr ⟨r, heq.symm⟩) hSk
            · have hle : m (k + 1) ≤ m (idx r) := selStarts_mono hm _ _ hgt
              omega
          exact ⟨hne i, hne j⟩
      · intro k hk hSk px py ⟨hpx1, hpx2, hpxt⟩ ⟨hpy1, hpy2, hpyt⟩
        rcases (hS_mk k).mp hSk with ⟨r, rfl⟩
        have hrge : j ≤ r := by
          apply Classical.byContradiction; intro hlt
          have := hidx_mono r j (by omega); omega
        have hpxeq : px = posOf i r := by
          rcases (hf_iff i px).mp hpxt with ⟨r', rfl⟩
          have hsp' := hpos_spec i r'
          rcases Nat.lt_trichotomy r' r with hlt | heq | hgt
          · have hle : m (idx r' + 1) ≤ m (idx r) := selStarts_mono hm _ _ (hidx_mono r' r hlt)
            omega
          · subst heq; rfl
          · have hle : m (idx r + 1) ≤ m (idx r') := selStarts_mono hm _ _ (hidx_mono r r' hgt)
            omega
        have hpyeq : py = posOf j r := by
          rcases (hf_iff j py).mp hpyt with ⟨r', rfl⟩
          have hsp' := hpos_spec j r'
          rcases Nat.lt_trichotomy r' r with hlt | heq | hgt
          · have hle : m (idx r' + 1) ≤ m (idx r) := selStarts_mono hm _ _ (hidx_mono r' r hlt)
            omega
          · subst heq; rfl
          · have hle : m (idx r + 1) ≤ m (idx r') := selStarts_mono hm _ _ (hidx_mono r r' hgt)
            omega
        rw [hpxeq, hpyeq]
        have hcnt := hidx_cnt r
        dsimp only [posOf, countTrue] at hcnt ⊢
        have hmi : Nat.min i (countTrueLen A (m (idx r)) (m (idx r + 1) - m (idx r)) - 1) = i :=
          Nat.min_eq_left (by omega)
        have hmj : Nat.min j (countTrueLen A (m (idx r)) (m (idx r + 1) - m (idx r)) - 1) = j :=
          Nat.min_eq_left (by omega)
        rw [hmi, hmj]
        exact nthTrueLen_strictMono A (m (idx r)) (m (idx r + 1) - m (idx r)) hij (by omega)
    refine ⟨S, f, ?_, hf_clique⟩
    intro i j heq
    rcases Nat.lt_trichotomy i j with hlt | hsame | hgt
    · have hacc := (selLimNBA_accepts_iff M A S (f i) (f j)).mp (hf_clique i j hlt)
      rw [heq] at hacc
      exact absurd hacc (selLimRel_irrefl M A S (f j))
    · exact hsame
    · have hacc := (selLimNBA_accepts_iff M A S (f j) (f i)).mp (hf_clique j i hgt)
      rw [heq] at hacc
      exact absurd hacc (selLimRel_irrefl M A S (f j))

end AutoQuant
