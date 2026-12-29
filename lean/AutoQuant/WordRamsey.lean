import AutoQuant.Combinatorics

/-!
# Part I: Word-Automatic Structures with Ramsey Quantifiers

Formalization of:
1. **Lemma I.2**: Prenex reduction and semantic equivalences for `∃∞` and `∃^ram`
   (finiteness collapse, distribution over `∧` and `∨`, dummy-variable subsumption of `∃∞`,
   and undirected-vs-directed Ramsey equivalence).
2. **Lemma I.3**: The Prefix-Synchronized Ramsey Lemma for word-regular relations —
   exact soundness, completeness, and synchronicity preservation with the **same**
   state set `Q`.
-/

namespace AutoQuant

/-! ## 1. Lemma I.2: Ramsey and Infinity Quantifier Semantics & Prenex Rules -/

/-- Infinity quantifier `∃∞ x : P x`. -/
def ExistsInf (U : Type u) (P : U → Prop) : Prop :=
  ∃ u : Nat → U, Function.Injective u ∧ ∀ i, P (u i)

/-- Directed Ramsey quantifier `∃^ram x, y : R x y`. -/
def ExistsRam (U : Type u) (R : U → U → Prop) : Prop :=
  ∃ u : Nat → U, Function.Injective u ∧ ∀ i j, i < j → R (u i) (u j)

/-- Undirected Ramsey quantifier `∃^ram_u x, y : R x y`. -/
def ExistsRamUndir (U : Type u) (R : U → U → Prop) : Prop :=
  ∃ u : Nat → U, Function.Injective u ∧ ∀ i j, i ≠ j → R (u i) (u j)

/-- A universe `U` is infinite if it admits an injection from `Nat`. -/
def InfiniteUniverse (U : Type u) : Prop :=
  ∃ u : Nat → U, Function.Injective u

/-- Lemma I.2(1): On any finite universe, `∃∞` is identically false. -/
theorem existsInf_false_of_finType {U : Type u} [FinType U] (P : U → Prop) :
    ¬ ExistsInf U P := by
  rintro ⟨u, hinj, _⟩
  exact not_injective_of_finType u hinj

/-- Lemma I.2(1): On any finite universe, `∃^ram` is identically false. -/
theorem existsRam_false_of_finType {U : Type u} [FinType U] (R : U → U → Prop) :
    ¬ ExistsRam U R := by
  rintro ⟨u, hinj, _⟩
  exact not_injective_of_finType u hinj

/-- Remark: Undirected Ramsey quantifier reduces linearly to directed Ramsey quantifier. -/
theorem existsRamUndir_iff_existsRam {U : Type u} (R : U → U → Prop) :
    ExistsRamUndir U R ↔ ExistsRam U (fun x y => R x y ∧ R y x) := by
  constructor
  · rintro ⟨u, hinj, h⟩
    exact ⟨u, hinj, fun i j hij => ⟨h i j (Nat.ne_of_lt hij), h j i (Nat.ne_of_gt hij)⟩⟩
  · rintro ⟨u, hinj, h⟩
    refine ⟨u, hinj, fun i j hij => ?_⟩
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact (h i j hlt).1
    · exact absurd heq hij
    · exact (h j i hgt).2

/-- Remark: `∃^ram` with an unused second variable coincides with `∃∞`. -/
theorem existsRam_dummy_iff_existsInf {U : Type u} (P : U → Prop) :
    ExistsRam U (fun x _ => P x) ↔ ExistsInf U P := by
  constructor
  · rintro ⟨u, hinj, h⟩
    exact ⟨u, hinj, fun i => h i (i + 1) (Nat.lt_succ_self i)⟩
  · rintro ⟨u, hinj, h⟩
    exact ⟨u, hinj, fun i _ _ => h i⟩

/-- Lemma I.2(2): Distribution of `∃^ram` over conjunction with a closed side formula. -/
theorem existsRam_and_right {U : Type u} (R : U → U → Prop) (β : Prop) :
    (ExistsRam U R ∧ β) ↔ ExistsRam U (fun x y => R x y ∧ β) := by
  constructor
  · rintro ⟨⟨u, hinj, hR⟩, hβ⟩
    exact ⟨u, hinj, fun i j hij => ⟨hR i j hij, hβ⟩⟩
  · rintro ⟨u, hinj, h⟩
    exact ⟨⟨u, hinj, fun i j hij => (h i j hij).1⟩, (h 0 1 (Nat.lt_succ_self 0)).2⟩

/-- Lemma I.2(2): Distribution of `∃^ram` over disjunction on an infinite universe. -/
theorem existsRam_or_right {U : Type u} (hU : InfiniteUniverse U) (R : U → U → Prop) (β : Prop) :
    (ExistsRam U R ∨ β) ↔ ExistsRam U (fun x y => R x y ∨ β) := by
  constructor
  · intro h
    rcases h with ⟨u, hinj, hR⟩ | hβ
    · exact ⟨u, hinj, fun i j hij => Or.inl (hR i j hij)⟩
    · rcases hU with ⟨u, hinj⟩
      exact ⟨u, hinj, fun _ _ _ => Or.inr hβ⟩
  · rintro ⟨u, hinj, h⟩
    by_cases hβ : β
    · exact Or.inr hβ
    · left
      refine ⟨u, hinj, fun i j hij => ?_⟩
      rcases h i j hij with hR | hβ'
      · exact hR
      · exact absurd hβ' hβ

/-- Lemma I.2(2): Distribution of `∃∞` over conjunction and disjunction. -/
theorem existsInf_and_right {U : Type u} (P : U → Prop) (β : Prop) :
    (ExistsInf U P ∧ β) ↔ ExistsInf U (fun x => P x ∧ β) := by
  constructor
  · rintro ⟨⟨u, hinj, hP⟩, hβ⟩
    exact ⟨u, hinj, fun i => ⟨hP i, hβ⟩⟩
  · rintro ⟨u, hinj, h⟩
    exact ⟨⟨u, hinj, fun i => (h i).1⟩, (h 0).2⟩

theorem existsInf_or_right {U : Type u} (hU : InfiniteUniverse U) (P : U → Prop) (β : Prop) :
    (ExistsInf U P ∨ β) ↔ ExistsInf U (fun x => P x ∨ β) := by
  constructor
  · intro h
    rcases h with ⟨u, hinj, hP⟩ | hβ
    · exact ⟨u, hinj, fun i => Or.inl (hP i)⟩
    · rcases hU with ⟨u, hinj⟩
      exact ⟨u, hinj, fun _ => Or.inr hβ⟩
  · rintro ⟨u, hinj, h⟩
    by_cases hβ : β
    · exact Or.inr hβ
    · left
      refine ⟨u, hinj, fun i => ?_⟩
      rcases h i with hP | hβ'
      · exact hP
      · exact absurd hβ' hβ

/-! ## 2. Synchronous Multi-Tape Word Automata and Convolution -/

/-- A non-all-padding letter predicate for `m`-tape synchronous automata:
    for `m = 0`, no letter is valid (`False`), so `L(M) ⊆ {[]}`;
    for `m ≥ 1`, at least one track carries a non-`⋄` symbol from `Γ`. -/
def ValidLetter {Γ : Type u} {m : Nat} (a : Fin m → Option Γ) : Prop :=
  ∃ i : Fin m, a i ≠ none

/-- Append two coordinates `(x, y)` to a `k`-tuple `z : Fin k → α`. -/
def snoc2 {α : Type u} {k : Nat} (z : Fin k → α) (x y : α) : Fin (k + 2) → α :=
  fun i =>
    if h1 : i.val < k then z ⟨i.val, h1⟩
    else if i.val = k then x
    else y

/-- Maximum length of a finite tuple of words `ws : Fin m → List Γ`. -/
def maxLen {Γ : Type u} : {m : Nat} → (Fin m → List Γ) → Nat
  | 0, _ => 0
  | m + 1, ws => max (maxLen (fun i : Fin m => ws ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                     (ws ⟨m, Nat.lt_succ_self m⟩).length

theorem le_maxLen {Γ : Type u} :
    ∀ {m : Nat} (ws : Fin m → List Γ) (i : Fin m), (ws i).length ≤ maxLen ws
  | 0, _, i => absurd i.isLt (Nat.not_lt_zero _)
  | m + 1, ws, i => by
    dsimp only [maxLen]
    by_cases h : i.val < m
    · have h1 := le_maxLen (fun j : Fin m => ws ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, h⟩
      exact Nat.le_trans h1 (Nat.le_max_left _ _)
    · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      subst heq
      exact Nat.le_max_right _ _

theorem maxLen_le {Γ : Type u} :
    ∀ {m : Nat} (ws : Fin m → List Γ) (L : Nat), (∀ i, (ws i).length ≤ L) → maxLen ws ≤ L
  | 0, _, _, _ => Nat.zero_le _
  | m + 1, ws, L, h => by
    dsimp only [maxLen]
    exact Nat.max_le.mpr
      ⟨maxLen_le (fun j : Fin m => ws ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) L (fun j => h _),
       h ⟨m, Nat.lt_succ_self m⟩⟩

theorem maxLen_snoc2 {Γ : Type u} {k : Nat} (z : Fin k → List Γ) (u v : List Γ) :
    maxLen (snoc2 z u v) = max (max (maxLen z) u.length) v.length := by
  apply Nat.le_antisymm
  · apply maxLen_le
    intro i
    dsimp only [snoc2]
    by_cases h1 : i.val < k
    · rw [dite_eq_left h1]
      exact Nat.le_trans (Nat.le_trans (le_maxLen z ⟨i.val, h1⟩) (Nat.le_max_left _ _)) (Nat.le_max_left _ _)
    · rw [dite_eq_right h1]
      by_cases h2 : i.val = k
      · rw [ite_eq_left h2]
        exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      · rw [ite_eq_right h2]
        exact Nat.le_max_right _ _
  · apply Nat.max_le.mpr
    constructor
    · apply Nat.max_le.mpr
      constructor
      · apply maxLen_le
        intro i
        have h := le_maxLen (snoc2 z u v) ⟨i.val, by omega⟩
        simpa [snoc2, i.isLt] using h
      · have h := le_maxLen (snoc2 z u v) ⟨k, by omega⟩
        have hnk : ¬ (k < k) := Nat.lt_irrefl k
        simpa [snoc2, hnk] using h
    · have h := le_maxLen (snoc2 z u v) ⟨k + 1, by omega⟩
      have h1 : ¬ (k + 1 < k) := by omega
      have h2 : ¬ (k + 1 = k) := by omega
      simpa [snoc2, h1, h2] using h

/-- Synchronous convolution `⊗(w_1, ..., w_m)` of `m` words over `Γ`, padded with `none` (`⋄`). -/
def conv {Γ : Type u} {m : Nat} (ws : Fin m → List Γ) : List (Fin m → Option Γ) :=
  (List.range (maxLen ws)).map fun t => fun i => (ws i)[t]?

theorem conv_length {Γ : Type u} {m : Nat} (ws : Fin m → List Γ) :
    (conv ws).length = maxLen ws := by
  simp [conv]

theorem conv_getElem {Γ : Type u} {m : Nat} (ws : Fin m → List Γ)
    {n : Nat} (hn : n < (conv ws).length) (i : Fin m) :
    ((conv ws)[n]'hn) i = (ws i)[n]? := by
  have h1 : (conv ws)[n]? = some (fun j => (ws j)[n]?) := by
    rw [conv, List.getElem?_map, List.getElem?_range (by simpa [conv_length] using hn)]
    rfl
  rw [List.getElem?_eq_getElem hn] at h1
  exact congrFun (Option.some.inj h1) i

theorem conv_validLetters {Γ : Type u} {m : Nat} (ws : Fin m → List Γ) :
    ∀ a ∈ conv ws, ValidLetter a := by
  intro a ha
  dsimp only [conv] at ha
  rw [List.mem_map] at ha
  rcases ha with ⟨t, ht, rfl⟩
  rw [List.mem_range] at ht
  exact Classical.byContradiction fun hnone => by
    have hall : ∀ i : Fin m, (ws i).length ≤ t := fun i =>
      Classical.byContradiction fun hlt => by
        have hlt' : t < (ws i).length := Nat.lt_of_not_ge hlt
        apply hnone
        refine ⟨i, ?_⟩
        dsimp only
        rw [List.getElem?_eq_getElem hlt']
        exact Option.some_ne_none _
    have hle : maxLen ws ≤ t := maxLen_le ws t hall
    omega

/-- Overlay two equal-length words `(w, w)` onto tracks `k` and `k+1` of a `k`-tape word `win`. -/
def overlayDiag {Γ : Type u} {k : Nat} :
    List (Fin k → Option Γ) → List Γ → List (Fin (k + 2) → Option Γ)
  | [], [] => []
  | a :: as, c :: cs => snoc2 a (some c) (some c) :: overlayDiag as cs
  | _, _ => []

theorem overlayDiag_length {Γ : Type u} {k : Nat} :
    ∀ (as : List (Fin k → Option Γ)) (bs : List Γ),
      as.length = bs.length → (overlayDiag as bs).length = as.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: as, _ :: bs, h => by
    simp only [overlayDiag, List.length_cons] at h ⊢
    rw [overlayDiag_length as bs (Nat.succ.inj h)]

theorem overlayDiag_getElem? {Γ : Type u} {k : Nat} :
    ∀ (as : List (Fin k → Option Γ)) (bs : List Γ) (n : Nat)
      (heq : as.length = bs.length) (h : n < as.length),
      (overlayDiag as bs)[n]? =
        some (snoc2 (as[n]'h) (some (bs[n]'(heq ▸ h))) (some (bs[n]'(heq ▸ h))))
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, heq, _ => by simp at heq
  | _ :: _, _ :: _, 0, _, _ => by simp [overlayDiag]
  | _ :: as, _ :: bs, n + 1, heq, h => by
    simp only [overlayDiag, List.getElem?_cons_succ]
    exact overlayDiag_getElem? as bs n (Nat.succ.inj heq) (Nat.lt_of_succ_lt_succ h)

/-- Pad two suffix words `(s, t)` with empty words on the first `k` tracks. -/
def padEmpty {Γ : Type u} (k : Nat) (s t : List Γ) : Fin (k + 2) → List Γ :=
  snoc2 (fun _ : Fin k => []) s t

theorem maxLen_empty {Γ : Type u} (k : Nat) :
    maxLen (fun _ : Fin k => ([] : List Γ)) = 0 := by
  apply Nat.le_antisymm
  · exact maxLen_le _ 0 (fun _ => Nat.le_refl 0)
  · exact Nat.zero_le _

/-- Key algebraic identity: if `|w| = maxLen z`, then
    `⊗(z, w ++ s, w ++ t) = overlayDiag (⊗ z) w ++ ⊗(ε^k, s, t)`. -/
theorem conv_append_prefix {Γ : Type u} {k : Nat}
    (z : Fin k → List Γ) (w s t : List Γ) (hw : w.length = maxLen z) :
    conv (snoc2 z (w ++ s) (w ++ t)) =
      overlayDiag (conv z) w ++ conv (padEmpty k s t) := by
  have hmaxL : maxLen (snoc2 z (w ++ s) (w ++ t)) = w.length + max s.length t.length := by
    rw [maxLen_snoc2, ← hw, List.length_append, List.length_append]
    omega
  have hmaxR : maxLen (padEmpty k s t) = max s.length t.length := by
    dsimp only [padEmpty]
    rw [maxLen_snoc2, maxLen_empty]
    omega
  have hlenEq : (conv (snoc2 z (w ++ s) (w ++ t))).length =
      (overlayDiag (conv z) w ++ conv (padEmpty k s t)).length := by
    rw [conv_length, hmaxL, List.length_append,
        overlayDiag_length (conv z) w (by rw [conv_length, hw]),
        conv_length, conv_length, hmaxR, hw]
  apply List.ext_getElem?
  intro n
  by_cases hn : n < w.length + max s.length t.length
  · rw [conv, List.getElem?_map, List.getElem?_range (by rw [hmaxL]; exact hn)]
    simp only [Option.map_some]
    have hconvLen : (overlayDiag (conv z) w).length = w.length := by
      rw [overlayDiag_length (conv z) w (by rw [conv_length, hw]), conv_length, hw]
    by_cases hnw : n < w.length
    · rw [List.getElem?_append_left (by omega)]
      have hconvLt : n < (conv z).length := by rw [conv_length, ← hw]; exact hnw
      rw [overlayDiag_getElem? (conv z) w n (by rw [conv_length, hw]) hconvLt]
      congr 1
      funext i
      dsimp only [snoc2]
      by_cases h1 : i.val < k
      · rw [dite_eq_left h1, dite_eq_left h1, conv_getElem z hconvLt]
      · rw [dite_eq_right h1, dite_eq_right h1]
        by_cases h2 : i.val = k
        · rw [ite_eq_left h2, ite_eq_left h2, List.getElem?_append_left hnw, List.getElem?_eq_getElem hnw]
        · rw [ite_eq_right h2, ite_eq_right h2, List.getElem?_append_left hnw, List.getElem?_eq_getElem hnw]
    · rw [List.getElem?_append_right (by omega)]
      rw [hconvLen, conv, List.getElem?_map, List.getElem?_range (by rw [hmaxR]; omega)]
      simp only [Option.map_some]
      congr 1
      funext i
      dsimp only [snoc2, padEmpty]
      by_cases h1 : i.val < k
      · rw [dite_eq_left h1, dite_eq_left h1]
        have hle : (z ⟨i.val, h1⟩).length ≤ n := Nat.le_trans (le_maxLen z _) (by omega)
        rw [List.getElem?_eq_none hle]
        simp
      · rw [dite_eq_right h1, dite_eq_right h1]
        by_cases h2 : i.val = k
        · rw [ite_eq_left h2, ite_eq_left h2, List.getElem?_append_right (by omega)]
        · rw [ite_eq_right h2, ite_eq_right h2, List.getElem?_append_right (by omega)]
  · have h1 : (conv (snoc2 z (w ++ s) (w ++ t))).length ≤ n := by rw [conv_length, hmaxL]; omega
    have h2 : (overlayDiag (conv z) w ++ conv (padEmpty k s t)).length ≤ n := by omega
    rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]

/-- Extract the `i`-th track of a `k`-tape word by stripping `none`s via `filterMap`. -/
def projectTrack {Γ : Type u} {m : Nat} (w : List (Fin m → Option Γ)) (i : Fin m) : List Γ :=
  w.filterMap (fun a => a i)

theorem projectTrack_conv {Γ : Type u} {m : Nat} (ws : Fin m → List Γ) (i : Fin m) :
    projectTrack (conv ws) i = ws i := by
  have hle : (ws i).length ≤ maxLen ws := le_maxLen ws i
  suffices h : ∀ (N : Nat) (l : List Γ), l.length ≤ N →
      ((List.range N).map (fun t => l[t]?)).filterMap id = l by
    dsimp only [projectTrack, conv]
    rw [List.filterMap_map]
    simpa [Function.comp_def] using h (maxLen ws) (ws i) hle
  intro N
  induction N with
  | zero =>
    intro l hl
    cases l with
    | nil => rfl
    | cons _ _ => simp at hl
  | succ N ih =>
    intro l hl
    rw [List.range_succ, List.map_append, List.filterMap_append]
    simp only [List.map_singleton, List.filterMap_cons, List.filterMap_nil, id_eq]
    by_cases hlt : N < l.length
    · have hlen : l.length = N + 1 := by omega
      have hdrop : l.take N ++ [l[N]'hlt] = l := by
        have := List.take_append_drop N l
        have hdropEq : l.drop N = [l[N]'hlt] := by
          apply List.ext_getElem?
          intro j
          cases j with
          | zero => simp [List.getElem?_drop, List.getElem?_eq_getElem hlt]
          | succ j =>
            simp only [List.getElem?_drop, List.getElem?_cons_succ, List.getElem?_nil]
            exact List.getElem?_eq_none (by omega)
        rw [hdropEq] at this
        exact this
      have htakeLen : (l.take N).length ≤ N := by rw [List.length_take]; omega
      have hmapEq : (List.range N).map (fun t => l[t]?) = (List.range N).map (fun t => (l.take N)[t]?) := by
        apply List.map_congr_left
        intro t ht
        rw [List.mem_range] at ht
        rw [List.getElem?_take_of_lt ht]
      rw [hmapEq, ih (l.take N) htakeLen, List.getElem?_eq_getElem hlt]
      simpa using hdrop
    · have hleN : l.length ≤ N := by omega
      rw [List.getElem?_eq_none hleN, ih l hleN]
      simp

/-- If `overlayDiag win w ++ conv (padEmpty k s t)` is a valid convolution `conv ws`
    (with `w.length = win.length` and every letter of `win` a `ValidLetter`),
    then `win = conv z` where `z i = ws i` for `i < k`. -/
theorem overlayDiag_valid_of_conv {Γ : Type u} {k : Nat}
    (win : List (Fin k → Option Γ)) (w s t : List Γ) (hw : w.length = win.length)
    (hvalid : ∀ a ∈ win, ValidLetter a)
    (ws : Fin (k + 2) → List Γ)
    (hconv : overlayDiag win w ++ conv (padEmpty k s t) = conv ws) :
    win = conv (fun i : Fin k => ws ⟨i.val, by omega⟩) := by
  let z : Fin k → List Γ := fun i => ws ⟨i.val, by omega⟩
  have hlenO : (overlayDiag win w).length = win.length := overlayDiag_length win w hw.symm
  have hconv_len : win.length + maxLen (padEmpty k s t) = maxLen ws := by
    have hl := congrArg List.length hconv
    rw [List.length_append, hlenO, conv_length, conv_length] at hl
    exact hl
  have hget_lt : ∀ (n : Nat) (hn : n < win.length) (i : Fin k),
      (win[n]'hn) i = (z i)[n]? := by
    intro n hn i
    have h1 := congrArg (fun l => l[n]?) hconv
    rw [List.getElem?_append_left (by omega), overlayDiag_getElem? win w n hw.symm hn] at h1
    rw [conv, List.getElem?_map, List.getElem?_range (by omega)] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    have h2 := congrFun h1 ⟨i.val, by omega⟩
    simpa [snoc2, i.isLt, z] using h2
  have hmax_le : maxLen z ≤ win.length := by
    apply maxLen_le
    intro i
    exact Classical.byContradiction fun hgt => by
      have hlt : win.length < (z i).length := Nat.lt_of_not_ge hgt
      have hltM : win.length < maxLen ws := Nat.lt_of_lt_of_le hlt (le_maxLen ws ⟨i.val, by omega⟩)
      have h1 := congrArg (fun l => l[win.length]?) hconv
      rw [List.getElem?_append_right (by omega), hlenO, Nat.sub_self] at h1
      have hpadLt : 0 < maxLen (padEmpty k s t) := by omega
      simp only [conv, List.getElem?_map] at h1
      rw [List.getElem?_range hpadLt, List.getElem?_range hltM] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      have h2 := congrFun h1 ⟨i.val, by omega⟩
      simp only [padEmpty, snoc2, dite_eq_left i.isLt, List.getElem?_nil] at h2
      have hsome : (z i)[win.length]? = some ((z i)[win.length]'hlt) := List.getElem?_eq_getElem hlt
      dsimp only [z] at hsome
      rw [hsome] at h2
      exact nomatch h2
  have hlen_le : win.length ≤ maxLen z := by
    cases hwin : win.length with
    | zero => exact Nat.zero_le _
    | succ m =>
      have hm : m < win.length := by omega
      have hmem : win[m]'hm ∈ win := List.getElem_mem hm
      rcases hvalid (win[m]'hm) hmem with ⟨i, hi⟩
      rw [hget_lt m hm i] at hi
      have hlti : m < (z i).length :=
        Classical.byContradiction fun hge => hi (List.getElem?_eq_none (Nat.le_of_not_lt hge))
      have hle := le_maxLen z i
      omega
  have hmaxEq : maxLen z = win.length := Nat.le_antisymm hmax_le hlen_le
  change win = conv z
  apply List.ext_getElem?
  intro n
  by_cases hn : n < win.length
  · rw [List.getElem?_eq_getElem hn, conv, List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.some.injEq]
    funext i
    exact hget_lt n hn i
  · have hge1 : win.length ≤ n := Nat.le_of_not_lt hn
    have hge2 : (conv z).length ≤ n := by rw [conv_length, hmaxEq]; exact hge1
    rw [List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

/-! ## 3. Synchronous NFA & Lemma I.3 (Prefix-Synchronized Ramsey Lemma) -/

/-- Reachability relation `p --w--> q` for a transition relation `step`. -/
def nfaRun {A : Type u} {Q : Type v} (step : Q → A → Q → Prop) : Q → List A → Q → Prop
  | p, [], q => p = q
  | p, a :: w, q => ∃ r, step p a r ∧ nfaRun step r w q

theorem nfaRun_append {A : Type u} {Q : Type v} {step : Q → A → Q → Prop} :
    ∀ {w1 w2 : List A} {p q : Q},
      nfaRun step p (w1 ++ w2) q ↔ ∃ r, nfaRun step p w1 r ∧ nfaRun step r w2 q
  | [], w2, p, q => by
    constructor
    · intro h; exact ⟨p, rfl, h⟩
    · rintro ⟨r, rfl, h⟩; exact h
  | a :: w1, w2, p, q => by
    constructor
    · rintro ⟨s, hstep, hrun⟩
      rcases (nfaRun_append (w1 := w1) (w2 := w2)).mp hrun with ⟨r, h1, h2⟩
      exact ⟨r, ⟨s, hstep, h1⟩, h2⟩
    · rintro ⟨r, ⟨s, hstep, h1⟩, h2⟩
      exact ⟨s, hstep, (nfaRun_append (w1 := w1) (w2 := w2)).mpr ⟨r, h1, h2⟩⟩

/-- A synchronous `m`-tape NFA over alphabet `Γ` with state type `Q`. -/
structure SyncNFA (Γ : Type u) (Q : Type v) (m : Nat) where
  init : Q → Prop
  step : Q → (Fin m → Option Γ) → Q → Prop
  acc : Q → Prop
  step_valid : ∀ p a q, step p a q → ValidLetter a
  sync : ∀ w, (∃ q0 qF, init q0 ∧ acc qF ∧ nfaRun step q0 w qF) →
    ∃ ws : Fin m → List Γ, w = conv ws

/-- Acceptance of a word `w` by `M`. -/
def SyncNFA.Accepts {Γ : Type u} {Q : Type v} {m : Nat} (M : SyncNFA Γ Q m)
    (w : List (Fin m → Option Γ)) : Prop :=
  ∃ q0 qF, M.init q0 ∧ M.acc qF ∧ nfaRun M.step q0 w qF

/-- Suffix acceptance from state `q`: `q --w--> F`. -/
def SyncNFA.AcceptsFrom {Γ : Type u} {Q : Type v} {m : Nat} (M : SyncNFA Γ Q m)
    (q : Q) (w : List (Fin m → Option Γ)) : Prop :=
  ∃ qF, M.acc qF ∧ nfaRun M.step q w qF

/-- The 2-tape suffix relation `R_q` from Lemma I.3. -/
def suffixRel {Γ : Type u} {Q : Type v} {k : Nat} (M : SyncNFA Γ Q (k + 2))
    (q : Q) (s t : List Γ) : Prop :=
  M.AcceptsFrom q (conv (padEmpty k s t))

/-- Transition relation of `M'` in Lemma I.3 (same state type `Q`!). -/
def prefixRamseyStep {Γ : Type u} {Q : Type v} {k : Nat} (M : SyncNFA Γ Q (k + 2))
    (p : Q) (a : Fin k → Option Γ) (q : Q) : Prop :=
  ValidLetter a ∧ ∃ c : Γ, M.step p (snoc2 a (some c) (some c)) q

/-- Accepting states of `M'` in Lemma I.3. -/
def prefixRamseyAcc {Γ : Type u} {Q : Type v} {k : Nat} (M : SyncNFA Γ Q (k + 2))
    (q : Q) : Prop :=
  ExistsRam (List Γ) (suffixRel M q)

/-- Lifting a run of `prefixRamseyStep` to a diagonal overlay run of `M` (and valid letters). -/
theorem prefixRamseyRun_iff {Γ : Type u} {Q : Type v} {k : Nat} (M : SyncNFA Γ Q (k + 2)) :
    ∀ {win : List (Fin k → Option Γ)} {p q : Q},
      nfaRun (prefixRamseyStep M) p win q ↔
        (∀ a ∈ win, ValidLetter a) ∧
        ∃ w : List Γ, w.length = win.length ∧ nfaRun M.step p (overlayDiag win w) q
  | [], p, q => by
    constructor
    · intro h
      exact ⟨(fun _ hm => nomatch hm), [], rfl, h⟩
    · rintro ⟨_, w, hw, hrun⟩
      cases w with
      | nil => exact hrun
      | cons _ _ => simp at hw
  | a :: win, p, q => by
    constructor
    · rintro ⟨r, ⟨hva, c, hstep⟩, hrest⟩
      rcases (prefixRamseyRun_iff M (win := win)).mp hrest with ⟨hvw, w, hw, hrun⟩
      refine ⟨?_, c :: w, by simp [hw], ⟨r, hstep, hrun⟩⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hva
      · exact hvw x hmem
    · rintro ⟨hvalid, w, hw, hrun⟩
      cases w with
      | nil => simp at hw
      | cons c w =>
        rcases hrun with ⟨r, hstep, hrun'⟩
        have hva : ValidLetter a := hvalid a List.mem_cons_self
        have hvw : ∀ x ∈ win, ValidLetter x := fun x hx => hvalid x (List.mem_cons_of_mem a hx)
        have hrest := (prefixRamseyRun_iff M (win := win)).mpr ⟨hvw, w, Nat.succ.inj hw, hrun'⟩
        exact ⟨r, ⟨hva, c, hstep⟩, hrest⟩

/-- **Lemma I.3 (Construction + Synchronicity)**: The Prefix-Synchronized Ramsey NFA `M'`
    has the exact same state type `Q` and is automatically synchronous! -/
def prefixRamseyNFA {Γ : Type u} {Q : Type v} {k : Nat} (M : SyncNFA Γ Q (k + 2)) :
    SyncNFA Γ Q k where
  init := M.init
  step := prefixRamseyStep M
  acc := prefixRamseyAcc M
  step_valid := fun _ _ _ h => h.1
  sync := by
    rintro win ⟨q0, qStar, hinit, ⟨s, _, hclique⟩, hrun⟩
    rcases (prefixRamseyRun_iff M).mp hrun with ⟨hvalid, w, hw, hrunM⟩
    rcases hclique 0 1 (Nat.lt_succ_self 0) with ⟨qF, haccF, hrunSuf⟩
    have haccM : M.Accepts (overlayDiag win w ++ conv (padEmpty k (s 0) (s 1))) :=
      ⟨q0, qF, hinit, haccF, nfaRun_append.mpr ⟨qStar, hrunM, hrunSuf⟩⟩
    rcases M.sync _ haccM with ⟨ws, hconv⟩
    exact ⟨fun i => ws ⟨i.val, by omega⟩,
           overlayDiag_valid_of_conv win w (s 0) (s 1) hw hvalid ws hconv⟩

/-- **Lemma I.3 (Soundness & Completeness)**:
    For any synchronous `(k+2)`-tape NFA `M` over a finite alphabet `Γ` and finite state set `Q`,
    `prefixRamseyNFA M` (on the same state set `Q`) accepts `⊗ z` if and only if
    `∃^ram u, v : (z, u, v) ∈ R(M)`. -/
theorem prefixRamseyNFA_iff {Γ : Type u} {Q : Type v} [FinType Γ] [FinType Q] {k : Nat}
    (M : SyncNFA Γ Q (k + 2)) (z : Fin k → List Γ) :
    (prefixRamseyNFA M).Accepts (conv z) ↔
      ExistsRam (List Γ) (fun u v => M.Accepts (conv (snoc2 z u v))) := by
  constructor
  · -- Soundness (⇒)
    rintro ⟨q0, qStar, hinit, ⟨s, hinj, hclique⟩, hrun⟩
    rcases (prefixRamseyRun_iff M).mp hrun with ⟨_, w, hw, hrunM⟩
    have hwLen : w.length = maxLen z := by simpa [conv_length] using hw
    refine ⟨fun i => w ++ s i, fun i j hij => hinj (List.append_cancel_left hij), fun i j hij => ?_⟩
    rcases hclique i j hij with ⟨qF, haccF, hrunSuf⟩
    refine ⟨q0, qF, hinit, haccF, ?_⟩
    rw [conv_append_prefix z w (s i) (s j) hwLen]
    exact nfaRun_append.mpr ⟨qStar, hrunM, hrunSuf⟩
  · -- Completeness (⇐)
    rintro ⟨u, hinj, hclique⟩
    classical
    let L := maxLen z
    -- Step 1: Arbitrarily large indices have `(u n).length ≥ L` (only finitely many words have length < L).
    have hgeL : ∀ N, ∃ n ≥ N, L ≤ (u n).length := fun N =>
      Classical.byContradiction fun h => by
        have hall : ∀ n ≥ N, (u n).length < L := fun n hn =>
          Nat.lt_of_not_ge fun hge => h ⟨n, hn, hge⟩
        let enc : Nat → Fin L × (Fin L → Option Γ) := fun n =>
          (⟨(u (N + n)).length, hall (N + n) (Nat.le_add_right N n)⟩,
           fun i : Fin L => (u (N + n))[i.val]?)
        apply not_injective_of_finType enc
        intro a b hab
        have hlenEq : (u (N + a)).length = (u (N + b)).length :=
          congrArg (fun p => p.1.val) hab
        have hgetEq : ∀ i : Fin L, (u (N + a))[i.val]? = (u (N + b))[i.val]? :=
          fun i => congrFun (congrArg Prod.snd hab) i
        have huEq : u (N + a) = u (N + b) := by
          apply List.ext_getElem?
          intro t
          by_cases ht : t < L
          · exact hgetEq ⟨t, ht⟩
          · have ha : (u (N + a)).length ≤ t :=
              Nat.le_trans (Nat.le_of_lt (hall (N + a) (Nat.le_add_right N a))) (Nat.le_of_not_lt ht)
            have hb : (u (N + b)).length ≤ t := by omega
            rw [List.getElem?_eq_none ha, List.getElem?_eq_none hb]
        have hNab : N + a = N + b := hinj huEq
        omega
    rcases strictMono_of_unbounded (fun n => L ≤ (u n).length) hgeL with ⟨sub1, hsub1_mono, hsub1_ge⟩
    -- Step 2: Pigeonhole on the length-`L` prefix `(u (sub1 n)).take L`.
    let pref : Nat → {l : List Γ // l.length = L} := fun n =>
      ⟨(u (sub1 n)).take L, by rw [List.length_take, Nat.min_eq_left (hsub1_ge n)]⟩
    rcases pigeonhole_subseq pref with ⟨⟨w, hw⟩, sub2, hsub2_mono, hsub2_pref⟩
    let idx : Nat → Nat := fun n => sub1 (sub2 n)
    have hidx_mono : StrictMonoNat idx := hsub1_mono.comp hsub2_mono
    let s : Nat → List Γ := fun n => (u (idx n)).drop L
    have hu_split : ∀ n, u (idx n) = w ++ s n := by
      intro n
      have htake : (u (idx n)).take L = w := congrArg Subtype.val (hsub2_pref n)
      rw [← htake]
      exact (List.take_append_drop L (u (idx n))).symm
    have hs_inj : Function.Injective s := by
      intro a b hab
      have heq : u (idx a) = u (idx b) := by rw [hu_split a, hu_split b, hab]
      exact hidx_mono.inj a b (hinj heq)
    -- Step 3: Split accepting runs at length `L` and apply Infinite Ramsey Theorem `ramsey2`.
    have hsplit : ∀ a b, a < b →
        ∃ q0 qMid qF, M.init q0 ∧ M.acc qF ∧
          nfaRun M.step q0 (overlayDiag (conv z) w) qMid ∧
          nfaRun M.step qMid (conv (padEmpty k (s a) (s b))) qF := by
      intro a b hab
      rcases hclique (idx a) (idx b) (hidx_mono a b hab) with ⟨q0, qF, hinit, haccF, hrun⟩
      rw [hu_split a, hu_split b, conv_append_prefix z w (s a) (s b) hw] at hrun
      rcases nfaRun_append.mp hrun with ⟨qMid, h1, h2⟩
      exact ⟨q0, qMid, qF, hinit, haccF, h1, h2⟩
    rcases hsplit 0 1 (Nat.lt_succ_self 0) with ⟨_, qDef, _, _, _, _, _⟩
    let col : Nat → Nat → Q := fun a b =>
      if h : a < b then Classical.choose (Classical.choose_spec (hsplit a b h)) else qDef
    rcases ramsey2 col with ⟨qStar, sub3, hsub3_mono, hsub3_col⟩
    have h01 : sub3 0 < sub3 1 := hsub3_mono 0 1 (Nat.lt_succ_self 0)
    have hcol01 : col (sub3 0) (sub3 1) = qStar := hsub3_col 0 1 (Nat.lt_succ_self 0)
    dsimp only [col] at hcol01
    rw [dite_eq_left h01] at hcol01
    let ex01 := hsplit (sub3 0) (sub3 1) h01
    let q0 := Classical.choose ex01
    rcases Classical.choose_spec (Classical.choose_spec ex01) with ⟨qF01, hinit01, _, hrunPref, _⟩
    rw [hcol01] at hrunPref
    refine ⟨q0, qStar, hinit01, ?_, ?_⟩
    · refine ⟨fun i => s (sub3 i), fun i j hij => hsub3_mono.inj i j (hs_inj hij), fun i j hij => ?_⟩
      have hlt : sub3 i < sub3 j := hsub3_mono i j hij
      have hcolij : col (sub3 i) (sub3 j) = qStar := hsub3_col i j hij
      dsimp only [col] at hcolij
      rw [dite_eq_left hlt] at hcolij
      rcases Classical.choose_spec (Classical.choose_spec (hsplit (sub3 i) (sub3 j) hlt)) with
        ⟨qFij, _, haccFij, _, hrunSuf⟩
      rw [hcolij] at hrunSuf
      exact ⟨qFij, haccFij, hrunSuf⟩
    · exact (prefixRamseyRun_iff M).mpr ⟨conv_validLetters z, w, by simpa [conv_length] using hw, hrunPref⟩

end AutoQuant
