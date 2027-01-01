/-!
# Combinatorial Foundations for Automatic-Structure Quantifier Elimination

Self-contained (zero-Mathlib) Lean 4 formalization of:
1. Finite types (`FinType`) and standard instances (`Bool`, `Fin n`, `Option`, products,
   sums, finite functions `Fin k → α`, fixed-length lists).
2. Infinite and finite pigeonhole principles, strictly monotone extraction, and the
   constant-or-injective subsequence dichotomy (`const_or_inj_subseq`).
3. The infinite Ramsey theorem for pairs (`ramsey2`).
4. Sequential compactness of Cantor space `Nat → α` (`seq_compact`).
5. Countability, uncountability, Cantor's theorem, and countability of `EventuallyEq`
   equivalence classes over finite alphabets.
-/

namespace AutoQuant

/-- Strictly increasing function on `Nat`. -/
def StrictMonoNat (g : Nat → Nat) : Prop :=
  ∀ i j, i < j → g i < g j

theorem StrictMonoNat.ge_id {g : Nat → Nat} (hg : StrictMonoNat g) : ∀ n, n ≤ g n
  | 0 => Nat.zero_le _
  | n + 1 =>
    have h1 : n ≤ g n := hg.ge_id n
    have h2 : g n < g (n + 1) := hg n (n + 1) (Nat.lt_succ_self n)
    Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h1 h2)

theorem StrictMonoNat.comp {f g : Nat → Nat} (hf : StrictMonoNat f) (hg : StrictMonoNat g) :
    StrictMonoNat (fun n => f (g n)) :=
  fun _ _ h => hf _ _ (hg _ _ h)

theorem StrictMonoNat.inj {g : Nat → Nat} (hg : StrictMonoNat g) :
    ∀ i j, g i = g j → i = j := by
  intro i j hij
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd hij (Nat.ne_of_lt (hg i j h))
  · exact h
  · exact absurd hij.symm (Nat.ne_of_lt (hg j i h))

theorem StrictMonoNat.lt_iff {g : Nat → Nat} (hg : StrictMonoNat g) {i j : Nat} :
    g i < g j ↔ i < j := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact hlt
    · subst heq; exact absurd h (Nat.lt_irrefl _)
    · exact absurd (Nat.lt_trans h (hg j i hgt)) (Nat.lt_irrefl _)
  · exact hg i j

/-- Extract a strictly increasing sequence from an unbounded predicate on `Nat`. -/
theorem strictMono_of_unbounded (P : Nat → Prop) (h : ∀ N, ∃ n ≥ N, P n) :
    ∃ g : Nat → Nat, StrictMonoNat g ∧ ∀ n, P (g n) := by
  classical
  let step : Nat → Nat := fun N => Classical.choose (h N)
  have hstep_ge : ∀ N, N ≤ step N := fun N => (Classical.choose_spec (h N)).1
  have hstep_P : ∀ N, P (step N) := fun N => (Classical.choose_spec (h N)).2
  let g : Nat → Nat := Nat.rec (step 0) (fun _ prev => step (prev + 1))
  have hg_succ : ∀ n, g n < g (n + 1) := fun n =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (g n)) (hstep_ge (g n + 1))
  have hg_mono : StrictMonoNat g := by
    intro i j hij
    induction j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | heq
      · exact Nat.lt_trans (ih hlt) (hg_succ j)
      · subst heq; exact hg_succ i
  refine ⟨g, hg_mono, fun n => ?_⟩
  cases n with
  | zero => exact hstep_P 0
  | succ n => exact hstep_P (g n + 1)

/-! ## 1. Finite Types (`FinType`) -/

/-- A type equipped with a duplicate-free exhaustive finite list of elements,
    so `(FinType.elems (α := α)).length` equals the exact set cardinality `|α|`. -/
class FinType (α : Type u) where
  elems : List α
  complete : ∀ a : α, a ∈ elems
  nodup : elems.Nodup

theorem nodup_map_of_inj {α : Type u} {β : Type v} {f : α → β}
    (hinj : ∀ a1 a2, f a1 = f a2 → a1 = a2) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_map_of_inj hinj h.2⟩
    rcases List.mem_map.mp hmem with ⟨b, hb, hfab⟩
    exact h.1 (hinj b a hfab ▸ hb)

theorem nodup_append_of_disj {α : Type u} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a ∈ xs, a ∉ ys) :
    (xs ++ ys).Nodup :=
  List.nodup_append.mpr ⟨hx, hy, fun a ha _b hb hab => hdisj a ha (hab ▸ hb)⟩

theorem nodup_flatMap_of_disj {α : Type u} {β : Type v} {f : α → List β}
    (hf : ∀ a, (f a).Nodup)
    (hdisj : ∀ a1 a2, a1 ≠ a2 → ∀ b, b ∈ f a1 → b ∉ f a2) :
    ∀ {xs : List α}, xs.Nodup → (xs.flatMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.flatMap_cons]
    refine nodup_append_of_disj (hf a) (nodup_flatMap_of_disj hf hdisj h.2) (fun b hb hmem => ?_)
    rcases List.mem_flatMap.mp hmem with ⟨a', ha', hba'⟩
    exact hdisj a a' (fun heq => h.1 (heq ▸ ha')) b hb hba'

theorem nodup_filterMap_of_inj {α : Type u} {β : Type v} {f : α → Option β}
    (hinj : ∀ a1 a2 b, f a1 = some b → f a2 = some b → a1 = a2) :
    ∀ {xs : List α}, xs.Nodup → (xs.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: xs, h => by
    rw [List.nodup_cons] at h
    dsimp only [List.filterMap]
    cases hfa : f a with
    | none => exact nodup_filterMap_of_inj hinj h.2
    | some b =>
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, nodup_filterMap_of_inj hinj h.2⟩
      rcases List.mem_filterMap.mp hmem with ⟨a', ha', hfa'⟩
      exact h.1 (hinj a' a b hfa' hfa ▸ ha')

instance : FinType Unit where
  elems := [()]
  complete := fun () => by simp
  nodup := by simp

instance : FinType Empty where
  elems := []
  complete := fun e => nomatch e
  nodup := List.nodup_nil

instance : FinType Bool where
  elems := [false, true]
  complete := fun b => by cases b <;> simp
  nodup := by simp

def finList : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (finList n).map Fin.succ

theorem mem_finList : ∀ {n : Nat} (i : Fin n), i ∈ finList n
  | 0, i => absurd i.isLt (Nat.not_lt_zero _)
  | n + 1, ⟨0, _⟩ => by simp [finList]
  | n + 1, ⟨k + 1, hk⟩ => by
    simp only [finList, List.mem_cons, List.mem_map]
    right
    exact ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, mem_finList _, rfl⟩

theorem nodup_finList : ∀ n : Nat, (finList n).Nodup
  | 0 => List.nodup_nil
  | n + 1 => by
    rw [finList, List.nodup_cons]
    refine ⟨fun h => ?_, nodup_map_of_inj (fun _ _ heq => Fin.ext (Nat.succ.inj (congrArg Fin.val heq))) (nodup_finList n)⟩
    rcases List.mem_map.mp h with ⟨i, _, hi⟩
    have := congrArg Fin.val hi
    simp [Fin.succ] at this

instance (n : Nat) : FinType (Fin n) where
  elems := finList n
  complete := mem_finList
  nodup := nodup_finList n

instance [FinType α] : FinType (Option α) where
  elems := none :: (FinType.elems (α := α)).map some
  complete := fun x => by
    cases x with
    | none => simp
    | some a =>
      simp only [List.mem_cons, List.mem_map]
      right
      exact ⟨a, FinType.complete a, rfl⟩
  nodup := by
    rw [List.nodup_cons]
    refine ⟨fun h => ?_, nodup_map_of_inj (fun _ _ heq => Option.some.inj heq) FinType.nodup⟩
    rcases List.mem_map.mp h with ⟨_, _, hne⟩
    cases hne

instance [FinType α] [FinType β] : FinType (α × β) where
  elems := (FinType.elems (α := α)).flatMap fun a =>
    (FinType.elems (α := β)).map fun b => (a, b)
  complete := fun (a, b) => by
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨a, FinType.complete a, b, FinType.complete b, rfl⟩
  nodup :=
    nodup_flatMap_of_disj
      (fun a => nodup_map_of_inj (fun _ _ heq => (Prod.mk.inj heq).2) FinType.nodup)
      (fun a1 a2 hne b hb1 hb2 => by
        rcases List.mem_map.mp hb1 with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hb2 with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).1.symm)
      FinType.nodup

instance [FinType α] [FinType β] : FinType (α ⊕ β) where
  elems := (FinType.elems (α := α)).map Sum.inl ++ (FinType.elems (α := β)).map Sum.inr
  complete := fun x => by
    cases x with
    | inl a =>
      simp only [List.mem_append, List.mem_map]
      left; exact ⟨a, FinType.complete a, rfl⟩
    | inr b =>
      simp only [List.mem_append, List.mem_map]
      right; exact ⟨b, FinType.complete b, rfl⟩
  nodup :=
    nodup_append_of_disj
      (nodup_map_of_inj (fun _ _ heq => Sum.inl.inj heq) FinType.nodup)
      (nodup_map_of_inj (fun _ _ heq => Sum.inr.inj heq) FinType.nodup)
      (fun x hx hy => by
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨_, _, h⟩
        cases h)

/-- Finite enumeration of functions `Fin k → α`. -/
def finFunList {α : Type u} (as : List α) : (k : Nat) → List (Fin k → α)
  | 0 => [fun i => absurd i.isLt (Nat.not_lt_zero _)]
  | k + 1 =>
    as.flatMap fun a =>
      (finFunList as k).map fun f =>
        fun i : Fin (k + 1) =>
          if h : i.val = 0 then a else f ⟨i.val - 1, by omega⟩

theorem mem_finFunList {α : Type u} (as : List α) (has : ∀ a : α, a ∈ as) :
    ∀ {k : Nat} (f : Fin k → α), f ∈ finFunList as k
  | 0, f => by
    simp only [finFunList, List.mem_singleton]
    funext i
    exact absurd i.isLt (Nat.not_lt_zero _)
  | k + 1, f => by
    simp only [finFunList, List.mem_flatMap, List.mem_map]
    refine ⟨f ⟨0, Nat.zero_lt_succ k⟩, has _,
      fun j : Fin k => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩,
      mem_finFunList as has _, ?_⟩
    funext i
    by_cases h : i.val = 0
    · rw [dite_eq_left h]
      congr 1
      exact Fin.ext h.symm
    · rw [dite_eq_right h]
      dsimp only
      congr 1
      apply Fin.ext
      dsimp only
      omega

theorem nodup_finFunList {α : Type u} {as : List α} (hnd : as.Nodup) :
    ∀ k : Nat, (finFunList as k).Nodup
  | 0 => by simp [finFunList]
  | k + 1 =>
    nodup_flatMap_of_disj
      (fun a => nodup_map_of_inj (fun f1 f2 heq => by
        funext j
        have h := congrFun heq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        simpa using h) (nodup_finFunList hnd k))
      (fun a1 a2 hne g hg1 hg2 => by
        rcases List.mem_map.mp hg1 with ⟨f1, _, rfl⟩
        rcases List.mem_map.mp hg2 with ⟨f2, _, heq⟩
        have h0 := congrFun heq ⟨0, Nat.zero_lt_succ k⟩
        simp at h0
        exact hne h0.symm)
      hnd

instance {α : Type u} [FinType α] (k : Nat) : FinType (Fin k → α) where
  elems := finFunList (FinType.elems (α := α)) k
  complete := mem_finFunList (FinType.elems (α := α)) FinType.complete
  nodup := nodup_finFunList FinType.nodup k

/-- Finite enumeration of lists of exact length `L` over `α`. -/
def listOfLen {α : Type u} (as : List α) : (L : Nat) → List {l : List α // l.length = L}
  | 0 => [⟨[], rfl⟩]
  | L + 1 =>
    as.flatMap fun a =>
      (listOfLen as L).map fun ⟨l, hl⟩ => ⟨a :: l, by simp [hl]⟩

theorem mem_listOfLen {α : Type u} (as : List α) (has : ∀ a : α, a ∈ as) :
    ∀ {L : Nat} (x : {l : List α // l.length = L}), x ∈ listOfLen as L
  | 0, ⟨[], _⟩ => by simp [listOfLen]
  | 0, ⟨_ :: _, h⟩ => by simp at h
  | L + 1, ⟨[], h⟩ => by simp at h
  | L + 1, ⟨a :: l, h⟩ => by
    simp only [listOfLen, List.mem_flatMap, List.mem_map]
    have hl : l.length = L := by simpa using h
    exact ⟨a, has a, ⟨l, hl⟩, mem_listOfLen as has ⟨l, hl⟩, rfl⟩

theorem nodup_listOfLen {α : Type u} {as : List α} (hnd : as.Nodup) :
    ∀ L : Nat, (listOfLen as L).Nodup
  | 0 => by simp [listOfLen]
  | L + 1 =>
    nodup_flatMap_of_disj
      (fun a => nodup_map_of_inj (fun x1 x2 heq => by
        rcases x1 with ⟨l1, h1⟩; rcases x2 with ⟨l2, h2⟩
        have h := congrArg Subtype.val heq
        exact Subtype.ext (List.cons.inj h).2) (nodup_listOfLen hnd L))
      (fun a1 a2 hne x hx1 hx2 => by
        rcases List.mem_map.mp hx1 with ⟨⟨l1, _⟩, _, rfl⟩
        rcases List.mem_map.mp hx2 with ⟨⟨l2, _⟩, _, heq⟩
        have h := congrArg Subtype.val heq
        exact hne (List.cons.inj h).1.symm)
      hnd

instance {α : Type u} [FinType α] (L : Nat) : FinType {l : List α // l.length = L} where
  elems := listOfLen (FinType.elems (α := α)) L
  complete := mem_listOfLen (FinType.elems (α := α)) FinType.complete
  nodup := nodup_listOfLen FinType.nodup L

/-- Finite enumeration of subtypes `{x : α // P x}` via classical filtering. -/
noncomputable instance {α : Type u} [FinType α] (P : α → Prop) : FinType {x : α // P x} := by
  classical
  exact {
    elems := (FinType.elems (α := α)).filterMap fun a =>
      if h : P a then some ⟨a, h⟩ else none
    complete := fun ⟨a, ha⟩ => by
      simp only [List.mem_filterMap]
      exact ⟨a, FinType.complete a, by simp [ha]⟩
    nodup := nodup_filterMap_of_inj (fun a1 a2 b h1 h2 => by
      by_cases hp1 : P a1
      · simp [hp1] at h1
        by_cases hp2 : P a2
        · simp [hp2] at h2
          rw [← h1] at h2
          exact (congrArg Subtype.val h2).symm
        · simp [hp2] at h2
      · simp [hp1] at h1) FinType.nodup
  }

/-! ## 2. Pigeonhole Principles -/

/-- Infinite pigeonhole over a finite list `L`: if every `f n ∈ L`, some `a ∈ L` occurs
    for arbitrarily large `n`. -/
theorem pigeonhole_list {α : Type u} :
    ∀ (L : List α) (f : Nat → α), (∀ n, f n ∈ L) → ∃ a ∈ L, ∀ N, ∃ n ≥ N, f n = a
  | [], f, hf => absurd (hf 0) (by simp)
  | a :: L, f, hf => by
    by_cases ha : ∀ N, ∃ n ≥ N, f n = a
    · exact ⟨a, List.mem_cons_self, ha⟩
    · have ⟨N0, hN0⟩ : ∃ N0, ∀ n ≥ N0, f n ≠ a := by
        have := Classical.not_forall.mp ha
        rcases this with ⟨N0, h⟩
        exact ⟨N0, fun n hn heq => h ⟨n, hn, heq⟩⟩
      let f' : Nat → α := fun n => f (N0 + n)
      have hf' : ∀ n, f' n ∈ L := by
        intro n
        have hmem := hf (N0 + n)
        rcases List.mem_cons.mp hmem with heq | hmemL
        · exact absurd heq (hN0 (N0 + n) (Nat.le_add_right N0 n))
        · exact hmemL
      rcases pigeonhole_list L f' hf' with ⟨b, hbL, hb⟩
      refine ⟨b, List.mem_cons_of_mem a hbL, fun N => ?_⟩
      rcases hb N with ⟨n, hn, hfn⟩
      exact ⟨N0 + n, Nat.le_trans hn (Nat.le_add_left n N0), hfn⟩

/-- Infinite pigeonhole for any `FinType`. -/
theorem pigeonhole_nat {α : Type u} [FinType α] (f : Nat → α) :
    ∃ a : α, ∀ N, ∃ n ≥ N, f n = a := by
  rcases pigeonhole_list (FinType.elems (α := α)) f (fun n => FinType.complete (f n)) with
    ⟨a, _, ha⟩
  exact ⟨a, ha⟩

/-- Infinite pigeonhole returning a strictly increasing subsequence. -/
theorem pigeonhole_subseq {α : Type u} [FinType α] (f : Nat → α) :
    ∃ (a : α) (g : Nat → Nat), StrictMonoNat g ∧ ∀ n, f (g n) = a := by
  rcases pigeonhole_nat f with ⟨a, ha⟩
  rcases strictMono_of_unbounded (fun n => f n = a) ha with ⟨g, hg, hfg⟩
  exact ⟨a, g, hg, hfg⟩

/-- Helper for finite pigeonhole: a list of elements from `L` of length `> L.length`
    has a duplicate index. -/
theorem list_dup_of_lt_length {α : Type u} :
    ∀ (L : List α) {n : Nat} (f : Fin n → α),
      L.length < n → (∀ i, f i ∈ L) → ∃ i j : Fin n, i.val < j.val ∧ f i = f j
  | [], n, f, hn, hf => by
    have h0 : 0 < n := hn
    exact absurd (hf ⟨0, h0⟩) (by simp)
  | a :: L, n, f, hn, hf => by
    classical
    by_cases h2 : ∃ i j : Fin n, i.val < j.val ∧ f i = a ∧ f j = a
    · rcases h2 with ⟨i, j, hij, hi, hj⟩
      exact ⟨i, j, hij, hi.trans hj.symm⟩
    · by_cases h1 : ∃ i0 : Fin n, f i0 = a
      · rcases h1 with ⟨i0, hi0⟩
        have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hn
        have hn' : L.length < n - 1 := by
          simp only [List.length_cons] at hn
          omega
        let skip : Fin (n - 1) → Fin n := fun k =>
          if h : k.val < i0.val then ⟨k.val, by omega⟩
          else ⟨k.val + 1, by omega⟩
        have hskip_ne : ∀ k : Fin (n - 1), skip k ≠ i0 := by
          intro k heq
          dsimp [skip] at heq
          by_cases h : k.val < i0.val
          · rw [dite_eq_left h] at heq
            have : k.val = i0.val := congrArg Fin.val heq
            omega
          · rw [dite_eq_right h] at heq
            have : k.val + 1 = i0.val := congrArg Fin.val heq
            omega
        have hskip_mono : ∀ k1 k2 : Fin (n - 1), k1.val < k2.val → (skip k1).val < (skip k2).val := by
          intro k1 k2 hk
          dsimp [skip]
          by_cases h1' : k1.val < i0.val <;> by_cases h2' : k2.val < i0.val <;> simp [h1', h2'] <;> omega
        have hf' : ∀ k : Fin (n - 1), f (skip k) ∈ L := by
          intro k
          rcases List.mem_cons.mp (hf (skip k)) with heq | hmem
          · exfalso
            have hne := hskip_ne k
            rcases Nat.lt_trichotomy (skip k).val i0.val with hlt | hEq | hgt
            · exact h2 ⟨skip k, i0, hlt, heq, hi0⟩
            · exact hne (Fin.ext hEq)
            · exact h2 ⟨i0, skip k, hgt, hi0, heq⟩
          · exact hmem
        rcases list_dup_of_lt_length L (fun k => f (skip k)) hn' hf' with ⟨k1, k2, hk, heq⟩
        exact ⟨skip k1, skip k2, hskip_mono k1 k2 hk, heq⟩
      · have hf' : ∀ i : Fin n, f i ∈ L := by
          intro i
          rcases List.mem_cons.mp (hf i) with heq | hmem
          · exact absurd ⟨i, heq⟩ h1
          · exact hmem
        have hn' : L.length < n := by
          simp only [List.length_cons] at hn
          omega
        exact list_dup_of_lt_length L f hn' hf'

/-- Finite pigeonhole principle for any `FinType`. -/
theorem finite_pigeonhole {α : Type u} [FinType α] {n : Nat}
    (hn : (FinType.elems (α := α)).length < n) (f : Fin n → α) :
    ∃ i j : Fin n, i.val < j.val ∧ f i = f j :=
  list_dup_of_lt_length (FinType.elems (α := α)) f hn (fun i => FinType.complete (f i))

/-- No function `Nat → α` into a `FinType` can be injective. -/
theorem not_injective_of_finType {α : Type u} [FinType α] (f : Nat → α) :
    ¬ Function.Injective f := by
  intro hinj
  rcases pigeonhole_subseq f with ⟨a, g, hg, hfg⟩
  have heq : f (g 0) = f (g 1) := (hfg 0).trans (hfg 1).symm
  have hg01 : g 0 = g 1 := hinj heq
  exact Nat.ne_of_lt (hg 0 1 (Nat.lt_succ_self 0)) hg01

/-- Every sequence `f : Nat → β` (into an arbitrary type `β`) has an infinite subsequence
    that is either constant or pairwise distinct (injective). -/
theorem const_or_inj_subseq {β : Type u} (f : Nat → β) :
    (∃ (b : β) (g : Nat → Nat), StrictMonoNat g ∧ ∀ n, f (g n) = b) ∨
    (∃ g : Nat → Nat, StrictMonoNat g ∧ Function.Injective (fun n => f (g n))) := by
  classical
  by_cases hconst : ∃ b : β, ∀ N, ∃ n ≥ N, f n = b
  · rcases hconst with ⟨b, hb⟩
    rcases strictMono_of_unbounded (fun n => f n = b) hb with ⟨g, hg, hfg⟩
    left; exact ⟨b, g, hg, hfg⟩
  · right
    have hfin : ∀ b : β, ∃ N, ∀ n ≥ N, f n ≠ b := by
      intro b
      have hnb : ¬ ∀ N, ∃ n ≥ N, f n = b := fun h => hconst ⟨b, h⟩
      rcases Classical.not_forall.mp hnb with ⟨N, hN⟩
      exact ⟨N, fun n hn heq => hN ⟨n, hn, heq⟩⟩
    have hex : ∀ (M : Nat) (acc : List Nat), ∃ n ≥ M, ∀ m ∈ acc, f n ≠ f m := by
      intro M acc
      induction acc generalizing M with
      | nil => exact ⟨M, Nat.le_refl M, fun _ h => nomatch h⟩
      | cons m ms ih =>
        rcases hfin (f m) with ⟨Nm, hNm⟩
        rcases ih (max M Nm) with ⟨n, hn, hms⟩
        refine ⟨n, Nat.le_trans (Nat.le_max_left M Nm) hn, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hNm n (Nat.le_trans (Nat.le_max_right M Nm) hn)
        · exact hms x hmem
    -- Inductively maintain `(head, prevList)` via `Nat.rec`.
    let build : Nat → Nat × List Nat :=
      Nat.rec (0, []) fun _ st =>
        let acc := st.1 :: st.2
        let nxt := Classical.choose (hex (st.1 + 1) acc)
        (nxt, acc)
    let g : Nat → Nat := fun k => (build k).1
    have hg_succ : ∀ k, g k < g (k + 1) := by
      intro k
      have hspec := Classical.choose_spec (hex ((build k).1 + 1) ((build k).1 :: (build k).2))
      exact Nat.lt_of_succ_le hspec.1
    have hmem_build : ∀ {i j : Nat}, i < j → g i ∈ (build j).2 := by
      intro i j hij
      have hsub : ∀ d, g i ∈ (build (i + 1 + d)).2 := by
        intro d
        induction d with
        | zero => exact List.mem_cons_self
        | succ d ih =>
          rw [show i + 1 + (d + 1) = (i + 1 + d) + 1 by omega]
          exact List.mem_cons_of_mem _ ih
      have heq : i + 1 + (j - i - 1) = j := by omega
      rw [← heq]
      exact hsub (j - i - 1)
    have hne_lt : ∀ {i j : Nat}, i < j → f (g j) ≠ f (g i) := by
      intro i j hij
      cases j with
      | zero => exact absurd hij (Nat.not_lt_zero _)
      | succ j' =>
        have hmem : g i ∈ (build j').1 :: (build j').2 := hmem_build hij
        exact (Classical.choose_spec (hex ((build j').1 + 1) ((build j').1 :: (build j').2))).2 (g i) hmem
    have hg_mono : StrictMonoNat g := by
      intro i j hij
      induction j with
      | zero => exact absurd hij (Nat.not_lt_zero _)
      | succ j ih =>
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | heq
        · exact Nat.lt_trans (ih hlt) (hg_succ j)
        · subst heq; exact hg_succ i
    refine ⟨g, hg_mono, fun i j hij => ?_⟩
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact absurd hij.symm (hne_lt hlt)
    · exact heq
    · exact absurd hij (hne_lt hgt)

/-! ## 3. Infinite Ramsey Theorem for Pairs -/

/-- The infinite Ramsey theorem for pairs (`RT^2_k`): any finite coloring of pairs `(i < j)`
    of natural numbers admits a monochromatic infinite strictly increasing subsequence. -/
theorem ramsey2 {C : Type u} [FinType C] (col : Nat → Nat → C) :
    ∃ (c : C) (g : Nat → Nat), StrictMonoNat g ∧ ∀ i j, i < j → col (g i) (g j) = c := by
  classical
  let Stage := { p : Nat × C × (Nat → Nat) //
    StrictMonoNat p.2.2 ∧
    (∀ n, p.1 < p.2.2 n) ∧
    (∀ n, col p.1 (p.2.2 n) = p.2.1) }
  let mkStage : ∀ (v : Nat) (R : Nat → Nat), StrictMonoNat R → (∀ n, v < R n) → Stage :=
    fun v R hR hlt =>
      let hex := pigeonhole_subseq (fun n => col v (R n))
      let c := Classical.choose hex
      let hex2 := Classical.choose_spec hex
      let sub := Classical.choose hex2
      let hsub := Classical.choose_spec hex2
      ⟨(v, c, fun n => R (sub n)),
        hR.comp hsub.1,
        fun n => hlt (sub n),
        hsub.2⟩
  let s0 : Stage :=
    mkStage 0 (fun n => n + 1) (fun _ _ h => Nat.succ_lt_succ h) (fun n => Nat.zero_lt_succ n)
  let nextStage : Stage → Stage := fun s =>
    mkStage (s.val.2.2 0) (fun n => s.val.2.2 (n + 1))
      (fun i j hij => s.property.1 (i + 1) (j + 1) (Nat.succ_lt_succ hij))
      (fun n => s.property.1 0 (n + 1) (Nat.zero_lt_succ n))
  let seq : Nat → Stage := Nat.rec s0 (fun _ st => nextStage st)
  let v : Nat → Nat := fun k => (seq k).val.1
  let c : Nat → C := fun k => (seq k).val.2.1
  let R : Nat → (Nat → Nat) := fun k => (seq k).val.2.2
  have hv_succ : ∀ k, v (k + 1) = R k 0 := fun _ => rfl
  have hsub_step : ∀ k n, ∃ m, R (k + 1) n = R k m := by
    intro k n
    let hex := pigeonhole_subseq (fun m => col (R k 0) (R k (m + 1)))
    let sub := Classical.choose (Classical.choose_spec hex)
    exact ⟨sub n + 1, rfl⟩
  have hchain : ∀ k d n, ∃ m, R (k + d) n = R k m := by
    intro k d
    induction d with
    | zero => intro n; exact ⟨n, rfl⟩
    | succ d ih =>
      intro n
      rcases hsub_step (k + d) n with ⟨m1, hm1⟩
      rcases ih m1 with ⟨m2, hm2⟩
      exact ⟨m2, hm1.trans hm2⟩
  have hv_in_R : ∀ k d, ∃ n, v (k + 1 + d) = R k n := by
    intro k d
    have hshift : k + 1 + d = (k + d) + 1 := by omega
    rw [hshift, hv_succ]
    exact hchain k d 0
  have hv_mono : StrictMonoNat v := by
    intro i j hij
    have hdiff : j = i + 1 + (j - i - 1) := by omega
    rw [hdiff]
    rcases hv_in_R i (j - i - 1) with ⟨n, hn⟩
    rw [hn]
    exact (seq i).property.2.1 n
  have hv_col : ∀ i j, i < j → col (v i) (v j) = c i := by
    intro i j hij
    have hdiff : j = i + 1 + (j - i - 1) := by omega
    rw [hdiff]
    rcases hv_in_R i (j - i - 1) with ⟨n, hn⟩
    rw [hn]
    exact (seq i).property.2.2 n
  rcases pigeonhole_subseq c with ⟨cStar, sub, hsub_mono, hsub_col⟩
  refine ⟨cStar, fun k => v (sub k), hv_mono.comp hsub_mono, fun i j hij => ?_⟩
  rw [hv_col (sub i) (sub j) (hsub_mono i j hij), hsub_col i]

/-! ## 4. Sequential Compactness of `Nat → α` (Cantor Space) -/

/-- Sequential compactness of `Nat → α` for finite `α`: every sequence of `ω`-words
    has a subsequence converging to a limit `lim : Nat → α` such that the `k`-th term
    of the subsequence agrees with `lim` on all positions `t ≤ k`. -/
theorem seq_compact {α : Type u} [FinType α] (seq : Nat → Nat → α) :
    ∃ (lim : Nat → α) (sub : Nat → Nat),
      StrictMonoNat sub ∧ ∀ k t, t ≤ k → seq (sub k) t = lim t := by
  classical
  let Stage (k : Nat) := { p : α × (Nat → Nat) //
    StrictMonoNat p.2 ∧ ∀ n, seq (p.2 n) k = p.1 }
  let mkStage : ∀ (k : Nat) (I : Nat → Nat), StrictMonoNat I → Stage k := fun k I hI =>
    let hex := pigeonhole_subseq (fun n => seq (I n) k)
    let a := Classical.choose hex
    let hex2 := Classical.choose_spec hex
    let s := Classical.choose hex2
    let hs := Classical.choose_spec hex2
    ⟨(a, fun n => I (s n)), hI.comp hs.1, hs.2⟩
  let stages : (k : Nat) → Stage k :=
    Nat.rec (mkStage 0 id (fun _ _ h => h))
      (fun k st => mkStage (k + 1) st.val.2 st.property.1)
  let lim : Nat → α := fun k => (stages k).val.1
  let I : Nat → (Nat → Nat) := fun k => (stages k).val.2
  have hI_mono : ∀ k, StrictMonoNat (I k) := fun k => (stages k).property.1
  have hI_eq_self : ∀ k n, seq (I k n) k = lim k := fun k n => (stages k).property.2 n
  have hI_sub_step : ∀ k n, ∃ m, I (k + 1) n = I k m := by
    intro k n
    let hex := pigeonhole_subseq (fun m => seq (I k m) (k + 1))
    let s := Classical.choose (Classical.choose_spec hex)
    exact ⟨s n, rfl⟩
  have hI_sub : ∀ {t k : Nat}, t ≤ k → ∀ n, ∃ m, I k n = I t m := by
    intro t k htk
    have hadd : ∀ d n, ∃ m, I (t + d) n = I t m := by
      intro d
      induction d with
      | zero => intro n; exact ⟨n, rfl⟩
      | succ d ih =>
        intro n
        rcases hI_sub_step (t + d) n with ⟨m1, hm1⟩
        rcases ih m1 with ⟨m2, hm2⟩
        exact ⟨m2, hm1.trans hm2⟩
    have heq : t + (k - t) = k := by omega
    rw [← heq]
    exact hadd (k - t)
  have hI_agree : ∀ {t k : Nat}, t ≤ k → ∀ n, seq (I k n) t = lim t := by
    intro t k htk n
    rcases hI_sub htk n with ⟨m, hm⟩
    rw [hm]
    exact hI_eq_self t m
  let sub : Nat → Nat := Nat.rec (I 0 0) (fun k prev => I (k + 1) (prev + 1))
  have hsub_in_I : ∀ k, ∃ n, sub k = I k n := by
    intro k
    cases k with
    | zero => exact ⟨0, rfl⟩
    | succ k => exact ⟨sub k + 1, rfl⟩
  have hsub_succ : ∀ k, sub k < sub (k + 1) := by
    intro k
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (sub k)) ((hI_mono (k + 1)).ge_id (sub k + 1))
  have hsub_mono : StrictMonoNat sub := by
    intro i j hij
    induction j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ j ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | heq
      · exact Nat.lt_trans (ih hlt) (hsub_succ j)
      · subst heq; exact hsub_succ i
  refine ⟨lim, sub, hsub_mono, fun k t htk => ?_⟩
  rcases hsub_in_I k with ⟨n, hn⟩
  rw [hn]
  exact hI_agree htk n

/-! ## 5. Countability, Uncountability, and `EventuallyEq` -/

/-- A predicate `S : α → Prop` is countable if it is covered by a partial enumeration `Nat → Option α`. -/
def CountablePred {α : Type u} (S : α → Prop) : Prop :=
  ∃ f : Nat → Option α, ∀ x, S x → ∃ n, f n = some x

/-- A predicate `S : α → Prop` is uncountable if it is not countable. -/
def UncountablePred {α : Type u} (S : α → Prop) : Prop :=
  ¬ CountablePred S

/-- Monotonicity of countability under implication. -/
theorem countable_mono {α : Type u} {P Q : α → Prop}
    (hPQ : ∀ x, P x → Q x) (hQ : CountablePred Q) : CountablePred P := by
  rcases hQ with ⟨f, hf⟩
  exact ⟨f, fun x hx => hf x (hPQ x hx)⟩

/-- Cantor's diagonal argument: an injective embedding of `Nat → Bool` into `S` witnesses
    that `S` is uncountable. -/
theorem uncountable_of_cantor_embed {α : Type u} (S : α → Prop)
    (emb : (Nat → Bool) → α) (hmem : ∀ b, S (emb b)) (hinj : Function.Injective emb) :
    UncountablePred S := by
  classical
  rintro ⟨f, hf⟩
  let diag : Nat → Bool := fun n =>
    if h : ∃ b : Nat → Bool, f n = some (emb b) then !(Classical.choose h n) else false
  rcases hf (emb diag) (hmem diag) with ⟨n, hfn⟩
  have hex : ∃ b : Nat → Bool, f n = some (emb b) := ⟨diag, hfn⟩
  have hch : Classical.choose hex = diag := by
    have hspec : some (emb (Classical.choose hex)) = some (emb diag) :=
      (Classical.choose_spec hex).symm.trans hfn
    exact hinj (Option.some.inj hspec)
  have hval : diag n = !(Classical.choose hex n) := by
    dsimp only [diag]
    rw [dite_eq_left hex]
  rw [hch] at hval
  cases h : diag n <;> simp [h] at hval

/-- Two `ω`-words are ultimately equal (`u ~_e v`) if they agree from some position onward. -/
def EventuallyEq {α : Type u} (u v : Nat → α) : Prop :=
  ∃ N, ∀ t ≥ N, u t = v t

/-- Diagonal enumeration of `Nat × Nat`. -/
def decodePair : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let (a, b) := decodePair n
    match a with
    | 0 => (b + 1, 0)
    | a' + 1 => (a', b + 1)

theorem decodePair_surj (p : Nat × Nat) : ∃ n, decodePair n = p := by
  suffices h : ∀ s b a, a + b = s → ∃ n, decodePair n = (a, b) by
    rcases p with ⟨a, b⟩
    exact h (a + b) b a rfl
  intro s
  induction s with
  | zero =>
    intro b a hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    exact ⟨0, rfl⟩
  | succ s ih =>
    intro b
    induction b with
    | zero =>
      intro a ha
      have ha' : a = s + 1 := by omega
      subst ha'
      rcases ih s 0 (by omega) with ⟨n, hn⟩
      exact ⟨n + 1, by simp [decodePair, hn]⟩
    | succ b ihb =>
      intro a hab
      rcases ihb (a + 1) (by omega) with ⟨n, hn⟩
      exact ⟨n + 1, by simp [decodePair, hn]⟩

/-- Helper: a countable union (indexed by `Nat`) of finite lists is countable. -/
theorem countable_of_nat_lists {α : Type u} (S : α → Prop)
    (L : Nat → List α) (hcov : ∀ x, S x → ∃ k, x ∈ L k) : CountablePred S := by
  refine ⟨fun n => (L (decodePair n).1)[(decodePair n).2]?, fun x hx => ?_⟩
  rcases hcov x hx with ⟨k, hmem⟩
  have hidx : ∃ i : Nat, (L k)[i]? = some x := by
    clear hcov hx
    generalize L k = xs at hmem ⊢
    induction xs with
    | nil => exact absurd hmem (by simp)
    | cons hd tl ih =>
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact ⟨0, rfl⟩
      · rcases ih htl with ⟨i, hi⟩
        exact ⟨i + 1, hi⟩
  rcases hidx with ⟨i, hi⟩
  rcases decodePair_surj (k, i) with ⟨n, hn⟩
  exact ⟨n, by simp [hn, hi]⟩

/-- For any finite alphabet `α` and any `u : Nat → α`, the `EventuallyEq` class of `u`
    is countable. -/
theorem countable_eventuallyEq {α : Type u} [FinType α] (u : Nat → α) :
    CountablePred (fun y => EventuallyEq y u) := by
  let patch : (N : Nat) → (Fin N → α) → (Nat → α) := fun N p t =>
    if h : t < N then p ⟨t, h⟩ else u t
  let L : Nat → List (Nat → α) := fun N =>
    (FinType.elems (α := Fin N → α)).map (patch N)
  refine countable_of_nat_lists _ L (fun y ⟨N, hN⟩ => ?_)
  refine ⟨N, ?_⟩
  simp only [L, List.mem_map]
  refine ⟨fun i : Fin N => y i.val, FinType.complete _, ?_⟩
  funext t
  dsimp only [patch]
  by_cases h : t < N
  · simp [h]
  · simp [h]
    exact (hN t (Nat.le_of_not_lt h)).symm

/-- A finite union of countable predicates is countable. -/
theorem countable_union {α : Type u} {P Q : α → Prop}
    (hP : CountablePred P) (hQ : CountablePred Q) :
    CountablePred (fun x => P x ∨ Q x) := by
  rcases hP with ⟨f, hf⟩
  rcases hQ with ⟨g, hg⟩
  refine ⟨fun n => if n % 2 = 0 then f (n / 2) else g (n / 2), fun x hx => ?_⟩
  rcases hx with hp | hq
  · rcases hf x hp with ⟨n, hn⟩
    refine ⟨2 * n, ?_⟩
    have h2 : (2 * n) / 2 = n := by omega
    simp [h2, hn]
  · rcases hg x hq with ⟨n, hn⟩
    refine ⟨2 * n + 1, ?_⟩
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp [h2, hn]

/-- A finite list of `EventuallyEq` classes is countable. -/
theorem countable_eventuallyEq_list {α : Type u} [FinType α] (L : List (Nat → α)) :
    CountablePred (fun y => ∃ u ∈ L, EventuallyEq y u) := by
  induction L with
  | nil =>
    exact ⟨fun _ => none, fun _ ⟨_, h, _⟩ => nomatch h⟩
  | cons u us ih =>
    have hu := countable_union (countable_eventuallyEq u) ih
    refine countable_mono (fun y hy => ?_) hu
    rcases hy with ⟨v, hv, hev⟩
    rcases List.mem_cons.mp hv with rfl | hmem
    · left; exact hev
    · right; exact ⟨v, hmem, hev⟩

/-- Given an uncountable set `S` of `ω`-words over a finite alphabet `α` and any finite
    list `L` of `ω`-words, there exists `y ∈ S` not `EventuallyEq` to any `u ∈ L`. -/
theorem exists_not_eventuallyEq_list {α : Type u} [FinType α]
    {S : (Nat → α) → Prop} (hS : UncountablePred S) (L : List (Nat → α)) :
    ∃ y, S y ∧ ∀ u ∈ L, ¬ EventuallyEq y u :=
  Classical.byContradiction fun h =>
    hS (countable_mono
      (fun y hy => Classical.byContradiction fun hnot =>
        h ⟨y, hy, fun u hu hev => hnot ⟨u, hu, hev⟩⟩)
      (countable_eventuallyEq_list L))

end AutoQuant
