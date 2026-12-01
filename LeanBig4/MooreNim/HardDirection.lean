/-
Copyright (c) 2026 LeanBig4 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanBig4 contributors
-/
module

public import LeanBig4.MooreNim.Defs
import Mathlib.Data.Nat.Bits

/-! # A balancing move in Moore's Nim -/

public section

namespace MooreNim

variable {n k : ℕ}

/-- A balanced choice of high bits. Equality with the input is allowed during induction. -/
private structure BalancedReduction (k : ℕ) (s t : Position n) : Prop where
  balanced : IsBalanced k t
  le : ∀ i, t i ≤ s i
  card_le : (changedHeaps s t).card ≤ k

/-- Among the untouched heaps with low bit one, erase a remainder, or use already
decreased heaps to supply the ones missing from the next multiple of `k + 1`. -/
private theorem choose_low_bits (active fixed : Finset (Fin n)) (ha : active.card ≤ k) :
    ∃ erased ⊆ fixed, ∃ filled ⊆ active,
      active.card + erased.card ≤ k ∧ k + 1 ∣ fixed.card - erased.card + filled.card := by
  let r := fixed.card % (k + 1)
  have hr : r < k + 1 := Nat.mod_lt _ (by omega)
  have hfixed : r ≤ fixed.card := Nat.mod_le _ _
  have hdvd : k + 1 ∣ fixed.card - r := Nat.dvd_sub_mod _
  by_cases hroom : active.card + r ≤ k
  · obtain ⟨erased, hsub, hcard⟩ := Finset.exists_subset_card_eq hfixed
    exact ⟨erased, hsub, ∅, by simp, by simpa [hcard] using hroom, by simpa [hcard] using hdvd⟩
  · have hfill : k + 1 - r ≤ active.card := by omega
    obtain ⟨filled, hsub, hcard⟩ := Finset.exists_subset_card_eq hfill
    refine ⟨∅, by simp, filled, hsub, by simpa using ha, ?_⟩
    have heq : fixed.card + (k + 1 - r) = (fixed.card - r) + (k + 1) := by omega
    simpa only [Finset.card_empty, Nat.sub_zero, hcard, heq] using
      Nat.dvd_add hdvd (dvd_refl (k + 1))

/-- Extend a balanced reduction of the quotients by one binary column. -/
private theorem extend_reduction (s u : Position n)
    (hu : BalancedReduction k (fun i => (s i).div2) u) :
    ∃ t, BalancedReduction k s t := by
  let active := changedHeaps (fun i => (s i).div2) u
  let fixed := (Finset.univ.filter fun i => (s i).bodd) \ active
  obtain ⟨erased, herased, filled, hfilled, hbudget, hdiv⟩ :=
    choose_low_bits active fixed hu.card_le
  let ones := (fixed \ erased) ∪ filled
  let t : Position n := fun i => Nat.bit (decide (i ∈ ones)) (u i)
  have disj : Disjoint (fixed \ erased) filled :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right hfilled Finset.sdiff_disjoint)
  have ht_bal : IsBalanced k t := by
    intro b
    cases b with
    | zero =>
      have hones : (Finset.univ.filter fun i => (t i).testBit 0) = ones := by
        ext i
        simp [t]
      rwa [columnCount, hones, Finset.card_union_of_disjoint disj,
        Finset.card_sdiff_of_subset herased]
    | succ b =>
      simpa only [columnCount, t, Nat.testBit_bit_succ] using hu.balanced b
  have unchanged (i) (ha : i ∉ active) (he : i ∉ erased) : t i = s i := by
    have hf : i ∉ filled := fun hi => ha (hfilled hi)
    have hbit : decide (i ∈ ones) = (s i).bodd := by simp [ones, fixed, ha, he, hf]
    change Nat.bit (decide (i ∈ ones)) (u i) = s i
    rw [hbit, eq_of_not_mem_changedHeaps ha, Nat.bit_bodd_div2]
  refine ⟨t, ht_bal, ?_, ?_⟩
  · intro i
    by_cases ha : i ∈ active
    · have hlt : u i < (s i).div2 := lt_of_le_of_ne (hu.le i) (mem_changedHeaps.mp ha)
      exact (Nat.bit_lt_bit _ (s i).bodd hlt).le.trans (Nat.bit_bodd_div2 _).le
    · by_cases he : i ∈ erased
      · have hf : i ∉ filled := fun hi => ha (hfilled hi)
        have hz : i ∉ ones := by simp [ones, he, hf]
        have heq := eq_of_not_mem_changedHeaps ha
        change u i = (s i).div2 at heq
        simp only [t, decide_eq_false hz, Nat.bit_false_apply, heq, Nat.div2_val]
        omega
      · exact (unchanged i ha he).le
  · have hsub : changedHeaps s t ⊆ active ∪ erased := by
      intro i hi
      by_contra hout
      have h := Finset.mem_union.not.mp hout
      exact (mem_changedHeaps.mp hi) (unchanged i (fun ha => h (.inl ha)) (fun he => h (.inr he)))
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans hbudget)

/-- Balance all columns by first solving the position with its low bits removed. -/
private theorem exists_reduction (width : ℕ) (s : Position n) (hw : ∀ i, s i < 2 ^ width) :
    ∃ t, BalancedReduction k s t := by
  induction width generalizing s with
  | zero =>
    have hs : s = 0 := by
      funext i
      have hi := hw i
      simpa using hi
    subst s
    exact ⟨0, isBalanced_zero k, fun _ => le_rfl, by simp [changedHeaps]⟩
  | succ width ih =>
    apply Exists.elim (ih (fun i => (s i).div2) ?_) (extend_reduction s)
    intro i
    have hi := hw i
    rw [pow_succ] at hi
    rw [Nat.div2_val]
    omega

/-- Every unbalanced position admits a legal move to a balanced position. -/
theorem exists_validMove_isBalanced_of_not_isBalanced {s : Position n} (_hk : 1 ≤ k)
    (hs : ¬ IsBalanced k s) : ∃ t : Position n, ValidMove k s t ∧ IsBalanced k t := by
  obtain ⟨t, ht⟩ := exists_reduction (k := k) (totalStones s) s (fun i =>
    (Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)).trans_lt
      Nat.lt_two_pow_self)
  refine ⟨t, ⟨?_, ht.card_le, ht.le⟩, ht.balanced⟩
  by_contra h
  have heq : t = s := funext fun i =>
    eq_of_not_mem_changedHeaps (fun hi => h ⟨i, hi⟩)
  exact hs (heq ▸ ht.balanced)

end MooreNim
