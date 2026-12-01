/-
Copyright (c) 2026 LeanBig4 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanBig4 contributors
-/
module

public import LeanBig4.MooreNim.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bitwise

/-! # A move from a balanced position in Moore's Nim -/

public section

namespace MooreNim

variable {n k : ℕ} {s t : Position n}

/-- All heaps agree above the highest column in which some heap changes. -/
private theorem exists_highest_changed_bit (h : ValidMove k s t) :
    ∃ b, (∃ i, (s i).testBit b ≠ (t i).testBit b) ∧
      ∀ j, b < j → ∀ i, (s i).testBit j = (t i).testBit j := by
  classical
  let differs := fun b => ∃ i, (s i).testBit b ≠ (t i).testBit b
  let cols := (Finset.range (totalStones s)).filter differs
  have mem_cols (b) : b ∈ cols ↔ differs b := by
    refine Finset.mem_filter.trans ⟨And.right, fun hd => ⟨Finset.mem_range.mpr ?_, hd⟩⟩
    by_contra! hb
    obtain ⟨i, hi⟩ := hd
    have hsum : s i ≤ totalStones s :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (s j)) (Finset.mem_univ i)
    have hs : s i < 2 ^ b := (hsum.trans hb).trans_lt Nat.lt_two_pow_self
    exact hi ((Nat.testBit_lt_two_pow hs).trans
      (Nat.testBit_lt_two_pow ((h.le i).trans_lt hs)).symm)
  obtain ⟨i, hi⟩ := h.nonempty
  obtain ⟨a, ha⟩ := Nat.exists_testBit_ne_of_ne (mem_changedHeaps.mp hi).symm
  have hcols : cols.Nonempty := ⟨a, (mem_cols a).mpr ⟨i, ha⟩⟩
  refine ⟨cols.max' hcols, (mem_cols _).mp (cols.max'_mem hcols), ?_⟩
  intro j hj i
  by_contra hdiff
  exact hj.not_ge (cols.le_max' j ((mem_cols j).mpr ⟨i, hdiff⟩))

/-- In the highest changed column the number of ones drops by at least one and at most `k`. -/
private theorem exists_column_drop (h : ValidMove k s t) :
    ∃ b, 0 < columnCount s b - columnCount t b ∧ columnCount s b - columnCount t b ≤ k := by
  obtain ⟨b, ⟨i, hi⟩, habove⟩ := exists_highest_changed_bit h
  let ones (u : Position n) := Finset.univ.filter fun j => (u j).testBit b
  have mem_ones (u : Position n) (j) : j ∈ ones u ↔ (u j).testBit b = true := by
    simp [ones]
  have hsub : ones t ⊆ ones s := by
    intro j hj
    apply (mem_ones s j).mpr
    cases hs : (s j).testBit b with
    | true => rfl
    | false =>
      exact ((h.le j).not_gt (Nat.lt_of_testBit b hs ((mem_ones t j).mp hj)
        (fun a ha => habove a ha j))).elim
  have hnonempty : (ones s \ ones t).Nonempty := by
    have ht : i ∉ ones t := fun hit => hi (((mem_ones s i).mp (hsub hit)).trans
      ((mem_ones t i).mp hit).symm)
    rw [Bool.eq_false_iff.mpr (mt (mem_ones t i).mpr ht)] at hi
    exact ⟨i, Finset.mem_sdiff.mpr ⟨(mem_ones s i).mpr (Bool.ne_false_iff.mp hi), ht⟩⟩
  have hchanged : ones s \ ones t ⊆ changedHeaps s t := by
    intro j hj
    obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hj
    apply mem_changedHeaps.mpr
    intro heq
    exact ht ((mem_ones t j).mpr (heq.symm ▸ (mem_ones s j).mp hs))
  refine ⟨b, ?_⟩
  change 0 < (ones s).card - (ones t).card ∧ (ones s).card - (ones t).card ≤ k
  rw [← Finset.card_sdiff_of_subset hsub]
  exact ⟨Finset.card_pos.mpr hnonempty, (Finset.card_le_card hchanged).trans h.card_le⟩

/-- Every legal move from a balanced position leaves an unbalanced position. -/
theorem not_isBalanced_of_validMove (_hk : 1 ≤ k) (hs : IsBalanced k s) (h : ValidMove k s t) :
    ¬ IsBalanced k t := by
  intro ht
  obtain ⟨b, hpos, hle⟩ := exists_column_drop h
  have hdiv := Nat.dvd_sub (hs b) (ht b)
  exact (Nat.not_succ_le_self k) ((Nat.le_of_dvd hpos hdiv).trans hle)

end MooreNim
