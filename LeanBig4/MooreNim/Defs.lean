/-
Copyright (c) 2026 LeanBig4 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanBig4 contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-! # Positions, moves, and the binary column condition in Moore's Nim -/

@[expose] public section

namespace MooreNim

/-- A position has a fixed finite number of labeled heaps, possibly empty. -/
abbrev Position (n : ℕ) := Fin n → ℕ

variable {n : ℕ}

/-- The heaps whose sizes differ between the two positions. -/
def changedHeaps (s t : Position n) : Finset (Fin n) :=
  Finset.univ.filter fun i => t i ≠ s i

@[simp]
theorem mem_changedHeaps {s t : Position n} {i : Fin n} :
    i ∈ changedHeaps s t ↔ t i ≠ s i := by
  simp [changedHeaps]

/-- A move changes between one and `k` heaps, and never adds stones. -/
structure ValidMove (k : ℕ) (s t : Position n) : Prop where
  nonempty : (changedHeaps s t).Nonempty
  card_le : (changedHeaps s t).card ≤ k
  le : ∀ i, t i ≤ s i

theorem ValidMove.lt_of_mem {k : ℕ} {s t : Position n} (h : ValidMove k s t)
    {i : Fin n} (hi : i ∈ changedHeaps s t) : t i < s i :=
  lt_of_le_of_ne (h.le i) (mem_changedHeaps.mp hi)

theorem eq_of_not_mem_changedHeaps {s t : Position n} {i : Fin n}
    (hi : i ∉ changedHeaps s t) : t i = s i :=
  of_not_not (fun h => hi (mem_changedHeaps.mpr h))

/-- The measure used to recurse on the game tree. -/
def totalStones (s : Position n) : ℕ := ∑ i, s i

theorem ValidMove.totalStones_lt {k : ℕ} {s t : Position n} (h : ValidMove k s t) :
    totalStones t < totalStones s := by
  obtain ⟨i, hi⟩ := h.nonempty
  exact Finset.sum_lt_sum (fun j _ => h.le j) ⟨i, Finset.mem_univ i, h.lt_of_mem hi⟩

/-- Under normal play a position loses if every legal successor fails to lose. -/
def Losing (k : ℕ) (s : Position n) : Prop :=
  ∀ (t : Position n) (_h : ValidMove k s t), ¬ Losing k t
termination_by totalStones s
decreasing_by exact _h.totalStones_lt

/-- A winning move leaves the next player a losing position. -/
def Winning (k : ℕ) (s : Position n) : Prop :=
  ∃ t, ValidMove k s t ∧ Losing k t

theorem losing_iff_no_winning_move (k : ℕ) (s : Position n) :
    Losing k s ↔ ∀ t, ValidMove k s t → ¬ Losing k t := by
  rw [Losing]

theorem winning_iff_not_losing (k : ℕ) (s : Position n) :
    Winning k s ↔ ¬ Losing k s := by
  classical
  simp [Winning, losing_iff_no_winning_move k s, not_forall]

theorem losing_iff_all_moves_winning (k : ℕ) (s : Position n) :
    Losing k s ↔ ∀ t, ValidMove k s t → Winning k t := by
  simp only [winning_iff_not_losing, losing_iff_no_winning_move k s]

theorem not_validMove_zero (k : ℕ) (t : Position n) : ¬ ValidMove k 0 t := by
  intro h
  obtain ⟨i, hi⟩ := h.nonempty
  exact (Nat.not_lt_zero (t i)) (h.lt_of_mem hi)

@[simp]
theorem losing_zero (k : ℕ) : Losing k (0 : Position n) := by
  apply (losing_iff_no_winning_move k 0).mpr
  exact fun t h => (not_validMove_zero k t h).elim

/-- The number of heaps whose binary expansion has a one in column `b`. -/
def columnCount (s : Position n) (b : ℕ) : ℕ :=
  (Finset.univ.filter fun i => (s i).testBit b).card

/-- Each binary column contains a multiple of `k + 1` ones. -/
def IsBalanced (k : ℕ) (s : Position n) : Prop :=
  ∀ b, k + 1 ∣ columnCount s b

@[simp]
theorem isBalanced_zero (k : ℕ) : IsBalanced k (0 : Position n) := by
  intro b
  simp [columnCount]

end MooreNim
