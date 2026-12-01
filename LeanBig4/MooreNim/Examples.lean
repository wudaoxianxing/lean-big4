/-
Copyright (c) 2026 LeanBig4 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanBig4 contributors
-/
module

public import LeanBig4.MooreNim.Theorem
public import Mathlib.Data.Fin.VecNotation

/-! # Concrete outcomes in ordinary Nim and Moore's Nim -/

public section

namespace MooreNim

/-- For heaps smaller than four, only the two lowest columns need to be checked. -/
private theorem balanced_of_two_columns {n k : ℕ} {s : Position n} (hs : ∀ i, s i < 4)
    (h₀ : k + 1 ∣ columnCount s 0) (h₁ : k + 1 ∣ columnCount s 1) : IsBalanced k s := by
  intro b
  match b with
  | 0 => exact h₀
  | 1 => exact h₁
  | b + 2 =>
    have hpow : 2 ^ 2 ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hz (i) : (s i).testBit (b + 2) = false :=
      Nat.testBit_lt_two_pow ((hs i).trans_le hpow)
    simp [columnCount, hz]

/-- Both low columns contain two ones. -/
theorem nim_123_losing : Losing 1 ![1, 2, 3] := by
  apply (moore_nim_losing_iff 1 (by decide) _).mpr
  exact balanced_of_two_columns (by decide) (by decide) (by decide)

/-- Only the first heap has a one in column zero. -/
theorem nim_122_winning : Winning 1 ![1, 2, 2] := by
  apply (winning_iff_not_losing 1 _).mpr
  intro h
  have hb := (moore_nim_losing_iff 1 (by decide) _).mp h
  exact (by decide : ¬ 2 ∣ columnCount ![1, 2, 2] 0) (hb 0)

/-- Each of the two low columns contains three ones. -/
theorem moore_1233_losing : Losing 2 ![1, 2, 3, 3] := by
  apply (moore_nim_losing_iff 2 (by decide) _).mpr
  exact balanced_of_two_columns (by decide) (by decide) (by decide)

/-- With two heaps allowed per move, the two ones in column zero are unbalanced. -/
theorem moore_123_winning : Winning 2 ![1, 2, 3] := by
  apply (winning_iff_not_losing 2 _).mpr
  intro h
  have hb := (moore_nim_losing_iff 2 (by decide) _).mp h
  exact (by decide : ¬ 3 ∣ columnCount ![1, 2, 3] 0) (hb 0)

end MooreNim
