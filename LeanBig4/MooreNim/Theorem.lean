/-
Copyright (c) 2026 LeanBig4 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanBig4 contributors
-/
module

public import LeanBig4.MooreNim.EasyDirection
public import LeanBig4.MooreNim.HardDirection

/-! # Moore's characterization of the losing positions in generalized Nim -/

public section

namespace MooreNim

/-- Moore's normal-play criterion for any finite number of heaps. -/
theorem moore_nim_losing_iff {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (s : Position n) :
    Losing k s ↔ IsBalanced k s := by
  induction s using (measure (totalStones (n := n))).wf.induction with
  | h s ih =>
    rw [losing_iff_no_winning_move]
    constructor
    · intro hlose
      by_contra hunbalanced
      obtain ⟨t, hm, ht⟩ := exists_validMove_isBalanced_of_not_isBalanced hk hunbalanced
      exact hlose t hm ((ih t hm.totalStones_lt).mpr ht)
    · intro hs t hm ht
      exact not_isBalanced_of_validMove hk hs hm ((ih t hm.totalStones_lt).mp ht)

end MooreNim
