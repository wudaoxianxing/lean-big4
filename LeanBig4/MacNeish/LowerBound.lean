/-
Copyright (c) 2026 LeanBig4 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanBig4 contributors
-/
module

public import LeanBig4.MacNeish.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Factorization.Defs
import LeanBig4.MacNeish.FiniteField
import LeanBig4.MacNeish.Product
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Simproc.Factors

/-! # MacNeish's lower bound

The positive construction of H. F. MacNeish, *Euler Squares* (1922),
gives a family of order `n` of the size specified below.
-/

@[expose] public section

namespace MacNeish

/-- One less than the least full prime power in the factorization of `n ≥ 2`. -/
def lowerBoundSize (n : ℕ) (hn : 2 ≤ n) : ℕ :=
  let powers := n.primeFactors.image (fun p => p ^ n.factorization p)
  powers.min' ((Nat.nonempty_primeFactors.mpr hn).image _) - 1

/-- There exist `lowerBoundSize n hn` mutually orthogonal Latin squares of order `n`. -/
theorem macneish_lower_bound (n : ℕ) (hn : 2 ≤ n) :
    ∃ L : Fin (lowerBoundSize n hn) → LatinSquare (Fin n) (Fin n), MutuallyOrthogonal L := by
  have hn0 : n ≠ 0 := by omega
  apply exists_mols_fin_product (fun p : n.primeFactors => (p : ℕ) ^ n.factorization p)
    (Nat.prod_primeFactors_coe_pow_factorization hn0).symm
  intro p
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hr := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors p.property)
  obtain ⟨L, hL⟩ := exists_mols_prime_power p (n.factorization p) hp hr
  have hk : lowerBoundSize n hn ≤ (p : ℕ) ^ n.factorization p - 1 :=
    Nat.sub_le_sub_right (Finset.min'_le _ _ (Finset.mem_image_of_mem _ p.property)) 1
  exact ⟨fun i => L (Fin.castLE hk i), fun _ _ hij => hL ((Fin.castLE_injective hk).ne hij)⟩

/-- The full prime powers in 20 are 4 and 5, so MacNeish's bound gives three squares. -/
theorem exists_three_mols_order_twenty :
    ∃ L : Fin 3 → LatinSquare (Fin 20) (Fin 20), MutuallyOrthogonal L := by
  have h := macneish_lower_bound 20 (by decide)
  have hsize : lowerBoundSize 20 (by decide) = 3 := by
    simp only [lowerBoundSize, Nat.primeFactors, ← Nat.primeFactorsList_count_eq,
      Nat.primeFactorsList_ofNat]
    decide
  rwa [hsize] at h

end MacNeish
