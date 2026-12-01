/-
Copyright (c) 2026 LeanBig4 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanBig4 contributors
-/
module

public import LeanBig4.MacNeish.Defs
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.SetTheory.Cardinal.NatCard

/-! # Mutually orthogonal Latin squares of prime-power order

The unit `a` indexes the square with entry `a * r + c`. For distinct slopes,
subtracting the two entries in a superposition determines the row, and then
either entry determines the column.
-/

@[expose] public section

namespace MacNeish

/-- The Latin square with nonzero slope `a` in the field `K`. -/
def affineSquare {K : Type*} [Field K] (a : Kˣ) : LatinSquare K K where
  entry r c := (a : K) * r + c
  row_bijective r := (Equiv.addLeft ((a : K) * r)).bijective
  col_bijective c := (Equiv.addRight c).bijective.comp a.mulLeft_bijective

/-- The affine squares indexed by all nonzero slopes are mutually orthogonal. -/
theorem mutuallyOrthogonal_affineSquare (K : Type*) [Field K] [Finite K] :
    MutuallyOrthogonal (affineSquare (K := K)) := by
  intro a b hab
  apply Function.Injective.bijective_of_finite
  rintro ⟨r, c⟩ ⟨s, d⟩ h
  have ha : (a : K) * r + c = (a : K) * s + d := congrArg Prod.fst h
  have hb : (b : K) * r + c = (b : K) * s + d := congrArg Prod.snd h
  have hne : (a : K) - b ≠ 0 := sub_ne_zero.mpr (fun heq => hab (Units.ext heq))
  have hrs : r = s := by
    apply mul_left_cancel₀ hne
    simpa only [sub_mul, add_sub_add_right_eq_sub] using congrArg₂ (· - ·) ha hb
  subst s
  exact Prod.ext rfl (add_left_cancel ha)

/-- Label the cells and symbols by `Fin q` and the nonzero slopes by `Fin (q - 1)`. -/
theorem exists_mols_of_field_card (K : Type*) [Field K] [Finite K] {q : ℕ}
    (hq : Nat.card K = q) :
    ∃ L : Fin (q - 1) → LatinSquare (Fin q) (Fin q), MutuallyOrthogonal L := by
  let e : K ≃ Fin q := Finite.equivFinOfCardEq hq
  let slopes : Kˣ ≃ Fin (q - 1) := Finite.equivFinOfCardEq (by rw [Nat.card_units, hq])
  let L := (affineSquare (K := K)) ∘ slopes.symm
  refine ⟨fun i => (L i).relabel e e e, ?_⟩
  apply (mutuallyOrthogonal_relabel_iff L e e (fun _ => e)).2
  exact (mutuallyOrthogonal_reindex_iff _ slopes).2 (mutuallyOrthogonal_affineSquare K)

/-- Every prime power `p ^ r` with positive exponent admits a family of size `p ^ r - 1`. -/
theorem exists_mols_prime_power (p r : ℕ) (hp : p.Prime) (hr : 1 ≤ r) :
    ∃ L : Fin (p ^ r - 1) → LatinSquare (Fin (p ^ r)) (Fin (p ^ r)),
      MutuallyOrthogonal L := by
  let : Fact p.Prime := ⟨hp⟩
  exact exists_mols_of_field_card (GaloisField p r) (GaloisField.card p r (Nat.ne_of_gt hr))

/-- The field of order `2 ^ 2` yields three mutually orthogonal squares of order four. -/
theorem exists_three_mols_order_four :
    ∃ L : Fin 3 → LatinSquare (Fin 4) (Fin 4), MutuallyOrthogonal L :=
  exists_mols_prime_power 2 2 Nat.prime_two (by decide)

end MacNeish
