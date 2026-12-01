/-
Copyright (c) 2026 LeanBig4 contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanBig4 contributors
-/
module

public import LeanBig4.MacNeish.Defs
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin

/-! # Coordinate products of mutually orthogonal Latin squares -/

@[expose] public section

namespace MacNeish

variable {κ ι : Type*} {α σ : κ → Type*}

/-- Evaluate each coordinate square on its own row and column. -/
def LatinSquare.pi (L : ∀ t, LatinSquare (α t) (σ t)) :
    LatinSquare (∀ t, α t) (∀ t, σ t) where
  entry r c t := (L t).entry (r t) (c t)
  row_bijective r := Function.Bijective.piMap fun t => (L t).row_bijective (r t)
  col_bijective c := Function.Bijective.piMap fun t => (L t).col_bijective (c t)

/-- Each coordinate overlay recovers its own row and column uniquely. -/
theorem orthogonal_pi {L M : ∀ t, LatinSquare (α t) (σ t)}
    (h : ∀ t, Orthogonal (L t) (M t)) :
    Orthogonal (LatinSquare.pi L) (LatinSquare.pi M) := by
  let overlay (t : κ) (x : α t × α t) := ((L t).entry x.1 x.2, (M t).entry x.1 x.2)
  have hb : ∀ t, Function.Bijective (overlay t) := h
  exact (Equiv.arrowProdEquivProdArrow κ σ σ).bijective.comp
    ((Function.Bijective.piMap hb).comp (Equiv.arrowProdEquivProdArrow κ α α).symm.bijective)

/-- Coordinate products preserve mutual orthogonality for a common family index. -/
theorem mutuallyOrthogonal_pi (L : ∀ t, ι → LatinSquare (α t) (σ t))
    (h : ∀ t, MutuallyOrthogonal (L t)) :
    MutuallyOrthogonal (fun i => LatinSquare.pi (fun t => L t i)) := by
  intro i j hij
  exact orthogonal_pi fun t => h t hij

/-- Relabel the product coordinates by `Fin n` when the coordinate orders multiply to `n`. -/
theorem exists_mols_fin_product [Fintype κ] (q : κ → ℕ) {n k : ℕ}
    (hn : ∏ t, q t = n)
    (h : ∀ t, ∃ L : Fin k → LatinSquare (Fin (q t)) (Fin (q t)), MutuallyOrthogonal L) :
    ∃ L : Fin k → LatinSquare (Fin n) (Fin n), MutuallyOrthogonal L := by
  classical
  choose L hL using h
  let e : (∀ t, Fin (q t)) ≃ Fin n := Fintype.equivFinOfCardEq (by simpa using hn)
  let P := fun i => LatinSquare.pi (fun t => L t i)
  exact ⟨fun i => (P i).relabel e e e,
    (mutuallyOrthogonal_relabel_iff P e e (fun _ => e)).2 (mutuallyOrthogonal_pi L hL)⟩

end MacNeish
