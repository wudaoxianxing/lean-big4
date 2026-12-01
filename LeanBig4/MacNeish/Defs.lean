module

public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Logic.Pairwise

/-! # Latin squares and mutually orthogonal families

Rows and columns use the same index type. The symbol type may differ, so that
coordinates and symbols can be relabeled independently. The bijection laws
make sense on arbitrary types and specialize to finite squares on `Fin n`.
-/

@[expose] public section

namespace MacNeish

/-- In each row and in each column, every symbol occurs exactly once. -/
structure LatinSquare (α σ : Type*) where
  entry : α → α → σ
  row_bijective : ∀ r, Function.Bijective (entry r)
  col_bijective : ∀ c, Function.Bijective (fun r => entry r c)

variable {α β σ τ ι κ : Type*}

/-- Superposing the squares gives every ordered pair of symbols exactly once. -/
def Orthogonal (L M : LatinSquare α σ) : Prop :=
  Function.Bijective (fun x : α × α => (L.entry x.1 x.2, M.entry x.1 x.2))

/-- Squares with distinct family indices are orthogonal. -/
def MutuallyOrthogonal (L : ι → LatinSquare α σ) : Prop :=
  Pairwise (fun i j => Orthogonal (L i) (L j))

/-- Transport a square along independent row, column, and symbol equivalences. -/
def LatinSquare.relabel (L : LatinSquare α σ) (row col : α ≃ β) (sym : σ ≃ τ) :
    LatinSquare β τ where
  entry r c := sym (L.entry (row.symm r) (col.symm c))
  row_bijective r :=
    sym.bijective.comp ((L.row_bijective (row.symm r)).comp col.symm.bijective)
  col_bijective c :=
    sym.bijective.comp ((L.col_bijective (col.symm c)).comp row.symm.bijective)

/-- Orthogonality is invariant under common coordinate changes. The two
squares may even use different symbol permutations. -/
theorem orthogonal_relabel_iff (L M : LatinSquare α σ) (row col : α ≃ β)
    (s t : σ ≃ τ) :
    Orthogonal (L.relabel row col s) (M.relabel row col t) ↔ Orthogonal L M := by
  let overlay := fun x : α × α => (L.entry x.1 x.2, M.entry x.1 x.2)
  change Function.Bijective ((s.prodCongr t) ∘ (overlay ∘ (row.prodCongr col).symm)) ↔
    Function.Bijective overlay
  rw [Equiv.comp_bijective, Equiv.bijective_comp]

/-- Relabeling the coordinates and each square's symbols preserves and
reflects pairwise orthogonality. -/
theorem mutuallyOrthogonal_relabel_iff (L : ι → LatinSquare α σ)
    (row col : α ≃ β) (sym : ι → (σ ≃ τ)) :
    MutuallyOrthogonal (fun i => (L i).relabel row col (sym i)) ↔ MutuallyOrthogonal L := by
  simp only [MutuallyOrthogonal, Pairwise, orthogonal_relabel_iff]

/-- The family itself may also be reindexed by an equivalence. -/
theorem mutuallyOrthogonal_reindex_iff (L : ι → LatinSquare α σ) (e : ι ≃ κ) :
    MutuallyOrthogonal (L ∘ e.symm) ↔ MutuallyOrthogonal L :=
  e.symm.bijective.pairwise_comp_iff (r := fun i j => Orthogonal (L i) (L j))

end MacNeish
