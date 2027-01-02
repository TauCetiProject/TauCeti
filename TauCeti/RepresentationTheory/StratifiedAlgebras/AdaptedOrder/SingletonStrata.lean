/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.StratifiedAlgebras.AdaptedOrder.Essential
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Comparison
public import TauCeti.RepresentationTheory.StratifiedAlgebras.ProperCostandard.Standard.Essential

/-!
# The essential order for singleton strata

If proper and ordinary costandards have the same support at each label,
the essential relation on singleton strata agrees with the essential relation
on individual labels.

For a partial order with injective-envelope marks, there are two sufficient
conditions for this agreement. If the standards have division endomorphism
rings, the proper and ordinary costandards are isomorphic. Under standard
stratification, `Prestandard.Essential` obtains equality of their supports by
applying the Hom test in `AdaptedOrder.Orthogonality` to projective covers.

## References

* V. Mazorchuk and E. Persson Westin,
  *Essential orders on stratified algebras with duality and S-subcategories in 𝒪*,
  [preprint](https://arxiv.org/abs/2011.11492), J. Pure Appl. Algebra 226 (2022),
  §2.2, for the two support conditions.
* T. Conde and J. Külshammer, *Exact Borel subalgebras, idempotent quotients
  and idempotent subalgebras*, [Definition 2.5](https://doi.org/10.1007/s00209-026-04005-8),
  for the essential order on individual labels.
-/

public section

open CategoryTheory Relation

namespace TauCeti.StratifiedAlgebras

universe u v w

variable {I : Type w}
variable {R : Type u} [Ring R] {D : LabelledCovers.{u, v} R I}
  {E : I → ModuleCat.{v} R} {ι : ∀ i, D.L i ⟶ E i}

/-- If proper and ordinary costandards have the same support at every label,
the essential relation on singleton strata agrees with the ordinary one. -/
theorem stratumEssentialLE_id_of_same_support [LE I] [LT I]
    (h : ∀ i j, (∃ f : D.P i ⟶ properCostandard ι j, f ≠ 0) ↔
      ∃ f : D.P i ⟶ costandard E j, f ≠ 0) :
    stratumEssentialLE D ι id = essentialLE D E := by
  funext a b
  rw [stratumEssentialLE_def, essentialLE_def, map_id_id]
  apply congrArg (fun r ↦ ReflTransGen r a b)
  funext i j
  exact propext (or_congr Iff.rfl (h i j))

variable [PartialOrder I] [∀ i, Injective (E i)]

/-- For a partial order with injective-envelope marks, the essential relation on
singleton strata agrees with the one defined using ordinary costandards if the
standards have division endomorphism rings. -/
theorem HasDivisionStandardEnds.stratumEssentialLE_id (hd : HasDivisionStandardEnds D)
    (hι : ∀ i, IsEssentialMono (ι i)) : stratumEssentialLE D ι id = essentialLE D E := by
  refine stratumEssentialLE_id_of_same_support fun i j ↦ ?_
  rw [← nontrivial_iff_exists_ne, ← nontrivial_iff_exists_ne]
  exact ((Iso.refl (D.P i)).homCongr (hd.properCostandardIsoCostandard hι j)).nontrivial_congr

end TauCeti.StratifiedAlgebras
