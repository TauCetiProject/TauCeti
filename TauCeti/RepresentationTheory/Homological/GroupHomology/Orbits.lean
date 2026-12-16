/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
public import TauCeti.RepresentationTheory.Coinvariants

/-!
# Zeroth homology of a permutation representation

The coinvariant description of `groupHomology.H0Iso` and the orbit-sum kernel computation
`Representation.coinvariantsKer_ofMulAction_eq_ker` identify `H₀(G, k[X])` with the free module
on the orbits. This computes the components in permutation-coefficient models of covers,
including covers with nontransitive monodromy. No finiteness or freeness is needed.
-/

public section

noncomputable section

universe u

namespace TauCeti.groupHomology

open _root_.groupHomology MonoidAlgebra _root_.MulAction

variable (k G X : Type u) [CommRing k] [Group G] [MulAction G X]

/-- Zeroth homology of a permutation representation is free on the orbit space. -/
def H0EquivOfMulAction :
    groupHomology (Rep.ofMulAction k G X) 0 ≃ₗ[k] (orbitRel.Quotient G X →₀ k) :=
  let p := mapDomainLinearMap k k (Quotient.mk (orbitRel G X))
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨v, hv⟩ := Finsupp.mapDomain_surjective
      (Quotient.mk_surjective (s := orbitRel G X)) y.coeff
    exact ⟨ofCoeff v, (coeffLinearEquiv k).injective (by simpa [p] using hv)⟩
  (H0Iso (Rep.ofMulAction k G X)).toLinearEquiv ≪≫ₗ
    (Submodule.quotEquivOfEq _ _ (Representation.coinvariantsKer_ofMulAction_eq_ker
      (k := k) (G := G) (X := X)) ≪≫ₗ
    p.quotKerEquivOfSurjective hp ≪≫ₗ coeffLinearEquiv k)

/-- The coordinates of a class are the sums of its coefficients on the orbits. -/
@[simp]
theorem H0EquivOfMulAction_H0π (v : MonoidAlgebra k X) :
    (dsimp% only H0EquivOfMulAction k G X (H0π (Rep.ofMulAction k G X) v)) =
      v.coeff.mapDomain (Quotient.mk (orbitRel G X)) := by
  -- The coinvariant projection is the quotient map on the underlying module.
  unfold H0EquivOfMulAction
  dsimp only
  erw [LinearEquiv.trans_apply, CategoryTheory.Iso.toLinearEquiv_apply,
    H0π_comp_H0Iso_hom_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  exact coeff_mapDomainLinearMap _ _

/-- An orbit basis vector lifts to the class of any representative. -/
@[simp]
theorem H0EquivOfMulAction_symm_single_mk (x : X) (r : k) :
    (H0EquivOfMulAction k G X).symm (Finsupp.single (Quotient.mk (orbitRel G X) x) r) =
      H0π (Rep.ofMulAction k G X) (single x r) := by
  apply (H0EquivOfMulAction k G X).injective
  simp

end TauCeti.groupHomology

namespace groupHomology

/-- To prove an additive property of zeroth homology it suffices to check point classes. -/
@[elab_as_elim]
theorem H0_ofMulAction_induction_on {k G X : Type u} [CommRing k] [Group G] [MulAction G X]
    {C : groupHomology (Rep.ofMulAction k G X) 0 → Prop}
    (z : groupHomology (Rep.ofMulAction k G X) 0)
    (zero : C 0) (add : ∀ x y, C x → C y → C (x + y))
    (single : ∀ (x : X) (r : k), C (H0π (Rep.ofMulAction k G X) (MonoidAlgebra.single x r))) :
    C z := by
  induction z using H0_induction_on with
  | h v =>
    induction v using MonoidAlgebra.induction_linear with
    | zero => simpa using zero
    | add x y hx hy => rw [map_add]; exact add _ _ hx hy
    | single x r => exact single x r

end groupHomology
