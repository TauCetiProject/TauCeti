/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.IsPermutation
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Basis
import TauCeti.Algebra.MonoidAlgebra.MapDomain

/-!
# Coinvariants of a permutation representation

Let a group `G` act on a set `X`. The coinvariants of the permutation representation `k[X]` are the
free module `k[X/G]` on the orbits: the class of a point goes to its orbit. In particular the
integral coinvariants of a permutation module are torsion-free. This fails for general lattices:
for the sign action of `ℤ/2` on `ℤ`, the coinvariants are `ℤ/2`.

For a normal subgroup `I` of `G`, taking `I`-coinvariants sends an equivalence of permutation
representations to an equivalence of `G ⧸ I`-representations on the orbit modules. Unlike the
construction using invariant orbit sums, this works even for infinite orbits.

## Main definitions

* `Representation.ofMulActionCoinvariantsEquiv`: the isomorphism `k[X]_G ≃ k[X/G]`.
* `Representation.Equiv.ofMulActionOrbitRelQuotientViaCoinvariants`: descent of an equivalence
  to the permutation representations on the `I`-orbits.
* `Representation.ofMulActionCoinvariantsLift`: the linear map out of `k[X]_G` determined by a
  function on `X` which is constant on the orbits.

## Main results

* `Representation.Equiv.ofMulActionOrbitRelQuotientViaCoinvariants_single_mk`: the image of
  a basis term at an orbit, computed using any representative.
* `Representation.Equiv.symm_ofMulActionOrbitRelQuotientViaCoinvariants`: descent commutes
  with taking inverses.
* `Representation.IsPermutation.isAddTorsionFree_coinvariants`: the coinvariants of a permutation
  representation are torsion-free if `k` is.
-/

public section

open MonoidAlgebra MulAction

namespace Representation

variable (k G X : Type*) [CommRing k] [Group G] [MulAction G X]

/-- **The coinvariants of a permutation representation** are free on the orbits. The class of a
point goes to its orbit. -/
noncomputable def ofMulActionCoinvariantsEquiv :
    Coinvariants (ofMulAction k G X) ≃ₗ[k] k[orbitRel.Quotient G X] :=
  ((Coinvariants.mk (ofMulAction k G X)).quotKerEquivOfSurjective
      (Coinvariants.mk_surjective _)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _
      ((Coinvariants.ker_mk _).trans coinvariantsKer_ofMulAction_eq_ker) ≪≫ₗ
    (mapDomainLinearMap k k (Quotient.mk (orbitRel G X))).quotKerEquivOfSurjective
      (mapDomain_surjective Quotient.mk_surjective)

variable {k G X}

@[simp]
theorem ofMulActionCoinvariantsEquiv_mk (v : k[X]) :
    ofMulActionCoinvariantsEquiv k G X (Coinvariants.mk _ v) =
      mapDomainLinearMap k k (Quotient.mk (orbitRel G X)) v := by
  rw [ofMulActionCoinvariantsEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ v

@[simp]
theorem ofMulActionCoinvariantsEquiv_symm_single (x : X) (r : k) :
    (ofMulActionCoinvariantsEquiv k G X).symm (single (Quotient.mk (orbitRel G X) x) r) =
      Coinvariants.mk _ (single x r) := by
  rw [LinearEquiv.symm_apply_eq, ofMulActionCoinvariantsEquiv_mk, mapDomainLinearMap_single]

namespace Equiv

variable {Y : Type*} [MulAction G Y] (e : (ofMulAction k G X).Equiv (ofMulAction k G Y))
  (I : Subgroup G) [I.Normal]

/-- **Descent to orbit spaces by coinvariants.** The equivalence induced by `e` on
`I`-coinvariants intertwines the quotient group actions on the orbit modules. Neither the
sets nor their `I`-orbits need to be finite. -/
noncomputable def ofMulActionOrbitRelQuotientViaCoinvariants :
    (ofMulAction k (G ⧸ I) (orbitRel.Quotient I X)).Equiv
      (ofMulAction k (G ⧸ I) (orbitRel.Quotient I Y)) := by
  let f : (ofMulAction k I X).IntertwiningMap (ofMulAction k I Y) :=
    ⟨e.toLinearMap, fun i ↦ by
      rw [ofMulAction_subgroup I, ofMulAction_subgroup I]
      exact e.isIntertwining' (i : G)⟩
  let E := (ofMulActionCoinvariantsEquiv k I X).symm ≪≫ₗ
    LinearEquiv.ofBijective _ (f.coinvariantsMap_bijective e.toLinearEquiv.bijective) ≪≫ₗ
    ofMulActionCoinvariantsEquiv k I Y
  refine .mk E fun q ↦ ?_
  induction q using QuotientGroup.induction_on with | H g => ?_
  refine (MonoidAlgebra.basis _ k).ext fun ω ↦ ?_
  induction ω using Quotient.inductionOn with | h x => ?_
  have hg : f (single (g • x) 1) = ofMulAction k G Y g (f (single x 1)) := by
    rw [← ofMulAction_single]
    exact e.toIntertwiningMap.isIntertwining _ _ g _
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, MonoidAlgebra.basis_apply,
    ofMulAction_single, orbitRel.Quotient.mk_smul_mk]
  simp only [E, LinearEquiv.trans_apply, ofMulActionCoinvariantsEquiv_symm_single,
    LinearEquiv.ofBijective_apply, Coinvariants.map_mk, ofMulActionCoinvariantsEquiv_mk, hg]
  generalize f (single x 1) = v
  induction v using MonoidAlgebra.induction_linear <;> simp [*]

/-- The image of a single term at the orbit of `x` is obtained by applying `e` at `x` and
summing the resulting coefficients over each `I`-orbit of `Y`. -/
@[simp]
theorem ofMulActionOrbitRelQuotientViaCoinvariants_single_mk (x : X) (r : k) :
    e.ofMulActionOrbitRelQuotientViaCoinvariants I (single ⟦x⟧ r) =
      mapDomainLinearMap k k (Quotient.mk (orbitRel I Y)) (e (single x r)) := by
  simp only [ofMulActionOrbitRelQuotientViaCoinvariants, mk_apply, LinearEquiv.trans_apply,
    ofMulActionCoinvariantsEquiv_symm_single, LinearEquiv.ofBijective_apply, Coinvariants.map_mk,
    ofMulActionCoinvariantsEquiv_mk, IntertwiningMap.coe_mk, coe_toLinearMap]

/-- The inverse of the equivalence on orbit modules is induced by the inverse of `e`. -/
@[simp]
theorem symm_ofMulActionOrbitRelQuotientViaCoinvariants :
    (e.ofMulActionOrbitRelQuotientViaCoinvariants I).symm =
      e.symm.ofMulActionOrbitRelQuotientViaCoinvariants I := by
  have h (v : k[X]) :
      e.ofMulActionOrbitRelQuotientViaCoinvariants I
          (mapDomainLinearMap k k (Quotient.mk (orbitRel I X)) v) =
        mapDomainLinearMap k k (Quotient.mk (orbitRel I Y)) (e v) := by
    induction v using MonoidAlgebra.induction_linear <;> simp [*]
  refine Representation.Equiv.ext <| funext fun v ↦ ?_
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv, hw]
  | single ω r =>
    induction ω using Quotient.inductionOn with | h y => ?_
    apply EquivLike.injective (e.ofMulActionOrbitRelQuotientViaCoinvariants I)
    simp [h]

end Equiv

section Lift

variable {k G X M : Type*} [CommRing k] [Monoid G] [MulAction G X] [AddCommGroup M] [Module k M]

/-- The linear map out of the coinvariants of `k[X]` determined by a function on `X` which is
constant on the orbits of `G`. -/
noncomputable def ofMulActionCoinvariantsLift (f : X → M) (hf : ∀ (g : G) x, f (g • x) = f x) :
    Coinvariants (ofMulAction k G X) →ₗ[k] M :=
  Coinvariants.lift _ ((MonoidAlgebra.basis X k).constr k f) fun g ↦
    (MonoidAlgebra.basis X k).ext fun x ↦ by simp [hf]

/-- The map `Representation.ofMulActionCoinvariantsLift f hf` sends the class of `r x` to
`r • f x`. -/
@[simp]
theorem ofMulActionCoinvariantsLift_mk_single (f : X → M) (hf : ∀ (g : G) x, f (g • x) = f x)
    (x : X) (r : k) :
    ofMulActionCoinvariantsLift f hf (Coinvariants.mk _ (single x r)) = r • f x := by
  simp [ofMulActionCoinvariantsLift]

end Lift

/-- The coinvariants of `k[X]` are torsion-free if the coefficients are. -/
instance [IsAddTorsionFree k] : IsAddTorsionFree (Coinvariants (ofMulAction k G X)) :=
  (ofMulActionCoinvariantsEquiv k G X).injective.isAddTorsionFree
    (ofMulActionCoinvariantsEquiv k G X).toAddMonoidHom

/-- The coinvariants of a permutation representation are torsion-free if the coefficients are. -/
theorem IsPermutation.isAddTorsionFree_coinvariants [IsAddTorsionFree k] {V : Type*}
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} (h : ρ.IsPermutation) :
    IsAddTorsionFree (Coinvariants ρ) := by
  obtain ⟨X, _, ⟨e⟩⟩ := isPermutation_iff_exists_equiv_ofMulAction.mp h
  have hinv : Function.LeftInverse (Coinvariants.map _ ρ e.toIntertwiningMap)
      (Coinvariants.map ρ _ e.symm.toIntertwiningMap) := fun c ↦ by
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective ρ c
    simp
  exact hinv.injective.isAddTorsionFree
    (Coinvariants.map ρ _ e.symm.toIntertwiningMap).toAddMonoidHom

end Representation
