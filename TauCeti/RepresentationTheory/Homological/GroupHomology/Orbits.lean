/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
public import TauCeti.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Homological.GroupHomology.DirectSums
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Permutation
public import TauCeti.RepresentationTheory.Rep.PermutationCoproduct
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Homology of permutation representations

Let a group `G` act on a set `X`, and let `x i` be a family of points that contains exactly one
point of each orbit. For every representation `M` of `G`, the homology of `k[X] ⊗ M` is the direct
sum of the homology of the stabilizers:
`⨁ i, Hₙ(Stab (x i), M) ≃ Hₙ(G, k[X] ⊗ M)`.
On the summand `i` the equivalence is the map that the inclusion of the stabilizer and
`m ↦ [x i] ⊗ m` induce. The case of one orbit is Shapiro's lemma for a transitive permutation
representation, `TauCeti.groupHomology.ofMulActionTensorStabilizerIso`.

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
  have hp : Function.Surjective p :=
    MonoidAlgebra.mapDomain_surjective (R := k) (Quotient.mk_surjective (s := orbitRel G X))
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

open CategoryTheory Limits MonoidalCategory _root_.MulAction DirectSum _root_.Rep

namespace TauCeti.groupHomology

open _root_.groupHomology

variable {k G : Type u} [CommRing k] [Group G] {X : Type u} [MulAction G X]

/-- Shapiro's lemma for the orbit of `x`, with the stabilizer of `x` in `X`. -/
private def stabilizerIsoOrbit (x : X) (M : Rep.{u} k G) (n : ℕ) :
    groupHomology (res (stabilizer G x).subtype M) n ≅
      groupHomology (Rep.ofMulAction k G (orbit G x) ⊗ M) n :=
  have := isIso_map_inclusion_of_eq (TauCeti.stabilizer_mk_orbit (G := G) x) M n
  (asIso (map (Subgroup.inclusion (TauCeti.stabilizer_mk_orbit (G := G) x).le)
    (resInclusionHom M (TauCeti.stabilizer_mk_orbit x).le) n)).symm ≪≫
    (ofMulActionTensorStabilizerIso (⟨x, mem_orbit_self x⟩ : orbit G x) M n).symm

/-- Inclusion of the orbit gives the stabilizer map on homology. -/
private theorem stabilizerIsoOrbit_hom_comp (x : X) (M : Rep.{u} k G) (n : ℕ) :
    (stabilizerIsoOrbit x M n).hom ≫
      map (MonoidHom.id G) (((MulAction.orbitInclusion G x).toRepRes (φ := MonoidHom.id G) :
        Rep.ofMulAction k G (orbit G x) ⟶ Rep.ofMulAction k G X) ▷ M) n =
      map (stabilizer G x).subtype (stabilizerSingleTensorHom x M) n := by
  have := isIso_map_inclusion_of_eq (TauCeti.stabilizer_mk_orbit (G := G) x) M n
  simp only [stabilizerIsoOrbit, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc]
  rw [IsIso.inv_comp_eq, ofMulActionTensorStabilizerIso_inv]
  let F : Rep.ofMulAction k G (orbit G x) ⟶ Rep.ofMulAction k G X :=
    (MulAction.orbitInclusion G x).toRepRes (φ := MonoidHom.id G)
  have hF : F.hom (MonoidAlgebra.single (⟨x, mem_orbit_self x⟩ : orbit G x) 1) =
      MonoidAlgebra.single x 1 :=
    ((MulAction.orbitInclusion G x).toRepRes_hom_single (φ := MonoidHom.id G) _ (1 : k)).trans
      congr(MonoidAlgebra.single $(MulAction.orbitInclusion_apply G x ⟨x, mem_orbit_self x⟩) 1)
  exact map_stabilizerSingleTensorHom_comp_map_whiskerRight F hF
    (TauCeti.stabilizer_mk_orbit x).le M n

variable {ι : Type u} {x : ι → X} (M : Rep.{u} k G)
  (hx : Function.Bijective fun i ↦ (Quotient.mk'' (x i) : orbitRel.Quotient G X)) (n : ℕ)

variable [DecidableEq ι]


/-- **The homology of a permutation representation.** If the family `x` contains exactly one point
of each orbit of `G` on `X`, then `Hₙ(G, k[X] ⊗ M)` is the direct sum of the homology
`Hₙ(Stab (x i), M)` of the stabilizers. -/
def _root_.Rep.groupHomologyOfMulActionTensorEquiv :
    (⨁ i, groupHomology (res (stabilizer G (x i)).subtype M) n) ≃ₗ[k]
      groupHomology (Rep.ofMulAction k G X ⊗ M) n :=
  (DirectSum.congrLinearEquiv fun i ↦ (stabilizerIsoOrbit (x i) M n).toLinearEquiv).trans
    ((TauCeti.isColimitOrbitTensorCofan M hx).groupHomologyDirectSumEquiv n)

/-- On the summand `i`, `Rep.groupHomologyOfMulActionTensorEquiv` is the map that the inclusion
of the stabilizer of `x i` and `m ↦ [x i] ⊗ m` induce. -/
@[simp]
theorem _root_.Rep.groupHomologyOfMulActionTensorEquiv_lof (i : ι)
    (z : groupHomology (res (stabilizer G (x i)).subtype M) n) :
    groupHomologyOfMulActionTensorEquiv M hx n
        (DirectSum.lof k ι (fun i ↦ groupHomology (res (stabilizer G (x i)).subtype M) n) i z) =
      map (stabilizer G (x i)).subtype (stabilizerSingleTensorHom (x i) M) n z := by
  have h := (TauCeti.isColimitOrbitTensorCofan M hx).groupHomologyDirectSumEquiv_lof n i
    ((stabilizerIsoOrbit (x i) M n).hom z)
  rw [groupHomologyOfMulActionTensorEquiv, LinearEquiv.trans_apply]
  refine (congrArg _ ?_).trans (h.trans ?_)
  · simp only [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
    exact congrArg (DirectSum.lof k ι _ i)
      (Iso.toLinearEquiv_apply (stabilizerIsoOrbit (x i) M n) z)
  · exact congr(($(stabilizerIsoOrbit_hom_comp (x i) M n)).hom z)

/-- The equivalence on an additive generator of the direct sum. -/
@[simp]
theorem _root_.Rep.groupHomologyOfMulActionTensorEquiv_of (i : ι)
    (z : groupHomology (res (stabilizer G (x i)).subtype M) n) :
    groupHomologyOfMulActionTensorEquiv M hx n
        (DirectSum.of _ i z) =
      map (stabilizer G (x i)).subtype (stabilizerSingleTensorHom (x i) M) n z := by
  simpa only [DirectSum.lof_eq_of] using groupHomologyOfMulActionTensorEquiv_lof M hx n i z

/-- The inverse equivalence sends a stabilizer class to its summand. -/
@[simp]
theorem _root_.Rep.groupHomologyOfMulActionTensorEquiv_symm_map (i : ι)
    (z : groupHomology (res (stabilizer G (x i)).subtype M) n) :
    (groupHomologyOfMulActionTensorEquiv M hx n).symm
        (map (stabilizer G (x i)).subtype (stabilizerSingleTensorHom (x i) M) n z) =
      DirectSum.lof k ι _ i z := by
  apply (groupHomologyOfMulActionTensorEquiv M hx n).injective
  simpa only [LinearEquiv.apply_symm_apply] using
    (groupHomologyOfMulActionTensorEquiv_lof M hx n i z).symm

end TauCeti.groupHomology
