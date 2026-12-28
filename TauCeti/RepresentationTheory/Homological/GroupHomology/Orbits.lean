/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
public import TauCeti.RepresentationTheory.Homological.GroupHomology.DirectSums
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Permutation
public import TauCeti.RepresentationTheory.OfMulAction.Coinvariants
public import TauCeti.RepresentationTheory.Rep.Permutation.Coproduct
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

For a single point `x` of an arbitrary action, the map `Hₙ(Stab x, k) ⟶ Hₙ(G, k[X])` of Shapiro's
lemma is injective (`TauCeti.groupHomology.mono_map_stabilizerSingleHom`). So the map
`TauCeti.groupHomology.fixedPointMap` of a point fixed by the image of a homomorphism `f` is
injective exactly when `f` is so on the homology of the stabilizer
(`TauCeti.groupHomology.mono_fixedPointMap_iff`).

The coinvariant description of `groupHomology.H0Iso` and the computation of the coinvariants
`Representation.ofMulActionCoinvariantsEquiv` identify `H₀(G, k[X])` with the free module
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
  (H0Iso (Rep.ofMulAction k G X)).toLinearEquiv ≪≫ₗ
    Representation.ofMulActionCoinvariantsEquiv k G X ≪≫ₗ coeffLinearEquiv k

/-- The coordinates of a class are the sums of its coefficients on the orbits. -/
@[simp]
theorem H0EquivOfMulAction_H0π (v : MonoidAlgebra k X) :
    (dsimp% only H0EquivOfMulAction k G X (H0π (Rep.ofMulAction k G X) v)) =
      v.coeff.mapDomain (Quotient.mk (orbitRel G X)) := by
  unfold H0EquivOfMulAction
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, CategoryTheory.Iso.toLinearEquiv_apply,
    H0π_comp_H0Iso_hom_apply, Representation.ofMulActionCoinvariantsEquiv_mk]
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

variable (k) in
/-- The inclusion `k[G x] ⟶ k[X]` of the permutation representation on the orbit of `x`. -/
private abbrev orbitHom (x : X) : Rep.ofMulAction k G (orbit G x) ⟶ Rep.ofMulAction k G X :=
  (MulAction.orbitInclusion G x).toRepRes (φ := MonoidHom.id G)

/-- The inclusion of `k[G x]` in `k[X]` sends `[x]` to `[x]`. -/
private theorem orbitHom_hom_single (x : X) :
    (orbitHom k x).hom (MonoidAlgebra.single (⟨x, mem_orbit_self x⟩ : orbit G x) 1) =
      MonoidAlgebra.single x 1 :=
  ((MulAction.orbitInclusion G x).toRepRes_hom_single (φ := MonoidHom.id G) _ (1 : k)).trans
    congr(MonoidAlgebra.single $(MulAction.orbitInclusion_apply G x ⟨x, mem_orbit_self x⟩) 1)

/-- **Shapiro's lemma for one orbit.** For an arbitrary action of `G` on `X` the map
`Hₙ(Stab x, k) ⟶ Hₙ(G, k[X])` induced by the inclusion of the stabilizer and by `r ↦ r • [x]` is
injective, since the orbit of `x` gives a direct summand of `k[X]`. -/
instance mono_map_stabilizerSingleHom (x : X) (n : ℕ) :
    Mono (map (stabilizer G x).subtype (stabilizerSingleHom k G x) n) := by
  let x' : orbit G x := ⟨x, mem_orbit_self x⟩
  have h : stabilizer G x' = stabilizer G x := TauCeti.stabilizer_orbit_coe x'
  have : IsIso (map (Subgroup.inclusion h.le)
      (isIntertwiningMap_trivial (R := k) k _).toRes n) := by
    -- both coefficient maps are the identity of `k`
    rw [map_congr (φ := (isIntertwiningMap_trivial (R := k) k (Subgroup.inclusion h.le)).toRes)
      (ψ := resInclusionHom (Rep.trivial k G k) h.le) rfl (LinearMap.ext fun v ↦
        (Representation.IsIntertwiningMap.toRes_hom_apply _ v).trans
          (resInclusionHom_hom_apply (Rep.trivial k G k) h.le v).symm) n]
    exact isIso_map_inclusion_of_eq h (Rep.trivial k G k) n
  have hm := mono_comp (map (stabilizer G x').subtype (stabilizerSingleHom k G x') n)
    ((functor k G n).map (orbitHom k x))
  rw [functor_map, map_stabilizerSingleHom_comp_map _ (orbitHom_hom_single x) h.le n] at hm
  exact (mono_comp_iff_of_isIso _ _).1 hm

/-- `fixedPointMap k f x` is injective exactly when `f` induces an injection into the homology of
the stabilizer of `x`. The action need not be transitive. -/
theorem mono_fixedPointMap_iff {H : Type u} [Group H] (f : H →* G) (x : X)
    (hx : f.range ≤ stabilizer G x) (n : ℕ) :
    Mono (fixedPointMap k f x hx n) ↔
      Mono (map (f.codRestrict (stabilizer G x) fun h ↦ hx ⟨h, rfl⟩)
        (isIntertwiningMap_trivial (R := k) k _).toRes n) := by
  rw [fixedPointMap_def]
  exact mono_comp_iff_of_mono _ _

/-- Shapiro's lemma for the orbit of `x`, with the stabilizer of `x` in `X`. -/
private def stabilizerIsoOrbit (x : X) (M : Rep.{u} k G) (n : ℕ) :
    groupHomology (res (stabilizer G x).subtype M) n ≅
      groupHomology (Rep.ofMulAction k G (orbit G x) ⊗ M) n :=
  have h := TauCeti.stabilizer_orbit_coe (⟨x, mem_orbit_self x⟩ : orbit G x)
  have := isIso_map_inclusion_of_eq h M n
  (asIso (map (Subgroup.inclusion h.le)
    (resInclusionHom M h.le) n)).symm ≪≫
    (ofMulActionTensorStabilizerIso (⟨x, mem_orbit_self x⟩ : orbit G x) M n).symm

/-- Inclusion of the orbit gives the stabilizer map on homology. -/
private theorem stabilizerIsoOrbit_hom_comp (x : X) (M : Rep.{u} k G) (n : ℕ) :
    (stabilizerIsoOrbit x M n).hom ≫
      map (MonoidHom.id G) (orbitHom k x ▷ M) n =
      map (stabilizer G x).subtype (stabilizerSingleTensorHom x M) n := by
  have h := TauCeti.stabilizer_orbit_coe (⟨x, mem_orbit_self x⟩ : orbit G x)
  have := isIso_map_inclusion_of_eq h M n
  simp only [stabilizerIsoOrbit, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc]
  rw [IsIso.inv_comp_eq, ofMulActionTensorStabilizerIso_inv]
  exact map_stabilizerSingleTensorHom_comp_map_whiskerRight _ (orbitHom_hom_single x) h.le M n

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
    ((M.isColimitOrbitTensorCofan hx).groupHomologyDirectSumEquiv n)

/-- On the summand `i`, `Rep.groupHomologyOfMulActionTensorEquiv` is the map that the inclusion
of the stabilizer of `x i` and `m ↦ [x i] ⊗ m` induce. -/
@[simp]
theorem _root_.Rep.groupHomologyOfMulActionTensorEquiv_lof (i : ι)
    (z : groupHomology (res (stabilizer G (x i)).subtype M) n) :
    groupHomologyOfMulActionTensorEquiv M hx n
        (DirectSum.lof k ι (fun i ↦ groupHomology (res (stabilizer G (x i)).subtype M) n) i z) =
      map (stabilizer G (x i)).subtype (stabilizerSingleTensorHom (x i) M) n z := by
  have h := (M.isColimitOrbitTensorCofan hx).groupHomologyDirectSumEquiv_lof n i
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
