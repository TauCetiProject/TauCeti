/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Closed.Products
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Permutation
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Products
public import TauCeti.RepresentationTheory.Rep.PermutationCoproduct
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
import TauCeti.RepresentationTheory.Rep.Ihom
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Cohomology with coefficients in the maps out of a permutation representation

Let a group `G` act on a set `X`, and let `x i` be a family of points that contains exactly one
point of each orbit. For every representation `M` of `G`, the cohomology of `Hom(k[X], M)` is the
product of the cohomology of the stabilizers:
`Hⁿ(G, Hom(k[X], M)) ≃ ∏ i, Hⁿ(Stab (x i), M)`.
The component at `i` is the map that the inclusion of the stabilizer and `F ↦ F [x i]` induce. The
number of orbits can be infinite. The case of one orbit is Shapiro's lemma for a transitive
permutation representation, `TauCeti.groupCohomology.ihomOfMulActionStabilizerIso`.

## Main definitions and results

* `Rep.groupCohomologyIhomOfMulActionEquiv`: the equivalence above.
* `Rep.groupCohomologyIhomOfMulActionEquiv_apply`: its components.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, §§5–6.
-/

public section

noncomputable section

open CategoryTheory Limits _root_.MulAction _root_.Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] {X : Type u} [MulAction G X]

/-- Shapiro's lemma for the orbit of `x`, with the stabilizer of `x` in `X`. -/
private def orbitStabilizerIso (x : X) (M : Rep.{u} k G) (n : ℕ) :
    groupCohomology ((Rep.ihom (Rep.ofMulAction k G (orbit G x))).obj M) n ≅
      groupCohomology (res (stabilizer G x).subtype M) n := by
  have h : stabilizer G (⟨x, mem_orbit_self x⟩ : orbit G x) = stabilizer G x :=
    (MulAction.stabilizer_eq_of_injective (Subtype.val : orbit G x → X) Subtype.val_injective
      fun _ ↦ rfl).symm
  have := isIso_map_inclusion_of_eq h M n
  exact ihomOfMulActionStabilizerIso (⟨x, mem_orbit_self x⟩ : orbit G x) M n ≪≫
    (asIso (map (Subgroup.inclusion h.le)
      (𝟙 (res (stabilizer G (⟨x, mem_orbit_self x⟩ : orbit G x)).subtype M)) n)).symm

/-- The restriction of linear maps from `k[X]` to the orbit of `x`. -/
private def orbitRestrict (x : X) (M : Rep.{u} k G) :
    (Rep.ihom (Rep.ofMulAction k G X)).obj M ⟶
      (Rep.ihom (Rep.ofMulAction k G (orbit G x))).obj M :=
  (MonoidalClosed.pre ((MulAction.orbitInclusion G x).toRepRes (φ := MonoidHom.id G) :
    Rep.ofMulAction k G (orbit G x) ⟶ Rep.ofMulAction k G X)).app M

/-- Restricting to the orbit preserves evaluation at its representative. -/
private theorem orbitRestrict_hom_apply (x : X) (M : Rep.{u} k G) (ℓ : MonoidAlgebra k X →ₗ[k] M) :
    DFunLike.coe (F := MonoidAlgebra k (orbit G x) →ₗ[k] M) ((orbitRestrict x M).hom ℓ)
      (MonoidAlgebra.single ⟨x, mem_orbit_self x⟩ 1) = ℓ (MonoidAlgebra.single x 1) := by
  let F : Rep.ofMulAction k G (orbit G x) ⟶ Rep.ofMulAction k G X :=
    (MulAction.orbitInclusion G x).toRepRes (φ := MonoidHom.id G)
  have hF : F.hom (MonoidAlgebra.single (⟨x, mem_orbit_self x⟩ : orbit G x) 1) =
      MonoidAlgebra.single x 1 :=
    ((MulAction.orbitInclusion G x).toRepRes_hom_single (φ := MonoidHom.id G) _ (1 : k)).trans
      congr(MonoidAlgebra.single $(MulAction.orbitInclusion_apply G x ⟨x, mem_orbit_self x⟩) 1)
  exact (pre_app_hom_apply F M ℓ _).trans (congrArg ℓ hF)

/-- The orbit component is restriction followed by evaluation. -/
private theorem map_orbitRestrict_comp (x : X) (M : Rep.{u} k G) (n : ℕ) :
    map (MonoidHom.id G) (orbitRestrict x M) n ≫ (orbitStabilizerIso x M n).hom =
      map (stabilizer G x).subtype (stabilizerEvalHom x M) n := by
  have h : stabilizer G (⟨x, mem_orbit_self x⟩ : orbit G x) = stabilizer G x :=
    (MulAction.stabilizer_eq_of_injective (Subtype.val : orbit G x → X) Subtype.val_injective
      fun _ ↦ rfl).symm
  have := isIso_map_inclusion_of_eq h M n
  simp only [orbitStabilizerIso, Iso.trans_hom, Iso.symm_hom, asIso_inv, ← Category.assoc]
  rw [IsIso.comp_inv_eq, ihomOfMulActionStabilizerIso_hom]
  exact map_comp_map_stabilizerEvalHom (orbitRestrict x M) (orbitRestrict_hom_apply x M)
    h.le n

variable {ι : Type u} {x : ι → X} (M : Rep.{u} k G)
  (hx : Function.Bijective fun i ↦ (Quotient.mk'' (x i) : orbitRel.Quotient G X)) (n : ℕ)

/-- `Hom(k[X], M)` is the product of the representations `Hom(k[G • x i], M)`. -/
private def isLimitOrbitFan :
    IsLimit (Fan.mk ((Rep.ihom (Rep.ofMulAction k G X)).obj M) fun i ↦ orbitRestrict (x i) M) :=
  MonoidalClosed.isLimitFanPreOfIsColimit (isColimitOrbitCofan k hx) M

/-- **The cohomology of the maps out of a permutation representation.** If the family `x` contains
exactly one point of each orbit of `G` on `X`, then `Hⁿ(G, Hom(k[X], M))` is the product of the
cohomology `Hⁿ(Stab (x i), M)` of the stabilizers. -/
def _root_.Rep.groupCohomologyIhomOfMulActionEquiv :
    groupCohomology ((Rep.ihom (Rep.ofMulAction k G X)).obj M) n ≃ₗ[k]
      ∀ i, groupCohomology (res (stabilizer G (x i)).subtype M) n :=
  ((isLimitOrbitFan M hx).groupCohomologyPiEquiv n).trans
    (LinearEquiv.piCongrRight fun i ↦ (orbitStabilizerIso (x i) M n).toLinearEquiv)

/-- The component of `Rep.groupCohomologyIhomOfMulActionEquiv` at `i` is the map that the
inclusion of the stabilizer of `x i` and `F ↦ F [x i]` induce. -/
@[simp]
theorem _root_.Rep.groupCohomologyIhomOfMulActionEquiv_apply
    (z : groupCohomology ((Rep.ihom (Rep.ofMulAction k G X)).obj M) n) (i : ι) :
    M.groupCohomologyIhomOfMulActionEquiv hx n z i =
      map (stabilizer G (x i)).subtype (stabilizerEvalHom (x i) M) n z := by
  refine (congrArg (orbitStabilizerIso (x i) M n).hom
    ((isLimitOrbitFan M hx).groupCohomologyPiEquiv_apply n z i)).trans ?_
  exact congr(($(map_orbitRestrict_comp (x i) M n)).hom z)

end TauCeti.groupCohomology
