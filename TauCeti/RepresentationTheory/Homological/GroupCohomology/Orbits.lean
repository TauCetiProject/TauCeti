/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Permutation.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Products
public import TauCeti.RepresentationTheory.Rep.Permutation.Product
import TauCeti.GroupTheory.GroupAction.Hom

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
  exact ihomOfMulActionStabilizerIso (⟨x, mem_orbit_self x⟩ : orbit G x) M n ≪≫
    (groupCohomology.mapIso
      (B := res (stabilizer G x).subtype M)
      (A := res (stabilizer G (⟨x, mem_orbit_self x⟩ : orbit G x)).subtype M)
      ((MulEquiv.subgroupCongr h).symm) (LinearEquiv.refl k M.V) (fun _ ↦ rfl) n).symm

/-- The orbit component is restriction followed by evaluation. -/
private theorem map_orbitRestrict_comp (x : X) (M : Rep.{u} k G) (n : ℕ) :
    map (MonoidHom.id G) (M.orbitRestrict x) n ≫ (orbitStabilizerIso x M n).hom =
      map (stabilizer G x).subtype (stabilizerEvalHom x M) n := by
  have h : stabilizer G (⟨x, mem_orbit_self x⟩ : orbit G x) = stabilizer G x :=
    (MulAction.stabilizer_eq_of_injective (Subtype.val : orbit G x → X) Subtype.val_injective
      fun _ ↦ rfl).symm
  simp only [orbitStabilizerIso, Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
  rw [Iso.comp_inv_eq, ihomOfMulActionStabilizerIso_hom]
  erw [_root_.groupCohomology.mapIso_hom]
  erw [map_comp_map_stabilizerEvalHom (M.orbitRestrict x)
    (fun ℓ ↦ M.orbitRestrict_hom_apply x ℓ ⟨x, mem_orbit_self x⟩ 1) h.le n]
  refine congrArg (map (stabilizer G x).subtype (stabilizerEvalHom x M) n ≫ ·) ?_
  refine _root_.groupCohomology.map_congr ?_ ?_ n
  · apply MonoidHom.ext
    intro z
    apply Subtype.ext
    simp only [Subgroup.coe_inclusion, MulEquiv.symm_symm]
    exact (MulEquiv.subgroupCongr_apply h z).symm
  · apply LinearMap.ext
    intro z
    erw [Rep.hom_id]

variable {ι : Type u} {x : ι → X} (M : Rep.{u} k G)
  (hx : Function.Bijective fun i ↦ (Quotient.mk'' (x i) : orbitRel.Quotient G X)) (n : ℕ)

/-- **The cohomology of the maps out of a permutation representation.** If the family `x` contains
exactly one point of each orbit of `G` on `X`, then `Hⁿ(G, Hom(k[X], M))` is the product of the
cohomology `Hⁿ(Stab (x i), M)` of the stabilizers. -/
def _root_.Rep.groupCohomologyIhomOfMulActionEquiv :
    groupCohomology ((Rep.ihom (Rep.ofMulAction k G X)).obj M) n ≃ₗ[k]
      ∀ i, groupCohomology (res (stabilizer G (x i)).subtype M) n :=
  ((M.isLimitIhomOrbitFan hx).groupCohomologyPiEquiv n).trans
    (LinearEquiv.piCongrRight fun i ↦ (orbitStabilizerIso (x i) M n).toLinearEquiv)

/-- The component of `Rep.groupCohomologyIhomOfMulActionEquiv` at `i` is the map that the
inclusion of the stabilizer of `x i` and `F ↦ F [x i]` induce. -/
@[simp]
theorem _root_.Rep.groupCohomologyIhomOfMulActionEquiv_apply
    (z : groupCohomology ((Rep.ihom (Rep.ofMulAction k G X)).obj M) n) (i : ι) :
    M.groupCohomologyIhomOfMulActionEquiv hx n z i =
      map (stabilizer G (x i)).subtype (stabilizerEvalHom (x i) M) n z := by
  refine (congrArg (orbitStabilizerIso (x i) M n).hom
    ((M.isLimitIhomOrbitFan hx).groupCohomologyPiEquiv_apply n z i)).trans ?_
  exact congr(($(map_orbitRestrict_comp (x i) M n)).hom z)

/-- Evaluating the cohomology class assembled from a family recovers its component. -/
@[simp]
theorem _root_.Rep.groupCohomologyIhomOfMulActionEquiv_symm_eval
    (z : ∀ i, groupCohomology (res (stabilizer G (x i)).subtype M) n) (i : ι) :
    map (stabilizer G (x i)).subtype (stabilizerEvalHom (x i) M) n
      ((M.groupCohomologyIhomOfMulActionEquiv hx n).symm z) = z i := by
  rw [← M.groupCohomologyIhomOfMulActionEquiv_apply hx n, LinearEquiv.apply_symm_apply]

end TauCeti.groupCohomology
