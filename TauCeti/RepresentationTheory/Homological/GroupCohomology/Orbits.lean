/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Hom
public import TauCeti.RepresentationTheory.Augmentation.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Permutation.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Products
public import TauCeti.RepresentationTheory.Rep.Permutation.Product

/-!
# Cohomology with coefficients in the maps out of a permutation representation

Let a group `G` act on a set `X`, and let `x i` be a family of points that contains exactly one
point of each orbit. For every representation `M` of `G`, the cohomology of `Hom(k[X], M)` is the
product of the cohomology of the stabilizers:
`Hⁿ(G, Hom(k[X], M)) ≃ ∏ i, Hⁿ(Stab (x i), M)`.
The component at `i` is the map that the inclusion of the stabilizer and `F ↦ F [x i]` induce. The
number of orbits can be infinite. The case of one orbit is Shapiro's lemma for a transitive
permutation representation, `TauCeti.groupCohomology.ihomOfMulActionStabilizerIso`.

The constant cochains `M ⟶ Hom(k[X], M)` (`TauCeti.constCochain`) induce, through this
equivalence, the restrictions `Hⁿ(G, M) → ∏ i, Hⁿ(Stab (x i), M)` to the stabilizers
(`Rep.resStabilizers`). In degree zero these restrictions are injective whenever the family is
nonempty.

## Main definitions and results

* `Rep.groupCohomologyIhomOfMulActionEquiv`: the equivalence above.
* `Rep.groupCohomologyIhomOfMulActionEquiv_apply`: its components.
* `Rep.groupCohomologyIhom_eq_zero_iff_of_surjective`: the components detect whether a class
  vanishes as soon as the family meets every orbit.
* `Rep.resStabilizers`: the restrictions to the stabilizers of a family of points.
* `TauCeti.groupCohomology.map_pre_toRepRes_comp_map_stabilizerEvalHom`: precomposition with the
  linear extension of an equivariant map induces restriction between stabilizers.
* `Rep.groupCohomologyIhomOfMulActionEquiv_map_constCochain`: the constant cochains induce the
  restrictions to the stabilizers.
* `Rep.resStabilizers_zero_injective`: restriction to the stabilizers is injective in degree
  zero.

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

/-- If the family `x` meets every orbit of `G` on `X`, possibly more than once, then a class in
`Hⁿ(G, Hom(k[X], M))` vanishes exactly when its image in the cohomology of the stabilizer of every
`x i` does. -/
theorem _root_.Rep.groupCohomologyIhom_eq_zero_iff_of_surjective {ι : Type*} {x : ι → X}
    (hx : Function.Surjective fun i ↦ (Quotient.mk'' (x i) : orbitRel.Quotient G X))
    (z : groupCohomology ((Rep.ihom (Rep.ofMulAction k G X)).obj M) n) :
    z = 0 ↔ ∀ i, map (stabilizer G (x i)).subtype (stabilizerEvalHom (x i) M) n z = 0 := by
  refine ⟨fun hz i ↦ hz ▸ map_zero (map _ (stabilizerEvalHom (x i) M) n).hom, fun h ↦ ?_⟩
  -- Choose one member of the family in each orbit and use the equivalence for this subfamily.
  obtain ⟨g, hg⟩ := hx.hasRightInverse
  have hb : Function.Bijective fun q ↦ (Quotient.mk'' (x (g q)) : orbitRel.Quotient G X) :=
    (funext hg : _ = id) ▸ Function.bijective_id
  exact (M.groupCohomologyIhomOfMulActionEquiv hb n).map_eq_zero_iff.1 <| funext fun q ↦
    (M.groupCohomologyIhomOfMulActionEquiv_apply hb n z q).trans (h (g q))

end TauCeti.groupCohomology

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] {X : Type u} [MulAction G X]
  {ι : Type u} (M : Rep.{u} k G) (x : ι → X) (n : ℕ)

/-- The restrictions `Hⁿ(G, M) → ∏ᵢ Hⁿ(G_{x i}, M)` to the stabilizers of a family of points. -/
def _root_.Rep.resStabilizers :
    groupCohomology M n →ₗ[k] ∀ i, groupCohomology (res (stabilizer G (x i)).subtype M) n :=
  LinearMap.pi fun i ↦
    (map (stabilizer G (x i)).subtype (𝟙 (res (stabilizer G (x i)).subtype M)) n).hom

@[simp]
theorem _root_.Rep.resStabilizers_apply (c : groupCohomology M n) (i : ι) :
    M.resStabilizers x n c i =
      map (stabilizer G (x i)).subtype (𝟙 (res (stabilizer G (x i)).subtype M)) n c :=
  (rfl)

/-- In degree zero, restriction to the stabilizers of a nonempty family of points is injective:
it is the inclusion of the invariants of `G` into the invariants of a stabilizer. -/
theorem _root_.Rep.resStabilizers_zero_injective [Nonempty ι] :
    Function.Injective (M.resStabilizers x 0) := by
  let i : ι := Classical.arbitrary ι
  let φ := map (stabilizer G (x i)).subtype (𝟙 (res (stabilizer G (x i)).subtype M)) 0
  -- Read on invariants, restriction in degree zero is the identity of the underlying module.
  have hφ : Mono (φ ≫ (H0Iso _).hom ≫ (shortComplexH0 _).f) := by
    rw [map_H0Iso_hom_f]
    infer_instance
  have : Mono φ := mono_of_mono _ ((H0Iso _).hom ≫ (shortComplexH0 _).f)
  exact fun c c' h ↦ (ModuleCat.mono_iff_injective φ).1 this (congr_fun h i)

/-- For every point `y`, the constant cochains followed by the evaluation at `y` induce the
restriction to the stabilizer of `y`. -/
@[reassoc]
theorem map_constCochain_comp_map_stabilizerEvalHom (y : X) :
    map (MonoidHom.id G) (constCochain k X M) n ≫
        map (stabilizer G y).subtype (stabilizerEvalHom y M) n =
      map (stabilizer G y).subtype (𝟙 (res (stabilizer G y).subtype M)) n := by
  rw [← map_comp]
  refine map_congr (MonoidHom.id_comp _) (LinearMap.ext fun (m : M) ↦ ?_) n
  -- The composite of coefficient maps, read at `m` as an element of `M`.
  change (stabilizerEvalHom y M).hom ((constCochain k X M).hom m) = m
  refine (stabilizerEvalHom_hom_apply y M ((constCochain k X M).hom m)).trans ?_
  refine (constCochain_hom_apply k X M m (MonoidAlgebra.single y 1)).trans ?_
  simp

/-- For an equivariant map `f : X →[G] Y` with `f a = b`, precomposition with the linear extension
`k[X] ⟶ k[Y]` of `f` followed by the evaluation at `a` induces the evaluation at `b` followed by
the restriction from the stabilizer of `b` to the stabilizer of `a`. -/
@[reassoc]
theorem map_pre_toRepRes_comp_map_stabilizerEvalHom {Y : Type u} [MulAction G Y] (f : X →[G] Y)
    {a : X} {b : Y} (h : f a = b) :
    map (MonoidHom.id G) ((MonoidalClosed.pre (f.toRepRes (φ := MonoidHom.id G) :
          Rep.ofMulAction k G X ⟶ Rep.ofMulAction k G Y)).app M) n ≫
        map (stabilizer G a).subtype (stabilizerEvalHom a M) n =
      map (stabilizer G b).subtype (stabilizerEvalHom b M) n ≫
        map (Subgroup.inclusion (f.stabilizer_le_of_apply_eq h))
          (𝟙 (res (stabilizer G a).subtype M)) n := by
  let φ : Rep.ofMulAction k G X ⟶ Rep.ofMulAction k G Y := f.toRepRes (φ := MonoidHom.id G)
  have hφ : φ.hom (MonoidAlgebra.single a 1) = MonoidAlgebra.single b 1 :=
    (f.toRepRes_hom_single (φ := MonoidHom.id G) a 1).trans
      (congrArg (MonoidAlgebra.single · 1) h)
  exact map_comp_map_stabilizerEvalHom ((MonoidalClosed.pre φ).app M)
    (fun ℓ ↦ (Rep.pre_app_hom_apply φ M ℓ (MonoidAlgebra.single a 1)).trans (congrArg ℓ hφ))
    (f.stabilizer_le_of_apply_eq h) n

variable {x} (hx : Function.Bijective fun i ↦ (Quotient.mk'' (x i) : orbitRel.Quotient G X))

include hx in
/-- Through Shapiro's lemma on the orbits, the constant cochains induce the restrictions to the
stabilizers of the orbit representatives. -/
theorem _root_.Rep.groupCohomologyIhomOfMulActionEquiv_map_constCochain
    (c : groupCohomology M n) :
    M.groupCohomologyIhomOfMulActionEquiv hx n (map (MonoidHom.id G) (constCochain k X M) n c) =
      M.resStabilizers x n c := by
  funext i
  rw [Rep.groupCohomologyIhomOfMulActionEquiv_apply, Rep.resStabilizers_apply]
  exact congr(($(map_constCochain_comp_map_stabilizerEvalHom M n (x i))).hom c)

end TauCeti.groupCohomology
