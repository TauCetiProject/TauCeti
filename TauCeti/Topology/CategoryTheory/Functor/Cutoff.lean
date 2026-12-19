/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Cutoff
public import TauCeti.Topology.CategoryTheory.Functor.EssentialEquivalence

import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Pushing cutoff functions forward along fully faithful functors

Let `F : C ⥤ D` be a fully faithful functor and `c` a cutoff function on the objects of `C`
(`TauCeti.Quiver.IsCutoff`). Summing `c` over the fibres of the object map gives the function

`φ y = ∑ᶠ x ∈ F.obj ⁻¹' {y}, c x`

on the objects of `D`. This file shows that `φ` behaves like a cutoff function of `D` when `F` is
an essential equivalence, as for a refinement of an orbifold presentation, or the comparison of
two presentations of the same orbifold.

* **The sums.** For an arrow `e : F x ≅ y`, the sum of `φ` over the targets of the arrows out of `y`
  is the sum of `c` over the targets of the arrows out of `x`
  (`CategoryTheory.Functor.finsum_mem_preimage_left_singleton_finsum_mem_preimage_obj_eq_of_iso`).
  An arrow `F x ⟶ w` together with a point `z` of the fibre over `w` is the image of exactly one
  arrow `x ⟶ z`, since `F` is fully faithful. Counting arrows by their targets, both sums are
  `∑ᶠ z, |x ⟶ z| • c z`. So when `F` is essentially surjective onto a groupoid these sums are
  all `1`
  (`TauCeti.Quiver.IsCutoff.finsum_mem_preimage_left_singleton_finsum_mem_preimage_obj_eq_one`).
* **Continuity.** If the object map of `F` is a local homeomorphism and `F` is topologically
  essentially surjective (`CategoryTheory.Functor.IsTopologicallyEssSurj`), then the points of
  the support of `c` lying over a compact set form a compact set
  (`TauCeti.Quiver.IsCutoff.isCompact_preimage_obj_inter_tsupport`): over a compact set they are
  the targets of arrows out of a compact set, and the cutoff condition makes those arrows a
  compact set. Hence the fibre sums `φ` of a continuous cutoff function are continuous
  (`TauCeti.Quiver.IsCutoff.continuous_finsum_mem_preimage_obj`).

These are the two properties of `φ` with which the weighted integral of an orbifold is shown to be
invariant under essential equivalences of its presentations, in
`TauCeti.Geometry.Manifold.Groupoid.WeightedIntegral.Morita`.

## References

* A. Weinstein, *The volume of a differentiable stack*, Lett. Math. Phys. 90 (2009), 353–371
  (cutoff functions and the invariance of the volume under Morita equivalence).
* M. Crainic and J. N. Mestre, *Measures on differentiable stacks*, J. Noncommut. Geom. 13 (2019),
  1235–1294.
-/

public section

open Set Topology CategoryTheory

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Category D]

/-- **Fibre sums along a fully faithful functor.** Let `F : C ⥤ D` be fully faithful, `g` a real
function on the objects of `C` and `e : F x ≅ y`, where only finitely many arrows out of `x` have
their target in the support of `g`. Summing `g` over the fibres of the object map of `F` gives a
function on the objects of `D` whose sum over the targets of the arrows out of `y` is the sum of
`g` over the targets of the arrows out of `x`. -/
theorem finsum_mem_preimage_left_singleton_finsum_mem_preimage_obj_eq_of_iso (F : C ⥤ D)
    [F.Full] [F.Faithful] (g : C → ℝ) {x : C} {y : D} (e : F.obj x ≅ y)
    (hg : (Quiver.Total.left ⁻¹' {x} ∩ Quiver.Total.right ⁻¹' Function.support g).Finite) :
    ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {y}, ∑ᶠ z ∈ F.obj ⁻¹' {a.right}, g z =
      ∑ᶠ b ∈ Quiver.Total.left ⁻¹' {x}, g b.right := by
  set φ : D → ℝ := fun w ↦ ∑ᶠ z ∈ F.obj ⁻¹' {w}, g z
  -- The arrows out of `F x` with target in the support of `φ` are images of arrows out of `x`
  -- with target in the support of `g`.
  have hφ :
      (Quiver.Total.left ⁻¹' {F.obj x} ∩ Quiver.Total.right ⁻¹' Function.support φ).Finite := by
    refine (hg.image F.toPrefunctor.mapTotal).subset fun a ⟨ha, haφ⟩ ↦ ?_
    obtain ⟨z, hz, hgz⟩ := exists_ne_zero_of_finsum_mem_ne_zero haφ
    refine ⟨⟨x, z, F.preimage (Quiver.homOfEq a.hom ha (Eq.symm hz))⟩, ⟨rfl, hgz⟩, ?_⟩
    simpa using Quiver.Total.mk_homOfEq a ha (Eq.symm hz)
  -- The function `z ↦ |x ⟶ z| • g z` has finite support.
  have hsupp : (Function.support fun z ↦ (Nat.card (x ⟶ z) : ℝ) * g z).Finite := by
    refine (hg.image Quiver.Total.right).subset fun z hz ↦ ?_
    obtain ⟨hcard, hgz⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨b⟩ := (Nat.card_ne_zero.1 (Nat.cast_ne_zero.1 hcard)).1
    exact ⟨⟨x, z, b⟩, ⟨rfl, hgz⟩, rfl⟩
  have hfib := TauCeti.finsum_mem_fiberwise F.obj univ (fun z ↦ (Nat.card (x ⟶ z) : ℝ) * g z)
    (by rwa [preimage_univ, univ_inter])
  rw [finsum_mem_univ, preimage_univ, finsum_mem_univ] at hfib
  calc ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {y}, φ a.right
      = ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {F.obj x}, φ a.right :=
        (Quiver.Total.finsum_mem_preimage_left_singleton_eq_of_iso φ e).symm
    _ = ∑ᶠ w, Nat.card (F.obj x ⟶ w) • φ w :=
        Quiver.Total.finsum_mem_preimage_left_singleton_eq_finsum_natCard_smul φ _ hφ
    _ = ∑ᶠ w, ∑ᶠ z ∈ F.obj ⁻¹' {w}, (Nat.card (x ⟶ z) : ℝ) * g z := by
        -- An arrow `F x ⟶ F z` is the image of exactly one arrow `x ⟶ z`.
        refine finsum_congr fun w ↦ ?_
        rw [nsmul_eq_mul, mul_finsum_mem]
        refine finsum_mem_congr rfl fun z (hz : F.obj z = w) ↦ ?_
        rw [← hz, Nat.card_congr (FullyFaithful.ofFullyFaithful F).homEquiv.symm]
    _ = ∑ᶠ b ∈ Quiver.Total.left ⁻¹' {x}, g b.right := by
        rw [hfib, Quiver.Total.finsum_mem_preimage_left_singleton_eq_finsum_natCard_smul g x hg]
        exact finsum_congr fun z ↦ (nsmul_eq_mul _ _).symm

end CategoryTheory.Functor

namespace TauCeti.Quiver.IsCutoff

variable {C D : Type*} [Category C] [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
  {c : C → ℝ}

section Groupoid

variable [Groupoid D]

/-- **Pushing a cutoff function forward along an essentially surjective fully faithful functor.**
Let the source map of `C` be a local homeomorphism, `c` a cutoff function on `C`, and `F : C ⥤ D`
an essentially surjective fully faithful functor into a groupoid. Then the fibre sums
`y ↦ ∑ᶠ x ∈ F.obj ⁻¹' {y}, c x` sum to one over the targets of the arrows out of every object of
`D`. -/
theorem finsum_mem_preimage_left_singleton_finsum_mem_preimage_obj_eq_one (hc : IsCutoff c)
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) (F : C ⥤ D) [F.Full]
    [F.Faithful] [F.EssSurj] (y : D) :
    ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {y}, ∑ᶠ z ∈ F.obj ⁻¹' {a.right}, c z = 1 := by
  rw [F.finsum_mem_preimage_left_singleton_finsum_mem_preimage_obj_eq_of_iso c
    (F.objObjPreimageIso y) ((hc.finite_preimage_left_singleton_inter hs _).subset
      (inter_subset_inter_right _ (preimage_mono (subset_tsupport c)))),
    hc.finsum_eq_one]

end Groupoid

variable [Category D] [TopologicalSpace D] [TopologicalSpace (Quiver.Total D)]

/-- Let `F : C ⥤ D` be full and topologically essentially surjective, with continuous object map
into a Hausdorff space, and let every object of `C` have a compact neighbourhood. If the target
map of `C` is continuous, then for every compact set `K` of objects of `D`, the points of the
support of a cutoff function on `C` lying over `K` form a compact set. -/
theorem isCompact_preimage_obj_inter_tsupport [T2Space D] [WeaklyLocallyCompactSpace C]
    (hc : IsCutoff c) (ht : Continuous (Quiver.Total.right : Quiver.Total C → C)) {F : C ⥤ D}
    [F.Full] (hFo : Continuous F.obj) (hF : F.IsTopologicallyEssSurj) {K : Set D}
    (hK : IsCompact K) : IsCompact (F.obj ⁻¹' K ∩ tsupport c) := by
  -- Every such point is the target of an arrow out of a compact set `K'`.
  obtain ⟨K', hK', hKK'⟩ := hF.exists_isCompact_forall_mem_exists_nonempty_hom hK
  refine ((hc.isCompact_preimage_inter hK').image ht).of_isClosed_subset
    ((hK.isClosed.preimage hFo).inter (isClosed_tsupport c)) fun z ⟨hzK, hzc⟩ ↦ ?_
  obtain ⟨x, hx, ⟨u⟩⟩ := hKK' _ hzK
  exact ⟨⟨x, z, F.preimage u⟩, ⟨hx, hzc⟩, rfl⟩

/-- **The fibre sums of a continuous cutoff function are continuous.** Let `F : C ⥤ D` be full and
topologically essentially surjective, with object map a local homeomorphism of Hausdorff spaces in
which every point has a compact neighbourhood. If the target map of `C` is continuous, then for a
continuous cutoff function `c` on `C` the function `y ↦ ∑ᶠ x ∈ F.obj ⁻¹' {y}, c x` is
continuous. -/
theorem continuous_finsum_mem_preimage_obj [T2Space C] [T2Space D] [WeaklyLocallyCompactSpace C]
    [WeaklyLocallyCompactSpace D] (hc : IsCutoff c) (hcc : Continuous c)
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C)) {F : C ⥤ D} [F.Full]
    (hFo : IsLocalHomeomorph F.obj) (hF : F.IsTopologicallyEssSurj) :
    Continuous fun y ↦ ∑ᶠ x ∈ F.obj ⁻¹' {y}, c x :=
  hFo.continuous_finsum_mem_preimage_singleton hcc fun _ hK ↦
    hc.isCompact_preimage_obj_inter_tsupport ht hFo.continuous hF hK

end TauCeti.Quiver.IsCutoff
