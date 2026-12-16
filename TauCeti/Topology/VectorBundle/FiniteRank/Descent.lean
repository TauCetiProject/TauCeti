/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Dual
public import TauCeti.Topology.VectorBundle.FiniteRank.ExteriorPower
public import TauCeti.Topology.VectorBundle.FiniteRank.Tensor

/-!
# Descent of bundle maps along quotient maps

Let `p : C(X, Y)` be a quotient map, for instance the orbit projection of a group action
(`MulAction.isOpenQuotientMap_quotientMk`), and let `A`, `D` be finite-rank cores over `Y`. A
bundle map `a : A.pullback p ⟶ D.pullback p` has, at `x : X`, a fibre map `a.fiberMap x`
between the fibres of `A` and `D` over `p x`. When these fibre maps only depend on `p x`
(`Function.FactorsThrough a.fiberMap p`), they define a family of fibre maps over `Y`.
It is continuous because over the open chart domains `p` restricts to quotient maps
(`Topology.IsQuotientMap.restrictPreimage_isOpen`), so it is a bundle map
`FiniteRankBundleCore.descendMap hp a ha : A ⟶ D` whose pullback along `p` is `a`
(`FiniteRankBundleCore.pullbackMap_descendMap`). Conversely every bundle map `A ⟶ D` is the
descent of its pullback, and pulling back along a surjection is injective on bundle maps
(`FiniteRankBundleCore.pullbackMap_injective`), so pullback along `p` identifies the bundle
maps `A ⟶ D` with the bundle maps between the pullbacks whose fibre maps factor through `p`
(`FiniteRankBundleCore.descendMapEquiv`). Over a complete field the descended map is an
isomorphism exactly when the map upstairs is (`FiniteRankBundleCore.isIso_descendMap_iff`).

Descent is compatible with the bundle operations on finite-rank cores, all of which commute
strictly with pullback:

* composition and identities (`FiniteRankBundleCore.descendMap_comp`,
  `FiniteRankBundleCore.descendMap_id`);
* pullback along a commutative square of base maps
  (`FiniteRankBundleCore.pullbackMap_descendMap_of_comp_eq`);
* transposition of bundle maps between the duals (`FiniteRankBundleCore.descendMap_dualMap`);
* tensor products of bundle maps (`FiniteRankBundleCore.descendMap_tensorHom`);
* every continuous coordinate functor (`FiniteRankBundleCore.descendMap_mapHom`), in particular
  exterior powers (`FiniteRankBundleCore.descendMap_exteriorPower_map`) and hence determinants:
  the determinant line `A.det` is the exterior power of `A` in degree `A.rank`
  (`FiniteRankBundleCore.det_def`), on which a bundle map acts through that exterior power.

For the orbit projection of a group action, the fibre maps factor through it exactly when they
are invariant (`TauCeti.MulAction.factorsThrough_quotientMk_iff`), so these are the descents of
invariant bundle maps between pulled-back bundles to bundle maps over the orbit space.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Chapter 21 (quotients by
  group actions).
* Norman Steenrod, *The Topology of Fibre Bundles*, §§2–3 (bundle maps and transition functions).
-/

public section

open Bundle CategoryTheory Function Topology VectorBundleCore

namespace TauCeti.FiniteRankBundleCore

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

section Injective

/-- Pulling back along a surjective map is injective on bundle maps: a bundle map is determined
by its fibre maps, and every fibre of the base is a fibre of the pullback. -/
theorem pullbackMap_injective {p : C(X, Y)} (hp : Surjective p) {A D : FiniteRankBundleCore 𝕜 Y} :
    Injective fun a : A ⟶ D ↦ pullbackMap a p := by
  intro a b hab
  ext1 y
  obtain ⟨x, rfl⟩ := hp y
  rw [← fiberMap_pullbackMap a p x, ← fiberMap_pullbackMap b p x]
  exact congrArg (fun c : A.pullback p ⟶ D.pullback p ↦ c.fiberMap x) hab

/-- The fibre maps of a pulled-back bundle map factor through the base map. -/
theorem factorsThrough_fiberMap_pullbackMap {A D : FiniteRankBundleCore 𝕜 Y} (b : A ⟶ D)
    (p : C(X, Y)) : FactorsThrough (pullbackMap b p).fiberMap p := fun x x' h ↦ by
  rw [fiberMap_pullbackMap, fiberMap_pullbackMap, h]

end Injective

variable {p : C(X, Y)} (hp : IsQuotientMap p) {A D C : FiniteRankBundleCore 𝕜 Y}

include hp in
/-- Fibre maps of a bundle map between pullbacks along a quotient map that factor through the
quotient map form a continuous family over the base, read in any two charts. -/
private theorem continuousOn_inChartCoordinates_extend (a : A.pullback p ⟶ D.pullback p)
    (ha : FactorsThrough a.fiberMap p) (i j : Y) :
    ContinuousOn (fun y ↦ A.core.inChartCoordinates D.core i j y
        (extend p (a.fiberMap : X → (Fin A.rank → 𝕜) →L[𝕜] Fin D.rank → 𝕜) 0 y))
      (A.core.baseSet i ∩ D.core.baseSet j) := by
  have hS : IsOpen (A.core.baseSet i ∩ D.core.baseSet j) :=
    (A.core.isOpen_baseSet i).inter (D.core.isOpen_baseSet j)
  -- Over the open chart intersection, `p` restricts to a quotient map, and the family read
  -- through it is the continuous family upstairs.
  rw [continuousOn_iff_continuous_domRestrict, (hp.restrictPreimage_isOpen hS).continuous_iff]
  have hup : ContinuousOn (fun x ↦ A.core.inChartCoordinates D.core i j (p x) (a.fiberMap x))
      (p ⁻¹' (A.core.baseSet i ∩ D.core.baseSet j)) :=
    (continuousOn_pullback_inChartCoordinates a i j).congr fun x _ ↦ inChartCoordinates_core ..
  refine (continuousOn_iff_continuous_domRestrict.1 hup).congr fun x ↦ ?_
  rw [Function.comp_apply, Set.domRestrict_apply, Set.domRestrict_apply, Set.restrictPreimage_coe,
    ha.extend_apply]

/-- The descent of a bundle map between pullbacks along a quotient map `p` whose fibre maps
factor through `p`: the bundle map over the base with fibre map `a.fiberMap x` over `p x`. -/
noncomputable def descendMap (a : A.pullback p ⟶ D.pullback p)
    (ha : FactorsThrough a.fiberMap p) : A ⟶ D :=
  CoordinateHom.ofContinuous (extend p a.fiberMap 0)
    (continuous_hom_bundle_iff_forall_continuousOn.2
      (continuousOn_inChartCoordinates_extend hp a ha))

variable (a : A.pullback p ⟶ D.pullback p) (ha : FactorsThrough a.fiberMap p)

/-- The fibre map of the descended bundle map over `p x` is the fibre map of `a` at `x`. -/
@[simp] theorem fiberMap_descendMap (x : X) :
    (descendMap hp a ha).fiberMap (p x) = a.fiberMap x := by
  rw [descendMap, CoordinateHom.fiberMap_ofContinuous, ha.extend_apply]

/-- The descended bundle map pulls back to the original bundle map. -/
@[simp] theorem pullbackMap_descendMap : pullbackMap (descendMap hp a ha) p = a := by
  ext1 x
  rw [fiberMap_pullbackMap, fiberMap_descendMap]

/-- The descent of `a` is the unique bundle map over the base whose pullback is `a`. -/
theorem eq_descendMap_iff {b : A ⟶ D} : b = descendMap hp a ha ↔ pullbackMap b p = a :=
  ⟨fun h ↦ h ▸ pullbackMap_descendMap hp a ha, fun h ↦
    pullbackMap_injective hp.surjective (h.trans (pullbackMap_descendMap hp a ha).symm)⟩

/-- Every bundle map over the base is the descent of its pullback. -/
@[simp] theorem descendMap_pullbackMap (b : A ⟶ D) :
    descendMap hp (pullbackMap b p) (factorsThrough_fiberMap_pullbackMap b p) = b :=
  ((eq_descendMap_iff hp _ _).2 rfl).symm

variable (A D) in
/-- Pullback along a quotient map identifies the bundle maps over the base with the bundle
maps between the pullbacks whose fibre maps factor through the quotient map. -/
noncomputable def descendMapEquiv :
    {a : A.pullback p ⟶ D.pullback p // FactorsThrough a.fiberMap p} ≃ (A ⟶ D) where
  toFun a := descendMap hp a.val a.property
  invFun b := ⟨pullbackMap b p, factorsThrough_fiberMap_pullbackMap b p⟩
  left_inv a := Subtype.ext (pullbackMap_descendMap hp a.val a.property)
  right_inv b := descendMap_pullbackMap hp b

@[simp] theorem descendMapEquiv_apply
    (a : {a : A.pullback p ⟶ D.pullback p // FactorsThrough a.fiberMap p}) :
    descendMapEquiv hp A D a = descendMap hp a.val a.property := (rfl)

@[simp] theorem coe_descendMapEquiv_symm_apply (b : A ⟶ D) :
    ((descendMapEquiv hp A D).symm b).val = pullbackMap b p := (rfl)

/-- Over a complete field, the descended bundle map is an isomorphism exactly when the bundle
map between the pullbacks is. -/
theorem isIso_descendMap_iff [CompleteSpace 𝕜] : IsIso (descendMap hp a ha) ↔ IsIso a := by
  rw [isIso_iff_bijective, isIso_iff_bijective, hp.surjective.forall]
  simp only [fiberMap_descendMap]

/-! ### Functoriality -/

/-- Descent preserves identities. -/
@[simp] theorem descendMap_id
    (h : FactorsThrough (𝟙 (A.pullback p) : A.pullback p ⟶ A.pullback p).fiberMap p) :
    descendMap hp (𝟙 (A.pullback p)) h = 𝟙 A := by
  rw [eq_comm, eq_descendMap_iff, pullbackMap_id]

/-- The fibre maps of a composite of bundle maps factor through a map of bases when those of both
bundle maps do. -/
theorem factorsThrough_fiberMap_comp {Z : Type*} {q : X → Z}
    {A₁ A₂ A₃ : FiniteRankBundleCore 𝕜 X} {a : A₁ ⟶ A₂} {b : A₂ ⟶ A₃}
    (ha : FactorsThrough a.fiberMap q) (hb : FactorsThrough b.fiberMap q) :
    FactorsThrough (a ≫ b).fiberMap q := fun x x' h ↦ by
  rw [fiberMap_comp, fiberMap_comp, ha h, hb h]

/-- Descent preserves composition. -/
theorem descendMap_comp (b : D.pullback p ⟶ C.pullback p) (hb : FactorsThrough b.fiberMap p) :
    descendMap hp (a ≫ b) (factorsThrough_fiberMap_comp ha hb) =
      descendMap hp a ha ≫ descendMap hp b hb := by
  rw [eq_comm, eq_descendMap_iff, pullbackMap_comp, pullbackMap_descendMap,
    pullbackMap_descendMap]

/-! ### Pullback -/

/-- Descent commutes with pullback along a commutative square of base maps: if `p ∘ f = g ∘ p'`
for a quotient map `p'`, and `b` is a bundle map between the pullbacks along `p'` whose
fibre map at `x'` is the fibre map of `a` at `f x'`, then the pullback along `g` of the descent
of `a` is the descent of `b`. -/
theorem pullbackMap_descendMap_of_comp_eq {X' Y' : Type*} [TopologicalSpace X']
    [TopologicalSpace Y'] {p' : C(X', Y')} (hp' : IsQuotientMap p') {f : C(X', X)}
    {g : C(Y', Y)} (hfg : ∀ x', p (f x') = g (p' x'))
    (b : (A.pullback g).pullback p' ⟶ (D.pullback g).pullback p')
    (hb : FactorsThrough b.fiberMap p') (hab : ∀ x', b.fiberMap x' = a.fiberMap (f x')) :
    pullbackMap (descendMap hp a ha) g = descendMap hp' b hb := by
  rw [eq_descendMap_iff]
  ext1 x'
  rw [fiberMap_pullbackMap, fiberMap_pullbackMap, hab, ← hfg, fiberMap_descendMap]

/-! ### Duals -/

/-- The fibre maps of the transpose of a bundle map factor through a map of bases when those of
the bundle map do. -/
theorem factorsThrough_fiberMap_dualMap [CompleteSpace 𝕜] {Z : Type*} {q : X → Z}
    {A₁ A₂ : FiniteRankBundleCore 𝕜 X} {a : A₁ ⟶ A₂} (ha : FactorsThrough a.fiberMap q) :
    FactorsThrough (dualMap a).fiberMap q := fun x x' h ↦ by
  rw [fiberMap_dualMap, fiberMap_dualMap, ha h]

/-- Descent commutes with transposition: the descent of the transpose of `a` is the transpose of
the descent of `a`. Here `dualMap a` is a bundle map from `D.dual.pullback p` to
`A.dual.pullback p`, by `pullback_dual`. -/
theorem descendMap_dualMap [CompleteSpace 𝕜] :
    descendMap (A := D.dual) (D := A.dual) hp (dualMap a) (factorsThrough_fiberMap_dualMap ha) =
      dualMap (descendMap hp a ha) := by
  refine ((eq_descendMap_iff hp _ _).2 ?_).symm
  rw [pullbackMap_dualMap, pullbackMap_descendMap]

/-! ### Tensor products -/

variable {A' D' : FiniteRankBundleCore 𝕜 Y}

/-- The fibre maps of the tensor product of two bundle maps factor through a map of bases when
those of both factors do. -/
theorem factorsThrough_fiberMap_tensorHom {Z : Type*} {q : X → Z}
    {A₁ A₂ D₁ D₂ : FiniteRankBundleCore 𝕜 X} {a : A₁ ⟶ A₂} {b : D₁ ⟶ D₂}
    (ha : FactorsThrough a.fiberMap q) (hb : FactorsThrough b.fiberMap q) :
    FactorsThrough (tensorHom a b).fiberMap q := fun x x' h ↦ by
  rw [fiberMap_tensorHom, fiberMap_tensorHom, ha h, hb h]

/-- Descent commutes with tensor products of bundle maps. Here `tensorHom a b` is a bundle map
from `(tensor A D).pullback p` to `(tensor A' D').pullback p`, by `pullback_tensor`. -/
theorem descendMap_tensorHom (a : A.pullback p ⟶ A'.pullback p) (ha : FactorsThrough a.fiberMap p)
    (b : D.pullback p ⟶ D'.pullback p) (hb : FactorsThrough b.fiberMap p) :
    descendMap (A := tensor A D) (D := tensor A' D') hp (tensorHom a b)
        (factorsThrough_fiberMap_tensorHom ha hb) =
      tensorHom (descendMap hp a ha) (descendMap hp b hb) := by
  refine ((eq_descendMap_iff hp _ _).2 ?_).symm
  rw [pullbackMap_tensorHom, pullbackMap_descendMap, pullbackMap_descendMap]

/-! ### Coordinate functors, exterior powers and determinants -/

section CoordinateFunctor

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] (Φ : CoordinateFunctor 𝕜 𝕜')

/-- The fibre maps of the image of a bundle map under a continuous coordinate functor factor
through a map of bases when those of the bundle map do. -/
theorem factorsThrough_fiberMap_mapHom {Z : Type*} {q : X → Z}
    {A₁ A₂ : FiniteRankBundleCore 𝕜 X} {a : A₁ ⟶ A₂} (ha : FactorsThrough a.fiberMap q) :
    FactorsThrough (Φ.mapHom a).fiberMap q := fun x x' h ↦ by
  rw [CoordinateFunctor.fiberMap_mapHom, CoordinateFunctor.fiberMap_mapHom, ha h]

/-- Descent commutes with every continuous coordinate functor. Here `Φ.mapHom a` is a bundle map
from `(Φ.mapCore A).pullback p` to `(Φ.mapCore D).pullback p`, by
`CoordinateFunctor.mapCore_pullback`. -/
theorem descendMap_mapHom :
    descendMap (A := Φ.mapCore A) (D := Φ.mapCore D) hp (Φ.mapHom a)
        (factorsThrough_fiberMap_mapHom Φ ha) =
      Φ.mapHom (descendMap hp a ha) := by
  refine ((eq_descendMap_iff hp _ _).2 ?_).symm
  rw [← CoordinateFunctor.mapHom_pullbackMap, pullbackMap_descendMap]

end CoordinateFunctor

/-- Descent commutes with exterior powers of bundle maps. In degree `A.rank` this is descent of the
action of `a` on the determinant line `A.det` (`FiniteRankBundleCore.det_def`). -/
theorem descendMap_exteriorPower_map (j : ℕ) :
    descendMap (A := (exteriorPower 𝕜 Y j).obj A) (D := (exteriorPower 𝕜 Y j).obj D) hp
        ((exteriorPower 𝕜 X j).map a) (factorsThrough_fiberMap_mapHom _ ha) =
      (exteriorPower 𝕜 Y j).map (descendMap hp a ha) :=
  descendMap_mapHom hp a ha _

end TauCeti.FiniteRankBundleCore
