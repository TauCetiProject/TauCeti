/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.Hom
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Changing the coordinates of a bundle homomorphism

`ContinuousLinearMap.inCoordinates_eq_coordChangeL_comp` changes both preferred
trivializations used to read a continuous semilinear map between vector-bundle fibres.
The source and target bundles may have different bases. This formula permits regularity
proved in coordinates centred at a point to be transported to fixed trivializations.
The corresponding range-transport theorem identifies the subspaces in different
charts, as required for quotient-bundle coordinate changes.
`ContinuousLinearMap.inCoordinates_inverse` reads the inverse of a fibre map in coordinates
as the inverse of its coordinate expression, which reduces smoothness of fibrewise inverses
to smoothness of inversion of continuous linear maps.
`ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv` reads an endomorphism of a fibre
in coordinates as its conjugate by the fibre equivalence of the trivialization, an algebra
isomorphism, so that coordinate expressions of algebraic expressions in fibre endomorphisms are
the same algebraic expressions in their coordinate expressions;
`ContinuousLinearMap.hom_trivializationAt_apply_snd_eq_conjContinuousAlgEquiv` says the same of
the preferred trivialization of Mathlib's Hom bundle `End(V)`.
Since conjugation preserves invertibility, invertibility of `1 + A` is an open condition on the
total space of `End(V)` (`ContinuousLinearMap.isOpen_setOf_isUnit_one_add_snd`).
`ContinuousLinearMap.isInvertible_inCoordinates_iff` reads invertibility of a fibre map
off its coordinate expression, and `ContinuousLinearMap.hasLeftInverse_inCoordinates_iff` reads
split injectivity (a continuous linear left inverse) the same way.
`ContinuousLinearMap.coe_inCoordinates_eq` reads the coordinate expression, as a semilinear map,
through the linear equivalences of the two trivializations.
`ContinuousLinearMap.inCoordinates_comp` reads a composite
of fibre maps as the composite of their coordinate expressions, and
`ContinuousLinearMap.inCoordinates_id` and `ContinuousLinearMap.inCoordinates_smul` read the
identity map and scalar multiples in a compatible target vector-bundle structure, and
`ContinuousLinearMap.inCoordinates_finset_sum` and `ContinuousLinearMap.inCoordinates_finsum` read
finite and finitely supported sums of fibre maps.
`ContinuousLinearMap.continuousAt_inCoordinates_of_trivializationAt_apply` shows that fibre maps
over a continuous base map which are the identity of the model fibre in the preferred
trivializations are continuous in coordinates.
`ContinuousLinearMap.mem_ker_inCoordinates_iff`, `ContinuousLinearMap.mem_range_inCoordinates_iff`
and `ContinuousLinearMap.finrank_range_inCoordinates` read the kernel, the range and the rank of
a fibre map off its coordinate expression, and `ContinuousLinearMap.range_inCoordinates`
identifies the coordinate range with the trivialized range.
Among these `ContinuousLinearMap` statements, those about inverses, invertibility, left inverses,
the identity and endomorphisms concern continuous linear maps; the rest hold for continuous
semilinear fibre maps.

Every core trivialization lies in the trivialization atlas
(`VectorBundleCore.memTrivializationAtlas_localTriv`).
`VectorBundleCore.localTriv_coordChangeL` and
`VectorBundleCore.trivializationAt_coordChangeL` identify transitions between actual
trivializations with their core coordinate-change maps,
`VectorBundleCore.coordChange_self_eq_id` states the self-transition as an operator identity,
`VectorBundleCore.coordChange_comp_coordChange_eq_id` states that the transitions between two
charts are mutually inverse, and
`VectorBundleCore.isInvertible_coordChange` and `VectorBundleCore.coordChange_bijective` record
invertibility and bijectivity of core transition operators on chart overlaps.
`VectorBundleCore.det_coordChangeL_localTriv_eq_det_coordChange` gives such a transition the
determinant of the core transition, and for a core with model fibre the scalar field,
`VectorBundleCore.det_coordChangeL_localTriv` computes it as the scalar transition function.
The fibre instances `VectorBundleCore.isTopologicalAddGroupFiber` and
`VectorBundleCore.continuousSMulFiber` make Mathlib's Hom bundle between two cores available.
`VectorBundleCore.inChartCoordinates` expresses a fibre map between two cores in an arbitrary
pair of source and target charts, not only the preferred charts of base points, and
`VectorBundleCore.inChartCoordinates_comp` composes these expressions through any intermediate
chart containing the base point.
On the common domain of the two charts, `VectorBundleCore.inChartCoordinates_eq_localTriv_comp`
reads the chart expression through the local trivializations of the two cores.

The construction follows Mathlib's `ContinuousLinearMap.inCoordinates` and
`Bundle.Trivialization.comp_continuousLinearEquivAt_eq_coord_change`.
-/

public section

open Bundle

namespace VectorBundleCore

variable {𝕜 B F κ : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Every core trivialization belongs to the trivialization atlas of the core's bundle. -/
instance memTrivializationAtlas_localTriv (Z : VectorBundleCore 𝕜 B F κ) (i : κ) :
    MemTrivializationAtlas (Z.localTriv i) :=
  ⟨⟨i, rfl⟩⟩

/-- A transition between core trivializations is the core coordinate-change map. -/
@[simp] theorem localTriv_coordChangeL (Z : VectorBundleCore 𝕜 B F κ) {i j : κ} {x : B}
    (hx : x ∈ (Z.localTriv i).baseSet ∩ (Z.localTriv j).baseSet) :
    ((Z.localTriv i).coordChangeL 𝕜 (Z.localTriv j) x : F →L[𝕜] F) = Z.coordChange i j x :=
  ContinuousLinearMap.ext (Z.localTriv_coordChange_eq i j hx)

/-- Preferred core trivializations use their selected core coordinate-change maps. -/
@[simp] theorem trivializationAt_coordChangeL (Z : VectorBundleCore 𝕜 B F κ)
    {α β x : B} (hx : x ∈ (trivializationAt F Z.Fiber α).baseSet ∩
      (trivializationAt F Z.Fiber β).baseSet) :
    ((trivializationAt F Z.Fiber α).coordChangeL 𝕜
      (trivializationAt F Z.Fiber β) x : F →L[𝕜] F) =
        Z.coordChange (Z.indexAt α) (Z.indexAt β) x :=
  ContinuousLinearMap.ext (Z.trivializationAt_coordChange_eq hx)

/-- The transition from a chart to itself is the identity operator; the operator form of
`VectorBundleCore.coordChange_self`. -/
theorem coordChange_self_eq_id (Z : VectorBundleCore 𝕜 B F κ) {i : κ} {x : B}
    (hx : x ∈ Z.baseSet i) : Z.coordChange i i x = ContinuousLinearMap.id 𝕜 F :=
  ContinuousLinearMap.ext (Z.coordChange_self i x hx)

/-- The transition from chart `j` back to chart `i` undoes the transition from `i` to `j`. -/
theorem coordChange_comp_coordChange_eq_id (Z : VectorBundleCore 𝕜 B F κ) {i j : κ} {x : B}
    (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j) :
    (Z.coordChange j i x).comp (Z.coordChange i j x) = ContinuousLinearMap.id 𝕜 F :=
  (Z.coordChange_linear_comp i j i x ⟨⟨hi, hj⟩, hi⟩).trans (Z.coordChange_self_eq_id hi)

/-- Every transition operator of a `VectorBundleCore` on the overlap of two charts is invertible
as a continuous linear map. -/
theorem isInvertible_coordChange (Z : VectorBundleCore 𝕜 B F κ) {i j : κ} {x : B}
    (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j) : (Z.coordChange i j x).IsInvertible :=
  Z.localTriv_coordChangeL ⟨hi, hj⟩ ▸ ContinuousLinearMap.isInvertible_equiv

/-- Every transition operator of a `VectorBundleCore` on the overlap of two charts is bijective. -/
theorem coordChange_bijective (Z : VectorBundleCore 𝕜 B F κ) {i j : κ} {x : B}
    (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j) : Function.Bijective (Z.coordChange i j x) :=
  Z.localTriv_coordChangeL ⟨hi, hj⟩ ▸ ((Z.localTriv i).coordChangeL 𝕜 (Z.localTriv j) x).bijective

/-- The coordinate change between the local trivializations `i` and `j` of a core with model
fibre `𝕜`, as a linear equivalence of the model fibre, has determinant the scalar transition
function `Z.coordChange i j x 1`. -/
theorem det_coordChangeL_localTriv (Z : VectorBundleCore 𝕜 B 𝕜 κ) {i j : κ} {x : B}
    (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j) :
    LinearMap.det (((Z.localTriv i).coordChangeL 𝕜 (Z.localTriv j) x).toLinearEquiv :
      𝕜 →ₗ[𝕜] 𝕜) = Z.coordChange i j x 1 := by
  rw [LinearMap.det_ring, LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv]
  exact Z.localTriv_coordChange_eq i j ⟨hi, hj⟩ 1

/-- The coordinate change between the local trivializations `i` and `j` of a core, as a linear
equivalence of the model fibre, has the determinant of the core transition `Z.coordChange i j x`. -/
theorem det_coordChangeL_localTriv_eq_det_coordChange (Z : VectorBundleCore 𝕜 B F κ) {i j : κ}
    {x : B} (hi : x ∈ Z.baseSet i) (hj : x ∈ Z.baseSet j) :
    LinearMap.det (((Z.localTriv i).coordChangeL 𝕜 (Z.localTriv j) x).toLinearEquiv :
      F →ₗ[𝕜] F) = (Z.coordChange i j x).det := by
  rw [← Z.localTriv_coordChangeL ⟨hi, hj⟩, ContinuousLinearMap.det,
    ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]

/-- The fibres of a vector bundle core are topological additive groups, as is the model fibre.
This makes the Hom bundle between two cores available. -/
instance isTopologicalAddGroupFiber (Z : VectorBundleCore 𝕜 B F κ) (x : B) :
    IsTopologicalAddGroup (Z.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup F)

/-- Scalar multiplication on the fibres of a vector bundle core is continuous. -/
instance continuousSMulFiber (Z : VectorBundleCore 𝕜 B F κ) (x : B) :
    ContinuousSMul 𝕜 (Z.Fiber x) :=
  inferInstanceAs (ContinuousSMul 𝕜 F)

section inChartCoordinates

variable {G H ι ν : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- The expression of a fibre map `ϕ` over `x` in the source chart `i` and the target chart
`j`. Unlike `ContinuousLinearMap.inCoordinates`, the charts need not be preferred charts of
base points. -/
def inChartCoordinates (Z : VectorBundleCore 𝕜 B F ι) (W : VectorBundleCore 𝕜 B G κ)
    (i : ι) (j : κ) (x : B) (ϕ : F →L[𝕜] G) : F →L[𝕜] G :=
  (W.coordChange (W.indexAt x) j x).comp (ϕ.comp (Z.coordChange i (Z.indexAt x) x))

variable (Z : VectorBundleCore 𝕜 B F ι) (W : VectorBundleCore 𝕜 B G κ)
  (V : VectorBundleCore 𝕜 B H ν)

/-- The chart expression of a fibre map is its composite with the transitions from the source
chart and to the target chart. -/
theorem inChartCoordinates_def (i : ι) (j : κ) (x : B) (ϕ : F →L[𝕜] G) :
    Z.inChartCoordinates W i j x ϕ =
      (W.coordChange (W.indexAt x) j x).comp (ϕ.comp (Z.coordChange i (Z.indexAt x) x)) := (rfl)

@[simp] theorem inChartCoordinates_apply (i : ι) (j : κ) (x : B) (ϕ : F →L[𝕜] G) (v : F) :
    Z.inChartCoordinates W i j x ϕ v =
      W.coordChange (W.indexAt x) j x (ϕ (Z.coordChange i (Z.indexAt x) x v)) := (rfl)

variable {Z W} in
/-- On the common domain of a source chart and a target chart, reading a fibre map through the
local trivializations of those charts gives its chart expression. -/
theorem inChartCoordinates_eq_localTriv_comp {i : ι} {j : κ} {x : B} (hi : x ∈ Z.baseSet i)
    (hj : x ∈ W.baseSet j) (f : F →L[𝕜] G) :
    Z.inChartCoordinates W i j x f =
      ((W.localTriv j).continuousLinearMapAt 𝕜 x).comp (f.comp ((Z.localTriv i).symmL 𝕜 x)) := by
  ext v
  simp only [localTriv_continuousLinearMapAt _ hj, localTriv_symmL _ hi, inChartCoordinates_apply]
  -- The remaining composite is stated between the core fibres, which are `F` and `G`.
  rfl

/-- In the preferred charts the coordinate expression of a fibre map is the map itself. -/
@[simp] theorem inChartCoordinates_indexAt (x : B) (ϕ : F →L[𝕜] G) :
    Z.inChartCoordinates W (Z.indexAt x) (W.indexAt x) x ϕ = ϕ := by
  ext v
  simp [Z.coordChange_self _ x (Z.mem_baseSet_at x),
    W.coordChange_self _ x (W.mem_baseSet_at x)]

/-- Coordinate expressions of a composite compose through any intermediate chart containing
the base point. -/
theorem inChartCoordinates_comp (i : ι) {j : κ} (k : ν) {x : B} (hj : x ∈ W.baseSet j)
    (ψ : G →L[𝕜] H) (ϕ : F →L[𝕜] G) :
    Z.inChartCoordinates V i k x (ψ.comp ϕ) =
      (W.inChartCoordinates V j k x ψ).comp (Z.inChartCoordinates W i j x ϕ) := by
  ext v
  simp only [inChartCoordinates_apply, ContinuousLinearMap.comp_apply,
    W.coordChange_comp _ j _ x ⟨⟨W.mem_baseSet_at x, hj⟩, W.mem_baseSet_at x⟩,
    W.coordChange_self _ x (W.mem_baseSet_at x)]

end inChartCoordinates

end VectorBundleCore

namespace ContinuousLinearMap

section Semilinear

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜']
  {σ : 𝕜 →+* 𝕜'}
  {B : Type*} [TopologicalSpace B] {B' : Type*} [TopologicalSpace B']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜' F']
  {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {W : B' → Type*} [∀ x, AddCommMonoid (W x)] [∀ x, Module 𝕜' (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace F' W)]
  [FiberBundle F' W] [VectorBundle 𝕜' F' W]

/-- Changing the source and target trivializations pre- and post-composes the coordinate
operator with the corresponding bundle transitions. All four trivializations must contain their
respective fibre base points. -/
theorem inCoordinates_eq_coordChangeL_comp {x₀ x₁ x : B} {y₀ y₁ y : B'}
    (ϕ : V x →SL[σ] W y)
    (hx₀ : x ∈ (trivializationAt F V x₀).baseSet)
    (hx₁ : x ∈ (trivializationAt F V x₁).baseSet)
    (hy₀ : y ∈ (trivializationAt F' W y₀).baseSet)
    (hy₁ : y ∈ (trivializationAt F' W y₁).baseSet) :
    inCoordinates F V F' W x₀ x y₀ y ϕ =
      ((trivializationAt F' W y₁).coordChangeL 𝕜'
        (trivializationAt F' W y₀) y : F' →L[𝕜'] F').comp
        ((inCoordinates F V F' W x₁ x y₁ y ϕ).comp
          ((trivializationAt F V x₀).coordChangeL 𝕜
            (trivializationAt F V x₁) x : F →L[𝕜] F)) := by
  rw [inCoordinates_eq hx₀ hy₀, inCoordinates_eq hx₁ hy₁,
    ← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨hy₁, hy₀⟩,
    ← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨hx₀, hx₁⟩]
  ext v
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- Changing the source and target trivializations transports the range of the coordinate
expression of a fibre map by the target coordinate change; the source coordinate change is
surjective, so it does not affect the range. -/
theorem map_range_inCoordinates_coordChangeL [RingHomSurjective σ] {x₀ x₁ x : B} {y₀ y₁ y : B'}
    (ϕ : V x →SL[σ] W y)
    (hx₀ : x ∈ (trivializationAt F V x₀).baseSet)
    (hx₁ : x ∈ (trivializationAt F V x₁).baseSet)
    (hy₀ : y ∈ (trivializationAt F' W y₀).baseSet)
    (hy₁ : y ∈ (trivializationAt F' W y₁).baseSet) :
    (inCoordinates F V F' W x₀ x y₀ y ϕ).range.map
      ((trivializationAt F' W y₀).coordChangeL 𝕜'
        (trivializationAt F' W y₁) y).toLinearMap =
      (inCoordinates F V F' W x₁ x y₁ y ϕ).range := by
  rw [inCoordinates_eq_coordChangeL_comp ϕ hx₁ hx₀ hy₁ hy₀, toLinearMap_comp, LinearMap.range_comp,
    toLinearMap_comp, LinearMap.range_comp_of_range_eq_top]
  -- The statement reads the target coordinate change as a linear map through `toLinearEquiv`.
  · exact congrArg (Submodule.map · _) (LinearMap.ext fun _ ↦ by simp)
  · exact LinearMap.range_eq_top.mpr
      ((trivializationAt F V x₁).coordChangeL 𝕜 (trivializationAt F V x₀) x).surjective

/-- In trivializations whose base sets contain the two fibre base points, the coordinate
expression of a fibre map, as a semilinear map, is the map read through the linear equivalences of
the two trivializations. -/
theorem coe_inCoordinates_eq {x₀ x : B} {y₀ y : B'}
    (hx : x ∈ (trivializationAt F V x₀).baseSet) (hy : y ∈ (trivializationAt F' W y₀).baseSet)
    (ϕ : V x →SL[σ] W y) :
    (inCoordinates F V F' W x₀ x y₀ y ϕ : F →ₛₗ[σ] F') =
      ((trivializationAt F' W y₀).linearEquivAt 𝕜' y hy).toLinearMap ∘ₛₗ ϕ.toLinearMap ∘ₛₗ
        ((trivializationAt F V x₀).linearEquivAt 𝕜 x hx).symm.toLinearMap := by
  ext v
  rw [inCoordinates_eq hx hy]
  simp

/-- In a preferred trivialization whose base set contains `x`, the identity on `V x` reads as the
identity on the model fibre `F`. -/
theorem inCoordinates_id {x₀ x : B} (hx : x ∈ (trivializationAt F V x₀).baseSet) :
    inCoordinates F V F V x₀ x x₀ x (.id 𝕜 (V x)) = .id 𝕜 F := by
  ext v
  simp [inCoordinates_eq hx hx]

/-- `inCoordinates` commutes with scalar multiplication by any `c : 𝕜''` from a compatible
`VectorBundle 𝕜'' F' W` structure. Both sides vanish when `y` is outside the base set of the
target trivialization. -/
theorem inCoordinates_smul {𝕜'' : Type*} [NontriviallyNormedField 𝕜'']
    [NormedSpace 𝕜'' F'] [∀ y, Module 𝕜'' (W y)] [VectorBundle 𝕜'' F' W]
    [SMulCommClass 𝕜' 𝕜'' F'] {x₀ x : B} {y₀ y : B'}
    [SMulCommClass 𝕜' 𝕜'' (W y)] [ContinuousConstSMul 𝕜'' (W y)]
    (c : 𝕜'') (ϕ : V x →SL[σ] W y) :
    inCoordinates F V F' W x₀ x y₀ y (c • ϕ) = c • inCoordinates F V F' W x₀ x y₀ y ϕ := by
  by_cases hy : y ∈ (trivializationAt F' W y₀).baseSet
  swap
  · ext v
    simp [inCoordinates, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_def_of_notMem _ hy]
  ext v
  simp only [inCoordinates, comp_apply, smul_apply,
    Trivialization.continuousLinearMapAt_apply_of_mem 𝕜' _ hy,
    ← Trivialization.continuousLinearMapAt_apply_of_mem 𝕜'' _ hy, map_smul]

section KerRange

variable {x₀ x : B} {y₀ y : B'} {ϕ : V x →SL[σ] W y}

/-- In trivializations whose base sets contain the two fibre base points, a model vector lies in
the kernel of the coordinate expression of a fibre map exactly when the corresponding fibre
vector lies in the kernel of the map. -/
theorem mem_ker_inCoordinates_iff (hx : x ∈ (trivializationAt F V x₀).baseSet)
    (hy : y ∈ (trivializationAt F' W y₀).baseSet) (v : F) :
    v ∈ (inCoordinates F V F' W x₀ x y₀ y ϕ).ker ↔ (trivializationAt F V x₀).symm x v ∈ ϕ.ker := by
  rw [inCoordinates_eq hx hy]
  simp [Trivialization.continuousLinearEquivAt_symm_apply]

variable [RingHomSurjective σ]

/-- In trivializations whose base sets contain the two fibre base points, a model vector lies in
the range of the coordinate expression of a fibre map exactly when the corresponding fibre vector
lies in the range of the map. -/
theorem mem_range_inCoordinates_iff (hx : x ∈ (trivializationAt F V x₀).baseSet)
    (hy : y ∈ (trivializationAt F' W y₀).baseSet) (w : F') :
    w ∈ (inCoordinates F V F' W x₀ x y₀ y ϕ).range ↔
      (trivializationAt F' W y₀).symm y w ∈ ϕ.range := by
  rw [inCoordinates_eq hx hy, ← Trivialization.continuousLinearEquivAt_symm_apply (R := 𝕜') _ _ hy]
  simp only [LinearMap.mem_range, coe_coe, comp_apply, ContinuousLinearEquiv.coe_coe,
    ← ContinuousLinearEquiv.eq_symm_apply]
  -- Reindex the witness through the invertible map from the model fibre to the fibre of `V`.
  exact (((trivializationAt F V x₀).continuousLinearEquivAt 𝕜 x hx).symm.surjective.exists
    (p := fun u ↦ ϕ u = ((trivializationAt F' W y₀).continuousLinearEquivAt 𝕜' y hy).symm w)).symm

/-- In trivializations whose base sets contain the two fibre base points, the range of the
coordinate expression of a fibre map is the image of its range under the trivialization of the
target bundle at the target base point. -/
theorem range_inCoordinates (hx : x ∈ (trivializationAt F V x₀).baseSet)
    (hy : y ∈ (trivializationAt F' W y₀).baseSet) :
    (inCoordinates F V F' W x₀ x y₀ y ϕ).range =
      ϕ.range.map (((trivializationAt F' W y₀).continuousLinearEquivAt 𝕜' y hy).toLinearEquiv :
        W y →ₗ[𝕜'] F') := by
  ext w
  rw [mem_range_inCoordinates_iff hx hy, Submodule.mem_map_equiv]
  simp [Trivialization.continuousLinearEquivAt_symm_apply]

/-- In trivializations whose base sets contain the two fibre base points, the coordinate
expression of a fibre map has the rank of the map. -/
theorem finrank_range_inCoordinates (hx : x ∈ (trivializationAt F V x₀).baseSet)
    (hy : y ∈ (trivializationAt F' W y₀).baseSet) :
    Module.finrank 𝕜' (inCoordinates F V F' W x₀ x y₀ y ϕ).range = Module.finrank 𝕜' ϕ.range := by
  rw [range_inCoordinates hx hy, LinearEquiv.finrank_map_eq]

end KerRange

section Comp

variable {𝕜'' : Type*} [NontriviallyNormedField 𝕜''] {τ : 𝕜' →+* 𝕜''} {ρ : 𝕜 →+* 𝕜''}
  [RingHomCompTriple σ τ ρ]
  {B'' : Type*} [TopologicalSpace B''] {F'' : Type*} [NormedAddCommGroup F''] [NormedSpace 𝕜'' F'']
  {U : B'' → Type*} [∀ x, AddCommMonoid (U x)] [∀ x, Module 𝕜'' (U x)]
  [∀ x, TopologicalSpace (U x)] [TopologicalSpace (TotalSpace F'' U)]
  [FiberBundle F'' U] [VectorBundle 𝕜'' F'' U]

/-- The coordinate expression of a composite is the composite of the coordinate expressions,
provided the trivialization of the middle bundle contains the middle fibre base point. -/
theorem inCoordinates_comp {x₀ x : B} {y₀ y : B'} {z₀ z : B''}
    (ψ : W y →SL[τ] U z) (ϕ : V x →SL[σ] W y) (hy : y ∈ (trivializationAt F' W y₀).baseSet) :
    inCoordinates F V F'' U x₀ x z₀ z (ψ.comp ϕ) =
      (inCoordinates F' W F'' U y₀ y z₀ z ψ).comp (inCoordinates F V F' W x₀ x y₀ y ϕ) := by
  ext v
  simp only [inCoordinates, comp_apply, Trivialization.symmL_continuousLinearMapAt _ hy]

end Comp

/-- The coordinate expression of a finite sum of fibre maps is the sum of their coordinate
expressions. -/
theorem inCoordinates_finset_sum {ι : Type*} (s : Finset ι) {x₀ x : B} {y₀ y : B'}
    [ContinuousAdd (W y)] (ϕ : ι → V x →SL[σ] W y) :
    inCoordinates F V F' W x₀ x y₀ y (∑ i ∈ s, ϕ i) =
      ∑ i ∈ s, inCoordinates F V F' W x₀ x y₀ y (ϕ i) := by
  ext v
  simp [inCoordinates]

/-- The coordinate expression of a finitely supported sum of fibre maps is the sum of their
coordinate expressions. -/
theorem inCoordinates_finsum {ι : Type*} {x₀ x : B} {y₀ y : B'} [ContinuousAdd (W y)]
    {ϕ : ι → V x →SL[σ] W y} (hϕ : (Function.support ϕ).Finite) :
    inCoordinates F V F' W x₀ x y₀ y (∑ᶠ i, ϕ i) =
      ∑ᶠ i, inCoordinates F V F' W x₀ x y₀ y (ϕ i) := by
  rw [finsum_eq_sum _ hϕ, finsum_eq_sum_of_support_subset _ fun i hi ↦
      hϕ.mem_toFinset.2 fun h ↦ hi (by simp [h, inCoordinates]),
    inCoordinates_finset_sum]

end Semilinear

section Inverse

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {B : Type*} [TopologicalSpace B] {B' : Type*} [TopologicalSpace B']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {W : B' → Type*} [∀ x, AddCommMonoid (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace F' W)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W]

/-- The inverse of a continuous linear map between fibres reads as the inverse of its coordinate
expression. No invertibility is assumed: both sides vanish when the map is not invertible, and
also when `x` or `y` lies outside the base set of the respective trivialization. -/
theorem inCoordinates_inverse {x₀ x : B} {y₀ y : B'} (ϕ : V x →L[𝕜] W y) :
    inCoordinates F' W F V y₀ y x₀ x ϕ.inverse =
      (inCoordinates F V F' W x₀ x y₀ y ϕ).inverse := by
  by_cases h : x ∈ (trivializationAt F V x₀).baseSet ∧ y ∈ (trivializationAt F' W y₀).baseSet
  · rw [inCoordinates_eq h.2 h.1, inCoordinates_eq h.1 h.2, inverse_equiv_comp, inverse_comp_equiv,
      ContinuousLinearEquiv.symm_symm, comp_assoc]
  -- Outside either base set both coordinate expressions vanish, through `symmL` on one side and
  -- `continuousLinearMapAt` on the other.
  obtain ⟨h₁, h₂⟩ : inCoordinates F V F' W x₀ x y₀ y ϕ = 0 ∧
      inCoordinates F' W F V y₀ y x₀ x ϕ.inverse = 0 := by
    rcases not_and_or.mp h with h | h <;> constructor <;> ext v <;>
      simp [inCoordinates, h, Trivialization.continuousLinearMapAt_apply,
        Trivialization.linearMapAt_def_of_notMem _ h]
  rw [h₁, h₂, inverse_zero]

/-- In trivializations whose base sets contain the two fibre base points, a continuous linear
map between fibres is invertible exactly when its coordinate expression is. -/
theorem isInvertible_inCoordinates_iff {x₀ x : B} {y₀ y : B'} {ϕ : V x →L[𝕜] W y}
    (hx : x ∈ (trivializationAt F V x₀).baseSet)
    (hy : y ∈ (trivializationAt F' W y₀).baseSet) :
    (inCoordinates F V F' W x₀ x y₀ y ϕ).IsInvertible ↔ ϕ.IsInvertible := by
  rw [inCoordinates_eq hx hy, isInvertible_equiv_comp, isInvertible_comp_equiv]

/-- In trivializations whose base sets contain the two fibre base points, a continuous linear
map between fibres has a continuous linear left inverse exactly when its coordinate expression
does. -/
theorem hasLeftInverse_inCoordinates_iff {x₀ x : B} {y₀ y : B'} {ϕ : V x →L[𝕜] W y}
    (hx : x ∈ (trivializationAt F V x₀).baseSet)
    (hy : y ∈ (trivializationAt F' W y₀).baseSet) :
    (inCoordinates F V F' W x₀ x y₀ y ϕ).HasLeftInverse ↔ ϕ.HasLeftInverse := by
  rw [inCoordinates_eq hx hy]
  refine ⟨fun h ↦ ?_, fun h ↦
    (h.comp (ContinuousLinearEquiv.hasLeftInverse _)).continuousLinearEquivalence_comp⟩
  -- Drop the target equivalence, then undo the source equivalence.
  refine (h.of_comp.comp_continuousLinearEquivalence
    (f₀ := (trivializationAt F V x₀).continuousLinearEquivAt 𝕜 x hx)).congr ?_
  ext v
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

end Inverse

section Identity

open Filter Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {B : Type*} [TopologicalSpace B] {B' : Type*} [TopologicalSpace B']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {W : B' → Type*} [∀ x, AddCommMonoid (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace F W)]
  [FiberBundle F W] [VectorBundle 𝕜 F W]

/-- A family of fibre maps `A x : V x →L[𝕜] W (f x)` over a base map `f` continuous at `x₀` that,
near `x₀`, is the identity of the model fibre `F` in the coordinates of the trivializations at
`x₀` and `f x₀`, is continuous in coordinates at `x₀`. -/
theorem continuousAt_inCoordinates_of_trivializationAt_apply {f : B → B'} {x₀ : B}
    (hf : ContinuousAt f x₀) {A : ∀ x, V x →L[𝕜] W (f x)}
    (hA : ∀ᶠ x in 𝓝 x₀, ∀ v,
      (trivializationAt F W (f x₀) ⟨f x, A x v⟩).2 = (trivializationAt F V x₀ ⟨x, v⟩).2) :
    ContinuousAt (fun x ↦ inCoordinates F V F W x₀ x (f x₀) (f x) (A x)) x₀ := by
  refine (continuousAt_const (y := ContinuousLinearMap.id 𝕜 F)).congr ?_
  filter_upwards [hA, (trivializationAt F V x₀).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F V x₀),
    hf.eventually_mem ((trivializationAt F W (f x₀)).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F W (f x₀)))] with x hAx hx hfx
  ext v
  rw [inCoordinates_eq hx hfx]
  simp only [coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    Trivialization.continuousLinearEquivAt_apply, hAx]
  -- The right side is the chart at `x` applied to its own inverse.
  exact ((trivializationAt F V x₀).continuousLinearEquivAt 𝕜 x hx).apply_symm_apply v |>.symm

end Identity

section Conj

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul 𝕜 (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- In a preferred trivialization whose base set contains `x`, reading an endomorphism of `V x`
in coordinates is conjugation by the fibre equivalence of the trivialization, an algebra
isomorphism `(V x →L[𝕜] V x) ≃A[𝕜] (F →L[𝕜] F)`. -/
theorem inCoordinates_eq_conjContinuousAlgEquiv {x₀ x : B}
    (hx : x ∈ (trivializationAt F V x₀).baseSet) (A : V x →L[𝕜] V x) :
    inCoordinates F V F V x₀ x x₀ x A =
      ((trivializationAt F V x₀).continuousLinearEquivAt 𝕜 x hx).conjContinuousAlgEquiv A := by
  simp only [inCoordinates_eq hx hx, ContinuousLinearEquiv.conjContinuousAlgEquiv_apply]

/-- The preferred trivialization at `x₀` of the endomorphism bundle `End(V)` reads an endomorphism
of `V x` as its conjugate by the fibre equivalence of the preferred trivialization of `V` at
`x₀`. -/
theorem hom_trivializationAt_apply_snd_eq_conjContinuousAlgEquiv [∀ x, ContinuousSMul 𝕜 (V x)]
    {x₀ x : B} (hx : x ∈ (trivializationAt F V x₀).baseSet) (A : V x →L[𝕜] V x) :
    (trivializationAt (F →L[𝕜] F) (fun x ↦ V x →L[𝕜] V x) x₀ ⟨x, A⟩).2 =
      ((trivializationAt F V x₀).continuousLinearEquivAt 𝕜 x hx).conjContinuousAlgEquiv A := by
  rw [hom_trivializationAt_apply]
  exact inCoordinates_eq_conjContinuousAlgEquiv hx A

/-- **Invertibility of `1 + A` is an open condition on the total space of `End(V)`.** In the
trivialization at a point, an endomorphism `A` of a fibre is read as a conjugate `L A L⁻¹`, and
`1 + L A L⁻¹` is invertible exactly when `1 + A` is. -/
theorem isOpen_setOf_isUnit_one_add_snd [∀ x, ContinuousSMul 𝕜 (V x)] [CompleteSpace F] :
    IsOpen {v : TotalSpace (F →L[𝕜] F) (fun x : B ↦ V x →L[𝕜] V x) | IsUnit (1 + v.snd)} := by
  refine isOpen_iff_mem_nhds.mpr fun v hv ↦ ?_
  let T := trivializationAt (F →L[𝕜] F) (fun x : B ↦ V x →L[𝕜] V x) v.proj
  have key (w : TotalSpace (F →L[𝕜] F) (fun x : B ↦ V x →L[𝕜] V x)) (hw : w ∈ T.source) :
      IsUnit (1 + (T w).2) ↔ IsUnit (1 + w.snd) := by
    obtain ⟨x, A⟩ := w
    have hx : x ∈ (trivializationAt F V v.proj).baseSet := by
      rw [T.mem_source, hom_trivializationAt_baseSet] at hw
      exact hw.1
    rw [hom_trivializationAt_apply_snd_eq_conjContinuousAlgEquiv hx, ← map_one
      ((trivializationAt F V v.proj).continuousLinearEquivAt 𝕜 x hx).conjContinuousAlgEquiv,
      ← map_add, isUnit_map_iff]
  have hO : IsOpen (T.source ∩ T ⁻¹' (Set.univ ×ˢ {A : F →L[𝕜] F | IsUnit (1 + A)})) :=
    T.continuousOn.isOpen_inter_preimage T.open_source
      (isOpen_univ.prod (Units.isOpen.preimage (continuous_const.add continuous_id)))
  have hvT : v ∈ T.source := T.mem_source.mpr (FiberBundle.mem_baseSet_trivializationAt' _)
  refine Filter.mem_of_superset (hO.mem_nhds ⟨hvT, Set.mem_univ _, (key v hvT).mpr hv⟩) ?_
  exact fun w hw ↦ (key w hw.1).mp hw.2.2

end Conj

end ContinuousLinearMap
