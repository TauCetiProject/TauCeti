/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GLPos.Basic
public import TauCeti.Topology.Homotopy.LocallyEquiconnected.Basic
public import TauCeti.Topology.Instances.Matrix

/-!
# Topology of the matrices of positive determinant

Over a linearly ordered topological commutative ring whose open half-lines `(a, ∞)` are open, the
invertible matrices of positive determinant form an open subgroup `GLPos n R` of `GL n R`, as the
preimage of `(0, ∞)` under the continuous determinant; as an open subgroup it is also closed, so
the determinant keeps its sign on each connected component of `GL n R`.
Over `ℝ` the determinant-one rescaling `Matrix.GLPos.toSL : GLPos n ℝ →* SpecialLinearGroup n ℝ`,
by `(det g) ^ (-1 / n)` in positive dimension `n`, is continuous, and so is its projectivization
`Matrix.GLPos.toPSL` to `PSL(n, ℝ)`.

## Main results

* `Matrix.GLPos.isOpen`, `Matrix.GLPos.isClosed`, `Matrix.GLPos.isClopen`: `GLPos n R` is open and
  closed in `GL n R`.
* `Matrix.GLPos.isOpenEmbedding_coe_matrix`, `Matrix.GLPos.instLocallyEquiconnectedSpace`:
  `GLPos n R` is an open subset of the matrices when the units of `R` are open, so `GLPos n ℝ` is
  locally equiconnected.
* `Matrix.GeneralLinearGroup.det_mul_det_pos_of_mem_connectedComponent`: the determinant keeps
  its sign on each connected component of `GL n R`.
* `Matrix.GeneralLinearGroup.eventually_det_pos_of_continuousAt`: a family of invertible matrices
  with continuous entries keeps a positive determinant nearby.
* `Matrix.GLPos.continuous_toSL`, `Matrix.GLPos.continuous_toPSL`: the determinant-one rescaling
  and its projectivization are continuous.
-/

public section

namespace Matrix.GLPos

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over a linearly ordered topological commutative ring whose open half-lines `(a, ∞)` are open,
the matrices of positive determinant form an open subgroup of `GL n R`. -/
theorem isOpen {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [ClosedIicTopology R] :
    IsOpen (GLPos n R : Set (GL n R)) := by
  have h : (GLPos n R : Set (GL n R)) = (fun g : GL n R ↦ (g.det : R)) ⁻¹' Set.Ioi 0 := by
    ext g
    rw [SetLike.mem_coe, mem_glpos, Set.mem_preimage, Set.mem_Ioi]
  rw [h]
  exact isOpen_Ioi.preimage (Units.continuous_val.comp GeneralLinearGroup.continuous_det)

/-- Over a linearly ordered topological commutative ring whose open half-lines `(a, ∞)` are open,
the matrices of positive determinant form a closed subgroup of `GL n R`: an open subgroup of a
topological group is closed. -/
theorem isClosed {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [ClosedIicTopology R] :
    IsClosed (GLPos n R : Set (GL n R)) :=
  Subgroup.isClosed_of_isOpen _ isOpen

/-- Over a linearly ordered topological commutative ring whose open half-lines `(a, ∞)` are open,
the matrices of positive determinant form a clopen subgroup of `GL n R`. -/
theorem isClopen {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [ClosedIicTopology R] :
    IsClopen (GLPos n R : Set (GL n R)) :=
  ⟨isClosed, isOpen⟩

/-- Over a linearly ordered topological commutative ring with open units whose open half-lines
`(a, ∞)` are open, the matrix of an element of `GLPos n R` is an open embedding into the matrices.
-/
theorem isOpenEmbedding_coe_matrix {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [ClosedIicTopology R] [IsOpenUnits R] :
    Topology.IsOpenEmbedding fun T : GLPos n R ↦ ((T : GL n R) : Matrix n n R) :=
  -- The coercion is the composite `Units.val ∘ Subtype.val`.
  IsOpenUnits.isOpenEmbedding_unitsVal.comp (isOpen (n := n) (R := R)).isOpenEmbedding_subtypeVal

/-- `GL⁺(n, ℝ)` is locally equiconnected, as an open subgroup of the units of the real matrices.
So it is locally path-connected and semilocally simply connected. -/
instance instLocallyEquiconnectedSpace : TauCeti.LocallyEquiconnectedSpace (GLPos n ℝ) :=
  (isOpen (n := n) (R := ℝ)).locallyEquiconnectedSpace

/-- The determinant-one rescaling `GLPos n ℝ → SL(n, ℝ)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toSL : Continuous (toSL : GLPos n ℝ → SpecialLinearGroup n ℝ) := by
  have hdet : Continuous fun g : GLPos n ℝ ↦ ((g : GL n ℝ).det : ℝ) :=
    (Units.continuous_val.comp GeneralLinearGroup.continuous_det).comp continuous_subtypeVal
  have h : Continuous fun g : GLPos n ℝ ↦ ((toSL g : SpecialLinearGroup n ℝ) : Matrix n n ℝ) := by
    simp only [toSL_coe_matrix]
    exact ((hdet.rpow_const fun _ ↦ Or.inr (by positivity)).inv₀
      fun g ↦ (Real.rpow_pos_of_pos ((mem_glpos _).mp g.property) _).ne').smul
        (Units.continuous_val.comp continuous_subtypeVal)
  exact continuous_induced_rng.mpr h

/-- The projectivized determinant-one rescaling `GLPos n ℝ → PSL(n, ℝ)` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toPSL : Continuous (toPSL : GLPos n ℝ → ProjectiveSpecialLinearGroup n ℝ) :=
  (QuotientGroup.continuous_mk.comp continuous_toSL).congr fun g ↦ (toPSL_apply g).symm

end Matrix.GLPos

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] [LinearOrder R]
  [IsStrictOrderedRing R] [TopologicalSpace R] [IsTopologicalRing R] [ClosedIicTopology R]

/-- The determinant keeps its sign on a connected component of `GL n R`: two invertible matrices
in the same connected component have determinants of the same sign. The matrices `h` with
`0 < det g * det h` form the preimage of the clopen subgroup `GLPos n R` under left
multiplication by `g`. -/
theorem det_mul_det_pos_of_mem_connectedComponent {g h : GL n R}
    (hh : h ∈ connectedComponent g) : 0 < (g.det : R) * (h.det : R) := by
  have hset : {h : GL n R | 0 < (g.det : R) * (h.det : R)} =
      (g * ·) ⁻¹' (GLPos n R : Set (GL n R)) := by
    ext h
    simp [mem_glpos]
  have hclopen : IsClopen {h : GL n R | 0 < (g.det : R) * (h.det : R)} :=
    hset ▸ GLPos.isClopen.preimage (continuous_const.mul continuous_id)
  exact hclopen.connectedComponent_subset (mul_self_pos.2 g.det.ne_zero) hh

omit [IsStrictOrderedRing R] in
/-- If the entries of a family `h` of invertible matrices are continuous at `x₀` and `det (h x₀)` is
positive, then `det (h x)` is positive for `x` near `x₀`. Continuity of `h` itself, which involves
the entries of the inverse, is not needed. -/
theorem eventually_det_pos_of_continuousAt {X : Type*} [TopologicalSpace X] {h : X → GL n R}
    {x₀ : X} (hc : ∀ i j, ContinuousAt (fun x ↦ h x i j) x₀) (h₀ : 0 < (h x₀).det.val) :
    ∀ᶠ x in nhds x₀, 0 < (h x).det.val := by
  have hM : ContinuousAt (fun x ↦ (h x : Matrix n n R)) x₀ :=
    continuousAt_pi.2 fun i ↦ continuousAt_pi.2 (hc i)
  exact (continuous_id.matrix_det.continuousAt.comp hM).eventually (isOpen_Ioi.mem_nhds h₀)

end Matrix.GeneralLinearGroup
