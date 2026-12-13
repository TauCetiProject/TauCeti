/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.Graph
public import TauCeti.Analysis.Normed.Module.NegativeSubspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Connected
public import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The space of maximal negative definite subspaces of the Morse form is contractible

On `ℝ^{r+q}` consider the quadratic form `Q(v) = -Σ_{i<r} v_i² + Σ_{j<q} v_{r+j}²`, the weighted
sum of squares with weights `-1` on the first `r` coordinates and `1` on the others. This is the
form in which a normalized Morse chart writes a function near a nondegenerate critical point `p`
of Morse index `r`, `f = f(p) - Σ_{i<r} y_i² + Σ_{i≥r} y_i²`
(`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_normalized_morseChart`), so it is half of the
Hessian of `f` at `p` in those coordinates. By Sylvester's law of inertia its negative index is `r`
(`QuadraticForm.sigNeg_weightedSumSquares_ite_lt`): the subspaces on which `Q` is negative
definite have dimension at most `r`, and the maximal ones are the negative definite `r`-planes,
the points of the set `TauCeti.finiteGrassmannian.negativePlanes r q` of the Grassmannian of
`r`-planes of `ℝ^{r+q}`.

In the graph coordinates of the Grassmannian (`TauCeti.finiteGrassmannian.graph`), the negative
definite `r`-planes are exactly the graphs of `x ↦ x ᵥ* A` for the matrices `A` which strictly
shorten every nonzero vector for the Euclidean norm, `Σ_j (x ᵥ* A)_j² < Σ_i x_i²` for `x ≠ 0`
(`TauCeti.finiteGrassmannian.negativePlanes_eq_image_graph`). Both facts come from the normed
graph-coordinate API: in the Euclidean block coordinates `ℝ^{r+q} ≃ ℝ^r × ℝ^q` the negative
definite planes are the full-dimensional `Submodule.IsSplitNegative` subspaces, which are the
graphs of the operators of norm less than one
(`Submodule.IsSplitNegative.exists_eq_graph_of_finrank_eq`,
`ContinuousLinearMap.opNorm_lt_one_iff_isSplitNegative_graph`). Since graph coordinates are a
topological embedding, the space of maximal negative definite subspaces is homeomorphic to the
open unit ball of `ℝ^r →L[ℝ] ℝ^q`, hence contractible
(`TauCeti.finiteGrassmannian.contractibleSpace_negativePlanes`), and in particular path
connected. This is the connectedness through which the orientations that two Morse charts induce
on their negative subspaces are compared: along a path of negative frames, the orientation
relative to the negative coordinate block is constant
(`ContinuousLinearMap.det_fst_comp_pos_iff_of_norm_snd_lt`).

## Main results

* `TauCeti.finiteGrassmannian.negativePlanes`: the `r`-planes of `ℝ^{r+q}` on which `Q` is
  negative definite.
* `TauCeti.finiteGrassmannian.mem_negativePlanes`: membership, written out in coordinates.
* `TauCeti.finiteGrassmannian.negativePlanes_eq_image_graph`: in graph coordinates, the negative
  definite `r`-planes are the graphs of the strict contractions.
* `TauCeti.finiteGrassmannian.contractibleSpace_negativePlanes`: the space of negative definite
  `r`-planes is contractible.

## References

* J. Milnor, *Morse Theory*, Princeton University Press, 1963, §3 (change of negative spaces in
  the comparison of Morse coordinates).
-/

public section

open Set Matrix QuadraticMap

namespace TauCeti
namespace finiteGrassmannian

variable {r q : ℕ}

variable (r q) in
/-- The **negative definite `r`-planes** of `ℝ^{r+q}`: the `r`-planes on which the Morse normal
form `Q(v) = -Σ_{i<r} v_i² + Σ_{j<q} v_{r+j}²` is negative definite. Since `Q` has negative index
`r` (`QuadraticForm.sigNeg_weightedSumSquares_ite_lt`), these are its maximal negative definite
subspaces. -/
def negativePlanes : Set (finiteGrassmannian ℝ r (r + q)) :=
  {V | ((-weightedSumSquares ℝ fun i : Fin (r + q) ↦ if i.val < r then (-1 : ℝ) else 1).restrict
    V.val).PosDef}

/-- An `r`-plane is negative definite for `-Σ_{i<r} v_i² + Σ_{j<q} v_{r+j}²` exactly when every
nonzero vector of it has its last block shorter than its first block. -/
@[simp]
theorem mem_negativePlanes {V : finiteGrassmannian ℝ r (r + q)} :
    V ∈ negativePlanes r q ↔
      ∀ v ∈ V.val, v ≠ 0 → ∑ j, v (Fin.natAdd r j) ^ 2 < ∑ i, v (Fin.castAdd q i) ^ 2 := by
  have hQ (v : Fin (r + q) → ℝ) :
      (-weightedSumSquares ℝ fun i : Fin (r + q) ↦ if i.val < r then (-1 : ℝ) else 1) v =
        ∑ i, v (Fin.castAdd q i) ^ 2 - ∑ j, v (Fin.natAdd r j) ^ 2 := by
    simp [Fin.sum_univ_add, _root_.sq, sub_eq_add_neg, add_comm]
  simp only [negativePlanes, mem_ofPred_eq, QuadraticMap.PosDef, QuadraticMap.restrict_apply, hQ,
    sub_pos]
  exact ⟨fun h v hv hv0 ↦ h ⟨v, hv⟩ (by simpa using hv0),
    fun h v hv0 ↦ h v v.property (by simpa using hv0)⟩

/-- Euclidean block coordinates `ℝ^{r+q} ≃ ℝ^r × ℝ^q`, in which the Morse form becomes the split
form `-‖u‖² + ‖v‖²` of `Submodule.IsSplitNegative`. -/
private noncomputable def blockEquiv :
    (Fin (r + q) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin q) :=
  (LinearEquiv.piFinAppend ℝ ℝ r q).trans
    ((EuclideanSpace.equiv (Fin r) ℝ).symm.toLinearEquiv.prodCongr
      (EuclideanSpace.equiv (Fin q) ℝ).symm.toLinearEquiv)

/-- A matrix `A` as the operator `x ↦ x ᵥ* A` between Euclidean spaces. -/
private noncomputable def toEuclideanCLM :
    Matrix (Fin r) (Fin q) ℝ ≃L[ℝ] (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin q)) :=
  ((transposeLinearEquiv (Fin r) (Fin q) ℝ ℝ).trans
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap)).toContinuousLinearEquiv

/-- `toEuclideanCLM A` multiplies a row vector by `A`. -/
private theorem toEuclideanCLM_apply (A : Matrix (Fin r) (Fin q) ℝ)
    (x : EuclideanSpace ℝ (Fin r)) : toEuclideanCLM A x = WithLp.toLp 2 (x.ofLp ᵥ* A) := by
  simp [toEuclideanCLM, Matrix.toLpLin_apply, mulVec_transpose]

/-- Euclidean norms compare as their sums of squares. -/
private theorem norm_lt_norm_iff {m n : Type*} [Fintype m] [Fintype n]
    (x : EuclideanSpace ℝ m) (y : EuclideanSpace ℝ n) :
    ‖x‖ < ‖y‖ ↔ ∑ i, x i ^ 2 < ∑ j, y j ^ 2 := by
  rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq,
    sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

/-- In Euclidean block coordinates, the negative definite `r`-planes are the split-negative
ones. -/
private theorem mem_negativePlanes_iff_isSplitNegative {V : finiteGrassmannian ℝ r (r + q)} :
    V ∈ negativePlanes r q ↔
      (V.val.map (blockEquiv (r := r) (q := q)).toLinearMap).IsSplitNegative := by
  rw [mem_negativePlanes, Submodule.isSplitNegative_iff]
  constructor
  · rintro h _ ⟨v, hv, rfl⟩ hv0
    simpa [blockEquiv, norm_lt_norm_iff] using h v hv (by rintro rfl; simp at hv0)
  · intro h v hv hv0
    simpa [blockEquiv, norm_lt_norm_iff] using h _ ⟨v, hv, rfl⟩ (by simpa using hv0)

/-- Graph coordinates in Euclidean block coordinates. -/
private theorem map_graph (A : Matrix (Fin r) (Fin q) ℝ) :
    (graph A).val.map (blockEquiv (r := r) (q := q)).toLinearMap =
      (toEuclideanCLM A).toLinearMap.graph := by
  ext ⟨x, y⟩
  rw [Submodule.mem_map_equiv, mem_graph_iff, LinearMap.mem_graph_iff]
  simp [blockEquiv, toEuclideanCLM_apply, WithLp.ext_iff, funext_iff]

/-- A matrix strictly shortens every nonzero vector exactly when its Euclidean operator lies in
the open unit ball. -/
private theorem forall_sum_sq_lt_iff (A : Matrix (Fin r) (Fin q) ℝ) :
    (∀ x : Fin r → ℝ, x ≠ 0 → ∑ j, (x ᵥ* A) j ^ 2 < ∑ i, x i ^ 2) ↔ ‖toEuclideanCLM A‖ < 1 := by
  rw [ContinuousLinearMap.opNorm_lt_one_iff_isSplitNegative_graph,
    Submodule.isSplitNegative_graph_iff]
  refine (WithLp.equiv 2 (Fin r → ℝ)).symm.forall_congr fun x ↦ ?_
  simp [toEuclideanCLM_apply, norm_lt_norm_iff]

/-- **Graph coordinates of the negative planes.** An `r`-plane of `ℝ^{r+q}` is negative definite
for `-Σ_{i<r} v_i² + Σ_{j<q} v_{r+j}²` exactly when it is the graph of `x ↦ x ᵥ* A` for a
matrix `A` that strictly shortens every nonzero vector for the Euclidean norm. -/
theorem negativePlanes_eq_image_graph :
    negativePlanes r q = graph '' {A : Matrix (Fin r) (Fin q) ℝ |
      ∀ x : Fin r → ℝ, x ≠ 0 → ∑ j, (x ᵥ* A) j ^ 2 < ∑ i, x i ^ 2} := by
  ext V
  simp only [mem_image, mem_ofPred_eq, forall_sum_sq_lt_iff]
  constructor
  · intro hV
    obtain ⟨T, hT, hVT⟩ :=
      (mem_negativePlanes_iff_isSplitNegative.1 hV).exists_eq_graph_of_finrank_eq <| by
        rw [LinearEquiv.finrank_map_eq, V.property, finrank_euclideanSpace_fin]
    refine ⟨toEuclideanCLM.symm T, by simpa using hT, Subtype.ext ?_⟩
    apply Submodule.map_injective_of_injective (f := (blockEquiv (r := r) (q := q)).toLinearMap)
      blockEquiv.injective
    rw [map_graph, ContinuousLinearEquiv.apply_symm_apply, hVT]
  · rintro ⟨A, hA, rfl⟩
    rw [mem_negativePlanes_iff_isSplitNegative, map_graph]
    exact (toEuclideanCLM A).opNorm_lt_one_iff_isSplitNegative_graph.1 hA

/-- **The space of maximal negative subspaces is contractible.** In graph coordinates it is the
open unit ball of `ℝ^r →L[ℝ] ℝ^q` (`Metric.contractibleSpace_ball`). -/
instance contractibleSpace_negativePlanes : ContractibleSpace (negativePlanes r q) := by
  have := Metric.contractibleSpace_ball
    (x := (0 : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin q))) zero_lt_one
  exact ((Homeomorph.setCongr negativePlanes_eq_image_graph).trans
    ((isOpenEmbedding_graph.isEmbedding.homeomorphImage _).symm.trans
      (toEuclideanCLM.toHomeomorph.subtype fun A ↦
        (forall_sum_sq_lt_iff A).trans mem_ball_zero_iff.symm))).contractibleSpace

end finiteGrassmannian
end TauCeti
