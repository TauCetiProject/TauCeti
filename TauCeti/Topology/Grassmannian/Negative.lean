/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.Graph
public import Mathlib.Analysis.Convex.Contractible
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
(`TauCeti.finiteGrassmannian.negativePlanes_eq_image_graph`). This set of matrices is star-convex
about `0`, since the contraction `A ↦ t • A` preserves it for `0 ≤ t ≤ 1`, and graph coordinates
are a topological embedding. Hence the space of maximal negative definite subspaces is
contractible (`TauCeti.finiteGrassmannian.contractibleSpace_negativePlanes`), and in particular
path connected. This is the connectedness through which the orientations that two Morse charts
induce on their negative subspaces are compared: along a path of negative frames, the orientation
relative to the negative coordinate block is constant
(`ContinuousLinearMap.det_fst_comp_pos_iff_of_norm_snd_lt`, stated for the normed form
`Submodule.IsSplitNegative` of the same negativity condition).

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

/-- A negative vector of the Morse form has nonzero first block. -/
private theorem ne_zero_of_sum_sq_lt {v : Fin (r + q) → ℝ}
    (h : ∑ j, v (Fin.natAdd r j) ^ 2 < ∑ i, v (Fin.castAdd q i) ^ 2) :
    (fun i ↦ v (Fin.castAdd q i)) ≠ 0 := by
  intro h0
  simp only [funext_iff, Pi.zero_apply] at h0
  simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at h
  exact (Finset.sum_nonneg fun j _ ↦ sq_nonneg _).not_gt h

/-- **Graph coordinates of the negative planes.** An `r`-plane of `ℝ^{r+q}` is negative definite
for `-Σ_{i<r} v_i² + Σ_{j<q} v_{r+j}²` exactly when it is the graph of `x ↦ x ᵥ* A` for a
matrix `A` that strictly shortens every nonzero vector for the Euclidean norm. -/
theorem negativePlanes_eq_image_graph :
    negativePlanes r q = graph '' {A : Matrix (Fin r) (Fin q) ℝ |
      ∀ x : Fin r → ℝ, x ≠ 0 → ∑ j, (x ᵥ* A) j ^ 2 < ∑ i, x i ^ 2} := by
  ext V
  constructor
  · intro hV
    rw [mem_negativePlanes] at hV
    -- The plane maps bijectively to the negative block, so it is the graph of a linear map `g`.
    have hinj : Function.Injective ((LinearMap.fst ℝ (Fin r → ℝ) (Fin q → ℝ)).comp
        (V.val.map (LinearEquiv.piFinAppend ℝ ℝ r q).toLinearMap).subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨w, hw⟩ hw0
      obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hw
      by_cases hv0 : v = 0
      · simp [hv0, Pi.zero_def]
      · exact absurd (by simpa using hw0) (ne_zero_of_sum_sq_lt (hV v hv hv0))
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [LinearEquiv.finrank_map_eq, V.property, Module.finrank_fin_fun])).1 hinj
    obtain ⟨g, hg⟩ := Submodule.exists_eq_graph ⟨hinj, hsurj⟩
    refine ⟨(LinearMap.toMatrix' g)ᵀ, fun x hx ↦ ?_, Subtype.ext ?_⟩
    · obtain ⟨v, hv, hve⟩ := Submodule.mem_map.1 (hg ▸ (LinearMap.mem_graph_iff g (x, g x)).2 rfl :
        (x, g x) ∈ V.val.map (LinearEquiv.piFinAppend ℝ ℝ r q).toLinearMap)
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.piFinAppend_apply, Prod.mk.injEq] at hve
      obtain ⟨rfl, h₂⟩ := hve
      rw [vecMul_transpose, ← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix', ← h₂]
      exact hV v hv fun h ↦ hx (by simp [h, Pi.zero_def])
    · apply Submodule.map_injective_of_injective
        (f := (LinearEquiv.piFinAppend ℝ ℝ r q).toLinearMap)
        (LinearEquiv.piFinAppend ℝ ℝ r q).injective
      rw [map_piFinAppend_graph, transpose_transpose, Matrix.toLin'_apply',
        LinearMap.mulVecLin_toMatrix', ← hg]
  · rintro ⟨A, hA, rfl⟩
    refine mem_negativePlanes.2 fun v hv hv0 ↦ ?_
    rw [mem_graph_iff] at hv
    have hx : (fun i ↦ v (Fin.castAdd q i)) ≠ 0 := by
      intro h0
      refine hv0 (funext fun k ↦ Fin.addCases (fun i ↦ congrFun h0 i) (fun j ↦ ?_) k)
      simpa [h0] using congrFun hv j
    simpa [← hv] using hA _ hx

/-- **The space of maximal negative subspaces is contractible.** In graph coordinates it is the
set of strict contractions, which the straight-line contraction `A ↦ t • A` retracts onto `0`. -/
instance contractibleSpace_negativePlanes : ContractibleSpace (negativePlanes r q) := by
  let S := {A : Matrix (Fin r) (Fin q) ℝ |
    ∀ x : Fin r → ℝ, x ≠ 0 → ∑ j, (x ᵥ* A) j ^ 2 < ∑ i, x i ^ 2}
  have hS : StarConvex ℝ 0 S := by
    intro A hA a b _ hb hab x hx
    have hb1 : b ^ 2 ≤ 1 := pow_le_one₀ hb (by linarith)
    simp only [smul_zero, zero_add, vecMul_smul, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
    exact (mul_le_of_le_one_left (Finset.sum_nonneg fun j _ ↦ sq_nonneg _) hb1).trans_lt
      (hA x hx)
  have h0 : (0 : Matrix (Fin r) (Fin q) ℝ) ∈ S := by
    intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    simp only [vecMul_zero, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero]
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have := hS.contractibleSpace ⟨0, h0⟩
  exact ((Homeomorph.setCongr negativePlanes_eq_image_graph).trans
    (isOpenEmbedding_graph.isEmbedding.homeomorphImage S).symm).contractibleSpace

end finiteGrassmannian
end TauCeti
