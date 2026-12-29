/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Algebra.BigOperators.Fin
public import TauCeti.Analysis.Convex.StdSimplex.Boundary
public import TauCeti.InformationTheory.Coding.Elementary.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import TauCeti.Analysis.Convex.StdSimplex.Dense
import Mathlib.Tactic.Ring

/-!
# The Fisher–Rao metric and the Amari–Chentsov tensor on probability simplices

The open probability simplex is `TauCeti.openStdSimplex ℝ (Fin m)`, the set of `p : Fin m → ℝ`
with positive coordinates summing to `1` (`TauCeti.mem_openStdSimplex_iff_sum_eq_one`); its
tangent space is the submodule `TauCeti.singleParityCheckCode ℝ (Fin m)` of vectors with
coordinate sum `0`, of dimension `m - 1` (`TauCeti.finrank_singleParityCheckCode`).
(`TauCeti.simplexTangent` is the same hyperplane inside `EuclideanSpace ℝ ι`; the forms below act
on plain coordinate vectors.)

The **Fisher–Rao metric** at `p` is the bilinear form `fisherRao p u v = ∑ uᵢ vᵢ / pᵢ` and the
**Amari–Chentsov tensor** is the trilinear form `amariChentsov p u v w = ∑ uᵢ vᵢ wᵢ / pᵢ²`. Both
are defined for vectors indexed by any finite type and at every `p`, with Lean's `x / 0 = 0` at
vanishing coordinates.

A **congruent embedding** `e : CongruentEmbedding m n` (Chentsov's Markov congruent embedding of
`S_m` into `S_n`) is a surjection `e.block : Fin n → Fin m` onto the blocks together with positive
weights `e.q` summing to `1` on each block. Its linear map `e.toLinearMap`,
`p ↦ (p (block j) · q j)ⱼ`, is injective and maps the open simplex on `Fin m` into the open
simplex on `Fin n` and the tangent space on `Fin m` into the tangent space on `Fin n`; being
linear, it is its own derivative (`CongruentEmbedding.hasFDerivAt_toLinearMap`). Every
permutation of `Fin m`, with unit weights, is a congruent embedding (`CongruentEmbedding.ofPerm`),
and every congruent self-embedding arises in this way (`CongruentEmbedding.exists_eq_ofPerm`).

## Main definitions

* `TauCeti.fisherRao`, `TauCeti.amariChentsov`: the Fisher–Rao metric and the Amari–Chentsov
  tensor.
* `TauCeti.fisherRaoForm`, `TauCeti.amariChentsovForm`: the two forms bundled as a bilinear and
  a trilinear map, evaluating to `fisherRao` and `amariChentsov` (`@[simp]`).
* `TauCeti.CongruentEmbedding`, `TauCeti.CongruentEmbedding.toLinearMap`: congruent embeddings of
  simplices and their linear maps; `TauCeti.CongruentEmbedding.mk'` builds one without the
  surjectivity field, which follows from the weight condition; `TauCeti.CongruentEmbedding.ofPerm`
  is the embedding of a permutation.
* `TauCeti.CongruentEmbedding.split`: the embedding that splits block `i` into `k i` parts of
  equal weight.

## Main results

* `TauCeti.fisherRao_add_left`, `TauCeti.fisherRao_smul_left`, `TauCeti.amariChentsov_add_left`,
  `TauCeti.amariChentsov_smul_left`, their `_right` versions and the `_middle` versions for
  `amariChentsov`: the two forms are additive and homogeneous in each vector argument; the
  `_zero_left`, `_zero_middle` and `_zero_right` lemmas are `@[simp]`.
* `TauCeti.fisherRao_comm`, `TauCeti.amariChentsov_comm_left`,
  `TauCeti.amariChentsov_comm_right`: the two forms are symmetric in their vector arguments.
* `TauCeti.fisherRao_self_pos`: the Fisher–Rao form is positive definite at every point with
  positive coordinates, in particular on the tangent space at every point of the open simplex.
* `TauCeti.continuousOn_fisherRao`, `TauCeti.continuousOn_amariChentsov`: both forms are
  continuous in the base point on the open simplex, for fixed vector arguments.
* `TauCeti.CongruentEmbedding.injective_toLinearMap`: the map of a congruent embedding is
  injective.
* `TauCeti.CongruentEmbedding.ext`: a congruent embedding is determined by its linear map.
* `TauCeti.CongruentEmbedding.toLinearMap_split_div_sum`: the splitting embedding maps
  `(k i / N)ᵢ`, where `N = ∑ j, k j`, to the centre of the simplex on `Fin N`.
* `TauCeti.CongruentEmbedding.toLinearMap_mem_openStdSimplex_iff`,
  `TauCeti.CongruentEmbedding.toLinearMap_mem_singleParityCheckCode_iff`: congruent embeddings
  preserve and reflect the open simplex and its tangent space;
  `TauCeti.CongruentEmbedding.comap_toLinearMap_singleParityCheckCode` states the second as a
  comap equality.
* `TauCeti.fisherRao_congruentEmbedding`, `TauCeti.amariChentsov_congruentEmbedding`: the
  Fisher–Rao metric and the Amari–Chentsov tensor are invariant under congruent embeddings, at
  every `p` and for all vectors `u`, `v`, `w`; both are `@[simp↓]` (Chentsov, proof of Thm 11.1,
  pp. 159–160, for the Fisher–Rao form on tangent vectors at points of the open simplex).

## Attribution

Adapted from lean-CKSD (<https://github.com/bjbraams/lean-CKSD>),
`CKSD/Asymptotics/InformationGeometry.lean` (`fisherRaoMetric`, `amariChentsovTensor`,
`openProbabilitySimplex`, `simplexTangentSpace`, `CongruentSimplexEmbedding`,
`CongruentSimplexEmbedding.surjective_block`, `fisherRaoMetric_congruent_embedding`), with AI
assistance (Claude); restated for `Fin m` with the weight condition over the fibres of `block`.
The Amari–Chentsov invariance, positivity and permutation statements are new.

## References

* N. N. Čencov (Chentsov), *Statistical Decision Rules and Optimal Inference*, Translations of
  Mathematical Monographs 53, American Mathematical Society, 1982.
-/

public section

noncomputable section

namespace TauCeti

open Finset

/-! ### The Fisher–Rao metric and the Amari–Chentsov tensor -/

section Forms

variable {ι : Type*} [Fintype ι]

/-- The Fisher–Rao metric `∑ uᵢ vᵢ / pᵢ` at `p`. -/
def fisherRao (p u v : ι → ℝ) : ℝ := ∑ i, u i * v i / p i

/-- The defining formula of `fisherRao`. -/
theorem fisherRao_def (p u v : ι → ℝ) : fisherRao p u v = ∑ i, u i * v i / p i := (rfl)

/-- The Amari–Chentsov tensor `∑ uᵢ vᵢ wᵢ / pᵢ²` at `p`. -/
def amariChentsov (p u v w : ι → ℝ) : ℝ := ∑ i, u i * v i * w i / p i ^ 2

/-- The defining formula of `amariChentsov`. -/
theorem amariChentsov_def (p u v w : ι → ℝ) :
    amariChentsov p u v w = ∑ i, u i * v i * w i / p i ^ 2 := (rfl)

/-! #### Multilinearity in the vector arguments -/

/-- The Fisher–Rao form vanishes when its first vector is `0`. -/
@[simp]
theorem fisherRao_zero_left (p v : ι → ℝ) : fisherRao p 0 v = 0 := by
  simp [fisherRao_def]

/-- The Fisher–Rao form vanishes when its second vector is `0`. -/
@[simp]
theorem fisherRao_zero_right (p u : ι → ℝ) : fisherRao p u 0 = 0 := by
  simp [fisherRao_def]

/-- The Fisher–Rao form is additive in its first vector. -/
theorem fisherRao_add_left (p u₁ u₂ v : ι → ℝ) :
    fisherRao p (u₁ + u₂) v = fisherRao p u₁ v + fisherRao p u₂ v := by
  simp only [fisherRao_def, Pi.add_apply, add_mul, add_div, sum_add_distrib]

/-- The Fisher–Rao form is additive in its second vector. -/
theorem fisherRao_add_right (p u v₁ v₂ : ι → ℝ) :
    fisherRao p u (v₁ + v₂) = fisherRao p u v₁ + fisherRao p u v₂ := by
  simp only [fisherRao_def, Pi.add_apply, mul_add, add_div, sum_add_distrib]

/-- The Fisher–Rao form is homogeneous in its first vector. -/
theorem fisherRao_smul_left (p : ι → ℝ) (c : ℝ) (u v : ι → ℝ) :
    fisherRao p (c • u) v = c * fisherRao p u v := by
  simp only [fisherRao_def, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc, mul_div_assoc]

/-- The Fisher–Rao form is homogeneous in its second vector. -/
theorem fisherRao_smul_right (p : ι → ℝ) (c : ℝ) (u v : ι → ℝ) :
    fisherRao p u (c • v) = c * fisherRao p u v := by
  simp only [fisherRao_def, Pi.smul_apply, smul_eq_mul, mul_sum, mul_div_assoc]
  exact sum_congr rfl fun i _ ↦ by ring

/-- The Amari–Chentsov tensor vanishes when its first vector is `0`. -/
@[simp]
theorem amariChentsov_zero_left (p v w : ι → ℝ) : amariChentsov p 0 v w = 0 := by
  simp [amariChentsov_def]

/-- The Amari–Chentsov tensor vanishes when its second vector is `0`. -/
@[simp]
theorem amariChentsov_zero_middle (p u w : ι → ℝ) : amariChentsov p u 0 w = 0 := by
  simp [amariChentsov_def]

/-- The Amari–Chentsov tensor vanishes when its third vector is `0`. -/
@[simp]
theorem amariChentsov_zero_right (p u v : ι → ℝ) : amariChentsov p u v 0 = 0 := by
  simp [amariChentsov_def]

/-- The Amari–Chentsov tensor is additive in its first vector. -/
theorem amariChentsov_add_left (p u₁ u₂ v w : ι → ℝ) :
    amariChentsov p (u₁ + u₂) v w = amariChentsov p u₁ v w + amariChentsov p u₂ v w := by
  simp only [amariChentsov_def, Pi.add_apply, add_mul, add_div, sum_add_distrib]

/-- The Amari–Chentsov tensor is additive in its second vector. -/
theorem amariChentsov_add_middle (p u v₁ v₂ w : ι → ℝ) :
    amariChentsov p u (v₁ + v₂) w = amariChentsov p u v₁ w + amariChentsov p u v₂ w := by
  simp only [amariChentsov_def, Pi.add_apply, mul_add, add_mul, add_div, sum_add_distrib]

/-- The Amari–Chentsov tensor is additive in its third vector. -/
theorem amariChentsov_add_right (p u v w₁ w₂ : ι → ℝ) :
    amariChentsov p u v (w₁ + w₂) = amariChentsov p u v w₁ + amariChentsov p u v w₂ := by
  simp only [amariChentsov_def, Pi.add_apply, mul_add, add_div, sum_add_distrib]

/-- The Amari–Chentsov tensor is homogeneous in its first vector. -/
theorem amariChentsov_smul_left (p : ι → ℝ) (c : ℝ) (u v w : ι → ℝ) :
    amariChentsov p (c • u) v w = c * amariChentsov p u v w := by
  simp only [amariChentsov_def, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc, mul_div_assoc]

/-- The Amari–Chentsov tensor is homogeneous in its second vector. -/
theorem amariChentsov_smul_middle (p : ι → ℝ) (c : ℝ) (u v w : ι → ℝ) :
    amariChentsov p u (c • v) w = c * amariChentsov p u v w := by
  simp only [amariChentsov_def, Pi.smul_apply, smul_eq_mul, mul_sum, mul_div_assoc]
  exact sum_congr rfl fun i _ ↦ by ring

/-- The Amari–Chentsov tensor is homogeneous in its third vector. -/
theorem amariChentsov_smul_right (p : ι → ℝ) (c : ℝ) (u v w : ι → ℝ) :
    amariChentsov p u v (c • w) = c * amariChentsov p u v w := by
  simp only [amariChentsov_def, Pi.smul_apply, smul_eq_mul, mul_sum, mul_div_assoc]
  exact sum_congr rfl fun i _ ↦ by ring

/-! #### The bundled forms -/

/-- The Fisher–Rao metric at `p` as a bilinear form. -/
def fisherRaoForm (p : ι → ℝ) : LinearMap.BilinForm ℝ (ι → ℝ) :=
  LinearMap.mk₂ ℝ (fisherRao p) (fisherRao_add_left p) (fisherRao_smul_left p)
    (fisherRao_add_right p) (fisherRao_smul_right p)

/-- The bilinear form `fisherRaoForm p` evaluates to `fisherRao p`. -/
@[simp]
theorem fisherRaoForm_apply (p u v : ι → ℝ) : fisherRaoForm p u v = fisherRao p u v := (rfl)

/-- The Amari–Chentsov tensor at `p` as a trilinear form. -/
def amariChentsovForm (p : ι → ℝ) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun u := LinearMap.mk₂ ℝ (amariChentsov p u) (amariChentsov_add_middle p u)
    (fun c v w ↦ amariChentsov_smul_middle p c u v w) (amariChentsov_add_right p u)
    (fun c v w ↦ amariChentsov_smul_right p c u v w)
  map_add' u₁ u₂ := by
    ext v w
    exact amariChentsov_add_left p u₁ u₂ v w
  map_smul' c u := by
    ext v w
    exact amariChentsov_smul_left p c u v w

/-- The trilinear form `amariChentsovForm p` evaluates to `amariChentsov p`. -/
@[simp]
theorem amariChentsovForm_apply (p u v w : ι → ℝ) :
    amariChentsovForm p u v w = amariChentsov p u v w := (rfl)

/-! #### Symmetry and positivity -/

/-- The Fisher–Rao form is symmetric. -/
theorem fisherRao_comm (p u v : ι → ℝ) : fisherRao p u v = fisherRao p v u := by
  simp only [fisherRao_def, mul_comm (u _)]

/-- The Amari–Chentsov tensor is symmetric in its first two vectors. -/
theorem amariChentsov_comm_left (p u v w : ι → ℝ) :
    amariChentsov p u v w = amariChentsov p v u w := by
  simp only [amariChentsov_def, mul_comm (u _)]

/-- The Amari–Chentsov tensor is symmetric in its last two vectors; with
`amariChentsov_comm_left`, it is symmetric under every permutation of its vectors. -/
theorem amariChentsov_comm_right (p u v w : ι → ℝ) :
    amariChentsov p u v w = amariChentsov p u w v := by
  simp only [amariChentsov_def, mul_right_comm (u _)]

/-- The Fisher–Rao form is positive semidefinite at every `p` with nonnegative coordinates. -/
theorem fisherRao_self_nonneg {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (u : ι → ℝ) :
    0 ≤ fisherRao p u u :=
  sum_nonneg fun i _ ↦ div_nonneg (mul_self_nonneg (u i)) (hp i)

/-- The Fisher–Rao form is positive definite at every `p` with positive coordinates, in
particular on the tangent space at every point of the open simplex. -/
theorem fisherRao_self_pos {p : ι → ℝ} (hp : ∀ i, 0 < p i) {u : ι → ℝ} (hu : u ≠ 0) :
    0 < fisherRao p u u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  exact sum_pos' (fun j _ ↦ div_nonneg (mul_self_nonneg (u j)) (hp j).le)
    ⟨i, mem_univ i, div_pos (mul_self_pos.2 hi) (hp i)⟩

/-! #### Continuity in the base point -/

/-- For fixed vectors, the Fisher–Rao form is continuous in the base point on the open simplex. -/
theorem continuousOn_fisherRao (u v : ι → ℝ) :
    ContinuousOn (fun p ↦ fisherRao p u v) (openStdSimplex ℝ ι) := by
  simp only [fisherRao_def]
  exact continuousOn_finsetSum _ fun i _ ↦
    continuousOn_const.div (continuous_apply i).continuousOn
      fun p hp ↦ ((mem_openStdSimplex_iff.1 hp).2 i).ne'

/-- For fixed vectors, the Amari–Chentsov tensor is continuous in the base point on the open
simplex. -/
theorem continuousOn_amariChentsov (u v w : ι → ℝ) :
    ContinuousOn (fun p ↦ amariChentsov p u v w) (openStdSimplex ℝ ι) := by
  simp only [amariChentsov_def]
  exact continuousOn_finsetSum _ fun i _ ↦
    continuousOn_const.div ((continuous_apply i).pow 2).continuousOn
      fun p hp ↦ pow_ne_zero 2 ((mem_openStdSimplex_iff.1 hp).2 i).ne'

/-- With at least three coordinates the Amari–Chentsov tensor is nonzero on the tangent
space whenever the base point is nonzero. -/
theorem exists_amariChentsov_ne_zero {p : ι → ℝ} (hp : p ≠ 0)
    (h : 2 < Fintype.card ι) :
    ∃ u ∈ singleParityCheckCode ℝ ι, ∃ v ∈ singleParityCheckCode ℝ ι,
      ∃ w ∈ singleParityCheckCode ℝ ι, amariChentsov p u v w ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hp
  obtain ⟨u, hu, v, hv, w, hw, he⟩ := exists_mem_singleParityCheckCode_mul_mul_eq_single ℝ ι h a
  refine ⟨u, hu, v, hv, w, hw, ?_⟩
  rw [amariChentsov_def, Fintype.sum_eq_single a fun i hi ↦ by simp [he, hi], he,
    Pi.single_eq_same]
  exact div_ne_zero one_ne_zero (pow_ne_zero _ ha)

end Forms

/-- The uniform distribution on a nonempty finite type belongs to the open simplex. -/
theorem inv_natCast_mem_openStdSimplex {R ι : Type*} [Semifield R] [LinearOrder R]
    [IsStrictOrderedRing R] [Fintype ι] [Nonempty ι] :
    (fun _ : ι ↦ (Fintype.card ι : R)⁻¹) ∈ openStdSimplex R ι := by
  simpa using natCast_div_sum_mem_openStdSimplex (R := R) (k := fun _ : ι ↦ 1) (fun _ ↦ one_pos)

/-! ### Congruent embeddings -/

/-- A congruent embedding of `S_m` into `S_n` (Chentsov's Markov congruent embedding): a
surjection `block : Fin n → Fin m` onto the blocks and positive weights `q` summing to `1` on each
block. -/
structure CongruentEmbedding (m n : ℕ) where
  /-- The block `block j` of the output coordinate `j`. -/
  block : Fin n → Fin m
  /-- Every block is nonempty; this also follows from `sum_q` (see `CongruentEmbedding.mk'`). -/
  surjective : Function.Surjective block
  /-- The weight of each output coordinate within its block. -/
  q : Fin n → ℝ
  /-- The weights are positive. -/
  q_pos : ∀ j, 0 < q j
  /-- The weights sum to `1` on each block. -/
  sum_q : ∀ i, ∑ j ∈ Finset.univ.filter (fun j ↦ block j = i), q j = 1

namespace CongruentEmbedding

variable {m n : ℕ}

/-- A congruent embedding from its blocks and weights alone: surjectivity of `block` follows
from the weight condition, since a sum over an empty block is `0`. -/
def mk' (block : Fin n → Fin m) (q : Fin n → ℝ) (q_pos : ∀ j, 0 < q j)
    (sum_q : ∀ i, ∑ j ∈ Finset.univ.filter (fun j ↦ block j = i), q j = 1) :
    CongruentEmbedding m n where
  block := block
  surjective i := by
    have h : ∑ j ∈ univ.filter (fun j ↦ block j = i), q j ≠ 0 := by
      rw [sum_q i]
      exact one_ne_zero
    obtain ⟨j, hj, -⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨j, (mem_filter.1 hj).2⟩
  q := q
  q_pos := q_pos
  sum_q := sum_q

/-- The blocks of `CongruentEmbedding.mk'`. -/
@[simp]
theorem mk'_block (block : Fin n → Fin m) (q : Fin n → ℝ) (q_pos) (sum_q) :
    (mk' block q q_pos sum_q).block = block := (rfl)

/-- The weights of `CongruentEmbedding.mk'`. -/
@[simp]
theorem mk'_q (block : Fin n → Fin m) (q : Fin n → ℝ) (q_pos) (sum_q) :
    (mk' block q q_pos sum_q).q = q := (rfl)

variable (e : CongruentEmbedding m n)

/-- Summing a function of the blocks against the weights gives the sum over the blocks. -/
theorem sum_comp_block_mul_q (a : Fin m → ℝ) : ∑ j, a (e.block j) * e.q j = ∑ i, a i := by
  rw [← sum_fiberwise univ e.block]
  refine sum_congr rfl fun i _ ↦ ?_
  calc ∑ j ∈ univ.filter (fun j ↦ e.block j = i), a (e.block j) * e.q j
      = ∑ j ∈ univ.filter (fun j ↦ e.block j = i), a i * e.q j :=
        sum_congr rfl fun j hj ↦ by rw [(mem_filter.1 hj).2]
    _ = a i := by rw [← mul_sum, e.sum_q, mul_one]

/-- The linear map `p ↦ (p (block j) · q j)ⱼ` of a congruent embedding. -/
def toLinearMap : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun p j := p (e.block j) * e.q j
  map_add' p p' := by ext j; simp [add_mul]
  map_smul' c p := by ext j; simp [mul_assoc]

/-- The coordinates of the image under a congruent embedding. -/
@[simp]
theorem toLinearMap_apply (p : Fin m → ℝ) (j : Fin n) :
    e.toLinearMap p j = p (e.block j) * e.q j := (rfl)

/-- A congruent embedding preserves coordinate sums. Tagged `simp↓` so that it fires before
`toLinearMap_apply` expands the coordinates. -/
@[simp↓]
theorem sum_toLinearMap_apply (p : Fin m → ℝ) : ∑ j, e.toLinearMap p j = ∑ i, p i := by
  simpa using e.sum_comp_block_mul_q p

/-- The map of a congruent embedding is injective: every block is nonempty and the weights are
nonzero. -/
theorem injective_toLinearMap : Function.Injective e.toLinearMap := by
  intro p p' h
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  exact mul_right_cancel₀ (e.q_pos j).ne' (congrFun h j)

/-- **Extensionality**: a congruent embedding is determined by its linear map. Evaluating at
the all-ones vector recovers the weights, and evaluating at an injective vector then recovers the
blocks. -/
@[ext]
theorem ext {e e' : CongruentEmbedding m n} (h : e.toLinearMap = e'.toLinearMap) : e = e' := by
  have hq : e.q = e'.q := funext fun j ↦ by
    simpa using congrFun (LinearMap.congr_fun h fun _ ↦ 1) j
  have hb : e.block = e'.block := funext fun j ↦ by
    have hj := congrFun (LinearMap.congr_fun h fun i ↦ (i : ℝ)) j
    simp only [toLinearMap_apply, hq] at hj
    exact Fin.ext (by exact_mod_cast mul_right_cancel₀ (e'.q_pos j).ne' hj)
  cases e
  cases e'
  cases hq
  cases hb
  rfl

/-- The map of a congruent embedding is linear, so it is its own derivative. -/
theorem hasFDerivAt_toLinearMap (p : Fin m → ℝ) :
    HasFDerivAt e.toLinearMap (LinearMap.toContinuousLinearMap e.toLinearMap) p :=
  (LinearMap.toContinuousLinearMap e.toLinearMap).hasFDerivAt

/-- A vector lies in the open simplex on `Fin m` if and only if its image under a congruent
embedding lies in the open simplex on `Fin n`. Tagged `simp↓` so that it fires before
`mem_openStdSimplex_iff` unfolds the membership. -/
@[simp↓]
theorem toLinearMap_mem_openStdSimplex_iff {p : Fin m → ℝ} :
    e.toLinearMap p ∈ openStdSimplex ℝ (Fin n) ↔ p ∈ openStdSimplex ℝ (Fin m) := by
  rw [mem_openStdSimplex_iff_sum_eq_one, mem_openStdSimplex_iff_sum_eq_one,
    e.sum_toLinearMap_apply]
  refine and_congr_left' ⟨fun h i ↦ ?_, fun h j ↦ mul_pos (h _) (e.q_pos j)⟩
  obtain ⟨j, rfl⟩ := e.surjective i
  exact pos_of_mul_pos_left (h j) (e.q_pos j).le

/-- A congruent embedding maps the open simplex on `Fin m` into the open simplex on `Fin n`. -/
theorem toLinearMap_mem_openStdSimplex {p : Fin m → ℝ} (hp : p ∈ openStdSimplex ℝ (Fin m)) :
    e.toLinearMap p ∈ openStdSimplex ℝ (Fin n) :=
  e.toLinearMap_mem_openStdSimplex_iff.2 hp

/-- A vector is tangent to `S_m` if and only if its image under a congruent embedding is tangent
to `S_n`. Not `@[simp]`: `simp` already proves it from `mem_singleParityCheckCode` and
`sum_toLinearMap_apply`. -/
theorem toLinearMap_mem_singleParityCheckCode_iff {u : Fin m → ℝ} :
    e.toLinearMap u ∈ singleParityCheckCode ℝ (Fin n) ↔
      u ∈ singleParityCheckCode ℝ (Fin m) := by
  rw [mem_singleParityCheckCode, mem_singleParityCheckCode, e.sum_toLinearMap_apply]

/-- A congruent embedding maps tangent vectors of `S_m` to tangent vectors of `S_n`. -/
theorem toLinearMap_mem_singleParityCheckCode {u : Fin m → ℝ}
    (hu : u ∈ singleParityCheckCode ℝ (Fin m)) :
    e.toLinearMap u ∈ singleParityCheckCode ℝ (Fin n) :=
  e.toLinearMap_mem_singleParityCheckCode_iff.2 hu

/-- `CongruentEmbedding.toLinearMap_mem_openStdSimplex` as a `Set.MapsTo` statement. -/
theorem mapsTo_toLinearMap_openStdSimplex :
    Set.MapsTo e.toLinearMap (openStdSimplex ℝ (Fin m)) (openStdSimplex ℝ (Fin n)) :=
  fun _ ↦ e.toLinearMap_mem_openStdSimplex

/-- The tangent space of `S_m` is the preimage of the tangent space of `S_n` under a congruent
embedding. -/
theorem comap_toLinearMap_singleParityCheckCode :
    (singleParityCheckCode ℝ (Fin n)).comap e.toLinearMap = singleParityCheckCode ℝ (Fin m) :=
  Submodule.ext fun _ ↦ e.toLinearMap_mem_singleParityCheckCode_iff

/-- The congruent embedding of a permutation `σ` of `Fin m`, with unit weights. -/
def ofPerm (σ : Equiv.Perm (Fin m)) : CongruentEmbedding m m where
  block := σ
  surjective := σ.surjective
  q _ := 1
  q_pos _ := one_pos
  sum_q i := by
    rw [sum_const, nsmul_one, Nat.cast_eq_one, card_eq_one]
    exact ⟨σ.symm i, by ext j; simp [Equiv.eq_symm_apply]⟩

/-- The blocks of the embedding of a permutation. -/
@[simp]
theorem ofPerm_block (σ : Equiv.Perm (Fin m)) : (ofPerm σ).block = σ := (rfl)

/-- The weights of the embedding of a permutation. Not `@[simp]`: `q_eq_one` covers every
congruent self-embedding. -/
theorem ofPerm_q (σ : Equiv.Perm (Fin m)) : (ofPerm σ).q = 1 := (rfl)

/-- The embedding of a permutation `σ` permutes the coordinates: `p ↦ p ∘ σ`. Not `@[simp]`:
rewriting images to compositions would keep the membership and invariance lemmas for
`toLinearMap` from applying; use it as an explicit rewrite. -/
theorem toLinearMap_ofPerm_apply (σ : Equiv.Perm (Fin m)) (p : Fin m → ℝ) :
    (ofPerm σ).toLinearMap p = p ∘ σ := by
  ext j
  simp [ofPerm_q]

/-- The congruent embedding of `S_m` into `S_N`, `N = ∑ i, k i`, that splits block `i` into
`k i` parts of equal weight `1 / k i`, for positive integers `k i`. -/
def split (k : Fin m → ℕ) (hk : ∀ i, 0 < k i) : CongruentEmbedding m (∑ i, k i) :=
  mk' (multiIndexWord k) (fun j ↦ ((k (multiIndexWord k j) : ℕ) : ℝ)⁻¹)
    (fun j ↦ inv_pos.2 (Nat.cast_pos.2 (hk _))) fun i ↦ by
      calc
        _ = ∑ _j ∈ univ.filter (fun j ↦ multiIndexWord k j = i), (k i : ℝ)⁻¹ :=
          sum_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2]
        _ = 1 := by
          rw [sum_const, card_filter_multiIndexWord_eq, nsmul_eq_mul,
            mul_inv_cancel₀ (Nat.cast_ne_zero.2 (hk i).ne')]

/-- The blocks of the splitting embedding. -/
@[simp]
theorem split_block (k : Fin m → ℕ) (hk : ∀ i, 0 < k i) :
    (split k hk).block = multiIndexWord k :=
  mk'_block ..

/-- The weights of the splitting embedding. -/
@[simp]
theorem split_q (k : Fin m → ℕ) (hk : ∀ i, 0 < k i) (j : Fin (∑ i, k i)) :
    (split k hk).q j = ((k (multiIndexWord k j) : ℕ) : ℝ)⁻¹ :=
  congrFun (mk'_q ..) j

/-- The splitting embedding maps the point `(k i / N)ᵢ` of `S_m`, `N = ∑ j, k j`, to the centre
`(1 / N, …, 1 / N)` of `S_N`. -/
theorem toLinearMap_split_div_sum (k : Fin m → ℕ) (hk : ∀ i, 0 < k i) :
    (split k hk).toLinearMap (fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ)) =
      fun _ ↦ ((∑ j, k j : ℕ) : ℝ)⁻¹ := by
  ext j
  have hkj : (k (multiIndexWord k j) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hk _).ne'
  rw [toLinearMap_apply, split_block, split_q]
  field_simp

/-- The block map of a congruent self-embedding is a surjection of `Fin m` onto itself, hence
injective. -/
theorem injective_block (e : CongruentEmbedding m m) : Function.Injective e.block :=
  Finite.injective_iff_surjective.2 e.surjective

/-- A congruent self-embedding has unit weights: each of its blocks is a single coordinate. -/
@[simp]
theorem q_eq_one (e : CongruentEmbedding m m) : e.q = 1 := by
  funext j
  have h : univ.filter (fun k ↦ e.block k = e.block j) = {j} := by
    ext k
    simp [e.injective_block.eq_iff]
  simpa [h] using e.sum_q (e.block j)

/-- Every congruent self-embedding is the embedding of a permutation: its block map is a
bijection of `Fin m` and its weights are `1`. -/
theorem exists_eq_ofPerm (e : CongruentEmbedding m m) : ∃ σ : Equiv.Perm (Fin m), e = ofPerm σ := by
  have hb : Function.Bijective e.block := ⟨e.injective_block, e.surjective⟩
  refine ⟨Equiv.ofBijective e.block hb, ?_⟩
  apply CongruentEmbedding.ext
  apply LinearMap.ext
  intro p
  funext j
  simp only [toLinearMap_apply, ofPerm_block, q_eq_one, Pi.one_apply, mul_one]
  rw [Equiv.ofBijective_apply]

/-- The congruent embedding of the identity permutation has the identity map. -/
@[simp]
theorem toLinearMap_ofPerm_refl : (ofPerm (Equiv.refl (Fin m))).toLinearMap = LinearMap.id :=
  LinearMap.ext fun p ↦ by simp [toLinearMap_ofPerm_apply]

end CongruentEmbedding

/-! ### Invariance -/

/-- **Invariance of the Fisher–Rao metric** under congruent embeddings, at every `p` and for all
`u`, `v`. Tagged `simp↓` so that it fires before `toLinearMap_apply` expands the coordinates
of the arguments. -/
@[simp↓]
theorem fisherRao_congruentEmbedding {m n : ℕ} (e : CongruentEmbedding m n) (p u v : Fin m → ℝ) :
    fisherRao (e.toLinearMap p) (e.toLinearMap u) (e.toLinearMap v) = fisherRao p u v := by
  -- The summand at `j` is the summand at `block j` times `q j`, also where `p (block j) = 0`.
  have h (j : Fin n) : u (e.block j) * e.q j * (v (e.block j) * e.q j) / (p (e.block j) * e.q j) =
      u (e.block j) * v (e.block j) / p (e.block j) * e.q j := by
    calc
      _ = (u (e.block j) * v (e.block j) * e.q j) * e.q j /
          (p (e.block j) * e.q j) := by ring
      _ = _ := by rw [mul_div_mul_right _ _ (e.q_pos j).ne', mul_div_right_comm]
  simp only [fisherRao_def, CongruentEmbedding.toLinearMap_apply, h]
  exact e.sum_comp_block_mul_q fun i ↦ u i * v i / p i

/-- **Invariance of the Amari–Chentsov tensor** under congruent embeddings, at every `p` and for
all `u`, `v`, `w`. Tagged `simp↓` so that it fires before `toLinearMap_apply` expands the
coordinates of the arguments. -/
@[simp↓]
theorem amariChentsov_congruentEmbedding {m n : ℕ} (e : CongruentEmbedding m n)
    (p u v w : Fin m → ℝ) :
    amariChentsov (e.toLinearMap p) (e.toLinearMap u) (e.toLinearMap v) (e.toLinearMap w) =
      amariChentsov p u v w := by
  -- The summand at `j` is the summand at `block j` times `q j`, also where `p (block j) = 0`.
  have h (j : Fin n) : u (e.block j) * e.q j * (v (e.block j) * e.q j) * (w (e.block j) * e.q j) /
      (p (e.block j) * e.q j) ^ 2 =
        u (e.block j) * v (e.block j) * w (e.block j) / p (e.block j) ^ 2 * e.q j := by
    calc
      _ = (u (e.block j) * v (e.block j) * w (e.block j) * e.q j) * e.q j ^ 2 /
          (p (e.block j) ^ 2 * e.q j ^ 2) := by rw [mul_pow]; ring
      _ = _ := by
        rw [mul_div_mul_right _ _ (pow_ne_zero 2 (e.q_pos j).ne'), mul_div_right_comm]
  simp only [amariChentsov_def, CongruentEmbedding.toLinearMap_apply, h]
  exact e.sum_comp_block_mul_q fun i ↦ u i * v i * w i / p i ^ 2

end TauCeti
