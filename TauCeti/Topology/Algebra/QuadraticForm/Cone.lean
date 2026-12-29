/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import TauCeti.LinearAlgebra.Dimension.SubspaceRank
public import TauCeti.Topology.Algebra.Module.SolidComplemented
import TauCeti.LinearAlgebra.QuadraticForm.DefiniteSplitting
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# Quadratic cones

For a continuous quadratic form `Q` on a real topological vector space, the *quadratic cones*
`{x | Q x ≤ 0}` and `{x | 0 ≤ Q x}` are closed and invariant under all scalars
(`QuadraticForm.isInvariantBlock_setOf_nonpos`). If `Q` is negative definite on a
subspace `W` of dimension `k` and positive definite on a complement `H` of `W`, then
`{x | Q x ≤ 0}` is a cone of rank `k` in the sense of Sánchez and of Feng, Wang and Wu: it contains
the `k`-dimensional subspace `W` and no larger one. It is moreover `k`-solid, since the nonzero
vectors of `W` lie in the open set `{x | Q x < 0}`, and, when `H` is closed (which is automatic in
finite dimension), complemented of rank `k`, since it meets `H` only at the origin. These
are the nondegeneracy conditions under which flows monotone with respect to a cone are studied, and
quadratic cones are the examples for which they can be checked on the coefficients of a vector
field.

The boundary of `{x | Q x ≤ 0}` is the null set of `Q` as soon as `Q` takes a positive value,
whether or not `Q` is nondegenerate: from a point `x` with `Q x ≥ 0` one enters
`{x | 0 < Q x}` by moving along a vector `v` with `Q v > 0`, in the direction `v` or `-v` in which
the polar form `polar Q x v` helps. Applied to `-Q`, this describes the boundary of `{x | 0 ≤ Q x}`
when `Q` takes a negative value.

## Main results

* `QuadraticForm.setOf_nonneg_subset_closure_setOf_pos`,
  `QuadraticForm.setOf_nonpos_subset_closure_setOf_neg`: if `Q` takes a positive value,
  `{x | 0 ≤ Q x}` lies in the closure of `{x | 0 < Q x}`, and dually if `Q` takes a negative value;
  here `Q` need not be continuous.
* `QuadraticForm.closure_setOf_pos`, `QuadraticForm.closure_setOf_neg`,
  `QuadraticForm.interior_setOf_nonpos`, `QuadraticForm.interior_setOf_nonneg`,
  `QuadraticForm.frontier_setOf_nonpos`, `QuadraticForm.frontier_setOf_nonneg`: closures, interiors
  and boundaries of the sets on which `Q` has a given sign.
* `QuadraticForm.closure_compl_setOf_nonpos`, `QuadraticForm.closure_compl_setOf_nonneg`: the
  closure of the complement of `{x | Q x ≤ 0}` is `{x | 0 ≤ Q x}`, the cone defined by `-Q`, and
  conversely.
* `QuadraticForm.isSolidOfRank_setOf_nonpos`, `QuadraticForm.isComplementedOfRank_setOf_nonpos`:
  solidity of `{x | Q x ≤ 0}`, and its complementedness when `H` is closed, with counterparts for
  `{x | 0 ≤ Q x}`.
* `QuadraticForm.subspaceRank_eq_and_isSolidOfRank_and_isComplementedOfRank_setOf_nonpos`: in finite
  dimension, `{x | Q x ≤ 0}` is a `k`-solid cone of rank `k`, complemented of rank `k`.

## References

* L. A. Sánchez, *Cones of rank 2 and the Poincaré–Bendixson property for a new class of
  monotone systems*, J. Differential Equations 246 (2009), 1978–1990.
* L. Feng, Y. Wang, J. Wu, *Semiflows "monotone with respect to high-rank cones" on a Banach
  space*, SIAM J. Math. Anal. 49 (2017); arXiv:1603.05129, §2 and §6.
-/

public section

open Filter Module QuadraticMap Set TauCeti Topology

namespace QuadraticForm

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [TopologicalSpace 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  {Q : QuadraticForm 𝕜 E}

section Interior

variable [IsStrictOrderedRing 𝕜] [OrderTopology 𝕜] [ContinuousAdd E] [ContinuousSMul 𝕜 E]

/-- If a quadratic form takes a positive value, every point at which it is nonnegative is a limit of
points at which it is positive. The form need not be continuous. -/
theorem setOf_nonneg_subset_closure_setOf_pos (hQ : ∃ v, 0 < Q v) :
    {x | 0 ≤ Q x} ⊆ closure {x | 0 < Q x} := by
  intro x (hx : 0 ≤ Q x)
  -- choose `v` with `Q v > 0` pointing in the direction in which `Q` increases to first order
  obtain ⟨v, hv, hxv⟩ : ∃ v, 0 < Q v ∧ 0 ≤ polar Q x v := by
    obtain ⟨v, hv⟩ := hQ
    rcases le_total 0 (polar Q x v) with h | h
    · exact ⟨v, hv, h⟩
    · exact ⟨-v, by rwa [QuadraticMap.map_neg], by rw [polar_neg_right]; exact neg_nonneg.2 h⟩
  have hlim : Tendsto (fun t : 𝕜 ↦ x + t • v) (𝓝[>] 0) (𝓝 x) :=
    ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' (0 : 𝕜) x
      (by simp)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  have hval : Q (x + t • v) = Q x + t * t * Q v + t * polar Q x v := by
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_smul_right, smul_eq_mul, smul_eq_mul]
  rw [mem_ofPred_eq, hval]
  have := mul_pos (mul_pos ht ht) hv
  have := mul_nonneg ht.le hxv
  linarith

/-- If a quadratic form takes a negative value, every point at which it is nonpositive is a limit of
points at which it is negative. The form need not be continuous. -/
theorem setOf_nonpos_subset_closure_setOf_neg (hQ : ∃ v, Q v < 0) :
    {x | Q x ≤ 0} ⊆ closure {x | Q x < 0} := by
  simpa using setOf_nonneg_subset_closure_setOf_pos (Q := -Q) (by simpa using hQ)

/-- If a continuous quadratic form takes a positive value, the closure of the set where it is
positive is the set where it is nonnegative. -/
theorem closure_setOf_pos (hc : Continuous Q) (hQ : ∃ v, 0 < Q v) :
    closure {x | 0 < Q x} = {x | 0 ≤ Q x} :=
  (closure_lt_subset_le continuous_const hc).antisymm (setOf_nonneg_subset_closure_setOf_pos hQ)

/-- If a continuous quadratic form takes a negative value, the closure of the set where it is
negative is the set where it is nonpositive. -/
theorem closure_setOf_neg (hc : Continuous Q) (hQ : ∃ v, Q v < 0) :
    closure {x | Q x < 0} = {x | Q x ≤ 0} :=
  (closure_lt_subset_le hc continuous_const).antisymm (setOf_nonpos_subset_closure_setOf_neg hQ)

/-- If a continuous quadratic form takes a positive value, the closure of the complement of the
quadratic cone `{x | Q x ≤ 0}` is the quadratic cone `{x | 0 ≤ Q x}`. -/
theorem closure_compl_setOf_nonpos (hc : Continuous Q) (hQ : ∃ v, 0 < Q v) :
    closure {x | Q x ≤ 0}ᶜ = {x | 0 ≤ Q x} := by
  rw [← closure_setOf_pos hc hQ]
  congr 1
  ext x
  simp

/-- If a continuous quadratic form takes a negative value, the closure of the complement of the
quadratic cone `{x | 0 ≤ Q x}` is the quadratic cone `{x | Q x ≤ 0}`. -/
theorem closure_compl_setOf_nonneg (hc : Continuous Q) (hQ : ∃ v, Q v < 0) :
    closure {x | 0 ≤ Q x}ᶜ = {x | Q x ≤ 0} := by
  simpa using closure_compl_setOf_nonpos (Q := -Q) (by simpa using hc.neg) (by simpa using hQ)

/-- If a continuous quadratic form takes a positive value, the interior of the quadratic cone
`{x | Q x ≤ 0}` is the set where the form is negative. Without a positive value the cone is the
whole space. -/
theorem interior_setOf_nonpos (hc : Continuous Q) (hQ : ∃ v, 0 < Q v) :
    interior {x | Q x ≤ 0} = {x | Q x < 0} := by
  rw [interior_eq_compl_closure_compl, closure_compl_setOf_nonpos hc hQ]
  ext x
  simp

/-- If a continuous quadratic form takes a negative value, the interior of the quadratic cone
`{x | 0 ≤ Q x}` is the set where the form is positive. -/
theorem interior_setOf_nonneg (hc : Continuous Q) (hQ : ∃ v, Q v < 0) :
    interior {x | 0 ≤ Q x} = {x | 0 < Q x} := by
  simpa using interior_setOf_nonpos (Q := -Q) (by simpa using hc.neg) (by simpa using hQ)

/-- If a continuous quadratic form takes a positive value, the boundary of the quadratic cone
`{x | Q x ≤ 0}` is the null set of the form. -/
theorem frontier_setOf_nonpos (hc : Continuous Q) (hQ : ∃ v, 0 < Q v) :
    frontier {x | Q x ≤ 0} = {x | Q x = 0} := by
  rw [(isClosed_le hc continuous_const).frontier_eq, interior_setOf_nonpos hc hQ]
  ext x
  simp [le_antisymm_iff]

/-- If a continuous quadratic form takes a negative value, the boundary of the quadratic cone
`{x | 0 ≤ Q x}` is the null set of the form. -/
theorem frontier_setOf_nonneg (hc : Continuous Q) (hQ : ∃ v, Q v < 0) :
    frontier {x | 0 ≤ Q x} = {x | Q x = 0} := by
  simpa using frontier_setOf_nonpos (Q := -Q) (by simpa using hc.neg) (by simpa using hQ)

end Interior

section Rank

variable {W H : Submodule 𝕜 E}

/-- If a continuous quadratic form is negative definite on a finite-dimensional subspace `W`, the
quadratic cone `{x | Q x ≤ 0}` is solid of rank `dim W`. -/
theorem isSolidOfRank_setOf_nonpos [OrderClosedTopology 𝕜] [FiniteDimensional 𝕜 W]
    (hc : Continuous Q) (hW : ∀ w ∈ W, w ≠ 0 → Q w < 0) :
    IsSolidOfRank 𝕜 {x | Q x ≤ 0} (finrank 𝕜 W) :=
  isSolidOfRank_iff.2 ⟨W, (finrank_eq_rank 𝕜 W).symm, fun x hx ↦
    lt_subset_interior_le hc continuous_const (hW x hx.1 hx.2)⟩

/-- If a continuous quadratic form is positive definite on a finite-dimensional subspace `H`, the
quadratic cone `{x | 0 ≤ Q x}` is solid of rank `dim H`. -/
theorem isSolidOfRank_setOf_nonneg [OrderClosedTopology 𝕜] [FiniteDimensional 𝕜 H]
    (hc : Continuous Q) (hH : ∀ h ∈ H, h ≠ 0 → 0 < Q h) :
    IsSolidOfRank 𝕜 {x | 0 ≤ Q x} (finrank 𝕜 H) :=
  isSolidOfRank_iff.2 ⟨H, (finrank_eq_rank 𝕜 H).symm, fun x hx ↦
    lt_subset_interior_le continuous_const hc (hH x hx.1 hx.2)⟩

omit [TopologicalSpace 𝕜] in
/-- If a quadratic form is positive definite on a closed complement `H` of a finite-dimensional
subspace `W`, the quadratic cone `{x | Q x ≤ 0}` is complemented of rank `dim W`. -/
theorem isComplementedOfRank_setOf_nonpos [FiniteDimensional 𝕜 W] (hWH : IsCompl W H)
    (hcl : IsClosed (H : Set E)) (hH : ∀ h ∈ H, h ≠ 0 → 0 < Q h) :
    IsComplementedOfRank 𝕜 {x | Q x ≤ 0} (finrank 𝕜 W) :=
  isComplementedOfRank_iff.2 ⟨H, hcl, by
    rw [(Submodule.quotientEquivOfIsCompl H W hWH.symm).rank_eq, finrank_eq_rank],
    fun x hx ↦ by_contra fun hx0 ↦ (hH x hx.1 hx0).not_ge hx.2⟩

omit [TopologicalSpace 𝕜] in
/-- If a quadratic form is negative definite on a closed complement `W` of a finite-dimensional
subspace `H`, the quadratic cone `{x | 0 ≤ Q x}` is complemented of rank `dim H`. -/
theorem isComplementedOfRank_setOf_nonneg [FiniteDimensional 𝕜 H] (hWH : IsCompl W H)
    (hcl : IsClosed (W : Set E)) (hW : ∀ w ∈ W, w ≠ 0 → Q w < 0) :
    IsComplementedOfRank 𝕜 {x | 0 ≤ Q x} (finrank 𝕜 H) :=
  isComplementedOfRank_iff.2 ⟨W, hcl, by
    rw [(Submodule.quotientEquivOfIsCompl W H hWH).rank_eq, finrank_eq_rank],
    fun x hx ↦ by_contra fun hx0 ↦ (hW x hx.1 hx0).not_ge hx.2⟩

end Rank

/-- **Quadratic cones in finite dimension.** If a real quadratic form is negative definite on a
subspace `W` of dimension `k` and positive definite on a complement of `W`, then
`{x | Q x ≤ 0}` has rank `k`, is `k`-solid, and is complemented of rank `k`. -/
theorem subspaceRank_eq_and_isSolidOfRank_and_isComplementedOfRank_setOf_nonpos {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E] (Q : QuadraticForm ℝ E)
    {W H : Submodule ℝ E} (hWH : IsCompl W H) {k : ℕ} (hk : finrank ℝ W = k)
    (hW : ∀ w ∈ W, w ≠ 0 → Q w < 0)
    (hH : ∀ h ∈ H, h ≠ 0 → 0 < Q h) :
    subspaceRank ℝ {x | Q x ≤ 0} = k ∧ IsSolidOfRank ℝ {x | Q x ≤ 0} k ∧
      IsComplementedOfRank ℝ {x | Q x ≤ 0} k := by
  subst hk
  refine ⟨?_, isSolidOfRank_setOf_nonpos Q.continuous_of_finiteDimensional hW,
    isComplementedOfRank_setOf_nonpos hWH H.isClosed_of_finiteDimensional hH⟩
  rw [Q.subspaceRank_setOf_nonpos hWH (fun w hw ↦ ?_) hH, finrank_eq_rank]
  rcases eq_or_ne w 0 with rfl | hw0
  · exact (QuadraticMap.map_zero Q).le
  · exact (hW w hw hw0).le

end QuadraticForm
