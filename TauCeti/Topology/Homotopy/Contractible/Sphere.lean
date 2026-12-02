/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Analysis.Normed.Lp.Shift
public import TauCeti.Analysis.Normed.Module.Normalize

/-!
# Contractible unit spheres

The unit sphere of a finite-dimensional real normed space is never contractible
(`TauCeti.not_contractibleSpace_sphere`). In infinite dimensions it can be. This file gives a
criterion and applies it to the sequence spaces `ℓ^p(ℕ, E)`.

**The criterion** (`TauCeti.contractibleSpace_sphere_of_continuousLinearMap`). Let `S` be a
continuous linear map of a real normed space `V` with no eigenvalue in `(-∞, 0]`, and let `e` be a
vector outside the range of `S`. Then the unit sphere of `V` is contractible. The contraction is
the concatenation of two straight-line homotopies, projected radially to the sphere:

* `x ↦ (1 - t) x + t S x` joins the identity to `x ↦ S x`. It never vanishes on the sphere: a zero
  with `t > 0` would make `-(1 - t) / t ≤ 0` an eigenvalue of `S`, and `t = 0` gives `x`.
* `x ↦ (1 - t) S x + t e` joins `x ↦ S x` to the constant `e`. It never vanishes on the sphere: a
  zero with `t > 0` would put `e` in the range of `S`, and at `t = 0` the vector `S x` is nonzero
  because `0` is not an eigenvalue.

**Sequence spaces** (`lp.contractibleSpace_sphere`). For `1 ≤ p ≤ ∞` and a nontrivial real normed
space `E`, the right shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)` of `ℓ^p(ℕ, E)` has no eigenvalue in
`(-∞, 0]` (its eigenvalue equation `0 = c x₀`, `x_n = c x_{n+1}` forces `x = 0`), and the sequence
`(v, 0, 0, …)` with `v ≠ 0` is not in its range. So the unit sphere of `ℓ^p(ℕ, E)` is contractible.
For `p = 2` and `E = ℝ` this is the unit sphere `S^∞` of separable Hilbert space, whose quotient by
the antipodal map is a model of `ℝP^∞` (`TauCeti.InfiniteRealProjectiveSpace`).

## Main results

* `TauCeti.contractibleSpace_sphere_of_continuousLinearMap`: the criterion.
* `lp.contractibleSpace_sphere`: the unit sphere of `ℓ^p(ℕ, E)` is contractible.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Example 1B.3, whose
  contraction of `S^∞` (in the CW topology) through the shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)` and
  then to `(1, 0, 0, …)` is the one used here.
-/

public section

noncomputable section

open Metric NormedSpace unitInterval
open scoped ENNReal lp

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A vanishing combination `(1 - t) • a + t • b` with `t ≠ 0` expresses `b` as a multiple of
`a`. -/
private theorem eq_neg_div_smul_of_add_eq_zero {t : ℝ} (ht : t ≠ 0) {a b : V}
    (h : (1 - t) • a + t • b = 0) : b = -((1 - t) / t) • a := by
  rw [← inv_smul_smul₀ ht b, eq_neg_of_add_eq_zero_right h]
  module

/-- **A criterion for a contractible unit sphere.** If a continuous linear map `S` of a real normed
space `V` has no eigenvalue in `(-∞, 0]`, and some vector `e` is not in the range of `S`, then the
unit sphere of `V` is contractible. -/
theorem contractibleSpace_sphere_of_continuousLinearMap (S : V →L[ℝ] V)
    (hS : ∀ c : ℝ, c ≤ 0 → ∀ x, S x = c • x → x = 0) {e : V} (he : ∀ x, S x ≠ e) :
    ContractibleSpace (sphere (0 : V) 1) := by
  have hx0 : ∀ x : sphere (0 : V) 1, (x : V) ≠ 0 := fun x ↦ ne_zero_of_mem_unit_sphere x
  have hSx : ∀ x : sphere (0 : V) 1, S x ≠ 0 := fun x h ↦
    hx0 x (hS 0 le_rfl x (by rw [h, zero_smul]))
  -- Both straight-line homotopies avoid the origin on the sphere.
  have h₁ : ∀ q : I × sphere (0 : V) 1, (1 - (q.1 : ℝ)) • (q.2 : V) + (q.1 : ℝ) • S q.2 ≠ 0 := by
    rintro ⟨t, x⟩ h
    rcases eq_or_lt_of_le (unitInterval.nonneg t) with ht | ht
    · exact hx0 x (by simpa [← ht] using h)
    have hc : -((1 - (t : ℝ)) / t) ≤ 0 :=
      neg_nonpos.2 (div_nonneg (sub_nonneg.2 (unitInterval.le_one t)) ht.le)
    exact hx0 x (hS _ hc x (eq_neg_div_smul_of_add_eq_zero ht.ne' h))
  have h₂ : ∀ q : I × sphere (0 : V) 1, (1 - (q.1 : ℝ)) • S q.2 + (q.1 : ℝ) • e ≠ 0 := by
    rintro ⟨t, x⟩ h
    rcases eq_or_lt_of_le (unitInterval.nonneg t) with ht | ht
    · exact hSx x (by simpa [← ht] using h)
    exact he (-((1 - (t : ℝ)) / t) • (x : V))
      (by rw [map_smul, eq_neg_div_smul_of_add_eq_zero ht.ne' h])
  have he0 : e ≠ 0 := fun h ↦ he 0 (by rw [map_zero, h])
  let e₁ : sphere (0 : V) 1 := ⟨normalize e, mem_sphere_zero_iff_norm.2 (norm_normalize he0)⟩
  let g := normalizeToSphere (fun x : sphere (0 : V) 1 ↦ S x) (by fun_prop) hSx
  let H₁ : (ContinuousMap.id (sphere (0 : V) 1)).Homotopy g :=
    { toContinuousMap := normalizeToSphere _ (by fun_prop) h₁
      map_zero_left x := Subtype.ext <| by
        simp [normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere x)]
      map_one_left x := Subtype.ext <| by simp [g] }
  let H₂ : g.Homotopy (ContinuousMap.const (sphere (0 : V) 1) e₁) :=
    { toContinuousMap := normalizeToSphere _ (by fun_prop) h₂
      map_zero_left x := Subtype.ext <| by simp [g]
      map_one_left x := Subtype.ext <| by simp [e₁] }
  rw [contractible_iff_id_nullhomotopic]
  exact ⟨e₁, ContinuousMap.Homotopic.trans ⟨H₁⟩ ⟨H₂⟩⟩

end TauCeti

namespace lp

/-- **The unit sphere of `ℓ^p(ℕ, E)` is contractible**, for `1 ≤ p ≤ ∞` and a nontrivial real
normed space `E`. For `p = 2` and `E = ℝ` this is the unit sphere `S^∞` of separable Hilbert
space. -/
instance contractibleSpace_sphere (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ContractibleSpace (sphere (0 : ℓ^p(ℕ, E)) 1) := by
  -- The right shift has no eigenvalue in `(-∞, 0]`, and its range, the sequences vanishing at `0`,
  -- misses `(v, 0, 0, …)` for `v ≠ 0`.
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine TauCeti.contractibleSpace_sphere_of_continuousLinearMap (rightShift ℝ E p) ?_
    (e := lp.single p 0 v) fun f hf ↦ hv ?_
  · intro c hc f hf
    rcases hc.lt_or_eq with hc | rfl
    · ext n
      induction n with
      | zero =>
        have h0 := congrArg (· 0) hf
        simp only [rightShift_apply_zero, coeFn_smul, Pi.smul_apply] at h0
        simpa [hc.ne] using h0.symm
      | succ n ih =>
        have hn := congrArg (· (n + 1)) hf
        simp only [rightShift_apply_succ, coeFn_smul, Pi.smul_apply, ih, coeFn_zero,
          Pi.zero_apply] at hn
        simpa [hc.ne] using hn.symm
    · exact rightShift_injective ℝ E p (by rw [hf, zero_smul, map_zero])
  · have h0 := congrArg (· 0) hf
    simpa using h0.symm

end lp
