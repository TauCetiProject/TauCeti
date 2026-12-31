/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Compactness of polynomials of bounded degree up to scaling

A sequence of nonzero real or complex polynomials of degree at most `M` has, after multiplication
by positive real numbers, a subsequence whose coefficients converge to those of a nonzero polynomial
of degree at most `M`. This is the one-variable form, over `ℝ` and `ℂ`, of
`MvPolynomial.exists_pos_smul_subseq_tendsto_coeff`, and the proof follows the one given there: the
normalized coefficient vectors lie on a compact unit sphere.

## Main results

* `Polynomial.exists_pos_smul_subseq_tendsto_coeff`: the compactness statement.
-/

public section

open Filter
open scoped Topology

namespace Polynomial

/-- **Polynomials of bounded degree are sequentially compact up to positive scaling.** If the real
or complex polynomials `q k` are nonzero and of degree at most `M`, then for some positive numbers
`c k` and a subsequence `φ`, the coefficients of `c (φ k) • q (φ k)` converge to those of a nonzero
polynomial of degree at most `M`. -/
theorem exists_pos_smul_subseq_tendsto_coeff {𝕜 : Type*} [RCLike 𝕜] {M : ℕ}
    {q : ℕ → 𝕜[X]} (hq : ∀ k, q k ≠ 0) (hdeg : ∀ k, (q k).natDegree ≤ M) :
    ∃ p : 𝕜[X], p ≠ 0 ∧ p.natDegree ≤ M ∧ ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ j, Tendsto (fun k ↦ c (φ k) • (q (φ k)).coeff j) atTop (𝓝 (p.coeff j)) := by
  let v (k : ℕ) : Fin (M + 1) → 𝕜 := fun j ↦ (q k).coeff j
  have hv (k : ℕ) : v k ≠ 0 := fun h ↦ hq k <|
    (ext_iff_natDegree_le (hdeg k) (by simp)).2 fun i hi ↦ by
      simpa [v] using congrFun h ⟨i, Nat.lt_succ_of_le hi⟩
  -- The normalized coefficient vectors lie on the unit sphere, which is compact.
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin (M + 1) → 𝕜) 1).tendsto_subseq
    (x := fun k ↦ ‖v k‖⁻¹ • v k) fun k ↦ by simp [norm_smul, hv k]
  let p : 𝕜[X] := ∑ i : Fin (M + 1), C (a i) * X ^ (i : ℕ)
  have hpc (i : Fin (M + 1)) : p.coeff i = a i := by
    simp [p, coeff_X_pow, Fin.val_inj]
  have hpd : p.natDegree ≤ M := natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)
  refine ⟨p, fun h ↦ ?_, hpd, fun k ↦ ‖v k‖⁻¹, fun k ↦ inv_pos.2 (norm_pos_iff.2 (hv k)), φ, hφ,
    fun j ↦ ?_⟩
  · have ha0 : a = 0 := _root_.funext fun i ↦ by rw [← hpc, h, coeff_zero, Pi.zero_apply]
    simp [ha0] at ha
  · rcases Nat.lt_or_ge M j with hj | hj
    · have h0 (k : ℕ) : (q (φ k)).coeff j = 0 :=
        coeff_eq_zero_of_natDegree_lt ((hdeg _).trans_lt hj)
      simp [h0, coeff_eq_zero_of_natDegree_lt (hpd.trans_lt hj)]
    · simpa [v, hpc ⟨j, Nat.lt_succ_of_le hj⟩, Function.comp_def] using
        tendsto_pi_nhds.1 hlim ⟨j, Nat.lt_succ_of_le hj⟩

end Polynomial
