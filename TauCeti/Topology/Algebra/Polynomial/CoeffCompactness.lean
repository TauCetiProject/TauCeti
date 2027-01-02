/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Compactness of polynomials of bounded degree up to scaling

A sequence of nonzero polynomials over a proper real normed ring of degree at most `M`
has, after multiplication by positive real numbers, a subsequence whose coefficients converge to
those of a nonzero polynomial of degree at most `M`. This is the one-variable form of
`MvPolynomial.exists_pos_smul_subseq_tendsto_coeff`, and the proof follows the one given there: the
normalized coefficient vectors lie on a compact unit sphere.

## Main results

* `TauCeti.exists_pos_smul_subseq_tendsto_coeff`: the compactness statement.
-/

public section

open Filter
open scoped Topology

open Polynomial

namespace TauCeti

/-- **Polynomials of bounded degree are sequentially compact up to positive scaling.** If the
polynomials `q k` are nonzero and of degree at most `M`, then for some positive numbers
`c k` and a subsequence `φ`, the coefficients of `c (φ k) • q (φ k)` converge to those of a nonzero
polynomial of degree at most `M`. -/
theorem exists_pos_smul_subseq_tendsto_coeff {𝕜 : Type*} [NormedRing 𝕜]
    [NormedSpace ℝ 𝕜] [ProperSpace 𝕜] {M : ℕ}
    {q : ℕ → 𝕜[X]} (hq : ∀ k, q k ≠ 0) (hdeg : ∀ k, (q k).natDegree ≤ M) :
    ∃ p : 𝕜[X], p ≠ 0 ∧ p.natDegree ≤ M ∧ ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ j, Tendsto (fun k ↦ c (φ k) • (q (φ k)).coeff j) atTop (𝓝 (p.coeff j)) := by
  classical
  let v (k : ℕ) := toFn (M + 1) (q k)
  have hv (k : ℕ) : v k ≠ 0 := by
    intro h
    apply hq k
    rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le (hdeg k))]
    exact (congrArg (ofFn (M + 1)) h).trans (ofFn_zero _)
  -- The normalized coefficient vectors lie on the unit sphere, which is compact.
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin (M + 1) → 𝕜) 1).tendsto_subseq
    (x := fun k ↦ ‖v k‖⁻¹ • v k) fun k ↦ by simp [norm_smul, hv k]
  let p := ofFn (M + 1) a
  have hpd : p.natDegree ≤ M := Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) a)
  refine ⟨p, fun h ↦ ?_, hpd, fun k ↦ ‖v k‖⁻¹, fun k ↦ inv_pos.2 (norm_pos_iff.2 (hv k)), φ, hφ,
    fun j ↦ ?_⟩
  · have ha0 : a = 0 := injective_ofFn _ (h.trans (ofFn_zero _).symm)
    simp [ha0] at ha
  · rcases Nat.lt_or_ge M j with hj | hj
    · have h0 (k : ℕ) : (q (φ k)).coeff j = 0 :=
        coeff_eq_zero_of_natDegree_lt ((hdeg _).trans_lt hj)
      simp [h0, coeff_eq_zero_of_natDegree_lt (hpd.trans_lt hj)]
    · rw [show p.coeff j = _ from ofFn_coeff_eq_val_of_lt a (Nat.lt_succ_of_le hj)]
      exact tendsto_pi_nhds.1 hlim ⟨j, Nat.lt_succ_of_le hj⟩

end TauCeti
