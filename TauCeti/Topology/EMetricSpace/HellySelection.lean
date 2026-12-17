/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.Order.Monotone.Helly

/-!
# Helly's selection theorem for functions of bounded variation

Let `I` be a subset of a linear order `α`, for instance any subset of `ℝ`, and let `x₀ ∈ I`.
A sequence of real functions `f n` with a common bound `|f n x₀| ≤ M` at `x₀` and a common bound
`eVariationOn (f n) I ≤ V` on their variations over `I` has a subsequence that converges at every
point of `I` to a function `g` with `eVariationOn g I ≤ V`
(`TauCeti.exists_subseq_tendsto_of_eVariationOn_le`).

By the Jordan decomposition, `f n = p n - (p n - f n)` with `p n x` the signed variation of `f n`
on `I` from `x₀` to `x` (`variationOnFromTo`); both `p n` and `p n - f n` are monotone on `I` and
bounded there uniformly in `n`, by `V` and by `M + 2V`. Helly's selection theorem for monotone
functions (`TauCeti.exists_strictMono_forall_tendsto_of_monotoneOn`), applied twice, gives a
subsequence along which both converge on `I`. The variation bound for the limit is the lower
semicontinuity of the variation under pointwise convergence
(`TauCeti.eVariationOn_le_liminf_of_eventually_le`).

## Main results

* `TauCeti.exists_subseq_tendsto_of_eVariationOn_le`: Helly's selection theorem.

## References

* G. Leoni, *A First Course in Sobolev Spaces*, 2nd ed., Graduate Studies in Mathematics 181,
  American Mathematical Society, 2017, Theorem 2.44, p. 49, and Proposition 2.47, p. 51.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {α : Type*} [LinearOrder α]

/-- **Helly's selection theorem.** On a subset `I` of a linear order (for instance any subset of
`ℝ`) containing `x₀`, a sequence of real functions with a
common bound `|f n x₀| ≤ M` and a common bound `V` on their variations over `I` has a subsequence
that converges at every point of `I` to a function `g` whose variation over `I` is at most `V`. -/
theorem exists_subseq_tendsto_of_eVariationOn_le {I : Set α} {x₀ : α} (hx₀ : x₀ ∈ I)
    {f : ℕ → α → ℝ} {M : ℝ} {V : ℝ≥0} (hM : ∀ n, |f n x₀| ≤ M)
    (hV : ∀ n, eVariationOn (f n) I ≤ V) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : α → ℝ,
      (∀ x ∈ I, Tendsto (fun n ↦ f (φ n) x) atTop (𝓝 (g x))) ∧ eVariationOn g I ≤ V := by
  have hbv (n : ℕ) : LocallyBoundedVariationOn (f n) I :=
    BoundedVariationOn.locallyBoundedVariationOn (ne_top_of_le_ne_top ENNReal.coe_ne_top (hV n))
  -- The signed variations `p n` from `x₀` are bounded by `V`, and `|f n| ≤ M + V` on `I`.
  have hp (n : ℕ) (x : α) : |variationOnFromTo (f n) I x₀ x| ≤ V :=
    (variationOnFromTo.abs_le_eVariationOn
      (ne_top_of_le_ne_top ENNReal.coe_ne_top (hV n))).trans
      (ENNReal.toReal_le_coe_of_le_coe (hV n))
  have hf (n : ℕ) (x : α) (hx : x ∈ I) : |f n x| ≤ M + V := by
    have h : dist (f n x) (f n x₀) ≤ V := by
      rw [dist_edist]
      exact ENNReal.toReal_le_coe_of_le_coe ((eVariationOn.edist_le _ hx hx₀).trans (hV n))
    rw [Real.dist_eq] at h
    linarith [abs_sub_abs_le_abs_sub (f n x) (f n x₀), hM n]
  obtain ⟨φ₁, hφ₁, P, hP⟩ := exists_strictMono_forall_tendsto_of_monotoneOn
    (fun n ↦ variationOnFromTo.monotoneOn (hbv n) hx₀) fun n x _ ↦ hp n x
  obtain ⟨φ₂, hφ₂, Q, hQ⟩ := exists_strictMono_forall_tendsto_of_monotoneOn
    (g := fun n ↦ variationOnFromTo (f (φ₁ n)) I x₀ - f (φ₁ n)) (C := V + (M + V))
    (fun n ↦ variationOnFromTo.sub_self_monotoneOn (hbv _) hx₀) fun n x hx ↦
      (abs_sub _ _).trans (add_le_add (hp _ x) (hf _ x hx))
  have hlim (x : α) (hx : x ∈ I) :
      Tendsto (fun n ↦ f ((φ₁ ∘ φ₂) n) x) atTop (𝓝 ((P - Q) x)) :=
    (((hP x hx).comp hφ₂.tendsto_atTop).sub (hQ x hx)).congr fun n ↦ by
      simp only [Function.comp_apply, Pi.sub_apply, sub_sub_cancel]
  refine ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, P - Q, hlim, ?_⟩
  simpa only [liminf_const] using
    eVariationOn_le_liminf_of_eventually_le (u := fun _ ↦ (V : ℝ≥0∞))
      (Eventually.of_forall fun n ↦ hV _) hlim

end TauCeti
