/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Consistency of M- and Z-estimators

Two classical criteria for the consistency of estimators defined by maximizing a random
criterion or by solving a random estimating equation, on measure spaces `(Ω n, μ n)` that may
vary with the index.

* **Approximate maximizers.** If the random criteria `Mₙ` converge to a deterministic criterion
  `M` uniformly in outer probability, `sup_θ |Mₙ(θ) - M(θ)| → 0`, the maximum of `M` at `θ₀` is
  well separated (for every `ε > 0` there is `η > 0` with `M(θ) ≤ M(θ₀) - η` whenever
  `d(θ, θ₀) ≥ ε`), and `Mₙ(θ̂ₙ) ≥ Mₙ(θ₀) - Rₙ` with `Rₙ → 0` in probability, then `θ̂ₙ → θ₀` in
  probability.
* **Monotone estimating functions.** If the random functions `Ψₙ : ℝ → ℝ` are nondecreasing,
  `Ψₙ(θ) → Ψ(θ)` in probability for every `θ`, `Ψ(θ₀ - ε) < 0 < Ψ(θ₀ + ε)` for every `ε > 0`, and
  `Ψₙ(θ̂ₙ) → 0` in probability, then `θ̂ₙ → θ₀` in probability.

No measurability of the criteria, the estimating functions or the estimators is assumed, and the
measures need not be finite: `TauCeti.TendstoInProbability` measures every event by the outer
measure. The structural hypotheses (boundedness of `|Mₙ - M|`, near-maximality, monotonicity)
are asked only almost everywhere, eventually along the filter.

## Main results

* `TauCeti.tendstoInProbability_of_isWellSeparated`: consistency of approximate maximizers of
  uniformly convergent random criteria with a well-separated maximum.
* `TauCeti.tendstoInProbability_of_monotone`: consistency of near zeros of nondecreasing random
  estimating functions.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, Theorem 5.7,
  p. 45, and Lemma 5.10, p. 47.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace TauCeti

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]

/-- **Consistency of approximate maximizers** (van der Vaart, Theorem 5.7). Let the random
criteria `Mn i ω` converge to `M` uniformly in probability, `sup_θ |Mn i ω θ - M θ| → 0` with
`|Mn i ω · - M ·|` bounded above eventually and almost everywhere, let the maximum of `M` at `θ₀`
be well separated, and let `θhat i ω` maximize `Mn i ω` up to `R i ω`, eventually and almost
everywhere, with `R → 0` in probability. Then `θhat → θ₀` in probability. -/
theorem tendstoInProbability_of_isWellSeparated {Θ : Type*} [Dist Θ] (μ : ∀ i, Measure (Ω i))
    (Mn : ∀ i, Ω i → Θ → ℝ) (M : Θ → ℝ) (θ₀ : Θ)
    (hunif : TendstoInProbability μ (fun i ω ↦ ⨆ θ, |Mn i ω θ - M θ|) l 0)
    (hbdd : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, BddAbove (range fun θ ↦ |Mn i ω θ - M θ|))
    (hsep : ∀ ε > 0, ∃ η > 0, ∀ θ, ε ≤ dist θ θ₀ → M θ ≤ M θ₀ - η)
    (θhat : ∀ i, Ω i → Θ) (R : ∀ i, Ω i → ℝ) (hR : TendstoInProbability μ R l 0)
    (hmax : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, Mn i ω θ₀ ≤ Mn i ω (θhat i ω) + R i ω) :
    TendstoInProbability μ θhat l θ₀ := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  obtain ⟨η, hη, hsepη⟩ := hsep ε hε
  have hlim := (tendstoInProbability_iff_dist.1 hunif (η / 3) (by positivity)).add
    (tendstoInProbability_iff_dist.1 hR (η / 3) (by positivity))
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hbdd, hmax] with i hbi hmi
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hbi, hmi] with ω hb hm hω
  simp only [mem_ofPred_eq, mem_union, Real.dist_eq, sub_zero] at hω ⊢
  -- on this event `η ≤ 2 sup_θ |Mn - M| + R`, so one of the two terms is at least `η / 3`
  have h₁ := abs_le.1 (le_ciSup hb (θhat i ω))
  have h₂ := abs_le.1 (le_ciSup hb θ₀)
  have h₃ := hsepη _ hω
  by_contra! h
  linarith [abs_lt.1 h.1, abs_lt.1 h.2]

/-- **Consistency of near zeros of monotone estimating functions** (van der Vaart, Lemma 5.10).
Let the random functions `Ψn i ω : ℝ → ℝ` be nondecreasing, eventually and almost everywhere,
with `Ψn i · θ → Ψ θ` in probability for every `θ`, let `Ψ (θ₀ - ε) < 0 < Ψ (θ₀ + ε)` for every
`ε > 0`, and let `Ψn i ω (θhat i ω) → 0` in probability. Then `θhat → θ₀` in probability. -/
theorem tendstoInProbability_of_monotone (μ : ∀ i, Measure (Ω i)) (Ψn : ∀ i, Ω i → ℝ → ℝ)
    (Ψ : ℝ → ℝ) (θ₀ : ℝ)
    (hmono : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, Monotone (Ψn i ω))
    (hconv : ∀ θ, TendstoInProbability μ (fun i ω ↦ Ψn i ω θ) l (Ψ θ))
    (hsign : ∀ ε > 0, Ψ (θ₀ - ε) < 0 ∧ 0 < Ψ (θ₀ + ε)) (θhat : ∀ i, Ω i → ℝ)
    (hzero : TendstoInProbability μ (fun i ω ↦ Ψn i ω (θhat i ω)) l 0) :
    TendstoInProbability μ θhat l θ₀ := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  obtain ⟨hlo, hhi⟩ := hsign ε hε
  -- `c` is half the smaller of the two distances of `Ψ (θ₀ ∓ ε)` from `0`
  set c := min (-Ψ (θ₀ - ε)) (Ψ (θ₀ + ε)) / 2 with hc
  have hc0 : 0 < c := half_pos (lt_min (neg_pos.2 hlo) hhi)
  have hlim := ((tendstoInProbability_iff_dist.1 (hconv (θ₀ - ε)) c hc0).add
    (tendstoInProbability_iff_dist.1 (hconv (θ₀ + ε)) c hc0)).add
    (tendstoInProbability_iff_dist.1 hzero c hc0)
  rw [add_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hmono] with i hmi
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans
    (add_le_add_left (measure_union_le _ _) _))
  filter_upwards [hmi] with ω hm hω
  simp only [mem_ofPred_eq, mem_union, Real.dist_eq, sub_zero] at hω ⊢
  have hc₁ : c ≤ -Ψ (θ₀ - ε) / 2 := by rw [hc]; gcongr; exact min_le_left _ _
  have hc₂ : c ≤ Ψ (θ₀ + ε) / 2 := by rw [hc]; gcongr; exact min_le_right _ _
  by_contra! h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  rcases le_abs'.1 hω with hle | hge
  · -- `θhat ≤ θ₀ - ε`, so `Ψn (θhat) ≤ Ψn (θ₀ - ε) < Ψ (θ₀ - ε) + c ≤ -c`
    have := hm (show θhat i ω ≤ θ₀ - ε by linarith)
    linarith [abs_lt.1 h₁, abs_lt.1 h₃]
  · -- `θhat ≥ θ₀ + ε`, so `Ψn (θhat) ≥ Ψn (θ₀ + ε) > Ψ (θ₀ + ε) - c ≥ c`
    have := hm (show θ₀ + ε ≤ θhat i ω by linarith)
    linarith [abs_lt.1 h₂, abs_lt.1 h₃]

end TauCeti
