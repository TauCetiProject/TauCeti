/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TateGauge.Away
public import TauCeti.RingTheory.Huber.TateGauge.Spectral.Seminorm

import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.Localization

/-!
# Spectral gauges on the localisation of a perfect ring

Let `R` be a commutative ring, `ϖ ∈ R` and `A = R[1/ϖ]`, and let `q > 1` be such that the `q`-th
power map of `R` is bijective, for instance `q = p` for a perfect ring `R` of characteristic `p`.
This file shows that for every `θ ∈ (0, 1)` there is a power-multiplicative ring seminorm on `A`
which is a gauge relative to `R` with constant `θ` (`TauCeti.Huber.IsAwayGauge`): it scales by `θ`
under multiplication by `ϖ`, and

```text
{f < 1} ⊆ image of R ⊆ {f ≤ 1}.
```

It is the spectral seminorm of `A` for the topology in which the `ϖ ^ n R` are the neighbourhoods
of `0`, with pseudouniformiser `ϖ` and radius `θ`. A topologically nilpotent `x` has a power
`x ^ (q ^ n)` in the image of `R`, so it lies there itself. The ring `R` need not be `ϖ`-adically
separated, and `ϖ` may be a zero divisor.

## Main results

* `TauCeti.Huber.exists_isAwayGauge`: a power-multiplicative ring seminorm which is a gauge exists
  if some `q`-th power map of `R` with `q > 1` is bijective.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Chapter 5, where the power-multiplicative norm of a perfect Banach algebra defines the Gauss norms
  on Witt vectors.
-/

public section

namespace TauCeti.Huber

open Topology

/-- **Gauges exist over perfect rings.** If the `q`-th power map of `R` is bijective for some
`q > 1`, then for every `ϖ ∈ R` and `θ ∈ (0, 1)` some power-multiplicative ring seminorm on
`R[1/ϖ]` is a gauge relative to `R` with constant `θ`. -/
theorem exists_isAwayGauge {R : Type*} [CommRing R] (ϖ : R) (A : Type*) [CommRing A] [Algebra R A]
    [IsLocalization.Away ϖ A] {q : ℕ} (hq : 1 < q) (hR : Function.Bijective fun a : R ↦ a ^ q)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    ∃ f : RingSeminorm A, IsPowMul f ∧ IsAwayGauge f θ ϖ := by
  let _ := awayTopology ϖ A
  have : IsTopologicalRing A := isTopologicalRing_awayTopology (π := ϖ)
  let d : TateNormDatum A := awayTateNormDatum (hasBasis_nhds_zero_awayTopology (π := ϖ)) hθ.1 hθ.2
  refine ⟨spectralSeminorm d, isPowMul_spectralSeminorm d,
    fun x ↦ ?_, fun a ↦ ?_, fun x hx ↦ ?_⟩
  · simpa [d] using spectralSeminorm_pseudoUniformizer_mul d x
  · exact (spectralSeminorm_le_tateNorm d _).trans
      ((tateNorm_le_one_iff_awayTateNormDatum _ hθ.1 hθ.2).2 ⟨a, rfl⟩)
  · -- some `x ^ (q ^ n)` lies in the image of `R`, which is open and, being perfect, closed under
    -- `q ^ n`-th roots
    rw [spectralSeminorm_lt_one_iff] at hx
    have hrange (y : A) : y ∈ (Algebra.ofId R A).range ↔ y ∈ d.ringOfDefinition := by
      rw [AlgHom.mem_range]
      simp [d, Algebra.ofId_apply]
    obtain ⟨n, hn⟩ : ∃ n, x ^ q ^ n ∈ (Algebra.ofId R A).range :=
      ((hx.comp (tendsto_pow_atTop_atTop_of_one_lt hq)).eventually
        (d.isOpen_ringOfDefinition.mem_nhds (zero_mem _))).exists.imp fun n ↦ (hrange _).2
    have : PerfectRing R q := ⟨hR⟩
    have : PerfectRing A q := IsLocalization.perfectRing q (.powers ϖ) A
    simpa [d] using (hrange x).1 (PerfectRing.mem_of_pow_mem (Algebra.ofId R A).range n hn)

end TauCeti.Huber
