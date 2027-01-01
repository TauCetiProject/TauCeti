/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TateGauge.Away
public import TauCeti.RingTheory.Huber.TateGauge.Spectral.Seminorm

/-!
# Spectral gauges on a localisation

Let `R` be a commutative ring, `ϖ ∈ R` and `A = R[1/ϖ]`, and let `θ ∈ (0, 1)`. This file shows that
there is a power-multiplicative ring seminorm `f` on `A` which is a gauge relative to `R` with
constant `θ` (`TauCeti.Huber.IsAwayGauge`): it scales by `θ` under multiplication by `ϖ`, it is at
most `1` on the image of `R`, and all large powers of every `x` with `f x < 1` lie in the image of
`R`. It is the spectral seminorm of `A` for the topology in which the `ϖ ^ n R` are the
neighbourhoods of `0`, with pseudouniformiser `ϖ` and radius `θ`. There is no hypothesis on `R` or
`ϖ`: the ring `R` need not be `ϖ`-adically separated, and `ϖ` may be a zero divisor.

## Main results

* `TauCeti.Huber.exists_isAwayGauge`: the existence of a power-multiplicative ring seminorm which is
  a gauge.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Chapter 5, where the power-multiplicative norm of a perfect Banach algebra defines the Gauss norms
  on Witt vectors.
-/

public section

namespace TauCeti.Huber

open Filter Topology

variable {R : Type*} [CommRing R] (ϖ : R) (A : Type*) [CommRing A] [Algebra R A]
  [IsLocalization.Away ϖ A]

/-- **Existence of gauges.** For `θ ∈ (0, 1)`, some power-multiplicative ring seminorm on `R[1/ϖ]`
is a gauge relative to `R` with constant `θ`. -/
theorem exists_isAwayGauge {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    ∃ f : RingSeminorm A, IsPowMul f ∧ IsAwayGauge f θ ϖ := by
  let _ := awayTopology ϖ A
  have : IsTopologicalRing A := isTopologicalRing_awayTopology (π := ϖ)
  have hb := hasBasis_nhds_zero_awayTopology (π := ϖ) (A := A)
  let d : TateNormDatum A := awayTateNormDatum hb hθ.1 hθ.2
  refine ⟨spectralSeminorm d, isPowMul_spectralSeminorm d, fun x ↦ ?_, fun a ↦ ?_, fun x hx ↦ ?_⟩
  · simpa [d] using spectralSeminorm_pseudoUniformizer_mul d x
  · exact (spectralSeminorm_le_tateNorm d _).trans
      ((tateNorm_le_one_iff_awayTateNormDatum _ hθ.1 hθ.2).2 ⟨a, rfl⟩)
  · -- the powers of `x` tend to `0`, so all large ones lie in the neighbourhood `ϖ R`
    filter_upwards [((spectralSeminorm_lt_one_iff d).1 hx).eventually
      (hb.mem_of_mem (i := 1) trivial)] with n hn
    obtain ⟨a, ha⟩ := mem_awayNhd.1 hn
    exact ⟨_, ha⟩

end TauCeti.Huber
