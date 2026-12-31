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
there is a power-multiplicative ring seminorm on `A` which is a gauge relative to `R` with constant
`θ` (`TauCeti.Huber.IsAwayGauge`), that is, which scales by `θ` under multiplication by `ϖ` and
satisfies

```text
{f < 1} ⊆ image of R ⊆ {f ≤ 1},
```

if and only if every `x ∈ A` with a positive power in the image of `ϖ R` lies in the image of `R`.
The seminorm is the spectral seminorm of `A` for the topology in which the `ϖ ^ n R` are the
neighbourhoods of `0`, with pseudouniformiser `ϖ` and radius `θ`. The ring `R` need not be
`ϖ`-adically separated, and `ϖ` may be a zero divisor.

The condition holds if the image of `R` is integrally closed in `A`. It also holds if the `q`-th
power map is surjective on `R` and injective on `A` for some `q > 1`
(`IsLocalization.Away.mem_range_of_pow_eq_algebraMap_mul`); so it holds for a perfect ring `R` of
characteristic `p`.

## Main results

* `TauCeti.Huber.exists_isAwayGauge_iff`: the criterion for the existence of a power-multiplicative
  ring seminorm which is a gauge.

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
is a gauge relative to `R` with constant `θ` if and only if the image of `R` contains every element
with a positive power in the image of `ϖ R`. -/
theorem exists_isAwayGauge_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    (∃ f : RingSeminorm A, IsPowMul f ∧ IsAwayGauge f θ ϖ) ↔
      ∀ (x : A) (n : ℕ) (a : R), x ^ (n + 1) = algebraMap R A (ϖ * a) →
        x ∈ (algebraMap R A).range := by
  constructor
  · rintro ⟨f, hpow, hf⟩ x n a hx
    refine hf.mem_range_of_lt_one x
      ((pow_lt_one_iff_of_nonneg (apply_nonneg f x) n.succ_ne_zero).1 ?_)
    rw [← hpow x n.succ_pos, hx, map_mul, hf.map_algebraMap_mul]
    exact (mul_le_of_le_one_right hθ.1.le (hf.map_algebraMap_le_one a)).trans_lt hθ.2
  · intro h
    let _ := awayTopology ϖ A
    have : IsTopologicalRing A := isTopologicalRing_awayTopology (π := ϖ)
    have hb := hasBasis_nhds_zero_awayTopology (π := ϖ) (A := A)
    let d : TateNormDatum A := awayTateNormDatum hb hθ.1 hθ.2
    refine ⟨spectralSeminorm d, isPowMul_spectralSeminorm d,
      fun x ↦ ?_, fun a ↦ ?_, fun x hx ↦ ?_⟩
    · simpa [d] using spectralSeminorm_pseudoUniformizer_mul d x
    · exact (spectralSeminorm_le_tateNorm d _).trans
        ((tateNorm_le_one_iff_awayTateNormDatum _ hθ.1 hθ.2).2 ⟨a, rfl⟩)
    · -- the powers of `x` tend to `0`, so one of them lies in the neighbourhood `ϖ R`
      obtain ⟨n, hn⟩ := (((tendsto_add_atTop_iff_nat 1).2 ((spectralSeminorm_lt_one_iff d).1 hx)
        ).eventually (hb.mem_of_mem (i := 1) trivial)).exists
      obtain ⟨a, ha⟩ := mem_awayNhd.1 hn
      exact h x n a (by rw [← ha, pow_one])

end TauCeti.Huber
