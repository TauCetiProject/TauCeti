/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.TateGauge.Away
public import TauCeti.RingTheory.Huber.TateGauge.Spectral.Seminorm

import TauCeti.RingTheory.Perfect.Localization

/-!
# Spectral gauges on the localisation of a perfect ring

Let `R` be a commutative ring, `ϖ ∈ R` and `A = R[1/ϖ]`. A *gauge* on `A` relative to `R` with
constant `θ` is a function `f : A → ℝ` which multiplication by `ϖ` scales by `θ` and which cuts out
`R` up to the boundary:

```text
{f < 1} ⊆ image of R ⊆ {f ≤ 1}.
```

If `(A, A⁺)` is a perfectoid Tate pair of characteristic `p`, the power-multiplicative norm of `A`
which gives the pseudouniformiser `ϖ` norm `θ` is such a gauge relative to `R = A⁺`.

In general, let `q > 1` be such that the `q`-th power map of `R` is bijective, for instance `q = p`
for a perfect ring `R` of characteristic `p`. Then for every `ϖ ∈ R` and `θ ∈ (0, 1)` there is a
power-multiplicative ring seminorm on `A` which is a gauge: the spectral seminorm of `A` for the
topology in which the `ϖ ^ n R` are the neighbourhoods of `0`. A topologically nilpotent `x` has a
power `x ^ (q ^ n)` in the image of `R`, so it lies there itself. The ring `R` need not be
`ϖ`-adically separated, and `ϖ` may be a zero divisor.

## Main definitions

* `TauCeti.Huber.IsAwayGauge`: the predicate that `f` is a gauge relative to `R` with constant `θ`.

## Main results

* `TauCeti.Huber.exists_isAwayGauge`: a power-multiplicative ring seminorm which is a gauge exists
  if some `q`-th power map of `R` with `q > 1` is bijective.
* `TauCeti.Huber.IsAwayGauge.exists_sq_mul_eq_pow_mul`: if `f a ≤ θ ^ n` for `a ∈ R`, then `ϖ ^ n`
  divides `ϖ ^ 2 a` in `R`, for a reduced ring `R`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Chapter 5, where the power-multiplicative norm of a perfect Banach algebra defines the Gauss norms
  on Witt vectors.
-/

public section

namespace TauCeti.Huber

open Topology

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- A **gauge** on `A = R[1/ϖ]` relative to `R`, with constant `θ`: multiplication by `ϖ` scales `f`
by `θ`, and the image of `R` lies between `{f < 1}` and `{f ≤ 1}`. -/
structure IsAwayGauge (f : A → ℝ) (θ : ℝ) (ϖ : R) : Prop where
  /-- Multiplication by `ϖ` scales the gauge by `θ`. -/
  map_mul : ∀ x, f (algebraMap R A ϖ * x) = θ * f x
  /-- The gauge is at most `1` on the image of `R`. -/
  map_algebraMap_le_one : ∀ a, f (algebraMap R A a) ≤ 1
  /-- The image of `R` contains the open unit ball of the gauge. -/
  mem_range_of_lt_one : ∀ x, f x < 1 → x ∈ (algebraMap R A).range

namespace IsAwayGauge

variable {f : A → ℝ} {θ : ℝ} {ϖ : R}

/-- Multiplication by `ϖ ^ n` scales the gauge by `θ ^ n`. -/
theorem map_pow_mul (h : IsAwayGauge f θ ϖ) (n : ℕ) (x : A) :
    f (algebraMap R A ϖ ^ n * x) = θ ^ n * f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, h.map_mul, ih, pow_succ', mul_assoc]

/-- **Small elements are almost divisible**: if `R` is reduced and `f a ≤ θ ^ n` for `a ∈ R`, then
`ϖ ^ n` divides `ϖ ^ 2 a` in `R`. One factor `ϖ` moves `ϖ ^ (-n) a` into the open unit ball, and
the other kills the `ϖ`-power torsion of `R`. -/
theorem exists_sq_mul_eq_pow_mul [IsReduced R] [IsLocalization.Away ϖ A]
    (h : IsAwayGauge f θ ϖ) (hθ : θ ∈ Set.Ioo 0 1) {a : R} {n : ℕ}
    (ha : f (algebraMap R A a) ≤ θ ^ n) : ∃ b, ϖ ^ 2 * a = ϖ ^ n * b := by
  have hu : IsUnit (algebraMap R A ϖ) := IsLocalization.Away.algebraMap_isUnit ϖ
  obtain ⟨y, hy⟩ := (hu.pow n).dvd (a := algebraMap R A a)
  rw [hy, h.map_pow_mul, mul_le_iff_le_one_right (pow_pos hθ.1 n)] at ha
  obtain ⟨b, hb⟩ := h.mem_range_of_lt_one (algebraMap R A ϖ * y) <| by
    rw [h.map_mul]
    exact (mul_le_of_le_one_right hθ.1.le ha).trans_lt hθ.2
  have hab : algebraMap R A (ϖ * a) = algebraMap R A (ϖ ^ n * b) := by
    rw [_root_.map_mul, _root_.map_mul, hy, map_pow, hb]
    ring
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers ϖ) A).1 hab
  have hz : ϖ * (ϖ * a - ϖ ^ n * b) = 0 := by
    refine IsReduced.eq_zero _ ⟨k + 1, ?_⟩
    have hk' : ϖ ^ k * (ϖ * a - ϖ ^ n * b) = 0 := by rw [mul_sub, sub_eq_zero]; exact hk
    rw [mul_pow, pow_succ (ϖ * a - ϖ ^ n * b)]
    linear_combination ϖ * (ϖ * a - ϖ ^ n * b) ^ k * hk'
  exact ⟨ϖ * b, by linear_combination hz⟩

end IsAwayGauge

/-- **Gauges exist over perfect rings.** If the `q`-th power map of `R` is bijective for some
`q > 1`, then for every `ϖ ∈ R` and `θ ∈ (0, 1)` some power-multiplicative ring seminorm on
`R[1/ϖ]` is a gauge relative to `R` with constant `θ`. -/
theorem exists_isAwayGauge (ϖ : R) (A : Type*) [CommRing A] [Algebra R A]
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
  · -- some `x ^ (q ^ n)` lies in the open image of `R`, and `R` has unique `q ^ n`-th roots
    rw [spectralSeminorm_lt_one_iff] at hx
    have hd : d.ringOfDefinition = (algebraMap R A).range := by simp [d]
    obtain ⟨n, a, ha⟩ : ∃ n, x ^ q ^ n ∈ (algebraMap R A).range :=
      ((hx.comp (tendsto_pow_atTop_atTop_of_one_lt hq)).eventually
        ((hd ▸ d.isOpen_ringOfDefinition).mem_nhds (zero_mem _))).exists
    obtain ⟨b, hb⟩ := hR.surjective.iterate n a
    refine ⟨b, (IsLocalization.injective_pow (.powers ϖ) A hR.injective).iterate n ?_⟩
    rw [pow_iterate] at hb ⊢
    dsimp only at hb ⊢
    rw [← ha, ← hb, map_pow]

end TauCeti.Huber
