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

The condition holds if the image of `R` is integrally closed in `A`. It also holds if the image of
`R` is closed under `q`-th roots for some `q > 1`, for instance if the `q`-th power map is
surjective on `R` and injective on `A`; so it holds for a perfect ring `R` of characteristic `p`.

## Main results

* `TauCeti.Huber.exists_isAwayGauge_iff`: the criterion for the existence of a power-multiplicative
  ring seminorm which is a gauge.
* `TauCeti.Huber.mem_range_of_pow_eq_algebraMap_mul_of_root_closed`: the criterion holds if the
  image of `R` is closed under `q`-th roots, for some `q > 1`;
  `TauCeti.Huber.mem_range_of_pow_eq_algebraMap_mul`: hence it holds if the `q`-th power map is
  surjective on `R` and injective on `R[1/ϖ]`.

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

variable {ϖ A}

/-- If the image of `R` in `R[1/ϖ]` is closed under `q`-th roots, for some `q > 1`, then it contains
every element with a positive power in the image of `ϖ R`. This is the condition of
`exists_isAwayGauge_iff`. -/
theorem mem_range_of_pow_eq_algebraMap_mul_of_root_closed {q : ℕ} (hq : 1 < q)
    (hA : ∀ y : A, y ^ q ∈ (algebraMap R A).range → y ∈ (algebraMap R A).range)
    (x : A) (n : ℕ) (a : R) (hx : x ^ (n + 1) = algebraMap R A (ϖ * a)) :
    x ∈ (algebraMap R A).range := by
  have hroot (k : ℕ) {y : A} (hy : y ^ q ^ k ∈ (algebraMap R A).range) :
      y ∈ (algebraMap R A).range := by
    induction k with
    | zero => simpa using hy
    | succ k ih => exact ih (hA _ (by rwa [← pow_mul, ← pow_succ]))
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj ϖ x
  -- write `q ^ k = (n + 1) i + j` with `j ≤ n` and `m j ≤ i`; then `x ^ ((n + 1) i)` is a multiple
  -- of `ϖ ^ (m j)`, which clears the denominator of `x ^ j`
  set k := m * n * (n + 1)
  have hi : m * (q ^ k % (n + 1)) ≤ q ^ k / (n + 1) :=
    (Nat.mul_le_mul_left m (Nat.lt_succ_iff.1 (Nat.mod_lt _ n.succ_pos))).trans
      ((Nat.le_div_iff_mul_le n.succ_pos).2 (Nat.lt_pow_self hq).le)
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hi
  refine hroot k ⟨ϖ ^ l * a ^ (q ^ k / (n + 1)) * b ^ (q ^ k % (n + 1)), ?_⟩
  calc _ = algebraMap R A (ϖ * a) ^ (q ^ k / (n + 1)) * x ^ (q ^ k % (n + 1)) := by
        simp only [map_mul, map_pow, ← hb]
        rw [mul_pow (algebraMap R A ϖ), hl]
        ring
    _ = x ^ q ^ k := by rw [← hx, ← pow_mul, ← pow_add, Nat.div_add_mod]

/-- If the `q`-th power map is surjective on `R` and injective on `R[1/ϖ]`, for some `q > 1`, then
the image of `R` contains every element of `R[1/ϖ]` with a positive power in the image of `ϖ R`. If
the `q`-th power map is injective on `R`, then it is injective on `R[1/ϖ]` by
`IsLocalization.injective_pow`. -/
theorem mem_range_of_pow_eq_algebraMap_mul {q : ℕ} (hq : 1 < q)
    (hR : Function.Surjective fun a : R ↦ a ^ q) (hA : Function.Injective fun x : A ↦ x ^ q)
    (x : A) (n : ℕ) (a : R) (hx : x ^ (n + 1) = algebraMap R A (ϖ * a)) :
    x ∈ (algebraMap R A).range := by
  refine mem_range_of_pow_eq_algebraMap_mul_of_root_closed hq (fun y ⟨b, hb⟩ ↦ ?_) x n a hx
  obtain ⟨c, rfl⟩ := hR b
  exact ⟨c, hA (by simpa using hb)⟩

end TauCeti.Huber
