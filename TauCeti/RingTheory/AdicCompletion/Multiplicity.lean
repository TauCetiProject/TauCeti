/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Multiplicity
import Mathlib.Algebra.GroupWithZero.Action.Regular
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Infinite-divisibility vanishing via `p`-adic Hausdorffness and multiplicity

Over a `(p)`-adically Hausdorff commutative ring `A₀`, if `ι : A₀ →+* B` sends `p` to a unit,
every element of `B` clears denominators by a power of `ι p` into `A₀`, powers of `ι x` descend
along `ι`, and every element of `A₀` divisible by all powers of `x` is divisible by `p`, then any
element of `B` divisible by every power of `ι x` vanishes
(`RingHom.eq_zero_of_forall_pow_dvd_of_isHausdorff`).

The common input is that a nonzero element of a `(p)`-adically Hausdorff ring has finite
`p`-multiplicity (`IsHausdorff.finiteMultiplicity`), so it is a power of `p` times an element not
divisible by `p`. In the localization `B = A[1/p]` this shows that an ideal of `B` whose
contraction to `A` lies in `p A` is zero (`IsLocalization.Away.eq_bot_of_comap_le_span_singleton`):
ring maps out of `B` jointly detect the vanishing of elements of `B` as soon as each element of `A`
not divisible by `p` survives one of them.

The same factorization shows that a ring map `f` out of a `(ϖ)`-adically Hausdorff ring `A` is
injective once its kernel lies in `ϖ A` and multiplication by `f ϖ` is injective
(`RingHom.injective_of_ker_le_span_singleton`).

## Main results

* `IsHausdorff.finiteMultiplicity`: nonzero elements of a `(p)`-adically Hausdorff ring have finite
  `p`-multiplicity.
* `IsLocalization.Away.eq_bot_of_comap_le_span_singleton`: an ideal of `A[1/p]` whose contraction
  lies in `p A` is zero, for `A` `(p)`-adically Hausdorff.
* `RingHom.eq_zero_of_forall_pow_dvd_of_isHausdorff`: infinite-divisibility vanishing in `B` from
  `(p)`-adic Hausdorffness of `A₀` and finite `p`-multiplicity.
* `RingHom.injective_of_ker_le_span_singleton`: a ring map out of a `(ϖ)`-adically Hausdorff ring
  `A` is injective if its kernel lies in `ϖ A` and multiplication by `f ϖ` is injective.

## References

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/PeriodRings/CrystallineRings.lean`
  (`New.Period.BPlus.eq_zero_of_forall_pow_dvd`).
* O. Brinon, *On the injectivity of Frobenius on p-adic period rings*, Proc. Amer. Math. Soc. 150
  (2022), 75–78 (HAL hal-03138049), end of the proof of Proposition 1, for
  `RingHom.injective_of_ker_le_span_singleton`.
-/

public section

/-- In a `(p)`-adically Hausdorff ring, every nonzero element has finite `p`-multiplicity. -/
theorem IsHausdorff.finiteMultiplicity {A : Type*} [CommRing A] (p : A) {a : A}
    [IsHausdorff (Ideal.span {p}) A] (ha : a ≠ 0) : FiniteMultiplicity p a := by
  by_contra h
  exact ha (IsHausdorff.eq_zero_of_forall_pow_dvd p (FiniteMultiplicity.not_iff_forall.mp h))

/-- Over a `(p)`-adically Hausdorff ring `A₀`, if `ι p` is a unit in `B`, every element of `B`
clears denominators by a power of `ι p` into `A₀`, powers of `ι x` descend along `ι`, and every
element of `A₀` divisible by all powers of `x` is divisible by `p`, then any element of `B`
divisible by every power of `ι x` vanishes. -/
theorem RingHom.eq_zero_of_forall_pow_dvd_of_isHausdorff {A₀ B : Type*} [CommRing A₀]
    [CommSemiring B] (ι : A₀ →+* B) {p x : A₀} [IsHausdorff (Ideal.span {p}) A₀] (hp : IsUnit (ι p))
    (hclear : ∀ y : B, ∃ (n : ℕ) (b : A₀), ι p ^ n * y = ι b)
    (hsep : ∀ c : A₀, (∀ m : ℕ, x ^ m ∣ c) → p ∣ c)
    (hdesc : ∀ (m : ℕ) (c : A₀), ι x ^ m ∣ ι c → x ^ m ∣ c) {y : B}
    (hy : ∀ m : ℕ, ι x ^ m ∣ y) : y = 0 := by
  by_contra hne
  obtain ⟨n, b, hb⟩ := hclear y
  have hbne : b ≠ 0 := by
    rintro rfl; exact hne ((hp.pow n).mul_right_eq_zero.mp (by simpa using hb))
  obtain ⟨c, hc, hpc⟩ := (IsHausdorff.finiteMultiplicity p hbne).exists_eq_pow_mul_and_not_dvd
  refine hpc (hsep c fun m ↦ hdesc m c ((hp.pow (multiplicity p b)).dvd_mul_left.mp ?_))
  rw [← map_pow ι p, ← map_mul, ← hc, ← hb]
  exact (hy m).mul_left _

/-- Let `A` be `(s)`-adically Hausdorff and `B` the localization of `A` away from `s`. An ideal of
`B` whose contraction to `A` lies in `s A` is zero. -/
theorem IsLocalization.Away.eq_bot_of_comap_le_span_singleton {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] {s : A} [IsLocalization.Away s B] [IsHausdorff (Ideal.span {s}) A]
    {I : Ideal B} (hI : I.comap (algebraMap A B) ≤ Ideal.span {s}) : I = ⊥ := by
  refine (Submodule.eq_bot_iff I).mpr fun x hx ↦ ?_
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj s x
  have hu : IsUnit (algebraMap A B s) := IsLocalization.Away.algebraMap_isUnit s
  by_cases ha0 : a = 0
  · simpa [ha0, (hu.pow n).mul_left_eq_zero] using ha
  -- Write `a = s ^ m * c` with `s ∤ c`; then the image of `c` lies in `I`.
  obtain ⟨c, hc, hsc⟩ := (IsHausdorff.finiteMultiplicity s ha0).exists_eq_pow_mul_and_not_dvd
  refine absurd (Ideal.mem_span_singleton.mp (hI ?_)) hsc
  rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem I (hu.pow (multiplicity s a)), ← map_pow,
    ← map_mul, ← hc, ← ha]
  exact I.mul_mem_right _ hx

/-- A ring map `f` out of a `(ϖ)`-adically Hausdorff ring `A` is injective if its kernel lies in
`ϖ A` and multiplication by `f ϖ` is injective. -/
theorem RingHom.injective_of_ker_le_span_singleton {A B : Type*} [CommRing A] [Semiring B]
    (f : A →+* B) {ϖ : A} [IsHausdorff (Ideal.span {ϖ}) A] (hϖ : IsSMulRegular B (f ϖ))
    (hker : RingHom.ker f ≤ Ideal.span {ϖ}) : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr fun a ha ↦ ?_
  by_contra ha0
  -- Write `a = ϖ ^ m * c` with `ϖ ∤ c`; cancelling `f ϖ ^ m` puts `c` in the kernel.
  obtain ⟨c, hc, hϖc⟩ := (IsHausdorff.finiteMultiplicity ϖ ha0).exists_eq_pow_mul_and_not_dvd
  refine hϖc (Ideal.mem_span_singleton.mp (hker (RingHom.mem_ker.mpr ?_)))
  refine (hϖ.pow (multiplicity ϖ a)).right_eq_zero_of_smul ?_
  rw [smul_eq_mul, ← map_pow, ← map_mul, ← hc, ha]
