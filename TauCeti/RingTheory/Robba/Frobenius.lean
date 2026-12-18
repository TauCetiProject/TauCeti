/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import TauCeti.RingTheory.Robba.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Topology.Algebra.GroupWithZero
import TauCeti.RingTheory.Robba.OpenDisc

/-!
# Outer radii for Frobenius lifts on the Robba ring

For a bounded Robba series the Gauss norms tend to the supremum of its coefficient norms
as the radius tends to one from below. Convergence at one inner radius controls the negative
tail uniformly, even when the series does not converge at radius one.

Consequently a lift of the parameter of the form `u = t^q + π f`, with `f` integral and
`‖π‖ < 1`, satisfies `|u|_ρ = ρ^q` and `|t^(-q) u - 1|_ρ < 1` near the boundary.
These estimates determine the change of radius for Frobenius substitution and allow negative
powers to be expanded geometrically. They apply in particular to `u = (1 + t)^(p^a) - 1`.
For `a = 1` the relative error is strictly below one exactly when `‖p‖ ρ < ρ^p`.

See K. Kedlaya, *Slope filtrations revisited*, §2.3 and Remark 3.3.6.
-/

public section

open Filter Topology

namespace TauCeti

namespace RobbaRing

open IsConvolutionRing

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

variable [NormOneClass R]

private theorem norm_coeff_sub_monomial_le {u f : RobbaRing R} {π : R} {q : ℤ}
    (h : u - monomial q 1 = π • f) (hf : f ∈ integral (robbaCoeff R)) (n : ℤ) :
    ‖((u - monomial q 1 : RobbaRing R) : ℤ → R) n‖ ≤ ‖π‖ := by
  rw [h, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (mem_integral.1 hf n))

/-- If the coefficients of `u - t^q` have norms uniformly bounded by a constant below one,
then near the outer boundary `u` has Gauss norm `ρ^q` and relative error of norm below one. -/
theorem eventually_laurentGaussNorm_eq_zpow_and_monomial_mul_sub_one_lt_one_of_norm_coeff_le
    {u : RobbaRing R} {q : ℤ} {c : ℝ}
    (hd : ∀ n, ‖((u - monomial q 1 : RobbaRing R) : ℤ → R) n‖ ≤ c) (hc : c < 1) :
    ∀ᶠ ρ in 𝓝[<] (1 : ℝ), laurentGaussNorm ρ (u : ℤ → R) = ρ ^ q ∧
      laurentGaussNorm ρ ((monomial (-q) 1 * u - 1 : RobbaRing R) : ℤ → R) < 1 := by
  let d := u - monomial q 1
  have ht := tendsto_laurentGaussNorm_nhdsLT_one d.property
    ⟨c, Set.forall_mem_range.2 hd⟩
  have hlt : laurentGaussNorm 1 (d : ℤ → R) < (1 : ℝ) ^ q := by
    rw [one_zpow]
    refine lt_of_le_of_lt (laurentGaussNorm_le fun n ↦ ?_) hc
    simpa only [one_zpow, mul_one] using hd n
  have he := ht.eventually_lt ((continuousAt_zpow₀ 1 q
    (Or.inl one_ne_zero)).continuousWithinAt (s := Set.Iio 1)) hlt
  filter_upwards [he, Ioo_mem_nhdsLT zero_lt_one, mem_robbaCoeff_iff_eventually.1 u.property]
    with ρ hsmall hρ hu
  constructor
  · have hm := laurentConvergesAt_single ρ q (1 : R)
    have hm' : laurentGaussNorm ρ (Pi.single q (1 : R)) = ρ ^ q := by
      rw [laurentGaussNorm_single hρ.1.le, norm_one, one_mul]
    simp only [d, Submodule.coe_sub, coe_monomial] at hsmall
    exact (laurentGaussNorm_eq_of_sub_lt hρ.1.le hu hm (hsmall.trans_eq hm'.symm)).trans hm'
  · exact (laurentGaussNorm_monomial_mul_sub_one_lt_one_iff hρ.1 u q).2 hsmall

/-- Near the outer boundary a lift `u = t^q + π f` with `f` integral and `‖π‖ < 1` has
Gauss norm `ρ^q` and relative error of norm strictly below one. -/
theorem eventually_laurentGaussNorm_eq_zpow_and_monomial_mul_sub_one_lt_one_of_sub_eq_smul
    {u f : RobbaRing R} {π : R} {q : ℤ}
    (h : u - monomial q 1 = π • f) (hf : f ∈ integral (robbaCoeff R)) (hπ : ‖π‖ < 1) :
    ∀ᶠ ρ in 𝓝[<] (1 : ℝ), laurentGaussNorm ρ (u : ℤ → R) = ρ ^ q ∧
      laurentGaussNorm ρ ((monomial (-q) 1 * u - 1 : RobbaRing R) : ℤ → R) < 1 :=
  eventually_laurentGaussNorm_eq_zpow_and_monomial_mul_sub_one_lt_one_of_norm_coeff_le
    (norm_coeff_sub_monomial_le h hf) hπ

variable (R)

/-- The cyclotomic substitution parameter `(1 + t)^(p^a) - 1` differs from `t^(p^a)` by
`p` times an integral Robba series. -/
theorem exists_one_add_monomial_pow_prime_pow_sub_eq_smul
    {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ∃ f ∈ integral (robbaCoeff R), (1 + monomial 1 1 : RobbaRing R) ^ p ^ a - 1 -
      monomial ((p ^ a : ℕ) : ℤ) 1 = (p : R) • f := by
  let t : integral (robbaCoeff R) := ⟨monomial 1 1, monomial_mem_integral 1 norm_one.le⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp 1 t a
  have ht (k : ℕ) : (t : RobbaRing R) ^ k = monomial k 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih]; simp [t]
  have he := congrArg (Subring.subtype (integral (robbaCoeff R))) hr
  simp only [map_pow, map_add, map_mul, map_one, map_natCast, Subring.subtype_apply,
    one_pow, mul_one] at he
  rw [ht] at he
  refine ⟨↑(t * r), (t * r).property, ?_⟩
  rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  simp only [t, Subring.coe_mul] at he ⊢
  rw [he, mul_assoc]
  abel

/-- The cyclotomic parameter differs from `t^p` by a series of Gauss norm exactly `‖p‖ ρ`
on the closed unit disc. The linear coefficient realizes the bound. -/
theorem laurentGaussNorm_one_add_monomial_pow_sub_one_sub_monomial
    {p : ℕ} (hp : p.Prime) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    laurentGaussNorm ρ (((1 + monomial 1 1 : RobbaRing R) ^ p - 1 -
      monomial p 1 : RobbaRing R) : ℤ → R) = ‖(p : R)‖ * ρ := by
  let d := (1 + monomial 1 1 : RobbaRing R) ^ p - 1 - monomial p 1
  obtain ⟨f, hf, he⟩ := exists_one_add_monomial_pow_prime_pow_sub_eq_smul R hp 1
  rw [pow_one] at he
  have hbound (n : ℤ) : ‖(d : ℤ → R) n‖ * ρ ^ n ≤ ‖(p : R)‖ * ρ := by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · simp [d, coe_one_add_monomial_pow_of_neg R _ hn, Pi.single_eq_of_ne hn.ne,
        Pi.single_eq_of_ne (by omega : n ≠ (p : ℤ)), mul_nonneg (norm_nonneg _) hρ.le]
    · have h0 := coe_one_add_monomial_pow_natCast R p 0
      simp only [Nat.cast_zero, Nat.choose_zero_right, Nat.cast_one] at h0
      simp [d, h0, hp.ne_zero, mul_nonneg (norm_nonneg _) hρ.le]
    · have hle := norm_coeff_sub_monomial_le he hf n
      lift n to ℕ using hn.le
      rw [zpow_natCast]
      exact mul_le_mul hle (pow_le_of_le_one hρ.le hρ₁ (by omega)) (by positivity) (norm_nonneg _)
  refine le_antisymm (laurentGaussNorm_le hbound) ?_
  have h1 := coe_one_add_monomial_pow_natCast R p 1
  rw [Nat.cast_one, Nat.choose_one_right] at h1
  have hne : (1 : ℤ) ≠ p := by exact_mod_cast hp.one_lt.ne
  simpa [d, h1, Pi.single_eq_of_ne hne] using
    le_laurentGaussNorm ⟨_, Set.forall_mem_range.2 hbound⟩ 1

/-- Sharp radius criterion for the cyclotomic Frobenius lift. The strict inequality
excludes the radius where the linear and leading terms have equal weight. -/
theorem laurentGaussNorm_monomial_mul_one_add_monomial_pow_sub_one_sub_one_lt_one_iff
    {p : ℕ} (hp : p.Prime) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    laurentGaussNorm ρ ((monomial (-(p : ℤ)) 1 *
      ((1 + monomial 1 1) ^ p - 1) - 1 : RobbaRing R) : ℤ → R) < 1 ↔
      ‖(p : R)‖ * ρ < ρ ^ p := by
  rw [laurentGaussNorm_monomial_mul_sub_one_lt_one_iff hρ,
    laurentGaussNorm_one_add_monomial_pow_sub_one_sub_monomial R hp hρ hρ₁, zpow_natCast]

end RobbaRing

end TauCeti
