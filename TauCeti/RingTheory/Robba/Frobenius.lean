/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Prime.Defs
public import TauCeti.RingTheory.Robba.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Basic.Real.Pointwise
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

/-- At the outer boundary of the open unit annulus the Gauss norm of a bounded Robba
series tends to the supremum of the coefficient norms. -/
theorem tendsto_laurentGaussNorm_nhdsLT_one {R : Type*} [SeminormedRing R] {a : ℤ → R}
    (ha : a ∈ robbaCoeff R) (hb : BddAbove (Set.range fun n ↦ ‖a n‖)) :
    Tendsto (fun ρ ↦ laurentGaussNorm ρ a) (𝓝[<] 1) (𝓝 (laurentGaussNorm 1 a)) := by
  have h₁ : BddAbove (Set.range fun n ↦ ‖a n‖ * (1 : ℝ) ^ n) := by simpa using hb
  have hc (n : ℤ) : Tendsto (fun ρ : ℝ ↦ ‖a n‖ * ρ ^ n) (𝓝[<] 1) (𝓝 (‖a n‖ * (1 : ℝ) ^ n)) :=
    ((continuousAt_zpow₀ 1 n (Or.inl one_ne_zero)).continuousWithinAt.const_mul _)
  have he := mem_robbaCoeff_iff_eventually.1 ha
  refine tendsto_order.2 ⟨fun b hb' ↦ ?_, fun b hb' ↦ ?_⟩
  · rw [laurentGaussNorm_def] at hb'
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hb'
    filter_upwards [he, (hc n).eventually (lt_mem_nhds hn)] with ρ hρ h
    exact h.trans_le (le_laurentGaussNorm hρ.bddAbove n)
  · obtain ⟨c, hlow, hhigh⟩ := exists_between hb'
    obtain ⟨r, hr, har⟩ := (Eventually.and (Ioo_mem_nhdsLT zero_lt_one) he).exists
    -- Outside a finite set both endpoint weights are already bounded by c.
    have hf : {n | ¬ ‖a n‖ * r ^ n < c}.Finite :=
      (laurentConvergesAt_iff.1 har).eventually
        (gt_mem_nhds ((laurentGaussNorm_nonneg 1 a).trans_lt hlow))
    have hfin : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ n ∈ {n | ¬ ‖a n‖ * r ^ n < c}, ‖a n‖ * ρ ^ n < c :=
      hf.eventually_all.2 fun n _ ↦ (hc n).eventually
        (gt_mem_nhds ((le_laurentGaussNorm h₁ n).trans_lt hlow))
    filter_upwards [Ioo_mem_nhdsLT hr.2, hfin] with ρ hρ h
    refine lt_of_le_of_lt (laurentGaussNorm_le fun n ↦ ?_) hhigh
    by_cases hn : ‖a n‖ * r ^ n < c
    · exact (norm_mul_zpow_le_max_endpoints hr.1 hρ.1.le hρ.2.le n).trans
        (max_le hn.le ((le_laurentGaussNorm h₁ n).trans hlow.le))
    · exact (h n hn).le

/-- A perturbation strictly smaller than the Laurent Gauss norm does not change it. -/
theorem laurentGaussNorm_eq_of_sub_lt {R : Type*} [SeminormedAddGroup R]
    [IsUltrametricDist R] {ρ : ℝ} (hρ : 0 ≤ ρ) {a b : ℤ → R}
    (ha : LaurentConvergesAt ρ a) (hb : LaurentConvergesAt ρ b)
    (h : laurentGaussNorm ρ (a - b) < laurentGaussNorm ρ b) :
    laurentGaussNorm ρ a = laurentGaussNorm ρ b := by
  have hd := (ha.sub hb).bddAbove
  have hu := laurentGaussNorm_add_le hρ hd hb.bddAbove
  rw [sub_add_cancel, max_eq_right h.le] at hu
  have hl := laurentGaussNorm_add_le hρ (ha.sub hb).neg.bddAbove ha.bddAbove
  rw [neg_sub, sub_add_cancel] at hl
  rw [← neg_sub a b, laurentGaussNorm_neg] at hl
  exact le_antisymm hu (le_of_not_gt fun h' ↦ (max_lt h h').not_ge hl)

/-- Multiplication by `t^m` scales the Gauss norm by `ρ^m` at any positive radius. -/
theorem IsConvolutionRing.laurentGaussNorm_monomial_mul {R : Type*} [NormedRing R]
    {S : Submodule R (ℤ → R)} [IsConvolutionRing S] {ρ : ℝ} (hρ : 0 < ρ) (m : ℤ) (f : S) :
    laurentGaussNorm ρ ((monomial m 1 * f : S) : ℤ → R) =
      ρ ^ m * laurentGaussNorm ρ (f : ℤ → R) := by
  rw [laurentGaussNorm_def, laurentGaussNorm_def, Real.mul_iSup_of_nonneg (zpow_pos hρ m).le,
    ← (Equiv.addRight m).iSup_comp (g := fun n ↦ ‖((monomial m 1 * f : S) : ℤ → R) n‖ * ρ ^ n)]
  refine iSup_congr fun n ↦ ?_
  simp only [Equiv.coe_addRight, coe_monomial_mul_apply, add_sub_cancel_right, one_mul,
    zpow_add₀ hρ.ne']
  rw [mul_comm (ρ ^ n), mul_left_comm]

namespace RobbaRing

open IsConvolutionRing

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [CompleteSpace R]

/-- The relative error of a lift of `t^q` is small precisely when the absolute error is
strictly smaller than `ρ^q`. This interpretation requires bounded
weighted coefficients. The identity also holds for the total Gauss norm function. -/
theorem laurentGaussNorm_monomial_mul_sub_one_lt_one_iff {ρ : ℝ} (hρ : 0 < ρ)
    (u : RobbaRing R) (q : ℤ) :
    laurentGaussNorm ρ ((monomial (-q) 1 * u - 1 : RobbaRing R) : ℤ → R) < 1 ↔
      laurentGaussNorm ρ ((u - monomial q 1 : RobbaRing R) : ℤ → R) < ρ ^ q := by
  have heq : monomial (-q) 1 * u - 1 = monomial (-q) 1 * (u - monomial q 1) := by
    simp [mul_sub]
  rw [heq, laurentGaussNorm_monomial_mul hρ, zpow_neg,
    inv_mul_lt_iff₀ (zpow_pos hρ q), mul_one]

variable [NormOneClass R]

private theorem norm_coeff_sub_monomial_le {u f : RobbaRing R} {π : R} {q : ℤ}
    (h : u - monomial q 1 = π • f) (hf : f ∈ integral (robbaCoeff R)) (n : ℤ) :
    ‖((u - monomial q 1 : RobbaRing R) : ℤ → R) n‖ ≤ ‖π‖ := by
  rw [h, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (mem_integral.1 hf n))

/-- Near the outer boundary a lift congruent to `t^q` modulo a topologically nilpotent
scalar has the same Gauss norm as `t^q`, with relative error of norm strictly below one. -/
theorem eventually_laurentGaussNorm_of_sub_eq_smul {u f : RobbaRing R} {π : R} {q : ℤ}
    (h : u - monomial q 1 = π • f) (hf : f ∈ integral (robbaCoeff R)) (hπ : ‖π‖ < 1) :
    ∀ᶠ ρ in 𝓝[<] (1 : ℝ), laurentGaussNorm ρ (u : ℤ → R) = ρ ^ q ∧
      laurentGaussNorm ρ ((monomial (-q) 1 * u - 1 : RobbaRing R) : ℤ → R) < 1 := by
  let d := u - monomial q 1
  have hd := norm_coeff_sub_monomial_le h hf
  have ht := tendsto_laurentGaussNorm_nhdsLT_one d.property
    ⟨‖π‖, Set.forall_mem_range.2 hd⟩
  have hlt : laurentGaussNorm 1 (d : ℤ → R) < (1 : ℝ) ^ q := by
    rw [one_zpow]
    refine lt_of_le_of_lt (laurentGaussNorm_le fun n ↦ ?_) hπ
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
theorem laurentGaussNorm_cyclotomic_relative_error_lt_one_iff
    {p : ℕ} (hp : p.Prime) {ρ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    laurentGaussNorm ρ ((monomial (-(p : ℤ)) 1 *
      ((1 + monomial 1 1) ^ p - 1) - 1 : RobbaRing R) : ℤ → R) < 1 ↔
      ‖(p : R)‖ * ρ < ρ ^ p := by
  rw [laurentGaussNorm_monomial_mul_sub_one_lt_one_iff hρ,
    laurentGaussNorm_one_add_monomial_pow_sub_one_sub_monomial R hp hρ hρ₁, zpow_natCast]

end RobbaRing

end TauCeti
