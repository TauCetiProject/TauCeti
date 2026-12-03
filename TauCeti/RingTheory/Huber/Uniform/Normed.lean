/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.GelfandRadius
public import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
public import TauCeti.Analysis.Normed.Unbundled.SmoothingSeminorm

/-!
# Uniform normed rings and the square bound

Let `A` be a commutative ring with a submultiplicative seminorm `‖·‖`, and let
`gelfandRadius x = lim ‖x ^ n‖ ^ (1 / n)` be its spectral seminorm, which is the smoothing
`smoothingFun (normRingSeminorm A)` of the norm (`TauCeti.smoothingFun_normRingSeminorm`).
Kedlaya and Liu call a Banach ring *uniform* when the following equivalent conditions hold
(`TauCeti.Huber.isUniform_tfae`):

* the norm is equivalent to a power-multiplicative ring seminorm;
* the norm is bounded by a constant multiple of the spectral seminorm, `c * ‖x‖ ≤ gelfandRadius x`;
* the *square bound* `c * ‖x‖ ^ 2 ≤ ‖x ^ 2‖` holds for some `c > 0`.

The square bound is iterated along the powers `x ^ 2 ^ k`, whose norms compute the spectral
seminorm in the limit; the power-multiplicative seminorm is the smoothing of the norm itself.
Neither completeness, nor the ultrametric inequality, nor a topologically nilpotent unit is used.

These metric conditions are then compared with the topological condition
`TauCeti.Huber.IsUniform A`, that the power-bounded elements form a bounded set:

* if `A` has a pseudouniformiser (a topologically nilpotent unit), then a power-bounded element has
  spectral seminorm at most one, so the conditions above imply `IsUniform A`;
* if the norm has a multiplicative pseudo-uniformiser `ϖ` (`TauCeti.NormedRing.IsTate A`: a unit
  with `0 < ‖ϖ‖ < 1` and `‖ϖ * x‖ = ‖ϖ‖ * ‖x‖`), then conversely `IsUniform A` implies them: an
  element whose spectral seminorm is less than one is power-bounded, and every element is moved
  into this range by a power of `ϖ` that scales both the norm and the spectral seminorm exactly.

For a complete Tate ring the topological condition is the uniformity of Huber rings used by the
Buzzard–Verberkmoes sheafiness criterion, so for norms with a multiplicative pseudo-uniformiser
the metric and topological notions of uniformity agree. Without such a unit they differ: on a
complete nonarchimedean field the norm `x ↦ |x| * (1 + log |x|)` for `|x| > 1`, `|x|` otherwise,
defines the topology of the field and is not equivalent to its spectral norm `|·|`
(Kedlaya–Liu 2016, Appendix A).

## Main results

* `TauCeti.Huber.isUniform_tfae`: the three metric characterisations of uniform normed rings.
* `TauCeti.Huber.IsPseudoUniformizer.gelfandRadius_le_one_of_isPowerBounded`: in a seminormed ring
  with a pseudouniformiser, power-bounded elements have spectral seminorm at most one.
* `TauCeti.Huber.IsUniform.of_mul_norm_le_gelfandRadius`: the metric conditions imply topological
  uniformity in the presence of a pseudouniformiser.
* `TauCeti.NormedRing.PseudoUniformizer.gelfandRadius_zpow_mul`: integer powers of a
  multiplicative pseudo-uniformiser scale the spectral seminorm exactly.
* `TauCeti.Huber.IsUniform.exists_mul_norm_le_gelfandRadius` and
  `TauCeti.Huber.isUniform_iff_exists_mul_norm_le_gelfandRadius`: for a norm with a multiplicative
  pseudo-uniformiser, topological uniformity is the bound of the norm by the spectral seminorm.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §2.8, Definition 2.8.1.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory, II: imperfect period rings*,
  arXiv:1602.06899 (2016), Appendix A (errata to Definition 2.8.1 of the first paper).
* D. Hansen and K. S. Kedlaya, *Sheafiness criteria for Huber rings*, Definition 2.3 and
  Remark 2.11.
-/

public section

open Filter Topology

namespace TauCeti

namespace Huber

section SeminormedCommRing

variable {A : Type*} [SeminormedCommRing A]

/-- Iterating the square bound `c * ‖y‖ ^ 2 ≤ ‖y ^ 2‖` along `x, x ^ 2, x ^ 4, …` gives
`(c * ‖x‖) ^ 2 ^ k ≤ c * ‖x ^ 2 ^ k‖`. -/
private theorem mul_norm_pow_two_pow_le {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : A, c * ‖y‖ ^ 2 ≤ ‖y ^ 2‖) (x : A) (k : ℕ) :
    (c * ‖x‖) ^ 2 ^ k ≤ c * ‖x ^ 2 ^ k‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (c * ‖x‖) ^ 2 ^ (k + 1) = ((c * ‖x‖) ^ 2 ^ k) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (c * ‖x ^ 2 ^ k‖) ^ 2 := by gcongr
      _ = c * (c * ‖x ^ 2 ^ k‖ ^ 2) := by ring
      _ ≤ c * ‖(x ^ 2 ^ k) ^ 2‖ := by gcongr; exact h _
      _ = c * ‖x ^ 2 ^ (k + 1)‖ := by rw [← pow_mul, ← pow_succ]

/-- A square bound with constant `c ≤ 1` gives `c * ‖x‖ ≤ gelfandRadius x`. -/
private theorem mul_norm_le_gelfandRadius_of_mul_norm_sq_le {c : ℝ} (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (h : ∀ y : A, c * ‖y‖ ^ 2 ≤ ‖y ^ 2‖) (x : A) : c * ‖x‖ ≤ gelfandRadius x := by
  refine ge_of_tendsto' ((tendsto_gelfandRadius x).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) fun k ↦ ?_
  have hk : 2 ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  calc c * ‖x‖ = ((c * ‖x‖) ^ 2 ^ k) ^ ((2 ^ k : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) hk).symm
    _ ≤ ‖x ^ 2 ^ k‖ ^ ((2 ^ k : ℕ) : ℝ)⁻¹ := by
        gcongr
        exact (mul_norm_pow_two_pow_le hc h x k).trans
          (mul_le_of_le_one_left (norm_nonneg _) hc1)

/-- **Uniform normed rings** (Kedlaya–Liu 2015, Definition 2.8.1, as corrected in Kedlaya–Liu
2016, Appendix A). For a seminormed commutative ring the following are equivalent:

1. the norm is equivalent to a power-multiplicative ring seminorm;
2. the norm is bounded by a constant multiple of the spectral seminorm
   `gelfandRadius x = lim ‖x ^ n‖ ^ (1 / n)`, which is `smoothingFun (normRingSeminorm A)`
   (`TauCeti.smoothingFun_normRingSeminorm`);
3. the square bound `c * ‖x‖ ^ 2 ≤ ‖x ^ 2‖` holds for some `c > 0`.

Completeness, the ultrametric inequality and a topologically nilpotent unit are not needed. -/
theorem isUniform_tfae :
    List.TFAE
      [∃ ν : RingSeminorm A, IsPowMul ν ∧ ∃ c > 0, ∃ C > 0, ∀ x, c * ‖x‖ ≤ ν x ∧ ν x ≤ C * ‖x‖,
        ∃ c > 0, ∀ x : A, c * ‖x‖ ≤ gelfandRadius x,
        ∃ c > 0, ∀ x : A, c * ‖x‖ ^ 2 ≤ ‖x ^ 2‖] := by
  tfae_have 1 → 3 := by
    rintro ⟨ν, hν, c, hc, C, hC, h⟩
    refine ⟨c ^ 2 / C, by positivity, fun x ↦ ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    calc c ^ 2 * ‖x‖ ^ 2 = (c * ‖x‖) ^ 2 := by ring
      _ ≤ ν x ^ 2 := by gcongr; exact (h x).1
      _ = ν (x ^ 2) := (hν x one_le_two).symm
      _ ≤ C * ‖x ^ 2‖ := (h _).2
      _ = ‖x ^ 2‖ * C := mul_comm _ _
  tfae_have 3 → 2 := by
    rintro ⟨c, hc, h⟩
    refine ⟨min c 1, lt_min hc one_pos, mul_norm_le_gelfandRadius_of_mul_norm_sq_le
      (le_min hc.le zero_le_one) (min_le_right c 1) fun y ↦ ?_⟩
    exact (mul_le_mul_of_nonneg_right (min_le_left c 1) (by positivity)).trans (h y)
  tfae_have 2 → 1 := by
    rintro ⟨c, hc, h⟩
    refine ⟨(normRingSeminorm A).smoothing, (normRingSeminorm A).isPowMul_smoothing, c, hc, 1,
      one_pos, fun x ↦ ?_⟩
    rw [RingSeminorm.smoothing_apply, smoothingFun_normRingSeminorm, one_mul]
    exact ⟨h x, gelfandRadius_le_norm x⟩
  tfae_finish

end SeminormedCommRing

section SeminormedRing

variable {A : Type*} [SeminormedRing A]

/-- **Power-bounded elements have spectral seminorm at most one** in a seminormed ring with a
pseudouniformiser. The pseudouniformiser is needed:
the norm `‖f‖ = 2 ^ deg f` on `ℤ[X]` induces the discrete topology, in which `X` is power-bounded,
but `gelfandRadius X = 2`. -/
theorem IsPseudoUniformizer.gelfandRadius_le_one_of_isPowerBounded {ϖ x : A}
    (hϖ : IsPseudoUniformizer ϖ) (hx : IsPowerBounded x) : gelfandRadius x ≤ 1 := by
  obtain ⟨C, hC⟩ := hϖ.isBounded_iff_forall_norm_le.mp (isPowerBounded_iff.mp hx)
  exact gelfandRadius_le_of_bound zero_le_one fun n ↦ by simpa using hC _ ⟨n, rfl⟩

/-- **A norm bounded by the spectral seminorm is uniform**: in a seminormed ring with a
pseudouniformiser, if `c * ‖x‖ ≤ gelfandRadius x` for some `c > 0`, then the power-bounded elements
lie in the closed ball of radius `1 / c`, so they form a bounded set. -/
theorem IsUniform.of_mul_norm_le_gelfandRadius {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {c : ℝ}
    (hc : 0 < c) (h : ∀ x : A, c * ‖x‖ ≤ gelfandRadius x) : IsUniform A :=
  ⟨(isBounded_closedBall_zero (1 / c)).subset fun x hx ↦ mem_closedBall_zero_iff.mpr <|
    (le_div_iff₀' hc).mpr ((h x).trans (hϖ.gelfandRadius_le_one_of_isPowerBounded hx))⟩

end SeminormedRing

end Huber

namespace NormedRing.PseudoUniformizer

variable {A : Type*} [SeminormedCommRing A] (ϖ : PseudoUniformizer A)

/-- **Exact scaling of the spectral seminorm**: multiplication by an integer power `ϖ ^ n` of a
multiplicative pseudo-uniformiser scales `gelfandRadius` by `‖ϖ‖ ^ n`. -/
theorem gelfandRadius_zpow_mul (n : ℤ) (x : A) :
    gelfandRadius (((ϖ.unit ^ n : Aˣ) : A) * x) = ‖(ϖ.unit : A)‖ ^ n * gelfandRadius x := by
  simp only [← smoothingFun_normRingSeminorm]
  -- `normRingSeminorm A y` is `‖y‖` by definition; Mathlib records no evaluation lemma for it.
  exact smoothingFun_mul_eq_mul_of_forall (zpow_nonneg ϖ.norm_pos.le n)
    (fun y ↦ by rw [← smul_eq_mul]; exact ϖ.norm_zpow_smul n y) x

end NormedRing.PseudoUniformizer

namespace Huber

variable {A : Type*} [SeminormedCommRing A]

/-- **A uniform ring is bounded by its spectral seminorm**: if the norm of a uniform seminormed
commutative ring has a multiplicative pseudo-uniformiser, then `c * ‖x‖ ≤ gelfandRadius x` for some
`c > 0`. -/
theorem IsUniform.exists_mul_norm_le_gelfandRadius [NormedRing.IsTate A] [IsUniform A] :
    ∃ c > 0, ∀ x : A, c * ‖x‖ ≤ gelfandRadius x := by
  -- With `‖ϖ‖ = r` and `A°` of norm at most `M'`, we show `r * ‖x‖ ≤ M' * t` for every
  -- `t > gelfandRadius x`: a power `ϖ ^ n x` with `r < r ^ n * t ≤ 1` is power-bounded.
  obtain ⟨ϖ⟩ := NormedRing.IsTate.nonempty_pseudoUniformizer (R := A)
  set r := ‖(ϖ.unit : A)‖ with hr
  have hr0 : 0 < r := ϖ.norm_pos
  obtain ⟨M, hM⟩ := ϖ.isPseudoUniformizer.isBounded_iff_forall_norm_le.mp
    (isUniform_iff.mp ‹IsUniform A›)
  set M' := max M 1
  have hM' : 0 < M' := lt_max_of_lt_right one_pos
  refine ⟨r / M', div_pos hr0 hM', fun x ↦ ?_⟩
  rw [div_mul_eq_mul_div]
  refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
  rw [div_le_iff₀ hM']
  have ht0 : 0 < t := (gelfandRadius_nonneg x).trans_lt ht
  -- Move `x` into the range where the spectral seminorm is less than one.
  obtain ⟨n, ⟨hn₁, hn₂⟩, -⟩ := existsUnique_zpow_mul_mem_Ioc hr0 ϖ.norm_lt_one ht0
  set y := ((ϖ.unit ^ n : Aˣ) : A) * x
  have hy : IsPowerBounded y := by
    refine IsPowerBounded.of_isTopologicallyNilpotent
      (isTopologicallyNilpotent_iff_gelfandRadius_lt_one.mpr ?_)
    rw [ϖ.gelfandRadius_zpow_mul, ← hr]
    exact (mul_lt_mul_of_pos_left ht (zpow_pos hr0 n)).trans_le hn₂
  have hny : ‖y‖ = r ^ n * ‖x‖ := by simpa only [smul_eq_mul] using ϖ.norm_zpow_smul n x
  calc r * ‖x‖ ≤ r ^ n * t * ‖x‖ := by gcongr
    _ = t * ‖y‖ := by rw [hny]; ring
    _ ≤ t * M' := by gcongr; exact (hM y hy).trans (le_max_left M 1)

/-- **Uniformity is the bound of the norm by the spectral seminorm**, for a seminormed commutative
ring whose norm has a multiplicative pseudo-uniformiser: `A` is uniform (its power-bounded elements
form a bounded set) exactly when `c * ‖x‖ ≤ gelfandRadius x` for some `c > 0`, so exactly when the
equivalent conditions of `TauCeti.Huber.isUniform_tfae` hold. -/
theorem isUniform_iff_exists_mul_norm_le_gelfandRadius [NormedRing.IsTate A] :
    IsUniform A ↔ ∃ c > 0, ∀ x : A, c * ‖x‖ ≤ gelfandRadius x := by
  refine ⟨fun _ ↦ IsUniform.exists_mul_norm_le_gelfandRadius, fun ⟨c, hc, h⟩ ↦ ?_⟩
  obtain ⟨ϖ⟩ := NormedRing.IsTate.nonempty_pseudoUniformizer (R := A)
  exact IsUniform.of_mul_norm_le_gelfandRadius ϖ.isPseudoUniformizer hc h

end Huber

end TauCeti
