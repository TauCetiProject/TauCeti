/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.ReesAlgebra

/-!
# Integral closure of an ideal

An element `x` of a commutative ring `R` is *integral over an ideal* `I` when it satisfies an
equation `x ^ d + a₁ x ^ (d - 1) + ⋯ + a_d = 0` with `aᵢ ∈ I ^ i`
(`Ideal.IsIntegralElem`). The integral closure `Ideal.integralClosure I`, written `I‾` in the
documentation, is the ideal spanned by these elements. This file shows that the integral elements
already form an ideal, and proves the basic closure laws: `I ≤ I‾ ≤ √I`, `I‾` is integrally
closed, and `I‾ * J‾ ≤ (I * J)‾`.

The proof goes through the Rees algebra `R[It] = reesAlgebra I ⊆ R[t]`: an element `x` is
integral over `I ^ n` exactly when `x tⁿ` is integral over `R[It]`
(`Ideal.isIntegralElem_pow_iff_isIntegral_monomial`). Since the integral closure of `R[It]` in
`R[t]` is a subring, sums and products of such monomials are integral, which yields the ideal
property and the multiplicativity `(I ^ m)‾ * (I ^ n)‾ ≤ (I ^ (m + n))‾`. Conversely, keeping
homogeneous components shows that the integral closure of `R[It]` in `R[t]` is `⊕ₙ (I ^ n)‾ tⁿ`
(`Ideal.mem_integralClosure_reesAlgebra_iff`).

## Main definitions

* `Ideal.IsIntegralElem I x`: `x` is integral over the ideal `I`.
* `Ideal.integralClosure I`: the integral closure of `I`.

## Main results

* `Ideal.isIntegralElem_pow_iff_isIntegral_monomial`: `x` is integral over `I ^ n` if and only
  if `x tⁿ` is integral over the Rees algebra `R[It]`.
* `Ideal.mem_integralClosure_iff`: `x ∈ I‾` if and only if `x` is integral over `I`.
* `Ideal.le_integralClosure`, `Ideal.integralClosure_le_radical`: `I ≤ I‾ ≤ √I`.
* `Ideal.integralClosure_idem`: the integral closure of `I‾` is `I‾`.
* `Ideal.integralClosure_pow_mul_integralClosure_pow_le`, `Ideal.integralClosure_pow_le` and
  `Ideal.integralClosure_mul_le`: multiplicativity of integral closure.
* `Ideal.mem_integralClosure_reesAlgebra_iff`: the integral closure of `R[It]` in `R[t]` is
  `⊕ₙ (I ^ n)‾ tⁿ`.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Definition 1.1.1, Remark 1.1.3,
  Corollary 1.3.1, Remark 1.3.2 and Proposition 5.2.1.
-/

public section

open Polynomial

namespace Ideal

variable {R : Type*} [CommRing R] {I J : Ideal R} {x : R}

/-- An element `x` is *integral over the ideal* `I` when it is a root of a monic polynomial whose
coefficient of `X ^ i` lies in `I ^ (natDegree - i)`; equivalently `x` satisfies an equation
`x ^ d + a₁ x ^ (d - 1) + ⋯ + a_d = 0` with each `aᵢ ∈ I ^ i`. -/
def IsIntegralElem (I : Ideal R) (x : R) : Prop :=
  ∃ p : R[X], p.Monic ∧ (∀ i, p.coeff i ∈ I ^ (p.natDegree - i)) ∧ p.eval x = 0

/-- The integral closure of an ideal `I`: the ideal spanned by the elements integral over `I`.
By `Ideal.mem_integralClosure_iff` these elements already form an ideal. -/
protected def integralClosure (I : Ideal R) : Ideal R :=
  span {x | I.IsIntegralElem x}

/-- Unfolding `Ideal.IsIntegralElem`: `x` is a root of a monic polynomial whose coefficient of
`X ^ i` lies in `I ^ (natDegree - i)`. -/
theorem isIntegralElem_iff : I.IsIntegralElem x ↔
    ∃ p : R[X], p.Monic ∧ (∀ i, p.coeff i ∈ I ^ (p.natDegree - i)) ∧ p.eval x = 0 :=
  Iff.rfl

/-- In the zero ring every element is integral over every ideal, through the monic polynomial
`1`. -/
theorem isIntegralElem_of_subsingleton [Subsingleton R] (I : Ideal R) (x : R) :
    I.IsIntegralElem x :=
  ⟨1, monic_one, fun i ↦ Subsingleton.elim (0 : R) ((1 : R[X]).coeff i) ▸ zero_mem _,
    Subsingleton.elim _ _⟩

/-- If `x` is a root of a monic polynomial `p` such that each `aᵢ tⁿ⁽ᵈ⁻ⁱ⁾` is integral over the
Rees algebra, where `aᵢ` is the coefficient of `X ^ i` in `p` and `d` its degree, then `x tⁿ` is
integral over the Rees algebra: it is a root of the monic polynomial with these coefficients. -/
private theorem isIntegral_monomial_of_eval_eq_zero {n : ℕ} {p : R[X]} (hp : p.Monic)
    (hx : p.eval x = 0)
    (hcoeff : ∀ i, IsIntegral (reesAlgebra I) (monomial (n * (p.natDegree - i)) (p.coeff i))) :
    IsIntegral (reesAlgebra I) (monomial n x : R[X]) := by
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim (0 : R[X]) (monomial n x) ▸ isIntegral_zero
  have hdeg : ((p.map C).scaleRoots (X ^ n : R[X])).natDegree = p.natDegree := by
    rw [natDegree_scaleRoots, hp.natDegree_map]
  have hpos := natDegree_pos_of_eval₂_root hp.ne_zero (RingHom.id R) hx fun _ h ↦ h
  refine IsIntegral.of_aeval_monic_of_isIntegral_coeff ((monic_scaleRoots_iff _).mpr (hp.map C))
    (hdeg ▸ hpos.ne') ?_ fun i ↦ ?_
  · rw [← C_mul_X_pow_eq_monomial, mul_comm, scaleRoots_eval_mul, eval_map, eval₂_hom, hx,
      C_0, mul_zero]
    exact isIntegral_zero
  · rw [coeff_scaleRoots, coeff_map, hp.natDegree_map, ← pow_mul, C_mul_X_pow_eq_monomial]
    exact hcoeff i

/-- If `x tⁿ` is integral over the Rees algebra `R[It]`, then `x` is integral over `I ^ n`: keep
the coefficient of `t ^ (n * d)` in an integral equation of degree `d`. -/
private theorem isIntegralElem_pow_of_isIntegral_monomial {n : ℕ}
    (h : IsIntegral (reesAlgebra I) (monomial n x : R[X])) : (I ^ n).IsIntegralElem x := by
  cases subsingleton_or_nontrivial R
  · exact isIntegralElem_of_subsingleton _ _
  obtain ⟨q, hq, hqx⟩ := h
  set d := q.natDegree
  -- `a i` is the coefficient of `t ^ (n * (d - i))` in the coefficient of `X ^ i` of `q`.
  set a : ℕ → R := fun i ↦ ((q.coeff i : reesAlgebra I) : R[X]).coeff (n * (d - i)) with ha
  set p : R[X] := ∑ i ∈ Finset.range (d + 1), monomial i (a i) with hp
  have hpcoeff (i : ℕ) : p.coeff i = a i := by
    rw [hp, finsetSum_coeff]
    simp only [coeff_monomial_apply, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hi
    · rfl
    · simp [ha, coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (not_lt.mp hi))]
  have had : a d = 1 := by simp [ha, d, hq.coeff_natDegree]
  have hpdeg : p.natDegree = d :=
    natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ by
        rw [hpcoeff]
        simp [ha, coeff_eq_zero_of_natDegree_lt hi])
      (by simp [hpcoeff, had])
  refine ⟨p, ?_, fun i ↦ ?_, ?_⟩
  · exact monic_of_natDegree_le_of_coeff_eq_one d hpdeg.le (by rw [hpcoeff, had])
  · rw [hpcoeff, hpdeg, ← pow_mul]
    exact (mem_reesAlgebra_iff I _).mp (q.coeff i).property _
  · -- the coefficient of `t ^ (n * d)` in `q (x tⁿ)` is `p x`
    have := congrArg (fun f : R[X] ↦ f.coeff (n * d)) hqx
    simp only [coeff_zero, eval₂_eq_sum_range, finsetSum_coeff, monomial_pow] at this
    rw [eval_eq_sum_range, hpdeg, ← this]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hpcoeff, show n * d = n * (d - i) + n * i by rw [← mul_add, Nat.sub_add_cancel hid],
      coeff_mul_monomial]
    simp [ha]

/-- An element `x` is integral over `I ^ n` if and only if `x tⁿ` is integral over the Rees algebra
`R[It]` (Huneke–Swanson, Proposition 5.2.1). -/
theorem isIntegralElem_pow_iff_isIntegral_monomial (I : Ideal R) (n : ℕ) (x : R) :
    (I ^ n).IsIntegralElem x ↔ IsIntegral (reesAlgebra I) (monomial n x : R[X]) := by
  refine ⟨fun ⟨p, hp, hcoeff, hx⟩ ↦ isIntegral_monomial_of_eval_eq_zero hp hx fun i ↦ ?_,
    isIntegralElem_pow_of_isIntegral_monomial⟩
  have hi : p.coeff i ∈ I ^ (n * (p.natDegree - i)) := pow_mul I n _ ▸ hcoeff i
  exact isIntegral_algebraMap (x := (⟨_, reesAlgebra.monomial_mem.mpr hi⟩ : reesAlgebra I))

/-- An element `x` is integral over `I` if and only if `x t` is integral over the Rees algebra
`R[It]`. -/
theorem isIntegralElem_iff_isIntegral_monomial_one (I : Ideal R) (x : R) :
    I.IsIntegralElem x ↔ IsIntegral (reesAlgebra I) (monomial 1 x : R[X]) := by
  simpa using isIntegralElem_pow_iff_isIntegral_monomial I 1 x

/-- The integral closure of an ideal consists exactly of the elements integral over it: the
integral elements already form an ideal (Huneke–Swanson, Corollary 1.3.1). -/
theorem mem_integralClosure_iff : x ∈ I.integralClosure ↔ I.IsIntegralElem x := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ subset_span hx⟩
  rw [isIntegralElem_iff_isIntegral_monomial_one]
  induction hx using Submodule.span_induction with
  | mem y hy => exact (isIntegralElem_iff_isIntegral_monomial_one I y).mp hy
  | zero => simpa using isIntegral_zero
  | add y z _ _ hy hz => simpa using hy.add hz
  | smul a y _ hy =>
    rw [smul_eq_mul, ← C_mul_monomial]
    exact (isIntegral_algebraMap (x := algebraMap R (reesAlgebra I) a)).mul hy

/-- `x ∈ (I ^ n)‾` if and only if `x tⁿ` is integral over the Rees algebra `R[It]`. -/
theorem mem_integralClosure_pow_iff_isIntegral_monomial {n : ℕ} :
    x ∈ (I ^ n).integralClosure ↔ IsIntegral (reesAlgebra I) (monomial n x : R[X]) := by
  rw [mem_integralClosure_iff, isIntegralElem_pow_iff_isIntegral_monomial]

/-- An ideal is contained in its integral closure. -/
theorem le_integralClosure (I : Ideal R) : I ≤ I.integralClosure := fun x hx ↦ by
  rw [← pow_one I] at hx ⊢
  exact mem_integralClosure_pow_iff_isIntegral_monomial.mpr
    (isIntegral_algebraMap (x := (⟨_, reesAlgebra.monomial_mem.mpr hx⟩ : reesAlgebra I)))

/-- Integral closure of ideals is monotone. -/
@[gcongr]
theorem integralClosure_mono (h : I ≤ J) : I.integralClosure ≤ J.integralClosure :=
  span_mono fun _ ⟨p, hp, hcoeff, hx⟩ ↦ ⟨p, hp, fun i ↦ pow_right_mono h _ (hcoeff i), hx⟩

/-- The integral closure of an ideal is contained in its radical: an equation of degree `d` over
`I` shows `x ^ d ∈ I`. -/
theorem integralClosure_le_radical (I : Ideal R) : I.integralClosure ≤ I.radical := by
  intro x hx
  obtain ⟨p, hp, hcoeff, hpx⟩ := mem_integralClosure_iff.mp hx
  cases subsingleton_or_nontrivial R
  · exact Subsingleton.elim (0 : R) x ▸ zero_mem _
  refine ⟨p.natDegree, ?_⟩
  rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at hpx
  rw [eq_neg_of_add_eq_zero_right hpx]
  refine neg_mem (Ideal.sum_mem _ fun i hi ↦ mul_mem_right _ _ (pow_le_self ?_ (hcoeff i)))
  exact Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)

/-- The integral closures of powers are multiplicative: `(I ^ m)‾ * (I ^ n)‾ ≤ (I ^ (m + n))‾`
(Huneke–Swanson, Remark 1.3.2 (4)). -/
theorem integralClosure_pow_mul_integralClosure_pow_le (I : Ideal R) (m n : ℕ) :
    (I ^ m).integralClosure * (I ^ n).integralClosure ≤ (I ^ (m + n)).integralClosure := by
  refine mul_le.mpr fun a ha b hb ↦ ?_
  rw [mem_integralClosure_pow_iff_isIntegral_monomial] at ha hb ⊢
  simpa [monomial_mul_monomial] using ha.mul hb

/-- `(I‾) ^ n ≤ (I ^ n)‾`. -/
theorem integralClosure_pow_le (I : Ideal R) (n : ℕ) :
    I.integralClosure ^ n ≤ (I ^ n).integralClosure := by
  induction n with
  | zero => simpa using le_integralClosure (⊤ : Ideal R)
  | succ n ih =>
    calc I.integralClosure ^ (n + 1) = I.integralClosure ^ n * (I ^ 1).integralClosure := by
          rw [pow_succ, pow_one]
      _ ≤ (I ^ n).integralClosure * (I ^ 1).integralClosure := mul_mono_left ih
      _ ≤ (I ^ (n + 1)).integralClosure := integralClosure_pow_mul_integralClosure_pow_le I n 1

/-- The integral closure of an ideal is integrally closed (Huneke–Swanson, Corollary 1.3.1). -/
@[simp]
theorem integralClosure_idem (I : Ideal R) :
    I.integralClosure.integralClosure = I.integralClosure := by
  refine le_antisymm (fun x hx ↦ ?_) (le_integralClosure _)
  obtain ⟨p, hp, hcoeff, hpx⟩ := mem_integralClosure_iff.mp hx
  rw [← pow_one I] at ⊢
  refine mem_integralClosure_pow_iff_isIntegral_monomial.mpr
    (isIntegral_monomial_of_eval_eq_zero hp hpx fun i ↦ ?_)
  rw [one_mul, ← mem_integralClosure_pow_iff_isIntegral_monomial]
  exact integralClosure_pow_le I _ (hcoeff i)

/-- If `a` is integral over `I` and `b ∈ J`, then `a * b` is integral over `I * J`: scale the
roots of an equation of `a` by `b`. -/
theorem IsIntegralElem.mul_mem {a b : R} (ha : I.IsIntegralElem a) (hb : b ∈ J) :
    (I * J).IsIntegralElem (a * b) := by
  obtain ⟨p, hp, hcoeff, hpa⟩ := ha
  refine ⟨p.scaleRoots b, (monic_scaleRoots_iff b).mpr hp, fun i ↦ ?_, ?_⟩
  · rw [coeff_scaleRoots, natDegree_scaleRoots, mul_pow]
    exact mul_mem_mul (hcoeff i) (pow_mem_pow hb _)
  · rw [mul_comm, scaleRoots_eval_mul, hpa, mul_zero]

/-- The product of the integral closures is contained in the integral closure of the product:
`I‾ * J‾ ≤ (I * J)‾` (Huneke–Swanson, Remark 1.3.2 (4)). -/
theorem integralClosure_mul_le (I J : Ideal R) :
    I.integralClosure * J.integralClosure ≤ (I * J).integralClosure := by
  -- `I‾ * J ≤ (I * J)‾` for all `I`, `J`
  have key (I J : Ideal R) : I.integralClosure * J ≤ (I * J).integralClosure :=
    mul_le.mpr fun a ha b hb ↦
      mem_integralClosure_iff.mpr ((mem_integralClosure_iff.mp ha).mul_mem hb)
  calc I.integralClosure * J.integralClosure = J.integralClosure * I.integralClosure := mul_comm _ _
    _ ≤ (J * I.integralClosure).integralClosure := key J I.integralClosure
    _ = (I.integralClosure * J).integralClosure := by rw [mul_comm]
    _ ≤ (I * J).integralClosure.integralClosure := integralClosure_mono (key I J)
    _ = (I * J).integralClosure := integralClosure_idem _

attribute [local instance] Polynomial.algebra in
/-- The integral closure of the Rees algebra `R[It]` in `R[t]` is `⊕ₙ (I ^ n)‾ tⁿ`: a polynomial
is integral over `R[It]` if and only if its coefficient of `tⁿ` lies in `(I ^ n)‾` for every `n`
(Huneke–Swanson, Proposition 5.2.1). -/
theorem mem_integralClosure_reesAlgebra_iff (I : Ideal R) (f : R[X]) :
    f ∈ _root_.integralClosure (reesAlgebra I) R[X] ↔
      ∀ n, f.coeff n ∈ (I ^ n).integralClosure := by
  simp only [_root_.mem_integralClosure_iff, mem_integralClosure_pow_iff_isIntegral_monomial]
  refine ⟨fun hf n ↦ ?_, fun hf ↦ ?_⟩
  · cases subsingleton_or_nontrivial R
    · exact Subsingleton.elim (0 : R[X]) (monomial n (f.coeff n)) ▸ isIntegral_zero
    -- Substitute `t ↦ t Y`: `f (t Y) = ∑ fₙ tⁿ Yⁿ` is integral over `R[It][Y]`, so each of its
    -- coefficients `fₙ tⁿ` is integral over `R[It]`.
    let φ : R[X] →ₐ[R] R[X][X] := aeval (C X * X)
    have hφ (g : R[X]) (n : ℕ) : (φ g).coeff n = monomial n (g.coeff n) := by
      induction g using Polynomial.induction_on' with
      | add p q hp hq => simp [hp, hq]
      | monomial k a =>
        rw [aeval_monomial, mul_pow, ← mul_assoc, algebraMap_apply, ← C_pow, ← C_mul,
          coeff_C_mul_X_pow, coeff_monomial_apply, algebraMap_eq, C_mul_X_pow_eq_monomial]
        by_cases h : n = k
        · subst h; simp
        · simp [h, Ne.symm h]
    let ψ : reesAlgebra I →+* R[X][X] := (φ : R[X] →+* R[X][X]).comp (algebraMap _ _)
    have hψ (a : reesAlgebra I) : IsIntegral (reesAlgebra I)[X] (ψ a) := by
      obtain ⟨b, hb⟩ := (mem_lifts (f := algebraMap (reesAlgebra I) R[X]) _).mp <|
        (lifts_iff_coeff_lifts (ψ a)).mpr fun n ↦
          ⟨⟨_, reesAlgebra.monomial_coeff_mem a n⟩, (hφ a n).symm⟩
      rw [← hb]
      exact isIntegral_algebraMap
    obtain ⟨q, hq, hqf⟩ := hf
    have heval : (q.map ψ).eval (φ f) = 0 := by
      rw [eval_map]
      exact (hom_eval₂ q _ (φ : R[X] →+* R[X][X]) f).symm.trans (by rw [hqf, map_zero])
    have hφf : IsIntegral (reesAlgebra I)[X] (φ f) :=
      IsIntegral.of_aeval_monic_of_isIntegral_coeff (hq.map ψ)
        (natDegree_pos_of_eval₂_root (hq.map ψ).ne_zero (RingHom.id _) heval
          fun _ h ↦ h).ne' (heval ▸ isIntegral_zero)
        fun i ↦ by simpa only [coeff_map] using hψ (q.coeff i)
    simpa [hφ] using isIntegral_iff_isIntegral_coeff.mp hφf n
  · rw [← f.sum_monomial_eq, Polynomial.sum_def]
    exact IsIntegral.sum _ fun n _ ↦ hf n

end Ideal

end
