/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.ReesAlgebra

import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.Polynomial.IsIntegral
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic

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
* `Ideal.apply_mem_integralClosure_map_iff`: for a surjective ring homomorphism `f`, `f x` is
  integral over `I.map f` if and only if `x` satisfies an equation of integral dependence over `I`
  modulo the kernel of `f`.
* `Ideal.integralClosure_le_iff`: `I‾ ≤ J` if and only if every element integral over `I` lies
  in `J`.
* `Ideal.IsIntegralElem.map`, `Ideal.map_integralClosure_le`: integral equations persist along
  ring homomorphisms, so `I‾.map f ≤ (I.map f)‾`.
* `Ideal.le_integralClosure`, `Ideal.integralClosure_le_radical`: `I ≤ I‾ ≤ √I`.
* `Ideal.integralClosure_bot`: the integral closure of the zero ideal is the nilradical.
* `Ideal.mem_integralClosure_of_pow_mem_pow`: if `x ^ n ∈ I ^ n` with `n ≠ 0`, then `x ∈ I‾`.
* `Ideal.integralClosure_idem`: the integral closure of `I‾` is `I‾`.
* `Ideal.integralClosure_pow_mul_integralClosure_pow_le`, `Ideal.integralClosure_pow_le` and
  `Ideal.integralClosure_mul_integralClosure_le`: multiplicativity of integral closure.
* `Ideal.mem_integralClosure_reesAlgebra_iff`: the integral closure of `R[It]` in `R[t]` is
  `⊕ₙ (I ^ n)‾ tⁿ`.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Definition 1.1.1, Remark 1.1.3,
  Corollary 1.3.1, Remark 1.3.2 and Proposition 5.2.1.

## Related formalizations

Two earlier Lean formalizations use the same proof plan: compare integrality of `x` over `I` with
integrality of `x t` over `R[It]`, and obtain the ideal property from the integral closure of
`R[It]` in `R[t]`.

* PaperLib, in [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers)
  (Apache-2.0) at commit `91adefe6461210c45db016e24d90cbff62062886`.
  `PaperLib/RingTheory/Filtration/IntegralClosure.lean` defines `Ideal.integralClosureIdeal` through
  the Rees algebra and proves `Ideal.integralClosureIdeal_idem`.
  `PaperLib/RingTheory/IntegralClosure/Ideal.lean` proves
  `Ideal.isIntegralOverIdeal_iff_isIntegral_reesAlgebra`, `Ideal.integralClosureIdeal_le_radical`
  and `Ideal.integralClosureIdeal_mul_integralClosureIdeal_le`; the last is deduced, as here, from
  the inclusion with one closed factor and idempotence.
* The Resolution project,
  [CBirkbeck/resolutionOfSingularities](https://github.com/CBirkbeck/resolutionOfSingularities) at
  commit `35194a3ea0eb25d45fab281b61c0c5dab68ecfb7`. In
  `Desingularization/FunctorialResolution/`, the file
  `IntegralClosurePowers/IntegralClosureIdeal.lean` has `integralClosureIdeal` and
  `mem_integralClosureIdeal_iff`, and `JetTubes/ChartFittingNorms/ProductIdealNorms.lean` has
  idempotence, `integralClosure_integralClosureIdeal`.

Here the closure is instead defined as the span of the solutions of integral equations, and the
comparison with the Rees algebra is proved for every power `I ^ n`. Idempotence comes from scaling
the roots of an equation over `I‾`, where PaperLib uses transitivity of integrality through
`R[I‾t]`.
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

/-- The defining equation of `Ideal.integralClosure`. -/
theorem integralClosure_def : I.integralClosure = span {x | I.IsIntegralElem x} :=
  (rfl)

/-- The universal property of `Ideal.integralClosure`: it is the smallest ideal containing every
element integral over `I`. -/
theorem integralClosure_le_iff : I.integralClosure ≤ J ↔ ∀ x, I.IsIntegralElem x → x ∈ J :=
  span_le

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

/-- If `x tⁿ` is integral over the Rees algebra `R[It]`, then `x` is integral over `I ^ n`: keep
the coefficient of `t ^ (n * d)` in an integral equation of degree `d`. -/
private theorem isIntegralElem_pow_of_isIntegral_monomial {n : ℕ}
    (h : IsIntegral (reesAlgebra I) (monomial n x : R[X])) : (I ^ n).IsIntegralElem x := by
  cases subsingleton_or_nontrivial R
  · exact isIntegralElem_of_subsingleton _ _
  classical
  obtain ⟨q, hq, hqx⟩ := h
  set d := q.natDegree
  -- `a i` is the coefficient of `t ^ (n * (d - i))` in the coefficient of `X ^ i` of `q`.
  set a : ℕ → R := fun i ↦ ((q.coeff i : reesAlgebra I) : R[X]).coeff (n * (d - i)) with ha
  set p : R[X] := ofFn (d + 1) fun i ↦ a i
  have hpcoeff (i : ℕ) : p.coeff i = a i := by
    rcases lt_or_ge i (d + 1) with hi | hi
    · exact ofFn_coeff_eq_val_of_lt _ hi
    · rw [ofFn_coeff_eq_zero_of_ge _ hi]
      simp [ha, coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hi)]
  have had : a d = 1 := by simp [ha, d, hq.coeff_natDegree]
  have hpdeg : p.natDegree = d :=
    natDegree_eq_of_le_of_coeff_ne_zero (Nat.lt_succ_iff.mp (ofFn_natDegree_lt d.succ_pos _))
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
    rw [hpcoeff, ← Nat.sub_add_cancel hid, mul_add, coeff_mul_monomial]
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

/-- If `x ^ n ∈ I ^ n` for some `n ≠ 0`, then `x ∈ I‾`: `x` is a root of `X ^ n - x ^ n`. -/
theorem mem_integralClosure_of_pow_mem_pow {n : ℕ} (hn : n ≠ 0) (hx : x ^ n ∈ I ^ n) :
    x ∈ I.integralClosure := by
  rw [← pow_one I, mem_integralClosure_pow_iff_isIntegral_monomial]
  refine IsIntegral.of_pow (Nat.pos_of_ne_zero hn) ?_
  rw [monomial_pow, one_mul]
  exact isIntegral_algebraMap (x := (⟨_, reesAlgebra.monomial_mem.mpr hx⟩ : reesAlgebra I))

/-- Integral closure of ideals is monotone. -/
@[gcongr]
theorem integralClosure_mono (h : I ≤ J) : I.integralClosure ≤ J.integralClosure :=
  span_mono fun _ ⟨p, hp, hcoeff, hx⟩ ↦ ⟨p, hp, fun i ↦ pow_right_mono h _ (hcoeff i), hx⟩

/-- Integral equations persist along ring homomorphisms: if `x` is integral over `I`, then `f x`
is integral over `I.map f`. -/
theorem IsIntegralElem.map {S : Type*} [CommRing S] (f : R →+* S) (h : I.IsIntegralElem x) :
    (I.map f).IsIntegralElem (f x) := by
  cases subsingleton_or_nontrivial S
  · exact isIntegralElem_of_subsingleton _ _
  obtain ⟨p, hp, hcoeff, hpx⟩ := h
  refine ⟨p.map f, hp.map f, fun i ↦ ?_, ?_⟩
  · rw [coeff_map, hp.natDegree_map, ← Ideal.map_pow]
    exact mem_map_of_mem f (hcoeff i)
  · exact Polynomial.IsRoot.map f hpx

/-- The image of the integral closure lies in the integral closure of the image:
`I‾.map f ≤ (I.map f)‾`. -/
theorem map_integralClosure_le {S : Type*} [CommRing S] (f : R →+* S) (I : Ideal R) :
    I.integralClosure.map f ≤ (I.map f).integralClosure :=
  map_le_iff_le_comap.mpr fun _ hx ↦
    mem_integralClosure_iff.mpr ((mem_integralClosure_iff.mp hx).map f)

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

/-- The integral closure of the zero ideal is the nilradical. -/
@[simp]
theorem integralClosure_bot : (⊥ : Ideal R).integralClosure = nilradical R := by
  refine le_antisymm (integralClosure_le_radical ⊥) fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := mem_nilradical.mp hx
  exact mem_integralClosure_of_pow_mem_pow n.succ_ne_zero (by simp [pow_succ, hn])

/-- The integral closures of powers are multiplicative: `(I ^ m)‾ * (I ^ n)‾ ≤ (I ^ (m + n))‾`
(Huneke–Swanson, Remark 1.3.2 (4)). -/
theorem integralClosure_pow_mul_integralClosure_pow_le (I : Ideal R) (m n : ℕ) :
    (I ^ m).integralClosure * (I ^ n).integralClosure ≤ (I ^ (m + n)).integralClosure := by
  refine mul_le.mpr fun a ha b hb ↦ ?_
  rw [mem_integralClosure_pow_iff_isIntegral_monomial] at ha hb ⊢
  simpa [monomial_mul_monomial] using ha.mul hb

/-- `I ^ m * (I ^ n)‾ ≤ (I ^ (m + n))‾`. -/
theorem pow_mul_integralClosure_pow_le (I : Ideal R) (m n : ℕ) :
    I ^ m * (I ^ n).integralClosure ≤ (I ^ (m + n)).integralClosure :=
  (mul_mono_left (le_integralClosure _)).trans
    (integralClosure_pow_mul_integralClosure_pow_le I m n)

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
theorem integralClosure_mul_integralClosure_le (I J : Ideal R) :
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
  · -- Substitute `t ↦ t Y`: `f (t Y) = ∑ fₙ tⁿ Yⁿ` is integral over `R[It][Y]`, so each of its
    -- coefficients `fₙ tⁿ` is integral over `R[It]`.
    let φ : R[X] →ₐ[R] R[X][X] := aeval (C X * X)
    let ψ : reesAlgebra I →+* R[X][X] := (φ : R[X] →+* R[X][X]).comp (algebraMap _ _)
    have hψ (a : reesAlgebra I) : IsIntegral (reesAlgebra I)[X] (ψ a) := by
      obtain ⟨b, hb⟩ := (mem_lifts (f := algebraMap (reesAlgebra I) R[X]) _).mp <|
        (lifts_iff_coeff_lifts (ψ a)).mpr fun n ↦
          ⟨⟨_, reesAlgebra.monomial_coeff_mem a n⟩, (coeff_aeval_C_X_mul_Y _ n).symm⟩
      rw [← hb]
      exact isIntegral_algebraMap
    -- Pass `ψ.toAlgebra` explicitly: the instance on `R[X][X]` found by synthesis is through `C`.
    have hφf : IsIntegral (reesAlgebra I)[X] (φ f) :=
      @TauCeti.isIntegral_trans_common _ _ _ _ _ _ _ ψ.toAlgebra hψ _
        (RingHom.IsIntegralElem.map hf φ.toRingHom)
    simpa [φ] using isIntegral_iff_isIntegral_coeff.mp hφf n
  · rw [← f.sum_monomial_eq, Polynomial.sum_def]
    exact IsIntegral.sum _ fun n _ ↦ hf n

/-- Integrality over the image of an ideal under a surjective ring homomorphism `f` is an
equation of integral dependence holding modulo the kernel: `f x` is integral over `I.map f` if
and only if some monic `p` whose coefficient of `X ^ i` lies in `I ^ (natDegree - i)` has
`f (p.eval x) = 0`. -/
theorem apply_mem_integralClosure_map_iff {S : Type*} [CommRing S] {f : R →+* S}
    (hf : Function.Surjective f) :
    f x ∈ (I.map f).integralClosure ↔
      ∃ p : R[X], p.Monic ∧ (∀ i, p.coeff i ∈ I ^ (p.natDegree - i)) ∧ f (p.eval x) = 0 := by
  rw [mem_integralClosure_iff, isIntegralElem_iff]
  constructor
  · rintro ⟨q, hq, hqI, hqx⟩
    cases subsingleton_or_nontrivial R
    · exact ⟨1, monic_one, fun i ↦ by simp, by simp [Subsingleton.elim (eval x 1) 0]⟩
    -- Lift the coefficients of `q` below the leading one to `aᵢ ∈ I ^ (d - i)`.
    set d := q.natDegree
    have hlift (i : Fin d) : ∃ a ∈ I ^ (d - i), f a = q.coeff i := by
      rw [← mem_map_iff_of_surjective f hf, Ideal.map_pow]
      exact hqI i
    choose a ha hfa using hlift
    refine ⟨TauCeti.Polynomial.monicOfCoeff a, TauCeti.Polynomial.monic_monicOfCoeff a,
      fun i ↦ ?_, ?_⟩
    · rw [TauCeti.Polynomial.natDegree_monicOfCoeff]
      rcases lt_trichotomy i d with hi | rfl | hi
      · simpa [TauCeti.Polynomial.coeff_monicOfCoeff a ⟨i, hi⟩] using ha ⟨i, hi⟩
      · simp
      · rw [coeff_eq_zero_of_natDegree_lt (by rwa [TauCeti.Polynomial.natDegree_monicOfCoeff])]
        exact zero_mem _
    · -- `f` maps `TauCeti.Polynomial.monicOfCoeff a` to `q`
      have hmap : (TauCeti.Polynomial.monicOfCoeff a).map f = q := by
        rw [TauCeti.Polynomial.map_monicOfCoeff]
        simpa [hfa] using TauCeti.Polynomial.monicOfCoeff_coeff hq rfl
      rw [← eval₂_hom, ← eval_map, hmap, hqx]
  · rintro ⟨p, hp, hpI, hpx⟩
    cases subsingleton_or_nontrivial S
    · exact isIntegralElem_iff.mp (isIntegralElem_of_subsingleton _ _)
    refine ⟨p.map f, hp.map f, fun i ↦ ?_, ?_⟩
    · rw [coeff_map, hp.natDegree_map, ← Ideal.map_pow]
      exact mem_map_of_mem f (hpI i)
    · rw [eval_map, eval₂_hom, hpx]

end Ideal

end
