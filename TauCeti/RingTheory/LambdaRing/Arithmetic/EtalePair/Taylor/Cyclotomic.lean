/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Taylor.Equalizer
import TauCeti.Algebra.Regular.Basic
import TauCeti.Data.Nat.Factorization.Cofactor
import TauCeti.RingTheory.AdjoinRoot.RegularSequence
import TauCeti.RingTheory.LambdaRing.Arithmetic.EtalePair.Taylor.Local
import TauCeti.RingTheory.Polynomial.Cyclotomic.AdicCompletion
import TauCeti.RingTheory.Polynomial.Cyclotomic.TaylorProduct
import TauCeti.RingTheory.PowerSeries.Dvd

/-!
# The Taylor equalizer modulo a cyclotomic polynomial

Let `(A, R)` be a pair of a perfectly covered `Λ`-ring and an étale algebra. Its Taylor equalizer
`H_{R/A}` (`TauCeti.EtaleLambdaPair.taylorEqualizer`), which models the relative Habiro ring,
contains the element `q` (`TauCeti.EtaleLambdaPair.taylorEqualizer.q`) with components
`ζ_n + (q - ζ_n)`. So the component of order `n` of `Φ_d(q)` is `Φ_d(ζ_n + (q - ζ_n))`.

This file shows that for every order `d ≥ 1` the element `Φ_d(q)` is a nonzerodivisor, and that the
multiples of `Φ_d(q)` are the elements `f` with `f_d(0) = 0`, the value of the component of order
`d` at `q = ζ_d`. So `f ↦ f_d(0)` embeds `H_{R/A} / (Φ_d(q))` into `R^(d)[X]/(Φ_d)`.

For the divisibility, let `f_d(0) = 0`, let `p` be a prime and `m` an order, and write `m = p ^ v e`
with `e` prime to `p`. The components of orders `p ^ w e` of `f` come from one element `x` of the
completion of `(R^(e))^_p[q]` at all cyclotomic polynomials, and `x` vanishes at `q = ζ_d`: either
`d` is one of the orders `p ^ w e`, or `x` can be chosen to vanish outside them. So `Φ_d` divides
`x`, hence the component of order `m` of `f` over the `p`-adic completion of `R^(m)`, and this
divisibility can be tested there
(`AdjoinRoot.taylor_root_cyclotomic_dvd_of_forall_adicCompletion`). Finally the quotients of the
components are glued, since `Φ_d(q)` divides `q ^ d - 1`, which is regular on the rings where they
are compared.

## Main results

* `TauCeti.EtaleLambdaPair.taylorEqualizer.isRegular_q_pow_sub_one`,
  `TauCeti.EtaleLambdaPair.taylorEqualizer.isRegular_aeval_q_cyclotomic`: `q ^ n - 1` and `Φ_d(q)`
  are nonzerodivisors.
* `TauCeti.EtaleLambdaPair.taylorEqualizer.taylor_aeval_q_cyclotomic`: the components of `Φ_d(q)`.
* `TauCeti.EtaleLambdaPair.taylorEqualizer.aeval_q_cyclotomic_dvd_iff`: the multiples of `Φ_d(q)`
  are the elements with `f_d(0) = 0`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §2.2, proof of
  Lemma 2.12, p. 18. The proofs here use only the gluing equations.
-/

public section

noncomputable section

open Polynomial

universe u

namespace TauCeti.EtaleLambdaPair.taylorEqualizer

variable (P : EtaleLambdaPair.{u, u})

/-- `q ^ n - 1` is a nonzerodivisor of the Taylor equalizer for every `n ≠ 0`. -/
theorem isRegular_q_pow_sub_one {n : ℕ} (hn : n ≠ 0) : IsRegular (q P ^ n - 1) := by
  refine isRegular_iff_mem_nonZeroDivisors.2 <| mem_nonZeroDivisors_of_injective
    (f := P.taylorEqualizer.val) Subtype.val_injective ?_
  rw [← isRegular_iff_mem_nonZeroDivisors]
  convert TaylorProduct.isRegular_pi_X_add_C_root_pow_sub_one P.Twist hn using 1
  funext m
  rw [← taylor_q, ← map_pow, ← map_one (taylor (P := P) m), ← map_sub, taylor_apply,
    Subalgebra.val_apply]

/-- `Φ_d(q)` divides `q ^ d - 1`. -/
private theorem aeval_q_cyclotomic_dvd (d : ℕ) :
    aeval (q P) (cyclotomic d P.base) ∣ q P ^ d - 1 := by
  simpa using map_dvd (aeval (q P)) (cyclotomic.dvd_X_pow_sub_one d P.base)

/-- `Φ_d(q)` is a nonzerodivisor of the Taylor equalizer for every `d ≠ 0`. -/
theorem isRegular_aeval_q_cyclotomic {d : ℕ} (hd : d ≠ 0) :
    IsRegular (aeval (q P) (cyclotomic d P.base)) := by
  obtain ⟨c, hc⟩ := aeval_q_cyclotomic_dvd P d
  exact (isRegular_mul_iff.1 (hc ▸ isRegular_q_pow_sub_one P hd)).1

/-- The component of order `n` of `Φ_d(q)` is `Φ_d(ζ_n + (q - ζ_n))`. -/
@[simp]
theorem taylor_aeval_q_cyclotomic (d : ℕ) (n : ℕ+) :
    taylor n (aeval (q P) (cyclotomic d P.base)) =
      ((cyclotomic d (AdjoinRoot (cyclotomic n (P.Twist n)))).taylor (AdjoinRoot.root _) :
        PowerSeries (AdjoinRoot (cyclotomic n (P.Twist n)))) := by
  have h : aeval (q P) (cyclotomic d P.base) =
      ofCycloCompletion P (CycloCompletion.fromPoly P.base _ (cyclotomic d P.base)) := by
    simpa using aeval_algHom_apply
      ((ofCycloCompletion P).comp (CycloCompletion.fromPoly P.base _)) X (cyclotomic d P.base)
  rw [h, taylor_ofCycloCompletion, CycloCompletion.taylorAt_fromPoly, map_cyclotomic]

/-- The image of `Φ_d(q)` in every ring `T_{p,m}` where the components are compared is left
regular, since it divides the image of `q ^ d - 1`. -/
private theorem isLeftRegular_taylorExtend_taylor_aeval_q_cyclotomic (d : ℕ+) (p : ℕ)
    {m n : ℕ+} (h : (n : ℕ) = p * m) :
    IsLeftRegular (P.taylorExtend p h (taylor m (aeval (q P) (cyclotomic d P.base)))) := by
  have hreg : IsRegular (P.taylorExtend p h (taylor m (q P ^ (d : ℕ) - 1))) := by
    have h := PowerSeries.isRegular_X_add_C_pow_sub_one (n := d)
      (c := cyclotomicTransition (P.TwistCompletion p m) (Dvd.intro_left p h.symm)
        (AdjoinRoot.root (cyclotomic (m : ℕ) _)))
      (by rw [← map_pow, root_adjoinRoot_cyclotomic_pow_mul_eq_one, map_one])
      ((cyclotomic.monic _ _).isRegular_natCast_adjoinRoot (mul_ne_zero m.ne_zero d.ne_zero))
      (dvd_mul_left _ _)
    simpa using h
  exact IsLeftRegular.of_dvd hreg.left (map_dvd _ (map_dvd _ (aeval_q_cyclotomic_dvd P d)))

variable {P}

/-- Let `f` be an element of the Taylor equalizer with `f_d(0) = 0`, let `p` be a prime and `m` an
order. Over the `p`-adic completion of `R^(m)` the component of order `m` of `f` is divisible by
`Φ_d(q)`. -/
private theorem taylor_root_cyclotomic_dvd_map_taylor {d : ℕ+} {f : P.taylorEqualizer}
    (hf : PowerSeries.constantCoeff (taylor d f) = 0) (p : ℕ) [hp : Fact p.Prime] (m : ℕ+) :
    letI B := AdjoinRoot (cyclotomic (m : ℕ) (P.TwistCompletion p m))
    ((cyclotomic d B).taylor (AdjoinRoot.root _) : PowerSeries B) ∣
      PowerSeries.map (AdjoinRoot.map (algebraMap (P.Twist m) (P.TwistCompletion p m)) _ _
        (map_cyclotomic (m : ℕ) _).symm.dvd) (taylor m f) := by
  obtain ⟨v, e, he, h⟩ := m.exists_eq_pow_mul_and_not_dvd hp.out.ne_one
  obtain ⟨x, hx, hx0⟩ := exists_taylorAt_eq_taylorLocal p f.property he
  -- The element `x` vanishes at `q = ζ_d`, so it is a multiple of `Φ_d`.
  have hd : PowerSeries.constantCoeff (CycloCompletion.taylorAt d.pos _
      (aeval_root_cyclotomic (P.TwistCompletion p e) (P.TwistCompletion p e) (d : ℕ)) x) = 0 := by
    by_cases hd : ∃ w, (d : ℕ) = p ^ w * e
    · obtain ⟨w, hw⟩ := hd
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply] at hf ⊢
      rw [hx w d hw, coeff_taylorLocal, ← taylor_apply, hf, map_zero]
    · rw [hx0 d hd, map_zero]
  rw [CycloCompletion.constantCoeff_taylorAt, CycloCompletion.evalRoot_root_eq_zero_iff_dvd] at hd
  obtain ⟨y, rfl⟩ := hd
  -- Untwist the divisibility of the image under the local Taylor map.
  let ε : P.TwistCompletion p e →+* P.TwistCompletion p m := (P.twistFrobeniusEquiv p h).symm
  let j := AdjoinRoot.map ε _ _ (map_cyclotomic (m : ℕ) ε).symm.dvd
  have hj : j.comp (P.taylorLocalCoeff p h) = AdjoinRoot.map
      (algebraMap (P.Twist m) (P.TwistCompletion p m)) _ _
        (map_cyclotomic (m : ℕ) _).symm.dvd := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun x ↦ ?_) ?_
    · simp [j, ε]
    · simp [j]
  have key := congrArg (PowerSeries.map j) (hx v m h)
  simp only [taylorLocal_apply, ← RingHom.comp_apply, ← PowerSeries.map_comp, hj] at key
  simp only [map_mul, CycloCompletion.taylorAt_fromPoly] at key
  rw [taylor_apply, ← key]
  refine Dvd.intro _ (congrArg (· * _) ?_)
  rw [← polynomial_map_coe, map_taylor, map_cyclotomic, map_cyclotomic, AdjoinRoot.map_root]

/-- **Divisibility by `Φ_d(q)`.** The elements of the Taylor equalizer whose component of order `d`
vanishes at `q = ζ_d` are the multiples of `Φ_d(q)`. -/
theorem aeval_q_cyclotomic_dvd_iff {d : ℕ+} {f : P.taylorEqualizer} :
    aeval (q P) (cyclotomic d P.base) ∣ f ↔ PowerSeries.constantCoeff (taylor d f) = 0 := by
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [hg, map_mul, map_mul, taylor_aeval_q_cyclotomic,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coe, taylor_coeff_zero,
      ← map_cyclotomic (d : ℕ) (AdjoinRoot.of (cyclotomic (d : ℕ) (P.Twist d))),
      (AdjoinRoot.isRoot_root _).eq_zero, zero_mul]
  refine (dvd_iff_forall_taylor_dvd fun p _ m n hn ↦
    isLeftRegular_taylorExtend_taylor_aeval_q_cyclotomic P d p hn).2 fun m ↦ ?_
  rw [taylor_aeval_q_cyclotomic]
  refine AdjoinRoot.taylor_root_cyclotomic_dvd_of_forall_adicCompletion (fun hm ↦ ?_) fun p ↦ ?_
  · obtain rfl : d = m := PNat.eq hm
    exact h
  · have : Fact (p : ℕ).Prime := ⟨p.property⟩
    exact taylor_root_cyclotomic_dvd_map_taylor h p m

end TauCeti.EtaleLambdaPair.taylorEqualizer
