/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.InternalComul
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PrincipalSpecialization
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.GeneratingSeries
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Log.Basic

/-!
# The principal specialization in two parameters

Let `R` be a commutative ring. This file defines the value `ps_(q,t)(f)` of a symmetric function `f`
at the alphabet of all products `q^i t^j` with `i, j ≥ 0`, as a power series in `q` and `t` over
`R`. In plethystic notation it is `f[1 / ((1 - q)(1 - t))]`. Since the internal coproduct of a
symmetric function evaluates it at the products of the letters of two alphabets, `ps_(q,t)` is the
internal coproduct followed by the stable principal specializations at `1, q, q², …` and at
`1, t, t², …` of the two tensor factors.

It is an algebra homomorphism with

* `ps_(q,t)(p_n) (1 - q^n)(1 - t^n) = 1` for `n ≥ 1`, and
* `ps_(q,t)(h_n) = ∑_(μ ⊢ n) ps_q(s_μ) ps_t(s_μ)`, by the Cauchy identity.

The generating series of the `ps_(q,t)(h_n)` is therefore both an infinite product and an
exponential:

`∑ₙ ps_(q,t)(h_n) zⁿ = ∏_(i,j ≥ 0) (1 - q^i t^j z)⁻¹ = exp (∑_(n ≥ 1) zⁿ / (n (1 - q^n)(1 - t^n)))`,

the second equality over a `ℚ`-algebra. The product converges coefficientwise, for any topology on
`R`: modulo `q^d` and `t^d` the factors with `i ≥ d` or `j ≥ d` are `1`, and the alphabet of the
`q^i t^j` is that of the `d²` products with `i, j < d`.

The variables `q` and `t` are `MvPowerSeries.X 0` and `MvPowerSeries.X 1` in
`MvPowerSeries (Fin 2) R`, and the series in `z` have their coefficients in this ring.

## Main definitions

* `TauCeti.SymmetricFunction.doublePrincipalSpecialization R`: the algebra homomorphism `ps_(q,t)`.

## Main results

* `TauCeti.SymmetricFunction.doublePrincipalSpecialization_of_stableHsymm`,
  `TauCeti.SymmetricFunction.doublePrincipalSpecialization_of_stablePsum_mul`: the values on the
  complete homogeneous symmetric functions and on the power sums.
* `TauCeti.SymmetricFunction.hasProd_one_sub_doublePrincipalSpecialization`,
  `TauCeti.SymmetricFunction.mk_doublePrincipalSpecialization_mul_tprod`: the product formula.
* `TauCeti.SymmetricFunction.mk_doublePrincipalSpecialization_eq_subst_exp`: the exponential
  formula.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999, §7.23,
  the proof of Corollary 7.23.9.
* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 2, Example 5 and Section 4.
-/

public section

open MvPolynomial TensorProduct

namespace TauCeti

namespace SymmetricFunction

variable (R : Type*) [CommRing R]

/-- The stable principal specialization `f ↦ f(1, x, x², …)` at the variable `x = X i` of
`R⟦q, t⟧`. -/
private noncomputable def principalAt (i : Fin 2) :
    SymmetricFunction R →ₐ[R] MvPowerSeries (Fin 2) R :=
  (PowerSeries.substAlgHom (PowerSeries.HasSubst.X i)).comp (stablePrincipalSpecialization R)

/-- **The principal specialization in two parameters** `ps_(q,t)(f) = f(q^i t^j : i, j ≥ 0)`, an
algebra homomorphism from the symmetric functions to the power series in `q = X 0` and `t = X 1`:
the internal coproduct, followed by the stable principal specializations in `q` and in `t` of the
two tensor factors. -/
noncomputable def doublePrincipalSpecialization :
    SymmetricFunction R →ₐ[R] MvPowerSeries (Fin 2) R :=
  (Algebra.TensorProduct.productMap (principalAt R 0) (principalAt R 1)).comp (internalComul R)

variable {R}

private theorem principalAt_apply (i : Fin 2) (f : SymmetricFunction R) :
    principalAt R i f =
      (stablePrincipalSpecialization R f).subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) := by
  rw [principalAt, AlgHom.comp_apply, PowerSeries.coe_substAlgHom]

private theorem doublePrincipalSpecialization_apply (f : SymmetricFunction R) :
    doublePrincipalSpecialization R f =
      Algebra.TensorProduct.productMap (principalAt R 0) (principalAt R 1) (internalComul R f) :=
  (rfl)

/-- **The value on `h_n`**: `ps_(q,t)(h_n) = ∑_(μ ⊢ n) ps_q(s_μ) ps_t(s_μ)`, by the Cauchy
identity. -/
theorem doublePrincipalSpecialization_of_stableHsymm (n : ℕ) :
    doublePrincipalSpecialization R (DirectSum.of _ n (stableHsymm R n)) =
      ∑ μ : n.Partition,
        (stablePrincipalSpecialization R (DirectSum.of _ n (stableSchur R μ))).subst
            (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) *
          (stablePrincipalSpecialization R (DirectSum.of _ n (stableSchur R μ))).subst
            (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) R) := by
  simp [doublePrincipalSpecialization_apply, internalComul_of_stableHsymm, map_lof_stableCauchy,
    principalAt_apply]

/-- **The value on `p_n`**: `ps_(q,t)(p_n) (1 - q^n)(1 - t^n) = 1` for `n ≥ 1`. -/
theorem doublePrincipalSpecialization_of_stablePsum_mul {n : ℕ} (hn : n ≠ 0) :
    doublePrincipalSpecialization R (DirectSum.of _ n (stablePsum R hn)) *
      ((1 - MvPowerSeries.X 0 ^ n) * (1 - MvPowerSeries.X 1 ^ n)) = 1 := by
  have h (i : Fin 2) : principalAt R i (DirectSum.of _ n (stablePsum R hn)) *
      (1 - MvPowerSeries.X i ^ n) = 1 := by
    have h := congrArg (PowerSeries.substAlgHom (S := R) (PowerSeries.HasSubst.X i))
      (stablePrincipalSpecialization_of_stablePsum_mul (R := R) hn)
    simpa only [map_mul, map_sub, map_one, map_pow, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X (PowerSeries.HasSubst.X i), ← principalAt_apply] using h
  rw [doublePrincipalSpecialization_apply, internalComul_of_stablePsum hn,
    Algebra.TensorProduct.productMap_apply_tmul, mul_mul_mul_comm, h, h, one_mul]

/-! ### The product formula -/

/-- Modulo `(X i)^d`, the stable principal specialization at `X i` is the evaluation at the finite
alphabet `1, X i, …, (X i)^(d-1)`. -/
private theorem X_pow_dvd_principalAt_sub (i : Fin 2) (d : ℕ) (f : SymmetricFunction R) :
    MvPowerSeries.X i ^ d ∣ principalAt R i f -
      aeval (fun j : Fin d => (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) ^ (j : ℕ))
        (specialization R d f) := by
  have hX := PowerSeries.HasSubst.X (S := R) i
  have h : (PowerSeries.X : PowerSeries R) ^ d ∣ stablePrincipalSpecialization R f -
      (aeval (fun j : Fin d => (Polynomial.X : Polynomial R) ^ (j : ℕ)) (specialization R d f) :
        Polynomial R) := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun k hk => ?_
    rw [map_sub, coeff_stablePrincipalSpecialization f hk, Polynomial.coeff_coe, sub_self]
  have h' := map_dvd (PowerSeries.substAlgHom (R := R) hX) h
  simpa only [map_pow, map_sub, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hX,
    PowerSeries.subst_coe hX, comp_aeval_apply, Polynomial.aeval_X, ← principalAt_apply] using h'

variable {J : Ideal (MvPowerSeries (Fin 2) R)} {d : ℕ}

/-- Modulo `q^d` and `t^d`, the value `ps_(q,t)(h_n)` is `h_n` of the `d²` products `q^i t^j` with
`i, j < d`. -/
private theorem mk_doublePrincipalSpecialization_of_stableHsymm
    (hJ : ∀ i : Fin 2, MvPowerSeries.X i ^ d ∈ J) (n : ℕ) :
    Ideal.Quotient.mk J (doublePrincipalSpecialization R (DirectSum.of _ n (stableHsymm R n))) =
      Ideal.Quotient.mk J (aeval (fun p : Fin d × Fin d =>
        (MvPowerSeries.X 0 ^ (p.1 : ℕ) * MvPowerSeries.X 1 ^ (p.2 : ℕ) :
          MvPowerSeries (Fin 2) R)) (hsymm (Fin d × Fin d) R n)) := by
  let ev : MvPolynomial (Fin d ⊕ Fin d) R →ₐ[R] MvPowerSeries (Fin 2) R :=
    aeval (Sum.elim (fun j => MvPowerSeries.X 0 ^ (j : ℕ)) fun j => MvPowerSeries.X 1 ^ (j : ℕ))
  have hmk (i : Fin 2) (f : SymmetricFunction R) : Ideal.Quotient.mk J (principalAt R i f) =
      Ideal.Quotient.mk J (aeval (fun j : Fin d =>
        (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) ^ (j : ℕ)) (specialization R d f)) :=
    Ideal.Quotient.eq.mpr (Ideal.mem_of_dvd _ (X_pow_dvd_principalAt_sub i d f) (hJ i))
  have h : (Ideal.Quotient.mkₐ R J).comp
      (Algebra.TensorProduct.productMap (principalAt R 0) (principalAt R 1)) =
        ((Ideal.Quotient.mkₐ R J).comp ev).comp (splitSpecialization R d d) :=
    Algebra.TensorProduct.ext' fun f g => by
      simp [ev, hmk, aeval_rename, Function.comp_def]
  have h' := DFunLike.congr_fun h (internalComul R (DirectSum.of _ n (stableHsymm R n)))
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h'
  rw [doublePrincipalSpecialization_apply, h', internalComul_of_stableHsymm,
    splitSpecialization_map_lof_stableCauchy, comp_aeval_apply]
  simp [ev]

/-- Modulo `q^d` and `t^d`, the series `∑ₙ ps_(q,t)(h_n) zⁿ` is inverse to every finite product of
the factors `1 - q^i t^j z` that contains all those with `i, j < d`. -/
private theorem map_mk_mul_prod_eq_one (hJ : ∀ i : Fin 2, MvPowerSeries.X i ^ d ∈ J)
    {s : Finset (ℕ × ℕ)} (hs : Finset.range d ×ˢ Finset.range d ⊆ s) :
    PowerSeries.map (Ideal.Quotient.mk J)
      (PowerSeries.mk (fun n =>
          doublePrincipalSpecialization R (DirectSum.of _ n (stableHsymm R n))) *
        ∏ p ∈ s, (1 - PowerSeries.C (MvPowerSeries.X 0 ^ p.1 * MvPowerSeries.X 1 ^ p.2) *
          PowerSeries.X)) = 1 := by
  have hfin := congrArg (PowerSeries.map (Ideal.Quotient.mk J))
    (mk_aeval_hsymm_mul_prod_one_sub_C_mul_X (R := R) fun p : Fin d × Fin d =>
      (MvPowerSeries.X 0 ^ (p.1 : ℕ) * MvPowerSeries.X 1 ^ (p.2 : ℕ) : MvPowerSeries (Fin 2) R))
  rw [map_mul, map_one] at hfin
  rw [map_mul, ← hfin]
  congr 1
  · ext n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk,
      mk_doublePrincipalSpecialization_of_stableHsymm hJ]
  · -- the factors outside the box are `1` modulo `J`
    rw [map_prod, map_prod, ← Finset.prod_subset hs, Finset.prod_product, Fintype.prod_prod_type,
      Finset.prod_range]
    · simp only [Finset.prod_range]
    intro p _ hp
    have hmem : (MvPowerSeries.X 0 ^ p.1 * MvPowerSeries.X 1 ^ p.2 : MvPowerSeries (Fin 2) R) ∈
        J := by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hp
      obtain hp | hp := hp
      · exact J.mul_mem_right _ (J.mem_of_dvd (pow_dvd_pow _ hp) (hJ 0))
      · exact J.mul_mem_left _ (J.mem_of_dvd (pow_dvd_pow _ hp) (hJ 1))
    rw [map_sub, map_one, map_mul, PowerSeries.map_C, Ideal.Quotient.eq_zero_iff_mem.mpr hmem,
      map_zero, zero_mul, sub_zero]

/-- The coefficients in degrees `e` with `e 0 < d` and `e 1 < d` vanish on the ideal
`(q^d, t^d)`. -/
private theorem coeff_eq_zero_of_mem_span {e : Fin 2 →₀ ℕ} (he : ∀ i, e i < d)
    {x : MvPowerSeries (Fin 2) R}
    (hx : x ∈ Ideal.span (Set.range fun i : Fin 2 => MvPowerSeries.X i ^ d)) :
    MvPowerSeries.coeff e x = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hx
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    MvPowerSeries.X_pow_dvd_iff.mp (dvd_mul_left _ (c i)) e (he i)

/-- The generating series of the `ps_(q,t)(h_n)` has constant coefficient `1`. -/
private theorem constantCoeff_mk_doublePrincipalSpecialization :
    PowerSeries.constantCoeff (PowerSeries.mk fun n =>
      doublePrincipalSpecialization R (DirectSum.of _ n (stableHsymm R n))) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, stableHsymm_zero,
    of_stableSymmetricOne, map_one]

section Topology

open Filter
open scoped PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology

variable [TopologicalSpace R]

variable (R) in
/-- **The product `∏_(i,j ≥ 0) (1 - q^i t^j z)` converges coefficientwise** in `R⟦q, t⟧⟦z⟧`, for any
topology on `R`, to the inverse of the series `∑ₙ ps_(q,t)(h_n) zⁿ`. -/
theorem hasProd_one_sub_doublePrincipalSpecialization :
    HasProd (fun p : ℕ × ℕ => 1 -
        PowerSeries.C (MvPowerSeries.X 0 ^ p.1 * MvPowerSeries.X 1 ^ p.2 :
          MvPowerSeries (Fin 2) R) * PowerSeries.X)
      (PowerSeries.invOfUnit (PowerSeries.mk fun n =>
        doublePrincipalSpecialization R (DirectSum.of _ n (stableHsymm R n))) 1) := by
  set H : PowerSeries (MvPowerSeries (Fin 2) R) := PowerSeries.mk fun n =>
    doublePrincipalSpecialization R (DirectSum.of _ n (stableHsymm R n))
  have hinv : H * PowerSeries.invOfUnit H 1 = 1 :=
    PowerSeries.mul_invOfUnit H 1 constantCoeff_mk_doublePrincipalSpecialization
  rw [HasProd, SummationFilter.unconditional_filter,
    PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  refine fun n => (MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto _ _ _).mpr fun e => ?_
  -- the coefficient at `q^(e 0) t^(e 1) zⁿ` is constant once the box of side `d` is included
  let d := e 0 + e 1 + 1
  let J := Ideal.span (Set.range fun i : Fin 2 => (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) ^ d)
  have hJ (i : Fin 2) : MvPowerSeries.X i ^ d ∈ J := Ideal.subset_span ⟨i, rfl⟩
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop
    (Finset.range d ×ˢ Finset.range d)).mono fun s hs => ?_)
  have hprod := (map_mk_mul_prod_eq_one hJ hs).trans
    (by rw [hinv, map_one] : _ = PowerSeries.map (Ideal.Quotient.mk J)
      (H * PowerSeries.invOfUnit H 1))
  rw [map_mul, map_mul _ H] at hprod
  have hunit : IsUnit (PowerSeries.map (Ideal.Quotient.mk J) H) :=
    (IsUnit.of_mul_eq_one _ hinv).map _
  have hcoeff := congrArg (PowerSeries.coeff n) (hunit.mul_left_cancel hprod)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, Ideal.Quotient.eq] at hcoeff
  rw [eq_comm, ← sub_eq_zero, ← map_sub]
  have he : ∀ i, e i < d := Fin.forall_fin_two.mpr ⟨by omega, by omega⟩
  exact coeff_eq_zero_of_mem_span he hcoeff

/-- **The product formula**: `(∑ₙ ps_(q,t)(h_n) zⁿ) ∏_(i,j ≥ 0) (1 - q^i t^j z) = 1`. -/
theorem mk_doublePrincipalSpecialization_mul_tprod [T2Space R] :
    PowerSeries.mk (fun n =>
        doublePrincipalSpecialization R (DirectSum.of _ n (stableHsymm R n))) *
      ∏' p : ℕ × ℕ, (1 - PowerSeries.C (MvPowerSeries.X 0 ^ p.1 * MvPowerSeries.X 1 ^ p.2) *
        PowerSeries.X) = 1 := by
  rw [(hasProd_one_sub_doublePrincipalSpecialization R).tprod_eq]
  exact PowerSeries.mul_invOfUnit _ 1 constantCoeff_mk_doublePrincipalSpecialization

end Topology

/-! ### The exponential formula -/

/-- **The exponential formula**: over a `ℚ`-algebra,
`∑ₙ ps_(q,t)(h_n) zⁿ = exp (∑_(n ≥ 1) zⁿ / (n (1 - q^n)(1 - t^n)))`. The term for `n = 0` of the
series in the exponent is `0`, since `(0 : ℚ)⁻¹ = 0`. -/
theorem mk_doublePrincipalSpecialization_eq_subst_exp [Algebra ℚ R] :
    PowerSeries.mk (fun n =>
        doublePrincipalSpecialization R (DirectSum.of _ n (stableHsymm R n))) =
      (PowerSeries.exp R).subst (PowerSeries.mk fun n => algebraMap ℚ R (n : ℚ)⁻¹ •
        Ring.inverse ((1 - MvPowerSeries.X 0 ^ n) * (1 - MvPowerSeries.X 1 ^ n) :
          MvPowerSeries (Fin 2) R)) := by
  let : Algebra ℚ (SymmetricFunction R) := Algebra.compHom _ (algebraMap ℚ R)
  have hsubst : PowerSeries.HasSubst (PowerSeries.mk fun k =>
      algebraMap ℚ R (k : ℚ)⁻¹ • psumOrZero R k : PowerSeries (SymmetricFunction R)) :=
    .of_constantCoeff_zero' (by simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply])
  have h := congrArg (PowerSeries.map (doublePrincipalSpecialization R).toRingHom)
    (hsymmSeries_eq_subst_exp (R := R))
  rw [PowerSeries.subst_exp_algebraMap hsubst, PowerSeries.map_subst_exp _ hsubst] at h
  have hexp : PowerSeries.map (doublePrincipalSpecialization R).toRingHom (PowerSeries.mk fun k =>
      algebraMap ℚ R (k : ℚ)⁻¹ • psumOrZero R k) = PowerSeries.mk fun n =>
        algebraMap ℚ R (n : ℚ)⁻¹ • Ring.inverse ((1 - MvPowerSeries.X 0 ^ n) *
          (1 - MvPowerSeries.X 1 ^ n) : MvPowerSeries (Fin 2) R) := by
    ext1 n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hval := doublePrincipalSpecialization_of_stablePsum_mul (R := R) hn
      simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk, psumOrZero_of_ne_zero R hn,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul]
      rw [(Ring.eq_mul_inverse_iff_mul_eq _ 1 _ (IsUnit.of_mul_eq_one_right _ hval)).mpr hval,
        one_mul]
  rw [hexp] at h
  rw [PowerSeries.subst_exp_algebraMap (.of_constantCoeff_zero' (by
    simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply])), ← h]
  ext1 n
  simp

end SymmetricFunction

end TauCeti
