/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.FormalFlow
public import TauCeti.RingTheory.KoszulComplex.Twist
public import TauCeti.RingTheory.PowerSeries.Derivation.MapCoeffs
public import TauCeti.RingTheory.PowerSeries.Operator
public import TauCeti.RingTheory.QCalculus.Framing.Basic
public import Mathlib.RingTheory.PowerSeries.Log
import TauCeti.Combinatorics.Enumerative.ExponentialFormula.StirlingFirst
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The framed `q`-derivatives over a `ℚ`-algebra

Let `S` be a commutative `ℚ`-algebra over `A`, let `T_i ∈ S`, and let `∂_i` be commuting
`A`-derivations of `S` with `∂_i T_j = δ_ij`. Put `h = X` and `q = 1 + h` in `A⟦X⟧`.

For a single derivation `D` and `t ∈ S` with `D t = 1`, the formal Taylor expansion along `D`,
evaluated at the displacement `h t`, is an `A⟦X⟧`-algebra automorphism of `S⟦X⟧`,
`γ f = ∑ₙ hⁿ tⁿ Dⁿ f / n!`, which multiplies `t` by `q` (`Derivation.qScaling`). Dividing `γ - 1` by
`h t` gives `u D`, where `u = ∑ₙ hⁿ tⁿ Dⁿ / (n + 1)!` is congruent to the identity modulo `h` and
hence invertible (`Derivation.qDerivUnit`). In terms of the operator `D ∘ t`, which
multiplies by `t` and then applies `D`,
`u = log q / h + ∑_{r ≥ 2} (log q) ^ r / (r! h) (D ∘ t) ^ (r - 1)`
(`Derivation.coeff_qDerivUnit_C_eq_sum_log`).

If the `T_i` are nonzerodivisors, the automorphisms `γ_i` form a `q`-framing of `S⟦X⟧` with
coordinates `T_i` (`TauCeti.QFraming.ofDerivations`), whose `q`-derivatives are `∇_i = u_i ∂_i`. The
`u_i` commute with each other, and with `∂_j` for `j ≠ i`. So multiplying the coefficient of
`dT_J` by `∏_{i ∈ J} u_i` is an isomorphism from the Koszul complex of the `∂_i` on `S⟦X⟧` to that
of the `∇_i` (`TauCeti.QFraming.ofDerivationsKoszulIso`), and it is the identity modulo `h`: over
`ℚ`, the framed `q`-de Rham complex is the constant deformation of the de Rham complex.

## Main definitions

* `Derivation.qScaling D t`: the automorphism `γ` of `S⟦X⟧`.
* `Derivation.qDerivUnit D t`: the invertible operator `u` on `S⟦X⟧`.
* `TauCeti.QFraming.ofDerivations`: the `q`-framing of `S⟦X⟧` attached to coordinates with commuting
  dual derivations.
* `TauCeti.QFraming.ofDerivationsKoszulIso`: the comparison of Koszul complexes.

## Main results

* `Derivation.qScaling_sub`: `γ f - f = h t u (D f)`.
* `Derivation.coeff_qDerivUnit_C_eq_sum_log`: the expansion of `u` in powers of `log q` and `D ∘ t`.
* `TauCeti.QFraming.ofDerivations_qDeriv`: `∇_i = u_i ∂_i`.
* `TauCeti.QFraming.constantCoeff_koszulCochainTwistEquiv_qDerivUnit`: the comparison is the
  identity modulo `h`.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Paragraph A.8 and
  Lemma A.9.
* P. Scholze, *Canonical q-deformations in arithmetic geometry*, Ann. Fac. Sci. Toulouse Math.
  (6) 26 (2017), no. 5, Lemma 4.1.
-/

public section

noncomputable section

open Finset Function PowerSeries

open scoped Nat nonZeroDivisors

namespace Derivation

/-- The constant series `D` of operators acts on `S⟦X⟧` as the coefficientwise extension of the
derivation `D`. -/
theorem endEquiv_C_apply {A S : Type*} [CommSemiring A] [CommSemiring S] [Algebra A S]
    (D : Derivation A S S) (f : S⟦X⟧) :
    endEquiv A S (C (D : Module.End A S)) f = D.mapCoeffsPowerSeries f := by
  ext n
  rw [coeff_endEquiv_C_apply, coeff_mapCoeffsPowerSeries, coeFn_coe]

variable {A S : Type*} [CommSemiring A] [CommRing S] [Algebra A S] [Algebra ℚ S]

variable (D D' : Derivation A S S) (t t' : S)

/-- The series of operators `∑ₙ tⁿ Dⁿ / n! Xⁿ`. -/
private def scalingSeries : (Module.End A S)⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n ! : ℚ)⁻¹ • (LinearMap.mulLeft A t ^ n * (D : Module.End A S) ^ n)

/-- The series of operators `∑ₙ tⁿ Dⁿ / (n + 1)! Xⁿ`. -/
private def unitSeries : (Module.End A S)⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((n + 1)! : ℚ)⁻¹ • (LinearMap.mulLeft A t ^ n * (D : Module.End A S) ^ n)

omit [Algebra ℚ S] in
private theorem mulLeft_pow_mul_pow_apply (n : ℕ) (s : S) :
    (LinearMap.mulLeft A t ^ n * (D : Module.End A S) ^ n) s = t ^ n * D^[n] s := by
  simp [LinearMap.pow_mulLeft, pow_apply_eq_iterate]

private theorem scalingSeries_eq :
    scalingSeries D t =
      1 + X * (C (LinearMap.mulLeft A t) * unitSeries D t * C (D : Module.End A S)) := by
  refine PowerSeries.ext fun n ↦ LinearMap.ext fun s ↦ ?_
  cases n with
  | zero => simp [scalingSeries]
  | succ n =>
    simp [scalingSeries, unitSeries, coeff_succ_X_mul, coeff_one, pow_succ, mul_assoc,
      mul_left_comm]

private theorem constantCoeff_scalingSeries : constantCoeff (scalingSeries D t) = 1 := by
  ext; simp [scalingSeries]

private theorem constantCoeff_unitSeries : constantCoeff (unitSeries D t) = 1 := by
  ext; simp [unitSeries]

private theorem endEquiv_scalingSeries_C (s : S) :
    endEquiv A S (scalingSeries D t) (C s) = rescale t (D.formalTaylor s) := by
  ext n
  rw [coeff_endEquiv_C, scalingSeries, coeff_mk, LinearMap.smul_apply, mulLeft_pow_mul_pow_apply,
    coeff_rescale, coeff_formalTaylor, mul_smul_comm]

/-- The endomorphism underlying `Derivation.qScaling`. -/
private def scalingHom : S⟦X⟧ →ₐ[A⟦X⟧] S⟦X⟧ :=
  .ofLinearMap (endEquiv A S (scalingSeries D t))
    (by rw [← map_one (C : S →+* S⟦X⟧), endEquiv_scalingSeries_C, map_one, map_one, map_one])
    fun f g ↦ by
      -- Both sides are linear in `f` and in `g`, so it is enough to compare them on constants.
      have hC (a : S) (g : S⟦X⟧) : endEquiv A S (scalingSeries D t) (C a * g) =
          endEquiv A S (scalingSeries D t) (C a) * endEquiv A S (scalingSeries D t) g :=
        LinearMap.congr_fun (f := endEquiv A S (scalingSeries D t) ∘ₗ LinearMap.mulLeft _ (C a))
          (g := LinearMap.mulLeft _ (endEquiv A S (scalingSeries D t) (C a)) ∘ₗ
            endEquiv A S (scalingSeries D t))
          (linearMap_ext_C fun b ↦ by
            simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← map_mul,
              endEquiv_scalingSeries_C]) g
      exact LinearMap.congr_fun (f := endEquiv A S (scalingSeries D t) ∘ₗ LinearMap.mulRight _ g)
        (g := LinearMap.mulRight _ (endEquiv A S (scalingSeries D t) g) ∘ₗ
          endEquiv A S (scalingSeries D t))
        (linearMap_ext_C fun a ↦ hC a g) f

private theorem scalingHom_apply (f : S⟦X⟧) :
    scalingHom D t f = endEquiv A S (scalingSeries D t) f := (rfl)

/-- The `A⟦X⟧`-algebra automorphism `f ↦ ∑ₙ Xⁿ tⁿ Dⁿ f / n!` of `S⟦X⟧`: the formal Taylor expansion
along the derivation `D`, evaluated at the displacement `X t`. If `D t = 1`, it multiplies `t` by
`q = 1 + X` (`Derivation.qScaling_C_self`). -/
def qScaling : S⟦X⟧ ≃ₐ[A⟦X⟧] S⟦X⟧ :=
  .ofBijective (scalingHom D t) <| by
    simpa only [funext (scalingHom_apply D t)] using (Module.End.isUnit_iff _).1 <|
      (isUnit_iff_constantCoeff.2 (by simp [constantCoeff_scalingSeries])).map (endEquiv A S)

private theorem qScaling_apply (f : S⟦X⟧) :
    D.qScaling t f = endEquiv A S (scalingSeries D t) f := by
  rw [qScaling, AlgEquiv.coe_ofBijective, scalingHom_apply]

/-- On constant series, `Derivation.qScaling D t` is the formal Taylor expansion along `D` with the
variable rescaled by `t`. -/
theorem qScaling_C (s : S) : D.qScaling t (C s) = rescale t (D.formalTaylor s) := by
  rw [qScaling_apply, endEquiv_scalingSeries_C]

/-- The coefficients of `Derivation.qScaling D t`. -/
theorem coeff_qScaling_apply (f : S⟦X⟧) (n : ℕ) :
    coeff n (D.qScaling t f) =
      ∑ p ∈ antidiagonal n, (p.1 ! : ℚ)⁻¹ • (t ^ p.1 * D^[p.1] (coeff p.2 f)) := by
  simp only [qScaling_apply, coeff_endEquiv_apply, scalingSeries, coeff_mk, LinearMap.smul_apply,
    mulLeft_pow_mul_pow_apply]

/-- `Derivation.qScaling D t` is the identity modulo `X`. -/
@[simp]
theorem constantCoeff_qScaling (f : S⟦X⟧) :
    constantCoeff (D.qScaling t f) = constantCoeff f := by
  simpa using D.coeff_qScaling_apply t f 0

/-- `Derivation.qScaling D t` fixes the elements of `S` killed by `D`. -/
@[simp]
theorem qScaling_C_of_apply_eq_zero {s : S} (h : D s = 0) : D.qScaling t (C s) = C s := by
  ext n
  rw [qScaling_C, coeff_rescale, coeff_formalTaylor]
  cases n with
  | zero => simp
  | succ n => simp [Function.iterate_succ_apply, h, iterate_map_zero]

variable {t} in
/-- If `D t = 1`, then `Derivation.qScaling D t` multiplies `t` by `q = 1 + X`. -/
theorem qScaling_C_self (h : D t = 1) :
    D.qScaling t (C t) = (1 + X : A⟦X⟧) • (C t : S⟦X⟧) := by
  ext n
  rw [qScaling_C, coeff_rescale, coeff_formalTaylor, add_smul, one_smul, X_smul_eq_X_mul]
  rcases n with - | - | n
  · simp
  · simp [h]
  · rw [map_add, coeff_succ_X_mul]
    simp [Function.iterate_succ_apply, h, iterate_map_zero]

/-- The invertible operator `u = ∑ₙ Xⁿ tⁿ Dⁿ / (n + 1)!` on `S⟦X⟧`. It is the factor relating the
derivation `D` to the `q`-derivative attached to `Derivation.qScaling D t`: the latter is
`(γ - 1) / (X t) = u D` (`Derivation.qScaling_sub`). -/
def qDerivUnit : (Module.End A⟦X⟧ S⟦X⟧)ˣ :=
  ((isUnit_iff_constantCoeff.2 (by simp [constantCoeff_unitSeries])).map (endEquiv A S) :
    IsUnit (endEquiv A S (unitSeries D t))).unit

private theorem val_qDerivUnit :
    (D.qDerivUnit t : Module.End A⟦X⟧ S⟦X⟧) = endEquiv A S (unitSeries D t) :=
  IsUnit.unit_spec _

/-- The coefficients of `Derivation.qDerivUnit D t`. -/
theorem coeff_qDerivUnit_apply (f : S⟦X⟧) (n : ℕ) :
    coeff n ((D.qDerivUnit t : Module.End A⟦X⟧ S⟦X⟧) f) =
      ∑ p ∈ antidiagonal n, ((p.1 + 1)! : ℚ)⁻¹ • (t ^ p.1 * D^[p.1] (coeff p.2 f)) := by
  simp only [val_qDerivUnit, coeff_endEquiv_apply, unitSeries, coeff_mk, LinearMap.smul_apply,
    mulLeft_pow_mul_pow_apply]

/-- The coefficients of `Derivation.qDerivUnit D t` on constant series. -/
@[simp]
theorem coeff_qDerivUnit_C (s : S) (n : ℕ) :
    coeff n ((D.qDerivUnit t : Module.End A⟦X⟧ S⟦X⟧) (C s)) =
      ((n + 1)! : ℚ)⁻¹ • (t ^ n * D^[n] s) := by
  rw [val_qDerivUnit, coeff_endEquiv_C, unitSeries, coeff_mk, LinearMap.smul_apply,
    mulLeft_pow_mul_pow_apply]

/-- `Derivation.qDerivUnit D t` is the identity modulo `X`. -/
@[simp]
theorem constantCoeff_qDerivUnit_apply (f : S⟦X⟧) :
    constantCoeff ((D.qDerivUnit t : Module.End A⟦X⟧ S⟦X⟧) f) = constantCoeff f := by
  simpa using D.coeff_qDerivUnit_apply t f 0

/-- **The factorisation** `γ f - f = X t u (D f)`, for `γ = Derivation.qScaling D t` and
`u = Derivation.qDerivUnit D t`. -/
theorem qScaling_sub (f : S⟦X⟧) :
    D.qScaling t f - f =
      X * C t *
        (D.qDerivUnit t : Module.End A⟦X⟧ S⟦X⟧) (endEquiv A S (C (D : Module.End A S)) f) := by
  have h : endEquiv A S (C (LinearMap.mulLeft A t)) = LinearMap.mulLeft A⟦X⟧ (C t) :=
    linearMap_ext_C fun s ↦ by ext n; rw [coeff_endEquiv_C_apply]; simp [coeff_C]
  rw [qScaling_apply, scalingSeries_eq, val_qDerivUnit]
  simp [h, X_smul_eq_X_mul, mul_assoc]

section Commute

variable {D D' t t'} (hD : Commute (D : Module.End A S) D') (h : D t' = 0) (h' : D' t = 0)
include hD h h'

omit [Algebra ℚ S] hD h' in
private theorem commute_mulLeft_of_apply_eq_zero :
    Commute (LinearMap.mulLeft A t') (D : Module.End A S) :=
  LinearMap.ext fun s ↦ by simp [h]

omit [Algebra ℚ S] in
private theorem commute_mulLeft_pow_mul_pow (m n : ℕ) :
    Commute (LinearMap.mulLeft A t ^ m * (D : Module.End A S) ^ m)
      (LinearMap.mulLeft A t' ^ n * (D' : Module.End A S) ^ n) := by
  have ht : Commute (LinearMap.mulLeft A t) (LinearMap.mulLeft A t') :=
    LinearMap.ext fun s ↦ by simp [mul_left_comm]
  exact .mul_left
    (.mul_right (ht.pow_pow _ _) ((commute_mulLeft_of_apply_eq_zero h').pow_pow _ _))
    (.mul_right ((commute_mulLeft_of_apply_eq_zero h).symm.pow_pow _ _) (hD.pow_pow _ _))

/-- The automorphisms attached to commuting derivations `D`, `D'` with `D t' = 0` and `D' t = 0`
commute. -/
theorem qScaling_qScaling_comm (f : S⟦X⟧) :
    D.qScaling t (D'.qScaling t' f) = D'.qScaling t' (D.qScaling t f) := by
  simp only [qScaling_apply]
  refine LinearMap.congr_fun (commute_endEquiv fun m n ↦ ?_) f
  simp only [scalingSeries, coeff_mk]
  exact ((commute_mulLeft_pow_mul_pow hD h h' m n).smul_left _).smul_right _

/-- The units attached to commuting derivations `D`, `D'` with `D t' = 0` and `D' t = 0`
commute. -/
theorem commute_qDerivUnit : Commute (D.qDerivUnit t) (D'.qDerivUnit t') := by
  rw [← Commute.units_val_iff, val_qDerivUnit, val_qDerivUnit]
  refine commute_endEquiv fun m n ↦ ?_
  simp only [unitSeries, coeff_mk]
  exact ((commute_mulLeft_pow_mul_pow hD h h' m n).smul_left _).smul_right _

omit h in
/-- The unit attached to `D` and `t` commutes with every derivation `D'` that commutes with `D` and
kills `t`. -/
theorem commute_qDerivUnit_endEquiv_C :
    Commute (D.qDerivUnit t : Module.End A⟦X⟧ S⟦X⟧) (endEquiv A S (C (D' : Module.End A S))) := by
  rw [val_qDerivUnit]
  refine commute_endEquiv fun m n ↦ ?_
  simp only [unitSeries, coeff_mk, coeff_C]
  split_ifs
  · exact (((commute_mulLeft_of_apply_eq_zero h').pow_left _).mul_left (hD.pow_left _)).smul_left _
  · exact .zero_right _

end Commute

section Family

variable {ι : Type*} {d : ι → Derivation A S S} {t : ι → S}
  (hd : Pairwise fun i j ↦ Commute (d i : Module.End A S) (d j))
include hd

omit [Algebra ℚ S] in
/-- The coefficientwise extensions of commuting derivations to `S⟦X⟧` commute. -/
theorem pairwise_commute_endEquiv_C :
    Pairwise fun i j ↦ Commute (endEquiv A S (C (d i : Module.End A S)))
      (endEquiv A S (C (d j : Module.End A S))) :=
  fun _ _ h ↦ ((hd h).map C).map (endEquiv A S)

/-- The units attached to coordinates with commuting dual derivations commute. -/
theorem pairwise_commute_qDerivUnit (hne : Pairwise fun i j ↦ d i (t j) = 0) :
    Pairwise (Commute on fun i ↦ (d i).qDerivUnit (t i)) :=
  fun _ _ h ↦ commute_qDerivUnit (hd h) (hne h) (hne h.symm)

end Family

section Log

variable {t} (h : D t = 1)
include h

/-- **The logarithmic form of the unit.** If `D t = 1`, then
`u = ∑_{r ≥ 0} (log q) ^ (r + 1) / ((r + 1)! X) (D ∘ t) ^ r` for `q = 1 + X`, where `D ∘ t`
is multiplication by `t` followed by `D`. The coefficient of `Xⁿ` in `(log q) ^ (r + 1) / X` is
that of `Xⁿ⁺¹` in `(log q) ^ (r + 1)`, which vanishes for `r > n`. -/
theorem coeff_qDerivUnit_C_eq_sum_log (s : S) (n : ℕ) :
    coeff n ((D.qDerivUnit t : Module.End A⟦X⟧ S⟦X⟧) (C s)) =
      ∑ r ∈ range (n + 1), (coeff (n + 1) (log ℚ ^ (r + 1)) / (r + 1)! : ℚ) •
        (((D : Module.End A S) * LinearMap.mulLeft A t) ^ r) s := by
  set θ : Module.End A S := (D : Module.End A S) * LinearMap.mulLeft A t with hθ
  have hcomm : θ = LinearMap.mulLeft A t * (D : Module.End A S) + 1 :=
    LinearMap.ext fun s ↦ by simp [hθ, h]
  have hlog (r : ℕ) : (coeff (n + 1) (log ℚ ^ (r + 1)) / (r + 1)! : ℚ) =
      ((n + 1)! : ℚ)⁻¹ * TauCeti.signedStirlingFirst (n + 1) (r + 1) := by
    rw [← TauCeti.factorial_smul_egf_signedStirlingFirst, coeff_smul, TauCeti.coeff_egf]
    simp [Nat.factorial_ne_zero]
  -- `t ^ n D ^ n` is the falling factorial at `t D = θ - 1`; expand it in powers of `θ`.
  have key : LinearMap.mulLeft A t ^ n * (D : Module.End A S) ^ n =
      ∑ r ∈ range (n + 1), TauCeti.signedStirlingFirst (n + 1) (r + 1) • θ ^ r := by
    have hcoeff (r : ℕ) : ((descPochhammer ℤ n).comp (Polynomial.X - 1)).coeff r =
        TauCeti.signedStirlingFirst (n + 1) (r + 1) := by
      rw [← Polynomial.coeff_X_mul, ← descPochhammer_succ_left, TauCeti.coeff_descPochhammer,
        Int.cast_id]
    have hdeg : ((descPochhammer ℤ n).comp (Polynomial.X - 1)).natDegree < n + 1 := by
      rw [Polynomial.natDegree_comp, TauCeti.descPochhammer_natDegree, ← Polynomial.C_1,
        Polynomial.natDegree_X_sub_C, mul_one]
      exact n.lt_succ_self
    have hθ' : LinearMap.mulLeft A t * (D : Module.End A S) =
        Polynomial.aeval (R := ℤ) θ (Polynomial.X - 1) := by simp [hcomm]
    rw [TauCeti.pow_mul_pow_eq_descPochhammer_eval hcomm, hθ',
      ← descPochhammer_map (algebraMap ℤ (Module.End A S)), Polynomial.eval_map_algebraMap,
      ← Polynomial.aeval_comp, Polynomial.aeval_eq_sum_range' hdeg]
    simp only [hcoeff]
  rw [coeff_qDerivUnit_C, ← mulLeft_pow_mul_pow_apply, key, LinearMap.sum_apply, smul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [hlog, mul_smul, LinearMap.smul_apply, Int.cast_smul_eq_zsmul]

end Log

end Derivation

namespace TauCeti

namespace QFraming

variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] [Algebra ℚ S]
variable {ι : Type*} (t : ι → S) (d : ι → Derivation A S S)
  (hd : Pairwise fun i j ↦ Commute (d i : Module.End A S) (d j))
  (hself : ∀ i, d i (t i) = 1) (hne : Pairwise fun i j ↦ d i (t j) = 0)
  (ht : ∀ i, t i ∈ S⁰)

/-- **The `q`-framing attached to coordinates over a `ℚ`-algebra.** Let `d i` be commuting
derivations of `S` with `d i (t j) = δ_ij`, and let the `t i` be nonzerodivisors. Then `S⟦X⟧` has a
`q`-framing for `q = 1 + X` with coordinates `t i` and automorphisms
`γ_i f = ∑ₙ Xⁿ (t i)ⁿ (d i)ⁿ f / n!`. -/
def ofDerivations : QFraming ι S⟦X⟧ (1 + X : A⟦X⟧) where
  coord i := C (t i)
  gamma i := (d i).qScaling (t i)
  gamma_comm i j f := by
    obtain rfl | hij := eq_or_ne i j
    · rfl
    · exact Derivation.qScaling_qScaling_comm (hd hij) (hne hij) (hne hij.symm) f
  gamma_coord_self i := Derivation.qScaling_C_self _ (hself i)
  gamma_coord_of_ne h := Derivation.qScaling_C_of_apply_eq_zero _ _ (hne h.symm)
  smul_coord_mem_nonZeroDivisors i := by
    rw [add_sub_cancel_left, X_smul_eq_X_mul, mul_mem_nonZeroDivisors]
    exact ⟨MvPowerSeries.X_mem_nonZeroDivisors,
      MvPowerSeries.mem_nonZeroDivisors_of_constantCoeff
        ((constantCoeff_C (t i)).symm ▸ ht i : constantCoeff (C (t i)) ∈ S⁰)⟩
  smul_coord_dvd i f := by
    rw [add_sub_cancel_left, X_smul_eq_X_mul, Derivation.qScaling_sub]
    exact dvd_mul_right _ _

@[simp]
theorem ofDerivations_coord (i : ι) : (ofDerivations t d hd hself hne ht).coord i = C (t i) :=
  (rfl)

@[simp]
theorem ofDerivations_gamma (i : ι) :
    (ofDerivations t d hd hself hne ht).gamma i = (d i).qScaling (t i) :=
  (rfl)

/-- **The framed `q`-derivatives over a `ℚ`-algebra**: `∇_i = u_i ∂_i`, with `u_i` invertible. -/
theorem ofDerivations_qDeriv (i : ι) :
    (ofDerivations t d hd hself hne ht).qDeriv i =
      ((d i).qDerivUnit (t i) : Module.End A⟦X⟧ S⟦X⟧) *
        endEquiv A S (C (d i : Module.End A S)) :=
  LinearMap.ext fun f ↦ (qDeriv_eq_iff _).2 <| by
    rw [ofDerivations_gamma, Derivation.qScaling_sub, ofDerivations_coord, add_sub_cancel_left,
      X_smul_eq_X_mul, mul_apply_eq_comp]

/-- The factorisation `∇_i = u_i ∂_i`, applied to a power series. -/
theorem ofDerivations_qDeriv_apply (i : ι) (f : S⟦X⟧) :
    (ofDerivations t d hd hself hne ht).qDeriv i f =
      ((d i).qDerivUnit (t i) : Module.End A⟦X⟧ S⟦X⟧) ((d i).mapCoeffsPowerSeries f) := by
  rw [ofDerivations_qDeriv, mul_apply_eq_comp, Derivation.endEquiv_C_apply]

/-- The logarithmic form of the framed `q`-derivatives:
`∇_i = ∑_{r ≥ 0} (log q) ^ (r + 1) / ((r + 1)! X) (∂_i ∘ t_i) ^ r ∂_i`. -/
theorem coeff_ofDerivations_qDeriv_C (i : ι) (s : S) (n : ℕ) :
    coeff n ((ofDerivations t d hd hself hne ht).qDeriv i (C s)) =
      ∑ r ∈ range (n + 1), (coeff (n + 1) (log ℚ ^ (r + 1)) / (r + 1)! : ℚ) •
        (((d i : Module.End A S) * LinearMap.mulLeft A (t i)) ^ r) (d i s) := by
  rw [ofDerivations_qDeriv_apply, Derivation.mapCoeffsPowerSeries_C,
    Derivation.coeff_qDerivUnit_C_eq_sum_log _ (hself i)]

/-- Modulo `X`, the framed `q`-derivative `∇_i` is the derivation `∂_i`. -/
@[simp]
theorem constantCoeff_ofDerivations_qDeriv (i : ι) (f : S⟦X⟧) :
    constantCoeff ((ofDerivations t d hd hself hne ht).qDeriv i f) = d i (constantCoeff f) := by
  rw [ofDerivations_qDeriv, mul_apply_eq_comp, Derivation.constantCoeff_qDerivUnit_apply,
    constantCoeff_endEquiv_apply, constantCoeff_C, Derivation.coeFn_coe]

variable [LinearOrder ι]

/-- **The framed comparison over a `ℚ`-algebra.** The isomorphism from the Koszul complex of the
derivations `∂_i`, extended coefficientwise to `S⟦X⟧`, to the Koszul complex of the `q`-derivatives
`∇_i`. It multiplies the coefficient of `dT_J` by `∏_{i ∈ J} u_i`. -/
def ofDerivationsKoszulIso :
    koszulCochainComplex (fun i ↦ endEquiv A S (C (d i : Module.End A S)))
        (Derivation.pairwise_commute_endEquiv_C hd) ≅
      koszulCochainComplex (ofDerivations t d hd hself hne ht).qDeriv
        (ofDerivations t d hd hself hne ht).pairwise_commute_qDeriv :=
  koszulCochainComplexTwistIso (fun i ↦ (d i).qDerivUnit (t i))
    (Derivation.pairwise_commute_qDerivUnit hd hne) _ _
    (fun _ _ h ↦ Derivation.commute_qDerivUnit_endEquiv_C (hd h) (hne h.symm))
    (ofDerivations_qDeriv t d hd hself hne ht)

/-- The framed comparison is the Koszul twist by the units `u_i`. -/
@[simp]
theorem ofDerivationsKoszulIso_hom_f_val (n : ℤ)
    (ω : (koszulCochainComplex (fun i ↦ endEquiv A S (C (d i : Module.End A S)))
      (Derivation.pairwise_commute_endEquiv_C hd)).X n) :
    Subtype.val ((ofDerivationsKoszulIso t d hd hself hne ht).hom.f n ω) =
      koszulCochainTwistEquiv (fun i ↦ (d i).qDerivUnit (t i))
        (Derivation.pairwise_commute_qDerivUnit hd hne) (Subtype.val ω) :=
  koszulCochainComplexTwistIso_hom_f_val ..

include hd hne in
omit [LinearOrder ι] in
/-- The framed comparison is the identity modulo `X`. -/
theorem constantCoeff_koszulCochainTwistEquiv_qDerivUnit (ω : Finset ι → S⟦X⟧) (J : Finset ι) :
    constantCoeff (koszulCochainTwistEquiv (fun i ↦ (d i).qDerivUnit (t i))
      (Derivation.pairwise_commute_qDerivUnit hd hne) ω J) =
      constantCoeff (ω J) := by
  rw [coe_koszulCochainTwistEquiv, koszulCochainTwist_apply]
  exact Finset.noncommProd_induction J _ _
    (fun u : Module.End A⟦X⟧ S⟦X⟧ ↦ ∀ f, constantCoeff (u f) = constantCoeff f)
    (fun u v hu hv f ↦ by rw [mul_apply_eq_comp, hu, hv]) (by simp) (by simp) (ω J)

end QFraming

end TauCeti
