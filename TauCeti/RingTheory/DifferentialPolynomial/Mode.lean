/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.OreExtension.Derivation
public import TauCeti.RingTheory.DifferentialPolynomial.Basic
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.CompletedLaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.CoordinateAlgebra.Regular
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.Order.Filter.AtTopBot.Group
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# Modes of differential polynomials

Let `P` be a differential polynomial over `k` in the indeterminates `yᵢ`, `i : ι`. Its value at a
tuple `q` of Laurent series is a Laurent series `P(q)`, and the coefficients of `P(q)` are functions
of `q`. They are elements of the topological algebra `A` of functions on tuples of Laurent series,
`TauCeti.LaurentCoordinateAlgebra ι k`. The `m`-th *mode* of `P` is the function

`P[m] : q ↦ Res tᵐ P(q) dt`,

so that `P(q) = ∑ₘ P[m](q) t^(-m-1)`. All modes are obtained at once from the value of `P` at the
universal tuple, which is a completed Laurent series over `A`. This is the generating series of the
modes, the *field* of `P` in the language of vertex algebras.

A differential operator `∑ pᵣ Xʳ` with differential polynomials as coefficients has the value
`∑ pᵣ(q) (d/dt)ʳ` at the universal tuple `q`, which acts on completed Laurent series. The
coefficients of its values at the monomials `tᵐ` are combinations of modes of the `pᵣ`.

## Main definitions

* `TauCeti.DifferentialPolynomial.universalValue`: the value at the universal tuple, a homomorphism
  of differential algebras.
* `TauCeti.DifferentialPolynomial.mode m`: the `m`-th mode, a `k`-linear map to `A`.
* `TauCeti.DifferentialPolynomial.modeNegOneEquiv`: over a `ℚ`-algebra, the isomorphism
  `P ↦ P[-1]` from the differential polynomials to the functions on tuples of power series.
* `TauCeti.DifferentialPolynomial.universalOperator`: the evaluation of the coefficients of a
  differential operator at the universal tuple.
* `TauCeti.DifferentialPolynomial.universalBidifferential x y`: the value at `x` and `y` of a
  bidifferential operator, with coefficients evaluated at the universal tuple.

## Main results

* `TauCeti.DifferentialPolynomial.eval_mode`: the mode `P[m]` is the function
  `q ↦ Res tᵐ P(q) dt`.
* `TauCeti.DifferentialPolynomial.mode_X`: the modes of the derivatives of the indeterminates are
  multiples of the coordinates.
* `TauCeti.DifferentialPolynomial.mode_deriv`: the translation rule `(∂P)[m] = -m P[m - 1]`.
* `TauCeti.DifferentialPolynomial.hasSum_mode_mul`: the modes of a product are convergent sums
  `(PQ)[m] = ∑ⱼ P[j] Q[m - 1 - j]`.
* `TauCeti.DifferentialPolynomial.map_mode`: a homomorphism of differential rings and a
  continuous homomorphism of coordinate algebras which correspond on the modes of the constants and
  of the indeterminates correspond on all modes.
* `TauCeti.DifferentialPolynomial.mode_neg_one_injective`,
  `TauCeti.DifferentialPolynomial.universalValue_injective`: a differential polynomial is determined
  by its mode of degree `-1`, and so by its value at the universal tuple, if `k` is torsion-free as
  an abelian group.
* `TauCeti.DifferentialPolynomial.lift_ofPowerSeries`: the value of a differential polynomial at a
  tuple of power series is a power series.
* `TauCeti.DifferentialPolynomial.mode_mem_regularIdeal`: the modes `P[m]` with `m ≥ 0` vanish at
  tuples of power series.
* `TauCeti.DifferentialPolynomial.coeff_universalOperator_smul_single`: the values of a differential
  operator at the monomials, in terms of modes.
* `TauCeti.DifferentialPolynomial.finsupp_ext_of_coeff_universalBidifferential`,
  `TauCeti.DifferentialPolynomial.operatorRing_ext_of_coeff_universalOperator`: a bidifferential
  operator is determined by the constant coefficients of its values at finitely many pairs of
  monomials, and a differential operator by those at finitely many monomials, if `k` is torsion-free
  as an abelian group.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §§2.2.4 and 8.1.
-/

public section

noncomputable section

open Filter MvPolynomial Topology
open scoped LaurentSeries

namespace TauCeti.DifferentialPolynomial

open LaurentCoordinateAlgebra
open CompletedLaurentSeries (coeff derivative iterate_derivative_ofLaurentSeries_single
  ofLaurentSeries universalTuple)

variable {k ι : Type*} [CommRing k]

variable (k ι) in
/-- **The value of a differential polynomial at the universal tuple** `q_i = ∑ⱼ q_(i,j) tʲ` of
Laurent series. It is the generating series `∑ₘ P[m] t^(-m-1)` of the modes of `P`. -/
def universalValue : DifferentialPolynomial k ι →ₐ[k] CompletedLaurentSeries ι k :=
  lift ((derivative ι k).restrictScalars k) (universalTuple k)

/-- The derivatives of the indeterminates have the derivatives of the universal tuple as values. -/
@[simp]
theorem universalValue_X (p : ι × ℕ) :
    universalValue k ι (X p) = (derivative ι k)^[p.2] (universalTuple k p.1) :=
  lift_X _ _ p

/-- The value at the universal tuple carries translation to `d/dt`. -/
@[simp]
theorem universalValue_deriv (P : DifferentialPolynomial k ι) :
    universalValue k ι (deriv k ι P) = derivative ι k (universalValue k ι P) :=
  lift_deriv _ _ P

/-- **The `m`-th mode** `P[m]` of a differential polynomial `P`: the function `q ↦ Res tᵐ P(q) dt`
on tuples of Laurent series, that is, the coefficient of `t^(-m-1)` in `P(q)`. -/
def mode (m : ℤ) : DifferentialPolynomial k ι →ₗ[k] LaurentCoordinateAlgebra ι k :=
  (coeff (-1 - m)).restrictScalars k ∘ₗ (universalValue k ι).toLinearMap

/-- The mode `P[m]` is the coefficient of `t^(-m-1)` in the value of `P` at the universal tuple. -/
theorem mode_apply (m : ℤ) (P : DifferentialPolynomial k ι) :
    mode m P = coeff (-1 - m) (universalValue k ι P) :=
  (rfl)

/-- The coefficients of the value of `P` at the universal tuple are the modes of `P`. -/
theorem coeff_universalValue (j : ℤ) (P : DifferentialPolynomial k ι) :
    coeff j (universalValue k ι P) = mode (-1 - j) P := by
  rw [mode_apply, sub_sub_cancel]

/-- The modes of a constant are concentrated in degree `-1`. -/
@[simp]
theorem mode_C (m : ℤ) (r : k) :
    mode (ι := ι) m (C r) = if m = -1 then algebraMap k _ r else 0 := by
  rw [mode_apply, algHom_C, IsScalarTower.algebraMap_apply k (LaurentCoordinateAlgebra ι k),
    CompletedLaurentSeries.coeff_algebraMap]
  exact if_congr (by omega) rfl rfl

/-- The modes of `1` are concentrated in degree `-1`. -/
@[simp]
theorem mode_one (m : ℤ) : mode (k := k) (ι := ι) m 1 = if m = -1 then 1 else 0 := by
  simpa using mode_C (ι := ι) m (1 : k)

/-- **The modes of the derivatives of the indeterminates**:
`yᵢ⁽ⁿ⁾[m] = (-1)ⁿ m (m - 1) ⋯ (m - n + 1) q_(i, n-m-1)`. -/
theorem mode_X (m : ℤ) (p : ι × ℕ) :
    mode (k := k) m (X p) =
      ((-1) ^ p.2 * (descPochhammer ℤ p.2).eval m) • coord p.1 (-1 - m + p.2) := by
  rw [mode_apply, universalValue_X, CompletedLaurentSeries.coeff_iterate_derivative,
    CompletedLaurentSeries.coeff_universalTuple, ← ascPochhammer_eval_neg_eq_descPochhammer]
  congr 3
  ring

/-- The modes of the indeterminates are the coordinates: `yᵢ[m] = q_(i, -m-1)`. -/
@[simp]
theorem mode_X_zero (m : ℤ) (i : ι) : mode (k := k) m (X (i, 0)) = coord i (-1 - m) := by
  simp [mode_X]

/-- **Translation of modes**: `(∂P)[m] = -m P[m - 1]`. -/
@[simp]
theorem mode_deriv (m : ℤ) (P : DifferentialPolynomial k ι) :
    mode m (deriv k ι P) = -(m • mode (m - 1) P) := by
  rw [mode_apply, universalValue_deriv, CompletedLaurentSeries.coeff_derivative, mode_apply,
    ← neg_smul]
  congr 2 <;> ring_nf

/-- **The modes of a product** are the sums of the convergent series
`(PQ)[m] = ∑ⱼ P[j] Q[m - 1 - j]`. -/
theorem hasSum_mode_mul (m : ℤ) (P Q : DifferentialPolynomial k ι) :
    HasSum (fun j ↦ mode j P * mode (m - 1 - j) Q) (mode m (P * Q)) := by
  have h := CompletedLaurentSeries.hasSum_coeff_mul (universalValue k ι P) (universalValue k ι Q)
    (-1 - m)
  rw [← map_mul, ← (Equiv.subLeft (-1 : ℤ)).hasSum_iff] at h
  refine h.congr_fun fun j ↦ ?_
  simp only [Function.comp_apply, Equiv.subLeft_apply, mode_apply]
  congr 3
  ring

/-- The modes `P[m]` tend to zero as `m → ∞`. -/
theorem tendsto_mode_atTop (P : DifferentialPolynomial k ι) :
    Tendsto (fun m ↦ mode m P) atTop (𝓝 0) :=
  (CompletedLaurentSeries.tendsto_coeff_atBot (universalValue k ι P)).comp <|
    (tendsto_atBot_add_const_left atTop (-1) tendsto_neg_atTop_atBot).congr fun _ ↦
      (sub_eq_add_neg ..).symm

/-- **Modes are natural.** Let `φ` be a homomorphism of differential rings between differential
polynomials, and `Φ` a continuous homomorphism between the rings of functions on tuples of Laurent
series. If `Φ` sends the modes of the constants and of the indeterminates `yᵢ` to those of their
images under `φ`, then it sends the modes of every `P` to those of `φ P`. The rings of constants may
differ. The hypothesis `hC` on the constants holds if `φ` and `Φ` are homomorphisms of algebras. -/
theorem map_mode {K κ F G : Type*} [CommRing K]
    [FunLike F (DifferentialPolynomial k ι) (DifferentialPolynomial K κ)]
    [RingHomClass F (DifferentialPolynomial k ι) (DifferentialPolynomial K κ)] {φ : F}
    (hφ : ∀ P, φ (deriv k ι P) = deriv K κ (φ P))
    [FunLike G (LaurentCoordinateAlgebra ι k) (LaurentCoordinateAlgebra κ K)]
    [RingHomClass G (LaurentCoordinateAlgebra ι k) (LaurentCoordinateAlgebra κ K)] {Φ : G}
    (hΦ : Continuous Φ) (hC : ∀ r m, Φ (mode m (C r)) = mode m (φ (C r)))
    (h : ∀ i m, Φ (coord i (-1 - m)) = mode m (φ (X (i, 0)))) (m : ℤ)
    (P : DifferentialPolynomial k ι) : Φ (mode m P) = mode m (φ P) := by
  induction P using induction_on_deriv generalizing m with
  | C r => exact hC r m
  | X i => rw [mode_X_zero, h]
  | add P Q hP hQ => simp [hP, hQ]
  | mul P Q hP hQ =>
    refine ((hasSum_mode_mul m P Q).map Φ hΦ).unique ?_
    simpa [Function.comp_def, hP, hQ] using hasSum_mode_mul m (φ P) (φ Q)
  | deriv P hP => simp [hφ, hP]

/-! ### The values of the modes -/

section Eval

variable {R : Type*} [CommRing R] [Algebra k R]

attribute [local instance 1100] HahnSeries.instAlgebra

/-- Specialising the universal tuple to a tuple `q` with bounded poles gives the value of a
differential polynomial at `q`. -/
@[simp]
theorem mapCoeff_eval_universalValue (q : ι → R⸨X⸩) (hq : ∃ N, IsPoleBound q N)
    (P : DifferentialPolynomial k ι) :
    CompletedLaurentSeries.mapCoeff (eval (k := k) q hq)
        (hq.imp fun _ hN _ ↦ eval_eq_zero_of_proj_eq_zero hq hN) (universalValue k ι P) =
      lift (relativeLaurentSeriesDerivation k R) q P := by
  rw [universalValue, map_lift (E := relativeLaurentSeriesDerivation k R) _ _ (by simp)]
  simp

/-- **The modes as functions**: the value of `P[m]` at a tuple `q` with bounded poles is
`Res tᵐ P(q) dt`, the coefficient of `t^(-m-1)` in `P(q)`. -/
@[simp]
theorem eval_mode (q : ι → R⸨X⸩) (hq : ∃ N, IsPoleBound q N) (m : ℤ)
    (P : DifferentialPolynomial k ι) :
    eval q hq (mode m P) =
      (lift (relativeLaurentSeriesDerivation k R) q P).coeff (-1 - m) := by
  rw [← mapCoeff_eval_universalValue q hq, CompletedLaurentSeries.coeff_mapCoeff, mode_apply]

/-- **The value of a differential polynomial at a tuple of power series is a power series**: the
evaluation is compatible with the inclusion of the power series in the Laurent series. -/
theorem lift_ofPowerSeries (q : ι → PowerSeries R) (P : DifferentialPolynomial k ι) :
    lift (relativeLaurentSeriesDerivation k R) (fun i ↦ (q i : R⸨X⸩)) P =
      (lift (PowerSeries.derivative.restrictScalars k) q P : R⸨X⸩) := by
  simpa only [HahnSeries.coe_ofPowerSeriesAlg] using
    (map_lift (D := PowerSeries.derivative.restrictScalars k) q (HahnSeries.ofPowerSeriesAlg ℤ k)
      (fun f ↦ (relativeLaurentSeriesDerivation_ofPowerSeriesAlg k _ f).symm) P).symm

variable (k ι) in
/-- **A differential polynomial is determined by its mode of degree `-1`**, the constant coefficient
of its value at the universal tuple. The abelian group `k` has to be torsion-free: in characteristic
`p` the `p`-th derivative of an indeterminate has the value zero. -/
theorem mode_neg_one_injective [HasUniqueDiv k] :
    Function.Injective (mode (k := k) (ι := ι) (-1)) := by
  refine (injective_iff_map_eq_zero _).2 fun P hP ↦ ?_
  -- At the tuple `qᵢ = ∑ₙ y_(i,n) tⁿ`, the constant term of the `n`-th derivative is `n! y_(i,n)`.
  let q (i : ι) : PowerSeries (MvPolynomial (ι × ℕ) k) := .mk fun n ↦ X (i, n)
  have hq : (PowerSeries.constantCoeff.comp
      (lift (PowerSeries.derivative.restrictScalars k) q).toRingHom) =
        (rescale fun p : ι × ℕ ↦ (p.2.factorial : k)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun p ↦ ?_
    · simp [MvPolynomial.algHom_C, IsScalarTower.algebraMap_apply k (MvPolynomial (ι × ℕ) k)
        (PowerSeries (MvPolynomial (ι × ℕ) k))]
    · simp [q, Derivation.coe_restrictScalars, PowerSeries.constantCoeff_iterate_derivative]
  -- This constant term is the value of the mode of degree `-1`, so it vanishes for `P`.
  have h0 :
      PowerSeries.constantCoeff (lift (PowerSeries.derivative.restrictScalars k) q P) = 0 := by
    have h := eval_mode (k := k) (fun i ↦ (q i : (MvPolynomial (ι × ℕ) k)⸨X⸩))
      ⟨0, isPoleBound_zero_iff.2 fun i ↦ ⟨q i, rfl⟩⟩ (-1) P
    rw [hP, map_zero, lift_ofPowerSeries, sub_self] at h
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ)]
    exact_mod_cast h.symm
  have h : rescale (fun p : ι × ℕ ↦ (p.2.factorial : k)) P = 0 := by
    simpa [h0] using congr($hq P).symm
  -- So every coefficient of `P` vanishes after multiplication by a product of factorials.
  ext m
  replace h := congrArg (·.coeff m) h
  have hm : (m.prod fun p r ↦ (p.2.factorial : k) ^ r) =
      ((m.prod fun p r ↦ p.2.factorial ^ r : ℕ) : k) := by simp [Finsupp.prod]
  simp only [coeff_rescale, hm, ← nsmul_eq_mul] at h
  exact (nsmul_eq_zero_iff_right <| Finset.prod_ne_zero_iff.2 fun _ _ ↦
    pow_ne_zero _ (Nat.factorial_ne_zero _)).1 h

variable (k ι) in
/-- **A differential polynomial is determined by its value at the universal tuple**, if the abelian
group `k` is torsion-free. By `TauCeti.DifferentialPolynomial.mode_neg_one_injective` the constant
coefficient of the value suffices. -/
theorem universalValue_injective [HasUniqueDiv k] : Function.Injective (universalValue k ι) :=
  fun P Q h ↦ mode_neg_one_injective k ι (by rw [mode_apply, mode_apply, h])

variable (k ι) in
/-- The generic tuple of the stage `0` consists of power series, and so do the values of the
differential polynomials at it. -/
private theorem exists_lift_genericTuple_zero :
    ∃ φ : DifferentialPolynomial k ι →ₐ[k] PowerSeries (Stage ι k 0), ∀ P,
      lift (relativeLaurentSeriesDerivation k _) (genericTuple ι k 0) P =
        HahnSeries.ofPowerSeries ℤ _ (φ P) := by
  choose q hq using isPoleBound_zero_iff.1 (isPoleBound_genericTuple ι k 0)
  refine ⟨lift (PowerSeries.derivative.restrictScalars k) q, fun P ↦ ?_⟩
  rw [← lift_ofPowerSeries, funext hq]

/-- **The modes of nonnegative degree vanish at tuples of power series.** -/
theorem mode_mem_regularIdeal {m : ℤ} (hm : 0 ≤ m) (P : DifferentialPolynomial k ι) :
    mode m P ∈ regularIdeal ι k := by
  obtain ⟨φ, hφ⟩ := exists_lift_genericTuple_zero k ι
  rw [mem_regularIdeal_iff, ← eval_genericTuple, eval_mode, hφ]
  exact TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.1 ⟨_, rfl⟩ _ (by omega)

/-! ### The modes of index `-1` at tuples of power series -/

variable (k ι) in
/-- **The modes `P[-1]` at tuples of power series**, as elements of the stage `0` of the algebra of
functions. Since `P[-1]` sends a tuple `q` of power series to the constant coefficient of `P(q)`,
this is a homomorphism of algebras. -/
def modeNegOneHom : DifferentialPolynomial k ι →ₐ[k] Stage ι k 0 :=
  AlgHom.ofLinearMap ((proj (ι := ι) (k := k) 0).toLinearMap ∘ₗ mode (-1)) (by simp) fun P Q ↦ by
    obtain ⟨φ, hφ⟩ := exists_lift_genericTuple_zero k ι
    have h (P : DifferentialPolynomial k ι) :
        proj 0 (mode (-1) P) = PowerSeries.constantCoeff (φ P) := by
      rw [← eval_genericTuple, eval_mode, hφ, sub_self]
      simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (φ P) 0
    simp [h]

@[simp]
theorem modeNegOneHom_apply (P : DifferentialPolynomial k ι) :
    modeNegOneHom k ι P = proj 0 (mode (-1) P) :=
  (rfl)

/-- The mode of index `-1` of `yᵢ⁽ⁿ⁾` is `n! q_(i,n)`. -/
theorem modeNegOneHom_X (p : ι × ℕ) :
    modeNegOneHom k ι (X p) = (p.2.factorial : k) • X ⟨(p.1, p.2), by simp⟩ := by
  have hp : ((-1) ^ p.2 * (descPochhammer ℤ p.2).eval (-1) : ℤ) = p.2.factorial := by
    rw [← ascPochhammer_eval_neg_eq_descPochhammer, neg_neg, ascPochhammer_eval_one]
  rw [modeNegOneHom_apply, mode_X, hp, map_zsmul, sub_self, zero_add,
    proj_coord_of_le _ (by simp), natCast_zsmul, Nat.cast_smul_eq_nsmul]

section Rat

variable [Algebra ℚ k]

variable (k ι) in
/-- **Functions on tuples of power series are differential polynomials at `t = 0`.** Over a
`ℚ`-algebra, every polynomial in the coefficients `q_(i,j)`, `j ≥ 0`, of a tuple `q` of power series
is the constant coefficient `P[-1](q)` of `P(q)`, for exactly one differential polynomial `P`. -/
def modeNegOneEquiv : DifferentialPolynomial k ι ≃ₐ[k] Stage ι k 0 :=
  (rescaleEquiv fun p ↦ (IsUnit.natCast_factorial_of_algebra ℚ p.2).unit).trans <|
    renameEquiv k
      { toFun p := ⟨(p.1, p.2), by simp⟩
        invFun p := (p.val.1, p.val.2.toNat)
        left_inv p := by simp
        right_inv p := Subtype.ext <| Prod.ext rfl <|
          Int.toNat_of_nonneg (by simpa using p.property) }

/-- The homomorphism underlying the isomorphism is
`TauCeti.DifferentialPolynomial.modeNegOneHom`. -/
theorem coe_modeNegOneEquiv :
    (modeNegOneEquiv k ι : DifferentialPolynomial k ι →ₐ[k] Stage ι k 0) = modeNegOneHom k ι :=
  algHom_ext fun p ↦ by
    rw [modeNegOneHom_X]
    simp [modeNegOneEquiv, smul_eq_C_mul, -map_natCast]

@[simp]
theorem modeNegOneEquiv_apply (P : DifferentialPolynomial k ι) :
    modeNegOneEquiv k ι P = proj 0 (mode (-1) P) :=
  DFunLike.congr_fun coe_modeNegOneEquiv P

@[simp]
theorem modeNegOneEquiv_symm_proj_mode (P : DifferentialPolynomial k ι) :
    (modeNegOneEquiv k ι).symm (proj 0 (mode (-1) P)) = P := by
  rw [← modeNegOneEquiv_apply, AlgEquiv.symm_apply_apply]

/-- The function `q ↦ q_(i,n)` is the value at `t = 0` of `yᵢ⁽ⁿ⁾ / n!`. -/
@[simp]
theorem modeNegOneEquiv_symm_X (p : StageIndex ι 0) :
    (modeNegOneEquiv k ι).symm (X p) =
      algebraMap ℚ k (p.val.2.toNat.factorial : ℚ)⁻¹ • X (p.val.1, p.val.2.toNat) := by
  have hp : ((p.val.2.toNat : ℤ)) = p.val.2 := Int.toNat_of_nonneg (by simpa using p.property)
  rw [AlgEquiv.symm_apply_eq, map_smul, modeNegOneEquiv_apply, ← modeNegOneHom_apply,
    modeNegOneHom_X, smul_smul, ← map_natCast (algebraMap ℚ k), ← map_mul,
    inv_mul_cancel₀ (mod_cast Nat.factorial_ne_zero _), map_one, one_smul]
  exact congrArg X (Subtype.ext (Prod.ext rfl hp.symm))

end Rat

end Eval

/-! ### Differential operators at the universal tuple -/

open Derivation.OperatorRing (monomial_smul)

variable (k ι) in
/-- **The value of a differential operator at the universal tuple**: the homomorphism
`∑ pᵣ Xʳ ↦ ∑ pᵣ(q) (d/dt)ʳ` from the operators with coefficients in the differential polynomials to
those with coefficients in the completed Laurent series, where `q` is the universal tuple. -/
def universalOperator :
    (deriv k ι).OperatorRing →ₐ[k] ((derivative ι k).restrictScalars k).OperatorRing :=
  OreExtension.mapAlgHom (universalValue k ι) (fun _ ↦ rfl) fun P ↦ by simp

/-- The operator of multiplication by `P` has the multiplication by the value of `P` as value. -/
@[simp]
theorem universalOperator_C (P : DifferentialPolynomial k ι) :
    universalOperator k ι (OreExtension.C P) = OreExtension.C (universalValue k ι P) :=
  OreExtension.mapAlgHom_C ..

/-- The variable stands for `d/dt`, so its value is the variable. -/
@[simp]
theorem universalOperator_X : universalOperator k ι OreExtension.X = OreExtension.X :=
  OreExtension.mapAlgHom_X ..

/-- The value of `P Xʳ` at the universal tuple. -/
@[simp]
theorem universalOperator_monomial (r : ℕ) (P : DifferentialPolynomial k ι) :
    universalOperator k ι (OreExtension.monomial r P) =
      OreExtension.monomial r (universalValue k ι P) :=
  OreExtension.mapAlgHom_monomial ..

/-- The value at the universal tuple is applied to the coefficients. -/
@[simp]
theorem coeff_universalOperator (P : (deriv k ι).OperatorRing) (r : ℕ) :
    OreExtension.coeff (universalOperator k ι P) r =
      universalValue k ι (OreExtension.coeff P r) :=
  OreExtension.coeff_mapAlgHom ..

/-- The value at the universal tuple of a multiple of a differential operator by a differential
polynomial: both factors are evaluated. -/
@[simp]
theorem universalOperator_polynomial_smul (a : DifferentialPolynomial k ι)
    (P : (deriv k ι).OperatorRing) :
    universalOperator k ι (a • P) = universalValue k ι a • universalOperator k ι P :=
  OreExtension.mapAlgHom_smul ..

/-- **The value of the operator `P (d/dt)ʳ` at a monomial `c tᵐ`**: the coefficient of `tʲ` in
`P(q) (d/dt)ʳ (c tᵐ)` is `m (m - 1) ⋯ (m - r + 1) c` times the coefficient of `t^(j-m+r)` in
`P(q)`. -/
theorem coeff_universalOperator_monomial_smul_single (r : ℕ) (P : DifferentialPolynomial k ι)
    (m j : ℤ) (c : k) :
    coeff j (universalOperator k ι (OreExtension.monomial r P) •
        ofLaurentSeries ι k (HahnSeries.single m c)) =
      (descPochhammer ℤ r).eval m • c • coeff (j - m + r) (universalValue k ι P) := by
  rw [universalOperator_monomial, monomial_smul, Derivation.coe_restrictScalars,
    CompletedLaurentSeries.coeff_mul_iterate_derivative_single]

/-- **The values of a differential operator at the monomials**: the coefficient of `t^(-n-1)` in
`∑ pᵣ(q) (d/dt)ʳ (c tᵐ)` is `∑ m (m - 1) ⋯ (m - r + 1) c pᵣ[m + n - r]`. -/
theorem coeff_universalOperator_smul_single (P : (deriv k ι).OperatorRing) (m n : ℤ) (c : k) :
    coeff (-1 - n) (universalOperator k ι P • ofLaurentSeries ι k (HahnSeries.single m c)) =
      ∑ r ∈ P.toFinsupp.support,
        (descPochhammer ℤ r).eval m • c • mode (m + n - r) (OreExtension.coeff P r) := by
  conv_lhs => rw [← OreExtension.sum_monomial_eq P, map_sum, Finset.sum_smul, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [coeff_universalOperator_monomial_smul_single, mode_apply]
  congr 4
  ring

/-- The value of the operator `∑ pᵣ Xʳ` acts on completed Laurent series by
`x ↦ ∑ pᵣ(q) (d/dt)ʳ x`. -/
theorem universalOperator_smul_eq_sum (P : (deriv k ι).OperatorRing)
    (x : CompletedLaurentSeries ι k) :
    universalOperator k ι P • x =
      P.toFinsupp.sum fun r a ↦ universalValue k ι a * (derivative ι k)^[r] x := by
  let φ : DifferentialPolynomial k ι →+* CompletedLaurentSeries ι k := universalValue k ι
  have hφ (Q) : φ (deriv k ι Q) = (derivative ι k).restrictScalars k (φ Q) := by
    simp [φ]
  have h : universalOperator k ι P = Derivation.OperatorRing.map φ hφ P :=
    OreExtension.ext fun r ↦ (coeff_universalOperator P r).trans
      (Derivation.OperatorRing.coeff_map φ hφ P r).symm
  simpa only [h, φ, RingHom.coe_coe, Derivation.coe_restrictScalars] using
    Derivation.OperatorRing.map_smul_eq_sum φ hφ P x

/-- **The values of a differential operator at the monomials are natural.** If a homomorphism `Φ`
sends the modes of the coefficients `pᵣ` of an operator `P` to those of `φ pᵣ`, then it sends the
coefficients of the values of `P` to those of the image of `P` under `φ`. The rings of constants may
differ, and `Φ` only has to be additive. -/
theorem map_coeff_universalOperator_smul_single {K κ F : Type*} [CommRing K]
    {φ : DifferentialPolynomial k ι →+* DifferentialPolynomial K κ}
    (hφ : ∀ P, φ (deriv k ι P) = deriv K κ (φ P))
    [FunLike F (LaurentCoordinateAlgebra ι k) (LaurentCoordinateAlgebra κ K)]
    [AddMonoidHomClass F (LaurentCoordinateAlgebra ι k) (LaurentCoordinateAlgebra κ K)] {Φ : F}
    {P : (deriv k ι).OperatorRing} (hΦ : ∀ m r, Φ (mode m (OreExtension.coeff P r)) =
      mode m (φ (OreExtension.coeff P r))) (m n : ℤ) :
    Φ (coeff n (universalOperator k ι P • ofLaurentSeries ι k (HahnSeries.single m 1))) =
      coeff n (universalOperator K κ (Derivation.OperatorRing.map φ hφ P) •
        ofLaurentSeries κ K (HahnSeries.single m 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = -1 - n' := ⟨-1 - n, (sub_sub_cancel _ _).symm⟩
  simp only [coeff_universalOperator_smul_single, Derivation.OperatorRing.toFinsupp_map, map_sum,
    map_zsmul, one_smul, OreExtension.coeff_def]
  refine .trans (Finset.sum_congr rfl fun r _ ↦ ?_) (Finsupp.sum_mapRange_index (f := φ)
    (hf := map_zero φ) (g := P.toFinsupp)
    (h := fun r a ↦ (descPochhammer ℤ r).eval m • mode (m + n - r) a) (by simp)).symm
  rw [← OreExtension.coeff_def, hΦ]

/-! ### Bidifferential operators at the universal tuple -/

/-- **The value of a bidifferential operator at the universal tuple.** A finitely supported family
of differential polynomials `p_(r,s)` stands for the polynomial `∑ p_(r,s) λʳ μˢ` in two variables,
or for the bidifferential operator `(x, y) ↦ ∑ p_(r,s) x⁽ʳ⁾ y⁽ˢ⁾`. Its value at two completed
Laurent series `x` and `y` is `∑ p_(r,s)(q) x⁽ʳ⁾ y⁽ˢ⁾`, where `q` is the universal tuple. -/
def universalBidifferential (x y : CompletedLaurentSeries ι k) :
    (ℕ × ℕ →₀ DifferentialPolynomial k ι) →ₗ[k] CompletedLaurentSeries ι k :=
  Finsupp.lsum k fun p ↦
    LinearMap.mulRight k ((derivative ι k)^[p.1] x * (derivative ι k)^[p.2] y) ∘ₗ
      (universalValue k ι).toLinearMap

/-- The value of a bidifferential operator as a sum over its coefficients. -/
theorem universalBidifferential_apply (x y : CompletedLaurentSeries ι k)
    (Z : ℕ × ℕ →₀ DifferentialPolynomial k ι) :
    universalBidifferential x y Z = Z.sum fun p a ↦
      universalValue k ι a * ((derivative ι k)^[p.1] x * (derivative ι k)^[p.2] y) :=
  (rfl)

/-- The value of the bidifferential operator `(x, y) ↦ a x⁽ʳ⁾ y⁽ˢ⁾`. -/
@[simp]
theorem universalBidifferential_single (x y : CompletedLaurentSeries ι k) (p : ℕ × ℕ)
    (a : DifferentialPolynomial k ι) :
    universalBidifferential x y (.single p a) =
      universalValue k ι a * ((derivative ι k)^[p.1] x * (derivative ι k)^[p.2] y) := by
  simp [universalBidifferential_apply]

/-- **A bidifferential operator is determined by its values at the pairs of monomials** `tᵐ` and
`tⁿ` at the universal tuple. It suffices to compare the constant coefficients of the values, for the
pairs `(m, n)` of orders in `x` and `y` of the terms of the difference. As in
`TauCeti.DifferentialPolynomial.mode_neg_one_injective`, the abelian group `k` has to be
torsion-free. -/
theorem finsupp_ext_of_coeff_universalBidifferential [HasUniqueDiv k]
    {Z W : ℕ × ℕ →₀ DifferentialPolynomial k ι}
    (h : ∀ p ∈ (Z - W).support,
      coeff 0 (universalBidifferential (ofLaurentSeries ι k (HahnSeries.single (p.1 : ℤ) 1))
          (ofLaurentSeries ι k (HahnSeries.single (p.2 : ℤ) 1)) Z) =
        coeff 0 (universalBidifferential (ofLaurentSeries ι k (HahnSeries.single (p.1 : ℤ) 1))
          (ofLaurentSeries ι k (HahnSeries.single (p.2 : ℤ) 1)) W)) : Z = W := by
  rw [← sub_eq_zero]
  by_contra hne
  -- For a minimal pair `p` of orders, only the term of order `p` contributes at `p`: the
  -- derivatives of a monomial `tᵐ` of order greater than `m` vanish.
  obtain ⟨p, hp⟩ := (Z - W).support.exists_minimal (Finsupp.support_nonempty_iff.2 hne)
  have hD (r : ℕ) : (derivative ι k)^[r] (ofLaurentSeries ι k (HahnSeries.single (r : ℤ) 1)) =
      r.factorial • 1 := by
    simp [iterate_derivative_ofLaurentSeries_single, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_self]
  have hD' {m r : ℕ} (hmr : m < r) :
      (derivative ι k)^[r] (ofLaurentSeries ι k (HahnSeries.single (m : ℤ) 1)) = 0 := by
    simp [iterate_derivative_ofLaurentSeries_single, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_zero_iff_lt.2 hmr]
  have h0 := sub_eq_zero.2 (h p hp.1)
  rw [← map_sub, ← map_sub, universalBidifferential_apply, Finsupp.sum,
    Finset.sum_eq_single_of_mem p hp.1 fun q hq hqp ↦ ?_] at h0
  · have hn : (p.1.factorial * p.2.factorial) • (Z - W) p = 0 := mode_neg_one_injective k ι <| by
      rw [map_zero, ← h0, mode_apply, hD, hD, sub_self, map_nsmul, smul_mul_smul_comm, one_mul,
        mul_smul_comm, mul_one]
    have : HasUniqueDiv (DifferentialPolynomial k ι) := .of_isTorsionFree ℕ _
    exact Finsupp.mem_support_iff.1 hp.1 <| (nsmul_eq_zero_iff_right <|
      mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).1 hn
  · rcases not_and_or.1 fun hle : q.1 ≤ p.1 ∧ q.2 ≤ p.2 ↦ hqp (hp.eq_of_le hq hle) with hlt | hlt
    · rw [hD' (not_le.1 hlt), zero_mul, mul_zero]
    · rw [hD' (not_le.1 hlt), mul_zero, mul_zero]

/-- **A differential operator is determined by its values at the monomials** at the universal tuple:
two operators are equal if their values at `tᵐ` have the same constant coefficient for the orders
`m` of the terms of their difference. As in
`TauCeti.DifferentialPolynomial.mode_neg_one_injective`, the abelian group `k` has to be
torsion-free. -/
theorem operatorRing_ext_of_coeff_universalOperator [HasUniqueDiv k]
    {P Q : (deriv k ι).OperatorRing}
    (h : ∀ m ∈ (P - Q).toFinsupp.support,
      coeff 0 (universalOperator k ι P • ofLaurentSeries ι k (HahnSeries.single (m : ℤ) 1)) =
        coeff 0 (universalOperator k ι Q • ofLaurentSeries ι k (HahnSeries.single (m : ℤ) 1))) :
    P = Q := by
  -- A differential operator is a bidifferential operator of order zero in the second variable.
  let j : ℕ ↪ ℕ × ℕ := .sectL ℕ 0
  have hj (R : (deriv k ι).OperatorRing) (m : ℕ) :
      universalBidifferential (ofLaurentSeries ι k (HahnSeries.single ((j m).1 : ℤ) 1))
          (ofLaurentSeries ι k (HahnSeries.single ((j m).2 : ℤ) 1)) (R.toFinsupp.embDomain j) =
        universalOperator k ι R • ofLaurentSeries ι k (HahnSeries.single (m : ℤ) 1) := by
    simp [universalBidifferential_apply, universalOperator_smul_eq_sum, Finsupp.sum_embDomain, j]
  refine OreExtension.toFinsupp_injective <| Finsupp.embDomain_injective j <|
    finsupp_ext_of_coeff_universalBidifferential fun p hp ↦ ?_
  have hsub :
      P.toFinsupp.embDomain j - Q.toFinsupp.embDomain j = (P - Q).toFinsupp.embDomain j := by
    rw [sub_eq_iff_eq_add, ← Finsupp.embDomain_add, ← OreExtension.toFinsupp_add, sub_add_cancel]
  rw [hsub, Finsupp.support_embDomain, Finset.mem_map] at hp
  obtain ⟨m, hm, rfl⟩ := hp
  rw [hj, hj, h m hm]

end TauCeti.DifferentialPolynomial
