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
import Mathlib.Order.Filter.AtTopBot.Group
import TauCeti.RingTheory.LaurentSeries.Basic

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
* `TauCeti.DifferentialPolynomial.map_mode`: homomorphisms of differential algebras and of
  coordinate algebras which correspond on the indeterminates correspond on all modes.
* `TauCeti.DifferentialPolynomial.universalValue_injective`,
  `TauCeti.DifferentialPolynomial.mode_ext`: a differential polynomial is determined by its value at
  the universal tuple, and by its modes, if `k` is torsion-free as an abelian group.
* `TauCeti.DifferentialPolynomial.lift_ofPowerSeries`: the value of a differential polynomial at a
  tuple of power series is a power series.
* `TauCeti.DifferentialPolynomial.mode_mem_regularIdeal`: the modes `P[m]` with `m ≥ 0` vanish at
  tuples of power series.
* `TauCeti.DifferentialPolynomial.coeff_universalOperator_smul_single`: the values of a differential
  operator at the monomials, in terms of modes.
* `TauCeti.DifferentialPolynomial.universalOperator_ext`: a differential operator is determined by
  these values, if `k` is torsion-free as an abelian group.
* `TauCeti.DifferentialPolynomial.universalBidifferential_ext`: the same for bidifferential
  operators and pairs of monomials.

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
open CompletedLaurentSeries (coeff derivative ofLaurentSeries universalTuple)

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

/-- **Modes are natural.** Let `φ` be a homomorphism of differential algebras between differential
polynomials, and `Φ` a continuous homomorphism between the algebras of functions on tuples of
Laurent series. If `Φ` sends the modes of the indeterminates `yᵢ` to those of `φ yᵢ`, then it sends
the modes of every `P` to those of `φ P`. -/
theorem map_mode {κ : Type*} {φ : DifferentialPolynomial k ι →ₐ[k] DifferentialPolynomial k κ}
    (hφ : ∀ P, φ (deriv k ι P) = deriv k κ (φ P))
    {Φ : LaurentCoordinateAlgebra ι k →ₐ[k] LaurentCoordinateAlgebra κ k} (hΦ : Continuous Φ)
    (h : ∀ i m, Φ (coord i (-1 - m)) = mode m (φ (X (i, 0)))) (m : ℤ)
    (P : DifferentialPolynomial k ι) : Φ (mode m P) = mode m (φ P) := by
  induction P using induction_on_deriv generalizing m with
  | C a => simp only [mode_C, algHom_C, algebraMap_eq]; split_ifs <;> simp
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

/-- A differential polynomial whose value at the universal tuple vanishes has the value zero at
every tuple of power series. -/
private theorem lift_derivative_eq_zero (q : ι → PowerSeries R) {P : DifferentialPolynomial k ι}
    (hP : universalValue k ι P = 0) :
    lift (PowerSeries.derivative.restrictScalars k) q P = 0 := by
  have hq : ∃ N, IsPoleBound (fun i ↦ (q i : R⸨X⸩)) N :=
    ⟨0, isPoleBound_zero_iff.2 fun i ↦ ⟨q i, rfl⟩⟩
  refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_
  rw [← lift_ofPowerSeries, map_zero, ← mapCoeff_eval_universalValue _ hq, hP, map_zero]

variable (k ι) in
/-- **A differential polynomial is determined by its value at the universal tuple.** The abelian
group `k` has to be torsion-free: in characteristic `p` the `p`-th derivative of an indeterminate
has the value zero. -/
theorem universalValue_injective [HasUniqueDiv k] : Function.Injective (universalValue k ι) := by
  refine (injective_iff_map_eq_zero _).2 fun P hP ↦ ?_
  -- At the tuple `qᵢ = ∑ₙ y_(i,n) tⁿ`, the constant term of the `n`-th derivative is `n! y_(i,n)`.
  let q (i : ι) : PowerSeries (MvPolynomial (ι × ℕ) k) := .mk fun n ↦ X (i, n)
  have hq : (PowerSeries.constantCoeff.comp
      (lift (PowerSeries.derivative.restrictScalars k) q).toRingHom) =
        (rescale fun p : ι × ℕ ↦ (p.2.factorial : k)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun p ↦ ?_
    · simp [MvPolynomial.algHom_C, IsScalarTower.algebraMap_apply k (MvPolynomial (ι × ℕ) k)
        (PowerSeries (MvPolynomial (ι × ℕ) k))]
    · simp [q, -PowerSeries.coeff_zero_eq_constantCoeff, Nat.descFactorial_self,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Derivation.coe_restrictScalars,
        PowerSeries.coeff_iterate_derivative_eq_descFactorial]
  have h : rescale (fun p : ι × ℕ ↦ (p.2.factorial : k)) P = 0 := by
    simpa [lift_derivative_eq_zero q hP] using congr($hq P).symm
  -- So every coefficient of `P` vanishes after multiplication by a product of factorials.
  ext m
  replace h := congrArg (·.coeff m) h
  have hm : (m.prod fun p r ↦ (p.2.factorial : k) ^ r) =
      ((m.prod fun p r ↦ p.2.factorial ^ r : ℕ) : k) := by simp [Finsupp.prod]
  simp only [coeff_rescale, hm, ← nsmul_eq_mul] at h
  exact (nsmul_eq_zero_iff_right <| Finset.prod_ne_zero_iff.2 fun _ _ ↦
    pow_ne_zero _ (Nat.factorial_ne_zero _)).1 h

/-- **A differential polynomial is determined by its modes**, if the abelian group `k` is
torsion-free. -/
theorem mode_ext [HasUniqueDiv k] {P Q : DifferentialPolynomial k ι}
    (h : ∀ m, mode m P = mode m Q) : P = Q :=
  universalValue_injective k ι <| CompletedLaurentSeries.ext fun j ↦ by
    rw [coeff_universalValue, coeff_universalValue, h]

/-- **The modes of nonnegative degree vanish at tuples of power series.** -/
theorem mode_mem_regularIdeal {m : ℤ} (hm : 0 ≤ m) (P : DifferentialPolynomial k ι) :
    mode m P ∈ regularIdeal ι k := by
  -- The generic tuple of the stage `0` consists of power series, so the value of `P` is one too.
  choose q hq using isPoleBound_zero_iff.1 (isPoleBound_genericTuple ι k 0)
  rw [mem_regularIdeal_iff, ← eval_genericTuple, eval_mode, ← funext hq, lift_ofPowerSeries]
  exact TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.1 ⟨_, rfl⟩ _ (by omega)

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
  conv_lhs => rw [← OreExtension.sum_monomial_eq P, map_sum, Finset.sum_smul]
  simp only [universalOperator_monomial, monomial_smul, Derivation.coe_restrictScalars, Finsupp.sum,
    OreExtension.coeff_def]

/-- **A differential operator is determined by its values at the monomials** at the universal tuple:
two operators are equal if they have the same value at `tᵐ` for the orders `m` of the terms of their
difference. As in `TauCeti.DifferentialPolynomial.universalValue_injective`, the abelian group `k`
has to be torsion-free. -/
theorem universalOperator_ext [HasUniqueDiv k] {P Q : (deriv k ι).OperatorRing}
    (h : ∀ m ∈ (P - Q).toFinsupp.support,
      universalOperator k ι P • ofLaurentSeries ι k (HahnSeries.single (m : ℤ) 1) =
        universalOperator k ι Q • ofLaurentSeries ι k (HahnSeries.single (m : ℤ) 1)) : P = Q := by
  rw [← sub_eq_zero]
  refine OreExtension.ext fun r ↦ universalValue_injective k ι ?_
  rw [OreExtension.coeff_zero, map_zero]
  by_cases hr : r ∈ (P - Q).toFinsupp.support
  · refine CompletedLaurentSeries.eq_zero_of_forall_sum_mul_iterate_derivative_single
      (x := fun r ↦ universalValue k ι (OreExtension.coeff (P - Q) r)) (fun m hm ↦ ?_) hr
    have h' := universalOperator_smul_eq_sum (P - Q)
      (ofLaurentSeries ι k (HahnSeries.single (m : ℤ) 1))
    rw [map_sub, sub_smul, h m hm, sub_self] at h'
    simpa only [Finsupp.sum, OreExtension.coeff_def] using h'.symm
  · rw [OreExtension.coeff_def, Finsupp.notMem_support_iff.1 hr, map_zero]

/-- **The values of a differential operator at the monomials are natural.** If a homomorphism `Φ`
sends the modes of every `P` to those of `φ P`, then it sends the coefficients of the values of an
operator to those of its image under `φ`. The rings of constants may differ, and `Φ` only has to be
additive. -/
theorem map_coeff_universalOperator_smul_single {K κ F : Type*} [CommRing K]
    {φ : DifferentialPolynomial k ι →+* DifferentialPolynomial K κ}
    (hφ : ∀ P, φ (deriv k ι P) = deriv K κ (φ P))
    [FunLike F (LaurentCoordinateAlgebra ι k) (LaurentCoordinateAlgebra κ K)]
    [AddMonoidHomClass F (LaurentCoordinateAlgebra ι k) (LaurentCoordinateAlgebra κ K)] {Φ : F}
    (hΦ : ∀ m P, Φ (mode m P) = mode m (φ P)) (P : (deriv k ι).OperatorRing) (m n : ℤ) :
    Φ (coeff n (universalOperator k ι P • ofLaurentSeries ι k (HahnSeries.single m 1))) =
      coeff n (universalOperator K κ (Derivation.OperatorRing.map φ hφ P) •
        ofLaurentSeries κ K (HahnSeries.single m 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = -1 - n' := ⟨-1 - n, (sub_sub_cancel _ _).symm⟩
  simp only [coeff_universalOperator_smul_single, Derivation.OperatorRing.toFinsupp_map, map_sum,
    map_zsmul, one_smul, hΦ, OreExtension.coeff_def]
  exact (Finsupp.sum_mapRange_index (f := φ) (hf := map_zero φ) (g := P.toFinsupp)
    (h := fun r a ↦ (descPochhammer ℤ r).eval m • mode (m + n - r) a) (by simp)).symm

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
`tⁿ` at the universal tuple: it suffices that `m` runs over the orders in `x`, and `n` over the
orders in `y`, of the terms of the difference. As in
`TauCeti.DifferentialPolynomial.universalOperator_ext`, the abelian group `k` has to be
torsion-free. -/
theorem universalBidifferential_ext [HasUniqueDiv k]
    {Z W : ℕ × ℕ →₀ DifferentialPolynomial k ι}
    (h : ∀ m ∈ (Z - W).support.image Prod.fst, ∀ n ∈ (Z - W).support.image Prod.snd,
      universalBidifferential (ofLaurentSeries ι k (HahnSeries.single (m : ℤ) 1))
          (ofLaurentSeries ι k (HahnSeries.single (n : ℤ) 1)) Z =
        universalBidifferential (ofLaurentSeries ι k (HahnSeries.single (m : ℤ) 1))
          (ofLaurentSeries ι k (HahnSeries.single (n : ℤ) 1)) W) : Z = W := by
  classical
  rw [← sub_eq_zero]
  set Y := Z - W with hY
  have h' (m : ℕ) (hm : m ∈ Y.support.image Prod.fst) (n : ℕ) (hn : n ∈ Y.support.image Prod.snd) :
      ∑ s ∈ Y.support.image Prod.snd, (∑ r ∈ Y.support.image Prod.fst,
      universalValue k ι (Y (r, s)) *
        (derivative ι k)^[r] (ofLaurentSeries ι k (HahnSeries.single (m : ℤ) 1))) *
          (derivative ι k)^[s] (ofLaurentSeries ι k (HahnSeries.single (n : ℤ) 1)) = 0 := by
    rw [← sub_eq_zero.2 (h m hm n hn), ← map_sub, ← hY, universalBidifferential_apply,
      Finsupp.sum_of_support_subset Y (s := Y.support.image Prod.fst ×ˢ Y.support.image Prod.snd)
        Finset.subset_product _ (by simp), Finset.sum_product_right]
    simp [Finset.sum_mul, mul_assoc]
  ext1 ⟨r, s⟩
  by_contra hne
  have hmem : (r, s) ∈ Y.support := Finsupp.mem_support_iff.2 hne
  refine hne (universalValue_injective k ι ?_)
  rw [zero_apply, map_zero]
  -- The differential operators in `y`, and then those in `x`, are determined by these values.
  exact CompletedLaurentSeries.eq_zero_of_forall_sum_mul_iterate_derivative_single
    (x := fun r ↦ universalValue k ι (Y (r, s))) (fun m hm ↦
      CompletedLaurentSeries.eq_zero_of_forall_sum_mul_iterate_derivative_single (h' m hm)
        (Finset.mem_image_of_mem _ hmem))
    (Finset.mem_image_of_mem _ hmem)

end TauCeti.DifferentialPolynomial
