/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.MvPowerSeries.Ideal
public import TauCeti.RingTheory.PowerSeries.Basic
-- Proof-only: coefficients of products of series with coefficients in ideals.
import Mathlib.RingTheory.PowerSeries.CoeffMulMem
import Mathlib.Algebra.CharP.Algebra
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
-- Proof-only: Krull's principal ideal theorem, and noetherianity of `R⟦X⟧` for noetherian `R`.
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.PowerSeries.Ideal
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.QuotSMulTop
-- Proof-only: `prime_C_iff` is the one-variable case of the multivariate statement.
import TauCeti.RingTheory.MvPowerSeries.Dvd

/-!
# Kernels of the coefficient maps of power series

The kernel of the constant coefficient `R⟦X⟧ →+* R` is the ideal `(X)`, and the constant
coefficient is a local homomorphism: a power series is a unit exactly when its constant
coefficient is.

For a ring homomorphism `f : R →+* S` with finitely generated kernel, the kernel of the induced
map `R⟦X⟧ →+* S⟦X⟧` is the extension of `ker f` along the constant embedding `C`. This is the
one-variable form of `MvPowerSeries.ker_map_of_fg`. When `ker f = (u)` is principal, the kernel
of the induced map is the principal ideal `(C u)`.

Applied to the quotient map `R → R ⧸ (r)`, whose kernel is principal, this identifies
`R⟦X⟧ ⧸ (r)` with `(R ⧸ (r))⟦X⟧`. Hence a constant series `C r` is a prime element of `R⟦X⟧`
exactly when `r` is a prime element of `R`, as for polynomials (`Polynomial.prime_C_iff`); this is
the one-variable case of `MvPowerSeries.prime_C_iff`. Over a local domain with a prime `ϖ`, a
series with nonzero reduction modulo the maximal ideal is not divisible by `C ϖ`, so it acts
injectively on `R⟦X⟧ ⧸ (ϖ ^ m)`.

A series whose coefficients lie in an ideal `J` has square zero after mapping along any ring
homomorphism whose kernel contains `J * J`. For a finitely generated ideal `I`, the same kernel
computation describes `I.map C` by its coefficients and shows that it is prime when `I` is.
Reducing to finitely generated subideals, `X` is a nonzerodivisor modulo `I.map C` for every
ideal `I`.

For any `f : R →+* S`, a product of `n` series in the kernel of `R⟦X⟧ →+* S⟦X⟧` has coefficients in
`(ker f) ^ n`. So this kernel is nilpotent when `ker f` is, even if `ker f` is not finitely
generated.

Finally, the ideals `(X ^ n)` intersect in `0`, so a series is determined by its images in the
truncated rings `R⟦X⟧ ⧸ (X ^ n)`.

## Main results

* `PowerSeries.ker_constantCoeff`, `PowerSeries.ker_constantCoeffAlgHom`,
  `PowerSeries.quotientSpanXAlgEquiv`: the constant coefficient, as an `A`-algebra homomorphism
  `S⟦X⟧ →ₐ[A] S`, has kernel `(X)`, giving the `A`-algebra isomorphism `S⟦X⟧ ⧸ (X) ≃ₐ[A] S`.
  Through it, `S⟦X⟧ ⧸ (X)` has characteristic `p` and is perfect when `S` is.
* `PowerSeries.constantCoeffAlgHomOfX`: the constant coefficient `A⟦X⟧ → A` as a `k⟦X⟧`-algebra
  map, when `X` acts by zero on `A`.
* `PowerSeries.quotientSpanXAlgEquiv_comp_mk`, `Polynomial.map_mk_span_X_eq_X_pow_iff`: the
  constant coefficient is reduction modulo `(X)` followed by this isomorphism, so a polynomial over
  `S⟦X⟧` is congruent to `X ^ n` modulo `(X)` exactly when its constant coefficients form `X ^ n`.
* `PowerSeries.mk_span_X_eq_iff`: two power series are congruent modulo `(X)` exactly when their
  constant coefficients agree.
* `PowerSeries.span_X_pair_eq_top_iff`: the ideal `(X, f)` is the unit ideal exactly when the
  constant coefficient of `f` is a unit.
* `PowerSeries.isLeftRegular_natCast_quotient_span_X_iff`: a natural number is left-regular in
  `S⟦X⟧ ⧸ (X)` exactly when it is left-regular in `S`.
* `PowerSeries.rank_quotSMulTop_X_eq_rank_quotient`: through this isomorphism, the `S`-rank of
  `M ⧸ X M` for an `S⟦X⟧`-module `M` is its rank over `S⟦X⟧ ⧸ (X)`.
* `PowerSeries.quotSMulTopXPiEquiv`: the constant coefficients identify the reduction
  `R⟦X⟧ ^ ι ⧸ X R⟦X⟧ ^ ι` with `R ^ ι`; `PowerSeries.rank_quotSMulTop_X_pi` and
  `PowerSeries.finrank_quotSMulTop_X_pi` compute its rank.
* `PowerSeries.height_span_X`: over a nontrivial noetherian ring, `(X)` has height one.
* `PowerSeries.comap_map_span_X`: along an injective change of coefficients, `(X)` pulls back to
  `(X)`; `PowerSeries.map_algebraMap_span_X`: along any extension of coefficients, `(X)` extends
  to `(X)`.
* `PowerSeries.span_X_subtype_lTensor_injective`: along any extension of coefficients `R → S`, the
  ideal `(X)` of `R⟦X⟧` stays a submodule after tensoring with `S⟦X⟧`.
* `PowerSeries.isLocalHom_constantCoeff` and `PowerSeries.isLocalHom_algebraMap`: the constant
  coefficient and the inclusion of the constant series are local homomorphisms.
* `AlgHom.isLocalHom_powerSeries`: an `R`-algebra homomorphism from a local `R`-algebra to `R⟦X⟧`
  is local.
* `PowerSeries.ker_map_of_fg`: `ker (map f) = (ker f).map C` when `ker f` is finitely generated.
* `PowerSeries.ker_map_of_ker_eq_span_singleton`: `ker (map f) = (C u)` when `ker f = (u)`.
* `PowerSeries.mem_map_C_iff_of_fg`, `PowerSeries.isPrime_map_C_of_fg`: for a finitely generated
  ideal `I`, the series in `I.map C` are those with all coefficients in `I`, and `I.map C` is prime
  when `I` is.
* `PowerSeries.quotientMapCEquiv`: for a finitely generated ideal `I`, reducing coefficients
  modulo `I` identifies `R⟦X⟧ ⧸ I.map C` with `(R ⧸ I)⟦X⟧`.
* `PowerSeries.X_pow_mul_mem_map_C_iff`: for any ideal `I`, `X ^ k` is a nonzerodivisor modulo
  `I.map C`.
* `PowerSeries.prime_C_iff`: `C r` is prime in `R⟦X⟧` if and only if `r` is prime in `R`.
* `PowerSeries.torsionBy_quotient_span_C_pow_eq_bot`: a series with nonzero reduction modulo the
  maximal ideal has no nonzero torsion on `R⟦X⟧ ⧸ (ϖ ^ m)` for a prime `ϖ` of a local domain.
* `PowerSeries.sq_map_eq_zero_of_coeff_mem`: a series with coefficients in `J` squares to zero
  after mapping along a ring homomorphism whose kernel contains `J * J`.
* `PowerSeries.coeff_mem_ker_pow`, `PowerSeries.isNilpotent_ker_map`,
  `PowerSeries.isNilpotent_ker_mapAlgHom`: the series in the `n`th power of `ker (map f)` have
  coefficients in `(ker f) ^ n`, so `ker (map f)` is nilpotent when `ker f` is.
* `PowerSeries.mapAlgHom_surjective`: a surjective homomorphism of coefficient algebras is
  surjective on power series.
* `PowerSeries.iInf_span_X_pow_eq_bot`, `PowerSeries.eq_of_forall_mk_span_X_pow_eq`: the ideals
  `(X ^ n)` intersect in `0`, so a series is determined by its images in all `R⟦X⟧ ⧸ (X ^ n)`.
* `PowerSeries.span_X_pow_pow_le`, `PowerSeries.span_X_pow_le_comap_mapAlgHom`: the powers of
  `(X ^ N)`, and its image under a change of coefficients, are contained in ideals `(X ^ M)`.
* `PowerSeries.isNilpotent_map_mk_span_X_pow`: for `N ≠ 0` the ideal `(X ^ N)` is nilpotent modulo
  every `(X ^ M)`.
-/

public section

namespace PowerSeries

section ConstantCoeff

variable {R : Type*}

/-- The kernel of the constant coefficient map on `R⟦X⟧` is the ideal generated by `X`. -/
theorem ker_constantCoeff [Semiring R] :
    RingHom.ker (constantCoeff (R := R)) = Ideal.span {X} := by
  ext f
  rw [RingHom.mem_ker, ← X_dvd_iff, Ideal.mem_span_singleton']
  -- `X` is central, so left and right multiples of `X` agree.
  exact exists_congr fun g ↦ by rw [X_mul, eq_comm]

/-- The ideal `(X)` of `R⟦X⟧` is two-sided, being the kernel of the constant coefficient. -/
instance _root_.TauCeti.PowerSeries.isTwoSided_span_X [Semiring R] :
    (Ideal.span {(X : R⟦X⟧)}).IsTwoSided := by
  rw [← ker_constantCoeff]
  infer_instance

/-- The kernel of `PowerSeries.constantCoeffAlgHom` is the ideal generated by `X`. -/
theorem ker_constantCoeffAlgHom {A S : Type*} [CommSemiring A] [Semiring S] [Algebra A S] :
    RingHom.ker (constantCoeffAlgHom A (S := S) : S⟦X⟧ →+* S) = Ideal.span {X} := by
  rw [constantCoeffAlgHom_toRingHom, ker_constantCoeff]

/-- The constant coefficient induces an `A`-algebra isomorphism `S⟦X⟧ ⧸ (X) ≃ₐ[A] S`. -/
noncomputable def quotientSpanXAlgEquiv (A S : Type*) [CommSemiring A] [Ring S] [Algebra A S] :
    (S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) ≃ₐ[A] S :=
  (Ideal.quotientEquivAlgOfEq A ker_constantCoeffAlgHom.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := (constantCoeffAlgHom A : S⟦X⟧ →ₐ[A] S))
      fun s ↦ (constantCoeff_surj s).imp fun f ↦ (constantCoeffAlgHom_apply f).trans)

section AlgebraOfX

variable {k A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A] [Algebra k⟦X⟧ A]
  [IsScalarTower k k⟦X⟧ A]

/-- If `X` acts by zero on a `k⟦X⟧`-algebra `A`, every power series acts through its constant
coefficient. -/
theorem algebraMap_eq_algebraMap_constantCoeff (hX : algebraMap k⟦X⟧ A X = 0) (f : k⟦X⟧) :
    algebraMap k⟦X⟧ A f = algebraMap k A (constantCoeff f) := by
  conv_lhs => rw [eq_X_mul_shift_add_const f]
  simp [hX, IsScalarTower.algebraMap_apply k k⟦X⟧ A]

/-- The constant coefficient `A⟦X⟧ → A` as a `k⟦X⟧`-algebra map, for a `k⟦X⟧`-algebra `A` on which
`X` acts by zero. -/
def constantCoeffAlgHomOfX (hX : algebraMap k⟦X⟧ A X = 0) : A⟦X⟧ →ₐ[k⟦X⟧] A where
  toRingHom := constantCoeff
  commutes' f := by
    simp [algebraMap_apply'', algebraMap_eq_algebraMap_constantCoeff hX]

@[simp]
theorem constantCoeffAlgHomOfX_apply (hX : algebraMap k⟦X⟧ A X = 0) (f : A⟦X⟧) :
    constantCoeffAlgHomOfX hX f = constantCoeff f :=
  (rfl)

end AlgebraOfX

section Ring

variable {A S : Type*} [CommSemiring A] [Ring S] [Algebra A S]

/-- `PowerSeries.quotientSpanXAlgEquiv` sends the class of `f` to its constant coefficient. -/
@[simp]
theorem quotientSpanXAlgEquiv_mk (f : S⟦X⟧) :
    quotientSpanXAlgEquiv A S (Ideal.Quotient.mk _ f) = constantCoeff f := by
  rw [quotientSpanXAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk]
  exact (Ideal.quotientKerAlgEquivOfSurjective_mk _ f).trans (constantCoeffAlgHom_apply f)

/-- The inverse of `PowerSeries.quotientSpanXAlgEquiv` sends `s : S` to the class of `C s`. -/
@[simp]
theorem quotientSpanXAlgEquiv_symm_apply (s : S) :
    (quotientSpanXAlgEquiv A S).symm s = Ideal.Quotient.mk _ (C s) := by
  rw [AlgEquiv.symm_apply_eq, quotientSpanXAlgEquiv_mk, constantCoeff_C]

variable (A S) in
/-- The constant coefficient factors as reduction modulo `(X)` followed by
`PowerSeries.quotientSpanXAlgEquiv`. -/
theorem quotientSpanXAlgEquiv_comp_mk :
    ((quotientSpanXAlgEquiv A S : (S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) →+* S).comp
      (Ideal.Quotient.mk _)) = constantCoeff :=
  RingHom.ext quotientSpanXAlgEquiv_mk

/-- Two power series are congruent modulo `X` exactly when their constant coefficients agree. -/
theorem mk_span_X_eq_iff {f g : S⟦X⟧} :
    Ideal.Quotient.mk (Ideal.span {X}) f = Ideal.Quotient.mk (Ideal.span {X}) g ↔
      constantCoeff f = constantCoeff g := by
  rw [← (quotientSpanXAlgEquiv ℕ S).injective.eq_iff, quotientSpanXAlgEquiv_mk,
    quotientSpanXAlgEquiv_mk]

/-- The ideal `(X, f)` of `R⟦X⟧` is the unit ideal if and only if the constant coefficient of `f` is
a unit of `R`. -/
theorem span_X_pair_eq_top_iff {R : Type*} [CommRing R] {f : R⟦X⟧} :
    Ideal.span {X, f} = ⊤ ↔ IsUnit (constantCoeff f) := by
  refine ⟨fun h ↦ ?_, fun h ↦ Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp))
    (isUnit_iff_constantCoeff.2 h)⟩
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 ((Ideal.eq_top_iff_one _).1 h)
  exact .of_mul_eq_one_right (constantCoeff b) (by simpa using congrArg constantCoeff hab)

/-- A natural number is left-regular in `S⟦X⟧ ⧸ (X) ≃ S` exactly when it is left-regular in `S`;
for instance `p` is a nonzerodivisor on `ℤ_p⟦X⟧ ⧸ (X)`. -/
theorem isLeftRegular_natCast_quotient_span_X_iff (n : ℕ) :
    IsLeftRegular (n : S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) ↔ IsLeftRegular (n : S) := by
  rw [← TauCeti.isLeftRegular_map_iff (quotientSpanXAlgEquiv ℕ S), map_natCast]

end Ring

/-- A polynomial over `S⟦X⟧` is congruent to `X ^ n` modulo `(X)` exactly when its constant
coefficients form `X ^ n`. -/
theorem _root_.Polynomial.map_mk_span_X_eq_X_pow_iff {S : Type*} [CommRing S]
    {Q : Polynomial S⟦X⟧} {n : ℕ} :
    Q.map (Ideal.Quotient.mk (Ideal.span {(X : S⟦X⟧)})) = Polynomial.X ^ n ↔
      Q.map constantCoeff = Polynomial.X ^ n := by
  rw [← quotientSpanXAlgEquiv_comp_mk S S, ← Polynomial.map_map,
    ← (Polynomial.map_injective
      (quotientSpanXAlgEquiv S S : (S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) →+* S)
      (quotientSpanXAlgEquiv S S).injective).eq_iff,
    Polynomial.map_pow, Polynomial.map_X]

section Coinvariants

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The identity on coinvariants is semilinear for the identification of the coefficients
with the power series ring modulo `X`. -/
noncomputable def quotSMulTopXSemilinearEquiv (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R⟦X⟧ M] [Module R M] [IsScalarTower R R⟦X⟧ M] :
    let Q := R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)}
    let e := (quotientSpanXAlgEquiv R R).symm.toRingEquiv
    QuotSMulTop (X : R⟦X⟧) M ≃ₛₗ[(e : R →+* Q)] QuotSMulTop (X : R⟦X⟧) M := by
  intro Q e
  refine { AddEquiv.refl _ with map_smul' := fun a m ↦ ?_ }
  -- The underlying map is `AddEquiv.refl`, so both applications reduce to the identity.
  change a • m = e.toRingHom a • m
  rw [RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv (quotientSpanXAlgEquiv R R).symm,
    quotientSpanXAlgEquiv_symm_apply]
  rw [Module.IsTorsionBy.mk_smul (Module.isTorsionBy_quotient_element_smul M (X : R⟦X⟧)),
    ← algebraMap_eq, algebraMap_smul]

variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S⟦X⟧ M] [Module S M]
  [IsScalarTower S S⟦X⟧ M]

@[simp]
theorem quotSMulTopXSemilinearEquiv_apply (m : QuotSMulTop (X : S⟦X⟧) M) :
    quotSMulTopXSemilinearEquiv S M m = m := (rfl)

@[simp]
theorem quotSMulTopXSemilinearEquiv_symm_apply (m : QuotSMulTop (X : S⟦X⟧) M) :
    (quotSMulTopXSemilinearEquiv S M).symm m = m := (rfl)

/-- Through `S⟦X⟧ ⧸ (X) ≃ S`, the `S`-rank of `M ⧸ X M` is its rank over `S⟦X⟧ ⧸ (X)`. -/
theorem rank_quotSMulTop_X_eq_rank_quotient :
    Module.rank S (QuotSMulTop (X : S⟦X⟧) M) =
      Module.rank (S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)})
        (M ⧸ Ideal.span {(X : S⟦X⟧)} • (⊤ : Submodule S⟦X⟧ M)) := by
  rw [(QuotSMulTop.quotSpanSingletonSMulTopEquiv (X : S⟦X⟧) M).rank_eq]
  let e := (quotientSpanXAlgEquiv S S).symm.toRingEquiv
  let E := quotSMulTopXSemilinearEquiv S M
  exact rank_eq_of_equiv_equiv e E.toAddEquiv e.bijective E.map_smulₛₗ

section Pi

variable {ι : Type*}

open scoped Pointwise in
/-- A family of power series lies in `X • S⟦X⟧ ^ ι` exactly when all its constant coefficients
vanish. -/
theorem mem_X_smul_top_pi_iff {v : ι → S⟦X⟧} :
    v ∈ (X : S⟦X⟧) • (⊤ : Submodule S⟦X⟧ (ι → S⟦X⟧)) ↔ ∀ i, constantCoeff (v i) = 0 := by
  rw [Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨w, -, rfl⟩ i
    simp
  · intro h
    choose w hw using fun i ↦ X_dvd_iff.mpr (h i)
    exact ⟨w, trivial, funext fun i ↦ (hw i).symm⟩

variable (S ι) in
/-- The reduction `S⟦X⟧ ^ ι ⧸ X S⟦X⟧ ^ ι` is `S ^ ι`, by taking constant coefficients. -/
noncomputable def quotSMulTopXPiEquiv : QuotSMulTop (X : S⟦X⟧) (ι → S⟦X⟧) ≃ₗ[S] (ι → S) :=
  let φ : (ι → S⟦X⟧) →ₗ[S] (ι → S) := LinearMap.pi fun i ↦ coeff 0 ∘ₗ LinearMap.proj i
  have hφ : Function.Surjective φ := fun v ↦ ⟨fun i ↦ C (v i), funext fun i ↦ by simp [φ]⟩
  (Submodule.Quotient.restrictScalarsEquiv S _).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ (LinearMap.ker φ)
      (by ext v; simp [φ, mem_X_smul_top_pi_iff, funext_iff]) ≪≫ₗ
    φ.quotKerEquivOfSurjective hφ

/-- `PowerSeries.quotSMulTopXPiEquiv` sends the class of a family of power series to its constant
coefficients. -/
@[simp]
theorem quotSMulTopXPiEquiv_mk (v : ι → S⟦X⟧) :
    quotSMulTopXPiEquiv S ι (Submodule.Quotient.mk v) = fun i ↦ constantCoeff (v i) := by
  simp only [quotSMulTopXPiEquiv, LinearEquiv.trans_apply,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.quotEquivOfEq_mk]
  exact (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ v).trans (funext fun i ↦ by simp)

/-- The inverse of `PowerSeries.quotSMulTopXPiEquiv` sends `v` to the class of the family of
constant power series `C (v i)`. -/
@[simp]
theorem quotSMulTopXPiEquiv_symm_apply (v : ι → S) :
    (quotSMulTopXPiEquiv S ι).symm v = Submodule.Quotient.mk fun i ↦ C (v i) := by
  simp [LinearEquiv.symm_apply_eq]

/-- The reduction `S⟦X⟧ ^ ι ⧸ X S⟦X⟧ ^ ι ≃ S ^ ι` of a finite free module has rank `card ι`
over `S`. -/
@[simp]
theorem rank_quotSMulTop_X_pi [Nontrivial S] [Fintype ι] :
    Module.rank S (QuotSMulTop (X : S⟦X⟧) (ι → S⟦X⟧)) = Fintype.card ι := by
  rw [(quotSMulTopXPiEquiv S ι).rank_eq, rank_fun']

/-- The reduction `S⟦X⟧ ^ ι ⧸ X S⟦X⟧ ^ ι ≃ S ^ ι` of a finite free module has `finrank`
`card ι` over `S`. -/
@[simp]
theorem finrank_quotSMulTop_X_pi [Nontrivial S] [Fintype ι] :
    Module.finrank S (QuotSMulTop (X : S⟦X⟧) (ι → S⟦X⟧)) = Fintype.card ι := by
  rw [(quotSMulTopXPiEquiv S ι).finrank_eq, Module.finrank_fintype_fun_eq_card]

end Pi

end Coinvariants

/-- Over a nontrivial noetherian ring `R`, the ideal `(X)` of `R⟦X⟧` has height one. -/
theorem height_span_X [CommRing R] [Nontrivial R] [IsNoetherianRing R] :
    (Ideal.span {(X : R⟦X⟧)}).height = 1 :=
  -- `X` is a nonzerodivisor, and not a unit since its constant coefficient is `0`.
  Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_iff_left.mpr fun _ h ↦ X_mul_cancel (h.trans (mul_zero X).symm))
    fun h ↦ by simpa using isUnit_constantCoeff _ h

/-- Along an injective change of coefficients `f : R → S`, the ideal `(X)` of `S⟦X⟧` pulls back to
the ideal `(X)` of `R⟦X⟧`. -/
theorem comap_map_span_X {R S : Type*} [CommSemiring R] [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) :
    (Ideal.span {(X : S⟦X⟧)}).comap (map f) = Ideal.span {X} := by
  ext g
  simp [Ideal.mem_span_singleton, X_dvd_iff, map_eq_zero_iff f hf]

/-- Along an extension of coefficients `R → S`, the ideal `(X)` of `R⟦X⟧` extends to the ideal `(X)`
of `S⟦X⟧`. -/
@[simp]
theorem map_algebraMap_span_X {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S] :
    (Ideal.span {(X : R⟦X⟧)}).map (algebraMap R⟦X⟧ S⟦X⟧) = Ideal.span {X} := by
  rw [Ideal.map_span, Set.image_singleton, algebraMap_X]

/-- **`Tor₁` with `R⟦X⟧ ⧸ (X)` vanishes.** For every `R`-algebra `S`, flat or not, the map
`S⟦X⟧ ⊗ (X) → S⟦X⟧ ⊗ R⟦X⟧` over `R⟦X⟧` is injective, since multiplication by `X` is injective on
`S⟦X⟧`. For commutative rings this is the vanishing of `Tor₁`; over commutative semirings only the
injectivity is meaningful. -/
theorem span_X_subtype_lTensor_injective {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] : Function.Injective ((Ideal.span {(X : R⟦X⟧)}).subtype.lTensor S⟦X⟧) :=
  (LinearMap.lTensor_inj_iff_rTensor_inj _ _).2 <|
    IsSMulRegular.span_singleton_subtype_rTensor_injective <|
      (isSMulRegular_algebraMap_iff S⟦X⟧).1 <| by
        rw [algebraMap_X]
        exact X_mul_injective

/-- Reduction modulo `X` makes the power series ring finite over its coefficients. -/
instance finite_quotient_span_X (R : Type*) [CommRing R] :
    Module.Finite R (R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧)}) :=
  Module.Finite.equiv (quotientSpanXAlgEquiv R R).symm.toLinearEquiv

section CharP

variable {S : Type*} [CommRing S] (p : ℕ)

/-- The residue ring `S⟦X⟧ ⧸ (X) ≃ S` has the characteristic of `S`. -/
instance charP_quotient_span_X [CharP S p] : CharP (S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) p :=
  charP_of_injective_ringHom (f := (quotientSpanXAlgEquiv S S).symm.toRingEquiv.toRingHom)
    (quotientSpanXAlgEquiv S S).symm.injective p

/-- The residue ring `S⟦X⟧ ⧸ (X) ≃ S` is perfect when `S` is. -/
instance perfectRing_quotient_span_X [PerfectRing S p] :
    PerfectRing (S⟦X⟧ ⧸ Ideal.span {(X : S⟦X⟧)}) p :=
  (quotientSpanXAlgEquiv S S).toRingEquiv.symm.toMulEquiv.perfectRing p

end CharP

/-- The constant coefficient is a local homomorphism: a power series is a unit exactly when its
constant coefficient is. -/
instance isLocalHom_constantCoeff [Ring R] : IsLocalHom (constantCoeff (R := R)) :=
  ⟨fun _ ↦ isUnit_iff_constantCoeff.mpr⟩

/-- The inclusion of the constant series is a local homomorphism, since the constant coefficient is
a left inverse of it. -/
instance isLocalHom_algebraMap [CommSemiring R] : IsLocalHom (algebraMap R R⟦X⟧) :=
  isLocalHom_of_leftInverse (constantCoeff (R := R)) fun r ↦ by simp [algebraMap_eq]

/-- An `R`-algebra homomorphism from a local `R`-algebra to `R⟦X⟧` is local, since the constant
coefficient makes it a surjection onto `R`. -/
instance _root_.AlgHom.isLocalHom_powerSeries {A : Type*} [CommRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] (φ : A →ₐ[R] R⟦X⟧) : IsLocalHom φ := by
  have : Nontrivial R := (algebraMap R A).domain_nontrivial
  let s : A →ₐ[R] R := (constantCoeffAlgHom R).comp φ
  have : IsLocalHom (s : A →+* R) := .of_surjective _ s.augmentation_surjective
  exact ⟨fun a ha ↦ isUnit_of_map_unit (s : A →+* R) a (by simpa [s] using ha.map constantCoeff)⟩

end ConstantCoeff

variable {R S : Type*} [CommRing R] [CommRing S]

/-- If `f : R →+* S` has finitely generated kernel, the kernel of the coefficientwise map
`R⟦X⟧ →+* S⟦X⟧` is the extension of `ker f` along the constant embedding. -/
theorem ker_map_of_fg (f : R →+* S) (hf : (RingHom.ker f).FG) :
    RingHom.ker (map f) = (RingHom.ker f).map C := by
  -- `PowerSeries.map` is `MvPowerSeries.map` over `Unit`, and `C` is `MvPowerSeries.C`.
  rw [map, MvPowerSeries.ker_map_of_fg _ hf]
  rfl

/-- If `f : R →+* S` has principal kernel `(u)`, the kernel of the coefficientwise map
`R⟦X⟧ →+* S⟦X⟧` is the principal ideal `(C u)`: a series reduces to zero exactly when it is a
multiple of `u`. -/
theorem ker_map_of_ker_eq_span_singleton {f : R →+* S} {u : R}
    (h : RingHom.ker f = Ideal.span {u}) : RingHom.ker (map f) = Ideal.span {C u} := by
  rw [ker_map_of_fg f (h ▸ Submodule.fg_span_singleton u), h, Ideal.map_span, Set.image_singleton]

/-- For a finitely generated ideal `I`, a power series lies in the extension `I.map C` iff all of
its coefficients lie in `I`. -/
theorem mem_map_C_iff_of_fg {I : Ideal R} (hI : I.FG) {f : R⟦X⟧} :
    f ∈ I.map C ↔ ∀ n, coeff n f ∈ I := by
  rw [← Ideal.mk_ker (I := I), ← ker_map_of_fg _ (by rwa [Ideal.mk_ker]), RingHom.mem_ker,
    PowerSeries.ext_iff]
  simp [Ideal.Quotient.eq_zero_iff_mem]

/-- Modulo the extension of an ideal of `R`, multiplication by a power of `X` on `R⟦X⟧` is
injective. -/
@[simp]
theorem X_pow_mul_mem_map_C_iff {I : Ideal R} (k : ℕ) {a : R⟦X⟧} :
    X ^ k * a ∈ I.map C ↔ a ∈ I.map C := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ Ideal.mul_mem_left _ _ h⟩
  -- A membership witness involves finitely many elements of `I`; they span a finitely generated
  -- ideal `J ≤ I`, where membership is read off coefficientwise.
  rw [Ideal.map] at h
  obtain ⟨T, hT, hmem⟩ := Submodule.mem_span_finite_of_mem_span h
  obtain ⟨s, hs, rfl⟩ := Finset.subset_set_image_iff.mp hT
  have hJ : (Ideal.span (s : Set R)).FG := ⟨s, rfl⟩
  have hJmem : X ^ k * a ∈ (Ideal.span (s : Set R)).map C := by
    rwa [Ideal.map_span, ← Finset.coe_image]
  refine Ideal.map_mono (Ideal.span_le.mpr hs) ?_
  rw [mem_map_C_iff_of_fg hJ] at hJmem ⊢
  exact fun n ↦ by simpa [coeff_X_pow_mul'] using hJmem (n + k)

/-- The extension `I.map C` of a finitely generated prime ideal `I` of `R` is a prime ideal of
`R⟦X⟧`: it is the kernel of `R⟦X⟧ → (R ⧸ I)⟦X⟧`, whose target is a domain. -/
theorem isPrime_map_C_of_fg {I : Ideal R} [I.IsPrime] (hI : I.FG) :
    (I.map (C : R →+* R⟦X⟧)).IsPrime := by
  rw [← Ideal.mk_ker (I := I), ← ker_map_of_fg _ (by rwa [Ideal.mk_ker])]
  exact RingHom.ker_isPrime _

/-- For a finitely generated ideal `I`, reduction of coefficients modulo `I` identifies
`R⟦X⟧ ⧸ I.map C` with `(R ⧸ I)⟦X⟧`, as the kernel of the coefficientwise reduction is
`I.map C`. -/
noncomputable def quotientMapCEquiv (I : Ideal R) (hI : I.FG) :
    R⟦X⟧ ⧸ I.map C ≃+* (R ⧸ I)⟦X⟧ :=
  (Ideal.quotEquivOfEq (by rw [ker_map_of_fg _ (by rwa [Ideal.mk_ker]), Ideal.mk_ker])).trans
    (RingHom.quotientKerEquivOfSurjective (map_surjective _ Ideal.Quotient.mk_surjective))

/-- `quotientMapCEquiv I hI` sends the class of a series to its reduction modulo `I`. -/
@[simp]
theorem quotientMapCEquiv_mk (I : Ideal R) (hI : I.FG) (f : R⟦X⟧) :
    quotientMapCEquiv I hI (Ideal.Quotient.mk _ f) = map (Ideal.Quotient.mk _) f := by
  simp [quotientMapCEquiv]

/-- The inverse of `quotientMapCEquiv I hI` sends `X` to the class of `X`. -/
@[simp]
theorem quotientMapCEquiv_symm_X (I : Ideal R) (hI : I.FG) :
    (quotientMapCEquiv I hI).symm X = Ideal.Quotient.mk _ X := by
  rw [RingEquiv.symm_apply_eq, quotientMapCEquiv_mk, map_X]

/-- A constant power series `C r` is a prime element of `R⟦X⟧` if and only if `r` is a prime
element of `R`. -/
theorem prime_C_iff {r : R} : Prime (C r) ↔ Prime r := by
  rw [C_apply]
  exact MvPowerSeries.prime_C_iff

/-- Over a local domain `R` with a prime `ϖ`, a power series `g` with nonzero reduction modulo the
maximal ideal acts injectively on `R⟦X⟧ ⧸ (ϖ ^ m)`. In Iwasawa theory these are the vertical
blocks of an elementary module. -/
theorem torsionBy_quotient_span_C_pow_eq_bot [IsDomain R] [IsLocalRing R] {ϖ : R} (hϖ : Prime ϖ)
    {g : R⟦X⟧} (hg : g.map (IsLocalRing.residue R) ≠ 0) (m : ℕ) :
    Submodule.torsionBy R⟦X⟧ (R⟦X⟧ ⧸ Ideal.span {C (ϖ ^ m)}) g = ⊥ := by
  rw [← isSMulRegular_iff_torsionBy_eq_bot, map_pow]
  refine (prime_C_iff.2 hϖ).isSMulRegular_quotient_span_pow (fun ⟨k, hk⟩ ↦ hg ?_) m
  -- `ϖ` lies in the maximal ideal, so `C ϖ * k` reduces to zero.
  rw [hk, map_mul, map_C, (IsLocalRing.residue_eq_zero_iff ϖ).2 hϖ.not_isUnit, map_zero, zero_mul]

/-- A series whose coefficients lie in an ideal `J` squares to zero after mapping along any ring
homomorphism whose kernel contains `J * J`. -/
theorem sq_map_eq_zero_of_coeff_mem {A B : Type*} [Semiring A] [Semiring B] (φ : A →+* B)
    {J : Ideal A} (hJ : J * J ≤ RingHom.ker φ) {f : A⟦X⟧} (hf : ∀ n, coeff n f ∈ J) :
    (f.map φ) ^ 2 = 0 := by
  ext n
  rw [sq, ← map_mul, coeff_map, map_zero, ← RingHom.mem_ker]
  exact hJ (coeff_mul_mem_ideal_mul_ideal_of_coeff_mem_ideal' hf hf n)

section KerPow

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The coefficients of an element of the `n`th power of the kernel of the coefficientwise map
`A⟦X⟧ →+* B⟦X⟧` induced by `f` lie in `(ker f) ^ n`. -/
theorem coeff_mem_ker_pow {f : A →+* B} {n : ℕ} {x : A⟦X⟧} (hx : x ∈ RingHom.ker (map f) ^ n)
    (k : ℕ) : coeff k x ∈ RingHom.ker f ^ n := by
  induction n generalizing x k with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    rw [Submodule.pow_succ] at hx ⊢
    induction hx using Submodule.mul_induction_on' generalizing k with
    | mem_mul_mem y hy z hz =>
      refine coeff_mul_mem_ideal_mul_ideal_of_coeff_mem_ideal' (ih hy) (fun i ↦ ?_) k
      rw [RingHom.mem_ker, ← coeff_map, RingHom.mem_ker.1 hz, map_zero]
    | add y _ z _ hy hz =>
      rw [map_add]
      exact add_mem (hy k) (hz k)

/-- If the kernel of a homomorphism of coefficient rings is nilpotent, then so is the kernel of the
induced homomorphism of power series. -/
theorem isNilpotent_ker_map {f : A →+* B} (hf : IsNilpotent (RingHom.ker f)) :
    IsNilpotent (RingHom.ker (map f)) := by
  obtain ⟨n, hn⟩ := hf
  refine ⟨n, (Submodule.eq_bot_iff _).2 fun x hx ↦ ext fun k ↦ ?_⟩
  simpa [hn] using coeff_mem_ker_pow hx k

variable {R : Type*} [CommSemiring R] [Algebra R A] [Algebra R B] {φ : A →ₐ[R] B}

/-- If the kernel of a homomorphism of coefficient algebras is nilpotent, then so is the kernel of
the induced homomorphism of power series. -/
theorem isNilpotent_ker_mapAlgHom (hφ : IsNilpotent (RingHom.ker (φ : A →+* B))) :
    IsNilpotent (RingHom.ker (mapAlgHom φ : A⟦X⟧ →+* B⟦X⟧)) := by
  have h : (mapAlgHom φ : A⟦X⟧ →+* B⟦X⟧) = map (φ : A →+* B) := RingHom.ext (mapAlgHom_apply φ)
  rw [h]
  exact isNilpotent_ker_map hφ

/-- A surjective homomorphism of coefficient algebras is surjective on power series. -/
theorem mapAlgHom_surjective (hφ : Function.Surjective φ) :
    Function.Surjective (mapAlgHom φ : A⟦X⟧ →ₐ[R] B⟦X⟧) := fun y ↦
  (map_surjective (φ : A →+* B) hφ y).imp fun x hx ↦ (mapAlgHom_apply φ x).trans hx

end KerPow

section XPow

variable {R : Type*}

/-- The ideals `(X ^ n)` of `R⟦X⟧` intersect in `0`. -/
theorem iInf_span_X_pow_eq_bot [CommSemiring R] : ⨅ n : ℕ, Ideal.span {(X : R⟦X⟧) ^ n} = ⊥ := by
  refine eq_bot_iff.2 fun f hf => (Submodule.mem_bot _).2 (ext fun m => ?_)
  rw [map_zero]
  exact X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 (Ideal.mem_iInf.1 hf (m + 1))) m m.lt_succ_self

/-- A power series is determined by its images in all the quotients `R⟦X⟧ ⧸ (X ^ n)`. -/
theorem eq_of_forall_mk_span_X_pow_eq [CommRing R] {p q : R⟦X⟧}
    (h : ∀ n, Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ n}) p =
      Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ n}) q) : p = q := by
  have hmem : p - q ∈ ⨅ n : ℕ, Ideal.span {(X : R⟦X⟧) ^ n} :=
    Ideal.mem_iInf.2 fun n => Ideal.Quotient.eq.1 (h n)
  rwa [iInf_span_X_pow_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem

/-- For `N ≠ 0` the powers of the ideal `(X ^ N)` are eventually contained in every `(X ^ M)`:
`(X ^ N) ^ M ≤ (X ^ M)`. -/
theorem span_X_pow_pow_le [CommSemiring R] {N : ℕ} (hN : N ≠ 0) (M : ℕ) :
    Ideal.span {(X : R⟦X⟧) ^ N} ^ M ≤ Ideal.span {(X : R⟦X⟧) ^ M} := by
  rw [Ideal.span_singleton_pow, ← pow_mul]
  exact Ideal.span_singleton_le_span_singleton.2
    (pow_dvd_pow X (Nat.le_mul_of_pos_left M (Nat.pos_of_ne_zero hN)))

/-- For `N ≠ 0` the image of the ideal `(X ^ N)` in `R⟦X⟧ ⧸ (X ^ M)` is nilpotent. -/
theorem isNilpotent_map_mk_span_X_pow [CommRing R] {N : ℕ} (hN : N ≠ 0) (M : ℕ) :
    IsNilpotent ((Ideal.span {(X : R⟦X⟧) ^ N}).map
      (Ideal.Quotient.mk (Ideal.span {(X : R⟦X⟧) ^ M}))) :=
  ⟨M, by
    rw [← Ideal.map_pow, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact span_X_pow_pow_le hN M⟩

/-- For `N ≤ N'`, a change of coefficients `f : R → S` carries the ideal `(X ^ N')` of `R⟦X⟧` into
the ideal `(X ^ N)` of `S⟦X⟧`. -/
theorem span_X_pow_le_comap_mapAlgHom {A S : Type*} [CommSemiring A] [CommSemiring R]
    [CommSemiring S] [Algebra A R] [Algebra A S] (f : R →ₐ[A] S) {N N' : ℕ} (h : N ≤ N') :
    Ideal.span {(X : R⟦X⟧) ^ N'} ≤ (Ideal.span {(X : S⟦X⟧) ^ N}).comap (mapAlgHom f) := by
  rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, RingHom.coe_coe, map_pow, mapAlgHom_apply,
    map_X]
  exact Ideal.mem_span_singleton.2 (pow_dvd_pow X h)

end XPow

end PowerSeries
