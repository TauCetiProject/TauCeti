/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.Quotient.Cyclotomic.Basic

import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.Padics.FractionField
import TauCeti.RingTheory.PowerSeries.Quotient.Map
import TauCeti.RingTheory.PowerSeries.Weierstrass.AevalRoot
import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The cyclotomic factors of `(1 + X) ^ p ^ r - 1` after inverting `X` are `ℚ_p(ζ_{p ^ (j + 1)})`

Let `p` be a prime and `O` a commutative ring in which `(p)` is a maximal ideal, with a homomorphism
`O → ℤ_p`; the main examples are `O = ℤ` and `O = ℤ_p`. Let `S` be the localization of `O⟦X⟧` away
from `X`, for instance the Laurent series ring `O⸨X⸩`. Evaluation at `X = ζ - 1`, for `ζ` a
primitive `p ^ (n + 1)`-th root of unity, identifies the field `S ⧸ (Φ_{p ^ (n + 1)}(1 + X))` with
`ℚ_p(ζ)`. With the Chinese remainder theorem this gives
`S ⧸ ((1 + X) ^ p ^ r - 1) ≃+* Π_{j < r} ℚ_p(ζ_{p ^ (j + 1)})`, a `ℚ_p`-vector space of dimension
`p ^ r - 1`.

For `O = ℤ` the left side is, up to the Bott periodicity grading, the coefficient ring of the Tate
construction `KU^{tC_{p ^ r}}` of periodic complex K-theory with trivial action. The ring `O` need
not be `p`-adically complete: the constant coefficient of `Φ_{p ^ (n + 1)}(1 + X)` is `p`, so
completeness in `X` already forces `p`-adic completeness of the quotient.

## Main definitions

* `TauCeti.CyclotomicQuotient.evalZetaSubOne`: evaluation of a power series over `O` at `ζ - 1`.
* `TauCeti.CyclotomicQuotient.quotientEquivCyclotomicField`: the isomorphism
  `S ⧸ (Φ_{p ^ (n + 1)}(1 + X)) ≃+* ℚ_p(ζ_{p ^ (n + 1)})`.
* `TauCeti.CyclotomicQuotient.quotientEquivPiCyclotomicField`: the isomorphism
  `S ⧸ ((1 + X) ^ p ^ r - 1) ≃+* Π_{j < r} ℚ_p(ζ_{p ^ (j + 1)})`.
* `TauCeti.CyclotomicQuotient.ofPadic`: the homomorphism `ℚ_p →+* S ⧸ ((1 + X) ^ p ^ r - 1)`
  extending the constant power series.

## Main results

* `TauCeti.CyclotomicQuotient.evalZetaSubOne_subst`: substituting for `X` a series whose value is a
  conjugate of `ζ - 1` conjugates the values of all power series.
* `TauCeti.CyclotomicQuotient.finrank_pi_cyclotomicField`: the product
  `Π_{j < r} ℚ_p(ζ_{p ^ (j + 1)})` has dimension `p ^ r - 1` over `ℚ_p`.

## Implementation notes

For `O = ℤ_p` and the prime `p` itself, `TauCeti.NumberTheory.Padics.PadicInt.CyclotomicAway`
obtains such an isomorphism from Weierstrass division, which needs `p`-adically complete
coefficients. Here the case `O = ℤ_p` is proved by evaluating at `ζ - 1`, for every power of `p`,
and other coefficients are reduced to it by `PowerSeries.awayQuotientSpanSingletonMapEquiv`.

## References

* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), no. 2,
  203–409, for Tate constructions of periodic K-theory.
* L. C. Washington, *Introduction to cyclotomic fields*, 2nd ed., Graduate Texts in Mathematics
  83, Springer (1997), Chapter 7, for `ℤ_p⟦X⟧` and evaluation at `ζ - 1`.
-/

public section

noncomputable section

open Polynomial IsCyclotomicExtension

open scoped PowerSeries

namespace TauCeti.CyclotomicQuotient

variable (p : ℕ) [hp : Fact p.Prime]

private theorem isDistinguishedAt_cyclotomic (n : ℕ) :
    ((cyclotomic (p ^ (n + 1)) ℤ_[p]).comp (X + 1)).IsDistinguishedAt
      (IsLocalRing.maximalIdeal ℤ_[p]) :=
  cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p
    (by simp [PadicInt.maximalIdeal_eq_span_p]) (n + 1)

private theorem aeval_zeta_sub_one (n : ℕ) :
    aeval (zeta (p ^ (n + 1)) ℚ_[p] (CyclotomicField (p ^ (n + 1)) ℚ_[p]) - 1)
      ((cyclotomic (p ^ (n + 1)) ℤ_[p]).comp (X + 1)) = 0 :=
  (zeta_spec _ _ _).aeval_sub_one_cyclotomic_comp_X_add_one

variable (O : Type*) [CommRing O] [Algebra O ℤ_[p]]

/-- Evaluation of a power series with coefficients in `O` at `X = ζ - 1`, where `ζ` is the chosen
primitive `p ^ (n + 1)`-th root of unity in `ℚ_p(ζ_{p ^ (n + 1)})`. It converges because `ζ - 1` is
a root of the distinguished polynomial `Φ_{p ^ (n + 1)}(1 + X)`. -/
def evalZetaSubOne (n : ℕ) : O⟦X⟧ →+* CyclotomicField (p ^ (n + 1)) ℚ_[p] :=
  ((isDistinguishedAt_cyclotomic p n).aevalRoot (aeval_zeta_sub_one p n)).toRingHom.comp
    (PowerSeries.map (algebraMap O ℤ_[p]))

/-- Evaluation of a polynomial at `ζ - 1` is its usual value. -/
@[simp]
theorem evalZetaSubOne_coe (n : ℕ) (q : O[X]) :
    evalZetaSubOne p O n q =
      aeval (zeta (p ^ (n + 1)) ℚ_[p] (CyclotomicField (p ^ (n + 1)) ℚ_[p]) - 1)
        (q.map (algebraMap O ℤ_[p])) := by
  simp [evalZetaSubOne, ← polynomial_map_coe]

/-- Evaluation at `ζ - 1` sends `X` to `ζ - 1`. -/
@[simp]
theorem evalZetaSubOne_X (n : ℕ) :
    evalZetaSubOne p O n PowerSeries.X =
      zeta (p ^ (n + 1)) ℚ_[p] (CyclotomicField (p ^ (n + 1)) ℚ_[p]) - 1 := by
  simpa using evalZetaSubOne_coe p O n X

/-- Evaluation at `ζ - 1` sends a constant to its image in `ℚ_p`. -/
@[simp]
theorem evalZetaSubOne_C (n : ℕ) (a : O) :
    evalZetaSubOne p O n (PowerSeries.C a) =
      algebraMap ℚ_[p] (CyclotomicField (p ^ (n + 1)) ℚ_[p]) (algebraMap O ℤ_[p] a) := by
  rw [← Polynomial.coe_C, evalZetaSubOne_coe, Polynomial.map_C, aeval_C,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p], PadicInt.algebraMap_apply]

/-- Evaluation at `ζ - 1` factors through the change of coefficients to `ℤ_p`. -/
theorem evalZetaSubOne_map (n : ℕ) (f : O⟦X⟧) :
    evalZetaSubOne p ℤ_[p] n (PowerSeries.map (algebraMap O ℤ_[p]) f) = evalZetaSubOne p O n f := by
  simp [evalZetaSubOne]

/-- Substituting for `X` a series `ψ` whose value at `ζ - 1` is a conjugate `σ (ζ - 1)` has the
effect of applying `σ` to the value of a power series at `ζ - 1`. -/
theorem evalZetaSubOne_subst (n : ℕ)
    (σ : CyclotomicField (p ^ (n + 1)) ℚ_[p] →ₐ[ℚ_[p]] CyclotomicField (p ^ (n + 1)) ℚ_[p])
    {ψ : O⟦X⟧} (hψ : PowerSeries.HasSubst ψ)
    (h : evalZetaSubOne p O n ψ = σ (evalZetaSubOne p O n PowerSeries.X)) (f : O⟦X⟧) :
    evalZetaSubOne p O n (f.subst ψ) = σ (evalZetaSubOne p O n f) := by
  let H := isDistinguishedAt_cyclotomic p n
  let hs := aeval_zeta_sub_one p n
  have hroot := aeval_algHom_apply (σ.restrictScalars ℤ_[p]) _
    ((cyclotomic (p ^ (n + 1)) ℤ_[p]).comp (X + 1)) |>.trans (by rw [hs, map_zero])
  have hψ' : H.aevalRoot hs (PowerSeries.map (algebraMap O ℤ_[p]) ψ) =
      σ.restrictScalars ℤ_[p] (zeta (p ^ (n + 1)) ℚ_[p] _ - 1) := by
    simpa [evalZetaSubOne] using h
  have hψ₀ : PowerSeries.HasSubst (ψ.map (algebraMap O ℤ_[p])) :=
    (congrArg IsNilpotent (MvPowerSeries.constantCoeff_map _ ψ)).mpr (IsNilpotent.map hψ _)
  have hmap := PowerSeries.map_subst (h := algebraMap O ℤ_[p]) hψ f
  calc evalZetaSubOne p O n (f.subst ψ)
      = H.aevalRoot hs (((f.map (algebraMap O ℤ_[p]))).subst (ψ.map (algebraMap O ℤ_[p]))) :=
        congrArg (H.aevalRoot hs) hmap
    _ = H.aevalRoot hroot (f.map (algebraMap O ℤ_[p])) := by
        rw [H.aevalRoot_subst hs hψ₀ (hψ'.symm ▸ hroot)]
        exact H.aevalRoot_congr _ _ hψ' _
    _ = σ (evalZetaSubOne p O n f) := (H.map_aevalRoot hs (σ.restrictScalars ℤ_[p]) _).symm

/-- Evaluation at `ζ - 1` kills `Φ_{p ^ (n + 1)}(1 + X)`. -/
theorem evalZetaSubOne_cyclotomic (n : ℕ) :
    evalZetaSubOne p O n ((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O[X]) = 0 := by
  rw [evalZetaSubOne_coe, Polynomial.map_comp, map_cyclotomic]
  simpa using aeval_zeta_sub_one p n

private theorem isUnit_evalZetaSubOne_X (n : ℕ) :
    IsUnit (evalZetaSubOne p O n PowerSeries.X) := by
  rw [evalZetaSubOne_X]
  exact isUnit_iff_ne_zero.2 <| sub_ne_zero.2 <|
    (zeta_spec _ _ _).ne_one (Nat.one_lt_pow n.succ_ne_zero hp.out.one_lt)

section Padic

variable (S : Type*) [CommRing S] [Algebra ℤ_[p]⟦X⟧ S]
  [IsLocalization.Away (PowerSeries.X : ℤ_[p]⟦X⟧) S]

/-- For `O = ℤ_p`, the homomorphism `S ⧸ (Φ_{p ^ (n + 1)}(1 + X)) →+* ℚ_p(ζ)` induced by evaluation
at `ζ - 1`. -/
private def padicQuotientHom (n : ℕ) :
    S ⧸ Ideal.span
        {algebraMap ℤ_[p]⟦X⟧ S ((cyclotomic (p ^ (n + 1)) ℤ_[p]).comp (X + 1) : ℤ_[p]⟦X⟧)} →+*
      CyclotomicField (p ^ (n + 1)) ℚ_[p] :=
  Ideal.Quotient.lift _ (IsLocalization.Away.lift (g := evalZetaSubOne p ℤ_[p] n) PowerSeries.X
    (isUnit_evalZetaSubOne_X p ℤ_[p] n)) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, IsLocalization.Away.lift_eq, evalZetaSubOne_cyclotomic, mul_zero]

private theorem padicQuotientHom_mk_algebraMap (n : ℕ) (f : ℤ_[p]⟦X⟧) :
    padicQuotientHom p S n (Ideal.Quotient.mk _ (algebraMap _ S f)) =
      evalZetaSubOne p ℤ_[p] n f := by
  rw [padicQuotientHom, Ideal.Quotient.lift_mk, IsLocalization.Away.lift_eq]

private theorem bijective_padicQuotientHom (n : ℕ) :
    Function.Bijective (padicQuotientHom p S n) := by
  have hmax := isMaximal_span (O := ℤ_[p]) (S := S) p (by exact_mod_cast hp.out.ne_zero)
    (by rw [← PadicInt.maximalIdeal_eq_span_p]; infer_instance) n
  let := @Ideal.Quotient.field _ _ _ hmax
  refine ⟨RingHom.injective _, fun x ↦ ?_⟩
  -- The range is a subfield which contains `ℤ_p` and `ζ`, hence `ℚ_p(ζ)`.
  set F := (padicQuotientHom p S n).fieldRange
  have hF (f : ℤ_[p]⟦X⟧) : evalZetaSubOne p ℤ_[p] n f ∈ F :=
    ⟨_, padicQuotientHom_mk_algebraMap p S n f⟩
  have hx : x ∈ Algebra.adjoin ℚ_[p] {zeta (p ^ (n + 1)) ℚ_[p] (CyclotomicField _ ℚ_[p])} := by
    rw [adjoin_primitive_root_eq_top (zeta_spec _ _ _)]
    trivial
  suffices x ∈ F from RingHom.mem_fieldRange.1 this
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.1 hx]
    simpa using F.add_mem (hF PowerSeries.X) F.one_mem
  | algebraMap r =>
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) r
    rw [map_div₀]
    exact F.div_mem (by simpa using hF (PowerSeries.C a)) (by simpa using hF (PowerSeries.C b))
  | add x y _ _ hx hy => exact F.add_mem hx hy
  | mul x y _ _ hx hy => exact F.mul_mem hx hy

end Padic

variable {O} (hO : (Ideal.span {(p : O)}).IsMaximal)

include hO in
private theorem dvd_of_dvd_algebraMap (a : O)
    (h : algebraMap O ℤ_[p] p ∣ algebraMap O ℤ_[p] a) : (p : O) ∣ a := by
  by_contra ha
  obtain ⟨b, i, hi, hbi⟩ := hO.exists_inv (mt Ideal.mem_span_singleton.1 ha)
  have hd := (h.mul_left (algebraMap O ℤ_[p] b)).add
    (map_dvd (algebraMap O ℤ_[p]) (Ideal.mem_span_singleton.1 hi))
  rw [← map_mul, ← map_add, hbi, map_one, map_natCast] at hd
  exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_one hd)

private theorem exists_dvd_sub_algebraMap (b : ℤ_[p]) :
    ∃ a : O, algebraMap O ℤ_[p] p ∣ b - algebraMap O ℤ_[p] a := by
  refine ⟨b.zmodRepr, ?_⟩
  rw [map_natCast, map_natCast, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]
  exact b.sub_zmodRepr_mem

variable (S : Type*) [CommRing S] [Algebra O⟦X⟧ S] [IsLocalization.Away (PowerSeries.X : O⟦X⟧) S]

/-- **The cyclotomic factor `S ⧸ (Φ_{p ^ (n + 1)}(1 + X))` is `ℚ_p(ζ_{p ^ (n + 1)})`**, where `S` is
the localization of `O⟦X⟧` away from `X` and `(p)` is a maximal ideal of `O`. The isomorphism is
evaluation at `X = ζ - 1`. -/
def quotientEquivCyclotomicField (n : ℕ) :
    S ⧸ Ideal.span {algebraMap O⟦X⟧ S ((cyclotomic (p ^ (n + 1)) O).comp (X + 1) : O⟦X⟧)} ≃+*
      CyclotomicField (p ^ (n + 1)) ℚ_[p] :=
  ((PowerSeries.awayQuotientSpanSingletonMapEquiv (algebraMap O ℤ_[p]) _ S
      (Localization.Away (PowerSeries.X : ℤ_[p]⟦X⟧))
      (constantCoeff_cyclotomic_prime_pow_comp_X_add_one p n)
      (mem_nonZeroDivisors_of_ne_zero (by simpa using hp.out.ne_zero))
      (dvd_of_dvd_algebraMap p hO) (exists_dvd_sub_algebraMap p)).trans
    (Ideal.quotEquivOfEq (by rw [← polynomial_map_coe, Polynomial.map_comp, map_cyclotomic,
      Polynomial.map_add, map_X, Polynomial.map_one]))).trans
    (.ofBijective _ (bijective_padicQuotientHom p _ n))

/-- The isomorphism `quotientEquivCyclotomicField` is evaluation at `ζ - 1` on power series. -/
@[simp]
theorem quotientEquivCyclotomicField_algebraMap (n : ℕ) (f : O⟦X⟧) :
    quotientEquivCyclotomicField p hO S n (algebraMap O⟦X⟧ _ f) = evalZetaSubOne p O n f := by
  rw [quotientEquivCyclotomicField, RingEquiv.trans_apply, RingEquiv.trans_apply,
    PowerSeries.awayQuotientSpanSingletonMapEquiv_algebraMap, ← Ideal.Quotient.mk_algebraMap,
    Ideal.quotEquivOfEq_mk, RingEquiv.ofBijective_apply, padicQuotientHom_mk_algebraMap,
    evalZetaSubOne_map]

/-- **The quotient `S ⧸ ((1 + X) ^ p ^ r - 1)` is `Π_{j < r} ℚ_p(ζ_{p ^ (j + 1)})`**, where `S` is
the localization of `O⟦X⟧` away from `X` and `(p)` is a maximal ideal of `O`. The factor `X` of
`(1 + X) ^ p ^ r - 1`, which corresponds to the trivial root of unity, does not contribute because
`X` is inverted. -/
def quotientEquivPiCyclotomicField (r : ℕ) :
    S ⧸ Ideal.span {algebraMap O⟦X⟧ S ((1 + PowerSeries.X) ^ p ^ r - 1)} ≃+*
      ((j : Fin r) → CyclotomicField (p ^ ((j : ℕ) + 1)) ℚ_[p]) :=
  (quotientEquivPi p r).trans
    (RingEquiv.piCongrRight fun j ↦ quotientEquivCyclotomicField p hO S j)

/-- The component at `j` of `quotientEquivPiCyclotomicField` evaluates a power series at `ζ - 1`,
for `ζ` a primitive `p ^ (j + 1)`-th root of unity. -/
@[simp]
theorem quotientEquivPiCyclotomicField_algebraMap_apply (r : ℕ) (f : O⟦X⟧) (j : Fin r) :
    quotientEquivPiCyclotomicField p hO S r (algebraMap O⟦X⟧ _ f) j = evalZetaSubOne p O j f := by
  rw [quotientEquivPiCyclotomicField, RingEquiv.trans_apply, RingEquiv.piCongrRight_apply,
    ← Ideal.Quotient.mk_algebraMap, quotientEquivPi_mk_apply, Ideal.Quotient.mk_algebraMap,
    quotientEquivCyclotomicField_algebraMap]

/-- The homomorphism from `ℚ_p` to `S ⧸ ((1 + X) ^ p ^ r - 1)`, corresponding to the diagonal map
from `ℚ_p` to `Π_{j < r} ℚ_p(ζ_{p ^ (j + 1)})`. It extends the inclusion of the
constant power series. -/
def ofPadic (r : ℕ) :
    ℚ_[p] →+* S ⧸ Ideal.span {algebraMap O⟦X⟧ S ((1 + PowerSeries.X) ^ p ^ r - 1)} :=
  (quotientEquivPiCyclotomicField p hO S r).symm.toRingHom.comp (algebraMap _ _)

/-- Every component of the image of `c : ℚ_p` in `Π_{j < r} ℚ_p(ζ_{p ^ (j + 1)})` is `c`. -/
@[simp]
theorem quotientEquivPiCyclotomicField_ofPadic (r : ℕ) (c : ℚ_[p]) :
    quotientEquivPiCyclotomicField p hO S r (ofPadic p hO S r c) = algebraMap _ _ c := by
  simp [ofPadic]

/-- The homomorphism `ofPadic` extends the inclusion of the constant power series. -/
theorem ofPadic_algebraMap (r : ℕ) (a : O) :
    ofPadic p hO S r (algebraMap O ℤ_[p] a : ℤ_[p]) = algebraMap O⟦X⟧ _ (PowerSeries.C a) := by
  apply (quotientEquivPiCyclotomicField p hO S r).injective
  ext j
  rw [quotientEquivPiCyclotomicField_ofPadic, quotientEquivPiCyclotomicField_algebraMap_apply,
    evalZetaSubOne_C, Pi.algebraMap_apply]

/-- The homomorphism from `ℚ_p` to `S ⧸ ((1 + X) ^ p ^ r - 1)` is injective for `r ≠ 0`. For
`r = 0` its target is the zero ring. -/
theorem ofPadic_injective (r : ℕ) [NeZero r] : Function.Injective (ofPadic p hO S r) :=
  (quotientEquivPiCyclotomicField p hO S r).symm.injective.comp
    (algebraMap ℚ_[p] ((j : Fin r) → CyclotomicField (p ^ ((j : ℕ) + 1)) ℚ_[p])).injective

/-- The product `Π_{j < r} ℚ_p(ζ_{p ^ (j + 1)})` has dimension `p ^ r - 1` over `ℚ_p`. -/
theorem finrank_pi_cyclotomicField (r : ℕ) :
    Module.finrank ℚ_[p] ((j : Fin r) → CyclotomicField (p ^ ((j : ℕ) + 1)) ℚ_[p]) =
      p ^ r - 1 := by
  have (n : ℕ) : FiniteDimensional ℚ_[p] (CyclotomicField (p ^ (n + 1)) ℚ_[p]) :=
    IsCyclotomicExtension.finiteDimensional {p ^ (n + 1)} _ _
  have hK (n : ℕ) : Module.finrank ℚ_[p] (CyclotomicField (p ^ (n + 1)) ℚ_[p]) =
      (p ^ (n + 1)).totient :=
    IsCyclotomicExtension.finrank _ (irreducible_cyclotomic_prime_pow_ratPadic p (n + 1))
  simp only [Module.finrank_pi_fintype, hK]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (p ^ (j + 1)).totient)]
  -- The values `φ(d)`, over the divisors `d = 1, p, …, p ^ r` of `p ^ r`, sum to `p ^ r`.
  have h := Nat.sum_totient (p ^ r)
  rw [Nat.sum_divisors_prime_pow hp.out, Finset.sum_range_succ'] at h
  simp only [pow_zero, Nat.totient_one] at h
  omega

end TauCeti.CyclotomicQuotient
