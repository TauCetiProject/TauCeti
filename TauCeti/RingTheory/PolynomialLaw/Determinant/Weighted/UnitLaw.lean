/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.OverPolynomial
public import TauCeti.RingTheory.PolynomialLaw.Determinant.MonoidAlgebra
public import TauCeti.RingTheory.PowerSeries.WeightSubst
public import TauCeti.RingTheory.TensorProduct.MonoidAlgebra
import TauCeti.Algebra.Algebra.SuccessiveApproximation
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.Polynomial.Laurent.Basic

/-!
# The weighted unit law

Let `D` be a determinant of `G × ℤ`, for a monoid `G`, with coefficients in the Laurent polynomials
`R[T;T⁻¹]` over an arbitrary commutative ring `R`, and let `V` be the generator of `ℤ`. Suppose that
its reverse characteristic polynomials factor by weight over a finite set `M` of integers:

`D(1 - X Vᵏ g) = ∏_{m ∈ M} P_{m,g}(T ^ (k m) X)` for `g ∈ G` and `k ≥ 1`,

with `P_{m,g} ∈ R[X]` of constant term `1`. For a commutative `R`-algebra `S` and
`f ∈ 1 + U S[U][G]`, substituting `U = X V` and applying `D` gives a polynomial in `X` with
coefficients in `S[T;T⁻¹]`. It factors as `∏_{m ∈ M} D₀^{(m)}(f)(T ^ m X)` for unique polynomials
`D₀^{(m)}(f) ∈ 1 + U S[U]`. The multiplicative map `D₀^{(m)}` is the *weighted unit law*, and
`D₀^{(m)}(1 - z Uᵃ g) = P_{m,g}(z Uᵃ)`.

The factorisation exists for the elementary factors `1 - z Uᵃ g`, hence for their products, which
are `U`-adically dense in `1 + U S[U][G]`; factorisations are unique and closed in the `X`-adic
topology. For the same reason the values at the elementary factors determine the unit law.

The value of `D₀^{(m)}(f)` at `U = 1` depends only on the value of `f` at `U = 1`. Therefore
`x ↦ D₀^{(m)}(1 + U (x - 1))|_{U = 1}` is a multiplicative polynomial law `R[G] → R`, the *evaluated
law*, with value `P_{m,g}(s)` at `1 - s g`. To prove the claim for `f` and `f'` with the same value
at `U = 1`, one joins them to `1` by the lines `1 + ε (f - 1)` and `1 + ε (f' - 1)`. The pairs with
the same evaluated unit law form a monoid containing `(1 - z Uᵃ g, 1 - z Uᵇ g)` for all `a, b ≥ 1`,
since `D₀^{(m)}` takes the value `P_{m,g}(z)` at `U = 1` on both entries. These pairs approximate
the pair of lines to every order in `ε`, so the evaluated unit laws of the two lines agree; setting
`ε = 1` gives the claim.

## Main declarations

* `TauCeti.Determinant.twistedEval`: the evaluation `f ↦ D(f(X V))`, with
  `TauCeti.Determinant.twistedEval_apply` and `TauCeti.Determinant.X_pow_dvd_twistedEval_sub`.
* `TauCeti.Determinant.HasWeightFactors`: the hypothesis on `D`.
* `TauCeti.Determinant.weightedUnitLaw D M m`: the weighted unit law of weight `m`; it is `1` if
  `m ∉ M`.
* `TauCeti.Determinant.HasWeightFactors.coe_twistedEval` and
  `TauCeti.Determinant.weightedUnitLaw_eq`: its defining factorisation and uniqueness.
* `TauCeti.Determinant.HasWeightFactors.weightedUnitLaw_mul`,
  `TauCeti.Determinant.HasWeightFactors.weightedUnitLaw_one_sub_single`,
  `TauCeti.Determinant.HasWeightFactors.map_weightedUnitLaw`: it is multiplicative, has the
  prescribed values, and is natural in `S`.
* `TauCeti.Determinant.HasWeightFactors.weightedUnitLaw_ext`: it is determined by its values at the
  elementary factors.
* `TauCeti.Determinant.HasWeightFactors.eval_one_weightedUnitLaw_eq`: its value at `U = 1` depends
  only on `f` at `U = 1`.
* `TauCeti.Determinant.HasWeightFactors.factorLaw`: the evaluated law, which is multiplicative
  (`TauCeti.Determinant.HasWeightFactors.isMultiplicative_factorLaw`).

## References

* [P. Scholze, *On torsion in the cohomology of locally symmetric varieties*, Ann. of Math. 182
  (2015), Lemma 5.3.8 and Lemmas 5.3.11–5.3.12](https://annals.math.princeton.edu/wp-content/uploads/annals-v182-n3-p03-p.pdf)
-/

public section

noncomputable section

open TensorProduct Polynomial
open scoped LaurentPolynomial AlgebraMonoidAlgebra

namespace TauCeti.Determinant

universe u

variable {G : Type*} [Monoid G] {d : ℕ}

/-! ### The twisted evaluation `f ↦ D(f(X V))` -/

section TwistedEval

variable {R : Type u} [CommSemiring R] {S : Type*} [CommSemiring S] [Algebra R S]
  (D : Determinant R[T;T⁻¹] (MonoidAlgebra R[T;T⁻¹] (G × Multiplicative ℤ)) d)

/-- The value `D(f(X V)) ∈ S[T;T⁻¹][X]` at `f ∈ S[U][G]` of a determinant of `G × ℤ` with
coefficients in `R[T;T⁻¹]`, where `V` is the generator of `ℤ`. -/
def twistedEval : MonoidAlgebra S[X] G →* (S[T;T⁻¹])[X] :=
  (D.evalMonoidAlgebra (MonoidAlgebra.of _ _) (S[T;T⁻¹])[X]).comp
    ((MonoidAlgebra.mapRingHom _ (Polynomial.mapRingHom LaurentPolynomial.C)).comp
      MonoidAlgebra.degreeTwist : MonoidAlgebra S[X] G →+* _)

/-- The twisted evaluation at `f` is `D` evaluated at `f(X V)`, the element
`MonoidAlgebra.degreeTwist f` with its coefficients viewed as constant Laurent polynomials. -/
theorem twistedEval_apply (f : MonoidAlgebra S[X] G) :
    D.twistedEval f = D.evalMonoidAlgebra (MonoidAlgebra.of _ _) (S[T;T⁻¹])[X]
      (MonoidAlgebra.mapRingHom _ (Polynomial.mapRingHom LaurentPolynomial.C)
        (MonoidAlgebra.degreeTwist f)) :=
  (rfl)

/-- The twisted evaluation is natural in the coefficient algebra. -/
theorem map_twistedEval {S' : Type*} [CommSemiring S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (f : MonoidAlgebra S[X] G) :
    (D.twistedEval f).map (AddMonoidAlgebra.mapRingHom ℤ (φ : S →+* S')) =
      D.twistedEval (MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom (φ : S →+* S')) f) := by
  have h : (AddMonoidAlgebra.mapRingHom ℤ (φ : S →+* S')).comp (algebraMap R[T;T⁻¹] S[T;T⁻¹]) =
      algebraMap R[T;T⁻¹] S'[T;T⁻¹] := by
    simp only [AddMonoidAlgebra.algebraMap_def, ← AddMonoidAlgebra.mapRingHom_comp,
      φ.comp_algebraMap]
  let ψ : S[T;T⁻¹] →ₐ[R[T;T⁻¹]] S'[T;T⁻¹] :=
    { AddMonoidAlgebra.mapRingHom ℤ (φ : S →+* S') with commutes' := RingHom.congr_fun h }
  have hψ : (ψ : S[T;T⁻¹] →+* S'[T;T⁻¹]) = AddMonoidAlgebra.mapRingHom ℤ (φ : S →+* S') :=
    RingHom.ext fun _ ↦ rfl
  have hψX : ((Polynomial.mapAlgHom ψ : _ →ₐ[R[T;T⁻¹]] _) : (S[T;T⁻¹])[X] →+* (S'[T;T⁻¹])[X]) =
      Polynomial.mapRingHom (AddMonoidAlgebra.mapRingHom ℤ (φ : S →+* S')) :=
    RingHom.ext fun p ↦ by rw [RingHom.coe_coe, coe_mapAlgHom, coe_mapRingHom, hψ]
  have key := D.map_evalMonoidAlgebra (MonoidAlgebra.of _ _) (Polynomial.mapAlgHom ψ)
    (MonoidAlgebra.mapRingHom _ (Polynomial.mapRingHom LaurentPolynomial.C)
      (MonoidAlgebra.degreeTwist f))
  rw [coe_mapAlgHom, hψ, hψX] at key
  rw [twistedEval_apply, twistedEval_apply, ← MonoidAlgebra.mapRingHom_degreeTwist, key]
  -- Both sides change the coefficients of the twist of `f` along `S → S[T;T⁻¹] → S'[T;T⁻¹]`.
  simp only [← RingHom.comp_apply, ← RingHom.comp_assoc, ← MonoidAlgebra.mapRingHom_comp,
    Polynomial.mapRingHom_comp, LaurentPolynomial.mapRingHom_comp_C]

end TwistedEval

section TwistedEvalRing

variable {S : Type*} [CommRing S]

/-- The twisted evaluation preserves congruences: if `f` and `p` agree modulo `Uʳ`, then `D(f(X V))`
and `D(p(X V))` agree modulo `Xʳ`. -/
theorem X_pow_dvd_twistedEval_sub {R : Type u} [CommSemiring R] [Algebra R S]
    (D : Determinant R[T;T⁻¹] (MonoidAlgebra R[T;T⁻¹] (G × Multiplicative ℤ)) d)
    {f p y : MonoidAlgebra S[X] G} {r : ℕ} (h : f = p + (X ^ r : S[X]) • y) :
    X ^ r ∣ D.twistedEval f - D.twistedEval p := by
  rw [← Ideal.mem_span_singleton]
  refine D.evalMonoidAlgebra_sub_mem _ ?_
  have hX : Ideal.Quotient.mk (Ideal.span {(X : (S[T;T⁻¹])[X]) ^ r}) (X ^ r) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  simp [h, MonoidAlgebra.degreeTwist_X_pow_smul, MonoidAlgebra.mapRingHom_smul, hX]

/-- The twisted evaluation at `1 - z Uᵃ g` is the reverse characteristic polynomial of `Vᵃ g`
at `z Xᵃ`. -/
theorem twistedEval_one_sub_single {R : Type u} [CommRing R] [Algebra R S]
    (D : Determinant R[T;T⁻¹] (MonoidAlgebra R[T;T⁻¹] (G × Multiplicative ℤ)) d) (g : G) (z : S)
    (a : ℕ) :
    D.twistedEval (1 - MonoidAlgebra.single g (C z * X ^ a)) =
      aeval (C (LaurentPolynomial.C z) * X ^ a : (S[T;T⁻¹])[X])
        (D.charpolyRev (MonoidAlgebra.single (g, Multiplicative.ofAdd (a : ℤ)) 1)) := by
  simp [twistedEval_apply, C_mul_X_pow_eq_monomial]

end TwistedEvalRing

/-! ### Pairs of elements which agree at `U = 1` -/

section Pairs

variable {S : Type*} [CommRing S]

/-- The pairs of elements of `U S[U][G]` which agree at `U = 1`. -/
private def agreeingPairs (S G : Type*) [CommRing S] [Monoid G] :
    NonUnitalSubalgebra S[X] (MonoidAlgebra S[X] G × MonoidAlgebra S[X] G) where
  carrier := {q | MonoidAlgebra.mapRingHom G (evalRingHom 0) q.1 = 0 ∧
    MonoidAlgebra.mapRingHom G (evalRingHom 0) q.2 = 0 ∧
    MonoidAlgebra.mapRingHom G (evalRingHom 1) q.1 = MonoidAlgebra.mapRingHom G (evalRingHom 1) q.2}
  zero_mem' := by simp
  add_mem' := by
    rintro q q' ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_add, Prod.snd_add, map_add, h₁, h₂, h₃, h₁', h₂', h₃', add_zero]
  mul_mem' := by
    rintro q q' ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_mul, Prod.snd_mul, _root_.map_mul, h₁, h₂, h₃, h₁', h₂', h₃', mul_zero]
  smul_mem' := by
    rintro a q ⟨h₁, h₂, h₃⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [Prod.smul_fst, Prod.smul_snd, MonoidAlgebra.mapRingHom_smul, h₁, h₂, h₃,
        smul_zero]

/-- The pairs `(z Uᵃ⁺¹ g, z Uᵇ⁺¹ g)`. -/
private def monomialPairs (S G : Type*) [CommRing S] :
    Set (MonoidAlgebra S[X] G × MonoidAlgebra S[X] G) :=
  {q | ∃ (g : G) (z : S) (a b : ℕ), q =
    (MonoidAlgebra.single g (monomial (a + 1) z), MonoidAlgebra.single g (monomial (b + 1) z))}

private theorem monomialPairs_subset_agreeingPairs :
    monomialPairs S G ⊆ agreeingPairs S G := by
  rintro _ ⟨g, z, a, b, rfl⟩
  refine ⟨?_, ?_, ?_⟩ <;> simp [eval_monomial]

/-- Every pair of elements of `U S[U][G]` which agree at `U = 1` is a sum of pairs
`(z Uᵃ⁺¹ g, z Uᵇ⁺¹ g)`. -/
private theorem agreeingPairs_subset_closure_monomialPairs :
    (agreeingPairs S G : Set (MonoidAlgebra S[X] G × MonoidAlgebra S[X] G)) ⊆
      AddSubmonoid.closure (monomialPairs S G) := by
  -- It holds for the pair of `U y` and `U y(1)`, in either order.
  have key (y : MonoidAlgebra S[X] G) :
      ((X : S[X]) • y, (X : S[X]) • MonoidAlgebra.mapRingHom G C
          (MonoidAlgebra.mapRingHom G (evalRingHom 1) y)) ∈
        AddSubmonoid.closure (monomialPairs S G) ∧
      ((X : S[X]) • MonoidAlgebra.mapRingHom G C (MonoidAlgebra.mapRingHom G (evalRingHom 1) y),
          (X : S[X]) • y) ∈ AddSubmonoid.closure (monomialPairs S G) := by
    induction y using MonoidAlgebra.induction_linear with
    | zero =>
      simp only [_root_.map_zero, smul_zero]
      exact ⟨zero_mem _, zero_mem _⟩
    | add y y' hy hy' =>
      simpa only [map_add, smul_add, Prod.mk_add_mk] using
        And.intro (add_mem hy.1 hy'.1) (add_mem hy.2 hy'.2)
    | single g p =>
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        simpa only [MonoidAlgebra.single_add, map_add, smul_add, Prod.mk_add_mk] using
          And.intro (add_mem hp.1 hq.1) (add_mem hp.2 hq.2)
      | monomial a z =>
        exact ⟨AddSubmonoid.subset_closure ⟨g, z, a, 0, by
            simp [X_mul_monomial, X_mul_C, C_mul_X_eq_monomial]⟩,
          AddSubmonoid.subset_closure ⟨g, z, 0, a, by
            simp [X_mul_monomial, X_mul_C, C_mul_X_eq_monomial]⟩⟩
  rintro ⟨y₁, y₂⟩ ⟨h₁, h₂, h⟩
  obtain ⟨x₁, hx₁⟩ := MonoidAlgebra.exists_eq_X_smul_add y₁
  obtain ⟨x₂, hx₂⟩ := MonoidAlgebra.exists_eq_X_smul_add y₂
  simp only [h₁, h₂, _root_.map_zero, add_zero] at hx₁ hx₂
  have h' : MonoidAlgebra.mapRingHom G (evalRingHom 1) x₁ =
      MonoidAlgebra.mapRingHom G (evalRingHom 1) x₂ := by
    simpa [hx₁, hx₂, MonoidAlgebra.mapRingHom_smul] using h
  -- `(U x₁, U x₂) = (U x₁, U c) + (U c, U x₂) + (U (-c), U (-c))` for the common value `c`.
  convert add_mem (add_mem (key x₁).1 (key x₂).2) (key (-MonoidAlgebra.mapRingHom G C
    (MonoidAlgebra.mapRingHom G (evalRingHom 1) x₂))).1 using 1
  simp [hx₁, hx₂, h']

/-- The line `1 + ε (f - 1)` from `1` to `f ∈ S[U][G]`, where `ε` is a new variable of the
coefficient ring. -/
private def lineTo (f : MonoidAlgebra S[X] G) : MonoidAlgebra S[X][X] G :=
  1 + (C X : S[X][X]) • (MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom C) f - 1)

private theorem mapRingHom_evalRingHom_zero_lineTo {f : MonoidAlgebra S[X] G}
    (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1) :
    MonoidAlgebra.mapRingHom G (evalRingHom 0) (lineTo f) = 1 := by
  have h := f.mapRingHom_evalRingHom_mapRingHom_mapRingHom C 0
  rw [_root_.map_zero, hf, _root_.map_one] at h
  simp [lineTo, MonoidAlgebra.mapRingHom_smul, h]

/-- Setting `ε = 1` in the line from `1` to `f` recovers `f`. -/
private theorem mapRingHom_lineTo (f : MonoidAlgebra S[X] G) :
    MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom (evalRingHom (1 : S))) (lineTo f) = f := by
  have h : MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom (evalRingHom (1 : S)))
      (MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom C) f) = f := by
    ext g n
    simp
  simp [lineTo, MonoidAlgebra.mapRingHom_smul, h]

/-- If `f, f' ∈ 1 + U S[U][G]` agree at `U = 1`, then `f - 1` and `f' - 1` form an agreeing pair,
also after adjoining `ε` to the coefficient ring. -/
private theorem sub_one_mem_agreeingPairs {f f' : MonoidAlgebra S[X] G}
    (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1)
    (hf' : MonoidAlgebra.mapRingHom G (evalRingHom 0) f' = 1)
    (h : MonoidAlgebra.mapRingHom G (evalRingHom 1) f =
      MonoidAlgebra.mapRingHom G (evalRingHom 1) f') :
    (MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom C) f - 1,
      MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom C) f' - 1) ∈ agreeingPairs S[X] G := by
  have h₀ := f.mapRingHom_evalRingHom_mapRingHom_mapRingHom C 0
  have h₀' := f'.mapRingHom_evalRingHom_mapRingHom_mapRingHom C 0
  have h₁ := f.mapRingHom_evalRingHom_mapRingHom_mapRingHom C 1
  have h₁' := f'.mapRingHom_evalRingHom_mapRingHom_mapRingHom C 1
  simp only [_root_.map_zero, _root_.map_one, hf, hf', h] at h₀ h₀' h₁ h₁'
  exact ⟨by simp [h₀], by simp [h₀'], by simp [h₁, h₁']⟩

end Pairs

/-! ### Weight factors and the weighted unit law -/

section UnitLaw

variable {R : Type u} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
  (D : Determinant R[T;T⁻¹] (MonoidAlgebra R[T;T⁻¹] (G × Multiplicative ℤ)) d)

/-- A determinant `D` of `G × ℤ` with coefficients in `R[T;T⁻¹]` *has weight factors* `P` along a
finite set `M` of weights if each `P m g ∈ R[X]` has constant term `1` and
`D(1 - X Vᵏ g) = ∏_{m ∈ M} P_{m,g}(T ^ (k m) X)` for all `g ∈ G` and `k ≥ 1`, where `V` is the
generator of `ℤ`. -/
structure HasWeightFactors (M : Finset ℤ) (P : ℤ → G → R[X]) : Prop where
  /-- The factors have constant term `1`. -/
  coeff_zero : ∀ m ∈ M, ∀ g, (P m g).coeff 0 = 1
  /-- The reverse characteristic polynomials of `Vᵏ g` factor by weight. -/
  charpolyRev_single : ∀ (g : G) (k : ℕ), 0 < k →
    D.charpolyRev (MonoidAlgebra.single (g, Multiplicative.ofAdd (k : ℤ)) 1) =
      ∏ m ∈ M, ((P m g).map LaurentPolynomial.C).comp (C (LaurentPolynomial.T (k * m)) * X)

variable {D} {M : Finset ℤ} {P : ℤ → G → R[X]}

/-- The twisted evaluation at `1 - z Uᵃ g` is `∏_{m ∈ M} P_{m,g}(z (T ^ m X)ᵃ)`. -/
private theorem HasWeightFactors.coe_twistedEval_one_sub_single (hD : D.HasWeightFactors M P)
    (g : G) (z : S) {a : ℕ} (ha : 0 < a) :
    (D.twistedEval (1 - MonoidAlgebra.single g (C z * X ^ a)) : PowerSeries S[T;T⁻¹]) =
      ∏ m ∈ M, PowerSeries.weightSubst m
        ((((P m g).map (algebraMap R S)).comp (C z * X ^ a) : S[X]) : PowerSeries S) := by
  rw [twistedEval_one_sub_single, hD.charpolyRev_single g a ha, map_prod,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  exact Finset.prod_congr rfl fun m _ ↦ (PowerSeries.weightSubst_coe_map_comp m (P m g) z a).symm

private theorem HasWeightFactors.coeff_zero_comp (hD : D.HasWeightFactors M P) {m : ℤ}
    (hm : m ∈ M) (g : G) (z : S) {a : ℕ} (ha : 0 < a) :
    (((P m g).map (algebraMap R S)).comp (C z * X ^ a)).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_comp]
  simp [ha.ne', ← coeff_zero_eq_aeval_zero', hD.coeff_zero m hm g]

/-- For `f ∈ 1 + U S[U][G]`, the twisted evaluation `D(f(X V))` factors by weight into
polynomials with constant term `1`. -/
theorem HasWeightFactors.exists_coe_twistedEval_eq (hD : D.HasWeightFactors M P)
    {f : MonoidAlgebra S[X] G} (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1) :
    ∃ Q : ℤ → S[X], (∀ m ∈ M, (Q m).coeff 0 = 1) ∧
      (D.twistedEval f : PowerSeries S[T;T⁻¹]) =
        ∏ m ∈ M, PowerSeries.weightSubst m (Q m : PowerSeries S) := by
  -- The elements whose twisted evaluation factors form a submonoid.
  let N : Submonoid (MonoidAlgebra S[X] G) :=
    { carrier := {p | ∃ Q : ℤ → PowerSeries S, (∀ m ∈ M, PowerSeries.constantCoeff (Q m) = 1) ∧
        (D.twistedEval p : PowerSeries S[T;T⁻¹]) = ∏ m ∈ M, PowerSeries.weightSubst m (Q m)}
      one_mem' := ⟨1, fun _ _ ↦ by simp, by simp⟩
      mul_mem' := by
        rintro p q ⟨Q, hQ, hp⟩ ⟨Q', hQ', hq⟩
        refine ⟨Q * Q', fun m hm ↦ by simp [hQ m hm, hQ' m hm], ?_⟩
        simp [hp, hq, Finset.prod_mul_distrib] }
  have hN (g : G) (z : S) (a : ℕ) (ha : 0 < a) : 1 - MonoidAlgebra.single g (C z * X ^ a) ∈ N :=
    ⟨fun m ↦ (((P m g).map (algebraMap R S)).comp (C z * X ^ a) : S[X]), fun m hm ↦ by
      rw [Polynomial.constantCoeff_coe, hD.coeff_zero_comp hm g z ha],
      hD.coe_twistedEval_one_sub_single g z ha⟩
  obtain ⟨Q, hQ, h⟩ := PowerSeries.exists_eq_prod_weightSubst_of_forall_X_pow_dvd (M := M)
    (H := (D.twistedEval f : PowerSeries S[T;T⁻¹])) fun r ↦ by
      obtain ⟨p, ⟨Q, hQ, hp⟩, y, hy⟩ := MonoidAlgebra.exists_mem_eq_add_X_pow_smul hN hf r
      refine ⟨Q, hQ, ?_⟩
      rw [← hp]
      simpa using map_dvd (Polynomial.coeToPowerSeries.ringHom (R := S[T;T⁻¹]))
        (X_pow_dvd_twistedEval_sub D hy)
  have hpoly := PowerSeries.exists_coe_eq_of_coe_eq_prod_weightSubst
    (fun m hm ↦ by rw [hQ m hm]; exact isUnit_one) h
  choose! q hq using hpoly
  refine ⟨q, fun m hm ↦ ?_, h.trans (Finset.prod_congr rfl fun m hm ↦ by rw [hq m hm])⟩
  rw [← Polynomial.constantCoeff_coe, hq m hm, hQ m hm]

variable (D M) in
open Classical in
/-- The **weighted unit law** of a determinant `D` of `G × ℤ` with coefficients in `R[T;T⁻¹]`. If
`D` has weight factors along `M`, then for `f ∈ 1 + U S[U][G]` the polynomials
`D₀^{(m)}(f) = weightedUnitLaw D M m f ∈ 1 + U S[U]`, for `m ∈ M`, are the unique ones with
`D(f(X V)) = ∏_{m ∈ M} D₀^{(m)}(f)(T ^ m X)`
(`TauCeti.Determinant.HasWeightFactors.coe_twistedEval`,
`TauCeti.Determinant.weightedUnitLaw_eq`). The value is `1` if `m ∉ M`, and also if there is no
such factorisation. -/
def weightedUnitLaw (m : ℤ) (f : MonoidAlgebra S[X] G) : S[X] :=
  if h : m ∈ M ∧ ∃ Q : ℤ → S[X], (∀ m ∈ M, (Q m).coeff 0 = 1) ∧
      (D.twistedEval f : PowerSeries S[T;T⁻¹]) =
        ∏ m ∈ M, PowerSeries.weightSubst m (Q m : PowerSeries S)
  then h.2.choose m else 1

variable {f f' : MonoidAlgebra S[X] G} {m : ℤ}

/-- The weighted unit law is trivial at a weight outside `M`. -/
@[simp]
theorem weightedUnitLaw_of_notMem (hm : m ∉ M) : D.weightedUnitLaw M m f = 1 :=
  dite_eq_right fun h ↦ hm h.1

/-- The value of the weighted unit law has constant term `1`. -/
@[simp]
theorem coeff_zero_weightedUnitLaw : (D.weightedUnitLaw M m f).coeff 0 = 1 := by
  rw [weightedUnitLaw]
  split_ifs with h
  · exact h.2.choose_spec.1 m h.1
  · simp

/-- **Uniqueness of the weighted unit law.** If the twisted evaluation at `f` factors by weight into
polynomials `Q m` with constant term `1`, the weighted unit law at `f` is given by these
polynomials. -/
theorem weightedUnitLaw_eq {Q : ℤ → S[X]} (hQ : ∀ m ∈ M, (Q m).coeff 0 = 1)
    (h : (D.twistedEval f : PowerSeries S[T;T⁻¹]) =
      ∏ m ∈ M, PowerSeries.weightSubst m (Q m : PowerSeries S)) (hm : m ∈ M) :
    D.weightedUnitLaw M m f = Q m := by
  have hex : m ∈ M ∧ ∃ Q : ℤ → S[X], (∀ m ∈ M, (Q m).coeff 0 = 1) ∧
      (D.twistedEval f : PowerSeries S[T;T⁻¹]) =
        ∏ m ∈ M, PowerSeries.weightSubst m (Q m : PowerSeries S) := ⟨hm, Q, hQ, h⟩
  rw [weightedUnitLaw, dite_eq_left hex]
  exact Polynomial.coe_injective S <| PowerSeries.eq_of_prod_weightSubst_eq
    (fun m hm ↦ by rw [Polynomial.constantCoeff_coe, hex.2.choose_spec.1 m hm])
    (fun m hm ↦ by rw [Polynomial.constantCoeff_coe, hQ m hm])
    (hex.2.choose_spec.2.symm.trans h) m hm

/-- The weighted unit law preserves `1`. -/
@[simp]
theorem weightedUnitLaw_one : D.weightedUnitLaw M m (1 : MonoidAlgebra S[X] G) = 1 := by
  by_cases hm : m ∈ M
  · exact weightedUnitLaw_eq (Q := 1) (by simp) (by simp) hm
  · exact weightedUnitLaw_of_notMem hm

namespace HasWeightFactors

variable (hD : D.HasWeightFactors M P)
include hD

/-- The weighted unit law factors the twisted evaluation by weight. -/
theorem coe_twistedEval (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1) :
    (D.twistedEval f : PowerSeries S[T;T⁻¹]) =
      ∏ m ∈ M, PowerSeries.weightSubst m (D.weightedUnitLaw M m f : PowerSeries S) := by
  obtain ⟨Q, hQ, h⟩ := hD.exists_coe_twistedEval_eq hf
  exact h.trans (Finset.prod_congr rfl fun m hm ↦ by rw [weightedUnitLaw_eq hQ h hm])

/-- The weighted unit law is multiplicative, also on noncommuting elements. -/
theorem weightedUnitLaw_mul (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1)
    (hf' : MonoidAlgebra.mapRingHom G (evalRingHom 0) f' = 1) :
    D.weightedUnitLaw M m (f * f') = D.weightedUnitLaw M m f * D.weightedUnitLaw M m f' := by
  by_cases hm : m ∈ M
  · exact weightedUnitLaw_eq (Q := fun m ↦ D.weightedUnitLaw M m f * D.weightedUnitLaw M m f')
      (by simp [mul_coeff_zero])
      (by simp [hD.coe_twistedEval hf, hD.coe_twistedEval hf', Finset.prod_mul_distrib]) hm
  · simp [hm]

/-- The weighted unit law at `1 - z Uᵃ g` is `P_{m,g}(z Uᵃ)`, for `m ∈ M` and `a ≥ 1`. -/
theorem weightedUnitLaw_one_sub_single (hm : m ∈ M) (g : G) (z : S) {a : ℕ} (ha : 0 < a) :
    D.weightedUnitLaw M m (1 - MonoidAlgebra.single g (C z * X ^ a)) =
      ((P m g).map (algebraMap R S)).comp (C z * X ^ a) :=
  weightedUnitLaw_eq (Q := fun m ↦ ((P m g).map (algebraMap R S)).comp (C z * X ^ a))
    (fun _ hm ↦ hD.coeff_zero_comp hm g z ha) (hD.coe_twistedEval_one_sub_single g z ha) hm

/-- The weighted unit law is natural in the coefficient algebra. -/
theorem map_weightedUnitLaw {S' : Type*} [CommRing S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1) :
    (D.weightedUnitLaw M m f).map (φ : S →+* S') =
      D.weightedUnitLaw M m
        (MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom (φ : S →+* S')) f) := by
  by_cases hm : m ∈ M
  · refine (weightedUnitLaw_eq (Q := fun m ↦ (D.weightedUnitLaw M m f).map (φ : S →+* S'))
      (by simp) ?_ hm).symm
    rw [← map_twistedEval, Polynomial.polynomial_map_coe, hD.coe_twistedEval hf, map_prod]
    simp only [PowerSeries.map_weightSubst, Polynomial.polynomial_map_coe]
  · simp [hm]

/-- The weighted unit law preserves congruences modulo powers of `U`. -/
theorem X_pow_dvd_weightedUnitLaw_sub (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1)
    {y : MonoidAlgebra S[X] G} {r : ℕ} (h : f = f' + (X ^ r : S[X]) • y) :
    X ^ r ∣ D.weightedUnitLaw M m f - D.weightedUnitLaw M m f' := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp
  by_cases hm : m ∈ M
  · have hf' : MonoidAlgebra.mapRingHom G (evalRingHom 0) f' = 1 := by
      rw [← hf, h]
      simp [MonoidAlgebra.mapRingHom_smul, hr.ne']
    have hdvd := map_dvd (Polynomial.coeToPowerSeries.ringHom (R := S[T;T⁻¹]))
      (X_pow_dvd_twistedEval_sub D h)
    simp only [map_pow, map_sub, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
      hD.coe_twistedEval hf, hD.coe_twistedEval hf'] at hdvd
    have key := PowerSeries.X_pow_dvd_sub_of_X_pow_dvd_prod_weightSubst_sub (by simp) (by simp)
      hdvd m hm
    exact X_pow_dvd_iff.2 fun n hn ↦ by simpa using PowerSeries.X_pow_dvd_iff.1 key n hn
  · simp [hm]

section Ext

variable {R' : Type*} [CommRing R'] [Algebra R' S] {d' : ℕ}
  {D' : Determinant R'[T;T⁻¹] (MonoidAlgebra R'[T;T⁻¹] (G × Multiplicative ℤ)) d'}
  {M' : Finset ℤ} {P' : ℤ → G → R'[X]} {m' : ℤ}

/-- **Extensionality of the weighted unit law.** The values at the elementary factors `1 - z Uᵃ g`,
for `a ≥ 1`, determine the weighted unit law of a given weight on `1 + U S[U][G]`: two weighted unit
laws with the same values there are equal, also when they come from determinants over different
rings or have different weights. -/
theorem weightedUnitLaw_ext (hD' : D'.HasWeightFactors M' P')
    (h : ∀ (g : G) (z : S) (a : ℕ), 0 < a →
      D.weightedUnitLaw M m (1 - MonoidAlgebra.single g (C z * X ^ a)) =
        D'.weightedUnitLaw M' m' (1 - MonoidAlgebra.single g (C z * X ^ a)))
    (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1) :
    D.weightedUnitLaw M m f = D'.weightedUnitLaw M' m' f := by
  -- The elements at which the two laws agree form a submonoid.
  let N : Submonoid (MonoidAlgebra S[X] G) :=
    { carrier := {p | MonoidAlgebra.mapRingHom G (evalRingHom 0) p = 1 ∧
        D.weightedUnitLaw M m p = D'.weightedUnitLaw M' m' p}
      one_mem' := by simp
      mul_mem' := by
        rintro p q ⟨hp, hpq⟩ ⟨hq, hpq'⟩
        exact ⟨by simp [hp, hq], by
          rw [hD.weightedUnitLaw_mul hp hq, hD'.weightedUnitLaw_mul hp hq, hpq, hpq']⟩ }
  ext r
  obtain ⟨p, ⟨-, hp⟩, y, hy⟩ := MonoidAlgebra.exists_mem_eq_add_X_pow_smul (N := N)
    (fun g z a ha ↦ ⟨by simp [ha.ne'], h g z a ha⟩) hf (r + 1)
  have hdvd := dvd_sub (hD.X_pow_dvd_weightedUnitLaw_sub (m := m) hf hy)
    (hD'.X_pow_dvd_weightedUnitLaw_sub (m := m') hf hy)
  rw [hp, sub_sub_sub_cancel_right] at hdvd
  simpa [sub_eq_zero] using X_pow_dvd_iff.1 hdvd r r.lt_succ_self

/-- Two weighted unit laws agree on `1 + U S[U][G]` if the weight factors which prescribe their
values have the same images in `S[X]`. The two determinants may be defined over different rings, for
instance one may be a base change of the other. -/
theorem weightedUnitLaw_congr (hD' : D'.HasWeightFactors M' P') (hm : m ∈ M) (hm' : m' ∈ M')
    (hP : ∀ g, (P m g).map (algebraMap R S) = (P' m' g).map (algebraMap R' S))
    (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1) :
    D.weightedUnitLaw M m f = D'.weightedUnitLaw M' m' f :=
  hD.weightedUnitLaw_ext hD' (fun g z a ha ↦ by
    rw [hD.weightedUnitLaw_one_sub_single hm g z ha, hD'.weightedUnitLaw_one_sub_single hm' g z ha,
      hP g]) hf

end Ext

/-! ### Evaluation at `U = 1` -/

/-- The unit law evaluated at `U = 1` is natural in the coefficient algebra. -/
theorem map_eval_one_weightedUnitLaw {S' : Type*} [CommRing S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1) :
    φ ((D.weightedUnitLaw M m f).eval 1) = (D.weightedUnitLaw M m
      (MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom (φ : S →+* S')) f)).eval 1 := by
  rw [← hD.map_weightedUnitLaw φ hf, eval_one_map, RingHom.coe_coe]

/-- The evaluated unit law preserves congruences modulo a scalar. -/
private theorem dvd_eval_one_sub (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1)
    (hf' : MonoidAlgebra.mapRingHom G (evalRingHom 0) f' = 1) {c : S} {y : MonoidAlgebra S[X] G}
    (h : f = f' + C c • y) :
    c ∣ (D.weightedUnitLaw M m f).eval 1 - (D.weightedUnitLaw M m f').eval 1 := by
  have hc : Ideal.Quotient.mkₐ R (Ideal.span {c}) c = 0 := by
    rw [Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self c)
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk R,
    hD.map_eval_one_weightedUnitLaw _ hf, hD.map_eval_one_weightedUnitLaw _ hf']
  simp [h, MonoidAlgebra.mapRingHom_smul, hc]

/-- The pairs of elements of `1 + U S[U][G]` with the same evaluated unit law. -/
private def equalValuePairs (m : ℤ) :
    Submonoid (MonoidAlgebra S[X] G × MonoidAlgebra S[X] G) where
  carrier := {q | MonoidAlgebra.mapRingHom G (evalRingHom 0) q.1 = 1 ∧
    MonoidAlgebra.mapRingHom G (evalRingHom 0) q.2 = 1 ∧
    (D.weightedUnitLaw M m q.1).eval 1 = (D.weightedUnitLaw M m q.2).eval 1}
  one_mem' := by simp
  mul_mem' := by
    rintro q q' ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩
    simp [h₁, h₂, h₁', h₂', hD.weightedUnitLaw_mul, h₃, h₃']

/-- The unit law takes the same value `P_{m,g}(-z)` at `U = 1` on `1 + z Uᵃ⁺¹ g` for all `a`. -/
private theorem one_add_mem_equalValuePairs (m : ℤ) (g : G) (z : S) (a b : ℕ) :
    1 + (MonoidAlgebra.single g (monomial (a + 1) z), MonoidAlgebra.single g (monomial (b + 1) z)) ∈
      hD.equalValuePairs m := by
  have h (n : ℕ) : 1 + MonoidAlgebra.single g (monomial (n + 1) z) =
      1 - MonoidAlgebra.single g (C (-z) * X ^ (n + 1)) := by
    simp [C_mul_X_pow_eq_monomial]
  refine ⟨by simp [eval_monomial], by simp [eval_monomial], ?_⟩
  by_cases hm : m ∈ M
  · simp only [Prod.fst_add, Prod.snd_add, Prod.fst_one, Prod.snd_one, h,
      hD.weightedUnitLaw_one_sub_single hm g _ (Nat.succ_pos _)]
    simp [eval_comp]
  · simp [hm]

/-- If `f` and `f'` agree at `U = 1`, the evaluated unit laws of the lines from `1` to `f` and to
`f'` agree, because they agree modulo every power of the parameter `ε`. -/
private theorem eval_one_weightedUnitLaw_lineTo_eq
    (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1)
    (hf' : MonoidAlgebra.mapRingHom G (evalRingHom 0) f' = 1)
    (h : MonoidAlgebra.mapRingHom G (evalRingHom 1) f =
      MonoidAlgebra.mapRingHom G (evalRingHom 1) f') :
    (D.weightedUnitLaw M m (lineTo f)).eval 1 = (D.weightedUnitLaw M m (lineTo f')).eval 1 := by
  ext r
  -- Approximate the pair of lines modulo `ε ^ (r + 1)` by a pair with the same evaluated unit law.
  have hN (e : MonoidAlgebra S[X][X] G × MonoidAlgebra S[X][X] G) (he : e ∈ monomialPairs S[X] G)
      (k : ℕ) : 1 + (C X : S[X][X]) ^ (k + 1) • e ∈ hD.equalValuePairs m := by
    obtain ⟨g, z, a, b, rfl⟩ := he
    convert hD.one_add_mem_equalValuePairs m g (X ^ (k + 1) * z) a b using 2
    simp only [Prod.smul_mk, MonoidAlgebra.smul_single, smul_eq_mul, ← C_pow, C_mul_monomial]
  obtain ⟨w, -, ⟨hw₁, hw₂, hw⟩, y, -, hy⟩ :=
    (hD.equalValuePairs m).exists_one_add_smul_mem_eq_add_pow_smul
      monomialPairs_subset_agreeingPairs agreeingPairs_subset_closure_monomialPairs hN
      (sub_one_mem_agreeingPairs hf hf' h) r
  have hpair : (lineTo f, lineTo f') =
      (1 + (C X : S[X][X]) • w) + (C (X ^ (r + 1)) : S[X][X]) • y := by
    refine (congrArg (1 + (C X : S[X][X]) • ·) hy).trans ?_
    rw [C_pow]
    module
  have hdvd := dvd_sub
    (hD.dvd_eval_one_sub (m := m) (mapRingHom_evalRingHom_zero_lineTo hf) hw₁
      (congrArg Prod.fst hpair))
    (hD.dvd_eval_one_sub (m := m) (mapRingHom_evalRingHom_zero_lineTo hf') hw₂
      (congrArg Prod.snd hpair))
  rw [hw, sub_sub_sub_cancel_right] at hdvd
  simpa [sub_eq_zero] using X_pow_dvd_iff.1 hdvd r r.lt_succ_self

/-- The weighted unit law evaluated at `U = 1` depends only on the value of its argument at
`U = 1`: it descends along `S[U][G] → S[G]`. -/
theorem eval_one_weightedUnitLaw_eq (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1)
    (hf' : MonoidAlgebra.mapRingHom G (evalRingHom 0) f' = 1)
    (h : MonoidAlgebra.mapRingHom G (evalRingHom 1) f =
      MonoidAlgebra.mapRingHom G (evalRingHom 1) f') :
    (D.weightedUnitLaw M m f).eval 1 = (D.weightedUnitLaw M m f').eval 1 := by
  -- The evaluated unit laws of the lines from `1` to `f` and `f'` agree; now set `ε = 1`.
  let φ : S[X] →ₐ[R] S := (aeval (1 : S)).restrictScalars R
  have hφ : (φ : S[X] →+* S) = evalRingHom 1 := by simp [φ, coe_aeval_eq_evalRingHom]
  have key := congrArg φ (hD.eval_one_weightedUnitLaw_lineTo_eq (m := m) hf hf' h)
  rwa [hD.map_eval_one_weightedUnitLaw φ (mapRingHom_evalRingHom_zero_lineTo hf),
    hD.map_eval_one_weightedUnitLaw φ (mapRingHom_evalRingHom_zero_lineTo hf'), hφ,
    mapRingHom_lineTo, mapRingHom_lineTo] at key

end HasWeightFactors

end UnitLaw

/-! ### The evaluated law -/

section EvaluatedLaw

variable {R : Type u} [CommRing R]
  {D : Determinant R[T;T⁻¹] (MonoidAlgebra R[T;T⁻¹] (G × Multiplicative ℤ)) d}
  {M : Finset ℤ} {P : ℤ → G → R[X]} {m : ℤ}

variable (D M m) in
/-- The weighted unit law on the line `1 + U (x - 1)` from `1` to `x`, evaluated at `U = 1`. -/
private def lineValue {S : Type*} [CommRing S] [Algebra R S] (x : MonoidAlgebra S G) : S :=
  (D.weightedUnitLaw M m (1 + (X : S[X]) • (MonoidAlgebra.mapRingHom G C x - 1))).eval 1

namespace HasWeightFactors

variable (hD : D.HasWeightFactors M P)

section

variable {S : Type*} [CommRing S] [Algebra R S]
include hD

private theorem map_lineValue {S' : Type*} [CommRing S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (x : MonoidAlgebra S G) :
    φ (lineValue D M m x) = lineValue D M m (MonoidAlgebra.mapRingHom G (φ : S →+* S') x) := by
  rw [lineValue, lineValue, hD.map_eval_one_weightedUnitLaw φ
    x.mapRingHom_evalRingHom_zero_one_add_X_smul, x.mapRingHom_mapRingHom_one_add_X_smul]

/-- Every `f` with value `1` at `U = 0` and `x` at `U = 1` computes the value of the evaluated law
at `x`. -/
private theorem lineValue_eq {x : MonoidAlgebra S G} {f : MonoidAlgebra S[X] G}
    (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1)
    (hx : MonoidAlgebra.mapRingHom G (evalRingHom 1) f = x) :
    lineValue D M m x = (D.weightedUnitLaw M m f).eval 1 :=
  hD.eval_one_weightedUnitLaw_eq x.mapRingHom_evalRingHom_zero_one_add_X_smul hf
    (by simp [MonoidAlgebra.mapRingHom_evalRingHom_one_add_X_smul, hx])

private theorem lineValue_mul (x y : MonoidAlgebra S G) :
    lineValue D M m (x * y) = lineValue D M m x * lineValue D M m y := by
  have hx := x.mapRingHom_evalRingHom_zero_one_add_X_smul
  have hy := y.mapRingHom_evalRingHom_zero_one_add_X_smul
  rw [hD.lineValue_eq (f := (1 + (X : S[X]) • (MonoidAlgebra.mapRingHom G C x - 1)) *
      (1 + (X : S[X]) • (MonoidAlgebra.mapRingHom G C y - 1)))
      (by rw [_root_.map_mul, hx, hy, one_mul])
      (by simp [MonoidAlgebra.mapRingHom_evalRingHom_one_add_X_smul]),
    hD.weightedUnitLaw_mul hx hy, eval_mul, lineValue, lineValue]

end

/-- The **evaluated law** of weight `m`: the polynomial law `R[G] → R` sending `x ∈ S[G]` to the
value at `U = 1` of the weighted unit law `D₀^{(m)}(1 + U (x - 1)) ∈ S[U]`
(`TauCeti.Determinant.HasWeightFactors.factorLaw_toFun`). It is the constant law `1` if
`m ∉ M`. -/
def factorLaw (m : ℤ) : MonoidAlgebra R G →ₚₗ[R] R where
  toFun' S _ _ x :=
    letI : CommRing S := (algebraMap R S).commSemiringToCommRing
    lineValue D M m (MonoidAlgebra.tensorCommAlgEquivL R S G x) ⊗ₜ 1
  isCompat' {S} _ _ {S'} _ _ φ := by
    let : CommRing S := (algebraMap R S).commSemiringToCommRing
    let : CommRing S' := (algebraMap R S').commSemiringToCommRing
    ext x
    simp only [Function.comp_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      MonoidAlgebra.tensorCommAlgEquivL_rTensor, hD.map_lineValue φ]

/-- The evaluated law in terms of `lineValue`, over an `R`-algebra in any universe. -/
private theorem factorLaw_toFun_eq_lineValue (S : Type*) [CommRing S] [Algebra R S]
    (x : S ⊗[R] MonoidAlgebra R G) :
    (hD.factorLaw m).toFun S x =
      lineValue D M m (MonoidAlgebra.tensorCommAlgEquivL R S G x) ⊗ₜ 1 := by
  obtain ⟨n, ψ, p, rfl⟩ := PolynomialLaw.exists_lift x
  rw [← PolynomialLaw.isCompat_apply, ← PolynomialLaw.toFun'_eq_toFun,
    MonoidAlgebra.tensorCommAlgEquivL_rTensor]
  -- The law is defined through the ring structure induced by `R → S`; `ψ` is an algebra map for it.
  let : CommRing (MvPolynomial (Fin n) R) := (algebraMap R _).commSemiringToCommRing
  exact congrArg (· ⊗ₜ[R] (1 : R))
    (hD.map_lineValue (m := m) ψ (MonoidAlgebra.tensorCommAlgEquivL R _ G p))

/-- The evaluated law at `x ∈ S ⊗ R[G]`, for a commutative `R`-algebra `S` in any universe: it is
the value at `U = 1` of the weighted unit law at `1 + U (x - 1)`, where `x` is viewed in `S[G]`. -/
theorem factorLaw_toFun (S : Type*) [CommRing S] [Algebra R S] (x : S ⊗[R] MonoidAlgebra R G) :
    (hD.factorLaw m).toFun S x =
      (D.weightedUnitLaw M m (1 + (X : S[X]) • (MonoidAlgebra.mapRingHom G C
        (MonoidAlgebra.tensorCommAlgEquivL R S G x) - 1))).eval 1 ⊗ₜ 1 := by
  rw [factorLaw_toFun_eq_lineValue, lineValue]

/-- The evaluated law is multiplicative. -/
theorem isMultiplicative_factorLaw : (hD.factorLaw m).IsMultiplicative where
  toFun'_one S _ _ := by
    let : CommRing S := (algebraMap R S).commSemiringToCommRing
    rw [PolynomialLaw.toFun'_eq_toFun]
    exact (hD.factorLaw_toFun S 1).trans (by simp [Algebra.TensorProduct.one_def])
  toFun'_mul {S} _ _ x y := by
    let : CommRing S := (algebraMap R S).commSemiringToCommRing
    simp only [PolynomialLaw.toFun'_eq_toFun]
    refine (hD.factorLaw_toFun_eq_lineValue S (x * y)).trans (Eq.trans ?_
      (congrArg₂ (· * ·) (hD.factorLaw_toFun_eq_lineValue S x)
        (hD.factorLaw_toFun_eq_lineValue S y)).symm)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, _root_.map_mul, hD.lineValue_mul]

/-- The evaluated law of weight `m ∈ M` at `1 - s g` is `P_{m,g}(s)`. -/
theorem factorLaw_toFun_one_sub_tmul_single (hm : m ∈ M) {S : Type*} [CommRing S] [Algebra R S]
    (s : S) (g : G) :
    (hD.factorLaw m).toFun S (1 - s ⊗ₜ MonoidAlgebra.single g 1) = aeval s (P m g) ⊗ₜ 1 := by
  rw [factorLaw_toFun_eq_lineValue,
    hD.lineValue_eq (f := 1 - MonoidAlgebra.single g (C s * X ^ 1)) (by simp) (by simp),
    hD.weightedUnitLaw_one_sub_single hm g s Nat.one_pos]
  simp [eval_comp]

end HasWeightFactors

end EvaluatedLaw

end TauCeti.Determinant
