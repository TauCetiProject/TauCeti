/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant.MonoidAlgebra
public import TauCeti.RingTheory.PowerSeries.WeightSubst
import TauCeti.Algebra.MonoidAlgebra.Basic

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
topology.

The value of `D₀^{(m)}(f)` at `U = 1` depends only on the value of `f` at `U = 1`. Therefore
`x ↦ D₀^{(m)}(1 + U (x - 1))|_{U = 1}` is a multiplicative polynomial law `R[G] → R`, the *evaluated
law*, with value `P_{m,g}(s)` at `1 - s g`. To prove the claim one joins `f` to `1` by the line
`1 + ε (f - 1)` and works modulo powers of `ε`: to leading order `εᵏ`, an element which is `1` at
`U = 1` is a product of quotients `(1 - z Uᵃ g) / (1 - z U g)` with `z` divisible by `εᵏ`, and on
these the law takes the value `P_{m,g}(z) / P_{m,g}(z) = 1` at `U = 1`.

## Main declarations

* `TauCeti.Determinant.HasWeightFactors`: the hypothesis on `D`.
* `TauCeti.Determinant.weightedUnitLaw D M m`: the weighted unit law of weight `m`.
* `TauCeti.Determinant.HasWeightFactors.coe_twistedEval` and
  `TauCeti.Determinant.HasWeightFactors.weightedUnitLaw_eq`: its defining factorisation and
  uniqueness.
* `TauCeti.Determinant.HasWeightFactors.weightedUnitLaw_mul`,
  `TauCeti.Determinant.HasWeightFactors.weightedUnitLaw_one_sub_single`,
  `TauCeti.Determinant.HasWeightFactors.map_weightedUnitLaw`: it is multiplicative, has the
  prescribed values, and is natural in `S`.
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

variable {R : Type u} [CommRing R] {G : Type*} [Monoid G] {d : ℕ}

/-! ### Elementary factors in `S[U][G]` -/

section Elementary

variable {S : Type*} [CommRing S]

/-- Setting `U = s` in the coefficients of an element of `S[U][G]`. -/
private abbrev evalCoeff (s : S) : MonoidAlgebra S[X] G →+* MonoidAlgebra S G :=
  MonoidAlgebra.mapRingHom G (evalRingHom s)

/-- Viewing an element of `S[G]` as an element of `S[U][G]` with constant coefficients. -/
private abbrev constCoeff : MonoidAlgebra S G →+* MonoidAlgebra S[X] G :=
  MonoidAlgebra.mapRingHom G C

private theorem evalCoeff_constCoeff (s : S) (x : MonoidAlgebra S G) :
    evalCoeff s (constCoeff x) = x := by
  ext g
  simp

/-- An element of `S[U][G]` is its value at `U = 0` plus a multiple of `U`. -/
private theorem exists_eq_X_smul_add (x : MonoidAlgebra S[X] G) :
    ∃ y, x = (X : S[X]) • y + constCoeff (evalCoeff 0 x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨x', hx⟩ := hx
    obtain ⟨y', hy⟩ := hy
    refine ⟨x' + y', ?_⟩
    rw [map_add, map_add, smul_add, add_add_add_comm, ← hx, ← hy]
  | single g p =>
    refine ⟨MonoidAlgebra.single g p.divX, ?_⟩
    simp [← MonoidAlgebra.single_add, ← coeff_zero_eq_eval_zero, X_mul_divX_add]

/-- An element of `S[U][G]` vanishing at `U = 0` and `U = 1` is `U y` with `y` vanishing at
`U = 1`. -/
private theorem exists_eq_X_smul_of_evalCoeff_eq_zero {z : MonoidAlgebra S[X] G}
    (h₀ : evalCoeff 0 z = 0) (h₁ : evalCoeff 1 z = 0) :
    ∃ y, evalCoeff 1 y = 0 ∧ z = (X : S[X]) • y := by
  obtain ⟨y, hy⟩ := exists_eq_X_smul_add z
  rw [h₀, _root_.map_zero, add_zero] at hy
  exact ⟨y, by simpa [hy, MonoidAlgebra.mapRingHom_smul] using h₁, hy⟩

/-- The elements `1 + t d` of a submonoid, up to terms of higher order `s t`, are closed under
addition of `d`, provided `t` is a multiple of `s`. -/
private theorem exists_one_add_smul_add_mem {K B : Type*} [CommRing K] [Ring B] [Algebra K B]
    (N : Submonoid B) (I : NonUnitalSubalgebra K B) {s t : K} {d₁ d₂ : B} (h₁ : d₁ ∈ I)
    (h₂ : d₂ ∈ I) (H₁ : ∃ v ∈ I, 1 + (s * t) • d₁ + (s * (s * t)) • v ∈ N)
    (H₂ : ∃ v ∈ I, 1 + (s * t) • d₂ + (s * (s * t)) • v ∈ N) :
    ∃ v ∈ I, 1 + (s * t) • (d₁ + d₂) + (s * (s * t)) • v ∈ N := by
  obtain ⟨v₁, hv₁, H₁⟩ := H₁
  obtain ⟨v₂, hv₂, H₂⟩ := H₂
  refine ⟨v₁ + v₂ + t • ((d₁ + s • v₁) * (d₂ + s • v₂)), I.add_mem (I.add_mem hv₁ hv₂)
    (I.smul_mem _ (I.mul_mem (I.add_mem h₁ (I.smul_mem _ hv₁))
      (I.add_mem h₂ (I.smul_mem _ hv₂)))), ?_⟩
  convert N.mul_mem H₁ H₂ using 1
  have h (a b : B) : (1 + (s * t) • a) * (1 + (s * t) • b) =
      1 + (s * t) • a + (s * t) • b + ((s * t) * (s * t)) • (a * b) := by
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm]
    abel
  have h₃ (a v : B) : 1 + (s * t) • a + (s * (s * t)) • v = 1 + (s * t) • (a + s • v) := by
    module
  rw [h₃ d₁, h₃ d₂, h]
  module

/-- If `f' = 1 + s w` and `f = f' + s t d`, then multiplying `f'` by `1 + s t d + s² t u` and `f` by
`1 + s² t v` leaves a difference of order `s² t`. -/
private theorem mul_eq_mul_add_smul {K B : Type*} [CommRing K] [Ring B] [Algebra K B] {s t : K}
    {f f' w d : B} (hw : f' = 1 + s • w) (h : f = f' + (s * t) • d) (u v : B) :
    f * (1 + (s * (s * t)) • v) = f' * (1 + (s * t) • d + (s * (s * t)) • u) +
      (s * (s * t)) • (f * v - w * d - f' * u) := by
  have hd : f' * d = d + s • (w * d) := by
    rw [hw, add_mul, one_mul, smul_mul_assoc]
  rw [mul_add, mul_add, mul_add, mul_one, mul_one, mul_smul_comm, mul_smul_comm, mul_smul_comm, hd]
  nth_rw 1 [h]
  module

/-- Every element of `1 + U S[U][G]` is congruent modulo any power of `U` to an element of any
submonoid containing the elementary factors `1 - z Uᵃ g` with `a ≥ 1`. -/
private theorem exists_mem_eq_add_X_pow_smul (N : Submonoid (MonoidAlgebra S[X] G))
    (hN : ∀ (g : G) (z : S) (a : ℕ), 0 < a → 1 - MonoidAlgebra.single g (C z * X ^ a) ∈ N)
    {f : MonoidAlgebra S[X] G} (hf : evalCoeff 0 f = 1) (r : ℕ) :
    ∃ p ∈ N, ∃ y, f = p + (X ^ r : S[X]) • y := by
  suffices h : ∃ p ∈ N, ∃ y, f = p + (X * X ^ r : S[X]) • y by
    obtain ⟨p, hp, y, h⟩ := h
    exact ⟨p, hp, (X : S[X]) • y, by rw [h, smul_smul, mul_comm]⟩
  induction r with
  | zero =>
    obtain ⟨y, hy⟩ := exists_eq_X_smul_add f
    exact ⟨1, N.one_mem, y, by rw [hf, _root_.map_one] at hy; rw [hy, pow_zero, mul_one, add_comm]⟩
  | succ r ih =>
    obtain ⟨p, hp, y, h⟩ := ih
    obtain ⟨y', hy'⟩ := exists_eq_X_smul_add y
    obtain ⟨w, hw⟩ := exists_eq_X_smul_add p
    have hp0 : evalCoeff 0 p = 1 := by
      rw [← hf, h, map_add, MonoidAlgebra.mapRingHom_smul]
      simp
    rw [hp0, _root_.map_one] at hw
    set c := constCoeff (evalCoeff 0 y)
    -- An element `1 + U ^ (r + 1) c + U ^ (r + 2) v` of the submonoid.
    have key (x : MonoidAlgebra S G) : ∃ v ∈ (⊤ : NonUnitalSubalgebra S[X] (MonoidAlgebra S[X] G)),
        1 + (X * X ^ r : S[X]) • constCoeff x + (X * (X * X ^ r) : S[X]) • v ∈ N := by
      induction x using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, trivial, by simp⟩
      | add x y hx hy =>
        rw [map_add]
        exact exists_one_add_smul_add_mem N ⊤ trivial trivial hx hy
      | single g z =>
        refine ⟨0, trivial, ?_⟩
        convert hN g (-z) (r + 1) r.succ_pos using 1
        rw [smul_zero, add_zero, sub_eq_add_neg, ← MonoidAlgebra.single_neg,
          MonoidAlgebra.mapRingHom_single, MonoidAlgebra.smul_single, smul_eq_mul, C_neg,
          neg_mul, neg_neg, pow_succ', mul_comm]
    obtain ⟨v, -, hv⟩ := key (evalCoeff 0 y)
    refine ⟨_, N.mul_mem hp hv, y' - w * c - p * v, ?_⟩
    have h₁ : p * (1 + (X * X ^ r : S[X]) • c + (X * (X * X ^ r) : S[X]) • v) =
        p + (X * X ^ r : S[X]) • c + (X * X ^ r * X : S[X]) • (w * c) +
          (X * (X * X ^ r) : S[X]) • (p * v) := by
      rw [mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm]
      nth_rw 2 [hw]
      rw [add_mul, one_mul, smul_mul_assoc, smul_add, smul_smul]
      abel
    rw [h₁]
    nth_rw 1 [h, hy']
    rw [pow_succ']
    module

/-- Extending the coefficients of an element of `S[U][G]` from `S` to `S[ε]`. -/
private abbrev extendCoeff : MonoidAlgebra S[X] G →+* MonoidAlgebra (S[X])[X] G :=
  MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom C)

private theorem evalCoeff_extendCoeff (s : S) (x : MonoidAlgebra S[X] G) :
    evalCoeff (C s) (extendCoeff x) = MonoidAlgebra.mapRingHom G C (evalCoeff s x) := by
  have : (evalRingHom (C s)).comp (Polynomial.mapRingHom C) = C.comp (evalRingHom s) := by
    ext <;> simp
  simp only [extendCoeff, evalCoeff, ← RingHom.comp_apply, ← MonoidAlgebra.mapRingHom_comp, this]

/-- The line `1 + ε (f - 1)` in `S[ε][U][G]` from `1` to `f`. -/
private def scaleToOne (f : MonoidAlgebra S[X] G) : MonoidAlgebra (S[X])[X] G :=
  1 + (C X : (S[X])[X]) • (extendCoeff f - 1)

private theorem evalCoeff_zero_scaleToOne {f : MonoidAlgebra S[X] G} (hf : evalCoeff 0 f = 1) :
    evalCoeff 0 (scaleToOne f) = 1 := by
  have h := evalCoeff_extendCoeff 0 f
  rw [hf, _root_.map_one, _root_.map_zero] at h
  rw [scaleToOne, map_add, MonoidAlgebra.mapRingHom_smul, map_sub, h, _root_.map_one, sub_self,
    smul_zero, add_zero]

/-- Setting `ε = 1` in `1 + ε (f - 1)` recovers `f`. -/
private theorem mapRingHom_scaleToOne (f : MonoidAlgebra S[X] G) :
    MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom (evalRingHom (1 : S))) (scaleToOne f) =
      f := by
  have h₁ : (Polynomial.mapRingHom (evalRingHom (1 : S))).comp (Polynomial.mapRingHom C) =
      RingHom.id S[X] := by
    ext <;> simp
  have h₂ : MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom (evalRingHom (1 : S)))
      (extendCoeff f) = f := by
    rw [← RingHom.comp_apply, ← MonoidAlgebra.mapRingHom_comp, h₁, MonoidAlgebra.mapRingHom_id,
      RingHom.id_apply]
  have h₃ : Polynomial.mapRingHom (evalRingHom (1 : S)) (C X) = 1 := by simp
  rw [scaleToOne, map_add, MonoidAlgebra.mapRingHom_smul, map_sub, h₂, h₃, _root_.map_one, one_smul,
    add_sub_cancel]

/-- If `f` and `f'` agree at `U = 0` and `U = 1`, then `1 + ε (f - 1)` and `1 + ε (f' - 1)` differ
by `ε U y` with `y` vanishing at `U = 1`. -/
private theorem exists_scaleToOne_eq {f f' : MonoidAlgebra S[X] G}
    (h₀ : evalCoeff 0 f = evalCoeff 0 f') (h₁ : evalCoeff 1 f = evalCoeff 1 f') :
    ∃ y, evalCoeff 1 y = 0 ∧
      scaleToOne f = scaleToOne f' + (C X : (S[X])[X]) • (X : (S[X])[X]) • y := by
  obtain ⟨y, hy₁, hy⟩ := exists_eq_X_smul_of_evalCoeff_eq_zero (z := f - f')
    (by rw [map_sub, h₀, sub_self]) (by rw [map_sub, h₁, sub_self])
  refine ⟨extendCoeff y, ?_, ?_⟩
  · have := evalCoeff_extendCoeff 1 y
    rwa [_root_.map_one, hy₁, _root_.map_zero] at this
  · have hX : (X : (S[X])[X]) • extendCoeff y = extendCoeff f - extendCoeff f' := by
      rw [← map_sub extendCoeff f f', hy, MonoidAlgebra.mapRingHom_smul]
      simp
    rw [hX, scaleToOne, scaleToOne]
    module

end Elementary

/-! ### The twisted evaluation `f ↦ D(f(X V))` -/

section Twist

variable {S : Type*} [CommRing S]

/-- Multiplication by `X V` commutes with the constants of `S[T;T⁻¹][X][G × ℤ]`. -/
private theorem commute_singleOne_single_X (a : S) :
    Commute ((MonoidAlgebra.singleOneRingHom.comp (C.comp LaurentPolynomial.C)) a)
      (MonoidAlgebra.single ((1, Multiplicative.ofAdd 1) : G × Multiplicative ℤ)
        (X : (S[T;T⁻¹])[X])) := by
  simp [commute_iff_eq, MonoidAlgebra.single_mul_single, X_mul_C]

/-- The substitution `U ↦ X V` on coefficients, from `S[U]` to `S[T;T⁻¹][X][G × ℤ]`. -/
private def twistCoeff : S[X] →+* MonoidAlgebra (S[T;T⁻¹])[X] (G × Multiplicative ℤ) :=
  eval₂RingHom' (MonoidAlgebra.singleOneRingHom.comp (C.comp LaurentPolynomial.C))
    (MonoidAlgebra.single (1, Multiplicative.ofAdd 1) X) commute_singleOne_single_X

private theorem twistCoeff_monomial (a : ℕ) (z : S) :
    twistCoeff (G := G) (monomial a z) =
      MonoidAlgebra.single (1, Multiplicative.ofAdd (a : ℤ))
        (C (LaurentPolynomial.C z) * X ^ a) := by
  rw [twistCoeff, eval₂RingHom'_apply, eval₂_monomial]
  simp [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_pow, ← ofAdd_nsmul]

private theorem commute_twistCoeff_of (p : S[X]) (g : G) :
    Commute (twistCoeff p) (((MonoidAlgebra.of (S[T;T⁻¹])[X] _).comp
      (MonoidHom.inl G (Multiplicative ℤ))) g) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | monomial n a =>
    simp [commute_iff_eq, twistCoeff_monomial, MonoidAlgebra.single_mul_single]

/-- The substitution `U ↦ X V` from `S[U][G]` to `S[T;T⁻¹][X][G × ℤ]`, where `V` is the generator
of `ℤ`. -/
private def twist :
    MonoidAlgebra S[X] G →+* MonoidAlgebra (S[T;T⁻¹])[X] (G × Multiplicative ℤ) :=
  MonoidAlgebra.liftNCRingHom twistCoeff
    ((MonoidAlgebra.of _ _).comp (MonoidHom.inl G (Multiplicative ℤ))) commute_twistCoeff_of

private theorem twist_single (g : G) (z : S) (a : ℕ) :
    twist (MonoidAlgebra.single g (C z * X ^ a)) =
      MonoidAlgebra.single (g, Multiplicative.ofAdd (a : ℤ))
        (C (LaurentPolynomial.C z) * X ^ a) := by
  rw [C_mul_X_pow_eq_monomial, twist, MonoidAlgebra.liftNCRingHom_single, twistCoeff_monomial]
  simp [MonoidAlgebra.single_mul_single]

private theorem twist_X_pow_smul (r : ℕ) (x : MonoidAlgebra S[X] G) :
    twist ((X ^ r : S[X]) • x) =
      MonoidAlgebra.single (1, Multiplicative.ofAdd (r : ℤ)) (X ^ r) * twist x := by
  have h : (X ^ r : S[X]) • x = MonoidAlgebra.single 1 (C 1 * X ^ r) * x := by
    ext1
    ext1 g
    rw [C_1, one_mul, MonoidAlgebra.coeff_single_one_mul, MonoidAlgebra.coeff_smul_apply,
      smul_eq_mul]
  rw [h, _root_.map_mul, twist_single]
  simp

private theorem mapRingHom_twist {S' : Type*} [CommRing S'] (φ : S →+* S')
    (x : MonoidAlgebra S[X] G) :
    MonoidAlgebra.mapRingHom _ (Polynomial.mapRingHom (AddMonoidAlgebra.mapRingHom ℤ φ))
      (twist x) = twist (MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom φ) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [MonoidAlgebra.single_add, map_add, hp, hq]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, twist_single, MonoidAlgebra.mapRingHom_single,
        MonoidAlgebra.mapRingHom_single, _root_.map_mul, map_pow, _root_.map_mul, map_pow]
      simp only [coe_mapRingHom, map_C, map_X, twist_single, ← LaurentPolynomial.single_eq_C,
        AddMonoidAlgebra.mapRingHom_single]

variable [Algebra R S]
  (D : Determinant R[T;T⁻¹] (MonoidAlgebra R[T;T⁻¹] (G × Multiplicative ℤ)) d)

/-- The value `D(f(X V)) ∈ S[T;T⁻¹][X]` at `f ∈ S[U][G]` of a determinant of `G × ℤ` with
coefficients in `R[T;T⁻¹]`, where `V` is the generator of `ℤ`. -/
def twistedEval : MonoidAlgebra S[X] G →* (S[T;T⁻¹])[X] :=
  (D.evalMonoidAlgebra (MonoidAlgebra.of _ _) (S[T;T⁻¹])[X]).comp
    (twist (G := G) (S := S) : MonoidAlgebra S[X] G →* _)

private theorem twistedEval_apply (f : MonoidAlgebra S[X] G) :
    D.twistedEval f = D.evalMonoidAlgebra (MonoidAlgebra.of _ _) (S[T;T⁻¹])[X] (twist f) :=
  (rfl)

/-- The twisted evaluation at `1 - z Uᵃ g` is the reverse characteristic polynomial of `Vᵃ g`
at `z Xᵃ`. -/
theorem twistedEval_one_sub_single (g : G) (z : S) (a : ℕ) :
    D.twistedEval (1 - MonoidAlgebra.single g (C z * X ^ a)) =
      aeval (C (LaurentPolynomial.C z) * X ^ a : (S[T;T⁻¹])[X])
        (D.charpolyRev (MonoidAlgebra.single (g, Multiplicative.ofAdd (a : ℤ)) 1)) := by
  rw [twistedEval_apply, map_sub, _root_.map_one, twist_single, evalMonoidAlgebra_one_sub_single,
    MonoidAlgebra.of_apply]

/-- The twisted evaluation is natural in the coefficient algebra. -/
theorem map_twistedEval {S' : Type*} [CommRing S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (f : MonoidAlgebra S[X] G) :
    (D.twistedEval f).map (AddMonoidAlgebra.mapRingHom ℤ (φ : S →+* S')) =
      D.twistedEval (MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom (φ : S →+* S')) f) := by
  have h : (AddMonoidAlgebra.mapRingHom ℤ (φ : S →+* S')).comp (algebraMap R[T;T⁻¹] S[T;T⁻¹]) =
      algebraMap R[T;T⁻¹] S'[T;T⁻¹] := by
    rw [AddMonoidAlgebra.algebraMap_def, AddMonoidAlgebra.algebraMap_def,
      ← AddMonoidAlgebra.mapRingHom_comp, φ.comp_algebraMap]
  let ψ : S[T;T⁻¹] →ₐ[R[T;T⁻¹]] S'[T;T⁻¹] :=
    { AddMonoidAlgebra.mapRingHom ℤ (φ : S →+* S') with commutes' := RingHom.congr_fun h }
  rw [twistedEval_apply, twistedEval_apply, ← mapRingHom_twist]
  exact D.map_evalMonoidAlgebra _ (Polynomial.mapAlgHom ψ) _

private theorem X_pow_dvd_twistedEval_sub {f p y : MonoidAlgebra S[X] G} {r : ℕ}
    (h : f = p + (X ^ r : S[X]) • y) : X ^ r ∣ D.twistedEval f - D.twistedEval p := by
  rw [← Ideal.mem_span_singleton]
  refine D.evalMonoidAlgebra_sub_mem _ ?_
  rw [h, MonoidHom.coe_ofClass, map_add, map_add, twist_X_pow_smul, _root_.map_mul,
    MonoidAlgebra.mapRingHom_single,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), MonoidAlgebra.single_zero,
    zero_mul, add_zero]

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

/-- The weight-`m` substitution of `P(z Uᵃ)` is the value of `P(T ^ (a m) X)` at `z Xᵃ`. -/
private theorem aeval_comp_eq_weightSubst (m : ℤ) (z : S) (a : ℕ) (p : R[X]) :
    ((aeval (C (LaurentPolynomial.C z) * X ^ a : (S[T;T⁻¹])[X])
      ((p.map LaurentPolynomial.C).comp (C (LaurentPolynomial.T (a * m)) * X)) :
        (S[T;T⁻¹])[X]) : PowerSeries S[T;T⁻¹]) =
      PowerSeries.weightSubst m
        (((p.map (algebraMap R S)).comp (C z * X ^ a) : S[X]) : PowerSeries S) := by
  have hX : PowerSeries.weightSubst m (PowerSeries.X : PowerSeries S) =
      PowerSeries.C (LaurentPolynomial.T m) * PowerSeries.X := by
    simp [PowerSeries.weightSubst_apply]
  have hC (r : S) : PowerSeries.weightSubst m (PowerSeries.C r) =
      PowerSeries.C (LaurentPolynomial.C r) := by
    ext n
    rw [PowerSeries.coeff_weightSubst, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs with hn <;> simp [hn]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, add_comp, map_add, Polynomial.coe_add, hp, hq]
  | monomial n r =>
    have hr : AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S) (LaurentPolynomial.C r) =
        LaurentPolynomial.C (algebraMap R S r) := by
      rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single,
        LaurentPolynomial.single_eq_C]
    have hT : AddMonoidAlgebra.mapRingHom ℤ (algebraMap R S) (LaurentPolynomial.T (a * m)) =
        LaurentPolynomial.T m ^ a := by
      rw [LaurentPolynomial.T, AddMonoidAlgebra.mapRingHom_single, _root_.map_one,
        LaurentPolynomial.T_pow, LaurentPolynomial.T]
    simp only [← C_mul_X_pow_eq_monomial, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
      mul_comp, C_comp, pow_comp, X_comp, _root_.map_mul, map_pow, aeval_C, aeval_X,
      Polynomial.algebraMap_apply, AddMonoidAlgebra.algebraMap_def, hr, hT, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, hX, hC]
    ring

/-- The twisted evaluation at `1 - z Uᵃ g` is `∏_{m ∈ M} P_{m,g}(z (T ^ m X)ᵃ)`. -/
private theorem HasWeightFactors.coe_twistedEval_one_sub_single (hD : D.HasWeightFactors M P)
    (g : G) (z : S) {a : ℕ} (ha : 0 < a) :
    (D.twistedEval (1 - MonoidAlgebra.single g (C z * X ^ a)) : PowerSeries S[T;T⁻¹]) =
      ∏ m ∈ M, PowerSeries.weightSubst m
        ((((P m g).map (algebraMap R S)).comp (C z * X ^ a) : S[X]) : PowerSeries S) := by
  rw [twistedEval_one_sub_single, hD.charpolyRev_single g a ha, map_prod,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  exact Finset.prod_congr rfl fun m _ ↦ aeval_comp_eq_weightSubst m z a (P m g)

private theorem HasWeightFactors.coeff_zero_comp (hD : D.HasWeightFactors M P) {m : ℤ}
    (hm : m ∈ M) (g : G) (z : S) {a : ℕ} (ha : 0 < a) :
    (((P m g).map (algebraMap R S)).comp (C z * X ^ a)).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_C, eval_pow, eval_X, zero_pow ha.ne',
    mul_zero, ← coeff_zero_eq_eval_zero, coeff_map, hD.coeff_zero m hm g, _root_.map_one]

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
      obtain ⟨p, ⟨Q, hQ, hp⟩, y, hy⟩ := exists_mem_eq_add_X_pow_smul N hN hf r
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
`TauCeti.Determinant.HasWeightFactors.weightedUnitLaw_eq`). If there is no such factorisation, the
value is `1`. -/
def weightedUnitLaw (m : ℤ) (f : MonoidAlgebra S[X] G) : S[X] :=
  if h : ∃ Q : ℤ → S[X], (∀ m ∈ M, (Q m).coeff 0 = 1) ∧
      (D.twistedEval f : PowerSeries S[T;T⁻¹]) =
        ∏ m ∈ M, PowerSeries.weightSubst m (Q m : PowerSeries S)
  then h.choose m else 1

namespace HasWeightFactors

variable (hD : D.HasWeightFactors M P) {f f' : MonoidAlgebra S[X] G} {m : ℤ}
include hD

/-- The value of the weighted unit law has constant term `1`. -/
theorem coeff_zero_weightedUnitLaw (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1)
    (hm : m ∈ M) : (D.weightedUnitLaw M m f).coeff 0 = 1 := by
  have h := hD.exists_coe_twistedEval_eq hf
  rw [weightedUnitLaw, dite_eq_left h]
  exact h.choose_spec.1 m hm

/-- The weighted unit law factors the twisted evaluation by weight. -/
theorem coe_twistedEval (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1) :
    (D.twistedEval f : PowerSeries S[T;T⁻¹]) =
      ∏ m ∈ M, PowerSeries.weightSubst m (D.weightedUnitLaw M m f : PowerSeries S) := by
  have h := hD.exists_coe_twistedEval_eq hf
  simp only [weightedUnitLaw, dite_eq_left h]
  exact h.choose_spec.2

/-- The weighted unit law is the only factorisation by weight of the twisted evaluation into
polynomials with constant term `1`. -/
theorem weightedUnitLaw_eq (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1)
    {Q : ℤ → S[X]} (hQ : ∀ m ∈ M, (Q m).coeff 0 = 1)
    (h : (D.twistedEval f : PowerSeries S[T;T⁻¹]) =
      ∏ m ∈ M, PowerSeries.weightSubst m (Q m : PowerSeries S)) (hm : m ∈ M) :
    D.weightedUnitLaw M m f = Q m :=
  Polynomial.coe_injective S <| PowerSeries.eq_of_prod_weightSubst_eq
    (fun m hm ↦ by rw [Polynomial.constantCoeff_coe, hD.coeff_zero_weightedUnitLaw hf hm])
    (fun m hm ↦ by rw [Polynomial.constantCoeff_coe, hQ m hm])
    ((hD.coe_twistedEval hf).symm.trans h) m hm

/-- The weighted unit law preserves `1`. -/
theorem weightedUnitLaw_one (hm : m ∈ M) :
    D.weightedUnitLaw M m (1 : MonoidAlgebra S[X] G) = 1 :=
  hD.weightedUnitLaw_eq (Q := 1) (_root_.map_one _) (by simp) (by simp) hm

/-- The weighted unit law is multiplicative, also on noncommuting elements. -/
theorem weightedUnitLaw_mul (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1)
    (hf' : MonoidAlgebra.mapRingHom G (evalRingHom 0) f' = 1) (hm : m ∈ M) :
    D.weightedUnitLaw M m (f * f') = D.weightedUnitLaw M m f * D.weightedUnitLaw M m f' :=
  hD.weightedUnitLaw_eq (Q := fun m ↦ D.weightedUnitLaw M m f * D.weightedUnitLaw M m f')
    (by rw [_root_.map_mul, hf, hf', one_mul])
    (fun m hm ↦ by rw [mul_coeff_zero, hD.coeff_zero_weightedUnitLaw hf hm,
      hD.coeff_zero_weightedUnitLaw hf' hm, one_mul])
    (by simp [hD.coe_twistedEval hf, hD.coe_twistedEval hf', Finset.prod_mul_distrib]) hm

/-- The weighted unit law at `1 - z Uᵃ g` is `P_{m,g}(z Uᵃ)`, for `a ≥ 1`. -/
theorem weightedUnitLaw_one_sub_single (hm : m ∈ M) (g : G) (z : S) {a : ℕ} (ha : 0 < a) :
    D.weightedUnitLaw M m (1 - MonoidAlgebra.single g (C z * X ^ a)) =
      ((P m g).map (algebraMap R S)).comp (C z * X ^ a) :=
  hD.weightedUnitLaw_eq (Q := fun m ↦ ((P m g).map (algebraMap R S)).comp (C z * X ^ a))
    (by simp [ha.ne']) (fun _ hm ↦ hD.coeff_zero_comp hm g z ha)
    (hD.coe_twistedEval_one_sub_single g z ha) hm

/-- The weighted unit law is natural in the coefficient algebra. -/
theorem map_weightedUnitLaw {S' : Type*} [CommRing S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1) (hm : m ∈ M) :
    (D.weightedUnitLaw M m f).map (φ : S →+* S') =
      D.weightedUnitLaw M m
        (MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom (φ : S →+* S')) f) := by
  refine (hD.weightedUnitLaw_eq (Q := fun m ↦ (D.weightedUnitLaw M m f).map (φ : S →+* S'))
    ?_ (fun m hm ↦ by simp [hD.coeff_zero_weightedUnitLaw hf hm]) ?_ hm).symm
  · have h : (evalRingHom 0).comp (Polynomial.mapRingHom (φ : S →+* S')) =
        (φ : S →+* S').comp (evalRingHom 0) := by
      ext <;> simp
    rw [← RingHom.comp_apply, ← MonoidAlgebra.mapRingHom_comp, h, MonoidAlgebra.mapRingHom_comp,
      RingHom.comp_apply, hf, _root_.map_one]
  · rw [← map_twistedEval, Polynomial.polynomial_map_coe, hD.coe_twistedEval hf, map_prod]
    exact Finset.prod_congr rfl fun m _ ↦ by
      rw [PowerSeries.map_weightSubst, Polynomial.polynomial_map_coe]

/-- The weighted unit laws of two determinants with the same weight factors agree, also when the
second is defined over an `R`-algebra `R'`: they are determined by the values at `1 - z Uᵃ g`. -/
theorem weightedUnitLaw_eq_of_isScalarTower {R' : Type*} [CommRing R'] [Algebra R R']
    [Algebra R' S] [IsScalarTower R R' S] {d' : ℕ}
    {D' : Determinant R'[T;T⁻¹] (MonoidAlgebra R'[T;T⁻¹] (G × Multiplicative ℤ)) d'}
    (hD' : D'.HasWeightFactors M fun m g ↦ (P m g).map (algebraMap R R'))
    (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1) (hm : m ∈ M) :
    D'.weightedUnitLaw M m f = D.weightedUnitLaw M m f := by
  suffices h : D'.twistedEval f = D.twistedEval f from
    hD'.weightedUnitLaw_eq (Q := fun m ↦ D.weightedUnitLaw M m f) hf
      (fun m hm ↦ hD.coeff_zero_weightedUnitLaw hf hm) (by rw [h, hD.coe_twistedEval hf]) hm
  refine sub_eq_zero.1 (AddMonoidAlgebra.ext (Finsupp.ext fun r ↦ ?_))
  obtain ⟨p, hp, y, hy⟩ := exists_mem_eq_add_X_pow_smul
    (MonoidHom.eqLocusM (D'.twistedEval (S := S)) D.twistedEval) (fun g z a ha ↦
      Polynomial.coe_injective _ <| by
        rw [hD'.coe_twistedEval_one_sub_single g z ha, hD.coe_twistedEval_one_sub_single g z ha]
        simp only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]) hf (r + 1)
  have h := dvd_sub (X_pow_dvd_twistedEval_sub D' hy) (X_pow_dvd_twistedEval_sub D hy)
  rw [MonoidHom.mem_eqLocusM.1 hp, sub_sub_sub_cancel_right] at h
  exact X_pow_dvd_iff.1 h r r.lt_succ_self

/-! ### Evaluation at `U = 1` -/

/-- The unit law evaluated at `U = 1` is natural in the coefficient algebra. -/
theorem map_eval_one_weightedUnitLaw {S' : Type*} [CommRing S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1) (hm : m ∈ M) :
    φ ((D.weightedUnitLaw M m f).eval 1) = (D.weightedUnitLaw M m
      (MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom (φ : S →+* S')) f)).eval 1 := by
  rw [← hD.map_weightedUnitLaw φ hf hm, eval_map, eval₂_at_one]
  rfl

/-- The evaluated unit law preserves congruences modulo a scalar. -/
private theorem dvd_eval_one_sub (hf : evalCoeff 0 f = 1) (hf' : evalCoeff 0 f' = 1) (hm : m ∈ M)
    {c : S} {y : MonoidAlgebra S[X] G} (h : f = f' + C c • y) :
    c ∣ (D.weightedUnitLaw M m f).eval 1 - (D.weightedUnitLaw M m f').eval 1 := by
  let π : S →ₐ[R] S ⧸ Ideal.span {c} := Ideal.Quotient.mkₐ R (Ideal.span {c})
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  refine (hD.map_eval_one_weightedUnitLaw π hf hm).trans
    (Eq.trans ?_ (hD.map_eval_one_weightedUnitLaw π hf' hm).symm)
  have hc : Polynomial.mapRingHom (π : S →+* S ⧸ Ideal.span {c}) (C c) = 0 := by
    rw [coe_mapRingHom, map_C, C_eq_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self c)
  rw [h, map_add, MonoidAlgebra.mapRingHom_smul, hc, zero_smul, add_zero]

omit hD in
/-- The pairs of elements of `U S[U][G]` which agree at `U = 1`. -/
private def agreeingPairs :
    NonUnitalSubalgebra S[X] (MonoidAlgebra S[X] G × MonoidAlgebra S[X] G) where
  carrier := {q | evalCoeff 0 q.1 = 0 ∧ evalCoeff 0 q.2 = 0 ∧ evalCoeff 1 q.1 = evalCoeff 1 q.2}
  zero_mem' := by simp
  add_mem' h h' := by
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, map_add] at h h' ⊢
    simp [h, h']
  mul_mem' h h' := by
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul, _root_.map_mul] at h h' ⊢
    simp [h, h']
  smul_mem' a q h := by
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd,
      MonoidAlgebra.mapRingHom_smul] at h ⊢
    simp [h]

/-- The pairs of elements of `1 + U S[U][G]` with the same evaluated unit law. -/
private def equalValuePairs (hm : m ∈ M) :
    Submonoid (MonoidAlgebra S[X] G × MonoidAlgebra S[X] G) where
  carrier := {q | evalCoeff 0 q.1 = 1 ∧ evalCoeff 0 q.2 = 1 ∧
    (D.weightedUnitLaw M m q.1).eval 1 = (D.weightedUnitLaw M m q.2).eval 1}
  one_mem' := by simp
  mul_mem' := by
    rintro q q' ⟨h₁, h₂, h₃⟩ ⟨h₁', h₂', h₃'⟩
    refine ⟨by rw [Prod.fst_mul, _root_.map_mul, h₁, h₁', one_mul],
      by rw [Prod.snd_mul, _root_.map_mul, h₂, h₂', one_mul], ?_⟩
    rw [Prod.fst_mul, Prod.snd_mul, hD.weightedUnitLaw_mul h₁ h₁' hm,
      hD.weightedUnitLaw_mul h₂ h₂' hm, eval_mul, eval_mul, h₃, h₃']

/-- The pair `(1 - z Uᵃ⁺¹ g, 1 - z U g)` has the same evaluated unit laws. -/
private theorem one_sub_single_mem_equalValuePairs (hm : m ∈ M) (g : G) (z : S) (a : ℕ) :
    ((1 - MonoidAlgebra.single g (C z * X ^ (a + 1)), 1 - MonoidAlgebra.single g (C z * X ^ 1)) :
      MonoidAlgebra S[X] G × MonoidAlgebra S[X] G) ∈ hD.equalValuePairs hm := by
  refine ⟨by simp, by simp, ?_⟩
  rw [hD.weightedUnitLaw_one_sub_single hm g _ a.succ_pos,
    hD.weightedUnitLaw_one_sub_single hm g _ Nat.one_pos]
  simp

omit hD in
/-- The pair of `U y` and `U y₀`, where `y₀` is the value of `y` at `U = 1`. -/
private abbrev collapsePair (y : MonoidAlgebra S[X] G) :
    MonoidAlgebra S[X] G × MonoidAlgebra S[X] G :=
  ((X : S[X]) • y, (X : S[X]) • constCoeff (evalCoeff 1 y))

omit hD in
private theorem collapsePair_add (y y' : MonoidAlgebra S[X] G) :
    collapsePair (y + y') = collapsePair y + collapsePair y' := by
  simp only [collapsePair, map_add, smul_add]
  rfl

omit hD in
private theorem collapsePair_mem (y : MonoidAlgebra S[X] G) :
    collapsePair y ∈ agreeingPairs (S := S) (G := G) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [MonoidAlgebra.mapRingHom_smul, evalCoeff_constCoeff] <;> simp

/-- An element `1 + e ^ (k + 1) U y` can be changed, up to terms of order `e ^ (k + 2)` and without
changing the evaluated unit law or the value at `U = 1`, to `1 + e ^ (k + 1) U y₀`, where `y₀` is
the value of `y` at `U = 1`. -/
private theorem exists_mem_equalValuePairs (hm : m ∈ M) (e : S) (k : ℕ)
    (y : MonoidAlgebra S[X] G) :
    ∃ q ∈ agreeingPairs (S := S) (G := G), 1 + (C e * C e ^ k) • collapsePair y +
      (C e * (C e * C e ^ k)) • q ∈ hD.equalValuePairs hm := by
  induction y using MonoidAlgebra.induction_linear with
  | zero =>
    refine ⟨0, agreeingPairs.zero_mem, ?_⟩
    have : collapsePair (0 : MonoidAlgebra S[X] G) = 0 := by simp [collapsePair]
    rw [this, smul_zero, smul_zero, add_zero, add_zero]
    exact Submonoid.one_mem _
  | add y y' hy hy' =>
    rw [collapsePair_add]
    exact exists_one_add_smul_add_mem _ _ (collapsePair_mem _) (collapsePair_mem _) hy hy'
  | single g p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [MonoidAlgebra.single_add, collapsePair_add]
      exact exists_one_add_smul_add_mem _ _ (collapsePair_mem _) (collapsePair_mem _) hp hq
    | monomial a c =>
      refine ⟨0, agreeingPairs.zero_mem, ?_⟩
      convert hD.one_sub_single_mem_equalValuePairs hm g (-(e * e ^ k * c)) a using 1
      have h (n : ℕ) : 1 + (C e * C e ^ k) • (X : S[X]) • MonoidAlgebra.single g (C c * X ^ n) =
          1 - MonoidAlgebra.single g (C (-(e * e ^ k * c)) * X ^ (n + 1)) := by
        rw [sub_eq_add_neg, ← MonoidAlgebra.single_neg, MonoidAlgebra.smul_single,
          MonoidAlgebra.smul_single, smul_eq_mul, smul_eq_mul]
        congr 2
        simp only [C_neg, C_mul, C_pow]
        ring
      have h₁ : constCoeff (evalCoeff 1 (MonoidAlgebra.single g (monomial a c))) =
          MonoidAlgebra.single g (C c * X ^ 0) := by
        simp
      rw [smul_zero, add_zero, collapsePair, h₁, ← C_mul_X_pow_eq_monomial]
      exact Prod.ext (h a) (h 0)

/-- If `f` and `f'` agree at `U = 1` and are congruent to each other modulo `e ^ (k + 1)` and to
`1` modulo `e`, then their evaluated unit laws agree modulo every power of `e`. -/
private theorem pow_dvd_eval_one_sub (hm : m ∈ M) (e : S) (K j k : ℕ) (hjk : K ≤ k + 1 + j)
    {w y : MonoidAlgebra S[X] G} (hf' : evalCoeff 0 f' = 1) (hw : f' = 1 + C e • w)
    (hy : evalCoeff 1 y = 0) (h : f = f' + (C e * C e ^ k) • (X : S[X]) • y) :
    e ^ K ∣ (D.weightedUnitLaw M m f).eval 1 - (D.weightedUnitLaw M m f').eval 1 := by
  have hf : evalCoeff 0 f = 1 := by
    rw [h, map_add, hf', MonoidAlgebra.mapRingHom_smul, MonoidAlgebra.mapRingHom_smul]
    simp
  induction j generalizing k f f' w y with
  | zero =>
    refine (pow_dvd_pow e (by simpa using hjk)).trans
      (hD.dvd_eval_one_sub hf hf' hm (y := (X : S[X]) • y) ?_)
    rw [h, pow_succ', C_mul, C_pow]
  | succ j ih =>
    obtain ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, hA₀, hB₀, hAB⟩ := hD.exists_mem_equalValuePairs hm e k y
    simp only [collapsePair, hy, _root_.map_zero, smul_zero, Prod.fst_add, Prod.snd_add,
      Prod.fst_one, Prod.snd_one, Prod.smul_fst, Prod.smul_snd, add_zero] at hu hv huv hA₀ hB₀ hAB
    set A := 1 + (C e * C e ^ k) • (X : S[X]) • y + (C e * (C e * C e ^ k)) • u with hA
    set B := 1 + (C e * (C e * C e ^ k)) • v
    have hff' : evalCoeff 1 f = evalCoeff 1 f' := by
      rw [h, map_add, MonoidAlgebra.mapRingHom_smul, MonoidAlgebra.mapRingHom_smul, hy,
        smul_zero, smul_zero, add_zero]
    -- `f B` and `f' A` agree at `U = 1` and modulo `e ^ (k + 2)`.
    set z := f * v - w * (X : S[X]) • y - f' * u with hzdef
    have hz : f * B = f' * A + (C e * (C e * C e ^ k)) • z := mul_eq_mul_add_smul hw h u v
    obtain ⟨y', hy'₁, hy'⟩ := exists_eq_X_smul_of_evalCoeff_eq_zero (z := z)
      (by
        simp only [hzdef, map_sub, _root_.map_mul, hu, hv, MonoidAlgebra.mapRingHom_smul]
        simp)
      (by simp only [hzdef, map_sub, _root_.map_mul, MonoidAlgebra.mapRingHom_smul, hy,
        smul_zero, mul_zero, sub_zero, hff', huv, sub_self])
    -- `A` is congruent to `1` modulo `e`, so its evaluated unit law is prime to `e`.
    let a := (C e ^ k) • (X : S[X]) • y + (C e * C e ^ k) • u
    have hAa : A = 1 + C e • a := by
      simp only [hA, a]
      module
    have hf'A : f' * A = 1 + C e • (w + a + C e • (w * a)) := by
      rw [hAa, hw, mul_add, mul_one, add_mul, one_mul, smul_mul_smul_comm]
      module
    have hdvd := ih (k + 1) (by omega) (by rw [_root_.map_mul, hf', hA₀, one_mul]) hf'A hy'₁
      (hz.trans (by rw [hy', pow_succ'])) (by rw [_root_.map_mul, hf, hB₀, one_mul])
    rw [hD.weightedUnitLaw_mul hf hB₀ hm, hD.weightedUnitLaw_mul hf' hA₀ hm, eval_mul, eval_mul,
      ← hAB, ← sub_mul] at hdvd
    obtain ⟨t, ht⟩ := hD.dvd_eval_one_sub hA₀ (_root_.map_one _) hm hAa
    rw [hD.weightedUnitLaw_one hm, eval_one] at ht
    have hcop : IsCoprime e ((D.weightedUnitLaw M m A).eval 1) :=
      ⟨-t, 1, by linear_combination ht⟩
    exact hcop.pow_left.dvd_of_dvd_mul_right hdvd

/-- The weighted unit law evaluated at `U = 1` depends only on the value of its argument at
`U = 1`: it descends along `S[U][G] → S[G]`. -/
theorem eval_one_weightedUnitLaw_eq (hm : m ∈ M)
    (hf : MonoidAlgebra.mapRingHom G (evalRingHom 0) f = 1)
    (hf' : MonoidAlgebra.mapRingHom G (evalRingHom 0) f' = 1)
    (h : MonoidAlgebra.mapRingHom G (evalRingHom 1) f =
      MonoidAlgebra.mapRingHom G (evalRingHom 1) f') :
    (D.weightedUnitLaw M m f).eval 1 = (D.weightedUnitLaw M m f').eval 1 := by
  -- Join `f` and `f'` to `1` by lines with parameter `ε`. The values on the two lines agree
  -- modulo every power of `ε`, hence agree, and `ε = 1` recovers `f` and `f'`.
  let φ : S[X] →ₐ[R] S := (aeval (1 : S)).restrictScalars R
  have hφ : (φ : S[X] →+* S) = evalRingHom 1 := by
    ext <;> simp [φ]
  have hL {f : MonoidAlgebra S[X] G} (hf : evalCoeff 0 f = 1) :
      φ ((D.weightedUnitLaw M m (scaleToOne f)).eval 1) = (D.weightedUnitLaw M m f).eval 1 := by
    rw [hD.map_eval_one_weightedUnitLaw φ (evalCoeff_zero_scaleToOne hf) hm, hφ,
      mapRingHom_scaleToOne]
  obtain ⟨y, hy, hff'⟩ := exists_scaleToOne_eq (hf.trans hf'.symm) h
  have key : (D.weightedUnitLaw M m (scaleToOne f)).eval 1 =
      (D.weightedUnitLaw M m (scaleToOne f')).eval 1 := by
    refine sub_eq_zero.1 (AddMonoidAlgebra.ext (Finsupp.ext fun K ↦ ?_))
    exact X_pow_dvd_iff.1 (hD.pow_dvd_eval_one_sub hm (X : S[X]) (K + 1) K 0 (by omega)
      (evalCoeff_zero_scaleToOne hf') rfl hy (by rw [hff', pow_zero, mul_one])) K K.lt_succ_self
  rw [← hL hf, ← hL hf', key]

end HasWeightFactors

end Twist

/-! ### The evaluated law -/

section EvaluatedLaw

variable {D : Determinant R[T;T⁻¹] (MonoidAlgebra R[T;T⁻¹] (G × Multiplicative ℤ)) d}
  {M : Finset ℤ} {P : ℤ → G → R[X]} {m : ℤ}

/-- The line `1 + U (x - 1)` in `S[U][G]` from `1` to `x ∈ S[G]`. -/
private def lineFromOne {S : Type*} [CommRing S] (x : MonoidAlgebra S G) : MonoidAlgebra S[X] G :=
  1 + (X : S[X]) • (constCoeff x - 1)

private theorem evalCoeff_lineFromOne {S : Type*} [CommRing S] (s : S) (x : MonoidAlgebra S G) :
    evalCoeff s (lineFromOne x) = 1 + s • (x - 1) := by
  rw [lineFromOne, map_add, MonoidAlgebra.mapRingHom_smul, map_sub, evalCoeff_constCoeff,
    _root_.map_one]
  simp

private theorem mapRingHom_lineFromOne {S S' : Type*} [CommRing S] [CommRing S'] (φ : S →+* S')
    (x : MonoidAlgebra S G) :
    MonoidAlgebra.mapRingHom G (Polynomial.mapRingHom φ) (lineFromOne x) =
      lineFromOne (MonoidAlgebra.mapRingHom G φ x) := by
  have h : (Polynomial.mapRingHom φ).comp C = C.comp φ := by
    ext
    simp
  rw [lineFromOne, lineFromOne, map_add, MonoidAlgebra.mapRingHom_smul, map_sub, _root_.map_one,
    ← RingHom.comp_apply, ← MonoidAlgebra.mapRingHom_comp, h, MonoidAlgebra.mapRingHom_comp,
    RingHom.comp_apply]
  simp

private theorem commute_ofId_mapAlgHom (S : Type*) [CommRing S] [Algebra R S] (s : S)
    (a : MonoidAlgebra R G) : Commute (Algebra.ofId S (MonoidAlgebra S G) s)
      (MonoidAlgebra.mapAlgHom G (Algebra.ofId R S) a) :=
  Algebra.commutes _ _

/-- The canonical map `S ⊗ R[G] → S[G]`. -/
private def tensorToMonoidAlgebra (S : Type*) [CommRing S] [Algebra R S] :
    S ⊗[R] MonoidAlgebra R G →ₐ[S] MonoidAlgebra S G :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (MonoidAlgebra.mapAlgHom G (Algebra.ofId R S))
    (commute_ofId_mapAlgHom S)

private theorem tensorToMonoidAlgebra_tmul_single {S : Type*} [CommRing S] [Algebra R S] (s : S)
    (g : G) (r : R) :
    tensorToMonoidAlgebra S (s ⊗ₜ[R] MonoidAlgebra.single g r) =
      MonoidAlgebra.single g (s * algebraMap R S r) := by
  rw [tensorToMonoidAlgebra, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
    ← Algebra.smul_def]
  simp [Algebra.ofId_apply]

private theorem tensorToMonoidAlgebra_rTensor {S S' : Type*} [CommRing S] [Algebra R S]
    [CommRing S'] [Algebra R S'] (φ : S →ₐ[R] S') (x : S ⊗[R] MonoidAlgebra R G) :
    tensorToMonoidAlgebra S' (φ.toLinearMap.rTensor _ x) =
      MonoidAlgebra.mapRingHom G (φ : S →+* S') (tensorToMonoidAlgebra S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [tmul_add, map_add, ha, hb]
    | single g r => simp [tensorToMonoidAlgebra_tmul_single]

private theorem tensorToMonoidAlgebra_sumTmul {S : Type*} [CommRing S] [Algebra R S]
    (x : MonoidAlgebra S G) :
    tensorToMonoidAlgebra S (MonoidAlgebra.sumTmul R (MonoidAlgebra.of R G) (RingHom.id S) x) =
      x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g s => simp [tensorToMonoidAlgebra_tmul_single]

variable (D M m) in
/-- The weighted unit law at `1 + U (x - 1)`, evaluated at `U = 1`. -/
private def lineValue {S : Type*} [CommRing S] [Algebra R S] (x : MonoidAlgebra S G) : S :=
  (D.weightedUnitLaw M m (lineFromOne x)).eval 1

/-- The line `1 + U (x - 1)` from `1` to `x` takes the value `1` at `U = 0`, so the weighted unit
law applies to it. -/
theorem mapRingHom_evalRingHom_zero_one_add_X_smul {S : Type*} [CommRing S]
    (x : MonoidAlgebra S G) :
    MonoidAlgebra.mapRingHom G (evalRingHom 0)
      (1 + (X : S[X]) • (MonoidAlgebra.mapRingHom G C x - 1)) = 1 :=
  (evalCoeff_lineFromOne 0 x).trans (by rw [zero_smul, add_zero])

namespace HasWeightFactors

section

variable (hD : D.HasWeightFactors M P) (hm : m ∈ M) {S : Type*} [CommRing S] [Algebra R S]
include hD hm

private theorem map_lineValue {S' : Type*} [CommRing S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (x : MonoidAlgebra S G) :
    φ (lineValue D M m x) = lineValue D M m (MonoidAlgebra.mapRingHom G (φ : S →+* S') x) := by
  rw [lineValue, lineValue, hD.map_eval_one_weightedUnitLaw φ
    (by rw [evalCoeff_lineFromOne, zero_smul, add_zero]) hm, mapRingHom_lineFromOne]

private theorem lineValue_eq {x : MonoidAlgebra S G} {f : MonoidAlgebra S[X] G}
    (hf : evalCoeff 0 f = 1) (hx : evalCoeff 1 f = x) :
    lineValue D M m x = (D.weightedUnitLaw M m f).eval 1 :=
  hD.eval_one_weightedUnitLaw_eq hm (by rw [evalCoeff_lineFromOne, zero_smul, add_zero]) hf
    (by rw [evalCoeff_lineFromOne, one_smul, add_sub_cancel, hx])

private theorem lineValue_one : lineValue D M m (1 : MonoidAlgebra S G) = 1 := by
  rw [hD.lineValue_eq hm (_root_.map_one _) (_root_.map_one _), hD.weightedUnitLaw_one hm,
    eval_one]

private theorem lineValue_mul (x y : MonoidAlgebra S G) :
    lineValue D M m (x * y) = lineValue D M m x * lineValue D M m y := by
  have h₀ (x : MonoidAlgebra S G) : evalCoeff 0 (lineFromOne x) = 1 := by
    rw [evalCoeff_lineFromOne, zero_smul, add_zero]
  have h₁ (x : MonoidAlgebra S G) : evalCoeff 1 (lineFromOne x) = x := by
    rw [evalCoeff_lineFromOne, one_smul, add_sub_cancel]
  rw [hD.lineValue_eq hm (f := lineFromOne x * lineFromOne y)
    (by rw [_root_.map_mul, h₀, h₀, one_mul]) (by rw [_root_.map_mul, h₁, h₁]),
    hD.weightedUnitLaw_mul (h₀ x) (h₀ y) hm, eval_mul]
  rfl

private theorem lineValue_one_sub_single (g : G) (s : S) :
    lineValue D M m (1 - MonoidAlgebra.single g s) = aeval s (P m g) := by
  rw [hD.lineValue_eq hm (f := 1 - MonoidAlgebra.single g (C s * X ^ 1)) (by simp) (by simp),
    hD.weightedUnitLaw_one_sub_single hm g s Nat.one_pos, eval_comp, eval_map_algebraMap]
  simp

end

variable (hD : D.HasWeightFactors M P) (hm : m ∈ M)

/-- The **evaluated law** of weight `m`: the polynomial law `R[G] → R` sending `x ∈ S[G]` to the
value at `U = 1` of the weighted unit law `D₀^{(m)}(1 + U (x - 1)) ∈ S[U]`. -/
def factorLaw : MonoidAlgebra R G →ₚₗ[R] R where
  toFun' S _ _ x :=
    letI : CommRing S := (algebraMap R S).commSemiringToCommRing
    lineValue D M m (tensorToMonoidAlgebra S x) ⊗ₜ 1
  isCompat' {S} _ _ {S'} _ _ φ := by
    let : CommRing S := (algebraMap R S).commSemiringToCommRing
    let : CommRing S' := (algebraMap R S').commSemiringToCommRing
    ext x
    rw [Function.comp_apply, Function.comp_apply, LinearMap.rTensor_tmul,
      tensorToMonoidAlgebra_rTensor, ← hD.map_lineValue hm φ]
    rfl

private theorem factorLaw_toFun' (S : Type u) [i : CommRing S] [Algebra R S]
    (x : S ⊗[R] MonoidAlgebra R G) :
    (hD.factorLaw hm).toFun' S x = lineValue D M m (tensorToMonoidAlgebra S x) ⊗ₜ 1 := by
  -- The law is defined through the ring structure on `S` induced by `R → S`; the identity is an
  -- algebra map between the two ring structures.
  let j : CommRing S := (algebraMap R S).commSemiringToCommRing
  have h := @map_lineValue _ _ _ _ _ _ _ _ _ hD hm S j _ S i _ (AlgHom.id R S)
    (@tensorToMonoidAlgebra _ _ _ _ S j _ x)
  have h' := @tensorToMonoidAlgebra_rTensor _ _ G _ S S j _ i _ (AlgHom.id R S) x
  rw [AlgHom.toLinearMap_id, LinearMap.rTensor_id, LinearMap.id_apply] at h'
  rw [h', ← h]
  rfl

/-- The evaluated law at `∑ s_g ⊗ g` is the value at `U = 1` of the weighted unit law at
`1 + U (x - 1)`, where `x = ∑ s_g g ∈ S[G]`. -/
theorem factorLaw_toFun'_sumTmul (S : Type u) [CommRing S] [Algebra R S]
    (x : MonoidAlgebra S G) :
    (hD.factorLaw hm).toFun' S
        (MonoidAlgebra.sumTmul R (MonoidAlgebra.of R G) (RingHom.id S) x) =
      (D.weightedUnitLaw M m
        (1 + (X : S[X]) • (MonoidAlgebra.mapRingHom G C x - 1))).eval 1 ⊗ₜ 1 := by
  rw [factorLaw_toFun', tensorToMonoidAlgebra_sumTmul]
  rfl

/-- The evaluated law is multiplicative. -/
theorem isMultiplicative_factorLaw : (hD.factorLaw hm).IsMultiplicative where
  toFun'_one S _ _ := by
    let : CommRing S := (algebraMap R S).commSemiringToCommRing
    exact (hD.factorLaw_toFun' hm S 1).trans (by
      rw [_root_.map_one, hD.lineValue_one hm, Algebra.TensorProduct.one_def])
  toFun'_mul {S} _ _ x y := by
    let : CommRing S := (algebraMap R S).commSemiringToCommRing
    refine (hD.factorLaw_toFun' hm S (x * y)).trans ?_
    rw [_root_.map_mul, hD.lineValue_mul hm, ← one_mul (1 : R),
      ← Algebra.TensorProduct.tmul_mul_tmul]
    exact congrArg₂ _ (hD.factorLaw_toFun' hm S x).symm (hD.factorLaw_toFun' hm S y).symm

/-- The evaluated law of weight `m` at `1 - s g` is `P_{m,g}(s)`. -/
theorem factorLaw_toFun'_one_sub_tmul_single (S : Type u) [CommRing S] [Algebra R S] (s : S)
    (g : G) :
    (hD.factorLaw hm).toFun' S (1 - s ⊗ₜ MonoidAlgebra.single g 1) = aeval s (P m g) ⊗ₜ 1 := by
  rw [factorLaw_toFun', map_sub, _root_.map_one, tensorToMonoidAlgebra_tmul_single,
    _root_.map_one, mul_one, hD.lineValue_one_sub_single hm]

end HasWeightFactors

end EvaluatedLaw

end TauCeti.Determinant
