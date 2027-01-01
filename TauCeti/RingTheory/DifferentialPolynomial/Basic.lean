/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# Differential polynomials

The algebra `TauCeti.DifferentialPolynomial k ι` of differential polynomials in indeterminates
`yⱼ`, `j : ι`, with constant coefficients in `k`, is the polynomial algebra on their formal
derivatives `yⱼ⁽ⁿ⁾ = X (j, n)`. Its translation `∂` is the derivation with `∂ yⱼ⁽ⁿ⁾ = yⱼ⁽ⁿ⁺¹⁾`. It
is the free commutative differential `k`-algebra on `ι`: for a commutative `k`-algebra `B` with a
derivation `D`, every family `y : ι → B` extends to exactly one algebra homomorphism
`TauCeti.DifferentialPolynomial.lift D y` that carries `∂` to `D` and `yⱼ` to `y j`. The value of
`P` under it is the result of substituting the functions `y j` and their derivatives in `P`.

There is no independent variable, in contrast to `TauCeti.PolynomialJet`, whose total derivatives
also differentiate the base coordinates.

## Main definitions

* `TauCeti.DifferentialPolynomial k ι`: the differential polynomials.
* `TauCeti.DifferentialPolynomial.deriv`: the translation `∂`.
* `TauCeti.DifferentialPolynomial.lift D y`: substitution of a family `y` of elements of a
  differential algebra.

## Main results

* `TauCeti.DifferentialPolynomial.lift_deriv`, `TauCeti.DifferentialPolynomial.eq_lift`: the
  universal property.
* `TauCeti.DifferentialPolynomial.adjoin_range_iterate_deriv_X_zero`: the indeterminates generate
  the differential polynomials as a differential algebra.
* `TauCeti.DifferentialPolynomial.induction_on_deriv`: induction on differential polynomials.
* `TauCeti.DifferentialPolynomial.derivation_ext_of_deriv`: derivations with the same rule for
  `E (∂ b)` are determined by their values at the indeterminates.
* `TauCeti.DifferentialPolynomial.map_lift`: substitution is natural in the differential algebra.
* `TauCeti.DifferentialPolynomial.lift_injective_of_forall_eq_X`: a criterion for injectivity of
  substitution.
* `TauCeti.DifferentialPolynomial.lift_bijective_of_forall_eq_succ_nsmul_X`: if the factorials are
  units, a polynomial algebra with a derivation for which the indeterminates are divided derivatives
  is freely generated as a differential algebra.
* `TauCeti.DifferentialPolynomial.lift_sq_sub_deriv_injective`: the Miura substitution
  `yⱼ ↦ yⱼ² - yⱼ'` is injective.
* `TauCeti.DifferentialPolynomial.lift_injective_iff`: substitution is injective exactly when the
  family is differentially algebraically independent.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial

/-- The differential polynomials with coefficients in `k` in the indeterminates `yⱼ`, `j : ι`: the
polynomial algebra on the formal derivatives `yⱼ⁽ⁿ⁾ = X (j, n)`. -/
abbrev DifferentialPolynomial (k ι : Type*) [CommSemiring k] : Type _ :=
  MvPolynomial (ι × ℕ) k

namespace DifferentialPolynomial

variable {k ι : Type*} [CommSemiring k]

variable (k ι) in
/-- The translation `∂` of differential polynomials, the derivation with `∂ yⱼ⁽ⁿ⁾ = yⱼ⁽ⁿ⁺¹⁾`. -/
def deriv : Derivation k (DifferentialPolynomial k ι) (DifferentialPolynomial k ι) :=
  mkDerivation k fun p ↦ X (p.1, p.2 + 1)

@[simp]
theorem deriv_X (p : ι × ℕ) : deriv k ι (X p) = X (p.1, p.2 + 1) :=
  mkDerivation_X _ _ _

@[simp]
theorem iterate_deriv_X (n : ℕ) (p : ι × ℕ) : (deriv k ι)^[n] (X p) = X (p.1, p.2 + n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, deriv_X, add_assoc]

variable (k ι) in
/-- The indeterminates `yⱼ` generate the algebra of differential polynomials as a differential
algebra. -/
theorem adjoin_range_iterate_deriv_X_zero :
    Algebra.adjoin k (Set.range fun p : ι × ℕ ↦ (deriv k ι)^[p.2] (X (p.1, 0))) = ⊤ := by
  simp

/-- **Induction on differential polynomials.** A property that holds for the constants and the
indeterminates `yⱼ` and is stable under sums, products and translation holds for all differential
polynomials. -/
@[elab_as_elim]
theorem induction_on_deriv {motive : DifferentialPolynomial k ι → Prop}
    (P : DifferentialPolynomial k ι) (C : ∀ a, motive (C a)) (X : ∀ j, motive (X (j, 0)))
    (add : ∀ P Q, motive P → motive Q → motive (P + Q))
    (mul : ∀ P Q, motive P → motive Q → motive (P * Q))
    (deriv : ∀ P, motive P → motive (deriv k ι P)) : motive P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact C a
  | add P Q hP hQ => exact add P Q hP hQ
  | mul_X P p hP =>
    refine mul _ _ hP ?_
    obtain ⟨j, n⟩ := p
    induction n with
    | zero => exact X j
    | succ n ih => simpa using deriv _ ih

/-- Two derivations on differential polynomials are equal if they agree on the indeterminates `yⱼ`
and satisfy the same rule `E (∂ b) = T (E b)`. -/
theorem derivation_ext_of_deriv {M : Type*} [AddCommMonoid M] [Module k M]
    [Module (DifferentialPolynomial k ι) M] {E E' : Derivation k (DifferentialPolynomial k ι) M}
    (T : M → M) (hE : ∀ b, E (deriv k ι b) = T (E b)) (hE' : ∀ b, E' (deriv k ι b) = T (E' b))
    (h : ∀ j, E (X (j, 0)) = E' (X (j, 0))) : E = E' := by
  refine derivation_ext fun ⟨j, n⟩ ↦ ?_
  induction n with
  | zero => exact h j
  | succ n ih => rw [← deriv_X (j, n), hE, hE', ih]

/-- A change of the ring of constants commutes with translation. -/
@[simp]
theorem map_deriv {K : Type*} [CommSemiring K] (ψ : k →+* K) (P : DifferentialPolynomial k ι) :
    MvPolynomial.map ψ (deriv k ι P) = deriv K ι (MvPolynomial.map ψ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P p hP => simp [hP]

variable {B : Type*} [CommSemiring B] [Algebra k B] (D : Derivation k B B) (y : ι → B)

/-- Substitution of a family `y` of elements of a differential algebra in differential
polynomials: the homomorphism with `yⱼ⁽ⁿ⁾ ↦ D^[n] (y j)`. -/
def lift : DifferentialPolynomial k ι →ₐ[k] B :=
  aeval fun p ↦ D^[p.2] (y p.1)

@[simp]
theorem lift_X (p : ι × ℕ) : lift D y (X p) = D^[p.2] (y p.1) :=
  aeval_X _ _

/-- Substitution carries the translation of differential polynomials to the derivation. -/
@[simp]
theorem lift_deriv (P : DifferentialPolynomial k ι) : lift D y (deriv k ι P) = D (lift D y P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P p hP => simp [hP, Function.iterate_succ_apply']

/-- The image of substitution is the subalgebra generated by the family and its derivatives. -/
theorem range_lift :
    (lift D y).range = Algebra.adjoin k (Set.range fun p : ι × ℕ ↦ D^[p.2] (y p.1)) :=
  (Algebra.adjoin_range_eq_range_aeval k _).symm

variable {D y}

/-- **Uniqueness of substitution.** A homomorphism of differential algebras out of the differential
polynomials is determined by the images of the indeterminates. -/
theorem eq_lift {φ : DifferentialPolynomial k ι →ₐ[k] B} (hφ : ∀ P, φ (deriv k ι P) = D (φ P))
    (hy : ∀ j, φ (X (j, 0)) = y j) : φ = lift D y := by
  refine MvPolynomial.algHom_ext fun ⟨j, n⟩ ↦ ?_
  induction n with
  | zero => simp [hy]
  | succ n ih => rw [← deriv_X (j, n), hφ, ih, lift_deriv]

variable (y) in
/-- Substitution is natural in the differential algebra. -/
theorem map_lift {C : Type*} [CommSemiring C] [Algebra k C] {E : Derivation k C C} (φ : B →ₐ[k] C)
    (hφ : ∀ b, φ (D b) = E (φ b)) (P : DifferentialPolynomial k ι) :
    φ (lift D y P) = lift E (fun j ↦ φ (y j)) P :=
  DFunLike.congr_fun (eq_lift (φ := φ.comp (lift D y)) (by simp [hφ]) (by simp)) P

/-- **A criterion for injectivity of substitution.** Suppose that a homomorphism `φ` of differential
algebras from `B` to a polynomial algebra maps `yⱼ` to an indeterminate `X (e (j, 0))`, and that the
derivation of the polynomial algebra maps `X (e (j, n))` to `X (e (j, n + 1))`, for an injective
family of indices `e`. Then the elements `yⱼ` and their derivatives are algebraically
independent. -/
theorem lift_injective_of_forall_eq_X {σ : Type*}
    {δ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)} {e : ι × ℕ → σ}
    (he : Function.Injective e) (hδ : ∀ p, δ (X (e p)) = X (e (p.1, p.2 + 1)))
    (φ : B →ₐ[k] MvPolynomial σ k) (hφ : ∀ b, φ (D b) = δ (φ b))
    (hy : ∀ j, φ (y j) = X (e (j, 0))) : Function.Injective (lift D y) := by
  have hδn (j : ι) (n : ℕ) : δ^[n] (X (e (j, 0))) = X (e (j, n)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hδ]
  have h : rename e = φ.comp (lift D y) := algHom_ext fun p ↦ by
    rw [rename_X, AlgHom.comp_apply, map_lift y φ hφ, lift_X, hy, hδn]
  refine .of_comp (f := φ) ?_
  rw [← AlgHom.coe_comp, ← h]
  exact rename_injective e he

/-- **Divided derivatives are free coordinates.** Suppose that the factorials are units in `k`, and
let `δ` be a derivation of a polynomial algebra that maps `X (e (j, n))` to
`(n + 1) • X (e (j, n + 1))`, for a bijection `e` of the indices, so that the indeterminate
`X (e (j, n))` is the divided derivative `δⁿ (X (e (j, 0))) / n!`. Then the polynomial algebra is
freely generated as a differential algebra by the indeterminates `X (e (j, 0))`: substitution of
this family is bijective. -/
theorem lift_bijective_of_forall_eq_succ_nsmul_X {σ : Type*}
    (hk : ∀ n : ℕ, IsUnit (n.factorial : k))
    {δ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)} (e : ι × ℕ ≃ σ)
    (hδ : ∀ p, δ (X (e p)) = (p.2 + 1) • X (e (p.1, p.2 + 1))) :
    Function.Bijective (lift δ fun j ↦ X (e (j, 0))) := by
  have hδn (j : ι) (n : ℕ) : δ^[n] (X (e (j, 0))) = n.factorial • X (e (j, n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, map_nsmul, hδ, smul_smul, Nat.factorial_succ,
        mul_comm n.factorial]
  -- substitution rescales `yⱼ⁽ⁿ⁾` by the unit `n!` and renames the indeterminates along `e`
  have h : lift δ (fun j ↦ X (e (j, 0))) =
      ((rescaleEquiv fun p : ι × ℕ ↦ (hk p.2).unit).trans (renameEquiv k e) : _ →ₐ[k] _) :=
    algHom_ext fun ⟨j, n⟩ ↦ by
      simp only [lift_X, hδn, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, rescaleEquiv_apply,
        rescale_X, IsUnit.unit_spec, map_mul, renameEquiv_apply, rename_X, nsmul_eq_mul,
        map_natCast]
  rw [h, AlgEquiv.coe_toAlgHom]
  exact AlgEquiv.bijective _

/-- **The Miura substitution is injective.** The elements `yⱼ² - yⱼ'` and their derivatives are
algebraically independent. -/
theorem lift_sq_sub_deriv_injective {k ι : Type*} [CommRing k] :
    Function.Injective (lift (deriv k ι) fun j ↦ X (j, 0) ^ 2 - X (j, 1)) := by
  -- Adjoin solutions `Tⱼ` of the Riccati equations `δ Tⱼ = Tⱼ² - yⱼ`; then `yⱼ ↦ Tⱼ` is a left
  -- inverse with values in this extension.
  let E := MvPolynomial (ι ⊕ ι × ℕ) k
  let δ : Derivation k E E := mkDerivation k <|
    Sum.elim (fun j ↦ X (.inl j) ^ 2 - X (.inr (j, 0))) fun p ↦ X (.inr (p.1, p.2 + 1))
  have hδ (j : ι) : δ (X (.inl j)) = X (.inl j) ^ 2 - X (.inr (j, 0)) := mkDerivation_X _ _ _
  exact lift_injective_of_forall_eq_X Sum.inr_injective (fun p ↦ mkDerivation_X _ _ _)
    (lift δ fun j ↦ X (.inl j)) (lift_deriv δ _) fun j ↦ by simp [hδ]

/-- Substituting the indeterminates themselves changes nothing. -/
@[simp]
theorem lift_X_left : lift (deriv k ι) (fun j ↦ X (j, 0)) = AlgHom.id k _ :=
  (eq_lift (by simp) (by simp)).symm

/-- Substitution of a family is injective exactly when the elements of the family and their
derivatives are algebraically independent. -/
theorem lift_injective_iff {k ι B : Type*} [CommRing k] [CommRing B] [Algebra k B]
    {D : Derivation k B B} {y : ι → B} : Function.Injective (lift D y) ↔
      AlgebraicIndependent k fun p : ι × ℕ ↦ D^[p.2] (y p.1) :=
  algebraicIndependent_iff_injective_aeval.symm

end DifferentialPolynomial

end TauCeti
