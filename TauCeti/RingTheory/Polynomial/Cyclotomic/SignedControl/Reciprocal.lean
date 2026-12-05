/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Maps
public import TauCeti.RingTheory.Polynomial.Cyclotomic.SignedControl.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.RingTheory.Polynomial.Cyclotomic.Reflect

/-!
# Signed control polynomials in reciprocal coordinates

Inverting a tower generator preserves each signed control ideal integrally. The plus control
polynomial is reciprocal, while the minus polynomial is anti-reciprocal because it contains
the factor `X - 1`. Evaluating at a unit and its inverse therefore changes either control
element by an explicit unit. No inversion of the residue characteristic is needed.

This gives the ideal and annihilator comparisons needed when duality replaces the action of
a generator by that of its inverse. In particular, the quotient by an involuted signed
control element is the same quotient as that by the original element, even over ramified
coefficient rings.

The signed factors follow A. Agboola and B. Howard, *Anticyclotomic Iwasawa theory of CM
elliptic curves II*, Math. Res. Lett. 12 (2005), §5, pp.618–619. The proofs use cyclotomic
palindromicity (`Polynomial.reflect_cyclotomic`) and polynomial reversal.
-/

public section

namespace Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}

/-- The plus signed control polynomial is reciprocal. The condition `p ≠ 1` ensures that
none of its cyclotomic factors is `X - 1`. -/
@[simp]
theorem reverse_signedControlPlus (hp : p ≠ 1) (n : ℕ) :
    (signedControlPlus R p n).reverse = signedControlPlus R p n := by
  classical
  nontriviality R
  rw [reverse, natDegree_signedControlPlus, signedControlPlus_eq_prod,
    reflect_prod _ _ _ (fun _ _ ↦ natDegree_cyclotomic_le)]
  apply Finset.prod_congr rfl
  intro k hk
  exact reflect_cyclotomic (fun h ↦ hp ((pow_eq_one_iff_left
    (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1; omega)).mp h))

/-- The minus signed control polynomial is anti-reciprocal, including at level zero. -/
@[simp]
theorem reverse_signedControlMinus (hp : p ≠ 1) (n : ℕ) :
    (signedControlMinus R p n).reverse = -signedControlMinus R p n := by
  classical
  nontriviality R
  have hprod : (∏ k ∈ (Finset.Icc 1 n).filter Odd, cyclotomic (p ^ k) R).reverse =
      ∏ k ∈ (Finset.Icc 1 n).filter Odd, cyclotomic (p ^ k) R := by
    rw [reverse, natDegree_prod_of_monic _ _ (fun _ _ ↦ cyclotomic.monic _ R)]
    simp only [natDegree_cyclotomic]
    rw [reflect_prod _ _ _ (fun _ _ ↦ natDegree_cyclotomic_le)]
    apply Finset.prod_congr rfl
    intro k hk
    exact reflect_cyclotomic (fun h ↦ hp ((pow_eq_one_iff_left
      (by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1; omega)).mp h))
  have hmonic : (∏ k ∈ (Finset.Icc 1 n).filter Odd, cyclotomic (p ^ k) R).Monic :=
    monic_prod_of_monic _ _ (fun _ _ ↦ cyclotomic.monic _ R)
  have hlc : (X - 1 : R[X]).leadingCoeff = 1 := by
    simpa only [C_1] using (monic_X_sub_C (1 : R)).leadingCoeff
  have hX : (X - 1 : R[X]).reverse = 1 - X := by
    simpa only [pow_one] using reverse_X_sub_one_pow (R := R) 1
  rw [signedControlMinus_eq_X_sub_one_mul, reverse_mul (by
    rw [hlc, hmonic.leadingCoeff, one_mul]; exact one_ne_zero), hprod, hX]
  ring

/-- Inverting the evaluation point multiplies the plus control element by the inverse point
to the degree of the polynomial. -/
theorem eval₂_signedControlPlus_inv (hp : p ≠ 1) (f : R →+* S) (γ : Sˣ) (n : ℕ) :
    (signedControlPlus R p n).eval₂ f (↑γ⁻¹ : S) =
      (↑γ⁻¹ : S) ^ (signedControlPlus R p n).natDegree *
        (signedControlPlus R p n).eval₂ f (γ : S) := by
  simpa only [reverse_signedControlPlus hp, invOf_units, inv_inv, mul_comm] using
    (eval₂_reverse_mul_pow f (↑γ⁻¹ : S) (signedControlPlus R p n)).symm

/-- Inverting the evaluation point multiplies the minus control element by minus the inverse
point to the degree of the polynomial. -/
theorem eval₂_signedControlMinus_inv (hp : p ≠ 1) (f : R →+* S) (γ : Sˣ) (n : ℕ) :
    (signedControlMinus R p n).eval₂ f (↑γ⁻¹ : S) =
      -((↑γ⁻¹ : S) ^ (signedControlMinus R p n).natDegree) *
        (signedControlMinus R p n).eval₂ f (γ : S) := by
  simpa only [reverse_signedControlMinus hp, eval₂_neg, invOf_units, inv_inv, neg_mul, mul_neg,
    mul_comm] using
    (eval₂_reverse_mul_pow f (↑γ⁻¹ : S) (signedControlMinus R p n)).symm

/-- The plus signed control ideal is unchanged by inversion of the generator, integrally. -/
@[simp]
theorem span_eval₂_signedControlPlus_inv (hp : p ≠ 1) (f : R →+* S) (γ : Sˣ) (n : ℕ) :
    Ideal.span {(signedControlPlus R p n).eval₂ f (↑γ⁻¹ : S)} =
      Ideal.span {(signedControlPlus R p n).eval₂ f (γ : S)} := by
  rw [eval₂_signedControlPlus_inv hp]
  exact Ideal.span_singleton_mul_left_unit ((γ⁻¹).isUnit.pow _) _

/-- The minus signed control ideal is unchanged by inversion of the generator, integrally. -/
@[simp]
theorem span_eval₂_signedControlMinus_inv (hp : p ≠ 1) (f : R →+* S) (γ : Sˣ) (n : ℕ) :
    Ideal.span {(signedControlMinus R p n).eval₂ f (↑γ⁻¹ : S)} =
      Ideal.span {(signedControlMinus R p n).eval₂ f (γ : S)} := by
  rw [eval₂_signedControlMinus_inv hp]
  exact Ideal.span_singleton_mul_left_unit ((γ⁻¹).isUnit.pow _).neg _

/-- A ring map which inverts the generator preserves the plus control ideal. This applies
in particular to the contragredient involution of an Iwasawa algebra. -/
theorem map_span_eval_signedControlPlus (hp : p ≠ 1) (γ : Rˣ) (σ : R →+* R)
    (hγ : σ (γ : R) = ↑γ⁻¹) (n : ℕ) :
    (Ideal.span {(signedControlPlus R p n).eval (γ : R)}).map σ =
      Ideal.span {(signedControlPlus R p n).eval (γ : R)} := by
  rw [Ideal.map_span, Set.image_singleton, ← eval₂_at_apply, hγ, eval₂_eq_eval_map,
    map_signedControlPlus]
  simpa only [eval₂_id] using span_eval₂_signedControlPlus_inv hp (RingHom.id R) γ n

/-- A ring map which inverts the generator preserves the minus control ideal, including its
factor for the trivial character. -/
theorem map_span_eval_signedControlMinus (hp : p ≠ 1) (γ : Rˣ) (σ : R →+* R)
    (hγ : σ (γ : R) = ↑γ⁻¹) (n : ℕ) :
    (Ideal.span {(signedControlMinus R p n).eval (γ : R)}).map σ =
      Ideal.span {(signedControlMinus R p n).eval (γ : R)} := by
  rw [Ideal.map_span, Set.image_singleton, ← eval₂_at_apply, hγ, eval₂_eq_eval_map,
    map_signedControlMinus]
  simpa only [eval₂_id] using span_eval₂_signedControlMinus_inv hp (RingHom.id R) γ n

end Polynomial
