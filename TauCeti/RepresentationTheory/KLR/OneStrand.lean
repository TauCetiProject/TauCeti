/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Presentation
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Quiver Hecke algebras on one strand

On one strand there are no crossings, and the finite-colour quiver Hecke algebra is a product
of polynomial rings, one for each colour: `R₁ ≅ I → k[X]`. The idempotent `e(i)` goes to the
indicator of the colour of `i`, and the dot goes to `X` in every factor. The block of a single
colour is the polynomial ring `k[y]`. The identification
`TauCeti.KLR.QuiverHeckeAlgebra.oneStrandEquiv` holds over every commutative ring and for all
parameters.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.
-/

public section

noncomputable section

open Polynomial

namespace TauCeti.KLR

namespace QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k)

private theorem relations_toPiPolynomial :
    Relations (P := P) (fun i : Fin 1 → I => (Pi.single (i 0) 1 : I → k[X]))
      (fun _ _ => X) (fun r => r.elim0) where
  idempotents i j := by
    by_cases h : i 0 = j 0
    · simp [(Equiv.funUnique (Fin 1) I).injective h, ← Pi.single_mul]
    · simp only [show i ≠ j from fun hij => h (congrFun hij 0), ↓reduceIte]
      ext c
      by_cases hc : c = i 0
      · subst hc
        simp [Ne.symm h]
      · simp [Pi.single_apply, hc]
  sum_idempotents := by
    rw [← Finset.univ_sum_single (1 : I → k[X])]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) I) _ _ fun _ => rfl
  dot_idempotent _ _ := mul_comm _ _
  crossing_idempotent r := r.elim0
  dots _ _ := mul_comm _ _
  distant_dot r := r.elim0
  distant_crossing {r} := r.elim0
  psi_mul_y r := r.elim0
  y_mul_psi r := r.elim0
  quadratic r := r.elim0
  braid {r} := r.elim0

/-- The one-strand representation on polynomial rings indexed by the colours. -/
private def toPiPolynomial : QuiverHeckeAlgebra P 1 →ₐ[k] (I → k[X]) :=
  lift _ _ _ (relations_toPiPolynomial P)

/-- Sequence idempotents commute with polynomials in a dot. -/
theorem commute_e_aeval_y {n : ℕ} (i : Fin n → I) (r : Fin n) (p : k[X]) :
    Commute (e (P := P) i) (aeval (y r) p) :=
  Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton k _)
    (commute_y_e r i).symm

/-- The inverse of the one-strand representation, as a linear map. -/
private def ofPiPolynomialLinear : (I → k[X]) →ₗ[k] QuiverHeckeAlgebra P 1 :=
  ∑ c, LinearMap.mulRight k (e (fun _ => c)) ∘ₗ (aeval (y (P := P) 0)).toLinearMap ∘ₗ
    LinearMap.proj c

private theorem ofPiPolynomialLinear_apply (f : I → k[X]) :
    ofPiPolynomialLinear P f = ∑ c, aeval (y 0) (f c) * e (fun _ => c) := by
  simp [ofPiPolynomialLinear]

/-- The colour-sequence idempotents on one strand, indexed by colours, sum to one. -/
private theorem sum_e_const : ∑ c : I, e (P := P) (fun _ : Fin 1 => c) = 1 := by
  rw [← sum_e (P := P)]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) I).symm _ _ fun _ => rfl

private theorem e_const_mul_e_const (c d : I) :
    e (P := P) (fun _ : Fin 1 => c) * e (fun _ => d) = if c = d then e (fun _ => c) else 0 := by
  simp [e_mul_e, funext_iff]

private theorem aeval_mul_e_const_mul_aeval_mul_e_const (p q : k[X]) (c d : I) :
    aeval (y (P := P) (0 : Fin 1)) p * e (fun _ => c) * (aeval (y 0) q * e (fun _ => d)) =
      if c = d then aeval (y 0) (p * q) * e (fun _ => c) else 0 := by
  calc aeval (y (P := P) (0 : Fin 1)) p * e (fun _ => c) * (aeval (y 0) q * e (fun _ => d))
      _ = aeval (y (P := P) 0) p * (e (fun _ => c) * aeval (y 0) q) * e (fun _ => d) := by
        simp only [mul_assoc]
      _ = aeval (y (P := P) 0) p * aeval (y 0) q * (e (fun _ => c) * e (fun _ => d)) := by
        rw [(commute_e_aeval_y P _ 0 q).eq]
        simp only [mul_assoc]
      _ = _ := by
        rw [e_const_mul_e_const, map_mul]
        split_ifs <;> simp

/-- The inverse of the one-strand representation. -/
private def ofPiPolynomial : (I → k[X]) →ₐ[k] QuiverHeckeAlgebra P 1 :=
  AlgHom.ofLinearMap (ofPiPolynomialLinear P)
    (by simp [ofPiPolynomialLinear_apply, sum_e_const])
    (fun f g => by
      simp only [ofPiPolynomialLinear_apply, Finset.sum_mul, Finset.mul_sum,
        aeval_mul_e_const_mul_aeval_mul_e_const, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Pi.mul_apply])

private theorem ofPiPolynomial_apply (f : I → k[X]) :
    ofPiPolynomial P f = ∑ c, aeval (y 0) (f c) * e (fun _ => c) :=
  ofPiPolynomialLinear_apply P f

/-- On one strand, the quiver Hecke algebra is the product of polynomial rings indexed by the
colours. The idempotent `e(i)` goes to the indicator of the colour of `i` and the dot goes to
`X` in every factor. -/
def oneStrandEquiv : QuiverHeckeAlgebra P 1 ≃ₐ[k] (I → k[X]) :=
  AlgEquiv.ofAlgHom (toPiPolynomial P) (ofPiPolynomial P)
    (by
      ext f c : 2
      simp only [AlgHom.coe_comp, Function.comp_apply, ofPiPolynomial_apply, map_sum, map_mul,
        toPiPolynomial, ← aeval_algHom_apply, lift_y, lift_e, AlgHom.coe_id, id_eq]
      rw [Finset.sum_apply, Finset.sum_eq_single c]
      · have := aeval_algHom_apply (Pi.evalAlgHom k (fun _ : I => k[X]) c) (fun _ => X) (f c)
        simpa using this.symm
      · intro d _ hd
        simp [Ne.symm hd]
      · simp)
    (by
      apply hom_ext
      · intro i
        simp only [AlgHom.coe_comp, Function.comp_apply, toPiPolynomial, lift_e,
          ofPiPolynomial_apply, AlgHom.coe_id, id_eq]
        rw [Finset.sum_eq_single (i 0)]
        · simp only [Pi.single_eq_same, map_one, one_mul]
          congr 1
          exact funext fun a => by rw [Subsingleton.elim a 0]
        · intro d _ hd
          simp [hd]
        · simp
      · intro r
        simp only [AlgHom.coe_comp, Function.comp_apply, toPiPolynomial, lift_y,
          ofPiPolynomial_apply, aeval_X, AlgHom.coe_id, id_eq, ← Finset.mul_sum, sum_e_const,
          mul_one, Subsingleton.elim r 0]
      · intro r
        exact r.elim0)

@[simp]
theorem oneStrandEquiv_e (i : Fin 1 → I) : oneStrandEquiv P (e i) = Pi.single (i 0) 1 := by
  simp [oneStrandEquiv, toPiPolynomial]

@[simp]
theorem oneStrandEquiv_y (r : Fin 1) : oneStrandEquiv P (y r) = fun _ => X := by
  simp [oneStrandEquiv, toPiPolynomial]

/-- An element of the product of polynomial rings corresponds to the sum over colours of its
components evaluated at the dot, times the corresponding idempotent. -/
theorem oneStrandEquiv_symm_apply (f : I → k[X]) :
    (oneStrandEquiv P).symm f = ∑ c, aeval (y 0) (f c) * e (fun _ => c) := by
  simp [oneStrandEquiv, ofPiPolynomial_apply]

end QuiverHeckeAlgebra

end TauCeti.KLR
