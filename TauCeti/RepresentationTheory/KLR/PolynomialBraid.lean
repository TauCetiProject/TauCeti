/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.BraidPolynomial
public import TauCeti.RingTheory.MvPolynomial.Demazure

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The braid relation in the polynomial representation

For polynomial factors `F i j`, the crossing on a source summand with colours `i,j` acts by
minus the Demazure operator for equal colours and by `F i j(y_b,y_a) s_ab` otherwise.
`TauCeti.KLR.polynomialCrossing` includes both branches. Its three-strand braid defect is the
divided difference of `Q i j` when the outside colours agree and is zero otherwise, provided
`F i j(u,v) F j i(v,u) = Q i j(u,v)` for distinct colours.

The three positions may lie in any variable type, so spectator variables are allowed.
The identities are on individual polynomial summands: the colour labels in each composite
track the intermediate strand exchanges. Thus they apply before taking the direct sum over
sequences of any fixed content. All coefficient rings, including rings with zero divisors,
are allowed; variable differences are cancelled using their regularity rather than division.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2–3.2.3.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  §2.3. The same-colour crossing here is minus their polynomial divided difference.
-/

public section

namespace TauCeti.KLR

open MvPolynomial

variable {I k σ : Type*} [CommRing k] [DecidableEq I] [DecidableEq σ]

/-- The polynomial operator of a crossing on a source summand of colours `i,j`.
The target summand has colours `j,i`. The off-diagonal factors are evaluated in reversed
strand order; diagonal values of `F` are ignored. -/
noncomputable def polynomialCrossing (F : I → I → MvPolynomial (Fin 2) k)
    (i j : I) {a b : σ} (h : a ≠ b) : MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
  if i = j then -demazure k h else
    (LinearMap.mulLeft k (rename ![b, a] (F i j))).comp
      (rename (Equiv.swap a b)).toLinearMap

/-- Equal-colour crossings act by minus the divided difference. -/
@[simp]
theorem polynomialCrossing_self (F : I → I → MvPolynomial (Fin 2) k)
    (i : I) {a b : σ} (h : a ≠ b) :
    polynomialCrossing F i i h = -demazure k h := by
  simp [polynomialCrossing]

/-- The distinct-colour branch is multiplication after variable exchange. -/
@[simp]
theorem polynomialCrossing_apply_of_ne (F : I → I → MvPolynomial (Fin 2) k)
    {i j : I} (hij : i ≠ j) {a b : σ} (h : a ≠ b) (f : MvPolynomial σ k) :
    polynomialCrossing F i j h f =
      rename ![b, a] (F i j) * rename (Equiv.swap a b) f := by
  simp [polynomialCrossing, hij]

variable {a b c : σ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)

include hac

private theorem polynomialCrossing_braid_distinct (F : I → I → MvPolynomial (Fin 2) k) {i j l : I}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (f : MvPolynomial σ k) :
    polynomialCrossing F i j hbc
      (polynomialCrossing F i l hab
        (polynomialCrossing F j l hbc f)) =
    polynomialCrossing F j l hab
      (polynomialCrossing F i l hbc
        (polynomialCrossing F i j hab f)) := by
  have hr (w : Equiv.Perm σ) (u v : σ) (q : MvPolynomial (Fin 2) k) :
      rename w (rename ![u, v] q) = rename ![w u, w v] q := by
    simp only [rename_rename, Matrix.vecCons, Fin.comp_cons, Matrix.empty_eq]
  simp only [polynomialCrossing_apply_of_ne F hij, polynomialCrossing_apply_of_ne F hjl,
    polynomialCrossing_apply_of_ne F hil, map_mul, hr, Equiv.swap_apply_left,
    Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
    Equiv.swap_apply_of_ne_of_ne hab hac]
  have hs : (Equiv.swap b c : σ → σ) ∘ Equiv.swap a b ∘ Equiv.swap b c =
    (Equiv.swap a b : σ → σ) ∘ Equiv.swap b c ∘ Equiv.swap a b := by
    simp only [← Equiv.Perm.coe_mul, ← mul_assoc]
    grind [Equiv.swap_mul_swap_mul_swap, Equiv.swap_comm]
  simp only [rename_rename, hs]
  ring

private theorem polynomialCrossing_braid_left (F : I → I → MvPolynomial (Fin 2) k)
    {i j : I} (hij : i ≠ j) (f : MvPolynomial σ k) :
    polynomialCrossing F i i hbc
      (polynomialCrossing F i j hab
        (polynomialCrossing F i j hbc f)) =
    polynomialCrossing F i j hab
      (polynomialCrossing F i j hbc
        (polynomialCrossing F i i hab f)) := by
  have hr (w : Equiv.Perm σ) (u v : σ) (q : MvPolynomial (Fin 2) k) :
      rename w (rename ![u, v] q) = rename ![w u, w v] q := by
    simp only [rename_rename, Matrix.vecCons, Fin.comp_cons, Matrix.empty_eq]
  simp only [polynomialCrossing_apply_of_ne F hij, polynomialCrossing_self,
    LinearMap.neg_apply, map_neg, map_mul, hr]
  simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  -- Clear the single equal-colour crossing; the remaining variable permutations braid.
  apply neg_injective
  apply (isRegular_X_sub_X (R := k) hbc).left
  dsimp only
  have hd := X_sub_X_mul_demazure hbc
    (rename ![b, a] (F i j) * (rename ![c, a] (F i j) *
      rename (Equiv.swap a b) (rename (Equiv.swap b c) f)))
  have he := congrArg (fun g : MvPolynomial σ k =>
    rename (Equiv.swap a b) (rename (Equiv.swap b c) g))
    (X_sub_X_mul_demazure hab f)
  simp only [map_mul, map_sub, hr, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hab hac] at hd he
  simp only [Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] at he
  have hs : (Equiv.swap b c : σ → σ) ∘ Equiv.swap a b ∘ Equiv.swap b c =
    (Equiv.swap a b : σ → σ) ∘ Equiv.swap b c ∘ Equiv.swap a b := by
    simp only [← Equiv.Perm.coe_mul, ← mul_assoc]
    grind [Equiv.swap_mul_swap_mul_swap, Equiv.swap_comm]
  simp only [rename_rename] at hd he ⊢
  rw [hs] at hd
  linear_combination hd - rename ![b, a] (F i j) * rename ![c, a] (F i j) * he

private theorem polynomialCrossing_braid_right (F : I → I → MvPolynomial (Fin 2) k)
    {i j : I} (hij : i ≠ j) (f : MvPolynomial σ k) :
    polynomialCrossing F j j hab
      (polynomialCrossing F i j hbc
        (polynomialCrossing F i j hab f)) =
    polynomialCrossing F i j hbc
      (polynomialCrossing F i j hab
        (polynomialCrossing F j j hbc f)) := by
  have hr (w : Equiv.Perm σ) (u v : σ) (q : MvPolynomial (Fin 2) k) :
      rename w (rename ![u, v] q) = rename ![w u, w v] q := by
    simp only [rename_rename, Matrix.vecCons, Fin.comp_cons, Matrix.empty_eq]
  simp only [polynomialCrossing_apply_of_ne F hij, polynomialCrossing_self,
    LinearMap.neg_apply, map_neg, map_mul, hr]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab hac]
  -- Clear the single equal-colour crossing; the remaining variable permutations braid.
  apply neg_injective
  apply (isRegular_X_sub_X (R := k) hab).left
  dsimp only
  have hd := X_sub_X_mul_demazure hab
    (rename ![c, b] (F i j) * (rename ![c, a] (F i j) *
      rename (Equiv.swap b c) (rename (Equiv.swap a b) f)))
  have he := congrArg (fun g : MvPolynomial σ k =>
    rename (Equiv.swap b c) (rename (Equiv.swap a b) g))
    (X_sub_X_mul_demazure hbc f)
  simp only [map_mul, map_sub, hr, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm] at hd he
  simp only [Equiv.swap_apply_of_ne_of_ne hab hac] at he
  have hs : (Equiv.swap a b : σ → σ) ∘ Equiv.swap b c ∘ Equiv.swap a b =
    (Equiv.swap b c : σ → σ) ∘ Equiv.swap a b ∘ Equiv.swap b c := by
    simp only [← Equiv.Perm.coe_mul, ← mul_assoc]
    grind [Equiv.swap_mul_swap_mul_swap, Equiv.swap_comm]
  simp only [rename_rename] at hd he ⊢
  rw [hs] at hd
  linear_combination hd - rename ![c, b] (F i j) * rename ![c, a] (F i j) * he

private theorem polynomialCrossing_braid_outer (F : I → I → MvPolynomial (Fin 2) k)
    {A : SymmetrizableDatum I} (P : Parameters A k) {i j : I} (hij : i ≠ j)
    (hF : F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j) (f : MvPolynomial σ k) :
    polynomialCrossing F i j hbc
      (polynomialCrossing F i i hab
        (polynomialCrossing F j i hbc f)) -
    polynomialCrossing F j i hab
      (polynomialCrossing F i i hbc
        (polynomialCrossing F i j hab f)) =
    rename ![a, c, b] (P.braidPolynomial i j) * f := by
  have hr (w : Equiv.Perm σ) (u v : σ) (q : MvPolynomial (Fin 2) k) :
      rename w (rename ![u, v] q) = rename ![w u, w v] q := by
    simp only [rename_rename, Matrix.vecCons, Fin.comp_cons, Matrix.empty_eq]
  simp only [polynomialCrossing_apply_of_ne F hij, polynomialCrossing_apply_of_ne F hij.symm,
    polynomialCrossing_self, LinearMap.neg_apply, map_neg]
  -- Express both paths using the divided difference in the outside variables.
  have hl := rename_demazure (R := k) hab (Equiv.swap b c)
    (rename ![c, b] (F j i) * rename (Equiv.swap b c) f)
  have hh := rename_demazure (R := k) hbc (Equiv.swap a b)
    (rename ![b, a] (F i j) * rename (Equiv.swap a b) f)
  simp only [map_mul, hr, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hab hac,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
    rename_leftInverse (Equiv.swap_apply_self b c) f,
    rename_leftInverse (Equiv.swap_apply_self a b) f] at hl hh
  rw [hl, hh]
  apply (isRegular_X_sub_X (R := k) hac).left
  dsimp only
  have hd := P.sub_mul_braidPolynomial i j
  have he := congrArg (rename (![a, c, b] : Fin 3 → σ)) hd
  have hq0 := congrArg (rename (![a, b] : Fin 2 → σ)) hF
  have hq2 := congrArg (rename (![c, b] : Fin 2 → σ)) hF
  simp only [map_mul, map_sub, rename_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    rename_rename] at he hq0 hq2
  simp only [Matrix.cons_cons_comp_swap_zero_one] at hq0 hq2
  have hvu : (![a, c, b] : Fin 3 → σ) ∘ ![1, 2] = ![c, b] := by
    ext t
    fin_cases t <;> rfl
  have hvv : (![a, c, b] : Fin 3 → σ) ∘ ![0, 2] = ![a, b] := by
    ext t
    fin_cases t <;> rfl
  rw [hvu, hvv] at he
  have h0 := X_sub_X_mul_demazure hac
    (rename ![b, c] (F j i) * f)
  have h2 := X_sub_X_mul_demazure hac
    (rename ![a, b] (F i j) * f)
  simp only [map_mul, hr, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hab.symm hbc] at h0 h2
  linear_combination -rename ![c, b] (F i j) * h0 + rename ![b, a] (F j i) * h2 +
    f * he + f * hq0 - f * hq2

/-- The three-strand braid defect in the polynomial representation, with all intermediate
colour labels displayed. Factorization is needed only for distinct colours. The three
arguments of the braid polynomial are the left, right, and middle strand variables.
The positions `a,b,c` are pairwise distinct; no finiteness assumption is needed. -/
theorem polynomialCrossing_braid (F : I → I → MvPolynomial (Fin 2) k)
    {A : SymmetrizableDatum I} (P : Parameters A k)
    (hF : ∀ i j, i ≠ j → F i j * rename (Equiv.swap 0 1) (F j i) = P.Q i j)
    (i j l : I) (f : MvPolynomial σ k) :
    polynomialCrossing F i j hbc
        (polynomialCrossing F i l hab
          (polynomialCrossing F j l hbc f)) -
      polynomialCrossing F j l hab
        (polynomialCrossing F i l hbc
          (polynomialCrossing F i j hab f)) =
      if i = l then rename ![a, c, b] (P.braidPolynomial i j) * f else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases hil : i = l
    · subst l
      have hb := congrArg (fun T : Module.End k (MvPolynomial σ k) => T f)
        (demazure_braid (R := k) hab hbc hac)
      simp only [polynomialCrossing_self, LinearMap.neg_apply, map_neg, neg_neg,
        Parameters.braidPolynomial_self, map_zero, zero_mul, ite_self]
      simp only [mul_apply_eq_comp] at hb
      linear_combination hb
    · rw [ite_eq_right hil]
      exact sub_eq_zero.mpr (polynomialCrossing_braid_left hab hbc hac F hil f)
  · by_cases hjl : j = l
    · subst l
      rw [ite_eq_right hij]
      exact sub_eq_zero.mpr (polynomialCrossing_braid_right hab hbc hac F hij f).symm
    · by_cases hil : i = l
      · subst l
        rw [ite_eq_left rfl]
        exact polynomialCrossing_braid_outer hab hbc hac F P hij (hF i j hij) f
      · rw [ite_eq_right hil]
        exact sub_eq_zero.mpr (polynomialCrossing_braid_distinct hab hbc hac F hij hjl hil f)

end TauCeti.KLR
