/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference
import TauCeti.Algebra.BigOperators.Finset.Powerset

/-!
# Macdonald's first operator at `q = 0` through the symmetrizer

At `q = 0`, Macdonald's first difference operator in `N` variables sets one variable to zero at a
time:

`D_N^1 f = ∑ᵢ ∏_{j ≠ i} (t xᵢ - xⱼ) / (xᵢ - xⱼ) · f|_{xᵢ = 0}`.

For a symmetric polynomial `f` in `N + 1` variables, we write `D_{N+1}^1 f` as the symmetrizer
(`TauCeti.symmetrizer`) of a polynomial, given such an expression of `f|_{x_N = 0}` in `N`
variables.

## Main results

* `TauCeti.Macdonald.difference_one_q_zero_eq_algebraMap_symmetrizer`: if `f|_{x_N = 0}` is the
  symmetrizer of `p`, then `D_{N+1}^1 f` at `q = 0` is the symmetrizer of
  `p ∏_{i < N} (xᵢ - t x_N)`.

## Proof

The symmetrizer in `N + 1` variables is a sum over the `(N + 1)!` permutations of the variables. It
can be computed by first symmetrizing in the first `N` variables, and then summing over the variable
`xᵢ` that takes the last place (`MvPolynomial.antisymmetrization_rename_castSucc_mul`). If
`f|_{x_N = 0}` is the symmetrizer of `p`, the outer sum for `p ∏_{i < N} (xᵢ - t x_N)` is
`D_{N+1}^1 f`.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, pp. 315–317, for the operator.
-/

public section

open MvPolynomial Finset Equiv

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] [IsDomain R] {N : ℕ}

/-- **Macdonald's first operator at `q = 0` through the symmetrizer.** Let `f` be a symmetric
polynomial in `N + 1` variables that becomes the symmetrizer of `p` when its last variable is set to
`0`. Then `D_{N+1}^1 f`, with parameters `0` and `t`, is the symmetrizer in `N + 1` variables of
`p ∏_{i < N} (xᵢ - t x_N)`. -/
theorem difference_one_q_zero_eq_algebraMap_symmetrizer (t : R) {f : MvPolynomial (Fin (N + 1)) R}
    (hf : f.IsSymmetric) {p : MvPolynomial (Fin N) R}
    (hp : aeval (Fin.snoc (X : Fin N → MvPolynomial (Fin N) R) 0) f = symmetrizer N R p) :
    difference 0 t 1 f = algebraMap (MvPolynomial (Fin (N + 1)) R) _
      (symmetrizer (N + 1) R
        (rename Fin.castSucc p * ∏ i : Fin N, (X i.castSucc - C t * X (Fin.last N)))) := by
  set a := TauCeti.alternant (Fin (N + 1)) R fun i ↦ (Fin.rev i).val with ha
  have ha0 : algebraMap _ (FractionRing (MvPolynomial (Fin (N + 1)) R)) a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 isRegular_alternant_rev_fin_val.ne_zero
  have hfix (π : Perm (Fin N)) : rename (Perm.snocFin (Fin.last N) π)
      (∏ i : Fin N, (X i.castSucc - C t * X (Fin.last N)) : MvPolynomial (Fin (N + 1)) R) =
        ∏ i : Fin N, (X i.castSucc - C t * X (Fin.last N)) := by
    simpa using Equiv.prod_comp π fun i ↦
      (X i.castSucc - C t * X (Fin.last N) : MvPolynomial (Fin (N + 1)) R)
  -- Rescaling the variable `X j` is rescaling the last one, up to a permutation of the variables.
  have hmove (j : Fin (N + 1)) (u : R) (g : MvPolynomial (Fin (N + 1)) R) :
      rename (Perm.snocFin j 1) (rescale (fun k ↦ if k = Fin.last N then u else 1) g) =
        rescale (fun k ↦ if k = j then u else 1) (rename (Perm.snocFin j 1) g) := by
    have hc : (fun k ↦ if k = Fin.last N then u else 1) =
        (fun k ↦ if k = j then u else 1) ∘ Perm.snocFin j (1 : Perm (Fin N)) := by
      ext k
      induction k using Fin.lastCases <;> simp [Fin.succAbove_ne]
    rw [rescale_rename, hc]
  have hlast : rename Fin.castSucc (antisymmetrization (Fin N) R p) *
      ∏ i : Fin N, (X i.castSucc - C t * X (Fin.last N)) =
        rescale (fun k ↦ if k = Fin.last N then t else 1) a *
          rescale (fun k ↦ if k = Fin.last N then 0 else 1) f := by
    rw [ha, rescale_last_alternant_rev_fin_val, ← rename_castSucc_aeval_snoc_zero, hp,
      ← alternant_mul_symmetrizer, map_mul, mul_right_comm]
  have hR : antisymmetrization (Fin (N + 1)) R
      (rename Fin.castSucc p * ∏ i : Fin N, (X i.castSucc - C t * X (Fin.last N))) =
        ∑ j, rescale (fun k ↦ if k = j then t else 1) a *
          rescale (fun k ↦ if k = j then 0 else 1) f := by
    rw [antisymmetrization_rename_castSucc_mul p hfix]
    refine sum_congr rfl fun j _ ↦ ?_
    have hsign : rename (Perm.snocFin j 1) a = ((-1) ^ (j.val + N) : ℤˣ) • a := by
      simp [ha, rename_alternant, Perm.sign_snocFin]
    simp only [hlast, map_mul, hmove, hf (Perm.snocFin j 1), hsign, Units.smul_def, map_zsmul,
      smul_mul_assoc, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  have hL : algebraMap _ _ a * difference 0 t 1 f = algebraMap _ _
      (∑ j, rescale (fun k ↦ if k = j then t else 1) a *
        rescale (fun k ↦ if k = j then 0 else 1) f) := by
    have h := algebraMap_alternant_mul_difference 0 t 1 f
    simp only [sum_powersetCard_one, mem_singleton] at h
    simp only [ha, alternant_rev_fin_val_eq_sign_smul, Units.smul_def, map_zsmul, smul_mul_assoc,
      h, ← smul_sum]
  exact mul_left_cancel₀ ha0 (by rw [hL, ← map_mul, alternant_mul_symmetrizer, hR])

end TauCeti.Macdonald
