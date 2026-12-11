/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Parameters.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Regular factors for the polynomial representation

For distinct colours, the quiver Hecke parameter polynomial has a unit leading coefficient
in its first variable. Normalizing by that unit gives a monic polynomial even after
specializing the second variable. Consequently its substitution at two distinct strand
variables is regular over every commutative coefficient ring.

Ordering the colours gives factors `crossingFactor i j`, equal to `Q i j` when `i < j`
and to one when `j < i`, with value zero on the diagonal. They are the coefficients of the
distinct-colour crossings in the polynomial representation. The operators satisfy the
dot–crossing and quadratic relations. For distinct colours and strand positions,
regularity makes these operators injective.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.3, Propositions 3.7–3.8.
* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for monicity in the cyclotomic finiteness argument.
-/

public section

namespace TauCeti.KLR.Parameters

open MvPolynomial

variable {I k S : Type*} [CommRing k] [CommRing S]
  {A : SymmetrizableDatum I} (P : Parameters A k)

/-- Specializing the second variable does not increase the first-variable degree of `Q`. -/
theorem natDegree_eval₂_Q_le {i j : I} (h : i ≠ j) (f : k →+* S) (v : S) :
    (eval₂ (Polynomial.C.comp f) ![Polynomial.X, Polynomial.C v] (P.Q i j)).natDegree ≤
      edgeDegree A i j := by
  classical
  by_cases hz : A.cartan i j = 0
  · simp [Q_of_cartan_eq_zero P h hz]
  apply Polynomial.natDegree_le_of_degree_le
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro m hm
  have hm' : edgeDegree A i j < m := by exact_mod_cast hm
  have hn : 0 < edgeDegree A i j :=
    Nat.pos_of_ne_zero (fun he => hz ((edgeDegree_eq_zero_iff A h).mp he))
  have hpm (p : Fin (edgeDegree A i j)) : m ≠ (p : ℕ) := by omega
  rw [Q_of_cartan_ne_zero P h hz]
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_sum, eval₂_C, eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply]
  simp [-map_pow, ← Polynomial.C_pow, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_C, ne_of_gt hm', (lt_trans hn hm').ne', hpm]

/-- The highest possible coefficient of `Q(X,v)` is the prescribed leading unit,
independently of the specialization of the second variable. -/
@[simp]
theorem coeff_eval₂_Q_edgeDegree {i j : I} (h : i ≠ j) (f : k →+* S) (v : S) :
    (eval₂ (Polynomial.C.comp f) ![Polynomial.X, Polynomial.C v] (P.Q i j)).coeff
      (edgeDegree A i j) = f (P.t i j h) := by
  classical
  by_cases hz : A.cartan i j = 0
  · simp [Q_of_cartan_eq_zero P h hz, (edgeDegree_eq_zero_iff A h).mpr hz]
  have hn : 0 < edgeDegree A i j :=
    Nat.pos_of_ne_zero (fun he => hz ((edgeDegree_eq_zero_iff A h).mp he))
  have hpn (p : Fin (edgeDegree A i j)) : edgeDegree A i j ≠ (p : ℕ) := by omega
  rw [Q_of_cartan_ne_zero P h hz]
  simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_sum, eval₂_C, eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, RingHom.comp_apply]
  simp [-map_pow, ← Polynomial.C_pow, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_C, hn.ne', hpn]

/-- Specializing the second variable and normalizing the leading unit makes `Q` monic.
This includes disconnected colours, where the result is the constant polynomial one. -/
theorem monic_normalized_Q {i j : I} (h : i ≠ j) (f : k →+* S) (v : S) :
    (Polynomial.C (f ((P.t i j h)⁻¹ : kˣ)) *
      eval₂ (Polynomial.C.comp f) ![Polynomial.X, Polynomial.C v] (P.Q i j)).Monic := by
  apply Polynomial.monic_of_natDegree_le_of_coeff_eq_one (edgeDegree A i j)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (P.natDegree_eval₂_Q_le h f v)
  · rw [Polynomial.coeff_C_mul, P.coeff_eval₂_Q_edgeDegree h f v, ← map_mul]
    simp

/-- Over a nonzero target ring, specialization preserves the degree of `Q` exactly. -/
@[simp]
theorem natDegree_eval₂_Q [Nontrivial S] {i j : I} (h : i ≠ j) (f : k →+* S) (v : S) :
    (eval₂ (Polynomial.C.comp f) ![Polynomial.X, Polynomial.C v] (P.Q i j)).natDegree =
      edgeDegree A i j :=
  Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (P.natDegree_eval₂_Q_le h f v)
    (by rw [P.coeff_eval₂_Q_edgeDegree h f v]; exact ((P.t i j h).isUnit.map f).ne_zero)

/-- The leading coefficient of a specialized parameter polynomial is its prescribed unit. -/
@[simp]
theorem leadingCoeff_eval₂_Q {i j : I} (h : i ≠ j) (f : k →+* S) (v : S) :
    (eval₂ (Polynomial.C.comp f) ![Polynomial.X, Polynomial.C v] (P.Q i j)).leadingCoeff =
      f (P.t i j h) := by
  nontriviality S
  rw [Polynomial.leadingCoeff, P.natDegree_eval₂_Q h f v, P.coeff_eval₂_Q_edgeDegree h f v]

/-- `Q(X,v)` is regular after arbitrary specialization of the coefficient ring and second
variable, because its leading coefficient is a unit. -/
theorem isRegular_eval₂_Q {i j : I} (h : i ≠ j) (f : k →+* S) (v : S) :
    IsRegular (eval₂ (Polynomial.C.comp f) ![Polynomial.X, Polynomial.C v] (P.Q i j)) :=
  (P.monic_normalized_Q h f v).isRegular.of_mul_right

/-- Substituting distinct strand variables into `Q` preserves regularity, including over
coefficient rings with zero divisors. -/
theorem isRegular_rename_Q {σ : Type*} {i j : I} (h : i ≠ j) {a b : σ} (hab : a ≠ b) :
    IsRegular (rename ![a, b] (P.Q i j)) := by
  classical
  let e := (renameEquiv k (Equiv.optionSubtypeNe a).symm).trans (optionEquivLeft k _)
  have he : e.toRingEquiv.toRingHom.comp (rename ![a, b]).toRingHom =
      eval₂Hom (Polynomial.C.comp C) ![Polynomial.X, Polynomial.C (X ⟨b, hab.symm⟩)] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e]
    · intro x
      fin_cases x <;>
        simp [e, optionEquivLeft_X_none, Equiv.optionSubtypeNe_symm_of_ne hab.symm]
  have hreg := P.isRegular_eval₂_Q h C (X (⟨b, hab.symm⟩ : {x // x ≠ a}))
  have heQ : e (rename ![a, b] (P.Q i j)) =
      eval₂ (Polynomial.C.comp C) ![Polynomial.X, Polynomial.C (X ⟨b, hab.symm⟩)] (P.Q i j) :=
    RingHom.congr_fun he (P.Q i j)
  suffices hr : IsLeftRegular (rename ![a, b] (P.Q i j)) from
    ⟨hr, hr.right_of_commute (Commute.all _)⟩
  intro u v huv
  apply e.injective
  apply hreg.left
  simpa only [map_mul, heQ] using congrArg e huv

section Ordered

variable [LinearOrder I]

/-- The ordered factor used by a distinct-colour crossing: `Q i j` for `i < j`, one for
`j < i`, and zero on the diagonal. -/
noncomputable def crossingFactor (i j : I) : MvPolynomial (Fin 2) k :=
  if i < j then P.Q i j else if j < i then 1 else 0

@[simp]
theorem crossingFactor_of_lt {i j : I} (h : i < j) : P.crossingFactor i j = P.Q i j := by
  simp [crossingFactor, h]

@[simp]
theorem crossingFactor_of_gt {i j : I} (h : j < i) : P.crossingFactor i j = 1 := by
  simp [crossingFactor, h, not_lt_of_gt h]

@[simp]
theorem crossingFactor_self (i : I) : P.crossingFactor i i = 0 := by
  simp [crossingFactor]

/-- The two ordered crossing factors multiply to the parameter polynomial after exchanging
the variables in the reverse factor. -/
theorem crossingFactor_mul_rename_swap (i j : I) :
    P.crossingFactor i j * rename (Equiv.swap (0 : Fin 2) 1) (P.crossingFactor j i) =
      P.Q i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h]
  · simp
  · simp [h]

/-- The factors at distinct strand variables are non-zero-divisors. -/
theorem isRegular_rename_crossingFactor {σ : Type*} {i j : I} (h : i ≠ j)
    {a b : σ} (hab : a ≠ b) : IsRegular (rename ![a, b] (P.crossingFactor i j)) := by
  rcases lt_or_gt_of_ne h with hij | hji
  · simpa [hij] using P.isRegular_rename_Q h hab
  · simpa [hji] using (isRegular_one : IsRegular (1 : MvPolynomial σ k))

/-- Ordered crossing factors commute with change of coefficient ring. -/
@[simp]
theorem crossingFactor_map (f : k →+* S) (i j : I) :
    (P.map f).crossingFactor i j = MvPolynomial.map f (P.crossingFactor i j) := by
  unfold crossingFactor
  split_ifs <;> simp

variable {σ : Type*} [DecidableEq σ]

/-- The distinct-colour branch of a polynomial crossing: multiply by the ordered factor
at the exchanged strand variables after permuting the variables. On equal colours this
branch is zero; the full KLR action instead uses minus the Demazure operator there. -/
noncomputable def offDiagonalCrossing (i j : I) (a b : σ) :
    MvPolynomial σ k →ₗ[k] MvPolynomial σ k :=
  (LinearMap.mulLeft k (rename ![b, a] (P.crossingFactor i j))) ∘ₗ
    (rename (Equiv.swap a b)).toLinearMap

/-- The formula for the distinct-colour crossing operator. -/
@[simp]
theorem offDiagonalCrossing_apply (i j : I) (a b : σ) (p : MvPolynomial σ k) :
    P.offDiagonalCrossing i j a b p =
      rename ![b, a] (P.crossingFactor i j) * rename (Equiv.swap a b) p := (rfl)

@[simp]
theorem offDiagonalCrossing_self (i : I) (a b : σ) : P.offDiagonalCrossing i i a b = 0 := by
  apply LinearMap.ext
  intro p
  simp [offDiagonalCrossing_apply]

/-- Crossings intertwine multiplication by a polynomial with multiplication by its
variable transposition. In particular, this gives both dot–crossing relations for distinct
colours, and commutation with dots on other strands. -/
theorem offDiagonalCrossing_mul (i j : I) (a b : σ) (p q : MvPolynomial σ k) :
    P.offDiagonalCrossing i j a b (p * q) =
      rename (Equiv.swap a b) p * P.offDiagonalCrossing i j a b q := by
  simp only [offDiagonalCrossing_apply, map_mul]
  ring

/-- Successive crossings, with colours exchanged after the first, give multiplication by
`Q i j` at the original strand variables. -/
theorem offDiagonalCrossing_comp (i j : I) (a b : σ) :
    (P.offDiagonalCrossing j i a b).comp (P.offDiagonalCrossing i j a b) =
      LinearMap.mulLeft k (rename ![a, b] (P.Q i j)) := by
  have hswap : (Equiv.swap a b : σ → σ) ∘ ![b, a] = ![a, b] := by
    funext x
    fin_cases x <;> simp
  have hswap' : (![a, b] : Fin 2 → σ) ∘ Equiv.swap 0 1 = ![b, a] := by
    funext x
    fin_cases x <;> simp
  have hfac := congrArg (rename (R := k) ![a, b]) (P.crossingFactor_mul_rename_swap i j)
  simp only [map_mul, rename_rename, hswap'] at hfac
  apply LinearMap.ext
  intro p
  simp only [LinearMap.comp_apply, offDiagonalCrossing_apply, map_mul, rename_rename,
    hswap, Function.Involutive.comp_self (Equiv.swap_apply_self a b), rename_id_apply,
    LinearMap.mulLeft_apply]
  rw [← mul_assoc, mul_comm (rename ![b, a] (P.crossingFactor j i)), hfac]

/-- A distinct-colour crossing on two distinct strand variables is injective. This is the
regularity input in the triangular proof of faithfulness of the polynomial action. -/
theorem offDiagonalCrossing_injective {i j : I} (h : i ≠ j) {a b : σ} (hab : a ≠ b) :
    Function.Injective (P.offDiagonalCrossing i j a b) := by
  intro p q hpq
  rw [offDiagonalCrossing_apply, offDiagonalCrossing_apply] at hpq
  exact rename_injective _ (Equiv.swap a b).injective
    ((P.isRegular_rename_crossingFactor h hab.symm).left hpq)

end Ordered

end TauCeti.KLR.Parameters
