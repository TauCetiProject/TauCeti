/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Hadamard
public import TauCeti.RingTheory.WordSeries.Abelianization.Basic
public import TauCeti.RingTheory.WordSeries.LaurentCoeff
public import TauCeti.RingTheory.WordSeries.Rational.Basic
public import TauCeti.RingTheory.WordSeries.Rescale
public import Mathlib.RingTheory.LaurentSeries
import TauCeti.Algebra.FreeAlgebra
import TauCeti.RingTheory.LaurentSeries.RatFunc
import TauCeti.RingTheory.MvPowerSeries.Basic

/-!
# Diagonals of power series as noncommutative Laurent coefficients

Let `F` be a power series in two variables `s` and `t` over a field `K`. Its diagonal is the
coefficient of `x⁰` in `F(x, X x⁻¹)`, a formal series in `x` and `x⁻¹` whose coefficients are power
series in `X`. This file proves this identity in noncommuting letters `x` and `y`, with
`TauCeti.WordSeries.HasLaurentCoeff` for the coefficient of `1` after the specialization `y = x⁻¹`.

For every series `f` in the letters `x` and `y` over `K`, replace `y` by `X y`, with `X` the
variable of the field `K(X)`. The coefficient of `1` in the result is defined in `K((X))`, and it is
the diagonal of the abelianization of `f`
(`TauCeti.WordSeries.hasLaurentCoeff_one_rescale_map`). When `F = P / Q` is a quotient of
polynomials with `Q(0, 0) ≠ 0`, one can take for `f` a quotient of noncommutative polynomials. So
the diagonal of `F` is a Laurent coefficient of a rational word series over `K(X)`.

## Main definitions

* `TauCeti.WordSeries.diagonalLift`: the substitution `s ↦ x`, `t ↦ X y` on noncommutative
  polynomials in `s` and `t`.

## Main results

* `TauCeti.WordSeries.hasLaurentCoeff_one_rescale_map`: the diagonal of the abelianization of a word
  series in `x` and `y`, as a Laurent coefficient.
* `TauCeti.WordSeries.hasLaurentCoeff_one_diagonal`: the diagonal of `P / Q`, as a Laurent
  coefficient of an explicit quotient of noncommutative polynomials, which is rational.
* `TauCeti.WordSeries.exists_isRational_hasLaurentCoeff_one_diagonal`: the diagonal of `P / Q` is a
  Laurent coefficient of a rational word series.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Section 6.7, p. 211 (second proof of Theorem 6.3.3).
* C. Defant, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0). The results and their proofs are adapted
  from `EnumerativeCombinatorics/NoncommutativeSeries/DiagonalSpecialization.lean`, namespace
  `EnumerativeCombinatorics`: the summable family from `exists_summableFamily_single`, its sum from
  `hsum_wordsOver_one_eq_ofPowerSeries_diag`, and the statements on rational series from
  `exists_isRational_hsum_wordsOver_one_eq_diag`. There the noncommutative polynomials are chosen in
  the proof; here they are arbitrary lifts of `P` and `Q`.
-/

public section

noncomputable section

open FreeMonoid (content toAdd_content_apply toFreeGroup)
open HahnSeries (SummableFamily single)
open Multiplicative (ofAdd)
open scoped LaurentSeries PowerSeries RatFunc Ring

namespace TauCeti.WordSeries

variable {K : Type*} [Field K]

section Coefficients

variable {w : FreeMonoid (Unit ⊕ Unit)} {k : ℕ}

/-- The words with `k` letters `y` that reduce to `1` are the words of content `(k, k)`. -/
private theorem toFreeGroup_eq_one_and_content_eq_iff :
    toFreeGroup w = 1 ∧ (content w).toAdd (.inr ()) = k ↔
      content w = ofAdd (∑ i, Finsupp.single i k) := by
  have h (i : Unit ⊕ Unit) : (∑ i, Finsupp.single i k) i = k := by cases i <;> simp
  rw [FreeMonoid.toFreeGroup_eq_one_iff_of_unique, ← ofAdd.symm_apply_eq, Finsupp.ext_iff]
  simp only [Multiplicative.ofAdd_symm_eq, h, Sum.forall, Unique.forall_iff]
  grind

variable (f : WordSeries (Unit ⊕ Unit) K)

/-- After the substitution `y ↦ X y`, the coefficient of a word in `K((X))` is a monomial whose
exponent is the number of letters `y`. -/
private theorem algebraMap_coeff_rescale_map (w : FreeMonoid (Unit ⊕ Unit)) :
    algebraMap K⟮X⟯ K⸨X⸩ (coeff w (rescale (Sum.elim 1 fun _ => RatFunc.X)
      (map (algebraMap K K⟮X⟯) f))) = single ((content w).toAdd (.inr ()) : ℤ) (coeff w f) := by
  have h : (w.toList.map (Sum.elim 1 fun _ : Unit => (RatFunc.X : K⟮X⟯))).prod =
      RatFunc.X ^ (content w).toAdd (.inr ()) := by
    rw [toAdd_content_apply]
    exact List.prod_map_eq_pow_single (Sum.inr ()) _ <| by simp +contextual
  simp [h, RatFunc.coe_C, -toAdd_content_apply]

/-- The coefficients of the words that reduce to `1`, after the substitution `y ↦ X y`, as a
summable family of Laurent series. -/
private def diagonalFamily :
    SummableFamily ℤ K {w : FreeMonoid (Unit ⊕ Unit) // toFreeGroup w = 1} where
  toFun w := single ((content w.val).toAdd (.inr ()) : ℤ) (coeff w.val f)
  isPWO_iUnion_support' := bddBelow_Ici.isWF.isPWO.mono <| Set.iUnion_subset fun _ =>
    HahnSeries.support_single_subset.trans <|
      Set.singleton_subset_iff.2 (Int.natCast_nonneg _)
  finite_co_support' g := by
    refine ((FreeMonoid.finite_setOfPred_content_eq (∑ i, .single i g.toNat)).preimage
      Subtype.val_injective.injOn).subset fun w hw => ?_
    have hg : g = (content w.val).toAdd (.inr ()) := by
      by_contra h
      exact hw (HahnSeries.coeff_single_of_ne h)
    exact toFreeGroup_eq_one_and_content_eq_iff.1 ⟨w.property, by simp [hg]⟩

private theorem diagonalFamily_apply (w : {w : FreeMonoid (Unit ⊕ Unit) // toFreeGroup w = 1}) :
    diagonalFamily f w = single ((content w.val).toAdd (.inr ()) : ℤ) (coeff w.val f) := rfl

/-- For a series `f` in the letters `x` and `y`, the coefficient of `1` in `f(x, X x⁻¹)` is defined,
and it is the diagonal of the abelianization of `f`. -/
theorem hasLaurentCoeff_one_rescale_map :
    HasLaurentCoeff (rescale (Sum.elim 1 fun _ => RatFunc.X) (map (algebraMap K K⟮X⟯) f)) 1
      ((abelianize f).diagonal : K⸨X⸩) := by
  refine hasLaurentCoeff_iff.2
    ⟨diagonalFamily f, fun w => by rw [diagonalFamily_apply, algebraMap_coeff_rescale_map], ?_⟩
  classical
  ext n
  simp only [SummableFamily.coeff_hsum, diagonalFamily_apply]
  obtain ⟨k, rfl⟩ | hn := em (∃ k : ℕ, (k : ℤ) = n)
  · rw [LaurentSeries.coeff_coe_powerSeries, MvPowerSeries.coeff_diagonal, coeff_abelianize]
    -- Both sides are sums over the words of content `(k, k)`.
    refine (finsum_subtype_eq_finsum_cond (f := fun w : FreeMonoid (Unit ⊕ Unit) =>
      (single ((content w).toAdd (.inr ()) : ℤ) (coeff w f)).coeff (k : ℤ)) _).trans
      (finsum_congr fun w => ?_)
    simp only [finsum_eq_if, HahnSeries.coeff_single, ← ite_and, Nat.cast_inj, Set.mem_ofPred,
      ← toFreeGroup_eq_one_and_content_eq_iff, eq_comm (a := k)]
  · have h₀ (m : ℕ) (c : K) : (single (m : ℤ) c).coeff n = 0 :=
      HahnSeries.coeff_single_of_ne fun h => hn ⟨m, h.symm⟩
    have hneg : n < 0 := not_le.1 fun h => hn ⟨n.toNat, Int.toNat_of_nonneg h⟩
    simp [h₀, PowerSeries.coeff_coe, hneg]

end Coefficients

section Rational

variable (K) in
/-- The substitution `s ↦ x`, `t ↦ X y`, from polynomials over `K` in the noncommuting letters
`s = 0` and `t = 1` to polynomials over `K(X)` in the noncommuting letters `x = inl ()` and
`y = inr ()`. -/
def diagonalLift : FreeAlgebra K (Fin 2) →ₐ[K] FreeAlgebra K⟮X⟯ (Unit ⊕ Unit) :=
  FreeAlgebra.lift K
    ![FreeAlgebra.ι _ (Sum.inl ()), (RatFunc.X : K⟮X⟯) • FreeAlgebra.ι _ (Sum.inr ())]

@[simp] theorem diagonalLift_ι_zero :
    diagonalLift K (FreeAlgebra.ι K 0) = FreeAlgebra.ι _ (.inl ()) := by
  simp [diagonalLift]

@[simp] theorem diagonalLift_ι_one :
    diagonalLift K (FreeAlgebra.ι K 1) = (RatFunc.X : K⟮X⟯) • FreeAlgebra.ι _ (.inr ()) := by
  simp [diagonalLift]

/-- The correspondence `s ↦ x`, `t ↦ y` between the two pairs of letters. -/
private def lettersEquiv : Fin 2 ≃ Unit ⊕ Unit :=
  finTwoEquiv.trans Equiv.boolEquivPUnitSumPUnit

private theorem lettersEquiv_zero : lettersEquiv 0 = .inl () := rfl

private theorem lettersEquiv_one : lettersEquiv 1 = .inr () := rfl

variable (K) in
/-- The substitution `s ↦ x`, `t ↦ y`, from polynomials to word series. -/
private def relabel : FreeAlgebra K (Fin 2) →ₐ[K] WordSeries (Unit ⊕ Unit) K :=
  (ofFreeAlgebra K _).comp (FreeAlgebra.lift K (FreeAlgebra.ι K ∘ lettersEquiv))

/-- The substitution `s ↦ x`, `t ↦ X y` is `s ↦ x`, `t ↦ y` followed by `y ↦ X y`. -/
private theorem ofFreeAlgebra_diagonalLift (p : FreeAlgebra K (Fin 2)) :
    ofFreeAlgebra K⟮X⟯ (Unit ⊕ Unit) (diagonalLift K p) =
      rescale (Sum.elim 1 fun _ => RatFunc.X) (map (algebraMap K K⟮X⟯) (relabel K p)) := by
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, IsScalarTower.algebraMap_apply K K⟮X⟯, AlgHom.commutes]
    simp only [algebraMap_eq_C, map_C, rescale_C]
  | grade1 i => fin_cases i <;> simp [relabel, lettersEquiv_zero, lettersEquiv_one]
  | mul p q hp hq => simp only [map_mul, hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem abelianize_relabel (p : FreeAlgebra K (Fin 2)) :
    abelianize (relabel K p) = MvPowerSeries.rename lettersEquiv
      (FreeAlgebra.lift K MvPolynomial.X p : MvPolynomial (Fin 2) K) := by
  rw [relabel, AlgHom.comp_apply, FreeAlgebra.abelianize_ofFreeAlgebra, MvPowerSeries.rename_coe]
  simp only [FreeAlgebra.hom_map_lift, Function.comp_def, FreeAlgebra.lift_ι_apply,
    MvPolynomial.rename_X]

variable {F : MvPowerSeries (Fin 2) K} {P Q : MvPolynomial (Fin 2) K}

/-- Let `F = P / Q` be a power series in `s` and `t`, for polynomials `P` and `Q` with
`Q(0, 0) ≠ 0`, and let `P'` and `Q'` be noncommutative polynomials whose abelianizations are `P` and
`Q`. The word series `P'(x, X y) Q'(x, X y)⁻¹` is rational, and its coefficient of `1` at `y = x⁻¹`
is defined and equal to the diagonal of `F`. -/
theorem hasLaurentCoeff_one_diagonal (hQ : MvPolynomial.constantCoeff Q ≠ 0)
    (hF : (Q : MvPowerSeries (Fin 2) K) * F = P) {P' Q' : FreeAlgebra K (Fin 2)}
    (hP' : FreeAlgebra.lift K MvPolynomial.X P' = P)
    (hQ' : FreeAlgebra.lift K MvPolynomial.X Q' = Q) :
    IsRational (ofFreeAlgebra K⟮X⟯ (Unit ⊕ Unit) (diagonalLift K P') *
        (ofFreeAlgebra K⟮X⟯ (Unit ⊕ Unit) (diagonalLift K Q'))⁻¹ʳ) ∧
      HasLaurentCoeff (ofFreeAlgebra K⟮X⟯ (Unit ⊕ Unit) (diagonalLift K P') *
        (ofFreeAlgebra K⟮X⟯ (Unit ⊕ Unit) (diagonalLift K Q'))⁻¹ʳ) 1 (F.diagonal : K⸨X⸩) := by
  refine ⟨(isRational_ofFreeAlgebra _).mul (isRational_ofFreeAlgebra _).inverse, ?_⟩
  have hu : IsUnit (relabel K Q') := isUnit_iff_constantCoeff_ne_zero.2 <| by
    rw [← constantCoeff_abelianize, abelianize_relabel, hQ', MvPowerSeries.constantCoeff_rename]
    simpa using hQ
  -- `f` is the quotient `P'(x, y) Q'(x, y)⁻¹`, and its abelianization is `F`.
  obtain ⟨f, hf⟩ : ∃ f, f * relabel K Q' = relabel K P' :=
    ⟨_, Ring.inverse_mul_cancel_right _ _ hu⟩
  have hfF : abelianize f = MvPowerSeries.rename lettersEquiv F := by
    rw [← (hu.map abelianize).mul_left_inj, ← map_mul, hf, abelianize_relabel, abelianize_relabel,
      hP', hQ', ← hF, map_mul, mul_comm]
  have hS : rescale (Sum.elim 1 fun _ => RatFunc.X) (map (algebraMap K K⟮X⟯) f) =
      ofFreeAlgebra K⟮X⟯ (Unit ⊕ Unit) (diagonalLift K P') *
        (ofFreeAlgebra K⟮X⟯ (Unit ⊕ Unit) (diagonalLift K Q'))⁻¹ʳ := by
    simp only [ofFreeAlgebra_diagonalLift]
    rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ ((hu.map (map _)).map _), ← map_mul, ← map_mul, hf]
  rw [← hS, ← MvPowerSeries.diagonal_rename lettersEquiv, ← hfF]
  exact hasLaurentCoeff_one_rescale_map f

/-- The diagonal of a rational power series `P / Q` in two variables, with `Q(0, 0) ≠ 0`, is a
Laurent coefficient of a rational word series over `K(X)` in two letters. -/
theorem exists_isRational_hasLaurentCoeff_one_diagonal (hQ : MvPolynomial.constantCoeff Q ≠ 0)
    (hF : (Q : MvPowerSeries (Fin 2) K) * F = P) :
    ∃ f : WordSeries (Unit ⊕ Unit) K⟮X⟯, IsRational f ∧
      HasLaurentCoeff f 1 (F.diagonal : K⸨X⸩) := by
  have h : Function.Surjective (FreeAlgebra.lift K (MvPolynomial.X (R := K) (σ := Fin 2))) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_freeAlgebra_lift,
      MvPolynomial.adjoin_range_X]
  obtain ⟨P', hP'⟩ := h P
  obtain ⟨Q', hQ'⟩ := h Q
  exact ⟨_, hasLaurentCoeff_one_diagonal hQ hF hP' hQ'⟩

end Rational

end TauCeti.WordSeries
