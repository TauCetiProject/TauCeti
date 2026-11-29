/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Module.Eval.Algebra

import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Radius.Basic

/-!
# Recovering coefficients on the p-adic integer grid

For restricted coefficient families in a normed extension of `ℚ_p`, vanishing on the image of
`ℤ_pⁿ` implies vanishing of every coefficient when continuous `ℚ_p`-linear maps into normed
fields jointly separate the coefficients. This also gives coefficient recovery for
algebra-valued evaluation when the embedded grid lies in the closed polydisc.
-/

public section

namespace TauCeti.MvPowerSeries

variable {σ : Type*}

/-- **Coefficient recovery on `ℤ_pⁿ`.** Let `E` be an ultrametric Banach space over a normed
extension `K` of `ℚ_p`, with a jointly injective family of continuous `ℚ_p`-linear maps into
normed field extensions of `ℚ_p`. A unit-radius restricted family in finitely many variables
with values in `E` that vanishes on the image of `ℤ_pⁿ` in `K` is zero. -/
theorem IsRestrictedFamily.eq_zero_of_familyEval_padicInt_eq_zero {p : ℕ} [Fact p.Prime]
    [Finite σ] {K E : Type*} [NormedField K] [Algebra ℚ_[p] K] [NormedAddCommGroup E]
    [NormedSpace K E] [NormedSpace ℚ_[p] E] [IsScalarTower ℚ_[p] K E] [IsUltrametricDist E]
    [CompleteSpace E] {ι : Type*} {L : ι → Type*} [∀ j, NormedField (L j)]
    [∀ j, NormedAlgebra ℚ_[p] (L j)] (φ : ∀ j, E →L[ℚ_[p]] L j)
    (hφ : ∀ e, (∀ j, φ j e = 0) → e = 0) {a : (σ →₀ ℕ) → E}
    (ha : IsRestrictedFamily (fun _ ↦ 1) a)
    (h : ∀ x : σ → ℤ_[p], familyEval (fun i ↦ algebraMap ℚ_[p] K (x i : ℚ_[p])) a = 0) :
    a = 0 := by
  have : Infinite ℤ_[p] := .of_injective (fun n : ℕ ↦ (n : ℤ_[p])) Nat.cast_injective
  refine ha.eq_zero_of_familyEval_eq_zero φ hφ (S := fun _ ↦ Set.range ((↑) : ℤ_[p] → ℚ_[p]))
    (fun _ ↦ Set.infinite_range_of_injective (α := ℤ_[p]) fun _ _ ↦ PadicInt.ext) ?_ fun x hx ↦ ?_
  · rintro - - ⟨z, rfl⟩
    exact PadicInt.norm_le_one z
  · choose z hz using fun i ↦ hx i (Set.mem_univ i)
    convert h z using 1
    simp only [familyEval_def, ← hz, ← map_pow, ← map_finsuppProd, algebraMap_smul]

open _root_.MvPowerSeries

variable {K R : Type*} [NormedField K] [NormedCommRing R] [NormedAlgebra K R]
  [IsUltrametricDist R] [CompleteSpace R] {k : ℕ} {r : Fin k → ℝ}

/-- A restricted series vanishing on the embedded p-adic integer grid is zero if bounded
linear maps into fields separate its coefficients. The grid must lie in the closed
polydisc, with coordinate bounds measured in the coefficient algebra. -/
theorem eq_zero_of_restrictedEval₂_padicInt_eq_zero {p : ℕ} [Fact p.Prime]
    [Algebra ℚ_[p] K] [NormedSpace ℚ_[p] R] [IsScalarTower ℚ_[p] K R]
    {ι : Type*} {L : ι → Type*} [∀ j, NormedField (L j)] [∀ j, NormedAlgebra ℚ_[p] (L j)]
    (φ : ∀ j, R →L[ℚ_[p]] L j) (hφ : ∀ a, (∀ j, φ j a = 0) → a = 0)
    (f : IsRestricted.subring (R := R) r)
    (hbound : ∀ (x : Fin k → ℤ_[p]) i,
      ‖algebraMap K R (algebraMap ℚ_[p] K (x i : ℚ_[p]))‖ ≤ r i)
    (h : ∀ x : Fin k → ℤ_[p],
      restrictedEval₂ (RingHom.id R)
        (fun i ↦ algebraMap K R (algebraMap ℚ_[p] K (x i : ℚ_[p])))
        (fun _ ↦ le_rfl) (hbound x) f = 0) : f = 0 := by
  apply Subtype.ext
  rcases subsingleton_or_nontrivial R with hR | hR
  · ext d
    exact Subsingleton.elim _ _
  have hr (i : Fin k) : 1 ≤ r i :=
    (one_le_norm_one R).trans (by simpa using hbound (fun _ ↦ 1) i)
  ext d
  have hf := (isRestrictedFamily_coeff_iff _).mpr
    (isRestricted_of_le (IsRestricted.mem_subring.mp f.property) (fun _ ↦ zero_le_one) hr)
  suffices hzero : (fun d ↦ coeff d (f : MvPowerSeries (Fin k) R)) = 0 by
    simpa using congrFun hzero d
  refine hf.eq_zero_of_familyEval_padicInt_eq_zero (K := K) φ hφ fun x ↦ ?_
  rw [← restrictedEval₂_algebraMap_arg_eq_familyEval f _ (hbound x)]
  exact h x

end TauCeti.MvPowerSeries
