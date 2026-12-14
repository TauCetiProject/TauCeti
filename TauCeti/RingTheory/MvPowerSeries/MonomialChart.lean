/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Order
public import Mathlib.RingTheory.MvPowerSeries.Substitution

import TauCeti.Data.Finsupp.Single
import TauCeti.Data.Finsupp.Weight

/-!
# Monomial chart substitutions on multivariate power series

Elementary monomial blow-up chart substitutions `X j ↦ X i * X j` (`i ≠ j`), fixing all other
variables, model coordinate charts of toric blow-ups along coordinate strata and are used to
descend primitive monomial valuations to single-variable valuations.

## Main definitions and results

* `TauCeti.monomialChartSubst`: the algebra endomorphism sending `X j ↦ X i * X j` and fixing
  `X k` for `k ≠ j` (injective for `i ≠ j`).
* `TauCeti.weightedOrder_monomialChartSubst`: for `i ≠ j`, pulling back weighted order along
  `monomialChartSubst i j` adds the weight of `X i` to that of `X j`.
* `TauCeti.monomialChartSubstList`: composition of a list of elementary chart substitutions,
  applied in list order.
-/

public section

namespace TauCeti

open MvPowerSeries

variable {σ R : Type*} [CommRing R]

/-- Substituting `X j ↦ X i * X j` and `X k ↦ X k` (`k ≠ j`) satisfies `HasSubst`. -/
theorem hasSubst_update_X_mul_X [DecidableEq σ] (i j : σ) :
    HasSubst (Function.update (X : σ → MvPowerSeries σ R) j (X i * X j)) := by
  have h : Function.update (X : σ → MvPowerSeries σ R) j (X i * X j) =
      Function.update (fun _ ↦ (1 : MvPowerSeries σ R)) j (X i) * X := by
    ext k; by_cases hk : k = j <;> simp [hk]
  rw [h]; exact HasSubst.X.mul_left _

/-- The endomorphism sending `X j ↦ X i * X j` and fixing `X k` (`k ≠ j`). When `i ≠ j`, this is
an elementary monomial blow-up chart substitution. When `i = j`, it squares `X j` and fixes
the other variables. -/
noncomputable def monomialChartSubst [DecidableEq σ] (i j : σ) :
    MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R :=
  substAlgHom (hasSubst_update_X_mul_X i j)

/-- `monomialChartSubst i j` is Mathlib's `substAlgHom` for the family sending `j` to
`X i * X j` and fixing every other variable. -/
theorem monomialChartSubst_def [DecidableEq σ] (i j : σ) :
    monomialChartSubst (R := R) i j = substAlgHom (hasSubst_update_X_mul_X i j) := by
  rfl

/-- `monomialChartSubst i j` sends `X j` to `X i * X j`. -/
@[simp]
theorem monomialChartSubst_X_self [DecidableEq σ] (i j : σ) :
    monomialChartSubst (R := R) i j (X j) = X i * X j := by
  rw [monomialChartSubst, substAlgHom_X]; exact Function.update_self _ _ _

/-- `monomialChartSubst i j` fixes `X k` when `k ≠ j`. -/
@[simp]
theorem monomialChartSubst_X_ne [DecidableEq σ] {i j k : σ} (hk : k ≠ j) :
    monomialChartSubst (R := R) i j (X k) = X k := by
  rw [monomialChartSubst, substAlgHom_X]; exact Function.update_of_ne hk _ _

private theorem prod_pow_update_X_mul_X [DecidableEq σ] (i j : σ) (d : σ →₀ ℕ) :
    (d.prod fun s m ↦ Function.update (X : σ → MvPowerSeries σ R) j (X i * X j) s ^ m) =
      monomial (d + Finsupp.single i (d j)) (1 : R) := by
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f ha _ ih =>
    rw [Finsupp.prod_add_index' (by simp) (by intros; simp [pow_add]),
      Finsupp.prod_single_index (by simp), ih]
    have hfa : f a = 0 := Finsupp.notMem_support_iff.mp ha
    by_cases haj : a = j
    · subst haj
      simp only [Function.update_self, mul_pow, X_pow_eq, monomial_mul_monomial, mul_one]
      congr 1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, hfa, add_zero, Finsupp.single_zero]
      abel_nf
    · simp only [Function.update_of_ne haj, X_pow_eq, monomial_mul_monomial, mul_one]
      congr 1
      simp [haj, add_assoc]

/-- For `i ≠ j`, the `e`-coefficient of `monomialChartSubst i j f` is `coeff (e - single i (e j)) f`
when `e j ≤ e i`, and `0` otherwise. -/
theorem coeff_monomialChartSubst [DecidableEq σ] {i j : σ} (hij : i ≠ j)
    (f : MvPowerSeries σ R) (e : σ →₀ ℕ) :
    coeff e (monomialChartSubst i j f) =
      if e j ≤ e i then coeff (e - Finsupp.single i (e j)) f else 0 := by
  rw [monomialChartSubst, coe_substAlgHom, coeff_subst (hasSubst_update_X_mul_X i j)]
  simp only [prod_pow_update_X_mul_X, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hji
  · let d₀ := e - Finsupp.single i (e j)
    have hd₀ : e = d₀ + Finsupp.single i (d₀ j) :=
      Finsupp.eq_tsub_single_apply_add_single_apply hij hji
    rw [finsum_eq_single _ d₀]
    · conv_lhs => simp only [hd₀, ↓reduceIte]
    · intro d hd; split_ifs with heq
      · exfalso; apply hd
        dsimp only [d₀]; rw [heq]; exact (d.add_single_apply_tsub_single_apply hij).symm
      · rfl
  · refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    split_ifs with heq
    · exfalso; apply hji
      simpa only [heq] using d.apply_le_add_single_apply hij
    · rfl

private theorem coeff_monomialChartSubst_add_single [DecidableEq σ] {i j : σ} (hij : i ≠ j)
    (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff (d + Finsupp.single i (d j)) (monomialChartSubst i j f) = coeff d f := by
  rw [coeff_monomialChartSubst hij]
  split_ifs with hle
  · rw [d.add_single_apply_tsub_single_apply hij]
  · exact absurd (d.apply_le_add_single_apply hij) hle

/-- For `i ≠ j`, the elementary blow-up substitution `monomialChartSubst i j` is injective. -/
theorem monomialChartSubst_injective [DecidableEq σ] {i j : σ} (hij : i ≠ j) :
    Function.Injective (monomialChartSubst (R := R) i j) := by
  intro f g h; ext d
  have h1 := congrArg (coeff (d + Finsupp.single i (d j))) h
  rwa [coeff_monomialChartSubst_add_single hij, coeff_monomialChartSubst_add_single hij] at h1

/-- Pulling `weightedOrder w` back along `X j ↦ X i * X j` (`i ≠ j`) adds `w i` to `w j`. -/
@[simp]
theorem weightedOrder_monomialChartSubst [DecidableEq σ] {i j : σ} (hij : i ≠ j) (w : σ → ℕ)
    (f : MvPowerSeries σ R) :
    (monomialChartSubst i j f).weightedOrder w =
      f.weightedOrder (Function.update w j (w i + w j)) := by
  let w' := Function.update w j (w i + w j)
  refine le_antisymm (le_weightedOrder w' fun d hd ↦ ?_) (le_weightedOrder w fun e he ↦ ?_)
  · let e := d + Finsupp.single i (d j)
    rw [← coeff_monomialChartSubst_add_single hij f d]
    exact coeff_eq_zero_of_lt_weightedOrder w (by
      simpa [e, w', Finsupp.weight_add_single_apply_eq_weight_update] using hd)
  · rw [coeff_monomialChartSubst hij]
    split_ifs with hji
    · refine coeff_eq_zero_of_lt_weightedOrder w' ?_
      have he' := Finsupp.eq_tsub_single_apply_add_single_apply hij hji
      rwa [← Finsupp.weight_add_single_apply_eq_weight_update, ← he']
    · rfl

/-- Composition of a list `l` of substitutions `monomialChartSubst p.1 p.2`, with
`monomialChartSubstList (p :: l) = (monomialChartSubstList l).comp (monomialChartSubst p.1 p.2)`
so the head substitution `p` is applied first (`[p₁, p₂]` evaluates as `s_{p₂} ∘ s_{p₁}`). -/
noncomputable def monomialChartSubstList [DecidableEq σ] (l : List (σ × σ)) :
    MvPowerSeries σ R →ₐ[R] MvPowerSeries σ R :=
  l.foldr (fun p φ ↦ φ.comp (monomialChartSubst p.1 p.2)) (AlgHom.id R _)

/-- The empty list of chart substitutions is the identity algebra endomorphism. -/
@[simp] theorem monomialChartSubstList_nil [DecidableEq σ] :
    monomialChartSubstList (σ := σ) (R := R) [] = AlgHom.id R _ := by
  simp [monomialChartSubstList]

/-- Prepending `p` to a list of chart substitutions applies `monomialChartSubst p.1 p.2` first. -/
@[simp] theorem monomialChartSubstList_cons [DecidableEq σ] (p : σ × σ) (l : List (σ × σ)) :
    monomialChartSubstList (R := R) (p :: l) =
      (monomialChartSubstList l).comp (monomialChartSubst p.1 p.2) := by
  simp [monomialChartSubstList]

end TauCeti
