/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Order
public import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Natural coefficients of formal Euler and geometric quotients

This file proves the two formal all-degree coefficient statements from the
`CertifiedModularFunctionComputation` roadmap.  It does not assert analytic convergence or
identify any formal series with an actual modular function.
-/

public section

open PowerSeries
open scoped BigOperators PowerSeries.WithPiTopology

namespace TauCeti.CertifiedModularFunctionComputation

noncomputable section

/-- Every coefficient of an integer power series is the cast of a natural number. -/
def HasNaturalCoefficients (F : PowerSeries ℤ) : Prop :=
  ∀ n : ℕ, ∃ m : ℕ, PowerSeries.coeff n F = (m : ℤ)

private theorem hasNaturalCoefficients_one :
    HasNaturalCoefficients (1 : PowerSeries ℤ) := by
  intro n
  refine ⟨if n = 0 then 1 else 0, ?_⟩
  simp [PowerSeries.coeff_one]

private theorem HasNaturalCoefficients.mul {F G : PowerSeries ℤ}
    (hF : HasNaturalCoefficients F) (hG : HasNaturalCoefficients G) :
    HasNaturalCoefficients (F * G) := by
  intro n
  let a : ℕ → ℕ := fun k => Classical.choose (hF k)
  let c : ℕ → ℕ := fun k => Classical.choose (hG k)
  have ha (k : ℕ) : PowerSeries.coeff k F = (a k : ℤ) := Classical.choose_spec (hF k)
  have hc (k : ℕ) : PowerSeries.coeff k G = (c k : ℤ) := Classical.choose_spec (hG k)
  refine ⟨∑ p ∈ Finset.antidiagonal n, a p.1 * c p.2, ?_⟩
  rw [PowerSeries.coeff_mul]
  push_cast
  exact Finset.sum_congr rfl fun p _ => by rw [ha, hc]

private theorem map_nat_hasNaturalCoefficients (F : PowerSeries ℕ) :
    HasNaturalCoefficients (F.map (Nat.castRingHom ℤ)) := by
  intro n
  exact ⟨PowerSeries.coeff n F, by simp⟩

/-- The native colored-partition series with `b m` colors at positive weight `m`. -/
def coloredEulerSeries (b : ℕ → ℕ) : PowerSeries ℤ :=
  Nat.Partition.genFun fun m l => (Nat.multichoose (b m) l : ℤ)

/-- Native partition generating functions supply the all-positive-weight product. -/
theorem hasProd_coloredEulerSeries (b : ℕ → ℕ) :
    HasProd
      (fun i => 1 + ∑' j,
        (Nat.multichoose (b (i + 1)) (j + 1) : ℤ) •
          (PowerSeries.X : PowerSeries ℤ) ^ ((i + 1) * (j + 1)))
      (coloredEulerSeries b) :=
  Nat.Partition.hasProd_genFun fun m l => (Nat.multichoose (b m) l : ℤ)

/-- The `d`-colored inverse factor at the positive weight `m`. -/
def coloredEulerFactor (d m : ℕ) (hm : m ≠ 0) : PowerSeries ℤ :=
  PowerSeries.expand m hm (PowerSeries.invOneSubPow ℤ d).val

private theorem coloredEulerFactor_hasNaturalCoefficients (d m : ℕ) (hm : m ≠ 0) :
    HasNaturalCoefficients (coloredEulerFactor d m hm) := by
  intro n
  rw [coloredEulerFactor, PowerSeries.coeff_expand]
  split_ifs with hmn
  · cases d with
    | zero =>
        refine ⟨if n = 0 then 1 else 0, ?_⟩
        rcases hmn with ⟨k, rfl⟩
        cases k with
        | zero => simp [PowerSeries.invOneSubPow_zero]
        | succ k =>
            simp [PowerSeries.invOneSubPow_zero, hm]
    | succ d =>
        refine ⟨Nat.choose (d + n / m) d, ?_⟩
        rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
        simp
  · exact ⟨0, by simp⟩

private theorem coloredEulerFactor_mul_denominator (d m : ℕ) (hm : m ≠ 0) :
    coloredEulerFactor d m hm *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ m) ^ d = 1 := by
  rw [coloredEulerFactor]
  have hexpand :
      PowerSeries.expand m hm (PowerSeries.invOneSubPow ℤ d).inv =
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ m) ^ d := by
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, map_pow, map_sub,
      map_one, PowerSeries.expand_X]
  calc
    PowerSeries.expand m hm (PowerSeries.invOneSubPow ℤ d).val *
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ m) ^ d =
        PowerSeries.expand m hm (PowerSeries.invOneSubPow ℤ d).val *
          PowerSeries.expand m hm (PowerSeries.invOneSubPow ℤ d).inv := by
            rw [hexpand]
    _ = PowerSeries.expand m hm
          ((PowerSeries.invOneSubPow ℤ d).val *
            (PowerSeries.invOneSubPow ℤ d).inv) := by rw [map_mul]
    _ = 1 := by rw [(PowerSeries.invOneSubPow ℤ d).val_inv, map_one]

/-- The finite denominator at positive weights `1` through `N`. -/
@[expose]
def finiteEulerDenominator (b : ℕ → ℕ) (N : ℕ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.range N,
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) ^ (b (m + 1))

/-- The explicit natural-coefficient inverse of a finite Euler denominator. -/
def finiteEulerInverse (b : ℕ → ℕ) (N : ℕ) : PowerSeries ℤ :=
  ∏ m ∈ Finset.range N,
    coloredEulerFactor (b (m + 1)) (m + 1) (Nat.succ_ne_zero m)

private theorem finiteEulerInverse_hasNaturalCoefficients (b : ℕ → ℕ) (N : ℕ) :
    HasNaturalCoefficients (finiteEulerInverse b N) := by
  classical
  unfold finiteEulerInverse
  induction Finset.range N using Finset.induction_on with
  | empty => simpa using hasNaturalCoefficients_one
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact (coloredEulerFactor_hasNaturalCoefficients
        (b (a + 1)) (a + 1) (Nat.succ_ne_zero a)).mul ih

private theorem finiteEulerInverse_mul_denominator (b : ℕ → ℕ) (N : ℕ) :
    finiteEulerInverse b N * finiteEulerDenominator b N = 1 := by
  classical
  simp only [finiteEulerInverse, finiteEulerDenominator, ← Finset.prod_mul_distrib]
  simp [coloredEulerFactor_mul_denominator]

private theorem finiteEulerDenominator_constantCoeff (b : ℕ → ℕ) (N : ℕ) :
    PowerSeries.constantCoeff (finiteEulerDenominator b N) = 1 := by
  simp [finiteEulerDenominator]

/-- Every coefficient of a stabilized colored Euler inverse is natural. -/
theorem natural_coefficients_of_colored_euler_product
    (b : ℕ → ℕ) (C : PowerSeries ℤ)
    (hC : ∀ N n : ℕ, n ≤ N →
      PowerSeries.coeff n (C * finiteEulerDenominator b N) =
        (if n = 0 then (1 : ℤ) else 0)) :
    PowerSeries.constantCoeff C = 1 ∧
      ∀ n : ℕ, ∃ m : ℕ, PowerSeries.coeff n C = (m : ℤ) := by
  constructor
  · simpa [finiteEulerDenominator] using hC 0 0 le_rfl
  · intro n
    let I := finiteEulerInverse b n
    let D := finiteEulerDenominator b n
    obtain ⟨m, hm⟩ := finiteEulerInverse_hasNaturalCoefficients b n n
    refine ⟨m, ?_⟩
    rw [← hm]
    have hID : I * D = 1 := finiteEulerInverse_mul_denominator b n
    have hzero : ∀ k < n + 1, PowerSeries.coeff k ((C - I) * D) = 0 := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp hk
      rw [sub_mul, map_sub, hC n k hkn, hID]
      simp
    have hordProd : (n + 1 : ℕ∞) ≤ PowerSeries.order ((C - I) * D) :=
      PowerSeries.nat_le_order _ _ hzero
    have hDorder : PowerSeries.order D = 0 := by
      apply PowerSeries.order_eq_nat.mpr
      constructor
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
        have hc : PowerSeries.constantCoeff D = 1 :=
          finiteEulerDenominator_constantCoeff b n
        rw [hc]
        exact one_ne_zero
      · omega
    rw [PowerSeries.order_mul, hDorder, add_zero] at hordProd
    have hnlt : (n : ℕ∞) < PowerSeries.order (C - I) :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) hordProd
    have hnzero := PowerSeries.coeff_of_lt_order n hnlt
    exact sub_eq_zero.mp hnzero

/-- A natural numerator over `1-B` has natural coefficients at every degree. -/
theorem natural_coefficients_of_positive_geometric_denominator
    (A B : PowerSeries ℕ) (hB : PowerSeries.constantCoeff B = 0)
    (C : PowerSeries ℤ)
    (hC : C * (1 - B.map (Nat.castRingHom ℤ)) = A.map (Nat.castRingHom ℤ))
    (n : ℕ) :
    ∃ m : ℕ, PowerSeries.coeff n C = (m : ℤ) := by
  let Bz : PowerSeries ℤ := B.map (Nat.castRingHom ℤ)
  let Gz : PowerSeries ℤ := (PowerSeries.mk (1 : ℕ → ℤ)).subst Bz
  have hBz : PowerSeries.constantCoeff Bz = 0 := by
    dsimp [Bz]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hB, map_zero]
  have hsubst : PowerSeries.HasSubst Bz :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hBz
  have hgeom : Gz * (1 - Bz) = 1 := by
    dsimp [Gz]
    rw [← PowerSeries.coe_substAlgHom hsubst]
    have h := congrArg (PowerSeries.substAlgHom hsubst)
      (PowerSeries.mk_one_mul_one_sub_eq_one ℤ)
    simpa [PowerSeries.substAlgHom_X] using h
  have hGz : HasNaturalCoefficients Gz := by
    intro e
    have hf := PowerSeries.coeff_subst_finite' hsubst
      (PowerSeries.mk (1 : ℕ → ℤ)) e
    let s := hf.toFinset
    refine ⟨∑ d ∈ s, PowerSeries.coeff e (B ^ d), ?_⟩
    dsimp [Gz]
    rw [PowerSeries.coeff_subst' hsubst, finsum_eq_sum _ hf]
    push_cast
    exact Finset.sum_congr rfl fun d _ => by
      simp [Bz, ← map_pow]
  have hCz : C * (1 - Bz) = A.map (Nat.castRingHom ℤ) := by
    simpa [Bz] using hC
  have hCeq : C = A.map (Nat.castRingHom ℤ) * Gz := by
    calc
      C = C * 1 := by simp
      _ = C * ((1 - Bz) * Gz) := by
        rw [mul_comm (1 - Bz) Gz, hgeom]
      _ = (C * (1 - Bz)) * Gz := by rw [mul_assoc]
      _ = A.map (Nat.castRingHom ℤ) * Gz := by rw [hCz]
  rw [hCeq]
  exact (map_nat_hasNaturalCoefficients A).mul hGz n

end

end TauCeti.CertifiedModularFunctionComputation
