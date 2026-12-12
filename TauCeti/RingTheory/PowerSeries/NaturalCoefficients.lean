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

private theorem mk_multichoose_eq_invOneSubPow (d : ℕ) :
    PowerSeries.mk (fun n => (Nat.multichoose d n : ℤ)) =
      (PowerSeries.invOneSubPow ℤ d).val := by
  cases d with
  | zero =>
      ext n
      cases n with
      | zero => simp [PowerSeries.invOneSubPow_zero]
      | succ n => simp [PowerSeries.invOneSubPow_zero]
  | succ d =>
      rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
      ext n
      simp only [PowerSeries.coeff_mk, Nat.multichoose_eq]
      rw [show d + 1 + n - 1 = d + n by omega, Nat.choose_symm_add]

private theorem coloredEulerFactor_series (d m : ℕ) (hm : m ≠ 0) :
    1 + ∑' j, (Nat.multichoose d (j + 1) : ℤ) •
        (PowerSeries.X : PowerSeries ℤ) ^ (m * (j + 1)) =
      PowerSeries.expand m hm (PowerSeries.invOneSubPow ℤ d).val := by
  have hs : Summable (fun j => (Nat.multichoose d (j + 1) : ℤ) •
      (PowerSeries.X : PowerSeries ℤ) ^ (m * (j + 1))) :=
    Nat.Partition.summable_genFun_term'
      (fun _ l => (Nat.multichoose d l : ℤ)) hm
  ext n
  rw [map_add, hs.map_tsum _ (PowerSeries.WithPiTopology.continuous_coeff ℤ n),
    PowerSeries.coeff_expand]
  split_ifs with hmn
  · rcases hmn with ⟨k, rfl⟩
    cases k with
    | zero =>
        cases d <;>
          simp [PowerSeries.invOneSubPow_zero,
            PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, hm]
    | succ k =>
        rw [tsum_eq_single k]
        · rw [← mk_multichoose_eq_invOneSubPow]
          simp [hm]
        · intro j hj
          have hne : m * (k + 1) ≠ m * (j + 1) := by
            intro h
            apply hj
            exact Nat.add_right_cancel (Nat.mul_left_cancel (Nat.pos_of_ne_zero hm) h.symm)
          simp [hne]
  · have hn : n ≠ 0 := by
      intro h
      apply hmn
      exact h ▸ dvd_zero m
    have hne (j : ℕ) : n ≠ m * (j + 1) := by
      intro h
      apply hmn
      exact ⟨j + 1, h⟩
    simp [hn, hne]

/-- The `d`-colored inverse factor at the positive weight `m`. -/
def coloredEulerFactor (d m : ℕ) (hm : m ≠ 0) : PowerSeries ℤ :=
  PowerSeries.expand m hm (PowerSeries.invOneSubPow ℤ d).val


private theorem hasProd_coloredEulerFactors (b : ℕ → ℕ) :
    HasProd
      (fun i => coloredEulerFactor (b (i + 1)) (i + 1) (Nat.succ_ne_zero i))
      (coloredEulerSeries b) := by
  convert hasProd_coloredEulerSeries b using 1
  funext i
  simpa [coloredEulerFactor] using
    (coloredEulerFactor_series (b (i + 1)) (i + 1) (Nat.succ_ne_zero i)).symm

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


private theorem coloredEulerFactor_sub_one_order (d m : ℕ) (hm : m ≠ 0) :
    (m : ℕ∞) ≤ PowerSeries.order (coloredEulerFactor d m hm - 1) := by
  apply PowerSeries.nat_le_order
  intro n hn
  rw [map_sub, coloredEulerFactor, PowerSeries.coeff_expand]
  split_ifs with hmn
  · rcases hmn with ⟨k, rfl⟩
    have hk : k = 0 := by
      have hmk0 : m * k = 0 := Nat.eq_zero_of_dvd_of_lt ⟨k, rfl⟩ hn
      exact (Nat.mul_eq_zero.mp hmk0).resolve_left hm
    subst k
    cases d <;>
      simp [PowerSeries.invOneSubPow_zero,
        PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  · have hn0 : n ≠ 0 := by
      intro h
      apply hmn
      exact h ▸ dvd_zero m
    simp [hn0]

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

private theorem coeff_coloredEulerFactors_stabilizes
    (b : ℕ → ℕ) (N n k : ℕ) (hn : n ≤ N) (hk : N ≤ k) :
    PowerSeries.coeff n
        (∏ i ∈ Finset.range k,
          coloredEulerFactor (b (i + 1)) (i + 1) (Nat.succ_ne_zero i)) =
      PowerSeries.coeff n (finiteEulerInverse b N) := by
  let f : ℕ → PowerSeries ℤ := fun i =>
    coloredEulerFactor (b (i + 1)) (i + 1) (Nat.succ_ne_zero i)
  change PowerSeries.coeff n (∏ i ∈ Finset.range k, f i) =
    PowerSeries.coeff n (∏ i ∈ Finset.range N, f i)
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
      have hfactor : ((k + 1 : ℕ) : ℕ∞) ≤
          PowerSeries.order (f k - 1) := by
        simpa [f] using coloredEulerFactor_sub_one_order
          (b (k + 1)) (k + 1) (Nat.succ_ne_zero k)
      have hord : ((k + 1 : ℕ) : ℕ∞) ≤
          PowerSeries.order ((∏ i ∈ Finset.range k, f i) * (f k - 1)) := by
        calc
          ((k + 1 : ℕ) : ℕ∞) = 0 + (k + 1 : ℕ∞) := by simp
          _ ≤ PowerSeries.order (∏ i ∈ Finset.range k, f i) +
              PowerSeries.order (f k - 1) := add_le_add bot_le hfactor
          _ ≤ PowerSeries.order
              ((∏ i ∈ Finset.range k, f i) * (f k - 1)) :=
            PowerSeries.le_order_mul _ _
      have hnlt : (n : ℕ∞) <
          PowerSeries.order ((∏ i ∈ Finset.range k, f i) * (f k - 1)) :=
        lt_of_lt_of_le (by
          exact_mod_cast Nat.lt_succ_of_le (hn.trans hk)) hord
      have hzero := PowerSeries.coeff_of_lt_order n hnlt
      have hid :
          (∏ i ∈ Finset.range (k + 1), f i) -
              (∏ i ∈ Finset.range k, f i) =
            (∏ i ∈ Finset.range k, f i) * (f k - 1) := by
        rw [Finset.prod_range_succ]
        ring
      have hc := congrArg (PowerSeries.coeff n) hid
      rw [map_sub, hzero] at hc
      exact (sub_eq_zero.mp hc).trans ih

private theorem coeff_coloredEulerSeries_eq_finiteEulerInverse
    (b : ℕ → ℕ) (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n (coloredEulerSeries b) =
      PowerSeries.coeff n (finiteEulerInverse b N) := by
  let f : ℕ → PowerSeries ℤ := fun i =>
    coloredEulerFactor (b (i + 1)) (i + 1) (Nat.succ_ne_zero i)
  have hprod : HasProd f (coloredEulerSeries b) := by
    simpa [f] using hasProd_coloredEulerFactors b
  have hlimC :
      Filter.Tendsto
        (fun k => PowerSeries.coeff n (∏ i ∈ Finset.range k, f i))
        Filter.atTop (nhds (PowerSeries.coeff n (coloredEulerSeries b))) :=
    (PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto ℤ
      (fun k => ∏ i ∈ Finset.range k, f i) Filter.atTop
      (coloredEulerSeries b)).mp hprod.tendsto_prod_nat n
  have hlimN :
      Filter.Tendsto
        (fun k => PowerSeries.coeff n (∏ i ∈ Finset.range k, f i))
        Filter.atTop
        (nhds (PowerSeries.coeff n (∏ i ∈ Finset.range N, f i))) :=
    tendsto_atTop_of_eventually_const
      (fun k (hk : k ≥ N) => by
        simpa [f, finiteEulerInverse] using
          coeff_coloredEulerFactors_stabilizes b N n k hn hk)
  simpa [f, finiteEulerInverse] using tendsto_nhds_unique hlimC hlimN

/-- The native colored-partition series is inverse to every denominator prefix
through all coefficients visible in that prefix. -/
theorem coloredEulerSeries_mul_finiteEulerDenominator_coeff
    (b : ℕ → ℕ) (N n : ℕ) (hn : n ≤ N) :
    PowerSeries.coeff n
        (coloredEulerSeries b * finiteEulerDenominator b N) =
      (if n = 0 then (1 : ℤ) else 0) := by
  calc
    PowerSeries.coeff n
        (coloredEulerSeries b * finiteEulerDenominator b N) =
      ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (coloredEulerSeries b) *
          PowerSeries.coeff p.2 (finiteEulerDenominator b N) :=
      PowerSeries.coeff_mul _ _ _
    _ = ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (finiteEulerInverse b N) *
          PowerSeries.coeff p.2 (finiteEulerDenominator b N) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [coeff_coloredEulerSeries_eq_finiteEulerInverse b N p.1]
      rw [Finset.mem_antidiagonal] at hp
      omega
    _ = PowerSeries.coeff n
        (finiteEulerInverse b N * finiteEulerDenominator b N) := by
      rw [PowerSeries.coeff_mul]
    _ = PowerSeries.coeff n (1 : PowerSeries ℤ) := by
      rw [finiteEulerInverse_mul_denominator]
    _ = (if n = 0 then (1 : ℤ) else 0) := by
      simp [PowerSeries.coeff_one]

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


/-- The native colored-partition series satisfies the all-degree natural-coefficient criterion. -/
theorem natural_coefficients_coloredEulerSeries (b : ℕ → ℕ) :
    PowerSeries.constantCoeff (coloredEulerSeries b) = 1 ∧
      ∀ n : ℕ, ∃ m : ℕ,
        PowerSeries.coeff n (coloredEulerSeries b) = (m : ℤ) :=
  natural_coefficients_of_colored_euler_product b (coloredEulerSeries b)
    (coloredEulerSeries_mul_finiteEulerDenominator_coeff b)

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
