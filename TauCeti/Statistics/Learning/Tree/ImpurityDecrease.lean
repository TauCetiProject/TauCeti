/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Impurity decrease for decision tree splits and categorical split optimality

Splitting a decision tree node with class proportions `q = pL • qL + pR • qR` into children
`qL`, `qR` with weights `pL, pR > 0` (`pL + pR = 1`) changes a node impurity `φ` by
`φ (pL • qL + pR • qR) - pL * φ qL - pR * φ qR`.

* **Impurity decrease** (Breiman–Friedman–Olshen–Stone, Proposition 4.4): nonnegative whenever `φ`
  is concave on the probability simplex, and vanishing iff `qL = qR` (equivalently both children
  match the parent) whenever `φ` is strictly concave and `pL, pR > 0`.
* **Standard impurities**: `giniImpurity` (`1 - ∑ j, q j ^ 2`) and `entropyImpurity`
  (`∑ j, Real.negMulLog (q j)`) are strictly concave on the simplex; `misclassificationImpurity`
  (`1 - max_j q j`) is concave on the simplex but not strictly concave for two or more classes.
* **Categorical split optimality** (Breiman–Friedman–Olshen–Stone, Theorem 4.5): for two classes,
  `L` categories ordered by nondecreasing class-one proportion `r`, and any `ψ` concave on `[0, 1]`
  (neither strict concavity nor symmetry of `ψ` is required), every proper split is dominated by a
  proper initial segment `Finset.Iio k`, reducing the search from `2 ^ (L - 1) - 1` bipartitions
  to at most `L - 1` initial segments.

The proof of Theorem 4.5 uses joint concavity of the perspective function
`(u, v) ↦ if u = 0 then 0 else u * ψ (v / u)` on `0 ≤ v ≤ u` together with an Abel-summation
lower envelope for `M_L(S)` applied to both `S` and `Sᶜ`.

## Main definitions

* `TauCeti.giniImpurity`, `TauCeti.entropyImpurity`, `TauCeti.misclassificationImpurity`: standard
  decision-tree impurities on class-proportion vectors.
* `TauCeti.binaryImpurity`, `TauCeti.categoricalSplitImpurityDecrease`: two-class restriction and
  impurity decrease of a binary split `S` of weighted categories.

## Main results

* `TauCeti.impurityDecrease_nonneg_of_concaveOn`,
  `TauCeti.impurityDecrease_pos_of_strictConcaveOn`,
  `TauCeti.impurityDecrease_eq_zero_iff_of_strictConcaveOn`, `TauCeti.impurityDecrease_nonneg`.
* `TauCeti.strictConcaveOn_giniImpurity`, `TauCeti.strictConcaveOn_entropyImpurity`,
  `TauCeti.concaveOn_misclassificationImpurity`,
  `TauCeti.not_strictConcaveOn_misclassificationImpurity`.
* `TauCeti.exists_Iio_categoricalSplitImpurityDecrease_ge`,
  `TauCeti.exists_optimal_categoricalSplit_Iio`,
  `TauCeti.exists_optimal_categoricalSplit_Iio_of_pos`.

## References

* L. Breiman, J. H. Friedman, R. A. Olshen and C. J. Stone, *Classification and Regression Trees*,
  Wadsworth, 1984, Chapter 4, Proposition 4.4, p. 100, and Theorem 4.5, p. 101.
-/

public section

noncomputable section

open Finset Set

namespace TauCeti

/-! ### Impurity decrease for concave and strictly concave functions -/

section GeneralImpurity

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- For `φ` concave on `s`, the impurity decrease of splitting `pL • qL + pR • qR` into
`qL, qR ∈ s` with weights `pL, pR ≥ 0` (`pL + pR = 1`) is nonnegative. -/
theorem impurityDecrease_nonneg_of_concaveOn {s : Set E} {φ : E → ℝ} (hφ : ConcaveOn ℝ s φ)
    {qL qR : E} (hqL : qL ∈ s) (hqR : qR ∈ s) {pL pR : ℝ} (hpL : 0 ≤ pL) (hpR : 0 ≤ pR)
    (hp : pL + pR = 1) : 0 ≤ φ (pL • qL + pR • qR) - pL * φ qL - pR * φ qR := by
  have h := hφ.right hqL hqR hpL hpR hp; simp only [smul_eq_mul] at h; linarith

/-- For `φ` strictly concave on `s`, splitting into distinct `qL, qR ∈ s` with strictly positive
weights `pL, pR > 0` (`pL + pR = 1`) yields a strictly positive impurity decrease. -/
theorem impurityDecrease_pos_of_strictConcaveOn {s : Set E} {φ : E → ℝ}
    (hφ : StrictConcaveOn ℝ s φ) {qL qR : E} (hqL : qL ∈ s) (hqR : qR ∈ s) (hne : qL ≠ qR)
    {pL pR : ℝ} (hpL : 0 < pL) (hpR : 0 < pR) (hp : pL + pR = 1) :
    0 < φ (pL • qL + pR • qR) - pL * φ qL - pR * φ qR := by
  have h := hφ.right hqL hqR hne hpL hpR hp; simp only [smul_eq_mul] at h; linarith

/-- For `φ` strictly concave on `s` and `pL, pR > 0` (`pL + pR = 1`), the impurity decrease
vanishes if and only if `qL = qR`. -/
theorem impurityDecrease_eq_zero_iff_of_strictConcaveOn {s : Set E} {φ : E → ℝ}
    (hφ : StrictConcaveOn ℝ s φ) {qL qR : E} (hqL : qL ∈ s) (hqR : qR ∈ s) {pL pR : ℝ}
    (hpL : 0 < pL) (hpR : 0 < pR) (hp : pL + pR = 1) :
    φ (pL • qL + pR • qR) - pL * φ qL - pR * φ qR = 0 ↔ qL = qR := by
  refine ⟨fun hzero ↦ by_contra fun hne ↦ ?_, ?_⟩
  · linarith [impurityDecrease_pos_of_strictConcaveOn hφ hqL hqR hne hpL hpR hp]
  · rintro rfl; rw [← add_smul, hp, one_smul]
    calc φ qL - pL * φ qL - pR * φ qL = (1 - (pL + pR)) * φ qL := by ring
      _ = 0 := by rw [hp]; ring

/-- **Impurity decrease** (Breiman–Friedman–Olshen–Stone, Proposition 4.4): for `φ` strictly
concave on the probability simplex, child class proportions `qL`, `qR` and split proportions
`pL, pR > 0` with `pL + pR = 1`, the decrease `φ (pL • qL + pR • qR) - pL * φ qL - pR * φ qR` is
nonnegative and vanishes if and only if `qL = qR`. -/
theorem impurityDecrease_nonneg {ι : Type*} [Fintype ι] (φ : (ι → ℝ) → ℝ)
    (hφ : StrictConcaveOn ℝ {q | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1} φ) (qL qR : ι → ℝ)
    (hqL0 : ∀ j, 0 ≤ qL j) (hqL1 : ∑ j, qL j = 1) (hqR0 : ∀ j, 0 ≤ qR j) (hqR1 : ∑ j, qR j = 1)
    (pL pR : ℝ) (hpL : 0 < pL) (hpR : 0 < pR) (hp : pL + pR = 1) :
    0 ≤ φ (pL • qL + pR • qR) - pL * φ qL - pR * φ qR ∧
      (φ (pL • qL + pR • qR) - pL * φ qL - pR * φ qR = 0 ↔ qL = qR) :=
  ⟨impurityDecrease_nonneg_of_concaveOn hφ.concaveOn ⟨hqL0, hqL1⟩ ⟨hqR0, hqR1⟩ hpL.le hpR.le hp,
    impurityDecrease_eq_zero_iff_of_strictConcaveOn hφ ⟨hqL0, hqL1⟩ ⟨hqR0, hqR1⟩ hpL hpR hp⟩

/-- When `pL + pR = 1`, equality of the children `qL = qR` is equivalent to both children agreeing
with the parent `pL • qL + pR • qR`. -/
theorem eq_iff_eq_convex_combo {qL qR : E} {pL pR : ℝ} (hp : pL + pR = 1) :
    qL = qR ↔ qL = pL • qL + pR • qR ∧ qR = pL • qL + pR • qR := by
  refine ⟨?_, fun ⟨hL, hR⟩ ↦ hL.trans hR.symm⟩
  rintro rfl; rw [← add_smul, hp, one_smul]; exact ⟨rfl, rfl⟩

end GeneralImpurity

/-! ### Standard impurity functions: Gini, entropy, and misclassification rate -/

section StandardImpurities

variable {ι : Type*} [Fintype ι]

private theorem convex_simplex : Convex ℝ {q : ι → ℝ | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1} := by
  rintro q₁ ⟨hq₁0, hq₁1⟩ q₂ ⟨hq₂0, hq₂1⟩ a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hq₁0 j)) (mul_nonneg hb (hq₂0 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hq₁1, hq₂1, mul_one, hab]

/-- The **Gini impurity** `1 - ∑ j, q j ^ 2` of a class-proportion vector `q`. -/
def giniImpurity (q : ι → ℝ) : ℝ := 1 - ∑ j, q j ^ 2

/-- Closed-form impurity decrease for the Gini index when `pL + pR = 1`. -/
theorem giniImpurity_decrease (qL qR : ι → ℝ) {pL pR : ℝ} (hp : pL + pR = 1) :
    giniImpurity (pL • qL + pR • qR) - pL * giniImpurity qL - pR * giniImpurity qR =
      pL * pR * ∑ j, (qL j - qR j) ^ 2 := by
  have hpR : pR = 1 - pL := by linarith
  simp only [giniImpurity, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rw [Finset.mul_sum]
  calc 1 - ∑ j, (pL * qL j + pR * qR j) ^ 2 - pL * (1 - ∑ j, qL j ^ 2) - pR * (1 - ∑ j, qR j ^ 2)
      = (1 - pL - pR) + ∑ j, (pL * qL j ^ 2 + pR * qR j ^ 2 - (pL * qL j + pR * qR j) ^ 2) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    _ = ∑ j, pL * pR * (qL j - qR j) ^ 2 := by
        rw [show 1 - pL - pR = 0 by linarith, zero_add]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hpR]; ring

/-- The Gini impurity is strictly concave on the entire vector space `ι → ℝ`. -/
theorem strictConcaveOn_giniImpurity_univ :
    StrictConcaveOn ℝ (univ : Set (ι → ℝ)) giniImpurity := by
  refine ⟨convex_univ, fun qL _ qR _ hne pL pR hpL hpR hp ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  have hpos : 0 < pL * pR * ∑ j, (qL j - qR j) ^ 2 := mul_pos (mul_pos hpL hpR) <|
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hj₀)⟩
  simp only [smul_eq_mul]; linarith [giniImpurity_decrease qL qR hp]

/-- The Gini impurity is strictly concave on the probability simplex. -/
theorem strictConcaveOn_giniImpurity :
    StrictConcaveOn ℝ {q : ι → ℝ | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1} giniImpurity :=
  strictConcaveOn_giniImpurity_univ.subset (subset_univ _) convex_simplex

/-- The **Shannon entropy impurity** `∑ j, Real.negMulLog (q j)` of a class-proportion vector `q`
(using the convention `0 * log 0 = 0`). -/
def entropyImpurity (q : ι → ℝ) : ℝ := ∑ j, Real.negMulLog (q j)

/-- The Shannon entropy impurity equals `-∑ j, q j * Real.log (q j)`. -/
theorem entropyImpurity_eq_neg_sum_mul_log (q : ι → ℝ) :
    entropyImpurity q = -∑ j, q j * Real.log (q j) := by
  simp only [entropyImpurity, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]

/-- The Shannon entropy impurity is strictly concave on the nonnegative orthant. -/
theorem strictConcaveOn_entropyImpurity_nonneg :
    StrictConcaveOn ℝ {q : ι → ℝ | ∀ j, 0 ≤ q j} entropyImpurity := by
  refine ⟨fun _ h₁ _ h₂ _ _ ha hb _ j ↦
    add_nonneg (mul_nonneg ha (h₁ j)) (mul_nonneg hb (h₂ j)), ?_⟩
  intro qL hqL qR hqR hne pL pR hpL hpR hp
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  simp only [entropyImpurity, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.right (hqL j) (hqR j) hpL.le hpR.le hp
  · simpa only [smul_eq_mul] using Real.strictConcaveOn_negMulLog.right (hqL j₀) (hqR j₀) hj₀
      hpL hpR hp

/-- The Shannon entropy impurity is strictly concave on the probability simplex. -/
theorem strictConcaveOn_entropyImpurity :
    StrictConcaveOn ℝ {q : ι → ℝ | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1} entropyImpurity :=
  strictConcaveOn_entropyImpurity_nonneg.subset (fun _ h ↦ h.left) convex_simplex

/-- The **misclassification impurity** `1 - max_j q j` of a class-proportion vector `q`. -/
def misclassificationImpurity [Nonempty ι] (q : ι → ℝ) : ℝ :=
  1 - Finset.univ.sup' Finset.univ_nonempty q

/-- The misclassification impurity is concave on the entire vector space `ι → ℝ`. -/
theorem concaveOn_misclassificationImpurity_univ [Nonempty ι] :
    ConcaveOn ℝ (univ : Set (ι → ℝ)) misclassificationImpurity := by
  refine ⟨convex_univ, fun qL _ qR _ pL pR hpL hpR hp ↦ ?_⟩
  have hsup : Finset.univ.sup' Finset.univ_nonempty (pL • qL + pR • qR) ≤
      pL * Finset.univ.sup' Finset.univ_nonempty qL +
        pR * Finset.univ.sup' Finset.univ_nonempty qR :=
    Finset.sup'_le _ _ fun j hj ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (Finset.le_sup' qL hj) hpL)
        (mul_le_mul_of_nonneg_left (Finset.le_sup' qR hj) hpR)
  simp only [misclassificationImpurity, smul_eq_mul]; linarith

/-- The misclassification impurity is concave on the probability simplex. -/
theorem concaveOn_misclassificationImpurity [Nonempty ι] :
    ConcaveOn ℝ {q : ι → ℝ | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1} misclassificationImpurity :=
  concaveOn_misclassificationImpurity_univ.subset (subset_univ _) convex_simplex

private theorem twoPoint_simplex_and_sup [Nonempty ι] [DecidableEq ι] {a b : ι} (hab : a ≠ b)
    {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1) :
    let q : ι → ℝ := fun j ↦ if j = a then t else if j = b then 1 - t else 0
    q ∈ {q : ι → ℝ | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1} ∧
      Finset.univ.sup' Finset.univ_nonempty q = t := by
  dsimp only
  refine ⟨⟨fun j ↦ by dsimp only; split_ifs <;> linarith, ?_⟩,
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ by split_ifs <;> linarith) ?_⟩
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.sum_eq_zero fun j hj ↦ by
        simp only [Finset.mem_erase] at hj; simp only [hj.left, hj.right.left, ↓reduceIte]]
    simp only [↓reduceIte, hab.symm]; ring
  · simpa only [↓reduceIte] using
      Finset.le_sup' (fun j : ι ↦ if j = a then t else if j = b then 1 - t else 0)
        (Finset.mem_univ a)

/-- For two or more classes, the misclassification impurity is not strictly concave on the
probability simplex: distinct children with the same majority class give zero decrease. -/
theorem not_strictConcaveOn_misclassificationImpurity [Nonempty ι] (hcard : 2 ≤ Fintype.card ι) :
    ¬ StrictConcaveOn ℝ {q : ι → ℝ | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1} misclassificationImpurity := by
  classical
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let f : ℝ → ι → ℝ := fun t j ↦ if j = a then t else if j = b then 1 - t else 0
  obtain ⟨hqL, hsupL⟩ := twoPoint_simplex_and_sup hab (t := 9 / 10) (by norm_num) (by norm_num)
  obtain ⟨hqR, hsupR⟩ := twoPoint_simplex_and_sup hab (t := 6 / 10) (by norm_num) (by norm_num)
  obtain ⟨_, hsupM'⟩ := twoPoint_simplex_and_sup hab (t := 3 / 4) (by norm_num) (by norm_num)
  have hne : f (9 / 10) ≠ f (6 / 10) := fun h ↦ by
    have := congrFun h a; simp only [f, ↓reduceIte] at this; norm_num at this
  have hmid : (1 / 2 : ℝ) • f (9 / 10) + (1 / 2 : ℝ) • f (6 / 10) = f (3 / 4) := by
    ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f]; split_ifs <;> norm_num
  intro hsc
  have hlt := hsc.right (x := f (9 / 10)) (y := f (6 / 10)) hqL hqR hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [misclassificationImpurity, smul_eq_mul, hmid, f, hsupL, hsupR, hsupM'] at hlt
  linarith

end StandardImpurities

/-! ### Binary restriction and categorical split optimality -/

section BinaryRestriction

/-- Restriction of a two-class simplex impurity `φ : (Fin 2 → ℝ) → ℝ` to the class-one proportion
`t ∈ [0, 1]`, defined by `t ↦ φ ![t, 1 - t]`. -/
def binaryImpurity (φ : (Fin 2 → ℝ) → ℝ) (t : ℝ) : ℝ := φ ![t, 1 - t]

private theorem vec_mem_simplex {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (![t, 1 - t] : Fin 2 → ℝ) ∈ {q : Fin 2 → ℝ | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1} := by
  refine ⟨Fin.forall_fin_two.mpr ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ⟨ht.left, by linarith [ht.right]⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

private theorem vec_convex_combo (a b t₁ t₂ : ℝ) (hab : a + b = 1) :
    a • (![t₁, 1 - t₁] : Fin 2 → ℝ) + b • (![t₂, 1 - t₂] : Fin 2 → ℝ) =
      ![a * t₁ + b * t₂, 1 - (a * t₁ + b * t₂)] := by
  ext j; fin_cases j <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta,
    Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linarith

/-- If `φ` is concave on the two-class simplex, then `binaryImpurity φ` is concave on `[0, 1]`. -/
theorem concaveOn_binaryImpurity {φ : (Fin 2 → ℝ) → ℝ}
    (hφ : ConcaveOn ℝ {q : Fin 2 → ℝ | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1} φ) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (binaryImpurity φ) :=
  ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ a b ha hb hab ↦ by
    have h := hφ.right (vec_mem_simplex ht₁) (vec_mem_simplex ht₂) ha hb hab
    rwa [vec_convex_combo a b t₁ t₂ hab] at h⟩

/-- If `φ` is strictly concave on the two-class simplex, then `binaryImpurity φ` is strictly
concave on `[0, 1]`. -/
theorem strictConcaveOn_binaryImpurity {φ : (Fin 2 → ℝ) → ℝ}
    (hφ : StrictConcaveOn ℝ {q : Fin 2 → ℝ | (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1} φ) :
    StrictConcaveOn ℝ (Icc (0 : ℝ) 1) (binaryImpurity φ) :=
  ⟨convex_Icc 0 1, fun t₁ ht₁ t₂ ht₂ hne a b ha hb hab ↦ by
    have hvne : (![t₁, 1 - t₁] : Fin 2 → ℝ) ≠ ![t₂, 1 - t₂] := fun h ↦
      hne (by simpa only [Matrix.cons_val_zero] using congrFun h 0)
    have h := hφ.right (vec_mem_simplex ht₁) (vec_mem_simplex ht₂) hvne ha hb hab
    rwa [vec_convex_combo a b t₁ t₂ hab] at h⟩

/-- For two classes, the Gini impurity reduces to `2 * t * (1 - t)`. -/
theorem binaryImpurity_giniImpurity (t : ℝ) :
    binaryImpurity giniImpurity t = 2 * t * (1 - t) := by
  simp only [binaryImpurity, giniImpurity, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- For two classes, the Shannon entropy impurity reduces to
`Real.negMulLog t + Real.negMulLog (1 - t)`. -/
theorem binaryImpurity_entropyImpurity (t : ℝ) :
    binaryImpurity entropyImpurity t = Real.negMulLog t + Real.negMulLog (1 - t) := by
  simp only [binaryImpurity, entropyImpurity, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- For two classes, the misclassification impurity reduces to `min t (1 - t)`. -/
theorem binaryImpurity_misclassificationImpurity (t : ℝ) :
    binaryImpurity misclassificationImpurity t = min t (1 - t) := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty (![t, 1 - t] : Fin 2 → ℝ) = max t (1 - t) :=
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by
      fin_cases j; exacts [le_max_left _ _, le_max_right _ _]) (max_le
      (by simpa only [Matrix.cons_val_zero] using
        Finset.le_sup' (![t, 1 - t] : Fin 2 → ℝ) (Finset.mem_univ (0 : Fin 2)))
      (by simpa only [Matrix.cons_val_one, Matrix.cons_val_fin_one] using
        Finset.le_sup' (![t, 1 - t] : Fin 2 → ℝ) (Finset.mem_univ (1 : Fin 2))))
  simp only [binaryImpurity, misclassificationImpurity, hsup]
  rcases le_total t (1 - t) with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]

end BinaryRestriction

section CategoricalSplits

/-- The impurity decrease of splitting a finite set of weighted categories (with weights `w` and
class-one proportions `r`) into the left child `S` and right child `Sᶜ`, measured by a two-class
impurity `ψ : ℝ → ℝ`. -/
def categoricalSplitImpurityDecrease {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : ℝ → ℝ)
    (w r : ι → ℝ) (S : Finset ι) : ℝ :=
  let W := ∑ i, w i; let WL := ∑ i ∈ S, w i; let WR := ∑ i ∈ Sᶜ, w i
  ψ ((∑ i, w i * r i) / W) - (WL / W) * ψ ((∑ i ∈ S, w i * r i) / WL) -
    (WR / W) * ψ ((∑ i ∈ Sᶜ, w i * r i) / WR)

/-- Swapping the left and right children leaves the categorical split impurity decrease
unchanged. -/
theorem categoricalSplitImpurityDecrease_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ℝ → ℝ) (w r : ι → ℝ) (S : Finset ι) :
    categoricalSplitImpurityDecrease ψ w r Sᶜ = categoricalSplitImpurityDecrease ψ w r S := by
  simp only [categoricalSplitImpurityDecrease, compl_compl]; ring

/-- For a proper split of weighted categories, `categoricalSplitImpurityDecrease` of
`binaryImpurity φ` agrees with the simplex impurity decrease of `φ`. -/
theorem categoricalSplitImpurityDecrease_binaryImpurity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (Fin 2 → ℝ) → ℝ) {w r : ι → ℝ} {S : Finset ι}
    (hWL : 0 < ∑ i ∈ S, w i) (hWR : ∑ i ∈ S, w i < ∑ i, w i) :
    let W := ∑ i, w i; let WL := ∑ i ∈ S, w i; let WR := ∑ i ∈ Sᶜ, w i
    let qL : Fin 2 → ℝ := ![(∑ i ∈ S, w i * r i) / WL, 1 - (∑ i ∈ S, w i * r i) / WL]
    let qR : Fin 2 → ℝ := ![(∑ i ∈ Sᶜ, w i * r i) / WR, 1 - (∑ i ∈ Sᶜ, w i * r i) / WR]
    categoricalSplitImpurityDecrease (binaryImpurity φ) w r S =
      φ ((WL / W) • qL + (WR / W) • qR) - (WL / W) * φ qL - (WR / W) * φ qR := by
  dsimp only
  have hW : 0 < ∑ i, w i := hWL.trans hWR
  have hp : (∑ i ∈ S, w i) / (∑ i, w i) + (∑ i ∈ Sᶜ, w i) / (∑ i, w i) = 1 := by
    rw [← add_div, Finset.sum_add_sum_compl S w, div_self hW.ne']
  have hWRpos : 0 < ∑ i ∈ Sᶜ, w i := by linarith [Finset.sum_add_sum_compl S w]
  have hq : ((∑ i ∈ S, w i) / (∑ i, w i)) * ((∑ i ∈ S, w i * r i) / (∑ i ∈ S, w i)) +
      ((∑ i ∈ Sᶜ, w i) / (∑ i, w i)) * ((∑ i ∈ Sᶜ, w i * r i) / (∑ i ∈ Sᶜ, w i)) =
      (∑ i, w i * r i) / (∑ i, w i) := by
    field_simp [hWL.ne', hWRpos.ne', hW.ne']
    linarith [Finset.sum_add_sum_compl S fun i ↦ w i * r i]
  simp only [categoricalSplitImpurityDecrease, binaryImpurity, vec_convex_combo _ _ _ _ hp, hq]

/-! #### Perspective-function proof of Breiman–Friedman–Olshen–Stone Theorem 4.5 -/

private def perspective (ψ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.fst = 0 then 0 else p.fst * ψ (p.snd / p.fst)
private def splitRegion (W M : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.snd ∧ p.snd ≤ p.fst ∧ 0 ≤ M - p.snd ∧ M - p.snd ≤ W - p.fst}
private def totalImpurity (ψ : ℝ → ℝ) (W M : ℝ) (p : ℝ × ℝ) : ℝ :=
  perspective ψ p + perspective ψ (W - p.fst, M - p.snd)
private def splitPt {ι : Type*} (w r : ι → ℝ) (S : Finset ι) : ℝ × ℝ :=
  (∑ i ∈ S, w i, ∑ i ∈ S, w i * r i)
private def prefixSet (L k : ℕ) : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦ i.val < k

private theorem perspective_add_le {ψ : ℝ → ℝ} (hψ : ConcaveOn ℝ (Icc (0 : ℝ) 1) ψ)
    {u₁ v₁ u₂ v₂ : ℝ} (h1 : 0 ≤ v₁ ∧ v₁ ≤ u₁) (h2 : 0 ≤ v₂ ∧ v₂ ≤ u₂) :
    perspective ψ (u₁, v₁) + perspective ψ (u₂, v₂) ≤ perspective ψ (u₁ + u₂, v₁ + v₂) := by
  have hu₁ : 0 ≤ u₁ := h1.left.trans h1.right
  have hu₂ : 0 ≤ u₂ := h2.left.trans h2.right
  by_cases h0₁ : u₁ = 0
  · simp [perspective, h0₁, le_antisymm (h0₁ ▸ h1.right) h1.left]
  by_cases h0₂ : u₂ = 0
  · simp [perspective, h0₂, le_antisymm (h0₂ ▸ h2.right) h2.left]
  have hu₁' : 0 < u₁ := lt_of_le_of_ne hu₁ (Ne.symm h0₁)
  have hu₂' : 0 < u₂ := lt_of_le_of_ne hu₂ (Ne.symm h0₂)
  have hu : 0 < u₁ + u₂ := add_pos hu₁' hu₂'
  have hconc := hψ.right ⟨div_nonneg h1.left hu₁, (div_le_one hu₁').mpr h1.right⟩
    ⟨div_nonneg h2.left hu₂, (div_le_one hu₂').mpr h2.right⟩
    (div_nonneg hu₁ hu.le) (div_nonneg hu₂ hu.le) (by rw [← add_div, div_self hu.ne'])
  rw [show (u₁ / (u₁ + u₂)) • (v₁ / u₁) + (u₂ / (u₁ + u₂)) • (v₂ / u₂) =
    (v₁ + v₂) / (u₁ + u₂) by simp only [smul_eq_mul]; field_simp [hu₁'.ne', hu₂'.ne', hu.ne']]
    at hconc
  simp only [smul_eq_mul] at hconc
  have hmul := mul_le_mul_of_nonneg_left hconc hu.le
  rw [show (u₁ + u₂) * (u₁ / (u₁ + u₂) * ψ (v₁ / u₁) + u₂ / (u₁ + u₂) * ψ (v₂ / u₂)) =
    u₁ * ψ (v₁ / u₁) + u₂ * ψ (v₂ / u₂) by field_simp [hu.ne']] at hmul
  simp only [perspective, h0₁, h0₂, hu.ne', ↓reduceIte]; linarith

private theorem perspective_smul {ψ : ℝ → ℝ} (a u v : ℝ) :
    perspective ψ (a * u, a * v) = a * perspective ψ (u, v) := by
  by_cases ha0 : a = 0
  · simp [perspective, ha0]
  by_cases hu0 : u = 0
  · simp [perspective, hu0]
  simp only [perspective, mul_eq_zero, ha0, hu0, or_self, ↓reduceIte,
    mul_div_mul_left _ _ ha0, mul_assoc]

private theorem concaveOn_perspective {ψ : ℝ → ℝ} (hψ : ConcaveOn ℝ (Icc (0 : ℝ) 1) ψ) :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 ≤ p.snd ∧ p.snd ≤ p.fst} (perspective ψ) := by
  refine ⟨fun ⟨_, _⟩ hp₁ ⟨_, _⟩ hp₂ _ _ ha hb _ ↦
    ⟨add_nonneg (mul_nonneg ha hp₁.left) (mul_nonneg hb hp₂.left),
      add_le_add (mul_le_mul_of_nonneg_left hp₁.right ha)
        (mul_le_mul_of_nonneg_left hp₂.right hb)⟩, ?_⟩
  rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ a b ha hb _
  have h := perspective_add_le hψ
    ⟨mul_nonneg ha hp₁.left, mul_le_mul_of_nonneg_left hp₁.right ha⟩
    ⟨mul_nonneg hb hp₂.left, mul_le_mul_of_nonneg_left hp₂.right hb⟩
  rw [perspective_smul a u₁ v₁, perspective_smul b u₂ v₂] at h
  simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using h

private theorem totalImpurity_symm (ψ : ℝ → ℝ) (W M : ℝ) (p : ℝ × ℝ) :
    totalImpurity ψ W M (W - p.fst, M - p.snd) = totalImpurity ψ W M p := by
  simp only [totalImpurity, sub_sub_cancel]; exact add_comm _ _

private theorem totalImpurity_le_parent {ψ : ℝ → ℝ} (hψ : ConcaveOn ℝ (Icc (0 : ℝ) 1) ψ)
    {W M : ℝ} {p : ℝ × ℝ} (hp : p ∈ splitRegion W M) :
    totalImpurity ψ W M p ≤ perspective ψ (W, M) := by
  simpa only [totalImpurity, add_sub_cancel] using
    perspective_add_le hψ ⟨hp.left, hp.right.left⟩ ⟨hp.right.right.left, hp.right.right.right⟩

private theorem totalImpurity_of_endpoint (ψ : ℝ → ℝ) {W M : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ splitRegion W M) (h : p.fst = 0 ∨ p.fst = W) :
    totalImpurity ψ W M p = perspective ψ (W, M) := by
  rcases h with h0 | hW
  · simp [totalImpurity, perspective, h0, le_antisymm (h0 ▸ hp.right.left) hp.left]
  · simp [totalImpurity, perspective, hW,
      show p.snd = M by linarith [hp.right.right.left, hp.right.right.right]]

private theorem concaveOn_totalImpurity {ψ : ℝ → ℝ} (hψ : ConcaveOn ℝ (Icc (0 : ℝ) 1) ψ)
    (W M : ℝ) : ConcaveOn ℝ (splitRegion W M) (totalImpurity ψ W M) := by
  have hP := concaveOn_perspective hψ
  have hsub : ∀ {a b c x₁ x₂ : ℝ}, a + b = 1 →
      c - (a * x₁ + b * x₂) = a * (c - x₁) + b * (c - x₂) := fun {a b c x₁ x₂} hab ↦ by
    calc c - (a * x₁ + b * x₂) = (a + b) * c - (a * x₁ + b * x₂) := by rw [hab, one_mul]
      _ = a * (c - x₁) + b * (c - x₂) := by ring
  refine ⟨fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ⟨add_nonneg (mul_nonneg ha hp₁.left)
      (mul_nonneg hb hp₂.left), add_le_add (mul_le_mul_of_nonneg_left hp₁.right.left ha)
      (mul_le_mul_of_nonneg_left hp₂.right.left hb), ?_, ?_⟩, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hsub hab]
    exact add_nonneg (mul_nonneg ha hp₁.right.right.left) (mul_nonneg hb hp₂.right.right.left)
  · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hsub hab]
    exact add_le_add (mul_le_mul_of_nonneg_left hp₁.right.right.right ha)
      (mul_le_mul_of_nonneg_left hp₂.right.right.right hb)
  · have h1 := hP.right (x := p₁) (y := p₂) ⟨hp₁.left, hp₁.right.left⟩ ⟨hp₂.left, hp₂.right.left⟩
      ha hb hab
    have h2 := hP.right (x := (W - p₁.fst, M - p₁.snd)) (y := (W - p₂.fst, M - p₂.snd))
      ⟨hp₁.right.right.left, hp₁.right.right.right⟩ ⟨hp₂.right.right.left, hp₂.right.right.right⟩
      ha hb hab
    rw [show a • (W - p₁.fst, M - p₁.snd) + b • (W - p₂.fst, M - p₂.snd) =
      (W - (a • p₁ + b • p₂).fst, M - (a • p₁ + b • p₂).snd) by
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          hsub hab]] at h2
    simp only [totalImpurity, smul_eq_mul] at h1 h2 ⊢; linarith

private theorem splitPt_mem_splitRegion {ι : Type*} [Fintype ι] {w r : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1) (S : Finset ι) :
    splitPt w r S ∈ splitRegion (∑ i, w i) (∑ i, w i * r i) := by
  classical
  have hsub : ∀ f : ι → ℝ, (∑ i, f i) - ∑ i ∈ S, f i = ∑ i ∈ Sᶜ, f i := fun f ↦ by
    linarith [Finset.sum_add_sum_compl S f]
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hr i).left,
    Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (hw i) (hr i).right, ?_, ?_⟩
  · simpa only [splitPt, hsub (fun i ↦ w i * r i)] using
      Finset.sum_nonneg fun i (_ : i ∈ Sᶜ) ↦ mul_nonneg (hw i) (hr i).left
  · simpa only [splitPt, hsub (fun i ↦ w i * r i), hsub w] using
      Finset.sum_le_sum fun i (_ : i ∈ Sᶜ) ↦ mul_le_of_le_one_right (hw i) (hr i).right

private theorem categoricalSplitImpurityDecrease_eq_sub_div {ι : Type*} [Fintype ι]
    [DecidableEq ι] (ψ : ℝ → ℝ) {w r : ι → ℝ} {S : Finset ι}
    (hWL : 0 < ∑ i ∈ S, w i) (hWR : ∑ i ∈ S, w i < ∑ i, w i) :
    categoricalSplitImpurityDecrease ψ w r S =
      ψ ((∑ i, w i * r i) / (∑ i, w i)) -
        totalImpurity ψ (∑ i, w i) (∑ i, w i * r i) (splitPt w r S) / (∑ i, w i) := by
  have hW : 0 < ∑ i, w i := hWL.trans hWR
  have hWRpos : 0 < ∑ i ∈ Sᶜ, w i := by linarith [Finset.sum_add_sum_compl S w]
  simp only [categoricalSplitImpurityDecrease, totalImpurity, perspective, splitPt, hWL.ne',
    show (∑ i, w i) - ∑ i ∈ S, w i = ∑ i ∈ Sᶜ, w i by linarith [Finset.sum_add_sum_compl S w],
    hWRpos.ne', show (∑ i, w i * r i) - ∑ i ∈ S, w i * r i = ∑ i ∈ Sᶜ, w i * r i by
      linarith [Finset.sum_add_sum_compl S fun i ↦ w i * r i], ↓reduceIte]
  field_simp [hW.ne']; ring

/-- The categorical split impurity decrease is nonnegative for any proper split and any impurity
`ψ` concave on `[0, 1]`. -/
theorem categoricalSplitImpurityDecrease_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : ℝ → ℝ} (hψ : ConcaveOn ℝ (Icc (0 : ℝ) 1) ψ) {w r : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1) {S : Finset ι}
    (hWL : 0 < ∑ i ∈ S, w i) (hWR : ∑ i ∈ S, w i < ∑ i, w i) :
    0 ≤ categoricalSplitImpurityDecrease ψ w r S := by
  have hW : 0 < ∑ i, w i := hWL.trans hWR
  rw [categoricalSplitImpurityDecrease_eq_sub_div ψ hWL hWR, sub_nonneg, div_le_iff₀ hW]
  simpa only [perspective, hW.ne', ↓reduceIte, mul_comm] using
    totalImpurity_le_parent hψ (splitPt_mem_splitRegion hw hr S)

section PrefixEnvelope

variable {L : ℕ} {ψ : ℝ → ℝ} {w r : Fin L → ℝ}

private theorem prefixSet_zero (L : ℕ) : prefixSet L 0 = ∅ := by ext i; simp [prefixSet]
private theorem prefixSet_self (L : ℕ) : prefixSet L L = Finset.univ := by ext i; simp [prefixSet]
private theorem prefixSet_fin (k : Fin L) : prefixSet L k.val = Finset.Iio k := by
  ext i
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]

private theorem sum_prefixSet_succ {k : ℕ} (hk : k < L) (f : Fin L → ℝ) :
    ∑ i ∈ prefixSet L (k + 1), f i = ∑ i ∈ prefixSet L k, f i + f ⟨k, hk⟩ := by
  have hsucc : prefixSet L (k + 1) = insert ⟨k, hk⟩ (prefixSet L k) := by
    ext i; simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [hsucc, Finset.sum_insert (by simp [prefixSet]), add_comm]

private theorem sum_stepWeight_mul {k : ℕ} (hk : k < L) (lam : ℝ) (f : Fin L → ℝ) :
    ∑ i : Fin L, (if i.val < k then (1 : ℝ) else if i.val = k then lam else 0) * f i =
      ∑ i ∈ prefixSet L k, f i + lam * f ⟨k, hk⟩ := by
  let θ : Fin L → ℝ := fun i ↦ if i.val < k then 1 else if i.val = k then lam else 0
  have h1 : ∑ i ∈ prefixSet L (k + 1), θ i * f i = ∑ i, θ i * f i :=
    Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
      simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      simp [θ, show ¬ i.val < k by omega, show ¬ i.val = k by omega]
  have hrest : ∑ i ∈ prefixSet L k, θ i * f i = ∑ i ∈ prefixSet L k, f i :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi; simp [θ, hi]
  rw [← h1, sum_prefixSet_succ hk, hrest, show θ ⟨k, hk⟩ * f ⟨k, hk⟩ = lam * f ⟨k, hk⟩ by simp [θ]]

private theorem lowerEnvelope_le (hw : ∀ i, 0 ≤ w i) (hmono : Monotone r) {S : Finset (Fin L)}
    {k : ℕ} (hk : k < L) {lam : ℝ}
    (hx : ∑ i ∈ prefixSet L k, w i + lam * w ⟨k, hk⟩ = ∑ i ∈ S, w i) :
    ∑ i ∈ prefixSet L k, w i * r i + lam * (w ⟨k, hk⟩ * r ⟨k, hk⟩) ≤ ∑ i ∈ S, w i * r i := by
  let k₀ : Fin L := ⟨k, hk⟩
  let θ : Fin L → ℝ := fun i ↦ if i.val < k then 1 else if i.val = k then lam else 0
  have hS : ∀ g : Fin L → ℝ, ∑ i, (if i ∈ S then (1 : ℝ) else 0) * g i = ∑ i ∈ S, g i := fun _ ↦
    by simp [Finset.sum_ite_mem]
  have hθw : ∑ i, θ i * w i = ∑ i ∈ S, w i := (sum_stepWeight_mul hk lam w).trans hx
  have hθwr := sum_stepWeight_mul hk lam fun i ↦ w i * r i
  have hnonneg : 0 ≤ ∑ i : Fin L, ((if i ∈ S then (1 : ℝ) else 0) - θ i) * w i * (r i - r k₀) :=
    Finset.sum_nonneg fun i _ ↦ by
      rcases lt_trichotomy i.val k with hlt | heq | hgt
      · have hsub : (if i ∈ S then (1 : ℝ) else 0) - θ i ≤ 0 := by
          simp only [θ, hlt, ↓reduceIte]; split_ifs <;> norm_num
        exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hsub (hw i))
          (sub_nonpos.mpr (hmono (Fin.le_def.mpr hlt.le)))
      · simp [show i = k₀ from Fin.ext heq]
      · have hsub : 0 ≤ (if i ∈ S then (1 : ℝ) else 0) - θ i := by
          simp only [θ, show ¬ i.val < k by omega, show ¬ i.val = k by omega, ↓reduceIte]
          split_ifs <;> norm_num
        exact mul_nonneg (mul_nonneg hsub (hw i)) (sub_nonneg.mpr (hmono (Fin.le_def.mpr hgt.le)))
  have hzero : ∑ i : Fin L, ((if i ∈ S then (1 : ℝ) else 0) - θ i) * w i * r k₀ = 0 := by
    rw [← Finset.sum_mul, show ∑ i : Fin L, ((if i ∈ S then (1 : ℝ) else 0) - θ i) * w i = 0 by
      simp only [sub_mul, Finset.sum_sub_distrib, hS w, hθw, sub_self], zero_mul]
  have hident : ∑ i : Fin L, ((if i ∈ S then (1 : ℝ) else 0) - θ i) * w i * (r i - r k₀) =
      (∑ i ∈ S, w i * r i) - (∑ i ∈ prefixSet L k, w i * r i + lam * (w k₀ * r k₀)) := by
    rw [show (∑ i : Fin L, ((if i ∈ S then (1 : ℝ) else 0) - θ i) * w i * (r i - r k₀)) =
      (∑ i : Fin L, ((if i ∈ S then (1 : ℝ) else 0) - θ i) * (w i * r i)) -
        ∑ i : Fin L, ((if i ∈ S then (1 : ℝ) else 0) - θ i) * w i * r k₀ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hzero, sub_zero]
    simp only [sub_mul, Finset.sum_sub_distrib, hS, θ, k₀, hθwr]
  linarith

private theorem exists_prefix_bracket {x : ℝ} (hx0 : 0 < x) (hxW : x < ∑ i, w i) :
    ∃ (k : ℕ) (hk : k < L) (lam : ℝ), 0 ≤ lam ∧ lam < 1 ∧
      ∑ i ∈ prefixSet L k, w i ≤ x ∧ x < ∑ i ∈ prefixSet L (k + 1), w i ∧
      ∑ i ∈ prefixSet L k, w i + lam * w ⟨k, hk⟩ = x := by
  classical
  have hex : ∃ n : ℕ, x < ∑ i ∈ prefixSet L n, w i := ⟨L, by rwa [prefixSet_self]⟩
  set n := Nat.find hex
  have hn_spec : x < ∑ i ∈ prefixSet L n, w i := Nat.find_spec hex
  have hn_le : n ≤ L := Nat.find_min' hex (by rwa [prefixSet_self])
  have hn_pos : 0 < n := by_contra fun h0 ↦ by
    rw [show n = 0 by omega, prefixSet_zero, Finset.sum_empty] at hn_spec; linarith
  set k := n - 1; have hk : k < L := by omega
  have hxk_le : ∑ i ∈ prefixSet L k, w i ≤ x :=
    le_of_not_gt (Nat.find_min hex (show k < n by omega))
  have hx_lt : x < ∑ i ∈ prefixSet L (k + 1), w i := (show n = k + 1 by omega) ▸ hn_spec
  have hwk_pos : 0 < w ⟨k, hk⟩ := by linarith [sum_prefixSet_succ hk w]
  refine ⟨k, hk, (x - ∑ i ∈ prefixSet L k, w i) / w ⟨k, hk⟩,
    div_nonneg (sub_nonneg.mpr hxk_le) hwk_pos.le,
    (div_lt_one hwk_pos).mpr (by linarith [sum_prefixSet_succ hk w]), hxk_le, hx_lt, ?_⟩
  field_simp [hwk_pos.ne']; ring

private theorem prefix_not_both_trivial (hw : ∀ i, 0 ≤ w i) {S : Finset (Fin L)}
    (hWL : 0 < ∑ i ∈ S, w i) (hWR : ∑ i ∈ S, w i < ∑ i, w i) {k : ℕ} (hk : k < L)
    (hK0 : ∑ i ∈ prefixSet L k, w i = 0) : ∑ i ∈ prefixSet L (k + 1), w i < ∑ i, w i := by
  by_contra hge
  have hK1_eq : ∑ i ∈ prefixSet L (k + 1), w i = ∑ i, w i :=
    le_antisymm (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hw i)
      (le_of_not_gt hge)
  have hwkW : w ⟨k, hk⟩ = ∑ i, w i := by linarith [sum_prefixSet_succ hk w]
  have hother : ∀ i : Fin L, i ≠ ⟨k, hk⟩ → w i = 0 := fun i hi ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw j).mp
      (by linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ ⟨k, hk⟩)]) i
      (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  by_cases hmem : (⟨k, hk⟩ : Fin L) ∈ S
  · linarith [Finset.add_sum_erase S w hmem,
      Finset.sum_eq_zero (s := S.erase ⟨k, hk⟩) fun j hj ↦ hother j (Finset.mem_erase.mp hj).left]
  · linarith [Finset.sum_eq_zero (s := S) fun j hj ↦ hother j fun h ↦ hmem (h ▸ hj)]

private theorem choose_proper_prefix (hψ : ConcaveOn ℝ (Icc (0 : ℝ) 1) ψ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1) {k : ℕ} (hk : k < L) {x yLow lam : ℝ}
    (hx0 : 0 < x) (hxW : x < ∑ i, w i) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hxk : ∑ i ∈ prefixSet L k, w i ≤ x) (hx_lt : x < ∑ i ∈ prefixSet L (k + 1), w i)
    (hnt : ∑ i ∈ prefixSet L k, w i = 0 → ∑ i ∈ prefixSet L (k + 1), w i < ∑ i, w i)
    (hD_low : (x, yLow) ∈ splitRegion (∑ i, w i) (∑ i, w i * r i))
    (hconc : (1 - lam) * totalImpurity ψ (∑ i, w i) (∑ i, w i * r i) (splitPt w r (prefixSet L k)) +
        lam * totalImpurity ψ (∑ i, w i) (∑ i, w i * r i) (splitPt w r (prefixSet L (k + 1))) ≤
        totalImpurity ψ (∑ i, w i) (∑ i, w i * r i) (x, yLow))
    (hx_eq : ∑ i ∈ prefixSet L k, w i + lam * w ⟨k, hk⟩ = x) :
    ∃ j : Fin L, 0 < ∑ i ∈ Finset.Iio j, w i ∧ ∑ i ∈ Finset.Iio j, w i < ∑ i, w i ∧
      totalImpurity ψ (∑ i, w i) (∑ i, w i * r i) (splitPt w r (Finset.Iio j)) ≤
        totalImpurity ψ (∑ i, w i) (∑ i, w i * r i) (x, yLow) := by
  set W := ∑ i, w i; set M := ∑ i, w i * r i
  have hD_K := splitPt_mem_splitRegion hw hr (prefixSet L k)
  have hD_K1 := splitPt_mem_splitRegion hw hr (prefixSet L (k + 1))
  have hle_par := totalImpurity_le_parent hψ hD_low
  have hk1_lt : ∑ i ∈ prefixSet L (k + 1), w i < W → k + 1 < L := fun hlt ↦ by
    by_contra hge; rw [show k + 1 = L by omega, prefixSet_self] at hlt; exact lt_irrefl W hlt
  suffices ∃ (m : ℕ) (_ : m < L), 0 < ∑ i ∈ prefixSet L m, w i ∧ ∑ i ∈ prefixSet L m, w i < W ∧
      totalImpurity ψ W M (splitPt w r (prefixSet L m)) ≤ totalImpurity ψ W M (x, yLow) by
    obtain ⟨m, hm, h1, h2, h3⟩ := this
    exact ⟨⟨m, hm⟩, by simpa only [← prefixSet_fin] using h1,
      by simpa only [← prefixSet_fin] using h2, by simpa only [← prefixSet_fin] using h3⟩
  by_cases hK0 : ∑ i ∈ prefixSet L k, w i = 0
  · have hK1_lt := hnt hK0
    have hHK := totalImpurity_of_endpoint ψ hD_K (.inl hK0)
    have hlam_pos : 0 < lam := by nlinarith [hw ⟨k, hk⟩]
    exact ⟨k + 1, hk1_lt hK1_lt, hx0.trans hx_lt, hK1_lt, by nlinarith⟩
  have hK_pos : 0 < ∑ i ∈ prefixSet L k, w i :=
    lt_of_le_of_ne (hD_K.left.trans hD_K.right.left) (Ne.symm hK0)
  by_cases hK1W : ∑ i ∈ prefixSet L (k + 1), w i = W
  · have hHK1 := totalImpurity_of_endpoint ψ hD_K1 (.inr hK1W)
    exact ⟨k, hk, hK_pos, hxk.trans_lt hxW, by nlinarith⟩
  have hK1_lt : ∑ i ∈ prefixSet L (k + 1), w i < W :=
    lt_of_le_of_ne (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (prefixSet L (k + 1))) fun i _ _ ↦ hw i) hK1W
  rcases le_total (totalImpurity ψ W M (splitPt w r (prefixSet L k)))
    (totalImpurity ψ W M (splitPt w r (prefixSet L (k + 1)))) with hle | hle
  · exact ⟨k, hk, hK_pos, hxk.trans_lt hxW, by nlinarith⟩
  · exact ⟨k + 1, hk1_lt hK1_lt, hx0.trans hx_lt, hK1_lt, by nlinarith⟩

private theorem exists_prefix_lower_bound (hψ : ConcaveOn ℝ (Icc (0 : ℝ) 1) ψ) (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1) (hmono : Monotone r) {S : Finset (Fin L)}
    (hWL : 0 < ∑ i ∈ S, w i) (hWR : ∑ i ∈ S, w i < ∑ i, w i) :
    ∃ yLow : ℝ, (∑ i ∈ S, w i, yLow) ∈ splitRegion (∑ i, w i) (∑ i, w i * r i) ∧
      yLow ≤ ∑ i ∈ S, w i * r i ∧
      ∃ k : Fin L, 0 < ∑ i ∈ Finset.Iio k, w i ∧ ∑ i ∈ Finset.Iio k, w i < ∑ i, w i ∧
        totalImpurity ψ (∑ i, w i) (∑ i, w i * r i) (splitPt w r (Finset.Iio k)) ≤
          totalImpurity ψ (∑ i, w i) (∑ i, w i * r i) (∑ i ∈ S, w i, yLow) := by
  set W := ∑ i, w i; set M := ∑ i, w i * r i
  obtain ⟨k, hk, lam, hlam0, hlam1, hxk_le, hx_lt, hx_eq⟩ := exists_prefix_bracket hWL hWR
  set pK := splitPt w r (prefixSet L k); set pK1 := splitPt w r (prefixSet L (k + 1))
  set yLow := (1 - lam) * pK.snd + lam * pK1.snd
  have hp_comb : (1 - lam) • pK + lam • pK1 = (∑ i ∈ S, w i, yLow) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, yLow]
    simp only [pK, pK1, splitPt, sum_prefixSet_succ hk w]; linarith
  have hD_K : pK ∈ splitRegion W M := splitPt_mem_splitRegion hw hr (prefixSet L k)
  have hD_K1 : pK1 ∈ splitRegion W M := splitPt_mem_splitRegion hw hr (prefixSet L (k + 1))
  have hH := concaveOn_totalImpurity hψ W M
  have hD_low : (∑ i ∈ S, w i, yLow) ∈ splitRegion W M := by
    rw [← hp_comb]; exact hH.left hD_K hD_K1 (show 0 ≤ 1 - lam by linarith) hlam0 (by ring)
  have hyLow_le : yLow ≤ ∑ i ∈ S, w i * r i := by
    rw [show yLow = pK.snd + lam * (w ⟨k, hk⟩ * r ⟨k, hk⟩) by
      simp only [yLow, pK, pK1, splitPt, sum_prefixSet_succ hk fun i ↦ w i * r i]; ring]
    exact lowerEnvelope_le hw hmono hk hx_eq
  have hconc : (1 - lam) * totalImpurity ψ W M pK + lam * totalImpurity ψ W M pK1 ≤
      totalImpurity ψ W M (∑ i ∈ S, w i, yLow) := by
    simpa only [hp_comb, smul_eq_mul] using
      hH.right hD_K hD_K1 (show 0 ≤ 1 - lam by linarith) hlam0 (by ring)
  exact ⟨yLow, hD_low, hyLow_le, choose_proper_prefix hψ hw hr hk hWL hWR hlam0 hlam1 hxk_le hx_lt
    (prefix_not_both_trivial hw hWL hWR hk) hD_low hconc hx_eq⟩

end PrefixEnvelope

private theorem min_le_totalImpurity_of_between {ψ : ℝ → ℝ} (hψ : ConcaveOn ℝ (Icc (0 : ℝ) 1) ψ)
    {W M x yLow y yHigh : ℝ} (hyLow : yLow ≤ y) (hyHigh : y ≤ yHigh)
    (hDlow : (x, yLow) ∈ splitRegion W M) (hDhigh : (x, yHigh) ∈ splitRegion W M) :
    min (totalImpurity ψ W M (x, yLow)) (totalImpurity ψ W M (x, yHigh)) ≤
      totalImpurity ψ W M (x, y) := by
  by_cases heq : yLow = yHigh
  · rw [le_antisymm (heq ▸ hyHigh) hyLow]; exact min_le_left _ _
  have hlt : yLow < yHigh := lt_of_le_of_ne (hyLow.trans hyHigh) heq
  set t := (y - yLow) / (yHigh - yLow)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hyLow) (sub_pos.mpr hlt).le
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (by linarith)
  have hconc := (concaveOn_totalImpurity hψ W M).right hDlow hDhigh
    (show 0 ≤ 1 - t by linarith) ht0 (by ring)
  rw [show (1 - t) • (x, yLow) + t • (x, yHigh) = (x, y) by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, t]
    · ring
    · field_simp [(sub_pos.mpr hlt).ne']; ring] at hconc
  simp only [smul_eq_mul] at hconc
  nlinarith [min_le_left (totalImpurity ψ W M (x, yLow)) (totalImpurity ψ W M (x, yHigh)),
    min_le_right (totalImpurity ψ W M (x, yLow)) (totalImpurity ψ W M (x, yHigh))]

/-- **Categorical split dominance** (key step of Breiman–Friedman–Olshen–Stone, Theorem 4.5):
for two classes, `L` categories ordered by nondecreasing class-one proportion `r`, and any
impurity `ψ` concave on `[0, 1]`, every proper binary split `S` is matched or beaten in impurity
decrease by some proper initial segment `Finset.Iio k` of the ordering. -/
theorem exists_Iio_categoricalSplitImpurityDecrease_ge {L : ℕ} {ψ : ℝ → ℝ}
    (hψ : ConcaveOn ℝ (Icc (0 : ℝ) 1) ψ) {w r : Fin L → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1) (hmono : Monotone r) {S : Finset (Fin L)}
    (hWL : 0 < ∑ i ∈ S, w i) (hWR : ∑ i ∈ S, w i < ∑ i, w i) :
    ∃ k : Fin L, 0 < ∑ i ∈ Finset.Iio k, w i ∧ ∑ i ∈ Finset.Iio k, w i < ∑ i, w i ∧
      categoricalSplitImpurityDecrease ψ w r S ≤
        categoricalSplitImpurityDecrease ψ w r (Finset.Iio k) := by
  set W := ∑ i, w i; set M := ∑ i, w i * r i; set x := ∑ i ∈ S, w i; set y := ∑ i ∈ S, w i * r i
  have hW : 0 < W := hWL.trans hWR
  have hWsum : x + ∑ i ∈ Sᶜ, w i = W := Finset.sum_add_sum_compl S w
  have hMsum : y + ∑ i ∈ Sᶜ, w i * r i = M := Finset.sum_add_sum_compl S fun i ↦ w i * r i
  obtain ⟨yLow, hDlow, hyLow, k₁, hk₁L, hk₁R, hk₁H⟩ :=
    exists_prefix_lower_bound hψ hw hr hmono hWL hWR
  obtain ⟨yComp, hDcomp, hyComp, k₂, hk₂L, hk₂R, hk₂H⟩ :=
    exists_prefix_lower_bound hψ hw hr hmono (by linarith : 0 < ∑ i ∈ Sᶜ, w i)
      (by linarith : ∑ i ∈ Sᶜ, w i < W)
  set yHigh := M - yComp
  have hDhigh : (x, yHigh) ∈ splitRegion W M :=
    ⟨hDcomp.right.right.left, by linarith [hDcomp.right.right.right],
      by simp only [yHigh, sub_sub_cancel]; exact hDcomp.left,
      by simp only [yHigh, sub_sub_cancel, show W - x = ∑ i ∈ Sᶜ, w i by linarith]
         exact hDcomp.right.left⟩
  have hHhigh : totalImpurity ψ W M (x, yHigh) = totalImpurity ψ W M (∑ i ∈ Sᶜ, w i, yComp) := by
    simpa only [show W - ∑ i ∈ Sᶜ, w i = x by linarith] using
      totalImpurity_symm ψ W M (∑ i ∈ Sᶜ, w i, yComp)
  have hH_ge := min_le_totalImpurity_of_between hψ hyLow (by linarith : y ≤ yHigh) hDlow hDhigh
  suffices ∃ k : Fin L, 0 < ∑ i ∈ Finset.Iio k, w i ∧ ∑ i ∈ Finset.Iio k, w i < W ∧
      totalImpurity ψ W M (splitPt w r (Finset.Iio k)) ≤ totalImpurity ψ W M (x, y) by
    obtain ⟨k, hkL, hkR, hHle⟩ := this
    refine ⟨k, hkL, hkR, ?_⟩
    rw [categoricalSplitImpurityDecrease_eq_sub_div ψ hWL hWR,
      categoricalSplitImpurityDecrease_eq_sub_div ψ hkL hkR]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hHle hW.le) _
  rcases le_total (totalImpurity ψ W M (x, yLow)) (totalImpurity ψ W M (x, yHigh)) with h | h
  · exact ⟨k₁, hk₁L, hk₁R, hk₁H.trans (by rwa [min_eq_left h] at hH_ge)⟩
  · exact ⟨k₂, hk₂L, hk₂R, (hk₂H.trans hHhigh.symm.le).trans (by rwa [min_eq_right h] at hH_ge)⟩

/-- **Categorical split optimality** (Breiman–Friedman–Olshen–Stone, Theorem 4.5): for two classes,
`L` categories ordered by nondecreasing class-one proportion `r`, and any impurity `ψ` concave on
`[0, 1]`, whenever a proper split exists, some proper initial segment `Finset.Iio k` maximizes the
impurity decrease over all proper binary splits. -/
theorem exists_optimal_categoricalSplit_Iio {L : ℕ} {ψ : ℝ → ℝ}
    (hψ : ConcaveOn ℝ (Icc (0 : ℝ) 1) ψ) {w r : Fin L → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1) (hmono : Monotone r)
    (hproper : ∃ S : Finset (Fin L), 0 < ∑ i ∈ S, w i ∧ ∑ i ∈ S, w i < ∑ i, w i) :
    ∃ k : Fin L, 0 < ∑ i ∈ Finset.Iio k, w i ∧ ∑ i ∈ Finset.Iio k, w i < ∑ i, w i ∧
      ∀ S : Finset (Fin L), 0 < ∑ i ∈ S, w i → ∑ i ∈ S, w i < ∑ i, w i →
        categoricalSplitImpurityDecrease ψ w r S ≤
          categoricalSplitImpurityDecrease ψ w r (Finset.Iio k) := by
  classical
  let proper : Finset (Finset (Fin L)) :=
    Finset.univ.filter fun S ↦ 0 < ∑ i ∈ S, w i ∧ ∑ i ∈ S, w i < ∑ i, w i
  obtain ⟨Sstar, hSstar_mem, hSstar_max⟩ := Finset.exists_max_image proper
    (categoricalSplitImpurityDecrease ψ w r) <| by
    obtain ⟨S, hL, hR⟩ := hproper; exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hL, hR⟩⟩
  have hSp := (Finset.mem_filter.mp hSstar_mem).right
  obtain ⟨k, hkL, hkR, hkle⟩ :=
    exists_Iio_categoricalSplitImpurityDecrease_ge hψ hw hr hmono hSp.left hSp.right
  exact ⟨k, hkL, hkR, fun S hL hR ↦
    (hSstar_max S (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hL, hR⟩)).trans hkle⟩

/-- **Categorical split optimality with positive weights** (Breiman–Friedman–Olshen–Stone,
Theorem 4.5): when `2 ≤ L` categories all have strictly positive weights and are ordered by
nondecreasing class-one proportion, some nonempty proper initial segment `Finset.Iio k`
(`0 < k.val`, one of `L - 1` candidates) maximizes the impurity decrease over all nontrivial
bipartitions. -/
theorem exists_optimal_categoricalSplit_Iio_of_pos {L : ℕ} (hL : 2 ≤ L) {ψ : ℝ → ℝ}
    (hψ : ConcaveOn ℝ (Icc (0 : ℝ) 1) ψ) {w r : Fin L → ℝ} (hw : ∀ i, 0 < w i)
    (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1) (hmono : Monotone r) :
    ∃ k : Fin L, 0 < k.val ∧
      ∀ S : Finset (Fin L), S.Nonempty → Sᶜ.Nonempty →
        categoricalSplitImpurityDecrease ψ w r S ≤
          categoricalSplitImpurityDecrease ψ w r (Finset.Iio k) := by
  have hpos : ∀ T : Finset (Fin L), T.Nonempty → 0 < ∑ i ∈ T, w i := fun T ↦
    Finset.sum_pos fun i _ ↦ hw i
  obtain ⟨k, hkL, _, hkmax⟩ := exists_optimal_categoricalSplit_Iio hψ (fun i ↦ (hw i).le) hr hmono
    (by let s0 : Finset (Fin L) := {⟨0, by omega⟩}
        exact ⟨s0, hpos s0 (Finset.singleton_nonempty _),
          by linarith [Finset.sum_add_sum_compl s0 w,
            hpos s0ᶜ ⟨⟨1, by omega⟩, by simp [s0, Fin.ext_iff]⟩]⟩)
  refine ⟨k, by_contra fun h0 ↦ ?_, fun S hS hSc ↦
    hkmax S (hpos S hS) (by linarith [Finset.sum_add_sum_compl S w, hpos Sᶜ hSc])⟩
  rw [← prefixSet_fin, show k.val = 0 by omega, prefixSet_zero, Finset.sum_empty] at hkL
  exact lt_irrefl 0 hkL

end CategoricalSplits

/-! ### Concrete checks and sharpness counterexamples -/

section Checks

/-- Gini decrease for `qL = (0.9, 0.1)`, `qR = (0.6, 0.4)`, `pL = pR = 1/2` is `0.045 > 0`. -/
example :
    giniImpurity ((1 / 2 : ℝ) • (![9 / 10, 1 / 10] : Fin 2 → ℝ) +
        (1 / 2 : ℝ) • (![6 / 10, 4 / 10] : Fin 2 → ℝ)) -
      (1 / 2 : ℝ) * giniImpurity (![9 / 10, 1 / 10] : Fin 2 → ℝ) -
      (1 / 2 : ℝ) * giniImpurity (![6 / 10, 4 / 10] : Fin 2 → ℝ) = 9 / 200 := by
  rw [giniImpurity_decrease _ _ (by norm_num)]; simp [Fin.sum_univ_two]; norm_num

/-- Sharpness of `StrictConcaveOn`: misclassification impurity is concave but gives decrease `0`
on `qL = (0.9, 0.1) ≠ (0.6, 0.4) = qR` with `pL = pR = 1/2`. -/
example :
    misclassificationImpurity ((1 / 2 : ℝ) • (![9 / 10, 1 / 10] : Fin 2 → ℝ) +
        (1 / 2 : ℝ) • (![6 / 10, 4 / 10] : Fin 2 → ℝ)) -
      (1 / 2 : ℝ) * misclassificationImpurity (![9 / 10, 1 / 10] : Fin 2 → ℝ) -
      (1 / 2 : ℝ) * misclassificationImpurity (![6 / 10, 4 / 10] : Fin 2 → ℝ) = 0 ∧
      (![9 / 10, 1 / 10] : Fin 2 → ℝ) ≠ ![6 / 10, 4 / 10] := by
  have hev : ∀ t : ℝ, 1 / 2 ≤ t → misclassificationImpurity ![t, 1 - t] = 1 - t := fun t ht ↦
    (binaryImpurity_misclassificationImpurity t).trans (min_eq_right (by linarith))
  refine ⟨?_, fun h ↦ by
    have := congrFun h 0; simp only [Matrix.cons_val_zero] at this; norm_num at this⟩
  rw [show (1 / 2 : ℝ) • (![9 / 10, 1 / 10] : Fin 2 → ℝ) +
      (1 / 2 : ℝ) • (![6 / 10, 4 / 10] : Fin 2 → ℝ) = ![3 / 4, 1 - 3 / 4] by
      ext j; fin_cases j <;> (simp; norm_num),
    show (![9 / 10, 1 / 10] : Fin 2 → ℝ) = ![9 / 10, 1 - 9 / 10] by ext j; fin_cases j <;> norm_num,
    show (![6 / 10, 4 / 10] : Fin 2 → ℝ) = ![6 / 10, 1 - 6 / 10] by ext j; fin_cases j <;> norm_num,
    hev (3 / 4) (by norm_num), hev (9 / 10) (by norm_num), hev (6 / 10) (by norm_num)]
  norm_num

/-- Sharpness of `0 < pL` in `impurityDecrease_nonneg`: at `pL = 0, pR = 1`, the strictly concave
Gini impurity has decrease `0` even though `qL ≠ qR`. -/
example :
    giniImpurity ((0 : ℝ) • (![1, 0] : Fin 2 → ℝ) + (1 : ℝ) • (![0, 1] : Fin 2 → ℝ)) -
      (0 : ℝ) * giniImpurity (![1, 0] : Fin 2 → ℝ) -
      (1 : ℝ) * giniImpurity (![0, 1] : Fin 2 → ℝ) = 0 ∧
      (![1, 0] : Fin 2 → ℝ) ≠ ![0, 1] := by
  refine ⟨?_, fun h ↦ by
    have := congrFun h 0; simp only [Matrix.cons_val_zero] at this; norm_num at this⟩
  rw [giniImpurity_decrease _ _ (by norm_num)]; ring

private theorem categoricalSplit_fin3_unit (ψ : ℝ → ℝ) (a b c : ℝ) :
    categoricalSplitImpurityDecrease ψ ![1, 1, 1] ![a, b, c] ({0, 2} : Finset (Fin 3)) =
        ψ ((a + b + c) / 3) - (2 / 3) * ψ ((a + c) / 2) - (1 / 3) * ψ b ∧
      categoricalSplitImpurityDecrease ψ ![1, 1, 1] ![a, b, c] (Finset.Iio (1 : Fin 3)) =
        ψ ((a + b + c) / 3) - (1 / 3) * ψ a - (2 / 3) * ψ ((b + c) / 2) ∧
      categoricalSplitImpurityDecrease ψ ![1, 1, 1] ![a, b, c] (Finset.Iio (2 : Fin 3)) =
        ψ ((a + b + c) / 3) - (2 / 3) * ψ ((a + b) / 2) - (1 / 3) * ψ c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [categoricalSplitImpurityDecrease]
  · rw [show ({0, 2} : Finset (Fin 3))ᶜ = {1} by decide]
    simp [Fin.sum_univ_three, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]; norm_num
  · rw [show Finset.Iio (1 : Fin 3) = {0} by decide,
      show ({0} : Finset (Fin 3))ᶜ = {1, 2} by decide]
    simp [Fin.sum_univ_three, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]; norm_num
  · rw [show Finset.Iio (2 : Fin 3) = {0, 1} by decide,
      show ({0, 1} : Finset (Fin 3))ᶜ = {2} by decide]
    simp [Fin.sum_univ_three, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]; norm_num

/-- Sharpness of `Monotone r` in categorical split optimality: for unsorted `r = ![0, 1, 0]` and
equal weights, the non-initial split `{0, 2}` strictly beats every initial segment under Gini. -/
example :
    ∀ k : Fin 3, 0 < k.val →
      categoricalSplitImpurityDecrease (binaryImpurity giniImpurity) ![1, 1, 1] ![0, 1, 0]
          (Finset.Iio k) <
        categoricalSplitImpurityDecrease (binaryImpurity giniImpurity) ![1, 1, 1] ![0, 1, 0]
          ({0, 2} : Finset (Fin 3)) := by
  obtain ⟨h02, h1, h2⟩ := categoricalSplit_fin3_unit (binaryImpurity giniImpurity) 0 1 0
  intro k hk; fin_cases k
  · dsimp only at hk; omega
  · dsimp only; rw [show (⟨1, by omega⟩ : Fin 3) = 1 by rfl, h02, h1]
    simp only [binaryImpurity_giniImpurity]; norm_num
  · dsimp only; rw [show (⟨2, by omega⟩ : Fin 3) = 2 by rfl, h02, h2]
    simp only [binaryImpurity_giniImpurity]; norm_num

/-- Sharpness of `ConcaveOn` in categorical split optimality: for the convex function
`ψ t = -(2 * t * (1 - t))` on sorted `r = ![0, 1/2, 1]`, the non-initial split `{0, 2}` has
decrease `0` and strictly beats every initial segment (which has decrease `-1/6`). -/
example :
    ∀ k : Fin 3, 0 < k.val →
      categoricalSplitImpurityDecrease (fun t ↦ -(2 * t * (1 - t))) ![1, 1, 1] ![0, 1 / 2, 1]
          (Finset.Iio k) <
        categoricalSplitImpurityDecrease (fun t ↦ -(2 * t * (1 - t))) ![1, 1, 1] ![0, 1 / 2, 1]
          ({0, 2} : Finset (Fin 3)) := by
  obtain ⟨h02, h1, h2⟩ := categoricalSplit_fin3_unit (fun t ↦ -(2 * t * (1 - t))) 0 (1 / 2) 1
  intro k hk; fin_cases k
  · dsimp only at hk; omega
  · dsimp only; rw [show (⟨1, by omega⟩ : Fin 3) = 1 by rfl, h02, h1]; norm_num
  · dsimp only; rw [show (⟨2, by omega⟩ : Fin 3) = 2 by rfl, h02, h2]; norm_num

end Checks

end TauCeti
