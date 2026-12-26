/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Decision.Risk.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import TauCeti.InformationTheory.Hamming
import TauCeti.InformationTheory.KullbackLeibler.BretagnolleHuber
import TauCeti.Logic.Function.Update
import TauCeti.MeasureTheory.MeasurableSpace.Metric
import TauCeti.MeasureTheory.MeasurableSpace.Pi.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.TotalVariation
import TauCeti.Topology.MetricSpace.NearestIndex

/-!
# Assouad's lemma

Let `P : (ι → Bool) → Measure X` be probability measures indexed by the cube `{0, 1}^ι` over a
finite type `ι` with `m` elements, and let an estimator of the vertex be a Markov kernel
`κ : Kernel X (ι → Bool)`. Assouad's lemma bounds the worst expected Hamming loss from below by
the total variation between laws at neighbouring vertices (vertices at Hamming distance `1`):
```text
max_ω ∫ hammingDist ω' ω d(κ ∘ₘ P ω)(ω')
  ≥ (m / 2) · min_{ω, ω' neighbours} (1 - tvDist (P ω) (P ω') / 2).
```

The Hamming distance is the sum over coordinates of the indicators of a wrong coordinate. The
maximum over the cube is at least the average, and for each coordinate the vertices pair up with
their neighbours across that coordinate. For each pair, the two error probabilities sum to at least
`1 - tvDist / 2`, since the kernel does not increase total variation.

## Main results

* `TauCeti.assouad`: Assouad's lemma in total variation form.
* `TauCeti.assouad_klDiv`: the Kullback–Leibler form, through the Bretagnolle–Huber and Pinsker
  inequalities: if `klDiv (P ω) (P ω') ≤ α` for neighbours, the bound is
  `(m / 2) max (exp (-α) / 2) (1 - √(α / 2))`.
* `TauCeti.assouad_metric`: the metric form for parameters `θ ω` in a pseudometric space with
  `c · hammingDist ω ω' ≤ d (θ ω) (θ ω') ^ 2`: every estimator `κ : Kernel X Y` has worst squared
  distance risk at least `(c / 8) m min_{neighbours} (1 - tvDist / 2)`.
* `TauCeti.minimaxRisk_ge_of_assouad`: the metric form as a lower bound for Mathlib's minimax risk
  under the squared distance loss, for laws `P (θ ω)` of a data generating kernel `P`.
* `TauCeti.minimaxRisk_ge_of_assouad_klDiv`: its Kullback–Leibler form, with
  `max (exp (-α) / 2) (1 - √(α / 2))` in place of the minimum.
* `TauCeti.card_div_two_mul_le_iSup_integral_hammingDist`: the common form with an arbitrary lower
  bound `b` for `1 - tvDist / 2` over neighbours.
* `TauCeti.integral_hammingDist_eq_sum`: the expected Hamming distance is the sum of the
  probabilities of a wrong coordinate.

## References

* A. B. Tsybakov, *Introduction to Nonparametric Estimation*, Springer (2009), Lemma 2.12 and
  Theorem 2.12, pp. 117–119.
* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press (1998), Lemma 24.3,
  p. 347.

The total variation form is adapted from `CKSD/Nonparametric/LowerBounds/Testing.lean` in the
lean-CKSD project, https://github.com/bjbraams/lean-CKSD.
-/

public section

noncomputable section

open InformationTheory MeasureTheory ProbabilityTheory Set

open scoped ENNReal

namespace TauCeti

variable {X ι : Type*} [MeasurableSpace X] [Fintype ι]

/-- The expected Hamming distance from `ω` under a finite measure on `ι → β` is the sum over the
coordinates `j` of the masses of the events `{ω' | ω' j ≠ ω j}`. -/
theorem integral_hammingDist_eq_sum {β : Type*} [DecidableEq β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (Q : Measure (ι → β)) [IsFiniteMeasure Q] (ω : ι → β) :
    ∫ ω', (hammingDist ω' ω : ℝ) ∂Q = ∑ j, Q.real {ω' | ω' j ≠ ω j} := by
  have hpt (ω' : ι → β) :
      (hammingDist ω' ω : ℝ) = ∑ j, {ω' : ι → β | ω' j ≠ ω j}.indicator (fun _ ↦ 1) ω' := by
    rw [hammingDist, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : ω' j = ω j <;> simp [h]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun j _ ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_apply_ne (β := fun _ ↦ β) j (ω j))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_indicator_const _ (measurableSet_apply_ne (β := fun _ ↦ β) j (ω j)),
      smul_eq_mul, mul_one]

/-- **Assouad's lemma with a lower bound for the testing affinity.** If
`b ≤ 1 - tvDist (P ω) (P ω') / 2` for all neighbouring vertices `ω`, `ω'` of the cube
`ι → Bool`, then every estimator `κ` has worst expected Hamming loss at least
`(Fintype.card ι / 2) * b`. -/
theorem card_div_two_mul_le_iSup_integral_hammingDist (P : (ι → Bool) → Measure X)
    [∀ ω, IsProbabilityMeasure (P ω)] (κ : Kernel X (ι → Bool)) [IsMarkovKernel κ] {b : ℝ}
    (hb : ∀ ω ω', hammingDist ω ω' = 1 → b ≤ 1 - tvDist (P ω) (P ω') / 2) :
    (Fintype.card ι : ℝ) / 2 * b ≤ ⨆ ω, ∫ ω', (hammingDist ω' ω : ℝ) ∂(κ ∘ₘ P ω) := by
  classical
  set e : ι → (ι → Bool) → ℝ := fun j ω ↦ (κ ∘ₘ P ω).real {ω' | ω' j ≠ ω j}
  -- flipping the `j`-th coordinate
  let flip : ι → (ι → Bool) → (ι → Bool) := fun j ω ↦ Function.update ω j (!ω j)
  -- the two error probabilities across coordinate `j` sum to at least `b`
  have hpair (j : ι) (ω : ι → Bool) : b ≤ e j ω + e j (flip j ω) := by
    have hset : {ω' : ι → Bool | ω' j ≠ flip j ω j} = {ω' | ω' j ≠ ω j}ᶜ := by
      ext ω'
      simp only [flip, Function.update_self, mem_ofPred_eq, mem_compl_iff]
      cases ω' j <;> cases ω j <;> simp
    have htv := abs_measureReal_sub_le_tvDist_div_two (μ := κ ∘ₘ P ω) (ν := κ ∘ₘ P (flip j ω))
      (by simp) {ω' | ω' j ≠ ω j}
    have hdp := Measure.tvDist_comp_le κ (P ω) (P (flip j ω))
    simp only [e, hset, probReal_compl_eq_one_sub
      (measurableSet_apply_ne (β := fun _ ↦ Bool) j (ω j))]
    linarith [hb ω (flip j ω) (hammingDist_update_eq_one ω j (by simp)),
      neg_abs_le ((κ ∘ₘ P ω).real {ω' | ω' j ≠ ω j} -
      (κ ∘ₘ P (flip j ω)).real {ω' | ω' j ≠ ω j})]
  -- averaging over the cube, coordinate by coordinate
  have hcoord (j : ι) : (Fintype.card (ι → Bool) : ℝ) * b / 2 ≤ ∑ ω, e j ω := by
    have hre : ∑ ω, e j (flip j ω) = ∑ ω, e j ω :=
      Fintype.sum_equiv (Bool.involutive_not.update (a := j)).toPerm _ _ fun ω ↦ rfl
    have := Finset.card_nsmul_le_sum Finset.univ _ _ fun ω _ ↦ hpair j ω
    simp only [Finset.card_univ, nsmul_eq_mul, Finset.sum_add_distrib, hre] at this
    linarith
  have hsum : (Fintype.card (ι → Bool) : ℝ) * ((Fintype.card ι : ℝ) / 2 * b) ≤
      ∑ ω, ∫ ω', (hammingDist ω' ω : ℝ) ∂(κ ∘ₘ P ω) := by
    rw [Finset.sum_congr rfl fun ω _ ↦ integral_hammingDist_eq_sum _ ω, Finset.sum_comm]
    have := Finset.card_nsmul_le_sum Finset.univ _ _ fun j _ ↦ hcoord j
    simp only [Finset.card_univ, nsmul_eq_mul] at this
    nlinarith [this]
  have hsup : ∑ ω, ∫ ω', (hammingDist ω' ω : ℝ) ∂(κ ∘ₘ P ω) ≤
      (Fintype.card (ι → Bool) : ℝ) * ⨆ ω, ∫ ω', (hammingDist ω' ω : ℝ) ∂(κ ∘ₘ P ω) := by
    simpa only [Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ _ _ fun ω _ ↦
        le_ciSup (f := fun ω : ι → Bool ↦ ∫ ω', (hammingDist ω' ω : ℝ) ∂(κ ∘ₘ P ω))
          (Set.finite_range _).bddAbove ω
  exact le_of_mul_le_mul_left (hsum.trans hsup) (by exact_mod_cast Fintype.card_pos)

/-- **Assouad's lemma.** For probability measures `P ω` indexed by the cube `ι → Bool` and every
estimator `κ : Kernel X (ι → Bool)`, the worst expected Hamming loss is at least
`(Fintype.card ι / 2) * min (1 - tvDist (P ω) (P ω') / 2)`, the minimum over neighbouring vertices
`ω`, `ω'`. For empty `ι` both sides are `0`. -/
theorem assouad (P : (ι → Bool) → Measure X) [∀ ω, IsProbabilityMeasure (P ω)]
    (κ : Kernel X (ι → Bool)) [IsMarkovKernel κ] :
    (Fintype.card ι : ℝ) / 2 * ⨅ p : {p : (ι → Bool) × (ι → Bool) // hammingDist p.1 p.2 = 1},
        (1 - tvDist (P p.val.1) (P p.val.2) / 2) ≤
      ⨆ ω, ∫ ω', (hammingDist ω' ω : ℝ) ∂(κ ∘ₘ P ω) :=
  card_div_two_mul_le_iSup_integral_hammingDist P κ fun ω ω' h ↦
    ciInf_le (Set.finite_range _).bddBelow (⟨(ω, ω'), h⟩ :
      {p : (ι → Bool) × (ι → Bool) // hammingDist p.1 p.2 = 1})

/-- **Assouad's lemma in Kullback–Leibler form.** If `klDiv (P ω) (P ω') ≤ α` for all neighbouring
vertices, with `0 ≤ α`, then every estimator `κ : Kernel X (ι → Bool)` has worst expected Hamming
loss at least `(Fintype.card ι / 2) * max (exp (-α) / 2) (1 - √(α / 2))`. -/
theorem assouad_klDiv (P : (ι → Bool) → Measure X) [∀ ω, IsProbabilityMeasure (P ω)] {α : ℝ}
    (hα0 : 0 ≤ α) (hα : ∀ ω ω', hammingDist ω ω' = 1 → klDiv (P ω) (P ω') ≤ ENNReal.ofReal α)
    (κ : Kernel X (ι → Bool)) [IsMarkovKernel κ] :
    (Fintype.card ι : ℝ) / 2 * max (Real.exp (-α) / 2) (1 - √(α / 2)) ≤
      ⨆ ω, ∫ ω', (hammingDist ω' ω : ℝ) ∂(κ ∘ₘ P ω) :=
  card_div_two_mul_le_iSup_integral_hammingDist P κ fun ω ω' h ↦
    max_exp_neg_div_two_one_sub_sqrt_le_one_sub_tvDist_div_two hα0 (hα ω ω' h)

/-- **Assouad's lemma for parameters in a pseudometric space.** If the parameters
`θ : (ι → Bool) → Y` satisfy `c * hammingDist ω ω' ≤ dist (θ ω) (θ ω') ^ 2`, then every estimator
`κ : Kernel X Y` has worst squared distance risk, an extended integral, at least
`(c / 8) * Fintype.card ι * min (1 - tvDist (P ω) (P ω') / 2)`, the minimum over neighbouring
vertices. For `c ≤ 0` the bound is `0`. -/
theorem assouad_metric {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (P : (ι → Bool) → Measure X) [∀ ω, IsProbabilityMeasure (P ω)]
    (θ : (ι → Bool) → Y) {c : ℝ} (hθ : ∀ ω ω', c * hammingDist ω ω' ≤ dist (θ ω) (θ ω') ^ 2)
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    ENNReal.ofReal (c / 8 * Fintype.card ι * ⨅ p : {p : (ι → Bool) × (ι → Bool) //
        hammingDist p.1 p.2 = 1}, (1 - tvDist (P p.val.1) (P p.val.2) / 2)) ≤
      ⨆ ω, ∫⁻ y, ENNReal.ofReal (dist y (θ ω) ^ 2) ∂(κ ∘ₘ P ω) := by
  classical
  set I := ⨅ p : {p : (ι → Bool) × (ι → Bool) // hammingDist p.1 p.2 = 1},
    (1 - tvDist (P p.val.1) (P p.val.2) / 2)
  rcases le_or_gt c 0 with hc | hc
  · have hI : 0 ≤ I := Real.iInf_nonneg fun p ↦ sub_nonneg.2 tvDist_div_two_le_one
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) hI)]
    exact zero_le
  -- the nearest-index test `w`, through an enumeration of the cube
  let e := Fintype.equivFin (ι → Bool)
  let w : Y → ι → Bool := fun y ↦ e.symm (nearestIndex (θ ∘ e.symm) y)
  have hw : Measurable w := (measurable_of_countable _).comp (measurable_nearestIndex _)
  have hwd (y : Y) (ω : ι → Bool) : c * hammingDist (w y) ω ≤ 4 * dist y (θ ω) ^ 2 := by
    have h := dist_nearestIndex_le_two_mul (θ ∘ e.symm) y (e ω)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
    calc c * hammingDist (w y) ω ≤ dist (θ (w y)) (θ ω) ^ 2 := hθ _ _
      _ ≤ (2 * dist y (θ ω)) ^ 2 := by gcongr
      _ = 4 * dist y (θ ω) ^ 2 := by ring
  have := Kernel.IsMarkovKernel.map κ hw
  have hA := assouad P (κ.map w)
  obtain ⟨ω₀, hω₀⟩ := exists_eq_ciSup_of_finite
    (f := fun ω ↦ ∫ ω', (hammingDist ω' ω : ℝ) ∂(κ.map w ∘ₘ P ω))
  rw [← hω₀, ← Measure.map_comp _ _ hw] at hA
  refine le_trans ?_ (le_iSup _ ω₀)
  calc ENNReal.ofReal (c / 8 * Fintype.card ι * I)
      ≤ ENNReal.ofReal (c / 4 * ∫ ω', (hammingDist ω' ω₀ : ℝ) ∂((κ ∘ₘ P ω₀).map w)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ c / 4)]
    _ = ∫⁻ ω', ENNReal.ofReal (c / 4 * hammingDist ω' ω₀) ∂((κ ∘ₘ P ω₀).map w) := by
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (Integrable.of_finite)
          (ae_of_all _ fun _ ↦ by positivity)]
    _ = ∫⁻ y, ENNReal.ofReal (c / 4 * hammingDist (w y) ω₀) ∂(κ ∘ₘ P ω₀) :=
        lintegral_map (measurable_of_countable _) hw
    _ ≤ _ := lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (by nlinarith [hwd y ω₀])

/-- **Assouad's lemma for the minimax risk.** For a data generating kernel `P : Kernel Θ X`, a map
`g : Θ → Y` into a pseudometric space and parameters `θ : (ι → Bool) → Θ` with
`c * hammingDist ω ω' ≤ dist (g (θ ω)) (g (θ ω')) ^ 2`, Mathlib's minimax risk under the squared
distance loss is at least `(c / 8) * Fintype.card ι * min (1 - tvDist (P (θ ω)) (P (θ ω')) / 2)`,
the minimum over neighbouring vertices. -/
theorem minimaxRisk_ge_of_assouad {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ X) [IsMarkovKernel P]
    (g : Θ → Y) (θ : (ι → Bool) → Θ) {c : ℝ}
    (hθ : ∀ ω ω', c * hammingDist ω ω' ≤ dist (g (θ ω)) (g (θ ω')) ^ 2) :
    ENNReal.ofReal (c / 8 * Fintype.card ι * ⨅ p : {p : (ι → Bool) × (ι → Bool) //
        hammingDist p.1 p.2 = 1}, (1 - tvDist (P (θ p.val.1)) (P (θ p.val.2)) / 2)) ≤
      minimaxRisk (fun θ y ↦ ENNReal.ofReal (dist y (g θ) ^ 2)) P := by
  rw [minimaxRisk]
  -- the risk at every vertex `θ ω` is at most the worst risk over `Θ`
  exact le_iInf₂ fun κ _ ↦ (assouad_metric (fun ω ↦ P (θ ω)) (fun ω ↦ g (θ ω)) hθ κ).trans <|
    iSup_le fun ω ↦ le_iSup_of_le (θ ω) (by rw [Kernel.comp_apply])

/-- **Assouad's lemma for the minimax risk in Kullback–Leibler form.** For a data generating kernel
`P : Kernel Θ X`, a map `g : Θ → Y` into a pseudometric space and parameters
`θ : (ι → Bool) → Θ` with `c * hammingDist ω ω' ≤ dist (g (θ ω)) (g (θ ω')) ^ 2`, if
`klDiv (P (θ ω)) (P (θ ω')) ≤ α` for all neighbouring vertices, with `0 ≤ α`, then Mathlib's
minimax risk under the squared distance loss is at least
`(c / 8) * Fintype.card ι * max (exp (-α) / 2) (1 - √(α / 2))`. -/
theorem minimaxRisk_ge_of_assouad_klDiv {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {Θ : Type*} [MeasurableSpace Θ] (P : Kernel Θ X) [IsMarkovKernel P]
    (g : Θ → Y) (θ : (ι → Bool) → Θ) {c α : ℝ}
    (hθ : ∀ ω ω', c * hammingDist ω ω' ≤ dist (g (θ ω)) (g (θ ω')) ^ 2) (hα0 : 0 ≤ α)
    (hα : ∀ ω ω', hammingDist ω ω' = 1 → klDiv (P (θ ω)) (P (θ ω')) ≤ ENNReal.ofReal α) :
    ENNReal.ofReal (c / 8 * Fintype.card ι * max (Real.exp (-α) / 2) (1 - √(α / 2))) ≤
      minimaxRisk (fun θ y ↦ ENNReal.ofReal (dist y (g θ) ^ 2)) P := by
  classical
  have hM : 0 ≤ max (Real.exp (-α) / 2) (1 - √(α / 2)) := le_max_of_le_left (by positivity)
  rcases le_total c 0 with hc | hc
  · refine (ENNReal.ofReal_of_nonpos ?_).trans_le zero_le
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)) hM
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
  · simp
  have : Nonempty {p : (ι → Bool) × (ι → Bool) // hammingDist p.1 p.2 = 1} :=
    ⟨⟨(fun _ ↦ false, Function.update (fun _ ↦ false) j true),
      hammingDist_update_eq_one _ j (by simp)⟩⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (minimaxRisk_ge_of_assouad P g θ hθ)
  gcongr
  exact le_ciInf fun p ↦
    max_exp_neg_div_two_one_sub_sqrt_le_one_sub_tvDist_div_two hα0 (hα _ _ p.property)

end TauCeti
