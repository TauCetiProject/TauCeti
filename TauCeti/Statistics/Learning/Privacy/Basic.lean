/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Kernel.Composition.MeasureComp
-- Proof-only: a path of single-record changes between two data sets.
import TauCeti.InformationTheory.Hamming
-- Proof-only: affine domination of measures extends from sets to `[0, 1]`-valued functions.
import TauCeti.MeasureTheory.Integral.LayerCake
-- Proof-only: the lower integral of a product of functions of independent coordinates.
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Differential privacy: definitions, post-processing and group privacy

A randomized algorithm on data sets of `n` records is a map `M : (Fin n → X) → Measure Y`. It is
`(ε, δ)`-differentially private (`TauCeti.IsDifferentiallyPrivate M ε δ`) when, for any two data
sets `D, D'` that differ in at most one record (`hammingDist D D' ≤ 1`) and every measurable event
`A`, `(M D).real A ≤ e^ε (M D').real A + δ` (Dwork–Roth, *The algorithmic foundations of
differential privacy*, 2014, Def 2.4, p. 17, with neighbours differing by substitution of a
record). A release mechanism, a measure-valued map `Q : X → Measure Y`, is `ε`-locally private
(`TauCeti.IsLocallyPrivate Q ε`) when `(Q x).real B ≤ e^ε (Q x').real B` for all inputs `x, x'`
and measurable `B`; this is `ε`-differential privacy of `Q` on data sets of one record. Neither
predicate requires the values to be probability measures; when they are, these are the familiar
inequalities between the probabilities `P(M(D) ∈ A)`, respectively `Q(B | x)`.

The privacy inequality is stated for the real values `Measure.real` of the measures; for finite
measures and `δ ≥ 0` it is equivalent to the same inequality in `ℝ≥0∞`
(`TauCeti.isDifferentiallyPrivate_iff_measure_le`), in which form it extends from events to
functions with values in `[0, 1]` (`TauCeti.IsDifferentiallyPrivate.lintegral_le`).

## Main results

* `TauCeti.IsDifferentiallyPrivate.lintegral_le`: the function form of the privacy inequality,
  `∫⁻ f d(M D) ≤ e^ε ∫⁻ f d(M D') + δ` for `f ≤ 1`.
* `TauCeti.IsDifferentiallyPrivate.postProcess`: for algorithms with finite measures as values,
  post-processing by a Markov kernel preserves `(ε, δ)`-differential privacy (Dwork–Roth,
  Prop 2.1, p. 19).
* `TauCeti.IsDifferentiallyPrivate.measureReal_le_of_hammingDist_le`: group privacy, an
  `ε`-differentially private algorithm compares data sets at Hamming distance at most `k` with the
  factor `e^(kε)` (Dwork–Roth, Thm 2.2, p. 20).
* `TauCeti.IsDifferentiallyPrivate.comp_pi_le_smul`: group privacy for independent records. If `M`
  is `ε`-differentially private and the `n` records are independent with law `P`, the law of the
  release is at most `(P {x₀} + e^ε P {x₀}ᶜ)^n` times the release law at the data set with all
  records equal to `x₀`.
* `TauCeti.isDifferentiallyPrivate_postProcess`: the conjunction of post-processing, for
  probability measures as values and Markov kernels, and group privacy for `δ = 0`.
* `TauCeti.isLocallyPrivate_iff_isDifferentiallyPrivate`: local privacy is differential privacy
  on data sets of one record; `TauCeti.IsLocallyPrivate.postProcess` is post-processing for it.
* `TauCeti.IsLocallyPrivate.nonneg`: a locally private
  release mechanism that gives some set nonzero probability has `ε ≥ 0`.

The layer-cake proof of the function form follows the first stage of the proof of
`CKSD.isDifferentiallyPrivate_compProd` in lean-CKSD (<https://github.com/bjbraams/lean-CKSD>),
file `CKSD/Learning/Privacy/Basic.lean`, whose privacy predicate is stated for kernels and an
arbitrary neighbour relation in `ℝ≥0∞`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti

variable {X Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y'] {n : ℕ}

/-! ### Differential privacy -/

/-- `(ε, δ)`-differential privacy of a randomized algorithm on data sets of `n` records: for data
sets differing in at most one record and every measurable event,
`(M D).real A ≤ e^ε (M D').real A + δ`. -/
def IsDifferentiallyPrivate [DecidableEq X] (M : (Fin n → X) → Measure Y) (ε δ : ℝ) : Prop :=
  ∀ D D' : Fin n → X, hammingDist D D' ≤ 1 → ∀ A : Set Y, MeasurableSet A →
    (M D).real A ≤ Real.exp ε * (M D').real A + δ

section DifferentiallyPrivate

variable [DecidableEq X] {M : (Fin n → X) → Measure Y} {ε ε' δ δ' : ℝ}

/-- The defining property of `(ε, δ)`-differential privacy. -/
@[simp]
theorem isDifferentiallyPrivate_iff :
    IsDifferentiallyPrivate M ε δ ↔ ∀ D D' : Fin n → X, hammingDist D D' ≤ 1 →
      ∀ A : Set Y, MeasurableSet A → (M D).real A ≤ Real.exp ε * (M D').real A + δ :=
  Iff.rfl

/-- The privacy inequality for one pair of neighbouring data sets and one measurable event. -/
theorem IsDifferentiallyPrivate.measureReal_le (h : IsDifferentiallyPrivate M ε δ)
    {D D' : Fin n → X} (hD : hammingDist D D' ≤ 1) {A : Set Y} (hA : MeasurableSet A) :
    (M D).real A ≤ Real.exp ε * (M D').real A + δ :=
  h D D' hD A hA

/-- Once there is a data set, the additive parameter of a private algorithm is nonnegative. -/
theorem IsDifferentiallyPrivate.delta_nonneg (h : IsDifferentiallyPrivate M ε δ)
    (D : Fin n → X) : 0 ≤ δ := by
  simpa using h.measureReal_le (D := D) (D' := D) (by simp) MeasurableSet.empty

/-- Differential privacy is monotone in both parameters. -/
theorem IsDifferentiallyPrivate.mono (h : IsDifferentiallyPrivate M ε δ) (hε : ε ≤ ε')
    (hδ : δ ≤ δ') : IsDifferentiallyPrivate M ε' δ' := fun D D' hD A hA ↦ by
  have := h.measureReal_le hD hA
  have : Real.exp ε * (M D').real A ≤ Real.exp ε' * (M D').real A := by gcongr
  linarith

/-- For finite measures and `δ ≥ 0`, differential privacy is the same inequality in `ℝ≥0∞`:
`M D A ≤ e^ε M D' A + δ`. -/
theorem isDifferentiallyPrivate_iff_measure_le (hM : ∀ D, IsFiniteMeasure (M D)) (hδ : 0 ≤ δ) :
    IsDifferentiallyPrivate M ε δ ↔ ∀ D D' : Fin n → X, hammingDist D D' ≤ 1 →
      ∀ A : Set Y, MeasurableSet A →
        M D A ≤ ENNReal.ofReal (Real.exp ε) * M D' A + ENNReal.ofReal δ := by
  refine forall₄_congr fun D D' _ A ↦ forall_congr' fun _ ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := M D'),
    ← ENNReal.ofReal_mul (Real.exp_pos ε).le, ← ENNReal.ofReal_add (by positivity) hδ,
    ENNReal.ofReal_le_ofReal_iff (by positivity)]

/-- **Function form of differential privacy.** For finite measures, the privacy inequality
extends from events to functions with values at most `1`:
`∫⁻ f d(M D) ≤ e^ε ∫⁻ f d(M D') + δ`. -/
theorem IsDifferentiallyPrivate.lintegral_le (h : IsDifferentiallyPrivate M ε δ)
    (hM : ∀ D, IsFiniteMeasure (M D)) {D D' : Fin n → X} (hD : hammingDist D D' ≤ 1)
    {f : Y → ℝ≥0∞} (hf : ∀ y, f y ≤ 1) :
    ∫⁻ y, f y ∂M D ≤ ENNReal.ofReal (Real.exp ε) * ∫⁻ y, f y ∂M D' + ENNReal.ofReal δ :=
  lintegral_le_mul_lintegral_add_of_forall_measure_le
    ((isDifferentiallyPrivate_iff_measure_le hM (h.delta_nonneg D)).1 h D D' hD) hf

/-- **Post-processing** (Dwork–Roth, Prop 2.1). Applying a Markov kernel (or the zero kernel) to
the output of an `(ε, δ)`-differentially private algorithm with finite measures as values gives
an `(ε, δ)`-differentially private algorithm. -/
theorem IsDifferentiallyPrivate.postProcess (h : IsDifferentiallyPrivate M ε δ)
    (hM : ∀ D, IsFiniteMeasure (M D)) (K : Kernel Y Y') [IsZeroOrMarkovKernel K] :
    IsDifferentiallyPrivate (fun D ↦ K ∘ₘ M D) ε δ := by
  rcases isEmpty_or_nonempty (Fin n → X) with hX | ⟨⟨D₀⟩⟩
  · exact fun D ↦ hX.elim D
  refine (isDifferentiallyPrivate_iff_measure_le (fun _ ↦ inferInstance)
    (h.delta_nonneg D₀)).2 fun D D' hD A hA ↦ ?_
  simp only [Measure.bind_apply hA K.aemeasurable]
  exact h.lintegral_le hM hD fun _ ↦ prob_le_one

/-- **Group privacy** (Dwork–Roth, Thm 2.2). An `ε`-differentially private algorithm compares
data sets at Hamming distance at most `k` with the factor `e^(kε)`. -/
theorem IsDifferentiallyPrivate.measureReal_le_of_hammingDist_le
    (h : IsDifferentiallyPrivate M ε 0) {k : ℕ} {D D' : Fin n → X} (hD : hammingDist D D' ≤ k)
    {A : Set Y} (hA : MeasurableSet A) :
    (M D).real A ≤ Real.exp (k * ε) * (M D').real A := by
  induction k generalizing D with
  | zero =>
    rw [Nat.le_zero, hammingDist_eq_zero] at hD
    simp [hD]
  | succ k ih =>
    obtain ⟨E, hDE, hED⟩ := exists_hammingDist_le_one_and_hammingDist_le hD
    calc (M D).real A ≤ Real.exp ε * (M E).real A := by simpa using h.measureReal_le hDE hA
      _ ≤ Real.exp ε * (Real.exp (k * ε) * (M D').real A) := by gcongr; exact ih hED
      _ = Real.exp ((k + 1 : ℕ) * ε) * (M D').real A := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring

-- For infinite mass and a nonempty sample the proposed bound is already infinite.
omit [DecidableEq X] in
private theorem lintegral_prod_le_pow [MeasurableSpace X] (P : Measure X) (x₀ : X)
    {g : X → ℝ≥0∞} (hg : Measurable g)
    (hint : ∫⁻ x, g x ∂P ≤ P {x₀} + ENNReal.ofReal (Real.exp ε) * P {x₀}ᶜ) :
    (∫⁻ D, ∏ i, g (D i) ∂(Measure.pi fun _ : Fin n ↦ P)) ≤
      (P {x₀} + ENNReal.ofReal (Real.exp ε) * P {x₀}ᶜ) ^ n := by
  by_cases hP : P Set.univ = ⊤
  · rcases n with _ | n
    · rw [Measure.pi_of_empty _ (fun _ ↦ x₀)]
      simp
    have ht : P {x₀} + P {x₀}ᶜ = ⊤ := by
      apply top_unique
      simpa [hP] using measure_union_le (μ := P) {x₀} {x₀}ᶜ
    rcases ENNReal.add_eq_top.1 ht with h | h
    · simp [h]
    · simp [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos ε)).ne']
  have : IsFiniteMeasure P := ⟨lt_top_iff_ne_top.2 hP⟩
  rw [lintegral_fintype_prod_eq_prod (fun _ ↦ P) fun _ ↦ hg, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  gcongr

/-- **Group privacy for independent records.** Let `M` be an `ε`-differentially private finite
kernel and let the `n` records be independent with law `P`. Then the law of the release is at most
`(P {x₀} + e^ε P {x₀}ᶜ)^n` times the law of the release at the data set with all records equal
to `x₀`. -/
theorem IsDifferentiallyPrivate.comp_pi_le_smul [MeasurableSpace X]
    {M : Kernel (Fin n → X) Y} [IsFiniteKernel M]
    (h : IsDifferentiallyPrivate (fun D ↦ M D) ε 0) (P : Measure X) (x₀ : X) :
    M ∘ₘ (Measure.pi fun _ : Fin n ↦ P) ≤
      (P {x₀} + ENNReal.ofReal (Real.exp ε) * P {x₀}ᶜ) ^ n • M fun _ ↦ x₀ := by
  classical
  -- A measurable cover can only increase the number of records charged by group privacy.
  let T := toMeasurable P {x₀}ᶜ
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hsub : {x₀}ᶜ ⊆ T := subset_toMeasurable _ _
  let g : X → ℝ≥0∞ := fun x ↦ if x ∈ T then ENNReal.ofReal (Real.exp ε) else 1
  have hg : Measurable g := Measurable.ite hT measurable_const measurable_const
  have hint : ∫⁻ x, g x ∂P ≤ P {x₀} + ENNReal.ofReal (Real.exp ε) * P {x₀}ᶜ := by
    have ht : Set.EqOn g (fun _ ↦ ENNReal.ofReal (Real.exp ε)) T := fun _ hx ↦ ite_eq_left hx
    have hc : Set.EqOn g (fun _ ↦ 1) Tᶜ := fun _ hx ↦ ite_eq_right hx
    rw [← lintegral_add_compl g hT, setLIntegral_congr_fun hT ht,
      setLIntegral_congr_fun hT.compl hc, setLIntegral_const, setLIntegral_const,
      one_mul, add_comm, show P T = P {x₀}ᶜ from measure_toMeasurable _]
    exact add_le_add_left (measure_mono (by simpa using Set.compl_subset_compl.mpr hsub)) _
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [Measure.bind_apply hA M.aemeasurable, smul_apply, smul_eq_mul]
  calc ∫⁻ D, M D A ∂(Measure.pi fun _ : Fin n ↦ P)
      ≤ ∫⁻ D, (∏ i, g (D i)) * M (fun _ ↦ x₀) A ∂(Measure.pi fun _ : Fin n ↦ P) :=
        lintegral_mono fun D ↦ by
          have hd : hammingDist D (fun _ ↦ x₀) ≤
              (Finset.univ.filter fun i ↦ D i ∈ T).card :=
            Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ hx ↦ hsub hx)
          have he := ENNReal.ofReal_le_ofReal (h.measureReal_le_of_hammingDist_le hd hA)
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ofReal_measureReal,
            ofReal_measureReal, Real.exp_natCast_mul, ENNReal.ofReal_pow (Real.exp_pos ε).le] at he
          simpa only [g, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
            using he
    _ ≤ _ := by
      rw [lintegral_mul_const' _ _ (measure_ne_top _ _)]
      exact mul_le_mul_left (lintegral_prod_le_pow P x₀ hg hint) _

/-- **Post-processing and group privacy** (Dwork–Roth, Prop 2.1 and Thm 2.2): a Markov kernel
applied to a private release with probability measures as values is private with the same
parameters, and an `ε`-private algorithm compares data sets at Hamming distance at most `k` with
the factor `e^(kε)`. -/
theorem isDifferentiallyPrivate_postProcess (M : (Fin n → X) → Measure Y)
    (hM : ∀ D, IsProbabilityMeasure (M D)) (ε δ : ℝ) (hdp : IsDifferentiallyPrivate M ε δ) :
    (∀ K : Kernel Y Y', IsMarkovKernel K → IsDifferentiallyPrivate (fun D ↦ K ∘ₘ M D) ε δ) ∧
      (δ = 0 → ∀ k : ℕ, ∀ D D' : Fin n → X, hammingDist D D' ≤ k → ∀ A : Set Y,
        MeasurableSet A → (M D).real A ≤ Real.exp (k * ε) * (M D').real A) := by
  refine ⟨fun K _ ↦ hdp.postProcess (fun D ↦ inferInstance) K, ?_⟩
  rintro rfl k D D' hD A hA
  exact hdp.measureReal_le_of_hammingDist_le hD hA

/-- An algorithm whose output law is the same on neighbouring data sets is
`(0, 0)`-differentially private. -/
theorem isDifferentiallyPrivate_of_forall_eq
    (h : ∀ D D' : Fin n → X, hammingDist D D' ≤ 1 → M D = M D') :
    IsDifferentiallyPrivate M 0 0 := fun D D' hD A _ ↦ by
  simp [h D D' hD]

/-- A constant algorithm is `(0, 0)`-differentially private. -/
theorem _root_.MeasureTheory.Measure.isDifferentiallyPrivate_const (ν : Measure Y) :
    IsDifferentiallyPrivate (fun _ : Fin n → X ↦ ν) 0 0 :=
  isDifferentiallyPrivate_of_forall_eq fun _ _ _ ↦ rfl

/-- Every algorithm with probability measures (or zero measures) as values is
`(ε, δ)`-differentially private when `δ ≥ 1`. -/
theorem isDifferentiallyPrivate_of_one_le (hM : ∀ D, IsZeroOrProbabilityMeasure (M D))
    (hδ : 1 ≤ δ) : IsDifferentiallyPrivate M ε δ := fun D D' _ A _ ↦ by
  have : (M D).real A ≤ 1 := measureReal_le_one
  have : 0 ≤ Real.exp ε * (M D').real A := by positivity
  linarith

end DifferentiallyPrivate

/-! ### Local privacy -/

/-- `ε`-local privacy of a release mechanism, a measure-valued map `Q : X → Measure Y`:
`(Q x).real B ≤ e^ε (Q x').real B` for all inputs `x, x'` and measurable `B`. -/
def IsLocallyPrivate (Q : X → Measure Y) (ε : ℝ) : Prop :=
  ∀ x x' : X, ∀ B : Set Y, MeasurableSet B → (Q x).real B ≤ Real.exp ε * (Q x').real B

section LocallyPrivate

variable {Q : X → Measure Y} {ε ε' : ℝ}

/-- The defining property of `ε`-local privacy. -/
@[simp]
theorem isLocallyPrivate_iff :
    IsLocallyPrivate Q ε ↔ ∀ x x' : X, ∀ B : Set Y, MeasurableSet B →
      (Q x).real B ≤ Real.exp ε * (Q x').real B :=
  Iff.rfl

/-- The local privacy inequality for one pair of inputs and one measurable event. -/
theorem IsLocallyPrivate.measureReal_le (h : IsLocallyPrivate Q ε) (x x' : X) {B : Set Y}
    (hB : MeasurableSet B) : (Q x).real B ≤ Real.exp ε * (Q x').real B :=
  h x x' B hB

/-- Local privacy is monotone in the parameter. -/
theorem IsLocallyPrivate.mono (h : IsLocallyPrivate Q ε) (hε : ε ≤ ε') :
    IsLocallyPrivate Q ε' := fun x x' B hB ↦
  (h.measureReal_le x x' hB).trans (by gcongr)

/-- An `ε`-locally private release mechanism that gives some set nonzero probability has
`ε ≥ 0`. The set need not be measurable: its measurable hull has the same measure. -/
theorem IsLocallyPrivate.nonneg (h : IsLocallyPrivate Q ε) {x : X}
    {B : Set Y} (hx : (Q x).real B ≠ 0) : 0 ≤ ε := by
  have h1 := h.measureReal_le x x (measurableSet_toMeasurable (Q x) B)
  have hpos : 0 < (Q x).real (toMeasurable (Q x) B) := by
    rw [measureReal_def, measure_toMeasurable, ← measureReal_def]
    exact measureReal_nonneg.lt_of_ne' hx
  exact Real.one_le_exp_iff.1 (le_of_mul_le_mul_right (by linarith) hpos)

/-- Local privacy is differential privacy, with `δ = 0`, on data sets of one record. -/
theorem isLocallyPrivate_iff_isDifferentiallyPrivate [DecidableEq X] :
    IsLocallyPrivate Q ε ↔ IsDifferentiallyPrivate (fun D : Fin 1 → X ↦ Q (D 0)) ε 0 := by
  refine ⟨fun h D D' _ A hA ↦ by simpa using h.measureReal_le (D 0) (D' 0) hA,
    fun h x x' B hB ↦ ?_⟩
  simpa using h.measureReal_le (hammingDist_le_one_of_subsingleton (fun _ ↦ x) fun _ ↦ x') hB

/-- For finite measures, local privacy is the same inequality in `ℝ≥0∞`:
`Q x B ≤ e^ε Q x' B`. -/
theorem isLocallyPrivate_iff_measure_le (hQ : ∀ x, IsFiniteMeasure (Q x)) :
    IsLocallyPrivate Q ε ↔
      ∀ x x' : X, ∀ B : Set Y, MeasurableSet B → Q x B ≤ ENNReal.ofReal (Real.exp ε) * Q x' B := by
  refine forall₃_congr fun x x' B ↦ forall_congr' fun _ ↦ ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := Q x'),
    ← ENNReal.ofReal_mul (Real.exp_pos ε).le, ENNReal.ofReal_le_ofReal_iff (by positivity)]

/-- **Post-processing** for local privacy: applying a Markov kernel (or the zero kernel) to the
releases of an `ε`-locally private release mechanism with finite measures as values gives an
`ε`-locally private release mechanism. -/
theorem IsLocallyPrivate.postProcess (h : IsLocallyPrivate Q ε) (hQ : ∀ x, IsFiniteMeasure (Q x))
    (K : Kernel Y Y') [IsZeroOrMarkovKernel K] : IsLocallyPrivate (fun x ↦ K ∘ₘ Q x) ε := by
  classical
  exact isLocallyPrivate_iff_isDifferentiallyPrivate.2 <|
    (isLocallyPrivate_iff_isDifferentiallyPrivate.1 h).postProcess (fun D ↦ hQ (D 0)) K

end LocallyPrivate

end TauCeti
