/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Experiments.Risk
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Measure.Decomposition.CommonDensity
import TauCeti.Probability.Kernel.RandomizationCompactness
import TauCeti.Statistics.Decision.FiniteGame

/-!
# Blackwell's comparison of experiments

An experiment `P` is *more informative* than an experiment `Q` with the same parameter set if, in
every decision problem with finitely many actions and a bounded loss, every randomized rule based
on an observation from `Q` is matched by a randomized rule based on an observation from `P` whose
risk is at most as large at every parameter. A garbling of `P` is less informative than `P`,
because a rule for the garbled observation can be applied after the garbling kernel. Blackwell's
theorem is the converse, for a countable parameter set and an experiment `Q` on a standard Borel
space.

The proof has three steps.

* For finitely many parameters and actions, the matrices of action probabilities
  `(θ, a) ↦ (δ ∘ₘ P θ) {a}` of the randomized rules `δ` form a compact convex set, by
  `TauCeti.isCompact_convex_range_risk`. A matrix attained under `Q` but not under `P` would be
  strictly separated from this set, and the separating functional is a loss that contradicts the
  comparison of risks. Hence every rule for `Q` is simulated exactly by a rule for `P`.
* The observation from `Q` is embedded in `[0, 1]` and approximated pointwise by simple functions,
  whose laws under `Q`, at finitely many parameters, are attained by kernels from the observations
  of `P`.
* These kernels have a limit. Positive multiples of the laws `P θ` have densities with values in
  `[0, 1]` with respect to one finite measure (`MeasureTheory.exists_unitInterval_density`). The
  joint laws of the family of densities and the randomized value live on a compact metrizable
  space, so they converge weakly along an ultrafilter. In the limit, the conditional law of the
  second coordinate given the first is the garbling kernel (`TauCeti.exists_comp_eq_of_tendsto`).

## Main definitions

* `TauCeti.IsMoreInformative`: Blackwell's order on experiments.

## Main results

* `TauCeti.IsGarbling.isMoreInformative`: a garbling of an experiment is less informative.
* `TauCeti.IsMoreInformative.restrict`: the order is inherited by subsets of the parameter set.
* `TauCeti.isMoreInformative_iff_isGarbling`: Blackwell's comparison theorem.
* `TauCeti.IsMoreInformative.exists_comp_eq`: exact simulation of rules with actions in a standard
  Borel space.

## References

* D. Blackwell, "Comparison of experiments", *Proceedings of the Second Berkeley Symposium on
  Mathematical Statistics and Probability*, University of California Press, 1951, 93–102.
* D. Blackwell, "Equivalent comparisons of experiments", *Annals of Mathematical Statistics* 24
  (1953), 265–272.
* H. Strasser, *Mathematical Theory of Statistics*, de Gruyter, 1985, Corollary 55.11, pp. 282–283.

The separation step and the passage to the limit through the vector of densities are adapted from
B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), `CKSD/Inference/Blackwell`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

/-! ### The comparison of experiments -/

section Definition

variable {Θ X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- **Blackwell's order on experiments.** The experiment `P` is more informative than `Q` if for
every finite action set `Fin n` and every bounded loss, every randomized rule based on an
observation from `Q` is matched, at every parameter, by a randomized rule based on an observation
from `P` with risk at most its risk. The rule may depend on the loss.

For `n = 0` a randomized rule exists only when the observation space is empty, so the condition
says that `X` is empty if `Y` is. -/
def IsMoreInformative (P : Θ → Measure X) (Q : Θ → Measure Y) : Prop :=
  ∀ n : ℕ, ∀ L : Θ → Fin n → ℝ, (∃ C, ∀ θ a, |L θ a| ≤ C) →
    ∀ δ : Kernel Y (Fin n), IsMarkovKernel δ → ∃ δ' : Kernel X (Fin n), IsMarkovKernel δ' ∧
      ∀ θ, risk P L δ' θ ≤ risk Q L δ θ

/-- The defining condition of `TauCeti.IsMoreInformative`. -/
theorem isMoreInformative_iff (P : Θ → Measure X) (Q : Θ → Measure Y) :
    IsMoreInformative P Q ↔ ∀ n : ℕ, ∀ L : Θ → Fin n → ℝ, (∃ C, ∀ θ a, |L θ a| ≤ C) →
      ∀ δ : Kernel Y (Fin n), IsMarkovKernel δ → ∃ δ' : Kernel X (Fin n), IsMarkovKernel δ' ∧
        ∀ θ, risk P L δ' θ ≤ risk Q L δ θ := (Iff.rfl)

variable {P : Θ → Measure X} {Q : Θ → Measure Y} {R : Θ → Measure Z}

/-- A garbling of an experiment is less informative than it. -/
theorem IsGarbling.isMoreInformative (h : IsGarbling P Q) : IsMoreInformative P Q := by
  refine (isMoreInformative_iff P Q).2 fun n L _ δ _ ↦ ?_
  obtain ⟨κ, hκ, hrisk⟩ := h.exists_risk_eq δ L
  exact ⟨κ, hκ, fun θ ↦ (congrFun hrisk θ).le⟩

/-- Every experiment is more informative than itself. -/
@[refl]
theorem IsMoreInformative.refl (P : Θ → Measure X) : IsMoreInformative P P :=
  (IsGarbling.refl P).isMoreInformative

/-- Blackwell's order on experiments is transitive. -/
@[trans]
theorem IsMoreInformative.trans (hPQ : IsMoreInformative P Q) (hQR : IsMoreInformative Q R) :
    IsMoreInformative P R := by
  refine (isMoreInformative_iff P R).2 fun n L hL δ hδ ↦ ?_
  obtain ⟨δ', hδ', h'⟩ := (isMoreInformative_iff Q R).1 hQR n L hL δ hδ
  obtain ⟨δ'', hδ'', h''⟩ := (isMoreInformative_iff P Q).1 hPQ n L hL δ' hδ'
  exact ⟨δ'', hδ'', fun θ ↦ (h'' θ).trans (h' θ)⟩

instance : Trans (α := Θ → Measure X) (β := Θ → Measure Y) (γ := Θ → Measure Z)
    IsMoreInformative IsMoreInformative IsMoreInformative :=
  ⟨IsMoreInformative.trans⟩

/-- Restricting the parameter set preserves Blackwell's order on experiments. -/
theorem IsMoreInformative.restrict (h : IsMoreInformative P Q) (s : Set Θ) :
    IsMoreInformative (fun θ : s ↦ P θ) (fun θ : s ↦ Q θ) := by
  classical
  refine (isMoreInformative_iff _ _).2 fun n L ⟨C, hC⟩ δ hδ ↦ ?_
  obtain ⟨δ', hδ', hle⟩ := (isMoreInformative_iff P Q).1 h n
    (fun θ a ↦ if hθ : θ ∈ s then L ⟨θ, hθ⟩ a else 0) ⟨|C|, fun θ a ↦ by
      split_ifs
      · exact (hC _ a).trans (le_abs_self C)
      · simp⟩ δ hδ
  refine ⟨δ', hδ', fun θ ↦ ?_⟩
  simpa only [risk_def, θ.property, dite_eq_left, Subtype.coe_eta] using hle θ

/-- If `P` is more informative than an experiment with an empty observation space, then the
observation space of `P` is empty. -/
theorem IsMoreInformative.isEmpty [IsEmpty Y] (h : IsMoreInformative P Q) : IsEmpty X := by
  obtain ⟨δ, hδ, -⟩ := (isMoreInformative_iff P Q).1 h 0 0 ⟨0, fun _ a ↦ a.elim0⟩
    (Kernel.const Y 0) ⟨fun y ↦ isEmptyElim y⟩
  refine ⟨fun x ↦ ?_⟩
  have h1 : δ x univ = 1 := (hδ.isProbabilityMeasure x).measure_univ
  simp [univ_eq_empty_iff.2 (inferInstance : IsEmpty (Fin 0))] at h1

end Definition

/-! ### Finite actions: separation -/

section Finite

variable {Θ X Y : Type*} [Finite Θ] [MeasurableSpace X] [MeasurableSpace Y]
  {P : Θ → Measure X} {Q : Θ → Measure Y} [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]

/-- Simulation of finite-action rules for a finite parameter set. This is the separation step of
Blackwell's theorem; `TauCeti.IsMoreInformative.exists_comp_eq` allows countably many
parameters. -/
private theorem IsMoreInformative.exists_comp_eq_of_finite (h : IsMoreInformative P Q) {n : ℕ}
    (δ : Kernel Y (Fin n)) [IsMarkovKernel δ] :
    ∃ δ' : Kernel X (Fin n), IsMarkovKernel δ' ∧ ∀ θ, δ' ∘ₘ P θ = δ ∘ₘ Q θ := by
  classical
  let := Fintype.ofFinite Θ
  -- The matrix of action probabilities is a risk vector over the parameter set `Θ × Fin n`.
  let PP : Θ × Fin n → Measure X := fun p ↦ P p.1
  let loss : Θ × Fin n → Fin n → ℝ := fun p a ↦ if a = p.2 then 1 else 0
  let q : Θ × Fin n → ℝ := fun p ↦ (δ ∘ₘ Q p.1).real {p.2}
  have hrisk (δ' : Kernel X (Fin n)) [IsMarkovKernel δ'] (p : Θ × Fin n) :
      risk PP loss δ' p = (δ' ∘ₘ P p.1).real {p.2} := by
    rw [risk_eq_sum]
    simp [loss, PP]
  obtain ⟨hcompact, hconv⟩ := isCompact_convex_range_risk PP loss
  have hq : q ∈ range fun κ : {κ : Kernel X (Fin n) // IsMarkovKernel κ} ↦ risk PP loss κ.val := by
    by_contra hnot
    -- A functional separating `q` from the attainable matrices is a loss contradicting `h`.
    obtain ⟨f, u, hfu, huf⟩ :=
      geometric_hahn_banach_point_closed hconv hcompact.isClosed hnot
    let L : Θ → Fin n → ℝ := fun θ a ↦ f (Pi.single (θ, a) 1)
    have hf (r : Θ × Fin n → ℝ) : f r = ∑ θ, ∑ a, r (θ, a) * L θ a := by
      have hs (p : Θ × Fin n) : (fun j ↦ if p = j then (1 : ℝ) else 0) = Pi.single p 1 :=
        funext fun j ↦ by simp [Pi.single_apply, eq_comm]
      rw [← Fintype.sum_prod_type']
      simpa [L, hs] using LinearMap.pi_apply_eq_sum_univ (f : (Θ × Fin n → ℝ) →ₗ[ℝ] ℝ) r
    obtain ⟨δ', hδ', hle⟩ := (isMoreInformative_iff P Q).1 h n L
      ((Set.finite_range fun p : Θ × Fin n ↦ |L p.1 p.2|).bddAbove.imp
        fun C hC θ a ↦ hC ⟨(θ, a), rfl⟩) δ inferInstance
    refine (hfu.trans (huf _ ⟨⟨δ', hδ'⟩, rfl⟩)).not_ge ?_
    rw [hf, hf]
    refine Finset.sum_le_sum fun θ _ ↦ ?_
    simpa only [hrisk, q, risk_eq_sum] using hle θ
  obtain ⟨⟨δ', hδ'⟩, hδq⟩ := hq
  refine ⟨δ', hδ', fun θ ↦ Measure.ext_of_singleton fun a ↦ ?_⟩
  refine (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  rw [← hrisk δ' (θ, a)]
  exact congrFun hδq (θ, a)

/-- If `P` is more informative than `Q`, for a finite parameter set, then the laws under `Q` of
every simple function of the observation are attained by one kernel on the observations from
`P`. -/
private theorem IsMoreInformative.exists_comp_eq_map_simpleFunc (h : IsMoreInformative P Q)
    {E : Type*} [MeasurableSpace E] (s : SimpleFunc Y E) :
    ∃ κ : Kernel X E, IsMarkovKernel κ ∧ ∀ θ, κ ∘ₘ P θ = (Q θ).map s := by
  let e := s.range.equivFin
  let q : Y → Fin s.range.card := fun y ↦ e ⟨s y, s.mem_range_self y⟩
  have hq : Measurable q := by
    refine measurable_to_countable' fun a ↦ ?_
    have : q ⁻¹' {a} = s ⁻¹' {((e.symm a : s.range) : E)} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, q, ← Equiv.eq_symm_apply, Subtype.ext_iff]
    rw [this]
    exact s.measurableSet_fiber _
  have hr : Measurable fun a ↦ ((e.symm a : s.range) : E) := measurable_of_countable _
  obtain ⟨δ', hδ', hδ⟩ := h.exists_comp_eq_of_finite (Kernel.deterministic q hq)
  refine ⟨δ'.map fun a ↦ ((e.symm a : s.range) : E), Kernel.IsMarkovKernel.map _ hr,
    fun θ ↦ ?_⟩
  rw [← Measure.map_comp _ _ hr, hδ, Measure.deterministic_comp_eq_map, Measure.map_map hr hq]
  congr 1
  ext y
  simp [q]

end Finite

/-! ### Blackwell's theorem -/

/-- **Blackwell's comparison theorem.** For a countable parameter set and an experiment `Q` on a
standard Borel space, `P` is more informative than `Q` if and only if `Q` is a garbling of `P`:
one Markov kernel carries `P θ` to `Q θ` for every `θ`. The observation space of `P` is an
arbitrary measurable space, and the sampling laws need only be finite. If the observation space of
`Q` is empty, then both sides say that the observation space of `P` is empty. -/
theorem isMoreInformative_iff_isGarbling {Θ X Y : Type*} [Countable Θ] [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (P : Θ → Measure X) (Q : Θ → Measure Y)
    [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)] :
    IsMoreInformative P Q ↔ IsGarbling P Q := by
  refine ⟨fun h ↦ ?_, IsGarbling.isMoreInformative⟩
  rcases isEmpty_or_nonempty Y with hY | hY
  · have := h.isEmpty
    exact (isGarbling_iff P Q).2 ⟨Kernel.const X 0, ⟨fun x ↦ isEmptyElim x⟩,
      fun θ ↦ Subsingleton.elim _ _⟩
  let e : Y → unitInterval := unitInterval.sigmoid ∘ embeddingReal Y
  have he : MeasurableEmbedding e := measurableEmbedding_sigmoid_comp_embeddingReal Y
  -- Simple functions `s n` converging pointwise to the embedding `e` of `Y` in `[0, 1]`, and
  -- kernels `κ n` attaining their laws at the first `n` parameters.
  let s : ℕ → SimpleFunc Y unitInterval := SimpleFunc.approxOn e he.measurable univ 0 (mem_univ 0)
  obtain ⟨g, hg⟩ := exists_injective_nat Θ
  have hfin (n : ℕ) : Finite {θ | g θ ≤ n} := (finite_Iic n).preimage hg.injOn
  choose κ hκ hκs using fun n ↦ (h.restrict {θ | g θ ≤ n}).exists_comp_eq_map_simpleFunc (s n)
  obtain ⟨μ, c, u, hμ, hc, hu, hP⟩ := exists_unitInterval_density P
  have hsmul (K : Kernel X unitInterval) (θ : Θ) : K ∘ₘ (c θ • P θ) = c θ • (K ∘ₘ P θ) := by
    simpa only [ENNReal.smul_def] using Measure.comp_smul (c θ : ℝ≥0∞)
  obtain ⟨K, hK, hKe⟩ := exists_comp_eq_of_tendsto (P := fun θ ↦ c θ • P θ)
    (ν := fun θ ↦ c θ • (Q θ).map e) hu hP (κ := κ) (l := atTop) fun θ f ↦ by
      have hf := f.continuous.measurable
      have hlim : Tendsto (fun n ↦ ∫ y, f (s n y) ∂Q θ) atTop (𝓝 (∫ y, f (e y) ∂Q θ)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
          (fun n ↦ (hf.comp (s n).measurable).aestronglyMeasurable) (integrable_const _)
          (fun n ↦ ae_of_all _ fun y ↦ f.norm_coe_le_norm _) (ae_of_all _ fun y ↦ ?_)
        exact (f.continuous.tendsto _).comp
          (SimpleFunc.tendsto_approxOn he.measurable (mem_univ 0) (subset_closure (mem_univ _)))
      rw [integral_smul_nnreal_measure, integral_map he.measurable.aemeasurable
        hf.aestronglyMeasurable]
      refine (hlim.const_smul (c θ)).congr' ?_
      filter_upwards [eventually_ge_atTop (g θ)] with n hn
      rw [hsmul, integral_smul_nnreal_measure, hκs n ⟨θ, hn⟩,
        integral_map (s n).measurable.aemeasurable hf.aestronglyMeasurable]
  -- Compose with the measurable left inverse of `e`.
  refine (isGarbling_iff P Q).2 ⟨K.map he.invFun, Kernel.IsMarkovKernel.map _ he.measurable_invFun,
    fun θ ↦ ?_⟩
  have hKθ : K ∘ₘ P θ = (Q θ).map e :=
    smul_right_injective _ (hc θ).ne' ((hsmul K θ).symm.trans (hKe θ))
  rw [← Measure.map_comp _ _ he.measurable_invFun, hKθ,
    Measure.map_map he.measurable_invFun he.measurable, he.leftInverse_invFun.comp_eq_id,
    Measure.map_id]

/-- **Simulation of rules.** If `P` is more informative than `Q`, for a countable parameter set,
then the action laws of every randomized rule based on `Q`, with actions in a standard Borel space,
are the action laws of one randomized rule based on `P`, at all parameters simultaneously. The
observation space of `Q` is an arbitrary measurable space. -/
theorem IsMoreInformative.exists_comp_eq {Θ X Y A : Type*} [Countable Θ] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace A] [StandardBorelSpace A] {P : Θ → Measure X}
    {Q : Θ → Measure Y} [∀ θ, IsFiniteMeasure (P θ)] [∀ θ, IsFiniteMeasure (Q θ)]
    (h : IsMoreInformative P Q) (δ : Kernel Y A) [IsMarkovKernel δ] :
    ∃ δ' : Kernel X A, IsMarkovKernel δ' ∧ ∀ θ, δ' ∘ₘ P θ = δ ∘ₘ Q θ := by
  obtain ⟨δ', hδ', hδ⟩ := (isGarbling_iff ..).1 <| (isMoreInformative_iff_isGarbling ..).1 <|
    h.trans (isGarbling_comp Q δ).isMoreInformative
  exact ⟨δ', hδ', fun θ ↦ (hδ θ).symm⟩

end TauCeti
