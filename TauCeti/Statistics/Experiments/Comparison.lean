/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Experiments.Risk
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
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
  `[0, 1]` with respect to one finite measure. The joint laws of the family of densities and the
  randomized value live on a compact metrizable space, so they converge weakly along an
  ultrafilter. In the limit, the conditional law of the second coordinate given the first is the
  garbling kernel.

## Main definitions

* `TauCeti.IsMoreInformative`: Blackwell's order on experiments.

## Main results

* `TauCeti.IsGarbling.isMoreInformative`: a garbling of an experiment is less informative.
* `TauCeti.IsMoreInformative.restrict`: the order is inherited by subsets of the parameter set.
* `TauCeti.isMoreInformative_iff_isGarbling`: Blackwell's comparison theorem.
* `TauCeti.IsMoreInformative.exists_comp_eq`: exact simulation of rules with finitely many actions.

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
      rw [← Fintype.sum_prod_type', ← Finset.univ_sum_single r, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.univ_sum_single, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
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

/-! ### Compactness of randomizations -/

section Compactness

open BoundedContinuousFunction

/-- Integrating a function of the second coordinate against the second marginal of a measure
weighted by a `[0, 1]`-valued function of the first coordinate. -/
private theorem integral_snd_withDensity {A : Type*} [MeasurableSpace A]
    (m : Measure (A × unitInterval)) {g : A → unitInterval} (hg : Measurable g)
    (f : unitInterval →ᵇ ℝ) :
    ∫ y, f y ∂(m.withDensity fun p ↦ ENNReal.ofReal (g p.1)).snd =
      ∫ p, (g p.1 : ℝ) * f p.2 ∂m := by
  rw [Measure.snd, integral_map measurable_snd.aemeasurable
    f.continuous.measurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (unitInterval.nonneg (g _)), smul_eq_mul]

/-- Weighting a finite measure by a `[0, 1]`-valued function gives a finite measure. -/
private theorem isFiniteMeasure_withDensity_unitInterval {A : Type*} [MeasurableSpace A]
    (m : Measure A) [IsFiniteMeasure m] (g : A → unitInterval) :
    IsFiniteMeasure (m.withDensity fun a ↦ ENNReal.ofReal (g a)) :=
  isFiniteMeasure_withDensity <| ne_top_of_le_ne_top (measure_ne_top m univ) <|
    (lintegral_mono fun a ↦ ENNReal.ofReal_le_one.2 (unitInterval.le_one (g a))).trans_eq
      lintegral_one

/-- A sequence of finite measures on `[0, 1]^Θ × [0, 1]`, for a countable set `Θ`, with constant
first marginal converges weakly along an ultrafilter to a measure with the same first marginal. -/
private theorem exists_tendsto_and_fst_eq {Θ : Type*} [Countable Θ] {m : Measure (Θ → unitInterval)}
    {R : ℕ → Measure ((Θ → unitInterval) × unitInterval)}
    [∀ n, IsFiniteMeasure (R n)] (hR : ∀ n, (R n).fst = m) :
    ∃ ρ : Measure ((Θ → unitInterval) × unitInterval), IsFiniteMeasure ρ ∧ ρ.fst = m ∧
      ∀ F : (Θ → unitInterval) × unitInterval →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ z, F z ∂R n) (hyperfilter ℕ) (𝓝 (∫ z, F z ∂ρ)) := by
  have : IsFiniteMeasure m := hR 0 ▸ inferInstance
  let R' (n : ℕ) : FiniteMeasure ((Θ → unitInterval) × unitInterval) := ⟨R n, inferInstance⟩
  obtain ⟨ρ, -, hρ⟩ : ∃ ρ ∈ {ν : FiniteMeasure ((Θ → unitInterval) × unitInterval) |
      ν.mass = (m univ).toNNReal}, Tendsto R' (hyperfilter ℕ) (𝓝 ρ) := by
    refine (isCompact_setOfPred_finiteMeasure_eq_of_compactSpace _ _).ultrafilter_le_nhds'
      ((hyperfilter ℕ).map R') (Ultrafilter.mem_map.2 (univ_mem' fun n ↦ ?_))
    rw [mem_preimage, mem_ofPred_eq, ← hR n, Measure.fst_univ, FiniteMeasure.mass,
      FiniteMeasure.mk_apply]
  have hlim := FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hρ
  refine ⟨ρ, inferInstance, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_, hlim⟩
  let F : (Θ → unitInterval) × unitInterval →ᵇ ℝ := f.compContinuous ⟨Prod.fst, continuous_fst⟩
  have hF (ν : Measure ((Θ → unitInterval) × unitInterval)) : ∫ z, f z ∂ν.fst = ∫ p, F p ∂ν :=
    integral_map measurable_fst.aemeasurable f.continuous.measurable.aestronglyMeasurable
  refine tendsto_nhds_unique (hF ρ ▸ hlim F) ?_
  simp only [R', FiniteMeasure.toMeasure_mk, ← hF, hR]
  exact tendsto_const_nhds

/-- **Compactness of randomizations.** Let the laws `P θ`, for countably many parameters, have
`[0, 1]`-valued densities `u · θ` with respect to one finite measure `μ`. If Markov kernels `κ n`
from `X` to `[0, 1]` carry `P θ` to laws converging weakly to a finite measure `ν θ`, for every
`θ`, then one Markov kernel carries `P θ` to `ν θ` for every `θ`. -/
private theorem exists_comp_eq_of_tendsto {Θ X : Type*} [Countable Θ] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {P : Θ → Measure X} {u : X → Θ → unitInterval}
    (hu : Measurable u) (hP : ∀ θ, P θ = μ.withDensity fun x ↦ ENNReal.ofReal (u x θ))
    {κ : ℕ → Kernel X unitInterval} [∀ n, IsMarkovKernel (κ n)] {ν : Θ → Measure unitInterval}
    [∀ θ, IsFiniteMeasure (ν θ)] (hlim : ∀ θ, ∀ f : unitInterval →ᵇ ℝ,
      Tendsto (fun n ↦ ∫ y, f y ∂(κ n ∘ₘ P θ)) atTop (𝓝 (∫ y, f y ∂ν θ))) :
    ∃ K : Kernel X unitInterval, IsMarkovKernel K ∧ ∀ θ, K ∘ₘ P θ = ν θ := by
  have huE : Measurable fun p : X × unitInterval ↦ (u p.1, p.2) := by fun_prop
  have hz (θ : Θ) : Measurable fun z : Θ → unitInterval ↦ z θ := measurable_pi_apply θ
  -- The joint laws of the likelihood vector and the randomized value have a cluster point `ρ`.
  let R (n : ℕ) : Measure ((Θ → unitInterval) × unitInterval) := (μ ⊗ₘ κ n).map fun p ↦ (u p.1, p.2)
  have hfst (n : ℕ) : (R n).fst = μ.map u := by
    refine (Measure.fst_map_prodMk (hu.comp measurable_fst) measurable_snd).trans ?_
    rw [← Measure.map_map hu measurable_fst, ← Measure.fst, Measure.fst_compProd]
  obtain ⟨ρ, hρfin, hρfst, hρ⟩ := exists_tendsto_and_fst_eq hfst
  have hPfin (θ : Θ) : IsFiniteMeasure (P θ) :=
    hP θ ▸ isFiniteMeasure_withDensity_unitInterval μ fun x ↦ u x θ
  -- The weighted second marginals of `ρ` are the limit laws.
  have hρsnd (θ : Θ) :
      (ρ.withDensity fun p ↦ ENNReal.ofReal (p.1 θ)).snd = ν θ := by
    have := isFiniteMeasure_withDensity_unitInterval ρ fun p ↦ p.1 θ
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    let F : (Θ → unitInterval) × unitInterval →ᵇ ℝ :=
      .mkOfCompact ⟨fun p ↦ (p.1 θ : ℝ) * f p.2, by fun_prop⟩
    rw [integral_snd_withDensity _ (hz θ)]
    refine tendsto_nhds_unique (hρ F)
      (((hlim θ f).mono_left Nat.hyperfilter_le_atTop).congr fun n ↦ ?_)
    rw [← Measure.snd_compProd, hP, Measure.withDensity_compProd (by fun_prop),
      integral_snd_withDensity (μ ⊗ₘ κ n) (g := fun x ↦ u x θ) (by fun_prop)]
    exact (integral_map huE.aemeasurable F.continuous.measurable.aestronglyMeasurable).symm
  refine ⟨ρ.condKernel.comap u hu, inferInstance, fun θ ↦ ?_⟩
  have hmap : (P θ).map u = ρ.fst.withDensity fun z ↦ ENNReal.ofReal (z θ) := by
    rw [hP, hρfst]
    exact Measure.map_withDensity_comp (g := fun z : Θ → unitInterval ↦ ENNReal.ofReal (z θ))
      hu.aemeasurable (hz θ).subtypeVal.ennreal_ofReal.aemeasurable
  rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map hu, hmap, ← Measure.snd_compProd,
    Measure.withDensity_compProd (by fun_prop), Measure.disintegrate, hρsnd]

end Compactness

/-! ### Blackwell's theorem -/

/-- A countable family of finite measures can be rescaled by positive constants so that the rescaled
measures have `[0, 1]`-valued measurable densities with respect to one finite measure. -/
private theorem exists_unitInterval_density {Θ X : Type*} [Countable Θ] [MeasurableSpace X]
    (P : Θ → Measure X) [∀ θ, IsFiniteMeasure (P θ)] :
    ∃ (μ : Measure X) (c : Θ → ℝ≥0) (u : X → Θ → unitInterval), IsFiniteMeasure μ ∧
      (∀ θ, 0 < c θ) ∧ Measurable u ∧
      ∀ θ, c θ • P θ = μ.withDensity fun x ↦ ENNReal.ofReal (u x θ) := by
  obtain ⟨c, hc, hsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero
    (fun θ ↦ P θ univ) fun θ ↦ measure_ne_top (P θ) univ
  let μ := Measure.sum fun θ ↦ c θ • P θ
  have hμ : IsFiniteMeasure μ := by
    refine ⟨(lt_of_eq_of_lt ?_ hsum).trans ENNReal.one_lt_top⟩
    simp only [μ, Measure.sum_apply _ MeasurableSet.univ, smul_apply, ENNReal.smul_def,
      smul_eq_mul, mul_comm]
  have hle (θ : Θ) : c θ • P θ ≤ μ := Measure.le_sum (fun θ ↦ c θ • P θ) θ
  refine ⟨μ, c, fun x θ ↦ projIcc 0 1 zero_le_one ((c θ • P θ).rnDeriv μ x).toReal, hμ, hc,
    Measurable.of_eval fun θ ↦ continuous_projIcc.measurable.comp
      (Measure.measurable_rnDeriv _ _).ennreal_toReal, fun θ ↦ ?_⟩
  conv_lhs =>
    rw [← Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le (hle θ))]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_le_one_of_le (hle θ)] with x hx
  have hx : (c θ • P θ).rnDeriv μ x ≤ 1 := hx
  rw [projIcc_of_mem zero_le_one ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using hx)⟩, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx)]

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
    (ν := fun θ ↦ c θ • (Q θ).map e) hu hP (κ := κ) fun θ f ↦ by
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

/-- **Simulation of finite-action rules.** If `P` is more informative than `Q`, for a countable
parameter set, then the action laws of every randomized rule with finitely many actions based on
`Q` are the action laws of one randomized rule based on `P`, at all parameters simultaneously. The
observation space of `Q` is an arbitrary measurable space. -/
theorem IsMoreInformative.exists_comp_eq {Θ X Y : Type*} [Countable Θ] [MeasurableSpace X]
    [MeasurableSpace Y] {P : Θ → Measure X} {Q : Θ → Measure Y} [∀ θ, IsFiniteMeasure (P θ)]
    [∀ θ, IsFiniteMeasure (Q θ)] (h : IsMoreInformative P Q) {n : ℕ} (δ : Kernel Y (Fin n))
    [IsMarkovKernel δ] :
    ∃ δ' : Kernel X (Fin n), IsMarkovKernel δ' ∧ ∀ θ, δ' ∘ₘ P θ = δ ∘ₘ Q θ := by
  obtain ⟨δ', hδ', hδ⟩ := (isGarbling_iff ..).1 <| (isMoreInformative_iff_isGarbling ..).1 <|
    h.trans (isGarbling_comp Q δ).isMoreInformative
  exact ⟨δ', hδ', fun θ ↦ (hδ θ).symm⟩

end TauCeti
