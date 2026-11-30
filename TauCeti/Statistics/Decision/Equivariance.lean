/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import TauCeti.Probability.Kernel.GroupAverage
public import TauCeti.Statistics.Decision.Criteria

/-!
# Equivariant rules in invariant decision problems

A finite group `G` acts on the parameter set `Θ`, the sample space `X` and the action space `A`,
measurably on `X` and `A`. The decision problem is *invariant* if `P (g • θ)` is the image of
`P θ` under `g • ·` and the loss satisfies `L (g • θ) (g • a) = L θ a`. A randomized rule `κ` is
*equivariant* if `κ (g • x) = (κ x).map (g • ·)`.

Averaging a rule over the group (`ProbabilityTheory.Kernel.groupAverage`) gives an equivariant
rule whose risk at `θ` is the average of the risks of the original rule over the orbit of `θ`.
Since an average is at most a supremum, a minimax rule yields an equivariant minimax rule.

## Main results

* `TauCeti.risk_groupAverage`, `TauCeti.integrable_groupAverage_comp`: for a rule with
  integrable loss, the group average has integrable loss, and its risk at `θ` is the average of
  the risks of the rule at `g • θ`.
* `TauCeti.exists_equivariant_rule_risk_eq_average`: every randomized rule with integrable loss
  has an equivariant rule with integrable loss whose risk at `θ` is the average of its risks at
  `g • θ`.
* `TauCeti.IsMinimaxRule.exists_equivariant`: among the randomized rules with integrable loss at
  every parameter, if a minimax rule exists, an equivariant minimax rule exists.

The averaging theorem is adapted from `CKSD.exists_equivariant_rule_risk_eq_average` in
lean-CKSD, `CKSD/Inference/Decision.lean`.

## References

* T. S. Ferguson, *Mathematical Statistics: A Decision Theoretic Approach*, Academic Press
  (1967), §4.3, Theorems 4.3.1 and 4.3.2.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {Θ G X A : Type*} [Group G] [MeasurableSpace X] [MeasurableSpace A]
  [MulAction G Θ] [MulAction G X] [MulAction G A]

section GroupAverage

variable [Fintype G] [MeasurableConstSMul G X] [MeasurableConstSMul G A] {P : Θ → Measure X}
  {L : Θ → A → ℝ}

omit [MulAction G X] [Fintype G] [MeasurableConstSMul G X] in
/-- In an invariant problem, the loss at `θ` is integrable under the image of
`κ ∘ₘ P (g⁻¹ • θ)` by `g • ·` when the loss of `κ` is integrable at every parameter. -/
private theorem integrable_map_smul_comp (hLinv : ∀ (g : G) θ a, L (g • θ) (g • a) = L θ a)
    {κ : Kernel X A} (hL : ∀ θ, Integrable (L θ) (κ ∘ₘ P θ)) (θ : Θ) (g : G) :
    Integrable (L θ) ((κ ∘ₘ P (g⁻¹ • θ)).map (g • ·)) := by
  have hLg (a : A) : L θ (g • a) = L (g⁻¹ • θ) a := by rw [← hLinv g (g⁻¹ • θ), smul_inv_smul]
  rw [(measurableEmbedding_const_smul g).integrable_map_iff, Function.comp_def]
  simpa only [hLg] using hL (g⁻¹ • θ)

/-- In an invariant decision problem, if the loss of a rule `κ` is integrable at every parameter,
so is the loss of its group average. -/
theorem integrable_groupAverage_comp (hP : ∀ (g : G) θ, P (g • θ) = (P θ).map fun x ↦ g • x)
    (hLinv : ∀ (g : G) θ a, L (g • θ) (g • a) = L θ a) {κ : Kernel X A}
    (hL : ∀ θ, Integrable (L θ) (κ ∘ₘ P θ)) (θ : Θ) :
    Integrable (L θ) (Kernel.groupAverage G κ ∘ₘ P θ) := by
  rw [Kernel.groupAverage_comp]
  simp only [← hP]
  refine Integrable.smul_measure ?_ (by simp)
  exact integrable_finsetSum_measure.2 fun g _ ↦ integrable_map_smul_comp hLinv hL θ g

/-- In an invariant decision problem, if the loss of a rule `κ` is integrable at every parameter,
the risk at `θ` of its group average is the average of the risks of `κ` at the points `g • θ` of
the orbit of `θ`. -/
theorem risk_groupAverage (hP : ∀ (g : G) θ, P (g • θ) = (P θ).map fun x ↦ g • x)
    (hLinv : ∀ (g : G) θ a, L (g • θ) (g • a) = L θ a) {κ : Kernel X A}
    (hL : ∀ θ, Integrable (L θ) (κ ∘ₘ P θ)) (θ : Θ) :
    risk P L (Kernel.groupAverage G κ) θ =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, risk P L κ (g • θ) := by
  -- the loss at `θ` of the action `g • a` is the loss at `g⁻¹ • θ` of `a`
  have hLg (g : G) (a : A) : L θ (g • a) = L (g⁻¹ • θ) a := by
    rw [← hLinv g (g⁻¹ • θ), smul_inv_smul]
  have hterm (g : G) :
      ∫ a, L θ a ∂(κ ∘ₘ P (g⁻¹ • θ)).map (g • ·) = risk P L κ (g⁻¹ • θ) := by
    simp only [(measurableEmbedding_const_smul g).integral_map, hLg, risk_def]
  simp only [risk_def P L (Kernel.groupAverage G κ), Kernel.groupAverage_comp, ← hP]
  rw [integral_smul_measure,
    integral_finsetSum_measure fun g _ ↦ integrable_map_smul_comp hLinv hL θ g]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, hterm]
  -- reindex the orbit sum by `g ↦ g⁻¹`
  exact congrArg _ (Equiv.sum_comp (Equiv.inv G) fun g ↦ risk P L κ (g • θ))

end GroupAverage

/-- **Averaging over a finite group.** In an invariant decision problem, every randomized rule
`κ` whose loss is integrable at every parameter has an equivariant randomized rule whose loss is
integrable at every parameter and whose risk at `θ` is the average of the risks of `κ` at the
points `g • θ` of the orbit of `θ`. -/
theorem exists_equivariant_rule_risk_eq_average [Fintype G]
    (hX : ∀ g : G, Measurable fun x : X ↦ g • x) (hA : ∀ g : G, Measurable fun a : A ↦ g • a)
    (P : Θ → Measure X) (hP : ∀ (g : G) θ, P (g • θ) = (P θ).map fun x ↦ g • x)
    (L : Θ → A → ℝ) (hLinv : ∀ (g : G) θ a, L (g • θ) (g • a) = L θ a)
    (κ : Kernel X A) [IsMarkovKernel κ] (hL : ∀ θ, Integrable (L θ) (κ ∘ₘ P θ)) :
    ∃ κ' : Kernel X A, IsMarkovKernel κ' ∧
      (∀ (g : G) x, κ' (g • x) = (κ' x).map fun a ↦ g • a) ∧
      (∀ θ, Integrable (L θ) (κ' ∘ₘ P θ)) ∧
      ∀ θ, risk P L κ' θ = (Fintype.card G : ℝ)⁻¹ * ∑ g : G, risk P L κ (g • θ) := by
  have : MeasurableConstSMul G X := ⟨hX⟩
  have : MeasurableConstSMul G A := ⟨hA⟩
  exact ⟨Kernel.groupAverage G κ, inferInstance, Kernel.groupAverage_smul_apply G κ,
    integrable_groupAverage_comp hP hLinv hL, risk_groupAverage hP hLinv hL⟩

/-- **Equivariant minimax rules.** In an invariant decision problem, compare the randomized rules
whose loss is integrable at every parameter. If such a rule is minimax among them, then some
equivariant rule of this class is minimax among them as well. -/
theorem IsMinimaxRule.exists_equivariant [Finite G]
    (hX : ∀ g : G, Measurable fun x : X ↦ g • x) (hA : ∀ g : G, Measurable fun a : A ↦ g • a)
    {P : Θ → Measure X} (hP : ∀ (g : G) θ, P (g • θ) = (P θ).map fun x ↦ g • x)
    {L : Θ → A → ℝ} (hLinv : ∀ (g : G) θ a, L (g • θ) (g • a) = L θ a)
    {κ : {κ : Kernel X A // IsMarkovKernel κ ∧ ∀ θ, Integrable (L θ) (κ ∘ₘ P θ)}}
    (hκ : IsMinimaxRule
      (fun κ : {κ : Kernel X A // IsMarkovKernel κ ∧ ∀ θ, Integrable (L θ) (κ ∘ₘ P θ)} ↦
        risk P L κ.val) κ) :
    ∃ κ' : {κ : Kernel X A // IsMarkovKernel κ ∧ ∀ θ, Integrable (L θ) (κ ∘ₘ P θ)},
      (∀ (g : G) x, κ'.val (g • x) = (κ'.val x).map fun a ↦ g • a) ∧
      IsMinimaxRule
        (fun κ : {κ : Kernel X A // IsMarkovKernel κ ∧ ∀ θ, Integrable (L θ) (κ ∘ₘ P θ)} ↦
          risk P L κ.val) κ' := by
  have := Fintype.ofFinite G
  have : MeasurableConstSMul G X := ⟨hX⟩
  have : MeasurableConstSMul G A := ⟨hA⟩
  have := κ.property.1
  have hrisk := risk_groupAverage hP hLinv κ.property.2
  obtain ⟨M, hM⟩ := hκ.bddAbove
  -- the averaged risk is at most every upper bound of the risk of `κ`
  have hle {c : ℝ} (hc : ∀ θ, risk P L κ.val θ ≤ c) (θ : Θ) :
      risk P L (Kernel.groupAverage G κ.val) θ ≤ c := by
    rw [hrisk, inv_mul_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ c fun g _ ↦ hc (g • θ)
  have hbdd : BddAbove (range (risk P L (Kernel.groupAverage G κ.val))) :=
    ⟨M, forall_mem_range.2 (hle fun θ ↦ hM (mem_range_self θ))⟩
  refine ⟨⟨Kernel.groupAverage G κ.val, inferInstance,
    integrable_groupAverage_comp hP hLinv κ.property.2⟩,
    Kernel.groupAverage_smul_apply G κ.val, hbdd, fun δ' hδ' ↦ ?_⟩
  refine le_trans ?_ (hκ.iSup_le δ' hδ')
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · simp
  · exact ciSup_le (hle fun θ ↦ le_ciSup hκ.bddAbove θ)

end TauCeti
