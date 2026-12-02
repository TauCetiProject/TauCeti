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
  integrable loss on the orbit of `θ`, the group average has integrable loss at `θ`, and its risk
  at `θ` is the average of the risks of the rule at `g • θ`; the invariance hypotheses are only
  asked along the orbit.
* `TauCeti.exists_equivariant_rule_risk_eq_average`: every randomized rule with integrable loss
  has an equivariant rule with integrable loss whose risk at `θ` is the average of its risks at
  `g • θ`.
* `TauCeti.IsMinimaxRule.exists_equivariant_of_groupAverage`: in any class of randomized rules
  closed under group averaging, a minimax rule with integrable loss yields an equivariant minimax
  rule of the class.
* `TauCeti.IsMinimaxRule.exists_equivariant`, `TauCeti.IsMinimaxRule.exists_equivariant_markov`:
  the cases of the Markov rules with integrable loss at every parameter, and of all Markov
  rules.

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
/-- The loss at `θ` is integrable under the image of `κ ∘ₘ P (g⁻¹ • θ)` by `g • ·` when the loss
at `θ` of the action `g • a` is the loss at `g⁻¹ • θ` of `a` and the loss of `κ` is integrable
at `g⁻¹ • θ`. -/
private theorem integrable_map_smul_comp {θ : Θ} {g : G}
    (hLg : ∀ a, L θ (g • a) = L (g⁻¹ • θ) a) {κ : Kernel X A}
    (hL : Integrable (L (g⁻¹ • θ)) (κ ∘ₘ P (g⁻¹ • θ))) :
    Integrable (L θ) ((κ ∘ₘ P (g⁻¹ • θ)).map (g • ·)) := by
  rw [(measurableEmbedding_const_smul g).integrable_map_iff, Function.comp_def]
  simpa only [hLg] using hL

/-- If the law of the observation and the loss are invariant along the orbit of `θ`, and the loss
of a rule `κ` is integrable at every point of the orbit, then the loss at `θ` of its group
average is integrable. -/
theorem integrable_groupAverage_comp (θ : Θ)
    (hP : ∀ g : G, P (g • θ) = (P θ).map fun x ↦ g • x)
    (hLinv : ∀ (g : G) a, L θ (g • a) = L (g⁻¹ • θ) a) {κ : Kernel X A}
    (hL : ∀ g : G, Integrable (L (g • θ)) (κ ∘ₘ P (g • θ))) :
    Integrable (L θ) (Kernel.groupAverage G κ ∘ₘ P θ) := by
  rw [Kernel.groupAverage_comp]
  simp only [← hP]
  refine Integrable.smul_measure ?_ (by simp)
  exact integrable_finsetSum_measure.2 fun g _ ↦ integrable_map_smul_comp (hLinv g) (hL g⁻¹)

/-- If the law of the observation and the loss are invariant along the orbit of `θ`, and the loss
of a rule `κ` is integrable at every point of the orbit, then the risk at `θ` of its group
average is the average of the risks of `κ` at the points `g • θ` of the orbit. -/
theorem risk_groupAverage (θ : Θ) (hP : ∀ g : G, P (g • θ) = (P θ).map fun x ↦ g • x)
    (hLinv : ∀ (g : G) a, L θ (g • a) = L (g⁻¹ • θ) a) {κ : Kernel X A}
    (hL : ∀ g : G, Integrable (L (g • θ)) (κ ∘ₘ P (g • θ))) :
    risk P L (Kernel.groupAverage G κ) θ =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, risk P L κ (g • θ) := by
  have hterm (g : G) :
      ∫ a, L θ a ∂(κ ∘ₘ P (g⁻¹ • θ)).map (g • ·) = risk P L κ (g⁻¹ • θ) := by
    simp only [(measurableEmbedding_const_smul g).integral_map, hLinv, risk_def]
  simp only [risk_def P L (Kernel.groupAverage G κ), Kernel.groupAverage_comp, ← hP]
  rw [integral_smul_measure,
    integral_finsetSum_measure fun g _ ↦ integrable_map_smul_comp (hLinv g) (hL g⁻¹)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, hterm]
  -- reindex the orbit sum by `g ↦ g⁻¹`
  exact congrArg _ (Equiv.sum_comp (Equiv.inv G) fun g ↦ risk P L κ (g • θ))

omit [MeasurableSpace A] [Fintype G] [MeasurableConstSMul G X] [MeasurableConstSMul G A] in
/-- In an invariant problem, the loss at `θ` of the action `g • a` is the loss at `g⁻¹ • θ` of
`a`. -/
private theorem loss_smul_eq (hLinv : ∀ (g : G) θ a, L (g • θ) (g • a) = L θ a) (θ : Θ) (g : G)
    (a : A) : L θ (g • a) = L (g⁻¹ • θ) a := by
  rw [← hLinv g (g⁻¹ • θ), smul_inv_smul]

/-- **Equivariant minimax rules in a class closed under averaging.** In an invariant decision
problem, compare the randomized rules of a class `C` that contains the group average of each of
its members. If a rule of the class with integrable loss at every parameter is minimax in the
class, then some equivariant rule of the class, its group average, is minimax in it as well. -/
theorem IsMinimaxRule.exists_equivariant_of_groupAverage
    (hP : ∀ (g : G) θ, P (g • θ) = (P θ).map fun x ↦ g • x)
    (hLinv : ∀ (g : G) θ a, L (g • θ) (g • a) = L θ a) {C : Kernel X A → Prop}
    (hC : ∀ κ, C κ → C (Kernel.groupAverage G κ)) {κ : {κ : Kernel X A // C κ}}
    (hL : ∀ θ, Integrable (L θ) (κ.val ∘ₘ P θ))
    (hκ : IsMinimaxRule (fun κ : {κ : Kernel X A // C κ} ↦ risk P L κ.val) κ) :
    ∃ κ' : {κ : Kernel X A // C κ},
      (∀ (g : G) x, κ'.val (g • x) = (κ'.val x).map fun a ↦ g • a) ∧
      IsMinimaxRule (fun κ : {κ : Kernel X A // C κ} ↦ risk P L κ.val) κ' := by
  have hrisk (θ : Θ) :=
    risk_groupAverage θ (hP · θ) (loss_smul_eq hLinv θ) fun g ↦ hL (g • θ)
  obtain ⟨M, hM⟩ := hκ.bddAbove
  -- the averaged risk is at most every upper bound of the risk of `κ`
  have hle {c : ℝ} (hc : ∀ θ, risk P L κ.val θ ≤ c) (θ : Θ) :
      risk P L (Kernel.groupAverage G κ.val) θ ≤ c := by
    rw [hrisk, inv_mul_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ c fun g _ ↦ hc (g • θ)
  have hbdd : BddAbove (range (risk P L (Kernel.groupAverage G κ.val))) :=
    ⟨M, forall_mem_range.2 (hle fun θ ↦ hM (mem_range_self θ))⟩
  refine ⟨⟨Kernel.groupAverage G κ.val, hC _ κ.property⟩,
    Kernel.groupAverage_smul_apply G κ.val, hbdd, fun δ' hδ' ↦ ?_⟩
  refine le_trans ?_ (hκ.iSup_le δ' hδ')
  rcases isEmpty_or_nonempty Θ with hΘ | hΘ
  · simp
  · exact ciSup_le (hle fun θ ↦ le_ciSup hκ.bddAbove θ)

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
    fun θ ↦ integrable_groupAverage_comp θ (hP · θ) (loss_smul_eq hLinv θ) fun g ↦ hL (g • θ),
    fun θ ↦ risk_groupAverage θ (hP · θ) (loss_smul_eq hLinv θ) fun g ↦ hL (g • θ)⟩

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
  refine hκ.exists_equivariant_of_groupAverage hP hLinv (fun κ ⟨_, hL⟩ ↦ ⟨inferInstance,
    fun θ ↦ integrable_groupAverage_comp θ (hP · θ) (loss_smul_eq hLinv θ) fun g ↦ hL (g • θ)⟩)
    κ.property.2

/-- **Equivariant minimax Markov rules.** In an invariant decision problem, compare all Markov
rules. If one of them with integrable loss at every parameter is minimax among them, then some
equivariant Markov rule is minimax among them as well. -/
theorem IsMinimaxRule.exists_equivariant_markov [Finite G]
    (hX : ∀ g : G, Measurable fun x : X ↦ g • x) (hA : ∀ g : G, Measurable fun a : A ↦ g • a)
    {P : Θ → Measure X} (hP : ∀ (g : G) θ, P (g • θ) = (P θ).map fun x ↦ g • x)
    {L : Θ → A → ℝ} (hLinv : ∀ (g : G) θ a, L (g • θ) (g • a) = L θ a)
    {κ : {κ : Kernel X A // IsMarkovKernel κ}} (hL : ∀ θ, Integrable (L θ) (κ.val ∘ₘ P θ))
    (hκ : IsMinimaxRule (fun κ : {κ : Kernel X A // IsMarkovKernel κ} ↦ risk P L κ.val) κ) :
    ∃ κ' : {κ : Kernel X A // IsMarkovKernel κ},
      (∀ (g : G) x, κ'.val (g • x) = (κ'.val x).map fun a ↦ g • a) ∧
      IsMinimaxRule (fun κ : {κ : Kernel X A // IsMarkovKernel κ} ↦ risk P L κ.val) κ' := by
  have := Fintype.ofFinite G
  have : MeasurableConstSMul G X := ⟨hX⟩
  have : MeasurableConstSMul G A := ⟨hA⟩
  exact hκ.exists_equivariant_of_groupAverage hP hLinv (fun κ (_ : IsMarkovKernel κ) ↦
    inferInstance) hL

end TauCeti
