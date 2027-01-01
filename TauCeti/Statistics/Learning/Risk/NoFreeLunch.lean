/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.Learning.Risk.Basic
import TauCeti.Algebra.Order.Archimedean.Basic
import TauCeti.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.Probability.Distributions.Uniform.Finite.BitFlip

/-!
# No free lunch for binary classification

A learning rule `A` assigns to a sample `z : ι → X × Bool` of labelled points a classifier
`A z : X → Bool`. Assume that `X` has measurable singletons. For every nonempty finite set `s` there
is a labelling `g` such that, when the feature is uniform on `s` and its label is given by `g`, the
expected error of the rule is at least `(1 - |ι| / |s|) / 2`, although `g` itself has error zero. On
an infinite space, this lower bound approaches `1/2` as `|s|` grows for fixed sample size.

The rule is not assumed measurable; the expected error is the lower Lebesgue integral of the error
mass, and all laws used have finite support.

The proof draws the labelling at random, uniformly among all labellings of `s`. The label of a
point outside the sample is then independent of the labelled sample, so the rule errs there with
probability `1/2`, and these points have mass at least `1 - |ι| / |s|`. Some labelling does at least
as badly as the average.

## Main statements

* `TauCeti.exists_le_lintegral_classificationError_uniformOn`: the bound for the uniform law on a
  finite set.
* `TauCeti.exists_lintegral_classificationError_ge`: no free lunch on an infinite space.

## References

* L. Devroye, L. Györfi, G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer,
  1996, Theorem 7.1, p. 112.
* The finite averaging argument follows B. Braams, `lean-CKSD`
  (<https://github.com/bjbraams/lean-CKSD>), `exists_labelling_le_average_error` in
  `CKSD/Learning/Generalization/Classification.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι X : Type*} [Fintype ι]

section FiniteType

variable {κ : Type*} [Fintype κ]

/-- For a rule on a finite type `κ` and a sample of points `x`, the fraction of misclassified
points, averaged over all labellings, is at least `(1 - |ι| / |κ|) / 2`. -/
private theorem le_lintegral_uniformOn_error [Nonempty κ] (A : (ι → κ × Bool) → κ → Bool)
    (x : ι → κ) :
    2⁻¹ * (1 - (Fintype.card ι : ℝ≥0∞) / Fintype.card κ) ≤
      ∫⁻ σ, ({k | A (fun i ↦ (x i, σ (x i))) k ≠ σ k}.ncard : ℝ≥0∞) / Nat.card κ
        ∂uniformOn (univ : Set (κ → Bool)) := by
  classical
  let : MeasurableSpace κ := ⊤
  set E : Set ((κ → Bool) × κ) := {p | A (fun i ↦ (x i, p.1 (x i))) p.2 ≠ p.1 p.2}
  have hE : MeasurableSet E := (toFinite E).measurableSet
  -- The points of the sample have mass at most `|ι| / |κ|`.
  have hx : uniformOn (univ : Set κ) (range x) ≤ (Fintype.card ι : ℝ≥0∞) / Fintype.card κ := by
    rw [Probability.uniformOn_univ_apply, Nat.card_eq_fintype_card]
    gcongr
    rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
    exact Finite.card_range_le x
  calc
    _ ≤ 2⁻¹ * uniformOn (univ : Set κ) (range x)ᶜ := by
      rw [prob_compl_eq_one_sub (toFinite _).measurableSet]
      gcongr
    _ = ∫⁻ _ in (range x)ᶜ, 2⁻¹ ∂uniformOn (univ : Set κ) := (setLIntegral_const _ _).symm
    _ = ∫⁻ k in (range x)ᶜ, uniformOn univ {σ : κ → Bool | (σ, k) ∈ E} ∂uniformOn univ := by
      refine setLIntegral_congr_fun (toFinite _).measurableSet fun k hk ↦
        (Probability.uniformOn_univ_setOf_ne_apply fun σ ↦ ?_).symm
      have hx (i : ι) : x i ≠ k := fun h ↦ hk ⟨i, h⟩
      simp only [bitFlip_apply_of_ne (hx _)]
    _ ≤ ∫⁻ k, uniformOn univ {σ : κ → Bool | (σ, k) ∈ E} ∂uniformOn univ :=
      setLIntegral_le_lintegral _ _
    _ = (uniformOn univ).prod (uniformOn univ) E := (Measure.prod_apply_symm hE).symm
    _ = _ := by
      rw [Measure.prod_apply hE]
      simp only [Probability.uniformOn_univ_apply, E, preimage_ofPred_eq]

variable [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- For some labelling of the finite type `κ`, the expected error of the rule is at least
`(1 - |ι| / |κ|) / 2`. -/
private theorem exists_le_lintegral_uniformOn_error [Nonempty κ] (A : (ι → κ × Bool) → κ → Bool) :
    ∃ σ : κ → Bool, 2⁻¹ * (1 - (Fintype.card ι : ℝ≥0∞) / Fintype.card κ) ≤
      ∫⁻ x, uniformOn univ {k | A (fun i ↦ (x i, σ (x i))) k ≠ σ k}
        ∂Measure.pi fun _ : ι ↦ uniformOn (univ : Set κ) := by
  set F : (κ → Bool) → (ι → κ) → ℝ≥0∞ := fun σ x ↦
    uniformOn univ {k | A (fun i ↦ (x i, σ (x i))) k ≠ σ k}
  have hF : ∫⁻ σ, ∫⁻ x, F σ x ∂(Measure.pi fun _ : ι ↦ uniformOn (univ : Set κ))
      ∂uniformOn (univ : Set (κ → Bool)) ≤ 1 := by
    refine (lintegral_mono fun σ ↦ lintegral_mono fun x ↦ prob_le_one).trans ?_
    simp
  obtain ⟨σ, hσ⟩ := exists_lintegral_le (hF.trans_lt ENNReal.one_lt_top).ne
  refine ⟨σ, le_trans ?_ hσ⟩
  rw [lintegral_lintegral_swap Measurable.of_discrete.aemeasurable]
  calc
    _ = ∫⁻ _, 2⁻¹ * (1 - (Fintype.card ι : ℝ≥0∞) / Fintype.card κ)
        ∂(Measure.pi fun _ : ι ↦ uniformOn (univ : Set κ)) := by simp
    _ ≤ _ := lintegral_mono fun x ↦ by
      simpa only [F, Probability.uniformOn_univ_apply] using le_lintegral_uniformOn_error A x

end FiniteType

variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- **No free lunch on a finite set**. Suppose `X` has measurable singletons. For every rule `A`
and every nonempty finite set `s` of feature points, there is a measurable labelling
`g` such that under the law of `(x, g x)`, with `x` uniform on `s`, the expected error of the rule
is at least `(1 - |ι| / |s|) / 2`. The rule need not be measurable. -/
theorem exists_le_lintegral_classificationError_uniformOn (A : (ι → X × Bool) → X → Bool)
    {s : Finset X} (hs : s.Nonempty) :
    ∃ g : X → Bool, Measurable g ∧
      2⁻¹ * (1 - (Fintype.card ι : ℝ≥0∞) / s.card) ≤
        ∫⁻ z, ENNReal.ofReal
            (classificationError ((uniformOn (s : Set X)).map fun x ↦ (x, g x)) (A z))
          ∂Measure.pi fun _ : ι ↦ (uniformOn (s : Set X)).map fun x ↦ (x, g x) := by
  classical
  have : Nonempty s := hs.to_subtype
  obtain ⟨σ, hσ⟩ := exists_le_lintegral_uniformOn_error (ι := ι) (κ := s)
    fun z k ↦ A (fun i ↦ ((z i).1, (z i).2)) k
  obtain ⟨g, hg, hext⟩ :=
    (MeasurableEmbedding.subtypeVal s.finite_toSet.measurableSet).exists_measurable_extend
      (measurable_of_finite σ) (fun _ ↦ ⟨false⟩)
  have hm : Measurable fun x ↦ (x, g x) := measurable_id.prodMk hg
  have hgσ (k : s) : g k = σ k := congrFun hext k
  refine ⟨g, hg, ?_⟩
  -- The law of `(x, g x)` is the image of the uniform law on the type of the points of `s`.
  set e : s → X × Bool := fun k ↦ (k, σ k)
  have he : MeasurableEmbedding e :=
    measurableEmbedding_iff_injective.2 fun k l h ↦ Subtype.ext (congrArg Prod.fst h)
  have hP : (uniformOn (s : Set X)).map (fun x ↦ (x, g x)) = (uniformOn univ).map e := by
    rw [← Set.map_subtypeVal_uniformOn_univ, Measure.map_map hm measurable_subtypeVal]
    simp only [Function.comp_def, hgσ, e]
    -- The points of `s` as a finite set and as a set form the same type by definition.
    rfl
  have hΦ : MeasurableEmbedding fun (x : ι → s) i ↦ e (x i) :=
    measurableEmbedding_iff_injective.2 he.injective.comp_left
  rw [hP, ← Measure.pi_map_pi fun _ ↦ he.measurable.aemeasurable, hΦ.lintegral_map]
  have hreal (t : Set (X × Bool)) : ENNReal.ofReal (((uniformOn univ).map e).real t) =
      (uniformOn univ).map e t := ofReal_measureReal
  simp only [classificationError_def, hreal, he.map_apply, preimage_ofPred_eq]
  simpa only [e, Fintype.card_coe] using hσ

/-- **No free lunch**: on an infinite space with measurable singletons, for every rule `A`,
every sample size `n` and every `ε > 0` there is a law under which some measurable classifier has
error zero, while the expected error of the rule is at least `1/2 - ε`. The rule need not be
measurable. -/
theorem exists_lintegral_classificationError_ge [Infinite X] (n : ℕ)
    (A : (Fin n → X × Bool) → X → Bool) (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Measure (X × Bool), IsProbabilityMeasure P ∧
      (∃ g : X → Bool, Measurable g ∧ classificationError P g = 0) ∧
      ENNReal.ofReal (1 / 2 - ε) ≤
        ∫⁻ z, ENNReal.ofReal (classificationError P (A z)) ∂(Measure.pi fun _ : Fin n ↦ P) := by
  obtain ⟨K, hKpos, hK⟩ := exists_pos_nat_mul_inv_lt (n : ℝ) (c := 2 * ε) (by positivity)
  rw [← div_eq_mul_inv] at hK
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq X K
  have hs0 : s.Nonempty := Finset.card_pos.1 (hs ▸ hKpos)
  obtain ⟨g, hg, hle⟩ := exists_le_lintegral_classificationError_uniformOn A hs0
  have hm : Measurable fun x ↦ (x, g x) := measurable_id.prodMk hg
  have := isProbabilityMeasure_uniformOn s.finite_toSet hs0.to_set
  have hP := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 this
  refine ⟨_, hP, ⟨g, hg, ?_⟩, le_trans ?_ hle⟩
  · exact (classificationError_eq_zero_iff _ g).2 <| (ae_map_iff hm.aemeasurable <|
      measurableSet_eq_fun (hg.comp measurable_fst) measurable_snd).2 <| .of_forall fun _ ↦ rfl
  · have hE : (2⁻¹ * (1 - n / K) : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ * (1 - n / K)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sub _ (by positivity),
        ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hKpos), ENNReal.ofReal_inv_of_pos two_pos]
      simp
    rw [hs, Fintype.card_fin, hE]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hK])

end TauCeti
