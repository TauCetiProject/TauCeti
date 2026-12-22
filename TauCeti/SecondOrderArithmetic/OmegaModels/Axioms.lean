/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.OmegaModels.Basic
public import TauCeti.SecondOrderArithmetic.Subsystems.Basic

/-!
# Axioms of second-order arithmetic in `ω`-models

An `ω`-model is a second-order model `M : SecondOrder.Model ℕ` whose first-order part is the
standard natural numbers with the standard arithmetic `L2.instCompatibleArithNat`; it is
determined by its collection `M.sets` of subsets of `ℕ`, and equals `omegaModel M.sets _`.

This file shows that the axioms of second-order arithmetic that do not assert the existence of
a set hold in every `ω`-model, whatever its sets: the basic axioms, induction for every formula
(in particular `setInd`, `Σ⁰ₖ` and `Π⁰ₖ` induction for every `k`), and bounding for every formula
(`Σ⁰ₖ` bounding for every `k`). Comprehension and separation, in contrast, depend on the sets of
the model: the standard model `stdModel = (ℕ, P(ℕ))` satisfies every comprehension instance,
hence `ACA₀`, `RCA₀` and `Σ⁰₁` separation, while the `ω`-model `(ℕ, {∅})` fails `Σ⁰₀`
comprehension, hence `Δ⁰₁` comprehension.

## Main results

* `TauCeti.SecondOrderArithmetic.models_basicAxioms_nat`,
  `TauCeti.SecondOrderArithmetic.satisfies_indInstance_nat`,
  `TauCeti.SecondOrderArithmetic.satisfies_boundInstance_nat`: every `ω`-model satisfies the
  basic axioms and all induction and bounding instances.
* `TauCeti.SecondOrderArithmetic.stdModel_models_ACA0` and
  `TauCeti.SecondOrderArithmetic.stdModel_models_RCA0`: the standard model satisfies `ACA₀` and
  `RCA₀`.
* `TauCeti.SecondOrderArithmetic.not_models_sigma0kCA_zero_omegaModel_singleton_empty` and
  `TauCeti.SecondOrderArithmetic.not_models_delta01CA_omegaModel_singleton_empty`: the `ω`-model
  `(ℕ, {∅})` satisfies neither `Σ⁰₀` nor `Δ⁰₁` comprehension, so `RCA₀` is not a consequence of
  the basic axioms and full induction.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.2.4, I.3, VIII.1.
-/

public section

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder L2

section Omega

variable (M : SecondOrder.Model ℕ)

/-- Every `ω`-model satisfies the eight basic axioms. -/
theorem models_basicAxioms_nat : M ⊨ basicAxioms :=
  models_basicAxioms_iff.mpr fun a => by
    cases a <;> simp [Nat.mul_add] <;> omega

/-- Every `ω`-model satisfies the induction instance of every formula, with arbitrary number
and set quantifiers. -/
theorem satisfies_indInstance_nat {n s : ℕ} (φ : BareFormula L2 (n + 1) s) :
    M ⊨ indInstance φ := by
  refine (M.satisfies_indInstance φ).mpr fun ρ σ h0 hs x => ?_
  induction x with
  | zero => simpa using h0
  | succ x ih => simpa using hs x ih

/-- Every `ω`-model satisfies the `Σ⁰ₖ` induction scheme, for every `k`. -/
theorem models_sigma0kInd_nat (k : ℕ) : M ⊨ sigma0kInd k :=
  models_sigma0kInd_iff.mpr fun _ _ φ _ => satisfies_indInstance_nat M φ

/-- Every `ω`-model satisfies the second-order induction axiom. -/
theorem models_setInd_nat : M ⊨ setInd :=
  models_setInd_of_models_sigma0kInd (models_sigma0kInd_nat M 0)

/-- Every `ω`-model satisfies the `Π⁰ₖ` induction scheme, for every `k`. -/
theorem models_pi0kInd_nat (k : ℕ) : M ⊨ pi0kInd k :=
  models_pi0kInd_iff.mpr fun _ _ φ _ => satisfies_indInstance_nat M φ

/-- Every `ω`-model satisfies the bounding instance of every formula: witnesses for the finitely
many `x < z` have a common upper bound. -/
theorem satisfies_boundInstance_nat {n s : ℕ} (φ : BareFormula L2 (n + 2) s) :
    M ⊨ boundInstance φ := by
  refine (M.satisfies_boundInstance φ).mpr fun ρ σ z hz => ?_
  simp only [L2.lt_iff] at hz ⊢
  induction z with
  | zero => exact ⟨0, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  | succ z ih =>
    obtain ⟨w, hw⟩ := ih fun x hx => hz x (Nat.lt_succ_of_lt hx)
    obtain ⟨y, hy⟩ := hz z (Nat.lt_succ_self z)
    refine ⟨max w (y + 1), fun x hx => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
    · obtain ⟨y', hy'w, hy'⟩ := hw x hx
      exact ⟨y', lt_max_of_lt_left hy'w, hy'⟩
    · exact ⟨y, lt_max_of_lt_right (Nat.lt_succ_self y), hy⟩

/-- Every `ω`-model satisfies the `Σ⁰ₖ` bounding scheme, for every `k`. -/
theorem models_sigma0kBound_nat (k : ℕ) : M ⊨ sigma0kBound k :=
  models_sigma0kBound_iff.mpr fun _ _ φ _ => satisfies_boundInstance_nat M φ

end Omega

section Standard

/-- The standard model `(ℕ, P(ℕ))` satisfies the comprehension instance of every formula. -/
theorem stdModel_satisfies_caInstance {n s : ℕ} (φ : BareFormula L2 (n + 1) s) :
    stdModel ⊨ caInstance φ :=
  (stdModel.satisfies_caInstance φ).mpr fun ρ σ =>
    ⟨⟨{x | φ.Realize stdModel (Fin.snoc ρ x) σ}, mem_sets_stdModel _⟩,
      fun x => (CodedSet.mem_mk _ x).trans Set.mem_ofPred⟩

/-- The standard model `(ℕ, P(ℕ))` satisfies `ACA₀`. -/
theorem stdModel_models_ACA0 : stdModel ⊨ ACA0 :=
  models_ACA0_iff.mpr ⟨models_basicAxioms_nat stdModel, models_setInd_nat stdModel,
    models_arithCA_iff.mpr fun _ _ φ _ => stdModel_satisfies_caInstance φ⟩

/-- The standard model `(ℕ, P(ℕ))` satisfies `RCA₀`. -/
theorem stdModel_models_RCA0 : stdModel ⊨ RCA0 :=
  models_RCA0_of_models_ACA0 stdModel_models_ACA0

/-- The standard model `(ℕ, P(ℕ))` satisfies the separation instance of every pair of
formulas. -/
theorem stdModel_satisfies_sepInstance {n s : ℕ} (φ₀ φ₁ : BareFormula L2 (n + 1) s) :
    stdModel ⊨ sepInstance φ₀ φ₁ :=
  (stdModel.satisfies_sepInstance φ₀ φ₁).mpr fun ρ σ hdisj => by
    -- The set defined by `φ₀` separates.
    obtain ⟨X, hX⟩ := (stdModel.satisfies_caInstance φ₀).mp (stdModel_satisfies_caInstance φ₀) ρ σ
    exact ⟨X, fun x => ⟨(hX x).mpr, fun h₁ h₀ => hdisj ⟨x, (hX x).mp h₀, h₁⟩⟩⟩

/-- The standard model `(ℕ, P(ℕ))` satisfies `Σ⁰₁` separation. -/
theorem stdModel_models_sigma01Sep : stdModel ⊨ sigma01Sep :=
  models_sigma01Sep_iff.mpr fun _ _ φ₀ φ₁ _ _ => stdModel_satisfies_sepInstance φ₀ φ₁

end Standard

/-- The `ω`-model `(ℕ, {∅})` does not satisfy `Σ⁰₀` comprehension. -/
theorem not_models_sigma0kCA_zero_omegaModel_singleton_empty :
    ¬ omegaModel {∅} (Set.singleton_nonempty ∅) ⊨ sigma0kCA 0 := by
  intro h
  -- The `Σ⁰₀` formula `x = x` defines `ℕ`, which is not among the sets of the model.
  let φ : BareFormula L2 1 0 := &(Fin.last 0) =' &(Fin.last 0)
  have hφ : φ.IsSigma0 0 := BoundedFormula.isArithLevel_zero_iff.mpr
    (BoundedFormula.isSigma00_equal _ _)
  obtain ⟨X, hX⟩ := ((omegaModel {∅} _).satisfies_caInstance φ).mp
    (models_sigma0kCA_iff.mp h 0 0 φ hφ) Fin.elim0 Fin.elim0
  have hX0 : (0 : ℕ) ∈ X := (hX 0).mpr (by simp [φ])
  have hXe : (X : Set ℕ) = ∅ := by simpa using X.coe_mem_sets
  simpa [hXe] using SetLike.mem_coe.mpr hX0

/-- The `ω`-model `(ℕ, {∅})` does not satisfy `Δ⁰₁` comprehension. Together with
`models_basicAxioms_nat` and `models_sigma0kInd_nat`, this shows that `RCA₀` is not implied by
the basic axioms and induction alone. -/
theorem not_models_delta01CA_omegaModel_singleton_empty :
    ¬ omegaModel {∅} (Set.singleton_nonempty ∅) ⊨ delta01CA := fun h =>
  not_models_sigma0kCA_zero_omegaModel_singleton_empty
    (models_sigma0kCA_zero_of_models_delta0kCA h)

end TauCeti.SecondOrderArithmetic
