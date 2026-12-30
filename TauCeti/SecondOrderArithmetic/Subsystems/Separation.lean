/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Subsystems.Arithmetic
import TauCeti.ModelTheory.Semantics
import TauCeti.SecondOrderArithmetic.Subsystems.Induction

/-!
# `Π⁰₁` separation in models of `RCA₀`

The `Π⁰₁` separation scheme `pi01Sep` and the elementary implications showing that both `Σ⁰₁`
and `Π⁰₁` separation imply `Δ⁰₁` comprehension live in
`TauCeti.SecondOrderArithmetic.Subsystems.Basic`. Using the `Π⁰₁` antitone `Σ⁰₀` normal form
(`TauCeti.SecondOrderArithmetic.exists_antitone_isSigma00_of_isPi0_one`) from
`TauCeti.SecondOrderArithmetic.Subsystems.Arithmetic` and `Σ⁰₀` minimization
(`TauCeti.SecondOrderArithmetic.exists_least_of_models_sigma0kInd` at level `0`) from
`TauCeti.SecondOrderArithmetic.Subsystems.Induction`, this file proves that in every model of
`basicAxioms` and `Σ⁰₀` induction, `Δ⁰₁` comprehension implies `Π⁰₁` separation
[S, Exercise IV.4.8].

Consequently, over `basicAxioms` and `Σ⁰₀` induction, `Π⁰₁` separation is equivalent to `Δ⁰₁`
comprehension (`models_pi01Sep_iff_models_delta01CA`), and every model of `RCA₀` satisfies `Π⁰₁`
separation (`models_pi01Sep_of_models_RCA0`, `RCA0_entailsTheory_pi01Sep`,
`exists_separating_codedSet_of_isPi0_one`).

## Main results

* `TauCeti.SecondOrderArithmetic.models_pi01Sep_of_models` and
  `TauCeti.SecondOrderArithmetic.models_pi01Sep_iff_models_delta01CA`: over `basicAxioms` and
  `Σ⁰₀` induction, `Π⁰₁` separation is equivalent to `Δ⁰₁` comprehension.
* `TauCeti.SecondOrderArithmetic.models_pi01Sep_of_models_sigma01Sep`: over `basicAxioms` and
  `Σ⁰₀` induction, `Σ⁰₁` separation implies `Π⁰₁` separation.
* `TauCeti.SecondOrderArithmetic.models_pi01Sep_of_models_RCA0`,
  `TauCeti.SecondOrderArithmetic.RCA0_entailsTheory_pi01Sep`, and
  `TauCeti.SecondOrderArithmetic.exists_separating_codedSet_of_isPi0_one`: `Π⁰₁` separation holds
  in every model of `RCA₀` [S, Exercise IV.4.8].

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §IV.4 and Exercise IV.4.8.
* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §5.6.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

section Pi01SepInRCA0

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

private theorem sepSigma_iff_sepPi (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {θ₀ θ₁ : BareFormula L2 (n + 2) s} (h₀ : θ₀.IsSigma00) (h₁ : θ₁.IsSigma00)
    (ys : Fin (n + 1) → N) (σ : Fin s → CodedSet M)
    (hdisj : ¬ ((∀ w : N, θ₀.Realize M (Fin.snoc ys w) σ) ∧
      ∀ w : N, θ₁.Realize M (Fin.snoc ys w) σ)) :
    (∃ w : N, ¬ θ₁.Realize M (Fin.snoc ys w) σ ∧
        ∀ z : N, L2.lt z w → θ₀.Realize M (Fin.snoc ys z) σ) ↔
      ∀ w : N, ¬ θ₀.Realize M (Fin.snoc ys w) σ →
        ∃ z : N, L2.lt z (L2.add w L2.one) ∧ ¬ θ₁.Realize M (Fin.snoc ys z) σ := by
  constructor
  · rintro ⟨w₁, hw₁, hmin⟩ w hw
    exact ⟨w₁, (L2.lt_add_one_iff hB).mpr ((L2.not_lt hB hI).mp fun hgt => hw (hmin w hgt)), hw₁⟩
  · intro hpi
    have hne : ∃ w : N, ¬ θ₀.Realize M (Fin.snoc ys w) σ ∨ ¬ θ₁.Realize M (Fin.snoc ys w) σ := by
      by_contra h
      push Not at h
      exact hdisj ⟨fun w => (h w).1, fun w => (h w).2⟩
    obtain ⟨w₀, hw₀, hleast⟩ := exists_least_of_models_sigma0kInd hB hI (∼θ₀ ⊔ ∼θ₁)
      (.of_isSigma00 (h₀.not.sup h₁.not)) ys σ
      (fun w => by simp [BareFormula.Realize]) hne
    have hall₀ : ∀ z : N, L2.lt z w₀ → θ₀.Realize M (Fin.snoc ys z) σ := fun z hz =>
      by_contra fun hnot => hleast z hz (Or.inl hnot)
    rcases hw₀ with h0 | h1
    · obtain ⟨z, hz, hz1⟩ := hpi w₀ h0
      rcases (L2.le_def z w₀).mp ((L2.lt_add_one_iff hB).mp hz) with hlt | rfl
      · exact absurd (Or.inr hz1) (hleast z hlt)
      · exact ⟨z, hz1, hall₀⟩
    · exact ⟨w₀, h1, hall₀⟩

private theorem satisfies_sepInstance_of_isSigma00_forall (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) (hCA : M ⊨ delta01CA) {n s : ℕ}
    {θ₀ θ₁ : BareFormula L2 (n + 2) s} (h₀ : θ₀.IsSigma00) (h₁ : θ₁.IsSigma00)
    {φ₀ φ₁ : BareFormula L2 (n + 1) s}
    (heq₀ : ∀ ys σ, φ₀.Realize M ys σ ↔ ∀ w : N, θ₀.Realize M (Fin.snoc ys w) σ)
    (heq₁ : ∀ ys σ, φ₁.Realize M ys σ ↔ ∀ w : N, θ₁.Realize M (Fin.snoc ys w) σ) :
    M ⊨ sepInstance φ₀ φ₁ := by
  let shiftZ : Fin (n + 2) → L2.Term (Empty ⊕ Fin (n + 3)) :=
    FirstOrder.Language.Term.liftSubst
      (fun i : Fin (n + 1) => (&(i.castSucc) : L2.Term (Empty ⊕ Fin (n + 2))))
  let sepSigma : BareFormula L2 (n + 1) s :=
    ∃ⁿ (∼θ₁ ⊓ L2.allLtN (&(Fin.last (n + 1))) (θ₀.substBoundN shiftZ))
  let sepPi : BareFormula L2 (n + 1) s :=
    ∀ⁿ (∼θ₀ ⟹ L2.exLtN (&(Fin.last (n + 1)) + 1) (∼(θ₁.substBoundN shiftZ)))
  have hS : sepSigma.IsSigma0 1 :=
    .exN (.lift (.sigma00 (h₁.not.inf (by simp [h₀.substBoundN]))))
  have hP : sepPi.IsPi0 1 :=
    .allN (.lift (.sigma00 (h₀.not.imp (by simp [h₁.substBoundN]))))
  have hRS : ∀ ys σ, sepSigma.Realize M ys σ ↔
      ∃ w : N, ¬ θ₁.Realize M (Fin.snoc ys w) σ ∧
        ∀ z : N, L2.lt z w → θ₀.Realize M (Fin.snoc ys z) σ := fun ys σ => by
    simp [sepSigma, shiftZ, BareFormula.Realize, FirstOrder.Language.Term.realize_liftSubst,
      Fin.snoc_castSucc]
  have hRP : ∀ ys σ, sepPi.Realize M ys σ ↔
      ∀ w : N, ¬ θ₀.Realize M (Fin.snoc ys w) σ →
        ∃ z : N, L2.lt z (L2.add w L2.one) ∧ ¬ θ₁.Realize M (Fin.snoc ys z) σ := fun ys σ => by
    simp [sepPi, shiftZ, BareFormula.Realize, FirstOrder.Language.Term.realize_liftSubst,
      Fin.snoc_castSucc]
  refine (M.satisfies_sepInstance φ₀ φ₁).mpr fun ρ σ hdisj => ?_
  have hpair : ∀ x : N, ¬ ((∀ w : N, θ₀.Realize M (Fin.snoc (Fin.snoc ρ x) w) σ) ∧
      ∀ w : N, θ₁.Realize M (Fin.snoc (Fin.snoc ρ x) w) σ) :=
    fun x ⟨hx₀, hx₁⟩ => hdisj ⟨x, (heq₀ _ _).mpr hx₀, (heq₁ _ _).mpr hx₁⟩
  obtain ⟨X, hX⟩ := (M.satisfies_deltaCAInstance sepSigma sepPi).mp
    (models_delta0kCA_iff.mp hCA n s sepSigma sepPi hS hP) ρ σ
    fun x => (hRS _ _).trans ((sepSigma_iff_sepPi hB hI h₀ h₁ _ _ (hpair x)).trans (hRP _ _).symm)
  refine ⟨X, fun x => ⟨fun hx₀ => ?_, fun hx₁ hxX => ?_⟩⟩
  · have hnot1 : ¬ ∀ w : N, θ₁.Realize M (Fin.snoc (Fin.snoc ρ x) w) σ :=
      fun hx₁ => hpair x ⟨(heq₀ _ _).mp hx₀, hx₁⟩
    obtain ⟨w, hw⟩ := not_forall.mp hnot1
    exact (hX x).mpr ((hRS _ _).mpr ⟨w, hw, fun z _ => (heq₀ _ _).mp hx₀ z⟩)
  · obtain ⟨w, hw, _⟩ := (hRS _ _).mp ((hX x).mp hxX)
    exact hw ((heq₁ _ _).mp hx₁ w)

/-- Every model of `basicAxioms`, `Σ⁰₀` induction, and `Δ⁰₁` comprehension satisfies `Π⁰₁`
separation [S, Exercise IV.4.8]. -/
theorem models_pi01Sep_of_models (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (hCA : M ⊨ delta01CA) : M ⊨ pi01Sep :=
  models_pi01Sep_iff.mpr fun _ _ _ _ h₀ h₁ => by
    obtain ⟨θ₀, hθ₀, -, heq₀⟩ := exists_antitone_isSigma00_of_isPi0_one hB hI h₀
    obtain ⟨θ₁, hθ₁, -, heq₁⟩ := exists_antitone_isSigma00_of_isPi0_one hB hI h₁
    exact satisfies_sepInstance_of_isSigma00_forall hB hI hCA hθ₀ hθ₁ heq₀ heq₁

/-- Over `basicAxioms` and `Σ⁰₀` induction, `Π⁰₁` separation is equivalent to `Δ⁰₁`
comprehension. -/
theorem models_pi01Sep_iff_models_delta01CA (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) :
    M ⊨ pi01Sep ↔ M ⊨ delta01CA :=
  ⟨models_delta01CA_of_models_pi01Sep, models_pi01Sep_of_models hB hI⟩

/-- Over `basicAxioms` and `Σ⁰₀` induction, `Σ⁰₁` separation implies `Π⁰₁` separation. -/
theorem models_pi01Sep_of_models_sigma01Sep (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    (h : M ⊨ sigma01Sep) : M ⊨ pi01Sep :=
  models_pi01Sep_of_models hB hI (models_delta01CA_of_models_sigma01Sep h)

/-- Every model of `RCA₀` satisfies `Π⁰₁` separation [S, Exercise IV.4.8]. -/
theorem models_pi01Sep_of_models_RCA0 (hM : M ⊨ RCA0) : M ⊨ pi01Sep :=
  models_pi01Sep_of_models (models_RCA0_iff.mp hM).1 (models_sigma0kInd_zero_of_models_RCA0 hM)
    (models_RCA0_iff.mp hM).2.2

/-- `RCA₀` semantically entails `Π⁰₁` separation [S, Exercise IV.4.8]. -/
theorem RCA0_entailsTheory_pi01Sep : RCA0.EntailsTheory pi01Sep :=
  Theory.entailsTheory_def.mpr fun _ _ _ hM => models_pi01Sep_of_models_RCA0 hM

/-- Semantic `Π⁰₁` separation in any model of `RCA₀`: any two disjoint `Π⁰₁`-definable predicates
with number and set parameters are separated by a coded set [S, Exercise IV.4.8]. -/
theorem exists_separating_codedSet_of_isPi0_one [hM : M ⊨ RCA0] {n s : ℕ}
    {φ₀ φ₁ : BareFormula L2 (n + 1) s} (h₀ : φ₀.IsPi0 1) (h₁ : φ₁.IsPi0 1)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M)
    (hdisj : ¬ ∃ x : N, φ₀.Realize M (Fin.snoc ρ x) σ ∧ φ₁.Realize M (Fin.snoc ρ x) σ) :
    ∃ X : CodedSet M, ∀ x : N,
      (φ₀.Realize M (Fin.snoc ρ x) σ → x ∈ X) ∧ (φ₁.Realize M (Fin.snoc ρ x) σ → x ∉ X) :=
  (M.satisfies_sepInstance φ₀ φ₁).mp
    (models_pi01Sep_iff.mp (models_pi01Sep_of_models_RCA0 hM) n s φ₀ φ₁ h₀ h₁) ρ σ hdisj

end Pi01SepInRCA0

end TauCeti.SecondOrderArithmetic
