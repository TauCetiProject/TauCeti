/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Subsystems.Arithmetic

/-!
# Separation schemes in models of second-order arithmetic

This file defines the `Π⁰₁` separation scheme `pi01Sep` alongside the existing `Σ⁰₁` separation
scheme `sigma01Sep` and establishes their basic deductive relationships in arbitrary models of
second-order arithmetic:

* Either `Σ⁰₁` separation or `Π⁰₁` separation implies `Δ⁰₁` comprehension directly in any
  `L₂`-structure (`models_delta01CA_of_models_sigma01Sep`, `models_delta01CA_of_models_pi01Sep`).
* In any model of `basicAxioms` and `Σ⁰₀` induction, every `Π⁰₁` formula is equivalent to a
  universal quantification over an antitone `Σ⁰₀` matrix. Using `Σ⁰₀` minimization to compare least
  counterexamples, `Δ⁰₁` comprehension implies `Π⁰₁` separation
  (`models_pi01Sep_of_models`) [S, Exercise IV.4.8].
* Consequently, over `basicAxioms` and `Σ⁰₀` induction, `Π⁰₁` separation is equivalent to
  `Δ⁰₁` comprehension (`models_pi01Sep_iff_models_delta01CA`); in particular, every model of
  `RCA₀` satisfies `Π⁰₁` separation (`models_pi01Sep_of_models_RCA0`,
  `RCA0_entailsTheory_pi01Sep`, `exists_separating_codedSet_of_isPi0_one`).
* Every model of `ACA₀` satisfies `RCA₀ ∪ sigma01Sep`
  (`models_RCA0_union_sigma01Sep_of_models_ACA0`, `ACA0_entailsTheory_RCA0_union_sigma01Sep`).

## Main definitions

* `TauCeti.SecondOrderArithmetic.pi01Sep`: the `Π⁰₁` separation scheme.

## Main results

* `TauCeti.SecondOrderArithmetic.models_pi01Sep_iff`: semantic characterization of `pi01Sep`.
* `TauCeti.SecondOrderArithmetic.models_delta01CA_of_models_sigma01Sep` and
  `TauCeti.SecondOrderArithmetic.models_delta01CA_of_models_pi01Sep`: both separation schemes
  imply `Δ⁰₁` comprehension.
* `TauCeti.SecondOrderArithmetic.models_pi01Sep_of_models` and
  `TauCeti.SecondOrderArithmetic.models_pi01Sep_iff_models_delta01CA`: over `basicAxioms` and
  `Σ⁰₀` induction, `Π⁰₁` separation is equivalent to `Δ⁰₁` comprehension.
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

section Pi01Sep

/-- The `Π⁰₁` separation scheme: `sepInstance φ₀ φ₁` for `Π⁰₁` formulas `φ₀` and `φ₁`
[S, Exercise IV.4.8]. -/
def pi01Sep : Theory L2 :=
  {σ | ∃ (n s : ℕ) (φ₀ φ₁ : BareFormula L2 (n + 1) s),
    φ₀.IsPi0 1 ∧ φ₁.IsPi0 1 ∧ σ = sepInstance φ₀ φ₁}

theorem mem_pi01Sep {σ : Sentence L2} :
    σ ∈ pi01Sep ↔
      ∃ (n s : ℕ) (φ₀ φ₁ : BareFormula L2 (n + 1) s),
        φ₀.IsPi0 1 ∧ φ₁.IsPi0 1 ∧ σ = sepInstance φ₀ φ₁ :=
  (Iff.rfl)

theorem sepInstance_mem_pi01Sep {n s : ℕ} {φ₀ φ₁ : BareFormula L2 (n + 1) s}
    (h₀ : φ₀.IsPi0 1) (h₁ : φ₁.IsPi0 1) : sepInstance φ₀ φ₁ ∈ pi01Sep :=
  ⟨n, s, φ₀, φ₁, h₀, h₁, rfl⟩

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- A model satisfies the `Π⁰₁` separation scheme iff it satisfies every instance. -/
theorem models_pi01Sep_iff :
    M ⊨ pi01Sep ↔
      ∀ (n s : ℕ) (φ₀ φ₁ : BareFormula L2 (n + 1) s), φ₀.IsPi0 1 → φ₁.IsPi0 1 →
        M ⊨ sepInstance φ₀ φ₁ := by
  rw [Theory.model_iff]
  exact ⟨fun h n s φ₀ φ₁ h₀ h₁ => h _ ⟨n, s, φ₀, φ₁, h₀, h₁, rfl⟩,
    fun h _ ⟨n, s, φ₀, φ₁, h₀, h₁, hσ⟩ => hσ ▸ h n s φ₀ φ₁ h₀ h₁⟩

/-- Arithmetical comprehension implies `Π⁰₁` separation. -/
theorem models_pi01Sep_of_models_arithCA (h : M ⊨ arithCA) : M ⊨ pi01Sep :=
  models_pi01Sep_iff.mpr fun n s φ₀ φ₁ h₀ _ =>
    satisfies_sepInstance_of_satisfies_caInstance φ₁
      (models_arithCA_iff.mp h n s φ₀ h₀.isSetQF)

end Pi01Sep

section SepImpliesDeltaCA

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Swapping the two formulas in a `Δ⁰ₖ` comprehension instance yields an equivalent instance. -/
theorem satisfies_deltaCAInstance_comm {n s : ℕ} (φ ψ : BareFormula L2 (n + 1) s) :
    M ⊨ deltaCAInstance φ ψ ↔ M ⊨ deltaCAInstance ψ φ := by
  have swap : ∀ (α β : BareFormula L2 (n + 1) s),
      M ⊨ deltaCAInstance α β → M ⊨ deltaCAInstance β α := fun α β h =>
    (M.satisfies_deltaCAInstance β α).mpr fun ρ σ hiff => by
      obtain ⟨X, hX⟩ := (M.satisfies_deltaCAInstance α β).mp h ρ σ fun x => (hiff x).symm
      exact ⟨X, fun x => (hX x).trans (hiff x).symm⟩
  exact ⟨swap φ ψ, swap ψ φ⟩

/-- Separating `φ` from `ψ.pushNot` implies the `Δ⁰ₖ` comprehension instance for `(φ, ψ)`. -/
theorem satisfies_deltaCAInstance_of_satisfies_sepInstance_pushNot {n s : ℕ}
    {φ ψ : BareFormula L2 (n + 1) s} (h : M ⊨ sepInstance φ ψ.pushNot) :
    M ⊨ deltaCAInstance φ ψ :=
  (M.satisfies_deltaCAInstance φ ψ).mpr fun ρ σ hiff => by
    have hnot : ∀ x : N,
        BareFormula.Realize ψ.pushNot M (Fin.snoc ρ x) σ ↔ ¬ ψ.Realize M (Fin.snoc ρ x) σ :=
      fun x => by
        simpa only [BareFormula.Realize] using
          BoundedFormula.realize_pushNot (M := M) (v := Empty.elim) (xs := Fin.snoc ρ x)
            (V := Empty.elim) (Xs := σ) ψ
    have hdisj : ¬ ∃ x : N,
        φ.Realize M (Fin.snoc ρ x) σ ∧ BareFormula.Realize ψ.pushNot M (Fin.snoc ρ x) σ := by
      rintro ⟨x, hφ, hψ⟩
      exact (hnot x).mp hψ ((hiff x).mp hφ)
    obtain ⟨X, hX⟩ := (M.satisfies_sepInstance φ ψ.pushNot).mp h ρ σ hdisj
    refine ⟨X, fun x => ⟨fun hx => ?_, (hX x).1⟩⟩
    by_contra hφ
    exact (hX x).2 ((hnot x).mpr fun hψ => hφ ((hiff x).mpr hψ)) hx

/-- `Σ⁰₁` separation implies `Δ⁰₁` comprehension in every `L₂`-model. -/
theorem models_delta01CA_of_models_sigma01Sep (h : M ⊨ sigma01Sep) : M ⊨ delta01CA :=
  models_delta0kCA_iff.mpr fun n s φ ψ hφ hψ =>
    satisfies_deltaCAInstance_of_satisfies_sepInstance_pushNot
      (models_sigma01Sep_iff.mp h n s φ ψ.pushNot hφ (by simpa using hψ.pushNot))

/-- `Π⁰₁` separation implies `Δ⁰₁` comprehension in every `L₂`-model. -/
theorem models_delta01CA_of_models_pi01Sep (h : M ⊨ pi01Sep) : M ⊨ delta01CA :=
  models_delta0kCA_iff.mpr fun n s φ ψ hφ hψ =>
    (satisfies_deltaCAInstance_comm φ ψ).mpr <|
      satisfies_deltaCAInstance_of_satisfies_sepInstance_pushNot
        (models_pi01Sep_iff.mp h n s ψ φ.pushNot hψ (by simpa using hφ.pushNot))

/-- Every model of `ACA₀` satisfies `RCA₀ ∪ sigma01Sep`. -/
theorem models_RCA0_union_sigma01Sep_of_models_ACA0 (hM : M ⊨ ACA0) :
    M ⊨ RCA0 ∪ sigma01Sep :=
  (Theory.model_union_iff M RCA0 sigma01Sep).mpr
    ⟨models_RCA0_of_models_ACA0 hM,
      models_sigma01Sep_of_models_arithCA (models_ACA0_iff.mp hM).2.2⟩

/-- `ACA₀` semantically entails `RCA₀ ∪ sigma01Sep`. -/
theorem ACA0_entailsTheory_RCA0_union_sigma01Sep :
    ACA0.EntailsTheory (RCA0 ∪ sigma01Sep) :=
  Theory.entailsTheory_def.mpr fun _ _ _ hM =>
    models_RCA0_union_sigma01Sep_of_models_ACA0 hM

end SepImpliesDeltaCA

section Pi01SepInRCA0

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

private theorem exists_antitone_isSigma00_of_isPi0_one (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) {b : Bool} {k n s : ℕ} {φ : BareFormula L2 n s}
    (hφ : φ.IsArithLevel b k) (hb : b = false) (hk : k = 1) :
    ∃ θ : BareFormula L2 (n + 1) s, θ.IsSigma00 ∧
      (∀ (xs : Fin n → N) (Xs : Fin s → CodedSet M) (w₁ w₂ : N),
        L2.le w₁ w₂ → θ.Realize M (Fin.snoc xs w₂) Xs → θ.Realize M (Fin.snoc xs w₁) Xs) ∧
      ∀ (xs : Fin n → N) (Xs : Fin s → CodedSet M),
        φ.Realize M xs Xs ↔ ∀ w : N, θ.Realize M (Fin.snoc xs w) Xs := by
  induction hφ with
  | sigma00 _ => cases hk
  | @lift _ _ n s φ' h' =>
    cases hk
    have h0 : φ'.IsSigma00 := BoundedFormula.isArithLevel_zero_iff.mp h'
    exact ⟨φ'.liftN, h0.liftN,
      fun xs Xs _ _ _ h => by
        simpa [BareFormula.Realize, Fin.snoc_castSucc] using h,
      fun xs Xs => by
        simp only [BareFormula.Realize, BoundedFormula.realize_liftN, Fin.snoc_castSucc]
        exact ⟨fun h _ => h, fun h => h L2.zero⟩⟩
  | exN _ _ => cases hb
  | @allN _ n s ψ _ ih =>
    cases hb; cases hk
    obtain ⟨θ', hθ', hanti, heq⟩ := ih rfl rfl
    let body : BareFormula L2 (n + 2) s :=
      θ'.substBoundN (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc))
        (&(Fin.last (n + 1)))) (&((Fin.last n).castSucc)))
    let θ : BareFormula L2 (n + 1) s := L2.allLtN (&(Fin.last n)) body
    have hθ_real : ∀ (xs : Fin n → N) (Xs : Fin s → CodedSet M) (w : N),
        θ.Realize M (Fin.snoc xs w) Xs ↔
          ∀ x : N, L2.lt x w → θ'.Realize M (Fin.snoc (Fin.snoc xs x) w) Xs := by
      intro xs Xs w
      simp [θ, body, BareFormula.Realize, BoundedFormula.realize_substBoundN_snoc_snoc,
        -BoundedFormula.realize_substBoundN, Fin.snoc_castSucc]
    refine ⟨θ, by simp [θ, body, hθ'.substBoundN], ?_, ?_⟩
    · intro xs Xs w₁ w₂ hw h2
      rw [hθ_real] at h2 ⊢
      exact fun x hx => hanti (Fin.snoc xs x) Xs w₁ w₂ hw (h2 x (L2.lt_of_lt_of_le hB hI hx hw))
    · intro xs Xs
      simp only [BareFormula.Realize, BoundedFormula.realize_allN, hθ_real, heq]
      refine ⟨fun h w x _ => h x w, fun h x w' => ?_⟩
      let w := L2.add (L2.add x w') L2.one
      have hxw : L2.lt x w :=
        L2.lt_of_le_of_lt hB hI (L2.le_add_right hB hI x w') (L2.lt_add_one hB _)
      have hww' : L2.le w' w :=
        L2.le_trans hB hI (L2.le_add_left hB hI x w') (L2.le_add_right hB hI _ L2.one)
      exact hanti (Fin.snoc xs x) Xs w' w hww' (h w x hxw)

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
    refine ⟨w₁, (L2.lt_add_one_iff hB).mpr ?_, hw₁⟩
    rcases L2.lt_trichotomy hB hI w₁ w with hlt | heq | hgt
    · exact (L2.le_def w₁ w).mpr (Or.inl hlt)
    · exact (L2.le_def w₁ w).mpr (Or.inr heq)
    · exact absurd (hmin w hgt) hw
  · intro hpi
    have hne : ∃ w : N, ¬ θ₀.Realize M (Fin.snoc ys w) σ ∨ ¬ θ₁.Realize M (Fin.snoc ys w) σ := by
      by_contra h
      push Not at h
      exact hdisj ⟨fun w => (h w).1, fun w => (h w).2⟩
    obtain ⟨w₀, hw₀, hleast⟩ := exists_least_of_models_sigma0kInd_zero hB hI (∼θ₀ ⊔ ∼θ₁)
      (h₀.not.sup h₁.not) ys σ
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
    Fin.snoc (fun i : Fin (n + 1) => &(i.castSucc.castSucc)) (&(Fin.last (n + 2)))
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
    simp [sepSigma, shiftZ, BareFormula.Realize, BoundedFormula.realize_substBoundN_snoc,
      -BoundedFormula.realize_substBoundN, Fin.snoc_castSucc]
  have hRP : ∀ ys σ, sepPi.Realize M ys σ ↔
      ∀ w : N, ¬ θ₀.Realize M (Fin.snoc ys w) σ →
        ∃ z : N, L2.lt z (L2.add w L2.one) ∧ ¬ θ₁.Realize M (Fin.snoc ys z) σ := fun ys σ => by
    simp [sepPi, shiftZ, BareFormula.Realize, BoundedFormula.realize_substBoundN_snoc,
      -BoundedFormula.realize_substBoundN, Fin.snoc_castSucc]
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
    obtain ⟨θ₀, hθ₀, -, heq₀⟩ := exists_antitone_isSigma00_of_isPi0_one hB hI h₀ rfl rfl
    obtain ⟨θ₁, hθ₁, -, heq₁⟩ := exists_antitone_isSigma00_of_isPi0_one hB hI h₁ rfl rfl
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
