/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Subsystems.Induction
import TauCeti.ModelTheory.Semantics

/-!
# Bounding schemes, Parsons's theorem, and `BΣ⁰ₖ₊₁ ↔ BΠ⁰ₖ`

This file develops the theory of bounding (collection) schemes in models of elementary
arithmetical induction (`basicAxioms` and `sigma0kInd 0`, and in particular in every model of
`RCA₀`), building on the quantifier-contraction and bounded-quantifier combinators from
`TauCeti.SecondOrderArithmetic.Subsystems.Induction`:

* `boundScheme Γ`: the collection scheme `BΓ` for any class `Γ` of bare `L₂`-formulas, together
  with the `Π⁰ₖ` specialization `pi0kBound k` (matching `sigma0kBound k = BΣ⁰ₖ` from
  `TauCeti.SecondOrderArithmetic.Subsystems.Basic`).
* `contractAllN`: dual to `contractExN`, contracting a leading block of unbounded `∀ⁿ`
  quantifiers in a `Π⁰ₖ₊₁` formula into a single quantifier over a `Σ⁰ₖ` matrix.
* Level-uniform and entailment forms of **Parsons's theorem** [DM, Thm. 6.1.2] over `boundAllLtN`
  and `boundExLtN`.
* Equivalence of `BΣ⁰ₖ₊₁` and `BΠ⁰ₖ` over `basicAxioms ∪ sigma0kInd 0` [DM, Thm. 6.1.3], and the
  semantic entailment corollaries `IΣ⁰ₖ₊₁ ⊨ BΠ⁰ₖ` and `RCA₀ ⊨ BΣ⁰₁`.

## Main definitions

* `TauCeti.SecondOrderArithmetic.boundScheme`, `TauCeti.SecondOrderArithmetic.pi0kBound`:
  the general bounding scheme `BΓ` and its `Π⁰ₖ` specialization.
* `TauCeti.SecondOrder.BoundedFormula.contractAllN`: leading universal-quantifier contraction.

## Main results

* `TauCeti.SecondOrder.BoundedFormula.realize_allN_contractAllN`: semantic equivalence of
  `∀ⁿ (contractAllN k φ)` and `φ` over `basicAxioms ∪ sigma0kInd 0`.
* `TauCeti.SecondOrder.BoundedFormula.realize_boundAllLtN`,
  `TauCeti.SecondOrder.BoundedFormula.realize_boundExLtN`,
  `TauCeti.SecondOrder.BoundedFormula.entails_boundAllLtN_iff`,
  `TauCeti.SecondOrder.BoundedFormula.entails_boundExLtN_iff`: level-uniform and entailment forms
  of Parsons's theorem.
* `TauCeti.SecondOrderArithmetic.models_sigma0kBound_succ_iff_models_pi0kBound`,
  `TauCeti.SecondOrderArithmetic.entailsTheory_sigma0kBound_succ`,
  `TauCeti.SecondOrderArithmetic.entailsTheory_pi0kBound_of_sigma0kBound_succ`:
  equivalence of `BΣ⁰ₖ₊₁` and `BΠ⁰ₖ` over `basicAxioms ∪ sigma0kInd 0`.
* `TauCeti.SecondOrderArithmetic.models_pi0kBound_of_models_sigma0kInd`,
  `TauCeti.SecondOrderArithmetic.entailsTheory_sigma0kBound_one_of_RCA0`:
  `Π⁰ₖ` bounding from `Σ⁰ₖ₊₁` induction and `RCA₀ ⊨ BΣ⁰₁`.

## References

* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, Def. 6.1.1, Thms. 6.1.2–6.1.3, and §6.1.
* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Ex. II.3.14.
-/

public section

universe u' v' w

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

section Schemes

/-- The bounding (collection) scheme `BΓ` for a class `Γ` of bare `L₂`-formulas
[DM, Def. 6.1.1]. -/
def boundScheme (Γ : ∀ {n s : ℕ}, BareFormula L2 n s → Prop) : Theory L2 :=
  {σ | ∃ (n s : ℕ) (φ : BareFormula L2 (n + 2) s), Γ φ ∧ σ = boundInstance φ}

theorem mem_boundScheme {Γ : ∀ {n s : ℕ}, BareFormula L2 n s → Prop} {σ : Sentence L2} :
    σ ∈ boundScheme Γ ↔
      ∃ (n s : ℕ) (φ : BareFormula L2 (n + 2) s), Γ φ ∧ σ = boundInstance φ :=
  Iff.rfl

theorem boundInstance_mem_boundScheme {Γ : ∀ {n s : ℕ}, BareFormula L2 n s → Prop}
    {n s : ℕ} {φ : BareFormula L2 (n + 2) s} (hφ : Γ φ) :
    boundInstance φ ∈ boundScheme Γ :=
  ⟨n, s, φ, hφ, rfl⟩

theorem boundScheme_mono {Γ Γ' : ∀ {n s : ℕ}, BareFormula L2 n s → Prop}
    (h : ∀ {n s : ℕ} {φ : BareFormula L2 n s}, Γ φ → Γ' φ) :
    boundScheme Γ ⊆ boundScheme Γ' :=
  fun _ ⟨n, s, φ, hφ, hσ⟩ => ⟨n, s, φ, h hφ, hσ⟩

/-- `sigma0kBound k` is the `Σ⁰ₖ` instance of `boundScheme`. -/
theorem sigma0kBound_eq_boundScheme (k : ℕ) :
    sigma0kBound k = boundScheme (fun φ => φ.IsSigma0 k) := by
  ext σ
  simp [mem_sigma0kBound, mem_boundScheme]

/-- The `Π⁰ₖ` bounding (collection) scheme `BΠ⁰ₖ` [DM, Def. 6.1.1]. -/
def pi0kBound (k : ℕ) : Theory L2 :=
  boundScheme (fun φ => φ.IsPi0 k)

theorem mem_pi0kBound {k : ℕ} {σ : Sentence L2} :
    σ ∈ pi0kBound k ↔
      ∃ (n s : ℕ) (φ : BareFormula L2 (n + 2) s), φ.IsPi0 k ∧ σ = boundInstance φ :=
  Iff.rfl

theorem boundInstance_mem_pi0kBound {k n s : ℕ} {φ : BareFormula L2 (n + 2) s}
    (hφ : φ.IsPi0 k) : boundInstance φ ∈ pi0kBound k :=
  ⟨n, s, φ, hφ, rfl⟩

/-- The `Π⁰ₖ` bounding schemes increase with `k`. -/
theorem pi0kBound_mono {k k' : ℕ} (hk : k ≤ k') : pi0kBound k ⊆ pi0kBound k' :=
  boundScheme_mono fun h => h.of_le hk

/-- At level `0`, `BΠ⁰₀` and `BΣ⁰₀` coincide because both classes are `Σ⁰₀`. -/
@[simp] theorem pi0kBound_zero_eq_sigma0kBound_zero : pi0kBound 0 = sigma0kBound 0 := by
  ext σ
  simp [pi0kBound, mem_boundScheme, mem_sigma0kBound]

/-- Every `Π⁰ₖ` bounding instance is a `Σ⁰ₖ₊₁` bounding instance. -/
theorem pi0kBound_subset_sigma0kBound_succ (k : ℕ) : pi0kBound k ⊆ sigma0kBound (k + 1) := by
  rw [pi0kBound, sigma0kBound_eq_boundScheme]
  exact boundScheme_mono fun h => .lift (by simpa using h)

/-- Every `Σ⁰ₖ` bounding instance is a `Π⁰ₖ₊₁` bounding instance. -/
theorem sigma0kBound_subset_pi0kBound_succ (k : ℕ) : sigma0kBound k ⊆ pi0kBound (k + 1) := by
  rw [pi0kBound, sigma0kBound_eq_boundScheme]
  exact boundScheme_mono fun h => .lift (by simpa using h)

section Models

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- A model satisfies `boundScheme Γ` iff it satisfies every instance for `φ` in `Γ`. -/
theorem models_boundScheme_iff {Γ : ∀ {n s : ℕ}, BareFormula L2 n s → Prop} :
    M ⊨ boundScheme Γ ↔
      ∀ (n s : ℕ) (φ : BareFormula L2 (n + 2) s), Γ φ → M ⊨ boundInstance φ := by
  rw [Theory.model_iff]
  exact ⟨fun h n s φ hφ => h _ ⟨n, s, φ, hφ, rfl⟩,
    fun h _ ⟨n, s, φ, hφ, hσ⟩ => hσ ▸ h n s φ hφ⟩

/-- A model satisfies the `Π⁰ₖ` bounding scheme iff it satisfies every instance. -/
theorem models_pi0kBound_iff {k : ℕ} :
    M ⊨ pi0kBound k ↔
      ∀ (n s : ℕ) (φ : BareFormula L2 (n + 2) s), φ.IsPi0 k → M ⊨ boundInstance φ :=
  models_boundScheme_iff

/-- Every model of `BΣ⁰ₖ₊₁` satisfies `BΠ⁰ₖ` (since `Π⁰ₖ ⊆ Σ⁰ₖ₊₁`). -/
theorem models_pi0kBound_of_models_sigma0kBound_succ {k : ℕ} (h : M ⊨ sigma0kBound (k + 1)) :
    M ⊨ pi0kBound k :=
  h.mono (pi0kBound_subset_sigma0kBound_succ k)

/-- Semantic bounding for a binary predicate `P` defined by a `Γ`-formula with number parameters
`ρ` and set parameters `σ` in a model of `boundScheme Γ`. -/
theorem exists_bound_of_models_boundScheme {Γ : ∀ {n s : ℕ}, BareFormula L2 n s → Prop}
    (hBnd : M ⊨ boundScheme Γ) {n s : ℕ} (φ : BareFormula L2 (n + 2) s) (hφ : Γ φ)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M) {P : N → N → Prop}
    (hP : ∀ x y, φ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ ↔ P x y)
    (z : N) (hz : ∀ x, L2.lt x z → ∃ y, P x y) :
    ∃ w, ∀ x, L2.lt x z → ∃ y, L2.lt y w ∧ P x y := by
  have h := (M.satisfies_boundInstance φ).mp (models_boundScheme_iff.mp hBnd n s φ hφ) ρ σ z
  simp only [hP] at h
  exact h hz

/-- Semantic `Σ⁰ₖ` bounding for a binary predicate `P`. -/
theorem exists_bound_of_models_sigma0kBound {k : ℕ} (hBnd : M ⊨ sigma0kBound k) {n s : ℕ}
    (φ : BareFormula L2 (n + 2) s) (hφ : φ.IsSigma0 k)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M) {P : N → N → Prop}
    (hP : ∀ x y, φ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ ↔ P x y)
    (z : N) (hz : ∀ x, L2.lt x z → ∃ y, P x y) :
    ∃ w, ∀ x, L2.lt x z → ∃ y, L2.lt y w ∧ P x y := by
  rw [sigma0kBound_eq_boundScheme] at hBnd
  exact exists_bound_of_models_boundScheme hBnd φ hφ ρ σ hP z hz

/-- Semantic `Π⁰ₖ` bounding for a binary predicate `P`. -/
theorem exists_bound_of_models_pi0kBound {k : ℕ} (hBnd : M ⊨ pi0kBound k) {n s : ℕ}
    (φ : BareFormula L2 (n + 2) s) (hφ : φ.IsPi0 k)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M) {P : N → N → Prop}
    (hP : ∀ x y, φ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ ↔ P x y)
    (z : N) (hz : ∀ x, L2.lt x z → ∃ y, P x y) :
    ∃ w, ∀ x, L2.lt x z → ∃ y, L2.lt y w ∧ P x y :=
  exists_bound_of_models_boundScheme hBnd φ hφ ρ σ hP z hz

end Models

end Schemes

end TauCeti.SecondOrderArithmetic

namespace TauCeti.SecondOrder.BoundedFormula

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

section Parsons

variable {α : Type u'} {β : Type v'}

/-- Dual to `contractExN`: contract a leading block of `∀ⁿ` quantifiers in a `Π⁰ₖ₊₁` formula
`φ` into a single matrix so that `∀ⁿ (contractAllN k φ)` is equivalent to `φ` in every model of
`basicAxioms` and `sigma0kInd 0` (`realize_allN_contractAllN`). When `φ` is `Π⁰ₖ₊₁`, the output
`contractAllN k φ` is `Σ⁰ₖ` (`IsArithLevel.contractAllN`). -/
def contractAllN (k : ℕ) {n s : ℕ} (φ : BoundedFormula L2 α β n s) :
    BoundedFormula L2 α β (n + 1) s :=
  (contractExN k φ.pushNot).pushNot

/-- Unfolding equation for `contractAllN k φ`. -/
theorem contractAllN_def (k : ℕ) {n s : ℕ} (φ : BoundedFormula L2 α β n s) :
    contractAllN k φ = (contractExN k φ.pushNot).pushNot :=
  (rfl)

/-- `contractAllN k φ` is `Σ⁰ₖ` whenever `φ` is `Π⁰ₖ₊₁`. -/
theorem IsArithLevel.contractAllN {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (hφ : φ.IsPi0 (k + 1)) : (BoundedFormula.contractAllN k φ).IsSigma0 k := by
  have h := IsArithLevel.contractExN (by simpa using hφ.pushNot)
  simpa [contractAllN_def] using h.pushNot

/-- On a `Σ⁰₀` body, `boundExLtN 0` reduces to `L2.exLtN t φ`. -/
theorem boundExLtN_zero_of_isSigma00 {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsSigma00) :
    boundExLtN 0 t φ = L2.exLtN t φ := by
  rw [boundExLtN_def, boundAllLtN_zero, pushNot_of_isSigma00 hφ,
    pushNot_of_isSigma00 (.allLtN t hφ.not), L2.exLtN_def]

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- In any model of `basicAxioms` and `sigma0kInd 0`, `∀ⁿ (contractAllN k φ)` is semantically
equivalent to `φ` (for arbitrary open formulas, with no bounding assumption). -/
theorem realize_allN_contractAllN (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (k : ℕ)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (φ : BoundedFormula L2 α β n s) :
    (∀ⁿ (contractAllN k φ)).Realize M v xs V Xs ↔ φ.Realize M v xs V Xs := by
  have h := realize_exN_contractExN hB hI k (v := v) (xs := xs) (V := V) (Xs := Xs) φ.pushNot
  simpa [contractAllN_def, realize_allN, realize_exN] using not_congr h

/-- Level-uniform **Parsons's theorem** for bounded universal quantifiers: for every `k : ℕ`,
in any model of `basicAxioms`, `sigma0kInd 0`, and `sigma0kBound k`, the `Σ⁰ₖ` formula
`boundAllLtN k t φ` is equivalent to `(∀ x < t) φ` for every (possibly open) `Σ⁰ₖ` formula `φ`
[DM, Thm. 6.1.2]. -/
theorem realize_boundAllLtN (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k n s : ℕ} (hBnd : M ⊨ sigma0kBound k) (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsSigma0 k)
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    (boundAllLtN k t φ).Realize M v xs V Xs ↔
      ∀ x : N, L2.lt x (t.realize (Sum.elim v xs)) → φ.Realize M v (Fin.snoc xs x) V Xs := by
  cases k with
  | zero => simp
  | succ k => exact realize_boundAllLtN_succ hB hI hBnd t hφ

/-- Level-uniform **Parsons's theorem** for bounded existential quantifiers: for every `k : ℕ`,
in any model of `basicAxioms`, `sigma0kInd 0`, and `sigma0kBound k`, the `Π⁰ₖ` formula
`boundExLtN k t φ` is equivalent to `(∃ x < t) φ` for every (possibly open) `Π⁰ₖ` formula `φ`
[DM, Thm. 6.1.2]. -/
theorem realize_boundExLtN (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k n s : ℕ} (hBnd : M ⊨ sigma0kBound k) (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsPi0 k)
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    (boundExLtN k t φ).Realize M v xs V Xs ↔
      ∃ x : N, L2.lt x (t.realize (Sum.elim v xs)) ∧ φ.Realize M v (Fin.snoc xs x) V Xs := by
  cases k with
  | zero => simp
  | succ k => exact realize_boundExLtN_succ hB hI hBnd t hφ

/-- Semantic equivalence of `boundAllLtN k t φ` and `L2.allLtN t φ` in models of
`basicAxioms ∪ sigma0kInd 0 ∪ sigma0kBound k`. -/
theorem realize_boundAllLtN_iff_allLtN (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k n s : ℕ} (hBnd : M ⊨ sigma0kBound k) (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsSigma0 k)
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    (boundAllLtN k t φ).Realize M v xs V Xs ↔ (L2.allLtN t φ).Realize M v xs V Xs := by
  rw [realize_boundAllLtN hB hI hBnd t hφ]
  exact (L2.realize_allLtN t φ).symm

/-- Semantic equivalence of `boundExLtN k t φ` and `L2.exLtN t φ` in models of
`basicAxioms ∪ sigma0kInd 0 ∪ sigma0kBound k`. -/
theorem realize_boundExLtN_iff_exLtN (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k n s : ℕ} (hBnd : M ⊨ sigma0kBound k) (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsPi0 k)
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    (boundExLtN k t φ).Realize M v xs V Xs ↔ (L2.exLtN t φ).Realize M v xs V Xs := by
  rw [realize_boundExLtN hB hI hBnd t hφ]
  exact (L2.realize_exLtN t φ).symm

/-- Entailment form of Parsons's theorem for bounded universal quantifiers. -/
theorem entails_boundAllLtN_iff {k n s : ℕ} (t : L2.Term (Empty ⊕ Fin n))
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 k) :
    (basicAxioms ∪ sigma0kInd 0 ∪ sigma0kBound k).Entails
      (BoundedFormula.alls (boundAllLtN k t φ ⇔ L2.allLtN t φ)) := by
  rw [Theory.entails_def]
  intro N _ M hM
  rw [Theory.model_union_iff, Theory.model_union_iff] at hM
  refine (Sentence.realize_alls _).mpr fun xs Xs => ?_
  simpa [BareFormula.Realize] using
    realize_boundAllLtN_iff_allLtN hM.1.1 hM.1.2 hM.2 t hφ (xs := xs) (Xs := Xs)

/-- Entailment form of Parsons's theorem for bounded existential quantifiers. -/
theorem entails_boundExLtN_iff {k n s : ℕ} (t : L2.Term (Empty ⊕ Fin n))
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsPi0 k) :
    (basicAxioms ∪ sigma0kInd 0 ∪ sigma0kBound k).Entails
      (BoundedFormula.alls (boundExLtN k t φ ⇔ L2.exLtN t φ)) := by
  rw [Theory.entails_def]
  intro N _ M hM
  rw [Theory.model_union_iff, Theory.model_union_iff] at hM
  refine (Sentence.realize_alls _).mpr fun xs Xs => ?_
  simpa [BareFormula.Realize] using
    realize_boundExLtN_iff_exLtN hM.1.1 hM.1.2 hM.2 t hφ (xs := xs) (Xs := Xs)

end Parsons

end TauCeti.SecondOrder.BoundedFormula

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

section EquivalenceAndInduction

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Over `basicAxioms ∪ sigma0kInd 0`, `BΠ⁰ₖ` implies `BΣ⁰ₖ₊₁` [DM, Thm. 6.1.3]. -/
theorem models_sigma0kBound_succ_of_models_pi0kBound (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) {k : ℕ} (hPi : M ⊨ pi0kBound k) :
    M ⊨ sigma0kBound (k + 1) :=
  models_sigma0kBound_succ_of_pi0kBound hB hI (models_pi0kBound_iff.mp hPi)

/-- Equivalence of `BΣ⁰ₖ₊₁` and `BΠ⁰ₖ` in every model of `basicAxioms` and `sigma0kInd 0`
[DM, Thm. 6.1.3]. -/
theorem models_sigma0kBound_succ_iff_models_pi0kBound (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) (k : ℕ) :
    M ⊨ sigma0kBound (k + 1) ↔ M ⊨ pi0kBound k :=
  ⟨models_pi0kBound_of_models_sigma0kBound_succ,
    models_sigma0kBound_succ_of_models_pi0kBound hB hI⟩

/-- `basicAxioms ∪ sigma0kInd 0 ∪ pi0kBound k` semantically entails `sigma0kBound (k + 1)`. -/
theorem entailsTheory_sigma0kBound_succ (k : ℕ) :
    (basicAxioms ∪ sigma0kInd 0 ∪ pi0kBound k).EntailsTheory (sigma0kBound (k + 1)) := by
  rw [Theory.entailsTheory_def]
  intro N _ M hM
  rw [Theory.model_union_iff, Theory.model_union_iff] at hM
  exact models_sigma0kBound_succ_of_models_pi0kBound hM.1.1 hM.1.2 hM.2

/-- `sigma0kBound (k + 1)` semantically entails `pi0kBound k`. -/
theorem entailsTheory_pi0kBound_of_sigma0kBound_succ (k : ℕ) :
    (sigma0kBound (k + 1)).EntailsTheory (pi0kBound k) := by
  rw [Theory.entailsTheory_def]
  exact fun _ _ _ hM => models_pi0kBound_of_models_sigma0kBound_succ hM

/-- `Σ⁰ₖ₊₁` induction implies `BΠ⁰ₖ` over `basicAxioms`. -/
theorem models_pi0kBound_of_models_sigma0kInd (hB : M ⊨ basicAxioms) {k : ℕ}
    (hInd : M ⊨ sigma0kInd (k + 1)) : M ⊨ pi0kBound k :=
  models_pi0kBound_of_models_sigma0kBound_succ
    (models_sigma0kBound_of_models_sigma0kInd hB hInd)

/-- `RCA₀` semantically entails `sigma0kBound 1` (`BΣ⁰₁`). -/
theorem entailsTheory_sigma0kBound_one_of_RCA0 : RCA0.EntailsTheory (sigma0kBound 1) := by
  rw [Theory.entailsTheory_def]
  exact fun _ _ _ hM => models_sigma01Bound hM

end EquivalenceAndInduction

end TauCeti.SecondOrderArithmetic
