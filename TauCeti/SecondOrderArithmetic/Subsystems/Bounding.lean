/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Subsystems.Arithmetic
public import TauCeti.SecondOrderArithmetic.Syntax.Prenex
import TauCeti.ModelTheory.Semantics

/-!
# Bounding schemes, Parsons's theorem, and `BΣ⁰ₖ₊₁ ↔ BΠ⁰ₖ`

This file develops the theory of bounding (collection) schemes in models of elementary
arithmetical induction (`basicAxioms` and `sigma0kInd 0`, and in particular in every model of
`RCA₀`):

* `boundScheme Γ`: the collection scheme `BΓ` for any class `Γ` of bare `L₂`-formulas, together
  with the `Π⁰ₖ` specialization `pi0kBound k` (matching `sigma0kBound k = BΣ⁰ₖ` from
  `TauCeti.SecondOrderArithmetic.Subsystems.Basic`).
* `parsonsAllLtN` and `parsonsExLtN`: syntactic quantifier-manipulation combinators expressing
  `(∀ x < t) φ` for `φ ∈ Σ⁰ₖ` as a `Σ⁰ₖ` formula and `(∃ x < t) φ` for `φ ∈ Π⁰ₖ` as a `Π⁰ₖ`
  formula, semantically equivalent in every model of `basicAxioms ∪ sigma0kInd 0 ∪ sigma0kBound k`
  (**Parsons's theorem** [DM, Thm. 6.1.2]).
* `contractExN` and `contractAllN`: syntactic contraction of a leading block of unbounded `∃ⁿ`
  (resp. `∀ⁿ`) quantifiers into a single quantifier, using only `L2.add` (not pairing) so no
  pair-decoding guard is needed for non-surjective pairing.
* Equivalence of `BΣ⁰ₖ₊₁` and `BΠ⁰ₖ` over `basicAxioms ∪ sigma0kInd 0` [DM, Thm. 6.1.3], and the
  implication `IΣ⁰ₖ₊₁ → BΣ⁰ₖ₊₁` (in particular, `RCA₀ ⊨ BΣ⁰₁`).

## Main definitions

* `TauCeti.SecondOrderArithmetic.boundScheme`, `TauCeti.SecondOrderArithmetic.pi0kBound`:
  the general bounding scheme `BΓ` and its `Π⁰ₖ` specialization.
* `TauCeti.SecondOrder.BoundedFormula.parsonsAllLtN`,
  `TauCeti.SecondOrder.BoundedFormula.parsonsExLtN`: Parsons's bounded-quantifier combinators.
* `TauCeti.SecondOrder.BoundedFormula.contractExN`,
  `TauCeti.SecondOrder.BoundedFormula.contractAllN`: leading-quantifier block contraction.

## Main results

* `TauCeti.SecondOrder.BoundedFormula.realize_parsonsAllLtN`,
  `TauCeti.SecondOrder.BoundedFormula.realize_parsonsExLtN`,
  `TauCeti.SecondOrder.BoundedFormula.entails_parsonsAllLtN_iff`,
  `TauCeti.SecondOrder.BoundedFormula.entails_parsonsExLtN_iff`: Parsons's theorem.
* `TauCeti.SecondOrderArithmetic.models_sigma0kBound_succ_iff_models_pi0kBound`,
  `TauCeti.SecondOrderArithmetic.entailsTheory_sigma0kBound_succ`,
  `TauCeti.SecondOrderArithmetic.entailsTheory_pi0kBound_of_sigma0kBound_succ`:
  equivalence of `BΣ⁰ₖ₊₁` and `BΠ⁰ₖ` over `basicAxioms ∪ sigma0kInd 0`.
* `TauCeti.SecondOrderArithmetic.models_sigma0kBound_succ_of_models_sigma0kInd`,
  `TauCeti.SecondOrderArithmetic.models_pi0kBound_of_models_sigma0kInd`,
  `TauCeti.SecondOrderArithmetic.models_sigma0kBound_one_of_models_RCA0`,
  `TauCeti.SecondOrderArithmetic.entailsTheory_sigma0kBound_one_of_RCA0`:
  bounding from induction (`IΣ⁰ₖ₊₁ → BΣ⁰ₖ₊₁` and `RCA₀ ⊨ BΣ⁰₁`).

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

section ParsonsSyntax

variable {α : Type u'} {β : Type v'}

/-- Insert an unused bound number variable immediately before the last two bound variables. -/
private def insertBeforeLastTwo {n s : ℕ} (φ : BoundedFormula L2 α β (n + 2) s) :
    BoundedFormula L2 α β (n + 3) s :=
  φ.substBoundN (Fin.snoc (Fin.snoc
    (fun i : Fin n => &(i.castSucc.castSucc.castSucc))
    (&(Fin.last (n + 1)).castSucc))
    (&(Fin.last (n + 2))))

private theorem realize_insertBeforeLastTwo {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N} {a b c : N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (φ : BoundedFormula L2 α β (n + 2) s) :
    (insertBeforeLastTwo φ).Realize M v (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) V Xs ↔
      φ.Realize M v (Fin.snoc (Fin.snoc xs b) c) V Xs := by
  simp [insertBeforeLastTwo, realize_substBoundN_snoc_snoc, -realize_substBoundN,
    Fin.snoc_castSucc]

private theorem IsArithLevel.insertBeforeLastTwo {b : Bool} {k n s : ℕ}
    {φ : BoundedFormula L2 α β (n + 2) s} (hφ : φ.IsArithLevel b k) :
    (insertBeforeLastTwo φ).IsArithLevel b k :=
  hφ.substBoundN _

/-- Contract a leading block of non-`Σ⁰₀` existential number quantifiers into a single bounding
variable appended at `Fin.last n`, using the supplied bounded-existential combinator `exLt`. -/
private def contractExNAux {s : ℕ}
    (exLt : ∀ {n : ℕ}, L2.Term (α ⊕ Fin n) →
      BoundedFormula L2 α β (n + 1) s → BoundedFormula L2 α β n s) :
    ∀ {n : ℕ}, BoundedFormula L2 α β n s → BoundedFormula L2 α β (n + 1) s
  | n, φ@(.imp (.allN (.imp φ₁ .falsum)) .falsum) =>
    if φ.IsSigma00 then φ.liftN
    else
      let ψ₁ := contractExNAux exLt φ₁
      exLt (&(Fin.last n) + 1) (exLt (&(Fin.last n).castSucc + 1) (insertBeforeLastTwo ψ₁))
  | _, φ => φ.liftN
termination_by _ φ => sizeOf φ

private theorem contractExNAux_of_isSigma00 {s : ℕ}
    (exLt : ∀ {n : ℕ}, L2.Term (α ⊕ Fin n) →
      BoundedFormula L2 α β (n + 1) s → BoundedFormula L2 α β n s)
    {n : ℕ} {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00) :
    contractExNAux exLt φ = φ.liftN := by
  cases φ with
  | imp φ₁ φ₂ =>
    cases φ₁ with
    | allN χ =>
      cases χ with
      | imp _ χ₂ =>
        cases χ₂ <;> cases φ₂ <;> simp [contractExNAux, h]
      | _ => cases φ₂ <;> simp [contractExNAux]
    | _ => simp [contractExNAux]
  | _ => simp [contractExNAux]

private theorem contractExNAux_exN_of_not_isSigma00 {s : ℕ}
    (exLt : ∀ {n : ℕ}, L2.Term (α ⊕ Fin n) →
      BoundedFormula L2 α β (n + 1) s → BoundedFormula L2 α β n s)
    {n : ℕ} {φ₁ : BoundedFormula L2 α β (n + 1) s} (h : ¬ (∃ⁿ φ₁).IsSigma00) :
    contractExNAux exLt (∃ⁿ φ₁) =
      exLt (&(Fin.last n) + 1)
        (exLt (&(Fin.last n).castSucc + 1) (insertBeforeLastTwo (contractExNAux exLt φ₁))) := by
  conv_lhs => rw [exN_eq_imp_allN]; unfold contractExNAux
  simp [← exN_eq_imp_allN, h]

private theorem contractExNAux_of_ne_exN {s : ℕ}
    (exLt : ∀ {n : ℕ}, L2.Term (α ⊕ Fin n) →
      BoundedFormula L2 α β (n + 1) s → BoundedFormula L2 α β n s)
    {n : ℕ} {φ : BoundedFormula L2 α β n s} (hne : ∀ φ₁, φ ≠ ∃ⁿ φ₁) :
    contractExNAux exLt φ = φ.liftN := by
  unfold contractExNAux
  split
  · exact absurd rfl (hne _)
  · rfl

private theorem exNInduction {s : ℕ}
    {P : ∀ {n : ℕ}, BoundedFormula L2 α β n s → Prop}
    (sigma00 : ∀ {n : ℕ} {φ : BoundedFormula L2 α β n s}, φ.IsSigma00 → P φ)
    (exN : ∀ {n : ℕ} {φ₁ : BoundedFormula L2 α β (n + 1) s},
      ¬ (∃ⁿ φ₁).IsSigma00 → P φ₁ → P (∃ⁿ φ₁))
    (other : ∀ {n : ℕ} {φ : BoundedFormula L2 α β n s},
      ¬ φ.IsSigma00 → (∀ φ₁, φ ≠ ∃ⁿ φ₁) → P φ)
    {n : ℕ} (φ : BoundedFormula L2 α β n s) : P φ := by
  by_cases hsig : φ.IsSigma00
  · exact sigma00 hsig
  · by_cases hex : ∃ φ₁, φ = ∃ⁿ φ₁
    · obtain ⟨φ₁, hφ₁⟩ := hex
      have hlt : sizeOf φ₁ < sizeOf φ := hφ₁ ▸ sizeOf_lt_sizeOf_exN φ₁
      subst hφ₁
      exact exN hsig (exNInduction sigma00 exN other φ₁)
    · push Not at hex
      exact other hsig hex
termination_by sizeOf φ

private theorem isPi0_contractExNAux {k s : ℕ}
    (exLt : ∀ {n : ℕ}, L2.Term (α ⊕ Fin n) →
      BoundedFormula L2 α β (n + 1) s → BoundedFormula L2 α β n s)
    (hexLt : ∀ {n : ℕ} (t : L2.Term (α ⊕ Fin n)) {χ : BoundedFormula L2 α β (n + 1) s},
      χ.IsPi0 k → (exLt t χ).IsPi0 k)
    {n : ℕ} {φ : BoundedFormula L2 α β n s} (hφ : φ.IsSigma0 (k + 1)) :
    (contractExNAux exLt φ).IsPi0 k := by
  induction φ using exNInduction with
  | sigma00 hsig =>
    rw [contractExNAux_of_isSigma00 exLt hsig]
    exact .of_isSigma00 hsig.liftN
  | exN hsig ih =>
    rw [contractExNAux_exN_of_not_isSigma00 exLt hsig]
    exact hexLt _ (hexLt _ (ih (isArithLevel_of_exN hφ)).insertBeforeLastTwo)
  | other _ hne =>
    rw [contractExNAux_of_ne_exN exLt hne]
    exact (isArithLevel_false_of_not_exN hφ hne).liftN

private def parsonsAllLtNAux : (k : ℕ) → {n s : ℕ} → L2.Term (α ⊕ Fin n) →
    BoundedFormula L2 α β (n + 1) s → BoundedFormula L2 α β n s
  | 0, _, _, t, φ => L2.allLtN t φ
  | k + 1, n, _, t, φ =>
    let exLt : ∀ {m : ℕ}, L2.Term (α ⊕ Fin m) →
        BoundedFormula L2 α β (m + 1) _ → BoundedFormula L2 α β m _ :=
      fun t' χ => (parsonsAllLtNAux k t' χ.pushNot).pushNot
    let ψ := contractExNAux exLt φ
    ∃ⁿ (allLtNPi0 k (t.liftAt 1 n) (exLt (&(Fin.last n).castSucc) (insertBeforeLastTwo ψ)))

/-- **Parsons's bounded universal quantifier**: given `t` and a `Σ⁰ₖ` formula `φ`, produces a
`Σ⁰ₖ` formula equivalent to `(∀ x < t) φ` in every model of `basicAxioms ∪ sigma0kInd 0 ∪
sigma0kBound k` [DM, Thm. 6.1.2]. -/
def parsonsAllLtN (k : ℕ) {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) : BoundedFormula L2 α β n s :=
  parsonsAllLtNAux k t φ

/-- **Parsons's bounded existential quantifier**: dual to `parsonsAllLtN`, given `t` and a `Π⁰ₖ`
formula `φ`, produces a `Π⁰ₖ` formula equivalent to `(∃ x < t) φ` in every model of
`basicAxioms ∪ sigma0kInd 0 ∪ sigma0kBound k` [DM, Thm. 6.1.2]. -/
def parsonsExLtN (k : ℕ) {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) : BoundedFormula L2 α β n s :=
  (parsonsAllLtN k t φ.pushNot).pushNot

/-- Contract a leading block of `∃ⁿ` quantifiers in a `Σ⁰ₖ₊₁` formula `φ` into a single
bounding variable at `Fin.last n`, yielding a `Π⁰ₖ` formula `ψ` such that `∃ⁿ ψ` is equivalent
to `φ` in every model of `basicAxioms ∪ sigma0kInd 0 ∪ sigma0kBound k`. -/
def contractExN (k : ℕ) {n s : ℕ} (φ : BoundedFormula L2 α β n s) :
    BoundedFormula L2 α β (n + 1) s :=
  contractExNAux (fun t' χ => parsonsExLtN k t' χ) φ

/-- Dual to `contractExN`: contract a leading block of `∀ⁿ` quantifiers in a `Π⁰ₖ₊₁` formula
`φ` into a single bounding variable at `Fin.last n`, yielding a `Σ⁰ₖ` formula `ψ` such that
`∀ⁿ ψ` is equivalent to `φ` in every model of `basicAxioms ∪ sigma0kInd 0 ∪ sigma0kBound k`. -/
def contractAllN (k : ℕ) {n s : ℕ} (φ : BoundedFormula L2 α β n s) :
    BoundedFormula L2 α β (n + 1) s :=
  (contractExN k φ.pushNot).pushNot

@[simp] theorem parsonsAllLtN_zero {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    parsonsAllLtN 0 t φ = L2.allLtN t φ :=
  (rfl)

theorem parsonsExLtN_def (k : ℕ) {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    parsonsExLtN k t φ = (parsonsAllLtN k t φ.pushNot).pushNot :=
  (rfl)

theorem contractAllN_def (k : ℕ) {n s : ℕ} (φ : BoundedFormula L2 α β n s) :
    contractAllN k φ = (contractExN k φ.pushNot).pushNot :=
  (rfl)

private theorem contractExN_def (k : ℕ) {n s : ℕ} (φ : BoundedFormula L2 α β n s) :
    contractExN k φ = contractExNAux (fun t' χ => parsonsExLtN k t' χ) φ :=
  (rfl)

/-- On a `Σ⁰₀` body, `parsonsExLtN 0` reduces to `∼(L2.allLtN t (∼φ)) = L2.exLtN t φ`. -/
theorem parsonsExLtN_zero_of_isSigma00 {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsSigma00) :
    parsonsExLtN 0 t φ = L2.exLtN t φ := by
  rw [parsonsExLtN_def, parsonsAllLtN_zero, pushNot_of_isSigma00 hφ,
    pushNot_of_isSigma00 (.allLtN t hφ.not), L2.exLtN_def]

/-- `parsonsExLtN 0` is equivalent to `(∃ x < t) φ` in every `L₂`-model without extra axioms. -/
@[simp] theorem realize_parsonsExLtN_zero {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t : L2.Term (α ⊕ Fin n)) (φ : BoundedFormula L2 α β (n + 1) s) :
    (parsonsExLtN 0 t φ).Realize M v xs V Xs ↔
      ∃ x : N, L2.lt x (t.realize (Sum.elim v xs)) ∧ φ.Realize M v (Fin.snoc xs x) V Xs := by
  simp [parsonsExLtN_def]

private theorem parsonsAllLtN_succ (k : ℕ) {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    parsonsAllLtN (k + 1) t φ =
      ∃ⁿ (allLtNPi0 k (t.liftAt 1 n)
        (parsonsExLtN k (&(Fin.last n).castSucc) (insertBeforeLastTwo (contractExN k φ)))) :=
  rfl

/-- `parsonsAllLtN k t φ` is `Σ⁰ₖ` whenever `φ` is `Σ⁰ₖ`. -/
theorem IsArithLevel.parsonsAllLtN :
    ∀ {k n s : ℕ} (t : L2.Term (α ⊕ Fin n)) {φ : BoundedFormula L2 α β (n + 1) s},
      φ.IsSigma0 k → (BoundedFormula.parsonsAllLtN k t φ).IsSigma0 k
  | 0, _, _, t, _, hφ => .sigma00 (.allLtN t (isArithLevel_zero_iff.mp hφ))
  | k + 1, _, _, t, _, hφ => by
    have hex : ∀ {m s' : ℕ} (t' : L2.Term (α ⊕ Fin m)) {χ : BoundedFormula L2 α β (m + 1) s'},
        χ.IsPi0 k → (parsonsExLtN k t' χ).IsPi0 k := fun t' _ hχ => by
      have h := IsArithLevel.parsonsAllLtN t' (by simpa using hχ.pushNot)
      simpa [parsonsExLtN_def] using h.pushNot
    rw [parsonsAllLtN_succ]
    have hψ : (contractExN k _).IsPi0 k :=
      isPi0_contractExNAux _ (fun t' _ h => hex t' h) hφ
    exact .exN (.lift (by simpa using (hex _ hψ.insertBeforeLastTwo).allLtNPi0 _))

/-- `parsonsExLtN k t φ` is `Π⁰ₖ` whenever `φ` is `Π⁰ₖ`. -/
theorem IsArithLevel.parsonsExLtN {k n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsPi0 k) :
    (BoundedFormula.parsonsExLtN k t φ).IsPi0 k := by
  have h := IsArithLevel.parsonsAllLtN t (by simpa using hφ.pushNot)
  simpa [parsonsExLtN_def] using h.pushNot

/-- `contractExN k φ` is `Π⁰ₖ` whenever `φ` is `Σ⁰ₖ₊₁`. -/
theorem IsArithLevel.contractExN {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (hφ : φ.IsSigma0 (k + 1)) : (BoundedFormula.contractExN k φ).IsPi0 k :=
  isPi0_contractExNAux _ (fun t' _ h => h.parsonsExLtN t') hφ

/-- `contractAllN k φ` is `Σ⁰ₖ` whenever `φ` is `Π⁰ₖ₊₁`. -/
theorem IsArithLevel.contractAllN {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (hφ : φ.IsPi0 (k + 1)) : (BoundedFormula.contractAllN k φ).IsSigma0 k := by
  have h := IsArithLevel.contractExN (by simpa using hφ.pushNot)
  simpa [contractAllN_def] using h.pushNot

end ParsonsSyntax

section ParsonsSemantics

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

private abbrev ParsAllProp (M : SecondOrder.Model N) (k : ℕ) : Prop :=
  ∀ {n s : ℕ} (t : L2.Term (Empty ⊕ Fin n)) (φ : BareFormula L2 (n + 1) s),
    φ.IsSigma0 k → ∀ (xs : Fin n → N) (Xs : Fin s → CodedSet M),
      BareFormula.Realize (parsonsAllLtN k t φ) M xs Xs ↔
        ∀ x : N, L2.lt x (t.realize (Sum.elim Empty.elim xs)) →
          BareFormula.Realize φ M (Fin.snoc xs x) Xs

private abbrev ParsExProp (M : SecondOrder.Model N) (k : ℕ) : Prop :=
  ∀ {n s : ℕ} (t : L2.Term (Empty ⊕ Fin n)) (φ : BareFormula L2 (n + 1) s),
    φ.IsPi0 k → ∀ (xs : Fin n → N) (Xs : Fin s → CodedSet M),
      BareFormula.Realize (parsonsExLtN k t φ) M xs Xs ↔
        ∃ x : N, L2.lt x (t.realize (Sum.elim Empty.elim xs)) ∧
          BareFormula.Realize φ M (Fin.snoc xs x) Xs

private theorem parsExProp_of_parsAllProp {k : ℕ} (hAll : ParsAllProp M k) :
    ParsExProp M k := by
  intro n s t φ hφ xs Xs
  have h := hAll t φ.pushNot (by simpa using hφ.pushNot) xs Xs
  simpa [parsonsExLtN_def, BareFormula.Realize] using not_congr h

private theorem realize_exN_contractExN_of_parsExProp (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) {k : ℕ} (hEx : ParsExProp M k) {n s : ℕ}
    (φ : BareFormula L2 n s) (hφ : φ.IsSigma0 (k + 1)) (xs : Fin n → N)
    (Xs : Fin s → CodedSet M) :
    BareFormula.Realize (∃ⁿ (contractExN k φ)) M xs Xs ↔ BareFormula.Realize φ M xs Xs := by
  induction φ using exNInduction with
  | sigma00 hsig =>
    have : Nonempty N := ⟨L2.zero⟩
    rw [contractExN_def, contractExNAux_of_isSigma00 _ hsig]
    simp [BareFormula.Realize]
  | @exN m φ₁ hsig ih =>
    have hφ₁ : φ₁.IsSigma0 (k + 1) := isArithLevel_of_exN hφ
    have hψ₁ : (contractExN k φ₁).IsPi0 k := hφ₁.contractExN
    have hbody (u : N) :
        BareFormula.Realize
          (parsonsExLtN k (&(Fin.last m) + 1)
            (parsonsExLtN k (&(Fin.last m).castSucc + 1)
              (insertBeforeLastTwo (contractExN k φ₁)))) M (Fin.snoc xs u) Xs ↔
        ∃ y, L2.lt y (L2.add u L2.one) ∧ ∃ v, L2.lt v (L2.add u L2.one) ∧
          BareFormula.Realize (contractExN k φ₁) M (Fin.snoc (Fin.snoc xs y) v) Xs := by
      refine (hEx _ _ (hψ₁.insertBeforeLastTwo.parsonsExLtN _) _ _).trans ?_
      refine exists_congr fun y => ?_
      simp only [L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_last]
      exact and_congr_right fun _ => (hEx _ _ hψ₁.insertBeforeLastTwo _ _).trans <| by
        simp [BareFormula.Realize, realize_insertBeforeLastTwo, Fin.snoc_castSucc]
    rw [contractExN_def, contractExNAux_exN_of_not_isSigma00 _ hsig]
    simp only [BareFormula.Realize, realize_exN, ← contractExN_def]
    refine (exists_congr hbody).trans ?_
    refine Iff.trans ?_ (exists_congr fun y => ih hφ₁ (Fin.snoc xs y))
    simp only [BareFormula.Realize, realize_exN]
    constructor
    · rintro ⟨_, y, _, v, _, h⟩; exact ⟨y, v, h⟩
    · rintro ⟨y, v, h⟩
      refine ⟨L2.add y v, y, (L2.lt_add_one_iff hB).mpr (L2.le_add_right hB hI y v),
        v, (L2.lt_add_one_iff hB).mpr (L2.le_add_left hB hI y v), h⟩
  | other _ hne =>
    have : Nonempty N := ⟨L2.zero⟩
    rw [contractExN_def, contractExNAux_of_ne_exN _ hne]
    simp [BareFormula.Realize]

private theorem models_sigma0kBound_succ_of_pi0kBound_and_parsExProp (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 0) {k : ℕ} (hPi : M ⊨ pi0kBound k) (hEx : ParsExProp M k) :
    M ⊨ sigma0kBound (k + 1) := by
  refine models_sigma0kBound_iff.mpr fun n s φ hφ => ?_
  let ψ : BareFormula L2 (n + 3) s := contractExN k φ
  have hψ : ψ.IsPi0 k := hφ.contractExN
  let θ : BareFormula L2 (n + 2) s :=
    parsonsExLtN k (&(Fin.last (n + 1)) + 1)
      (parsonsExLtN k (&(Fin.last (n + 1)).castSucc + 1) (insertBeforeLastTwo ψ))
  have hθ : θ.IsPi0 k := (hψ.insertBeforeLastTwo.parsonsExLtN _).parsonsExLtN _
  refine (M.satisfies_boundInstance φ).mpr fun ρ σ z hz => ?_
  have hθ_rel (x v : N) : BareFormula.Realize θ M (Fin.snoc (Fin.snoc ρ x) v) σ ↔
      ∃ y, L2.lt y (L2.add v L2.one) ∧ ∃ u, L2.lt u (L2.add v L2.one) ∧
        BareFormula.Realize ψ M (Fin.snoc (Fin.snoc (Fin.snoc ρ x) y) u) σ := by
    rw [hEx _ _ (hψ.insertBeforeLastTwo.parsonsExLtN _)]
    refine exists_congr fun y => ?_
    simp only [L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
      Function.comp_apply, Sum.elim_inr, Fin.snoc_last]
    refine and_congr_right fun _ => ?_
    rw [hEx _ _ hψ.insertBeforeLastTwo]
    simp [realize_insertBeforeLastTwo, Fin.snoc_castSucc]
  have hz' : ∀ x, L2.lt x z → ∃ v, BareFormula.Realize θ M (Fin.snoc (Fin.snoc ρ x) v) σ := by
    intro x hx
    obtain ⟨y, hy⟩ := hz x hx
    obtain ⟨u, hu⟩ := realize_exN.mp <|
      (realize_exN_contractExN_of_parsExProp hB hI hEx φ hφ _ σ).mpr hy
    refine ⟨L2.add y u, (hθ_rel x _).mpr ⟨y, (L2.lt_add_one_iff hB).mpr (L2.le_add_right hB hI y u),
      u, (L2.lt_add_one_iff hB).mpr (L2.le_add_left hB hI y u), hu⟩⟩
  obtain ⟨w, hw⟩ := exists_bound_of_models_pi0kBound hPi θ hθ ρ σ (fun _ _ => Iff.rfl) z hz'
  refine ⟨w, fun x hx => ?_⟩
  obtain ⟨v, hv, hθv⟩ := hw x hx
  obtain ⟨y, hy, u, -, hψu⟩ := (hθ_rel x v).mp hθv
  exact ⟨y, L2.lt_of_lt_of_le hB hI hy ((L2.add_one_le_iff hB hI).mpr hv),
    (realize_exN_contractExN_of_parsExProp hB hI hEx φ hφ _ σ).mp (realize_exN.mpr ⟨u, hψu⟩)⟩

private theorem parsAllProp_succ_of_prev (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k : ℕ} (hBnd : M ⊨ sigma0kBound (k + 1)) (hEx : ParsExProp M k) :
    ParsAllProp M (k + 1) := by
  intro n s t φ hφ xs Xs
  let ψ : BareFormula L2 (n + 2) s := contractExN k φ
  have hψ : ψ.IsPi0 k := hφ.contractExN
  have hψS : ψ.IsSigma0 (k + 1) := .lift (by simpa using hψ)
  rw [parsonsAllLtN_succ]
  simp only [realize_exN, realize_allLtNPi0,
    FirstOrder.Language.Term.realize_liftAt_one_snoc]
  have hstep (w : N) :
      (∀ x, L2.lt x (t.realize (Sum.elim Empty.elim xs)) →
        (parsonsExLtN k (&(Fin.last n).castSucc) (insertBeforeLastTwo ψ)).Realize M
          Empty.elim (Fin.snoc (Fin.snoc xs w) x) Empty.elim Xs) ↔
      (∀ x, L2.lt x (t.realize (Sum.elim Empty.elim xs)) →
        ∃ y, L2.lt y w ∧ BareFormula.Realize ψ M (Fin.snoc (Fin.snoc xs x) y) Xs) := by
    refine forall₂_congr fun x _ => ?_
    exact (hEx _ _ hψ.insertBeforeLastTwo _ _).trans <| by
      simp [BareFormula.Realize, realize_insertBeforeLastTwo, Fin.snoc_castSucc]
  refine (exists_congr hstep).trans ?_
  constructor
  · rintro ⟨w, hw⟩ x hx
    obtain ⟨y, -, hy⟩ := hw x hx
    exact (realize_exN_contractExN_of_parsExProp hB hI hEx φ hφ _ Xs).mp (realize_exN.mpr ⟨y, hy⟩)
  · intro h
    refine exists_bound_of_models_sigma0kBound hBnd ψ hψS xs Xs (fun _ _ => Iff.rfl) _ ?_
    intro x hx
    exact realize_exN.mp ((realize_exN_contractExN_of_parsExProp hB hI hEx φ hφ _ Xs).mpr (h x hx))

/-- Simultaneous induction establishing Parsons's theorem and `BΠ⁰ₖ → BΣ⁰ₖ₊₁` over
`basicAxioms ∪ sigma0kInd 0`. -/
private theorem parsons_and_bound_equiv (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) :
    ∀ k : ℕ, (M ⊨ sigma0kBound k → ParsAllProp M k) ∧
      (M ⊨ pi0kBound k → M ⊨ sigma0kBound (k + 1))
  | 0 =>
    let hAll0 : ParsAllProp M 0 := fun _ _ _ _ _ => by simp [BareFormula.Realize]
    ⟨fun _ => hAll0, fun hPi =>
      models_sigma0kBound_succ_of_pi0kBound_and_parsExProp hB hI hPi
        (parsExProp_of_parsAllProp hAll0)⟩
  | k + 1 => by
    obtain ⟨ihP, ihB⟩ := parsons_and_bound_equiv hB hI k
    have hAll : M ⊨ sigma0kBound (k + 1) → ParsAllProp M (k + 1) := fun hBnd =>
      parsAllProp_succ_of_prev hB hI hBnd
        (parsExProp_of_parsAllProp (ihP (hBnd.mono (sigma0kBound_mono (Nat.le_succ k)))))
    refine ⟨hAll, fun hPi => ?_⟩
    have hBnd1 : M ⊨ sigma0kBound (k + 1) :=
      ihB (hPi.mono (pi0kBound_mono (Nat.le_succ k)))
    exact models_sigma0kBound_succ_of_pi0kBound_and_parsExProp hB hI hPi
      (parsExProp_of_parsAllProp (hAll hBnd1))

/-- **Parsons's theorem** for bounded universal quantifiers: in any model of `basicAxioms`,
`sigma0kInd 0`, and `sigma0kBound k`, the `Σ⁰ₖ` formula `parsonsAllLtN k t φ` is equivalent to
`(∀ x < t) φ` for every bare `Σ⁰ₖ` formula `φ` [DM, Thm. 6.1.2]. -/
theorem realize_parsonsAllLtN (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k : ℕ} (hBnd : M ⊨ sigma0kBound k) {n s : ℕ} (t : L2.Term (Empty ⊕ Fin n))
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 k)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) :
    BareFormula.Realize (parsonsAllLtN k t φ) M xs Xs ↔
      ∀ x : N, L2.lt x (t.realize (Sum.elim Empty.elim xs)) →
        BareFormula.Realize φ M (Fin.snoc xs x) Xs :=
  (parsons_and_bound_equiv hB hI k).1 hBnd t φ hφ xs Xs

/-- **Parsons's theorem** for bounded existential quantifiers: in any model of `basicAxioms`,
`sigma0kInd 0`, and `sigma0kBound k`, the `Π⁰ₖ` formula `parsonsExLtN k t φ` is equivalent to
`(∃ x < t) φ` for every bare `Π⁰ₖ` formula `φ` [DM, Thm. 6.1.2]. -/
theorem realize_parsonsExLtN (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k : ℕ} (hBnd : M ⊨ sigma0kBound k) {n s : ℕ} (t : L2.Term (Empty ⊕ Fin n))
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsPi0 k)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) :
    BareFormula.Realize (parsonsExLtN k t φ) M xs Xs ↔
      ∃ x : N, L2.lt x (t.realize (Sum.elim Empty.elim xs)) ∧
        BareFormula.Realize φ M (Fin.snoc xs x) Xs :=
  parsExProp_of_parsAllProp ((parsons_and_bound_equiv hB hI k).1 hBnd) t φ hφ xs Xs

/-- Semantic equivalence of `parsonsAllLtN k t φ` and `L2.allLtN t φ` in models of
`basicAxioms ∪ sigma0kInd 0 ∪ sigma0kBound k`. -/
theorem realize_parsonsAllLtN_iff_allLtN (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k : ℕ} (hBnd : M ⊨ sigma0kBound k) {n s : ℕ} (t : L2.Term (Empty ⊕ Fin n))
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 k)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) :
    BareFormula.Realize (parsonsAllLtN k t φ) M xs Xs ↔
      BareFormula.Realize (L2.allLtN t φ) M xs Xs := by
  rw [realize_parsonsAllLtN hB hI hBnd t φ hφ]
  exact (L2.realize_allLtN t φ).symm

/-- Semantic equivalence of `parsonsExLtN k t φ` and `L2.exLtN t φ` in models of
`basicAxioms ∪ sigma0kInd 0 ∪ sigma0kBound k`. -/
theorem realize_parsonsExLtN_iff_exLtN (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k : ℕ} (hBnd : M ⊨ sigma0kBound k) {n s : ℕ} (t : L2.Term (Empty ⊕ Fin n))
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsPi0 k)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) :
    BareFormula.Realize (parsonsExLtN k t φ) M xs Xs ↔
      BareFormula.Realize (L2.exLtN t φ) M xs Xs := by
  rw [realize_parsonsExLtN hB hI hBnd t φ hφ]
  exact (L2.realize_exLtN t φ).symm

/-- Leading `∃ⁿ`-block contraction for `Σ⁰₁` formulas requires only `basicAxioms` and
`sigma0kInd 0` (no bounding scheme). -/
theorem realize_exN_contractExN_zero (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} (φ : BareFormula L2 n s) (hφ : φ.IsSigma0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) :
    BareFormula.Realize (∃ⁿ (contractExN 0 φ)) M xs Xs ↔ BareFormula.Realize φ M xs Xs :=
  realize_exN_contractExN_of_parsExProp hB hI
    (fun t ψ _ _ _ => realize_parsonsExLtN_zero (M := M) t ψ) φ hφ xs Xs

/-- Leading `∀ⁿ`-block contraction for `Π⁰₁` formulas requires only `basicAxioms` and
`sigma0kInd 0` (no bounding scheme). -/
theorem realize_allN_contractAllN_zero (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} (φ : BareFormula L2 n s) (hφ : φ.IsPi0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) :
    BareFormula.Realize (∀ⁿ (contractAllN 0 φ)) M xs Xs ↔ BareFormula.Realize φ M xs Xs := by
  have h := realize_exN_contractExN_zero hB hI φ.pushNot (by simpa using hφ.pushNot) xs Xs
  simpa [contractAllN_def, BareFormula.Realize] using not_congr h

/-- Leading `∃ⁿ`-block contraction for `Σ⁰ₖ₊₁` formulas in models of `basicAxioms`,
`sigma0kInd 0`, and `sigma0kBound k`. -/
theorem realize_exN_contractExN (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k : ℕ} (hBnd : M ⊨ sigma0kBound k) {n s : ℕ} (φ : BareFormula L2 n s)
    (hφ : φ.IsSigma0 (k + 1)) (xs : Fin n → N) (Xs : Fin s → CodedSet M) :
    BareFormula.Realize (∃ⁿ (contractExN k φ)) M xs Xs ↔ BareFormula.Realize φ M xs Xs :=
  realize_exN_contractExN_of_parsExProp hB hI
    (parsExProp_of_parsAllProp ((parsons_and_bound_equiv hB hI k).1 hBnd)) φ hφ xs Xs

/-- Leading `∀ⁿ`-block contraction for `Π⁰ₖ₊₁` formulas in models of `basicAxioms`,
`sigma0kInd 0`, and `sigma0kBound k`. -/
theorem realize_allN_contractAllN (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k : ℕ} (hBnd : M ⊨ sigma0kBound k) {n s : ℕ} (φ : BareFormula L2 n s)
    (hφ : φ.IsPi0 (k + 1)) (xs : Fin n → N) (Xs : Fin s → CodedSet M) :
    BareFormula.Realize (∀ⁿ (contractAllN k φ)) M xs Xs ↔ BareFormula.Realize φ M xs Xs := by
  have h := realize_exN_contractExN hB hI hBnd φ.pushNot (by simpa using hφ.pushNot) xs Xs
  simpa [contractAllN_def, BareFormula.Realize] using not_congr h

/-- Entailment form of Parsons's theorem for bounded universal quantifiers. -/
theorem entails_parsonsAllLtN_iff {k n s : ℕ} (t : L2.Term (Empty ⊕ Fin n))
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 k) :
    (basicAxioms ∪ sigma0kInd 0 ∪ sigma0kBound k).Entails
      (BoundedFormula.alls (parsonsAllLtN k t φ ⇔ L2.allLtN t φ)) := by
  rw [Theory.entails_def]
  intro N _ M hM
  rw [Theory.model_union_iff, Theory.model_union_iff] at hM
  refine (Sentence.realize_alls _).mpr fun xs Xs => ?_
  simpa [BareFormula.Realize] using
    realize_parsonsAllLtN_iff_allLtN hM.1.1 hM.1.2 hM.2 t φ hφ xs Xs

/-- Entailment form of Parsons's theorem for bounded existential quantifiers. -/
theorem entails_parsonsExLtN_iff {k n s : ℕ} (t : L2.Term (Empty ⊕ Fin n))
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsPi0 k) :
    (basicAxioms ∪ sigma0kInd 0 ∪ sigma0kBound k).Entails
      (BoundedFormula.alls (parsonsExLtN k t φ ⇔ L2.exLtN t φ)) := by
  rw [Theory.entails_def]
  intro N _ M hM
  rw [Theory.model_union_iff, Theory.model_union_iff] at hM
  refine (Sentence.realize_alls _).mpr fun xs Xs => ?_
  simpa [BareFormula.Realize] using
    realize_parsonsExLtN_iff_exLtN hM.1.1 hM.1.2 hM.2 t φ hφ xs Xs

end ParsonsSemantics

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
  (BoundedFormula.parsons_and_bound_equiv hB hI k).2 hPi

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

/-- Induction formula `u ≤ z → ∃ w, ∀ x < u, ∃ y < w, φ(ρ, x, y)` in context `(ρ, z, u)`. -/
private def boundIndFormula (k : ℕ) {n s : ℕ} (φ : BareFormula L2 (n + 2) s) :
    BareFormula L2 (n + 2) s :=
  let ψ : BareFormula L2 (n + 5) s :=
    φ.substBoundN (Fin.snoc (Fin.snoc
      (fun i : Fin n => &(i.castSucc.castSucc.castSucc.castSucc.castSucc))
      (&(Fin.last (n + 3)).castSucc))
      (&(Fin.last (n + 4))))
  BoundedFormula.prenexImp true (k + 1)
    (L2.leFormula (&(Fin.last (n + 1))) (&(Fin.last n).castSucc))
    (∃ⁿ (BoundedFormula.allLtNPi0 k (&(Fin.last (n + 1)).castSucc)
      (BoundedFormula.parsonsExLtN k (&(Fin.last (n + 2)).castSucc) ψ)))

private theorem isSigma0_boundIndFormula {k n s : ℕ} {φ : BareFormula L2 (n + 2) s}
    (hφ : φ.IsPi0 k) : (boundIndFormula k φ).IsSigma0 (k + 1) :=
  (BoundedFormula.IsArithLevel.of_isSigma00 (by simp)).prenexImp
    (.exN (.lift (by simpa using ((hφ.substBoundN _).parsonsExLtN _).allLtNPi0 _)))

/-- Helper: given `parsonsExLtN k` realization, `Σ⁰ₖ₊₁` induction implies `BΠ⁰ₖ`. -/
private theorem models_pi0kBound_of_models_sigma0kInd_and_parsEx (hB : M ⊨ basicAxioms)
    {k : ℕ} (hInd : M ⊨ sigma0kInd (k + 1))
    (hEx : ∀ {n s : ℕ} (t : L2.Term (Empty ⊕ Fin n)) (φ : BareFormula L2 (n + 1) s),
      φ.IsPi0 k → ∀ (xs : Fin n → N) (Xs : Fin s → CodedSet M),
        BareFormula.Realize (BoundedFormula.parsonsExLtN k t φ) M xs Xs ↔
          ∃ x : N, L2.lt x (t.realize (Sum.elim Empty.elim xs)) ∧
            BareFormula.Realize φ M (Fin.snoc xs x) Xs) :
    M ⊨ pi0kBound k := by
  have hI0 : M ⊨ sigma0kInd 0 := hInd.mono (sigma0kInd_mono (Nat.zero_le _))
  refine models_pi0kBound_iff.mpr fun n s φ hφ => (M.satisfies_boundInstance φ).mpr ?_
  intro ρ σ z hz
  have hrel (u : N) : (boundIndFormula k φ).Realize M (Fin.snoc (Fin.snoc ρ z) u) σ ↔
      (L2.le u z → ∃ w : N, ∀ x : N, L2.lt x u → ∃ y : N, L2.lt y w ∧
        φ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ) := by
    simp only [boundIndFormula, BareFormula.Realize, BoundedFormula.realize_prenexImp,
      L2.realize_leFormula, BoundedFormula.realize_exN, BoundedFormula.realize_allLtNPi0,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
      Fin.snoc_last, Fin.snoc_castSucc]
    refine imp_congr_right fun _ => exists_congr fun w => forall₂_congr fun x _ => ?_
    exact (hEx _ _ (hφ.substBoundN _) _ _).trans <| by
      simp [BareFormula.Realize, BoundedFormula.realize_substBoundN_snoc_snoc,
        -BoundedFormula.realize_substBoundN, Fin.snoc_castSucc]
  refine induction_of_models_sigma0kInd hInd (boundIndFormula k φ) (isSigma0_boundIndFormula hφ)
    (Fin.snoc ρ z) σ hrel
    (fun _ => ⟨L2.zero, fun x hx => absurd hx (L2.not_lt_zero hB x)⟩) (fun u ih hu1 => ?_) z
    (L2.le_refl z)
  have huz : L2.lt u z := L2.lt_of_le_of_lt hB hI0 (L2.le_refl u)
    ((L2.add_one_le_iff hB hI0).mp hu1)
  obtain ⟨w₁, hw₁⟩ := ih (L2.le_of_lt huz)
  obtain ⟨y₀, hy₀⟩ := hz u huz
  refine ⟨L2.add w₁ (L2.add y₀ L2.one), fun x hx => ?_⟩
  rcases (L2.le_def x u).mp ((L2.lt_add_one_iff hB).mp hx) with hxu | rfl
  · obtain ⟨y, hy, hφy⟩ := hw₁ x hxu
    exact ⟨y, L2.lt_of_lt_of_le hB hI0 hy (L2.le_add_right hB hI0 _ _), hφy⟩
  · exact ⟨y₀, L2.lt_of_lt_of_le hB hI0 (L2.lt_add_one hB y₀) (L2.le_add_left hB hI0 _ _), hy₀⟩

/-- `Σ⁰ₖ₊₁` induction implies `Σ⁰ₖ₊₁` bounding over `basicAxioms`, for every `k : ℕ`. -/
theorem models_sigma0kBound_succ_of_models_sigma0kInd (hB : M ⊨ basicAxioms) :
    ∀ k : ℕ, M ⊨ sigma0kInd (k + 1) → M ⊨ sigma0kBound (k + 1)
  | 0, hInd => by
    have hI0 : M ⊨ sigma0kInd 0 := hInd.mono (sigma0kInd_mono (Nat.zero_le _))
    have hPi0 : M ⊨ pi0kBound 0 :=
      models_pi0kBound_of_models_sigma0kInd_and_parsEx hB hInd
        (fun t ψ _ xs Xs => BoundedFormula.realize_parsonsExLtN_zero (M := M) t ψ)
    exact models_sigma0kBound_succ_of_models_pi0kBound hB hI0 hPi0
  | k + 1, hInd => by
    have hI0 : M ⊨ sigma0kInd 0 := hInd.mono (sigma0kInd_mono (Nat.zero_le _))
    have hBk : M ⊨ sigma0kBound (k + 1) :=
      models_sigma0kBound_succ_of_models_sigma0kInd hB k
        (hInd.mono (sigma0kInd_mono (Nat.le_succ (k + 1))))
    have hPi : M ⊨ pi0kBound (k + 1) :=
      models_pi0kBound_of_models_sigma0kInd_and_parsEx hB hInd
        (BoundedFormula.realize_parsonsExLtN hB hI0 hBk)
    exact models_sigma0kBound_succ_of_models_pi0kBound hB hI0 hPi

/-- `Σ⁰ₖ₊₁` induction implies `BΠ⁰ₖ` over `basicAxioms`. -/
theorem models_pi0kBound_of_models_sigma0kInd (hB : M ⊨ basicAxioms) {k : ℕ}
    (hInd : M ⊨ sigma0kInd (k + 1)) : M ⊨ pi0kBound k :=
  models_pi0kBound_of_models_sigma0kBound_succ
    (models_sigma0kBound_succ_of_models_sigma0kInd hB k hInd)

/-- Every model of `RCA₀` satisfies the `Σ⁰₁` bounding scheme `BΣ⁰₁` [S, Ex. II.3.14]. -/
theorem models_sigma0kBound_one_of_models_RCA0 (hM : M ⊨ RCA0) : M ⊨ sigma0kBound 1 :=
  models_sigma0kBound_succ_of_models_sigma0kInd (models_RCA0_iff.mp hM).1 0
    (models_RCA0_iff.mp hM).2.1

/-- `RCA₀` semantically entails `sigma0kBound 1` (`BΣ⁰₁`). -/
theorem entailsTheory_sigma0kBound_one_of_RCA0 : RCA0.EntailsTheory (sigma0kBound 1) := by
  rw [Theory.entailsTheory_def]
  exact fun _ _ _ hM => models_sigma0kBound_one_of_models_RCA0 hM

end EquivalenceAndInduction

end TauCeti.SecondOrderArithmetic

