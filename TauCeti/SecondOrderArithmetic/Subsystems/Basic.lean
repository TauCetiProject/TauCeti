/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Syntax.Hierarchy
public import TauCeti.SecondOrderArithmetic.OmegaModels.Basic

/-!
# Formal subsystems `RCA₀` and `ACA₀` of second-order arithmetic

This file defines the basic axioms of arithmetic, the induction, bounding, comprehension, and
separation schemes over `L₂`, and the formal systems `RCA₀` and `ACA₀`, together with their
semantic characterizations in terms of `TauCeti.SecondOrder.CodedSet`, subsystem implications, and
satisfaction in `ω`-models and `stdModel`.

## Main definitions

* `TauCeti.SecondOrderArithmetic.BasicAxiom` and `TauCeti.SecondOrderArithmetic.basicAxioms`: the
  eight basic axioms of arithmetic.
* `TauCeti.SecondOrderArithmetic.setInd`, `indInstance`, `sigma0kInd`, and `pi0kInd`: the
  second-order induction axiom and the `Σ⁰ₖ` and `Π⁰ₖ` induction schemes.
* `TauCeti.SecondOrderArithmetic.boundInstance` and `sigma0kBound`: the `Σ⁰ₖ` bounding
  (collection) scheme `BΣ⁰ₖ`.
* `TauCeti.SecondOrderArithmetic.caInstance`, `deltaCAInstance`, `delta0kCA`, `delta01CA`,
  `sigma0kCA`, and `arithCA`: comprehension schemes.
* `TauCeti.SecondOrderArithmetic.sepInstance` and `sigma01Sep`: the `Σ⁰₁` separation scheme.
* `TauCeti.SecondOrderArithmetic.RCA0` and `TauCeti.SecondOrderArithmetic.ACA0`: the formal
  systems `RCA₀` and `ACA₀`.

## Main results

* `TauCeti.SecondOrder.Model.satisfies_basicAxioms`, `satisfies_setInd`,
  `satisfies_indInstance`, `satisfies_boundInstance`, `satisfies_caInstance`,
  `satisfies_deltaCAInstance`, and `satisfies_sepInstance`: semantic characterizations in arbitrary
  `L₂`-models.
* `TauCeti.SecondOrder.Model.models_basicAxioms_nat`, `models_sigma0kInd_nat`,
  `models_pi0kInd_nat`, `models_setInd_nat`, and `models_sigma0kBound_nat`: satisfaction of basic
  arithmetic, full induction, and bounding in every `ω`-model.
* `TauCeti.SecondOrderArithmetic.models_sigma0kCA_zero_of_models_RCA0`,
  `models_sigma0kInd_zero_of_models_RCA0`, and `models_setInd_of_models_RCA0`: consequences of
  `RCA₀`.
* `TauCeti.SecondOrderArithmetic.models_RCA0_of_models_ACA0`: every model of `ACA₀` satisfies
  `RCA₀`.
* `TauCeti.SecondOrderArithmetic.stdModel_models_ACA0` and `stdModel_models_RCA0`: the standard
  model `(ℕ, P(ℕ))` satisfies `ACA₀` and `RCA₀`.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.2.4, I.3.2, II.1.3–II.1.5, III.1.2, IV.4.4.
* D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §6.1.1.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic

open FirstOrder.Language TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

section Schemes

/-- The eight basic axioms of second-order arithmetic, indexed for individual addressing. -/
inductive BasicAxiom : Type
  /-- `∀ n, n + 1 ≠ 0`. -/
  | succNeZero : BasicAxiom
  /-- `∀ m n, m + 1 = n + 1 → m = n`. -/
  | succInj : BasicAxiom
  /-- `∀ m, m + 0 = m`. -/
  | addZero : BasicAxiom
  /-- `∀ m n, m + (n + 1) = (m + n) + 1`. -/
  | addSucc : BasicAxiom
  /-- `∀ m, m · 0 = 0`. -/
  | mulZero : BasicAxiom
  /-- `∀ m n, m · (n + 1) = m · n + m`. -/
  | mulSucc : BasicAxiom
  /-- `∀ m, ¬(m < 0)`. -/
  | notLtZero : BasicAxiom
  /-- `∀ m n, m < n + 1 ↔ m < n ∨ m = n`. -/
  | ltSucc : BasicAxiom
  deriving DecidableEq

/-- The closed `L₂`-sentence corresponding to each `BasicAxiom`. -/
def BasicAxiom.sentence : BasicAxiom → SecondOrder.Sentence L2
  | .succNeZero => BoundedFormula.alls (n := 1) (s := 0) (∼((&0 + 1) =' 0))
  | .succInj =>
    BoundedFormula.alls (n := 2) (s := 0) (((&0 + 1) =' (&1 + 1)) ⟹ (&0 =' &1))
  | .addZero => BoundedFormula.alls (n := 1) (s := 0) ((&0 + 0) =' &0)
  | .addSucc =>
    BoundedFormula.alls (n := 2) (s := 0) ((&0 + (&1 + 1)) =' ((&0 + &1) + 1))
  | .mulZero => BoundedFormula.alls (n := 1) (s := 0) ((&0 * 0) =' 0)
  | .mulSucc =>
    BoundedFormula.alls (n := 2) (s := 0) ((&0 * (&1 + 1)) =' ((&0 * &1) + &0))
  | .notLtZero => BoundedFormula.alls (n := 1) (s := 0) (∼(L2.ltFormula (&0) 0))
  | .ltSucc =>
    BoundedFormula.alls (n := 2) (s := 0)
      (L2.ltFormula (&0) (&1 + 1) ⇔ (L2.ltFormula (&0) (&1) ⊔ (&0 =' &1)))

/-- The eight basic axioms of second-order arithmetic. -/
def basicAxioms : SecondOrder.Theory L2 :=
  Set.range BasicAxiom.sentence

theorem basicAxioms_def : basicAxioms = Set.range BasicAxiom.sentence :=
  (rfl)

@[simp] theorem mem_basicAxioms_iff {σ : SecondOrder.Sentence L2} :
    σ ∈ basicAxioms ↔ ∃ a : BasicAxiom, a.sentence = σ :=
  (Iff.rfl)

theorem BasicAxiom.sentence_mem_basicAxioms (a : BasicAxiom) : a.sentence ∈ basicAxioms :=
  ⟨a, rfl⟩

/-- The second-order induction axiom `(0 ∈ X ∧ ∀ n, n ∈ X → n + 1 ∈ X) → ∀ n, n ∈ X`. -/
def setInd : SecondOrder.Sentence L2 :=
  BoundedFormula.alls (n := 0) (s := 1) <|
    (.bdMem (0 : L2.Term (Empty ⊕ Fin 0)) 0 ⊓
      ∀ⁿ (.bdMem (&0) 0 ⟹ .bdMem (&0 + 1) 0)) ⟹
    ∀ⁿ (.bdMem (&0) 0)

theorem setInd_def :
    setInd = BoundedFormula.alls (n := 0) (s := 1)
      ((.bdMem (0 : L2.Term (Empty ⊕ Fin 0)) 0 ⊓
        ∀ⁿ (.bdMem (&0) 0 ⟹ .bdMem (&0 + 1) 0)) ⟹
      ∀ⁿ (.bdMem (&0) 0)) :=
  (rfl)

/-- Induction instance for a bare formula `φ` with induction variable at `Fin.last n` and
universally closed parameters. -/
def indInstance {n s : ℕ} (φ : BareFormula L2 (n + 1) s) : SecondOrder.Sentence L2 :=
  BoundedFormula.alls <|
    (φ.substLast 0 ⊓ ∀ⁿ (φ ⟹ φ.substLastShift (&(Fin.last n) + 1))) ⟹ ∀ⁿ φ

theorem indInstance_def {n s : ℕ} (φ : BareFormula L2 (n + 1) s) :
    indInstance φ = BoundedFormula.alls
      ((φ.substLast 0 ⊓ ∀ⁿ (φ ⟹ φ.substLastShift (&(Fin.last n) + 1))) ⟹ ∀ⁿ φ) :=
  (rfl)

/-- The `Σ⁰ₖ` induction scheme. -/
def sigma0kInd (k : ℕ) : SecondOrder.Theory L2 :=
  { σ | ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsSigma0 k ∧ σ = indInstance φ }

@[simp] theorem mem_sigma0kInd_iff {k : ℕ} {σ : SecondOrder.Sentence L2} :
    σ ∈ sigma0kInd k ↔
      ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsSigma0 k ∧ σ = indInstance φ :=
  (Iff.rfl)

/-- Monotonicity of `sigma0kInd` in the quantifier level. -/
theorem sigma0kInd_subset {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : sigma0kInd k₁ ⊆ sigma0kInd k₂ :=
  fun _ ⟨n, s, φ, hφ, hσ⟩ => ⟨n, s, φ, hφ.of_le hk, hσ⟩

/-- The `Π⁰ₖ` induction scheme. -/
def pi0kInd (k : ℕ) : SecondOrder.Theory L2 :=
  { σ | ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsPi0 k ∧ σ = indInstance φ }

@[simp] theorem mem_pi0kInd_iff {k : ℕ} {σ : SecondOrder.Sentence L2} :
    σ ∈ pi0kInd k ↔
      ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsPi0 k ∧ σ = indInstance φ :=
  (Iff.rfl)

/-- Monotonicity of `pi0kInd` in the quantifier level. -/
theorem pi0kInd_subset {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : pi0kInd k₁ ⊆ pi0kInd k₂ :=
  fun _ ⟨n, s, φ, hφ, hσ⟩ => ⟨n, s, φ, hφ.of_le hk, hσ⟩

/-- Bounding (collection) instance
`(∀ z) [(∀ x < z)(∃ y) φ(x, y) → (∃ w)(∀ x < z)(∃ y < w) φ(x, y)]` for `φ(params, x, y)` where
`(Fin.last n).castSucc` is `x` and `Fin.last (n + 1)` is `y`. -/
def boundInstance {n s : ℕ} (φ : BareFormula L2 (n + 2) s) : SecondOrder.Sentence L2 :=
  let φAnt : BareFormula L2 (n + 3) s :=
    φ.substBoundN (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc))
      (&(Fin.last (n + 1)).castSucc)) (&(Fin.last (n + 2))))
  let φCons : BareFormula L2 (n + 4) s :=
    φ.substBoundN (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc.castSucc))
      (&(Fin.last (n + 2)).castSucc)) (&(Fin.last (n + 3))))
  BoundedFormula.alls <|
    ∀ⁿ (L2.allLtN (&(Fin.last n)) (∃ⁿ φAnt) ⟹
      ∃ⁿ (L2.allLtN (&(Fin.last n).castSucc) (L2.exLtN (&(Fin.last (n + 1)).castSucc) φCons)))

theorem boundInstance_def {n s : ℕ} (φ : BareFormula L2 (n + 2) s) :
    boundInstance φ = BoundedFormula.alls
      (∀ⁿ (L2.allLtN (&(Fin.last n))
          (∃ⁿ (φ.substBoundN (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc))
            (&(Fin.last (n + 1)).castSucc)) (&(Fin.last (n + 2)))))) ⟹
        ∃ⁿ (L2.allLtN (&(Fin.last n).castSucc) (L2.exLtN (&(Fin.last (n + 1)).castSucc)
          (φ.substBoundN (Fin.snoc (Fin.snoc
            (fun i : Fin n => &(i.castSucc.castSucc.castSucc.castSucc))
            (&(Fin.last (n + 2)).castSucc)) (&(Fin.last (n + 3))))))))) :=
  (rfl)

/-- The `Σ⁰ₖ` bounding (collection) scheme `BΣ⁰ₖ`. -/
def sigma0kBound (k : ℕ) : SecondOrder.Theory L2 :=
  { σ | ∃ (n s : ℕ) (φ : BareFormula L2 (n + 2) s), φ.IsSigma0 k ∧ σ = boundInstance φ }

@[simp] theorem mem_sigma0kBound_iff {k : ℕ} {σ : SecondOrder.Sentence L2} :
    σ ∈ sigma0kBound k ↔
      ∃ (n s : ℕ) (φ : BareFormula L2 (n + 2) s), φ.IsSigma0 k ∧ σ = boundInstance φ :=
  (Iff.rfl)

/-- Monotonicity of `sigma0kBound` in the quantifier level. -/
theorem sigma0kBound_subset {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : sigma0kBound k₁ ⊆ sigma0kBound k₂ :=
  fun _ ⟨n, s, φ, hφ, hσ⟩ => ⟨n, s, φ, hφ.of_le hk, hσ⟩

/-- Comprehension instance `∃ X ∀ n, n ∈ X ↔ φ(n)` for `φ` not mentioning `X` (with universally
closed number and set parameters). -/
def caInstance {n s : ℕ} (φ : BareFormula L2 (n + 1) s) : SecondOrder.Sentence L2 :=
  BoundedFormula.alls
    (∃ˢ (∀ⁿ (.bdMem (&(Fin.last n)) (Fin.last s) ⇔ φ.liftS)))

theorem caInstance_def {n s : ℕ} (φ : BareFormula L2 (n + 1) s) :
    caInstance φ =
      BoundedFormula.alls (∃ˢ (∀ⁿ (.bdMem (&(Fin.last n)) (Fin.last s) ⇔ φ.liftS))) :=
  (rfl)

/-- `Δ⁰ₖ` comprehension instance `(∀ n, φ(n) ↔ ψ(n)) → ∃ X ∀ n, n ∈ X ↔ φ(n)` with universally
closed number and set parameters. -/
def deltaCAInstance {n s : ℕ} (φ ψ : BareFormula L2 (n + 1) s) : SecondOrder.Sentence L2 :=
  BoundedFormula.alls <|
    (∀ⁿ (φ ⇔ ψ)) ⟹ (∃ˢ (∀ⁿ (.bdMem (&(Fin.last n)) (Fin.last s) ⇔ φ.liftS)))

theorem deltaCAInstance_def {n s : ℕ} (φ ψ : BareFormula L2 (n + 1) s) :
    deltaCAInstance φ ψ = BoundedFormula.alls
      ((∀ⁿ (φ ⇔ ψ)) ⟹ (∃ˢ (∀ⁿ (.bdMem (&(Fin.last n)) (Fin.last s) ⇔ φ.liftS)))) :=
  (rfl)

/-- The `Δ⁰ₖ` comprehension scheme. -/
def delta0kCA (k : ℕ) : SecondOrder.Theory L2 :=
  { σ | ∃ (n s : ℕ) (φ ψ : BareFormula L2 (n + 1) s),
      φ.IsSigma0 k ∧ ψ.IsPi0 k ∧ σ = deltaCAInstance φ ψ }

@[simp] theorem mem_delta0kCA_iff {k : ℕ} {σ : SecondOrder.Sentence L2} :
    σ ∈ delta0kCA k ↔
      ∃ (n s : ℕ) (φ ψ : BareFormula L2 (n + 1) s),
        φ.IsSigma0 k ∧ ψ.IsPi0 k ∧ σ = deltaCAInstance φ ψ :=
  (Iff.rfl)

/-- Monotonicity of `delta0kCA` in the quantifier level. -/
theorem delta0kCA_subset {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : delta0kCA k₁ ⊆ delta0kCA k₂ :=
  fun _ ⟨n, s, φ, ψ, hφ, hψ, hσ⟩ => ⟨n, s, φ, ψ, hφ.of_le hk, hψ.of_le hk, hσ⟩

/-- The `Δ⁰₁` comprehension scheme. -/
abbrev delta01CA : SecondOrder.Theory L2 :=
  delta0kCA 1

/-- Separation instance `¬(∃ n, φ₀(n) ∧ φ₁(n)) → ∃ X ∀ n, (φ₀(n) → n ∈ X) ∧ (φ₁(n) → n ∉ X)`
with universally closed number and set parameters. -/
def sepInstance {n s : ℕ} (φ₀ φ₁ : BareFormula L2 (n + 1) s) : SecondOrder.Sentence L2 :=
  BoundedFormula.alls <|
    (∼(∃ⁿ (φ₀ ⊓ φ₁))) ⟹
      (∃ˢ (∀ⁿ ((φ₀.liftS ⟹ .bdMem (&(Fin.last n)) (Fin.last s)) ⊓
        (φ₁.liftS ⟹ ∼(.bdMem (&(Fin.last n)) (Fin.last s))))))

theorem sepInstance_def {n s : ℕ} (φ₀ φ₁ : BareFormula L2 (n + 1) s) :
    sepInstance φ₀ φ₁ = BoundedFormula.alls
      ((∼(∃ⁿ (φ₀ ⊓ φ₁))) ⟹
        (∃ˢ (∀ⁿ ((φ₀.liftS ⟹ .bdMem (&(Fin.last n)) (Fin.last s)) ⊓
          (φ₁.liftS ⟹ ∼(.bdMem (&(Fin.last n)) (Fin.last s))))))) :=
  (rfl)

/-- The `Σ⁰₁` separation scheme. -/
def sigma01Sep : SecondOrder.Theory L2 :=
  { σ | ∃ (n s : ℕ) (φ₀ φ₁ : BareFormula L2 (n + 1) s),
      φ₀.IsSigma0 1 ∧ φ₁.IsSigma0 1 ∧ σ = sepInstance φ₀ φ₁ }

@[simp] theorem mem_sigma01Sep_iff {σ : SecondOrder.Sentence L2} :
    σ ∈ sigma01Sep ↔
      ∃ (n s : ℕ) (φ₀ φ₁ : BareFormula L2 (n + 1) s),
        φ₀.IsSigma0 1 ∧ φ₁.IsSigma0 1 ∧ σ = sepInstance φ₀ φ₁ :=
  (Iff.rfl)

/-- The `Σ⁰ₖ` comprehension scheme. -/
def sigma0kCA (k : ℕ) : SecondOrder.Theory L2 :=
  { σ | ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsSigma0 k ∧ σ = caInstance φ }

@[simp] theorem mem_sigma0kCA_iff {k : ℕ} {σ : SecondOrder.Sentence L2} :
    σ ∈ sigma0kCA k ↔
      ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsSigma0 k ∧ σ = caInstance φ :=
  (Iff.rfl)

/-- Monotonicity of `sigma0kCA` in the quantifier level. -/
theorem sigma0kCA_subset {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : sigma0kCA k₁ ⊆ sigma0kCA k₂ :=
  fun _ ⟨n, s, φ, hφ, hσ⟩ => ⟨n, s, φ, hφ.of_le hk, hσ⟩

/-- The arithmetical comprehension scheme. -/
def arithCA : SecondOrder.Theory L2 :=
  { σ | ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsArithmetical ∧ σ = caInstance φ }

@[simp] theorem mem_arithCA_iff {σ : SecondOrder.Sentence L2} :
    σ ∈ arithCA ↔
      ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsArithmetical ∧ σ = caInstance φ :=
  (Iff.rfl)

/-- Every `Σ⁰ₖ` comprehension instance is an arithmetical comprehension instance. -/
theorem sigma0kCA_subset_arithCA (k : ℕ) : sigma0kCA k ⊆ arithCA :=
  fun _ ⟨n, s, φ, hφ, hσ⟩ => ⟨n, s, φ, hφ.isSetQF, hσ⟩

/-- The formal system `RCA₀` (`basicAxioms ∪ sigma0kInd 1 ∪ delta01CA`). -/
def RCA0 : SecondOrder.Theory L2 :=
  basicAxioms ∪ sigma0kInd 1 ∪ delta01CA

theorem RCA0_def : RCA0 = basicAxioms ∪ sigma0kInd 1 ∪ delta01CA :=
  (rfl)

/-- The formal system `ACA₀` (`basicAxioms ∪ {setInd} ∪ arithCA`). -/
def ACA0 : SecondOrder.Theory L2 :=
  basicAxioms ∪ {setInd} ∪ arithCA

theorem ACA0_def : ACA0 = basicAxioms ∪ {setInd} ∪ arithCA :=
  (rfl)

end Schemes

end TauCeti.SecondOrderArithmetic

namespace TauCeti.SecondOrder.Model

open FirstOrder.Language TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

section SemanticCharacterizations

variable {N : Type w} [L2.Structure N]

/-- Semantic characterization of the eight basic axioms of arithmetic in `M`. -/
theorem satisfies_basicAxioms (M : Model N) :
    M ⊨ basicAxioms ↔
      (∀ x : N, L2.add x L2.one ≠ L2.zero) ∧
      (∀ x y : N, L2.add x L2.one = L2.add y L2.one → x = y) ∧
      (∀ x : N, L2.add x L2.zero = x) ∧
      (∀ x y : N, L2.add x (L2.add y L2.one) = L2.add (L2.add x y) L2.one) ∧
      (∀ x : N, L2.mul x L2.zero = L2.zero) ∧
      (∀ x y : N, L2.mul x (L2.add y L2.one) = L2.add (L2.mul x y) x) ∧
      (∀ x : N, ¬ L2.lt x L2.zero) ∧
      (∀ x y : N, L2.lt x (L2.add y L2.one) ↔ L2.lt x y ∨ x = y) := by
  have h1 : ∀ P : N → Prop, (∀ xs : Fin 1 → N, P (xs 0)) ↔ ∀ x : N, P x :=
    fun P => ⟨fun h x => h ![x], fun h xs => h (xs 0)⟩
  have h2 : ∀ P : N → N → Prop, (∀ xs : Fin 2 → N, P (xs 0) (xs 1)) ↔ ∀ x y : N, P x y :=
    fun P => ⟨fun h x y => h ![x, y], fun h xs => h (xs 0) (xs 1)⟩
  constructor
  · intro h
    refine ⟨(h1 _).mp ?_, (h2 _).mp ?_, (h1 _).mp ?_, (h2 _).mp ?_,
      (h1 _).mp ?_, (h2 _).mp ?_, (h1 _).mp ?_, (h2 _).mp ?_⟩
    · simpa [BasicAxiom.sentence] using
        h.realize_of_mem _ (BasicAxiom.sentence_mem_basicAxioms .succNeZero)
    · simpa [BasicAxiom.sentence] using
        h.realize_of_mem _ (BasicAxiom.sentence_mem_basicAxioms .succInj)
    · simpa [BasicAxiom.sentence] using
        h.realize_of_mem _ (BasicAxiom.sentence_mem_basicAxioms .addZero)
    · simpa [BasicAxiom.sentence] using
        h.realize_of_mem _ (BasicAxiom.sentence_mem_basicAxioms .addSucc)
    · simpa [BasicAxiom.sentence] using
        h.realize_of_mem _ (BasicAxiom.sentence_mem_basicAxioms .mulZero)
    · simpa [BasicAxiom.sentence] using
        h.realize_of_mem _ (BasicAxiom.sentence_mem_basicAxioms .mulSucc)
    · simpa [BasicAxiom.sentence] using
        h.realize_of_mem _ (BasicAxiom.sentence_mem_basicAxioms .notLtZero)
    · simpa [BasicAxiom.sentence] using
        h.realize_of_mem _ (BasicAxiom.sentence_mem_basicAxioms .ltSucc)
  · rintro ⟨hsn, hsi, haz, has, hmz, hms, hnl, hls⟩
    refine ⟨fun _ ⟨a, ha⟩ => ?_⟩
    subst ha
    cases a
    · simpa [BasicAxiom.sentence] using (h1 _).mpr hsn
    · simpa [BasicAxiom.sentence] using (h2 _).mpr hsi
    · simpa [BasicAxiom.sentence] using (h1 _).mpr haz
    · simpa [BasicAxiom.sentence] using (h2 _).mpr has
    · simpa [BasicAxiom.sentence] using (h1 _).mpr hmz
    · simpa [BasicAxiom.sentence] using (h2 _).mpr hms
    · simpa [BasicAxiom.sentence] using (h1 _).mpr hnl
    · simpa [BasicAxiom.sentence] using (h2 _).mpr hls

/-- Semantic characterization of the second-order induction axiom `setInd` in `M`. -/
theorem satisfies_setInd (M : Model N) :
    M ⊨ setInd ↔
      ∀ X : CodedSet M,
        (L2.zero ∈ X ∧ ∀ x : N, x ∈ X → L2.add x L2.one ∈ X) → ∀ x : N, x ∈ X := by
  have h1 : ∀ P : CodedSet M → Prop,
      (∀ Xs : Fin 1 → CodedSet M, P (Xs 0)) ↔ ∀ X : CodedSet M, P X :=
    fun P => ⟨fun h X => h ![X], fun h Xs => h (Xs 0)⟩
  simp only [setInd_def, Sentence.realize_alls, BareFormula.Realize,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_bdMem,
    BoundedFormula.realize_allN, L2.realize_zero, L2.realize_add, L2.realize_one,
    Fin.snoc_zero, Fin.forall_fin_zero_pi]
  exact h1 fun X =>
    (L2.zero ∈ X ∧ ∀ x : N, x ∈ X → L2.add x L2.one ∈ X) → ∀ x : N, x ∈ X

/-- Semantic characterization of an induction instance `indInstance φ` in `M`. -/
theorem satisfies_indInstance (M : Model N) {n s : ℕ} (φ : BareFormula L2 (n + 1) s) :
    M ⊨ indInstance φ ↔
      ∀ (ρ : Fin n → N) (σ : Fin s → CodedSet M),
        (φ.Realize M (Fin.snoc ρ L2.zero) σ ∧
          ∀ x : N, φ.Realize M (Fin.snoc ρ x) σ →
            φ.Realize M (Fin.snoc ρ (L2.add x L2.one)) σ) →
        ∀ x : N, φ.Realize M (Fin.snoc ρ x) σ := by
  simp only [indInstance_def, Sentence.realize_alls, BareFormula.Realize,
    BoundedFormula.realize_imp, BoundedFormula.realize_inf, BoundedFormula.realize_substLast,
    BoundedFormula.realize_allN, BoundedFormula.realize_substLastShift, L2.realize_zero,
    L2.realize_add, L2.realize_one, Function.comp_apply, Term.realize_var, Sum.elim_inr,
    Fin.snoc_last]
  have hcast : ∀ (ρ : Fin n → N) (x : N),
      (fun i : Fin n => Fin.snoc (α := fun _ => N) ρ x i.castSucc) = ρ :=
    fun ρ x => funext fun i => by simp
  simp only [hcast]

private theorem realize_boundSubst {n : ℕ} {ρ : Fin n → N} (z x y : N) :
    (fun i : Fin (n + 2) =>
      Term.realize (L := L2) (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc ρ z) x) y))
        ((Fin.snoc (Fin.snoc (fun j : Fin n => Term.var (Sum.inr j.castSucc.castSucc.castSucc))
          (Term.var (Sum.inr (Fin.last (n + 1)).castSucc)))
          (Term.var (Sum.inr (Fin.last (n + 2)))) :
          Fin (n + 2) → L2.Term (Empty ⊕ Fin (n + 3))) i)) =
      Fin.snoc (Fin.snoc ρ x) y := by
  funext i
  refine Fin.lastCases ?_ (Fin.lastCases ?_ ?_) i
  · simp
  · simp
  · intro k; simp

private theorem realize_boundSubst_shift {n : ℕ} {ρ : Fin n → N} (z w x y : N) :
    (fun i : Fin (n + 2) =>
      Term.realize (L := L2)
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc ρ z) w) x) y))
        ((Fin.snoc (Fin.snoc
          (fun j : Fin n => Term.var (Sum.inr j.castSucc.castSucc.castSucc.castSucc))
          (Term.var (Sum.inr (Fin.last (n + 2)).castSucc)))
          (Term.var (Sum.inr (Fin.last (n + 3)))) :
          Fin (n + 2) → L2.Term (Empty ⊕ Fin (n + 4))) i)) =
      Fin.snoc (Fin.snoc ρ x) y := by
  funext i
  refine Fin.lastCases ?_ (Fin.lastCases ?_ ?_) i
  · simp
  · simp
  · intro k; simp

/-- Semantic characterization of a bounding instance `boundInstance φ` in `M`. -/
theorem satisfies_boundInstance (M : Model N) {n s : ℕ} (φ : BareFormula L2 (n + 2) s) :
    M ⊨ boundInstance φ ↔
      ∀ (ρ : Fin n → N) (σ : Fin s → CodedSet M) (z : N),
        (∀ x : N, L2.lt x z → ∃ y : N, φ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ) →
        ∃ w : N, ∀ x : N, L2.lt x z →
          ∃ y : N, L2.lt y w ∧ φ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ := by
  simp only [boundInstance_def, Sentence.realize_alls, BareFormula.Realize,
    BoundedFormula.realize_allN, BoundedFormula.realize_imp, L2.realize_allLtN,
    BoundedFormula.realize_exN, L2.realize_exLtN, BoundedFormula.realize_substBoundN,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    realize_boundSubst, realize_boundSubst_shift]

/-- Semantic characterization of a comprehension instance `caInstance φ` in `M`. -/
theorem satisfies_caInstance (M : Model N) {n s : ℕ} (φ : BareFormula L2 (n + 1) s) :
    M ⊨ caInstance φ ↔
      ∀ (ρ : Fin n → N) (σ : Fin s → CodedSet M),
        ∃ X : CodedSet M, ∀ x : N, x ∈ X ↔ φ.Realize M (Fin.snoc ρ x) σ := by
  simp only [caInstance_def, Sentence.realize_alls, BareFormula.Realize,
    BoundedFormula.realize_exS, BoundedFormula.realize_allN, BoundedFormula.realize_iff,
    BoundedFormula.realize_bdMem, BoundedFormula.realize_liftS, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]

/-- Semantic characterization of a `Δ⁰ₖ` comprehension instance `deltaCAInstance φ ψ` in `M`. -/
theorem satisfies_deltaCAInstance (M : Model N) {n s : ℕ} (φ ψ : BareFormula L2 (n + 1) s) :
    M ⊨ deltaCAInstance φ ψ ↔
      ∀ (ρ : Fin n → N) (σ : Fin s → CodedSet M),
        (∀ x : N, φ.Realize M (Fin.snoc ρ x) σ ↔ ψ.Realize M (Fin.snoc ρ x) σ) →
        ∃ X : CodedSet M, ∀ x : N, x ∈ X ↔ φ.Realize M (Fin.snoc ρ x) σ := by
  simp only [deltaCAInstance_def, Sentence.realize_alls, BareFormula.Realize,
    BoundedFormula.realize_imp, BoundedFormula.realize_allN, BoundedFormula.realize_iff,
    BoundedFormula.realize_exS, BoundedFormula.realize_bdMem, BoundedFormula.realize_liftS,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]

/-- Semantic characterization of a `Σ⁰₁` separation instance `sepInstance φ₀ φ₁` in `M`. -/
theorem satisfies_sepInstance (M : Model N) {n s : ℕ} (φ₀ φ₁ : BareFormula L2 (n + 1) s) :
    M ⊨ sepInstance φ₀ φ₁ ↔
      ∀ (ρ : Fin n → N) (σ : Fin s → CodedSet M),
        (¬ ∃ x : N, φ₀.Realize M (Fin.snoc ρ x) σ ∧ φ₁.Realize M (Fin.snoc ρ x) σ) →
        ∃ X : CodedSet M, ∀ x : N,
          (φ₀.Realize M (Fin.snoc ρ x) σ → x ∈ X) ∧
          (φ₁.Realize M (Fin.snoc ρ x) σ → x ∉ X) := by
  simp only [sepInstance_def, Sentence.realize_alls, BareFormula.Realize,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_exN,
    BoundedFormula.realize_inf, BoundedFormula.realize_exS, BoundedFormula.realize_allN,
    BoundedFormula.realize_bdMem, BoundedFormula.realize_liftS, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]

/-- Semantic characterization of the `Σ⁰ₖ` induction scheme `sigma0kInd k` in `M`. -/
theorem satisfies_sigma0kInd (M : Model N) (k : ℕ) :
    M ⊨ sigma0kInd k ↔
      ∀ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsSigma0 k → M ⊨ indInstance φ := by
  simp [Theory.model_iff]

/-- Semantic characterization of the `Π⁰ₖ` induction scheme `pi0kInd k` in `M`. -/
theorem satisfies_pi0kInd (M : Model N) (k : ℕ) :
    M ⊨ pi0kInd k ↔
      ∀ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsPi0 k → M ⊨ indInstance φ := by
  simp [Theory.model_iff]

/-- Semantic characterization of the `Σ⁰ₖ` bounding scheme `sigma0kBound k` in `M`. -/
theorem satisfies_sigma0kBound (M : Model N) (k : ℕ) :
    M ⊨ sigma0kBound k ↔
      ∀ (n s : ℕ) (φ : BareFormula L2 (n + 2) s), φ.IsSigma0 k → M ⊨ boundInstance φ := by
  simp [Theory.model_iff]

/-- Semantic characterization of the `Δ⁰ₖ` comprehension scheme `delta0kCA k` in `M`. -/
theorem satisfies_delta0kCA (M : Model N) (k : ℕ) :
    M ⊨ delta0kCA k ↔
      ∀ (n s : ℕ) (φ ψ : BareFormula L2 (n + 1) s),
        φ.IsSigma0 k → ψ.IsPi0 k → M ⊨ deltaCAInstance φ ψ := by
  simp [Theory.model_iff]

/-- Semantic characterization of the `Σ⁰₁` separation scheme `sigma01Sep` in `M`. -/
theorem satisfies_sigma01Sep (M : Model N) :
    M ⊨ sigma01Sep ↔
      ∀ (n s : ℕ) (φ₀ φ₁ : BareFormula L2 (n + 1) s),
        φ₀.IsSigma0 1 → φ₁.IsSigma0 1 → M ⊨ sepInstance φ₀ φ₁ := by
  simp [Theory.model_iff]

/-- Semantic characterization of the `Σ⁰ₖ` comprehension scheme `sigma0kCA k` in `M`. -/
theorem satisfies_sigma0kCA (M : Model N) (k : ℕ) :
    M ⊨ sigma0kCA k ↔
      ∀ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsSigma0 k → M ⊨ caInstance φ := by
  simp [Theory.model_iff]

/-- Semantic characterization of the arithmetical comprehension scheme `arithCA` in `M`. -/
theorem satisfies_arithCA (M : Model N) :
    M ⊨ arithCA ↔
      ∀ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsArithmetical → M ⊨ caInstance φ := by
  simp [Theory.model_iff]

/-- Semantic decomposition of `M ⊨ RCA0`. -/
theorem satisfies_RCA0 (M : Model N) :
    M ⊨ RCA0 ↔ M ⊨ basicAxioms ∧ M ⊨ sigma0kInd 1 ∧ M ⊨ delta01CA := by
  rw [RCA0_def, Theory.model_union_iff, Theory.model_union_iff, and_assoc]

/-- Semantic decomposition of `M ⊨ ACA0`. -/
theorem satisfies_ACA0 (M : Model N) :
    M ⊨ ACA0 ↔ M ⊨ basicAxioms ∧ M ⊨ setInd ∧ M ⊨ arithCA := by
  rw [ACA0_def, Theory.model_union_iff, Theory.model_union_iff, Theory.model_singleton_iff,
    and_assoc]

end SemanticCharacterizations

section OmegaAndFullModels

open scoped L2

/-- Every `ω`-model (under the standard `L2.instCompatibleArithNat` structure) satisfies
`basicAxioms`. -/
theorem models_basicAxioms_nat (M : Model ℕ) : M ⊨ basicAxioms := by
  rw [M.satisfies_basicAxioms]
  simp only [L2.zero_eq, L2.one_eq, L2.add_eq, L2.mul_eq, L2.lt_iff]
  refine ⟨by omega, by omega, by omega, by omega, fun x => Nat.mul_zero x,
    fun x y => Nat.mul_succ x y, by omega, by omega⟩

/-- Every `ω`-model satisfies every induction instance `indInstance φ`. -/
theorem models_indInstance_nat (M : Model ℕ) {n s : ℕ}
    (φ : BareFormula L2 (n + 1) s) : M ⊨ indInstance φ := by
  rw [M.satisfies_indInstance]
  simp only [L2.zero_eq, L2.one_eq, L2.add_eq]
  rintro ρ σ ⟨h0, hstep⟩ x
  exact Nat.rec h0 hstep x

/-- Every `ω`-model satisfies `setInd`. -/
theorem models_setInd_nat (M : Model ℕ) : M ⊨ setInd := by
  rw [M.satisfies_setInd]
  simp only [L2.zero_eq, L2.one_eq, L2.add_eq]
  rintro X ⟨h0, hstep⟩ x
  exact Nat.rec h0 hstep x

/-- Every `ω`-model satisfies `sigma0kInd k` for every `k : ℕ`. -/
theorem models_sigma0kInd_nat (M : Model ℕ) (k : ℕ) :
    M ⊨ sigma0kInd k :=
  (M.satisfies_sigma0kInd k).mpr fun _ _ φ _ => M.models_indInstance_nat φ

/-- Every `ω`-model satisfies `pi0kInd k` for every `k : ℕ`. -/
theorem models_pi0kInd_nat (M : Model ℕ) (k : ℕ) :
    M ⊨ pi0kInd k :=
  (M.satisfies_pi0kInd k).mpr fun _ _ φ _ => M.models_indInstance_nat φ

/-- Every `ω`-model satisfies every bounding instance `boundInstance φ`. -/
theorem models_boundInstance_nat (M : Model ℕ) {n s : ℕ}
    (φ : BareFormula L2 (n + 2) s) : M ⊨ boundInstance φ := by
  rw [M.satisfies_boundInstance]
  simp only [L2.lt_iff]
  intro ρ σ z
  induction z with
  | zero => exact fun _ => ⟨0, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  | succ z ih =>
    intro h
    obtain ⟨w, hw⟩ := ih fun x hx => h x (Nat.lt_succ_of_lt hx)
    obtain ⟨y, hy⟩ := h z (Nat.lt_succ_self z)
    refine ⟨max w (y + 1), fun x hx => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
    · obtain ⟨y', hy', hφ⟩ := hw x hlt
      exact ⟨y', lt_of_lt_of_le hy' (le_max_left _ _), hφ⟩
    · exact ⟨y, lt_of_lt_of_le (Nat.lt_succ_self y) (le_max_right _ _), hy⟩

/-- Every `ω`-model satisfies `sigma0kBound k` for every `k : ℕ`. -/
theorem models_sigma0kBound_nat (M : Model ℕ) (k : ℕ) :
    M ⊨ sigma0kBound k :=
  (M.satisfies_sigma0kBound k).mpr fun _ _ φ _ => M.models_boundInstance_nat φ

/-- Any model containing all subsets of its carrier satisfies every comprehension instance
`caInstance φ`. -/
theorem models_caInstance_of_sets_eq_univ {N : Type w} [L2.Structure N] (M : Model N)
    (hM : M.sets = Set.univ) {n s : ℕ} (φ : BareFormula L2 (n + 1) s) : M ⊨ caInstance φ := by
  rw [M.satisfies_caInstance]
  intro ρ σ
  refine ⟨⟨{ x : N | φ.Realize M (Fin.snoc ρ x) σ }, hM ▸ Set.mem_univ _⟩, fun x => ?_⟩
  simp

/-- Any model containing all subsets of its carrier satisfies `arithCA`. -/
theorem models_arithCA_of_sets_eq_univ {N : Type w} [L2.Structure N] (M : Model N)
    (hM : M.sets = Set.univ) : M ⊨ arithCA :=
  (M.satisfies_arithCA).mpr fun _ _ φ _ => M.models_caInstance_of_sets_eq_univ hM φ

end OmegaAndFullModels

end TauCeti.SecondOrder.Model

namespace TauCeti.SecondOrderArithmetic

open FirstOrder.Language TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

section SubsystemImplications

variable {N : Type w} [L2.Structure N] {M : Model N}

/-- Every model of `delta0kCA k` satisfies `sigma0kCA 0`. -/
theorem models_sigma0kCA_zero_of_models_delta0kCA {k : ℕ} (hM : M ⊨ delta0kCA k) :
    M ⊨ sigma0kCA 0 := by
  rw [M.satisfies_sigma0kCA]
  intro n s φ hφ
  rw [M.satisfies_caInstance]
  have h0 : φ.IsSigma00 := BoundedFormula.isArithLevel_zero_iff.mp hφ
  have hdel := (M.satisfies_deltaCAInstance φ φ).mp
    ((M.satisfies_delta0kCA k).mp hM n s φ φ (.of_isSigma00 h0) (.of_isSigma00 h0))
  exact fun ρ σ => hdel ρ σ fun _ => Iff.rfl

/-- Every model of `RCA₀` satisfies `Σ⁰₀` comprehension (`sigma0kCA 0`). -/
theorem models_sigma0kCA_zero_of_models_RCA0 (hM : M ⊨ RCA0) : M ⊨ sigma0kCA 0 :=
  models_sigma0kCA_zero_of_models_delta0kCA (M.satisfies_RCA0.mp hM).2.2

/-- Every model of `RCA₀` satisfies `Σ⁰₀` induction (`sigma0kInd 0`). -/
theorem models_sigma0kInd_zero_of_models_RCA0 (hM : M ⊨ RCA0) : M ⊨ sigma0kInd 0 :=
  (M.satisfies_RCA0.mp hM).2.1.mono (sigma0kInd_subset (Nat.zero_le 1))

/-- Every model of `sigma0kInd k` (for any `k : ℕ`) satisfies `setInd`. -/
theorem models_setInd_of_models_sigma0kInd {k : ℕ} (hM : M ⊨ sigma0kInd k) : M ⊨ setInd := by
  rw [M.satisfies_setInd]
  let φ : BareFormula L2 1 1 := .bdMem (&0) 0
  have hφ : φ.IsSigma0 k := .of_isSigma00 (by simp [φ])
  have hind := (M.satisfies_indInstance φ).mp ((M.satisfies_sigma0kInd k).mp hM 0 1 φ hφ)
  intro X hX x
  simpa [φ, BareFormula.Realize, Fin.snoc_zero] using
    hind Fin.elim0 ![X] (by simpa [φ, BareFormula.Realize, Fin.snoc_zero] using hX) x

/-- Every model of `RCA₀` satisfies second-order induction (`setInd`). -/
theorem models_setInd_of_models_RCA0 (hM : M ⊨ RCA0) : M ⊨ setInd :=
  models_setInd_of_models_sigma0kInd (M.satisfies_RCA0.mp hM).2.1

/-- Second-order induction and comprehension for `φ` together imply the induction instance
`indInstance φ`. -/
theorem models_indInstance_of_models_setInd_of_caInstance {n s : ℕ}
    {φ : BareFormula L2 (n + 1) s} (hInd : M ⊨ setInd) (hCA : M ⊨ caInstance φ) :
    M ⊨ indInstance φ := by
  rw [M.satisfies_indInstance]
  rintro ρ σ ⟨h0, hstep⟩ x
  obtain ⟨X, hX⟩ := (M.satisfies_caInstance φ).mp hCA ρ σ
  refine (hX x).mp (M.satisfies_setInd.mp hInd X ⟨(hX _).mpr h0, fun y hy => ?_⟩ x)
  exact (hX _).mpr (hstep y ((hX y).mp hy))

/-- Second-order induction and arithmetical comprehension imply every arithmetical induction
instance. -/
theorem models_indInstance_of_models_setInd_of_arithCA {n s : ℕ}
    {φ : BareFormula L2 (n + 1) s} (hInd : M ⊨ setInd) (hCA : M ⊨ arithCA)
    (hφ : φ.IsArithmetical) : M ⊨ indInstance φ :=
  models_indInstance_of_models_setInd_of_caInstance hInd (M.satisfies_arithCA.mp hCA n s φ hφ)

/-- Second-order induction and arithmetical comprehension imply `sigma0kInd k` for every `k`. -/
theorem models_sigma0kInd_of_models_setInd_of_arithCA (k : ℕ) (hInd : M ⊨ setInd)
    (hCA : M ⊨ arithCA) : M ⊨ sigma0kInd k :=
  (M.satisfies_sigma0kInd k).mpr fun _ _ _ hφ =>
    models_indInstance_of_models_setInd_of_arithCA hInd hCA hφ.isSetQF

/-- Second-order induction and arithmetical comprehension imply `pi0kInd k` for every `k`. -/
theorem models_pi0kInd_of_models_setInd_of_arithCA (k : ℕ) (hInd : M ⊨ setInd)
    (hCA : M ⊨ arithCA) : M ⊨ pi0kInd k :=
  (M.satisfies_pi0kInd k).mpr fun _ _ _ hφ =>
    models_indInstance_of_models_setInd_of_arithCA hInd hCA hφ.isSetQF

/-- Arithmetical comprehension implies `delta0kCA k` for every `k : ℕ`. -/
theorem models_delta0kCA_of_models_arithCA (k : ℕ) (hCA : M ⊨ arithCA) : M ⊨ delta0kCA k := by
  rw [M.satisfies_delta0kCA]
  intro n s φ ψ hφ _
  rw [M.satisfies_deltaCAInstance]
  intro ρ σ _
  exact (M.satisfies_caInstance φ).mp (M.satisfies_arithCA.mp hCA n s φ hφ.isSetQF) ρ σ

/-- Comprehension for `φ₀` implies the separation instance `sepInstance φ₀ φ₁`. -/
theorem models_sepInstance_of_models_caInstance {n s : ℕ} {φ₀ φ₁ : BareFormula L2 (n + 1) s}
    (hCA : M ⊨ caInstance φ₀) : M ⊨ sepInstance φ₀ φ₁ := by
  rw [M.satisfies_sepInstance]
  intro ρ σ hdisj
  obtain ⟨X, hX⟩ := (M.satisfies_caInstance φ₀).mp hCA ρ σ
  refine ⟨X, fun x => ⟨(hX x).mpr, fun h1 hx => hdisj ⟨x, (hX x).mp hx, h1⟩⟩⟩

/-- Arithmetical comprehension implies `Σ⁰₁` separation (`sigma01Sep`). -/
theorem models_sigma01Sep_of_models_arithCA (hCA : M ⊨ arithCA) : M ⊨ sigma01Sep :=
  (M.satisfies_sigma01Sep).mpr fun n s φ₀ _ hφ₀ _ =>
    models_sepInstance_of_models_caInstance (M.satisfies_arithCA.mp hCA n s φ₀ hφ₀.isSetQF)

/-- Every model of `ACA₀` is a model of `RCA₀`. -/
theorem models_RCA0_of_models_ACA0 (hM : M ⊨ ACA0) : M ⊨ RCA0 := by
  obtain ⟨hbasic, hind, hca⟩ := M.satisfies_ACA0.mp hM
  exact M.satisfies_RCA0.mpr
    ⟨hbasic, models_sigma0kInd_of_models_setInd_of_arithCA 1 hind hca,
      models_delta0kCA_of_models_arithCA 1 hca⟩

/-- Every model of `Σ⁰₀` comprehension contains `Set.univ`. -/
theorem univ_mem_sets_of_models_sigma0kCA_zero (hM : M ⊨ sigma0kCA 0) : Set.univ ∈ M.sets := by
  have hca := (M.satisfies_caInstance (⊤ : BareFormula L2 1 0)).mp
    ((M.satisfies_sigma0kCA 0).mp hM 0 0 ⊤ (.sigma00 (by simp)))
  obtain ⟨X, hX⟩ := hca Fin.elim0 Fin.elim0
  have heq : (X : Set N) = Set.univ := by ext x; simpa [BareFormula.Realize] using hX x
  exact heq ▸ X.coe_mem_sets

/-- Every model of `Σ⁰₀` comprehension contains `∅`. -/
theorem empty_mem_sets_of_models_sigma0kCA_zero (hM : M ⊨ sigma0kCA 0) : ∅ ∈ M.sets := by
  have hca := (M.satisfies_caInstance (⊥ : BareFormula L2 1 0)).mp
    ((M.satisfies_sigma0kCA 0).mp hM 0 0 ⊥ (.sigma00 (by simp)))
  obtain ⟨X, hX⟩ := hca Fin.elim0 Fin.elim0
  have heq : (X : Set N) = ∅ := by ext x; simpa [BareFormula.Realize] using hX x
  exact heq ▸ X.coe_mem_sets

end SubsystemImplications

section StdModel

open scoped L2

/-- The standard model `(ℕ, P(ℕ))` satisfies `ACA₀`. -/
theorem stdModel_models_ACA0 : stdModel ⊨ ACA0 :=
  stdModel.satisfies_ACA0.mpr
    ⟨stdModel.models_basicAxioms_nat, stdModel.models_setInd_nat,
      stdModel.models_arithCA_of_sets_eq_univ sets_stdModel⟩

/-- The standard model `(ℕ, P(ℕ))` satisfies `RCA₀`. -/
theorem stdModel_models_RCA0 : stdModel ⊨ RCA0 :=
  models_RCA0_of_models_ACA0 stdModel_models_ACA0

end StdModel

section Witnesses

open scoped L2

private example : omegaModel {∅} ⟨∅, Set.mem_singleton _⟩ ⊨ basicAxioms :=
  (omegaModel {∅} ⟨∅, Set.mem_singleton _⟩).models_basicAxioms_nat

private example : omegaModel {∅} ⟨∅, Set.mem_singleton _⟩ ⊨ setInd :=
  (omegaModel {∅} ⟨∅, Set.mem_singleton _⟩).models_setInd_nat

private example : ¬ (omegaModel {∅} (Set.singleton_nonempty ∅) ⊨ delta01CA) := by
  intro h
  have huniv : (Set.univ : Set ℕ) ∈ (omegaModel {∅} (Set.singleton_nonempty ∅)).sets :=
    univ_mem_sets_of_models_sigma0kCA_zero (models_sigma0kCA_zero_of_models_delta0kCA h)
  rw [sets_omegaModel] at huniv
  exact Set.univ_nonempty.ne_empty (Set.mem_singleton_iff.mp huniv)

private example : stdModel ⊨ sigma01Sep :=
  models_sigma01Sep_of_models_arithCA (stdModel.models_arithCA_of_sets_eq_univ sets_stdModel)

private example : stdModel ⊨ sigma0kBound 1 :=
  stdModel.models_sigma0kBound_nat 1

end Witnesses

end TauCeti.SecondOrderArithmetic
