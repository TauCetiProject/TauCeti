/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Syntax.Hierarchy

/-!
# The formal systems `RCA₀` and `ACA₀`

This file defines the axiom schemes of second-order arithmetic as theories over the language `L₂`
and the two subsystems built from them:

* `basicAxioms`, the eight basic axioms of arithmetic [S, I.2.4(i)];
* `setInd`, the second-order induction axiom [S, I.2.4(ii)];
* `sigma0kInd k` and `pi0kInd k`, the `Σ⁰ₖ` and `Π⁰ₖ` induction schemes [S, II.1.3];
* `boundScheme Γ`, the general bounding (collection) scheme `BΓ`, with specializations
  `sigma0kBound k` and `pi0kBound k` (`BΣ⁰ₖ` and `BΠ⁰ₖ`) [DM, Def. 6.1.1];
* `delta0kCA k` and `delta01CA`, `Δ⁰ₖ` comprehension [S, II.1.4];
* `sigma01Sep` and `pi01Sep`, `Σ⁰₁` and `Π⁰₁` separation [S, IV.4.4, Exercise IV.4.8];
* `sigma0kCA k` and `arithCA`, `Σ⁰ₖ` and arithmetical comprehension [S, I.3.2, III.1.2];
* `RCA0 := basicAxioms ∪ sigma0kInd 1 ∪ delta01CA` [S, II.1.5] and
  `ACA0 := basicAxioms ∪ {setInd} ∪ arithCA` [S, III.1.2].

All schemes quantify over syntactic `L₂`-formulas (with number and set parameters, closed by
`SecondOrder.BoundedFormula.alls`), never over arbitrary predicates on the carrier.

For each kind of instance the file proves a semantic characterization in terms of `CodedSet M`
(`SecondOrder.Model.satisfies_indInstance`, `satisfies_boundInstance`, `satisfies_caInstance`,
`satisfies_deltaCAInstance`, `satisfies_sepInstance`, together with `satisfies_setInd` and one
lemma per basic axiom), so that arguments inside models never unpack de Bruijn formulas by hand.
It also derives the semantic bounding helper `exists_bound_of_models_boundScheme` and the
open-formula bounding elimination principles `bounding_of_models_sigma0kBound` and
`bounding_of_models_pi0kBound`.
Finally it proves the elementary relations between the systems: every model of `RCA₀` satisfies
`Σ⁰₀` comprehension, `Σ⁰₀` induction and `setInd` (and in particular contains the universal coded
set `codedUniv`), coded sets are closed under intersection (`exists_inter_codedSet`),
complementation (`exists_compl_codedSet`), and bounded restriction
(`exists_codedSet_subset_of_bounded`) under `Σ⁰₀` comprehension, both `Σ⁰₁` and `Π⁰₁` separation
imply `Δ⁰₁` comprehension, and every model of `ACA₀` satisfies full arithmetical induction,
`Σ⁰₁` and `Π⁰₁` separation and `RCA₀` (in particular, `ACA₀` semantically entails
`RCA₀ ∪ sigma01Sep`).

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.2.4, II.1.3–II.1.5, III.1.2, IV.4.4, Exercise IV.4.8.
* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, Def. 6.1.1.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

section Schemes

/-- Index type for the eight basic axioms of second-order arithmetic [S, I.2.4(i)]. -/
inductive BasicAxiom : Type
  /-- `n + 1 ≠ 0`. -/
  | succNeZero : BasicAxiom
  /-- `m + 1 = n + 1 → m = n`. -/
  | succInj : BasicAxiom
  /-- `m + 0 = m`. -/
  | addZero : BasicAxiom
  /-- `m + (n + 1) = (m + n) + 1`. -/
  | addSucc : BasicAxiom
  /-- `m · 0 = 0`. -/
  | mulZero : BasicAxiom
  /-- `m · (n + 1) = m · n + m`. -/
  | mulSucc : BasicAxiom
  /-- `¬ m < 0`. -/
  | notLtZero : BasicAxiom
  /-- `m < n + 1 ↔ m < n ∨ m = n`. -/
  | ltSucc : BasicAxiom
  deriving DecidableEq

/-- The closed `L₂`-sentence stating a basic axiom, with its number variables universally
closed. -/
def BasicAxiom.sentence : BasicAxiom → Sentence L2
  | .succNeZero => BoundedFormula.alls (∼((&0 + 1 : L2.Term (Empty ⊕ Fin 1)) =' 0) :
      BareFormula L2 1 0)
  | .succInj => BoundedFormula.alls
      ((((&0 + 1 : L2.Term (Empty ⊕ Fin 2)) =' (&1 + 1)) ⟹ (&0 =' &1)) : BareFormula L2 2 0)
  | .addZero => BoundedFormula.alls
      (((&0 + 0 : L2.Term (Empty ⊕ Fin 1)) =' &0) : BareFormula L2 1 0)
  | .addSucc => BoundedFormula.alls
      (((&0 + (&1 + 1) : L2.Term (Empty ⊕ Fin 2)) =' ((&0 + &1) + 1)) : BareFormula L2 2 0)
  | .mulZero => BoundedFormula.alls
      (((&0 * 0 : L2.Term (Empty ⊕ Fin 1)) =' 0) : BareFormula L2 1 0)
  | .mulSucc => BoundedFormula.alls
      (((&0 * (&1 + 1) : L2.Term (Empty ⊕ Fin 2)) =' ((&0 * &1) + &0)) : BareFormula L2 2 0)
  | .notLtZero => BoundedFormula.alls
      (∼(L2.ltFormula (&0) 0) : BareFormula L2 1 0)
  | .ltSucc => BoundedFormula.alls
      ((L2.ltFormula (&0) (&1 + 1) ⇔ (L2.ltFormula (&0) (&1) ⊔ (&0 =' &1))) :
        BareFormula L2 2 0)

/-- The eight basic axioms of second-order arithmetic [S, I.2.4(i)]. -/
def basicAxioms : Theory L2 :=
  Set.range BasicAxiom.sentence

theorem mem_basicAxioms {σ : Sentence L2} : σ ∈ basicAxioms ↔ ∃ a : BasicAxiom, a.sentence = σ :=
  Iff.rfl

theorem BasicAxiom.sentence_mem_basicAxioms (a : BasicAxiom) : a.sentence ∈ basicAxioms :=
  ⟨a, rfl⟩

/-- The second-order induction axiom
`∀ X, (0 ∈ X ∧ ∀ n, n ∈ X → n + 1 ∈ X) → ∀ n, n ∈ X` [S, I.2.4(ii)]. -/
def setInd : Sentence L2 :=
  BoundedFormula.alls (n := 0) (s := 1) <|
    ((BoundedFormula.bdMem (0 : L2.Term (Empty ⊕ Fin 0)) 0 ⊓
      ∀ⁿ (BoundedFormula.bdMem (&0) 0 ⟹ BoundedFormula.bdMem (&0 + 1) 0)) ⟹
    ∀ⁿ (BoundedFormula.bdMem (&0) 0) : BareFormula L2 0 1)

/-- The induction instance `(φ(0) ∧ ∀ x, φ(x) → φ(x + 1)) → ∀ x, φ(x)` for a formula `φ` whose
induction variable is the last bound number variable `Fin.last n`, universally closed over the
remaining number and set parameters [S, II.1.3]. -/
def indInstance {n s : ℕ} (φ : BareFormula L2 (n + 1) s) : Sentence L2 :=
  BoundedFormula.alls <|
    (φ.substLast 0 ⊓ ∀ⁿ (φ ⟹ φ.substLastShift (&(Fin.last n) + 1))) ⟹ ∀ⁿ φ

/-- The `Σ⁰ₖ` induction scheme [S, II.1.3]. -/
def sigma0kInd (k : ℕ) : Theory L2 :=
  {σ | ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsSigma0 k ∧ σ = indInstance φ}

/-- The `Π⁰ₖ` induction scheme [S, II.1.3]. -/
def pi0kInd (k : ℕ) : Theory L2 :=
  {σ | ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsPi0 k ∧ σ = indInstance φ}

/-- The bounding (collection) instance
`∀ z, (∀ x < z, ∃ y, φ(x, y)) → ∃ w, ∀ x < z, ∃ y < w, φ(x, y)` for a formula `φ` whose
variables `x` and `y` are the last two bound number variables, universally closed over the
remaining number and set parameters [DM, Def. 6.1.1]. -/
def boundInstance {n s : ℕ} (φ : BareFormula L2 (n + 2) s) : Sentence L2 :=
  -- `φ` with parameters, `x` and `y` read off the context `params, z, x, y`.
  let φAnt : BareFormula L2 (n + 3) s :=
    φ.substBoundN (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc))
      (&(Fin.last (n + 1)).castSucc)) (&(Fin.last (n + 2))))
  -- `φ` with parameters, `x` and `y` read off the context `params, z, w, x, y`.
  let φCons : BareFormula L2 (n + 4) s :=
    φ.substBoundN (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc.castSucc))
      (&(Fin.last (n + 2)).castSucc)) (&(Fin.last (n + 3))))
  BoundedFormula.alls <|
    ∀ⁿ (L2.allLtN (&(Fin.last n)) (∃ⁿ φAnt) ⟹
      ∃ⁿ (L2.allLtN (&(Fin.last n).castSucc) (L2.exLtN (&(Fin.last (n + 1)).castSucc) φCons)))

/-- The bounding (collection) scheme `BΓ` for a class `Γ` of bare `L₂`-formulas
[DM, Def. 6.1.1]. -/
def boundScheme (Γ : ∀ {n s : ℕ}, BareFormula L2 n s → Prop) : Theory L2 :=
  {σ | ∃ (n s : ℕ) (φ : BareFormula L2 (n + 2) s), Γ φ ∧ σ = boundInstance φ}

/-- The `Σ⁰ₖ` bounding (collection) scheme `BΣ⁰ₖ` [DM, Def. 6.1.1]. -/
def sigma0kBound (k : ℕ) : Theory L2 :=
  boundScheme (fun φ => φ.IsSigma0 k)

/-- The `Π⁰ₖ` bounding (collection) scheme `BΠ⁰ₖ` [DM, Def. 6.1.1]. -/
def pi0kBound (k : ℕ) : Theory L2 :=
  boundScheme (fun φ => φ.IsPi0 k)

/-- The comprehension instance `∃ X, ∀ x, x ∈ X ↔ φ(x)` for a formula `φ` whose comprehension
variable is the last bound number variable, universally closed over the remaining number and
set parameters; `X` is a fresh set variable, so it does not occur in `φ` [S, I.2.4(iii)]. -/
def caInstance {n s : ℕ} (φ : BareFormula L2 (n + 1) s) : Sentence L2 :=
  BoundedFormula.alls
    (∃ˢ (∀ⁿ (BoundedFormula.bdMem (&(Fin.last n)) (Fin.last s) ⇔ φ.liftS)))

/-- The `Δ⁰ₖ` comprehension instance `(∀ x, φ(x) ↔ ψ(x)) → ∃ X, ∀ x, x ∈ X ↔ φ(x)`, universally
closed over the number and set parameters of `φ` and `ψ` [S, II.1.4]. -/
def deltaCAInstance {n s : ℕ} (φ ψ : BareFormula L2 (n + 1) s) : Sentence L2 :=
  BoundedFormula.alls <|
    (∀ⁿ (φ ⇔ ψ)) ⟹ ∃ˢ (∀ⁿ (BoundedFormula.bdMem (&(Fin.last n)) (Fin.last s) ⇔ φ.liftS))

/-- The `Δ⁰ₖ` comprehension scheme: `deltaCAInstance φ ψ` for `φ` in `Σ⁰ₖ` and `ψ` in `Π⁰ₖ`. -/
def delta0kCA (k : ℕ) : Theory L2 :=
  {σ | ∃ (n s : ℕ) (φ ψ : BareFormula L2 (n + 1) s),
    φ.IsSigma0 k ∧ ψ.IsPi0 k ∧ σ = deltaCAInstance φ ψ}

/-- The `Δ⁰₁` comprehension scheme [S, II.1.4]. -/
abbrev delta01CA : Theory L2 :=
  delta0kCA 1

/-- The separation instance
`¬ (∃ x, φ₀(x) ∧ φ₁(x)) → ∃ X, ∀ x, (φ₀(x) → x ∈ X) ∧ (φ₁(x) → x ∉ X)`, universally closed over
the number and set parameters of `φ₀` and `φ₁` [S, IV.4.4]. -/
def sepInstance {n s : ℕ} (φ₀ φ₁ : BareFormula L2 (n + 1) s) : Sentence L2 :=
  BoundedFormula.alls <|
    (∼(∃ⁿ (φ₀ ⊓ φ₁))) ⟹
      ∃ˢ (∀ⁿ ((φ₀.liftS ⟹ BoundedFormula.bdMem (&(Fin.last n)) (Fin.last s)) ⊓
        (φ₁.liftS ⟹ ∼(BoundedFormula.bdMem (&(Fin.last n)) (Fin.last s)))))

/-- The `Σ⁰₁` separation scheme [S, IV.4.4]. -/
def sigma01Sep : Theory L2 :=
  {σ | ∃ (n s : ℕ) (φ₀ φ₁ : BareFormula L2 (n + 1) s),
    φ₀.IsSigma0 1 ∧ φ₁.IsSigma0 1 ∧ σ = sepInstance φ₀ φ₁}

/-- The `Π⁰₁` separation scheme: `sepInstance φ₀ φ₁` for `Π⁰₁` formulas `φ₀` and `φ₁`
[S, Exercise IV.4.8]. -/
def pi01Sep : Theory L2 :=
  {σ | ∃ (n s : ℕ) (φ₀ φ₁ : BareFormula L2 (n + 1) s),
    φ₀.IsPi0 1 ∧ φ₁.IsPi0 1 ∧ σ = sepInstance φ₀ φ₁}

/-- The `Σ⁰ₖ` comprehension scheme [S, III.1.2]. -/
def sigma0kCA (k : ℕ) : Theory L2 :=
  {σ | ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsSigma0 k ∧ σ = caInstance φ}

/-- The arithmetical comprehension scheme [S, I.3.2, III.1.2]. -/
def arithCA : Theory L2 :=
  {σ | ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsArithmetical ∧ σ = caInstance φ}

/-- The formal system `RCA₀` of recursive comprehension: the basic axioms, `Σ⁰₁` induction and
`Δ⁰₁` comprehension [S, II.1.5]. -/
def RCA0 : Theory L2 :=
  basicAxioms ∪ sigma0kInd 1 ∪ delta01CA

/-- The formal system `ACA₀` of arithmetical comprehension: the basic axioms, the induction
axiom `setInd` and arithmetical comprehension [S, III.1.2]. -/
def ACA0 : Theory L2 :=
  basicAxioms ∪ {setInd} ∪ arithCA

theorem RCA0_def : RCA0 = basicAxioms ∪ sigma0kInd 1 ∪ delta01CA :=
  (rfl)

theorem ACA0_def : ACA0 = basicAxioms ∪ {setInd} ∪ arithCA :=
  (rfl)

/-- `sigma0kBound k` is the `Σ⁰ₖ` instance of `boundScheme`. -/
theorem sigma0kBound_eq_boundScheme (k : ℕ) :
    sigma0kBound k = boundScheme (fun φ => φ.IsSigma0 k) :=
  (rfl)

/-- Unfolding equation for `pi0kBound k` as the `Π⁰ₖ` instance of `boundScheme`. -/
theorem pi0kBound_def (k : ℕ) : pi0kBound k = boundScheme (fun φ => φ.IsPi0 k) :=
  (rfl)

theorem mem_sigma0kInd {k : ℕ} {σ : Sentence L2} :
    σ ∈ sigma0kInd k ↔
      ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsSigma0 k ∧ σ = indInstance φ :=
  Iff.rfl

theorem mem_pi0kInd {k : ℕ} {σ : Sentence L2} :
    σ ∈ pi0kInd k ↔
      ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsPi0 k ∧ σ = indInstance φ :=
  Iff.rfl

theorem mem_boundScheme {Γ : ∀ {n s : ℕ}, BareFormula L2 n s → Prop} {σ : Sentence L2} :
    σ ∈ boundScheme Γ ↔
      ∃ (n s : ℕ) (φ : BareFormula L2 (n + 2) s), Γ φ ∧ σ = boundInstance φ :=
  Iff.rfl

theorem mem_sigma0kBound {k : ℕ} {σ : Sentence L2} :
    σ ∈ sigma0kBound k ↔
      ∃ (n s : ℕ) (φ : BareFormula L2 (n + 2) s), φ.IsSigma0 k ∧ σ = boundInstance φ :=
  Iff.rfl

theorem mem_delta0kCA {k : ℕ} {σ : Sentence L2} :
    σ ∈ delta0kCA k ↔
      ∃ (n s : ℕ) (φ ψ : BareFormula L2 (n + 1) s),
        φ.IsSigma0 k ∧ ψ.IsPi0 k ∧ σ = deltaCAInstance φ ψ :=
  Iff.rfl

theorem mem_sigma01Sep {σ : Sentence L2} :
    σ ∈ sigma01Sep ↔
      ∃ (n s : ℕ) (φ₀ φ₁ : BareFormula L2 (n + 1) s),
        φ₀.IsSigma0 1 ∧ φ₁.IsSigma0 1 ∧ σ = sepInstance φ₀ φ₁ :=
  Iff.rfl

theorem mem_pi01Sep {σ : Sentence L2} :
    σ ∈ pi01Sep ↔
      ∃ (n s : ℕ) (φ₀ φ₁ : BareFormula L2 (n + 1) s),
        φ₀.IsPi0 1 ∧ φ₁.IsPi0 1 ∧ σ = sepInstance φ₀ φ₁ :=
  Iff.rfl

theorem mem_sigma0kCA {k : ℕ} {σ : Sentence L2} :
    σ ∈ sigma0kCA k ↔
      ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsSigma0 k ∧ σ = caInstance φ :=
  Iff.rfl

theorem mem_arithCA {σ : Sentence L2} :
    σ ∈ arithCA ↔
      ∃ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsArithmetical ∧ σ = caInstance φ :=
  Iff.rfl

theorem indInstance_mem_sigma0kInd {k n s : ℕ} {φ : BareFormula L2 (n + 1) s}
    (hφ : φ.IsSigma0 k) : indInstance φ ∈ sigma0kInd k :=
  ⟨n, s, φ, hφ, rfl⟩

theorem indInstance_mem_pi0kInd {k n s : ℕ} {φ : BareFormula L2 (n + 1) s}
    (hφ : φ.IsPi0 k) : indInstance φ ∈ pi0kInd k :=
  ⟨n, s, φ, hφ, rfl⟩

theorem boundInstance_mem_boundScheme {Γ : ∀ {n s : ℕ}, BareFormula L2 n s → Prop}
    {n s : ℕ} {φ : BareFormula L2 (n + 2) s} (hφ : Γ φ) :
    boundInstance φ ∈ boundScheme Γ :=
  ⟨n, s, φ, hφ, rfl⟩

theorem boundInstance_mem_sigma0kBound {k n s : ℕ} {φ : BareFormula L2 (n + 2) s}
    (hφ : φ.IsSigma0 k) : boundInstance φ ∈ sigma0kBound k :=
  ⟨n, s, φ, hφ, rfl⟩

theorem deltaCAInstance_mem_delta0kCA {k n s : ℕ} {φ ψ : BareFormula L2 (n + 1) s}
    (hφ : φ.IsSigma0 k) (hψ : ψ.IsPi0 k) : deltaCAInstance φ ψ ∈ delta0kCA k :=
  ⟨n, s, φ, ψ, hφ, hψ, rfl⟩

theorem sepInstance_mem_sigma01Sep {n s : ℕ} {φ₀ φ₁ : BareFormula L2 (n + 1) s}
    (h₀ : φ₀.IsSigma0 1) (h₁ : φ₁.IsSigma0 1) : sepInstance φ₀ φ₁ ∈ sigma01Sep :=
  ⟨n, s, φ₀, φ₁, h₀, h₁, rfl⟩

theorem sepInstance_mem_pi01Sep {n s : ℕ} {φ₀ φ₁ : BareFormula L2 (n + 1) s}
    (h₀ : φ₀.IsPi0 1) (h₁ : φ₁.IsPi0 1) : sepInstance φ₀ φ₁ ∈ pi01Sep :=
  ⟨n, s, φ₀, φ₁, h₀, h₁, rfl⟩

theorem caInstance_mem_sigma0kCA {k n s : ℕ} {φ : BareFormula L2 (n + 1) s}
    (hφ : φ.IsSigma0 k) : caInstance φ ∈ sigma0kCA k :=
  ⟨n, s, φ, hφ, rfl⟩

theorem caInstance_mem_arithCA {n s : ℕ} {φ : BareFormula L2 (n + 1) s}
    (hφ : φ.IsArithmetical) : caInstance φ ∈ arithCA :=
  ⟨n, s, φ, hφ, rfl⟩

end Schemes

section Models

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- A model satisfies the `Σ⁰ₖ` induction scheme iff it satisfies every instance. -/
theorem models_sigma0kInd_iff {k : ℕ} :
    M ⊨ sigma0kInd k ↔
      ∀ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsSigma0 k → M ⊨ indInstance φ := by
  rw [Theory.model_iff]
  exact ⟨fun h n s φ hφ => h _ ⟨n, s, φ, hφ, rfl⟩, fun h _ ⟨n, s, φ, hφ, hσ⟩ => hσ ▸ h n s φ hφ⟩

/-- A model satisfies the `Π⁰ₖ` induction scheme iff it satisfies every instance. -/
theorem models_pi0kInd_iff {k : ℕ} :
    M ⊨ pi0kInd k ↔
      ∀ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsPi0 k → M ⊨ indInstance φ := by
  rw [Theory.model_iff]
  exact ⟨fun h n s φ hφ => h _ ⟨n, s, φ, hφ, rfl⟩, fun h _ ⟨n, s, φ, hφ, hσ⟩ => hσ ▸ h n s φ hφ⟩

/-- A model satisfies `boundScheme Γ` iff it satisfies every instance for `φ` in `Γ`. -/
theorem models_boundScheme_iff {Γ : ∀ {n s : ℕ}, BareFormula L2 n s → Prop} :
    M ⊨ boundScheme Γ ↔
      ∀ (n s : ℕ) (φ : BareFormula L2 (n + 2) s), Γ φ → M ⊨ boundInstance φ := by
  rw [Theory.model_iff]
  exact ⟨fun h n s φ hφ => h _ ⟨n, s, φ, hφ, rfl⟩,
    fun h _ ⟨n, s, φ, hφ, hσ⟩ => hσ ▸ h n s φ hφ⟩

/-- A model satisfies the `Σ⁰ₖ` bounding scheme iff it satisfies every instance. -/
theorem models_sigma0kBound_iff {k : ℕ} :
    M ⊨ sigma0kBound k ↔
      ∀ (n s : ℕ) (φ : BareFormula L2 (n + 2) s), φ.IsSigma0 k → M ⊨ boundInstance φ :=
  models_boundScheme_iff

/-- A model satisfies the `Π⁰ₖ` bounding scheme iff it satisfies every instance. -/
theorem models_pi0kBound_iff {k : ℕ} :
    M ⊨ pi0kBound k ↔
      ∀ (n s : ℕ) (φ : BareFormula L2 (n + 2) s), φ.IsPi0 k → M ⊨ boundInstance φ :=
  models_boundScheme_iff

/-- A model satisfies the `Δ⁰ₖ` comprehension scheme iff it satisfies every instance. -/
theorem models_delta0kCA_iff {k : ℕ} :
    M ⊨ delta0kCA k ↔
      ∀ (n s : ℕ) (φ ψ : BareFormula L2 (n + 1) s), φ.IsSigma0 k → ψ.IsPi0 k →
        M ⊨ deltaCAInstance φ ψ := by
  rw [Theory.model_iff]
  exact ⟨fun h n s φ ψ hφ hψ => h _ ⟨n, s, φ, ψ, hφ, hψ, rfl⟩,
    fun h _ ⟨n, s, φ, ψ, hφ, hψ, hσ⟩ => hσ ▸ h n s φ ψ hφ hψ⟩

/-- A model satisfies the `Σ⁰₁` separation scheme iff it satisfies every instance. -/
theorem models_sigma01Sep_iff :
    M ⊨ sigma01Sep ↔
      ∀ (n s : ℕ) (φ₀ φ₁ : BareFormula L2 (n + 1) s), φ₀.IsSigma0 1 → φ₁.IsSigma0 1 →
        M ⊨ sepInstance φ₀ φ₁ := by
  rw [Theory.model_iff]
  exact ⟨fun h n s φ₀ φ₁ h₀ h₁ => h _ ⟨n, s, φ₀, φ₁, h₀, h₁, rfl⟩,
    fun h _ ⟨n, s, φ₀, φ₁, h₀, h₁, hσ⟩ => hσ ▸ h n s φ₀ φ₁ h₀ h₁⟩

/-- A model satisfies the `Π⁰₁` separation scheme iff it satisfies every instance. -/
theorem models_pi01Sep_iff :
    M ⊨ pi01Sep ↔
      ∀ (n s : ℕ) (φ₀ φ₁ : BareFormula L2 (n + 1) s), φ₀.IsPi0 1 → φ₁.IsPi0 1 →
        M ⊨ sepInstance φ₀ φ₁ := by
  rw [Theory.model_iff]
  exact ⟨fun h n s φ₀ φ₁ h₀ h₁ => h _ ⟨n, s, φ₀, φ₁, h₀, h₁, rfl⟩,
    fun h _ ⟨n, s, φ₀, φ₁, h₀, h₁, hσ⟩ => hσ ▸ h n s φ₀ φ₁ h₀ h₁⟩

/-- A model satisfies the `Σ⁰ₖ` comprehension scheme iff it satisfies every instance. -/
theorem models_sigma0kCA_iff {k : ℕ} :
    M ⊨ sigma0kCA k ↔
      ∀ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsSigma0 k → M ⊨ caInstance φ := by
  rw [Theory.model_iff]
  exact ⟨fun h n s φ hφ => h _ ⟨n, s, φ, hφ, rfl⟩, fun h _ ⟨n, s, φ, hφ, hσ⟩ => hσ ▸ h n s φ hφ⟩

/-- A model satisfies arithmetical comprehension iff it satisfies every instance. -/
theorem models_arithCA_iff :
    M ⊨ arithCA ↔
      ∀ (n s : ℕ) (φ : BareFormula L2 (n + 1) s), φ.IsArithmetical → M ⊨ caInstance φ := by
  rw [Theory.model_iff]
  exact ⟨fun h n s φ hφ => h _ ⟨n, s, φ, hφ, rfl⟩, fun h _ ⟨n, s, φ, hφ, hσ⟩ => hσ ▸ h n s φ hφ⟩

/-- A model satisfies the basic axioms iff it satisfies each of them. -/
theorem models_basicAxioms_iff :
    M ⊨ basicAxioms ↔ ∀ a : BasicAxiom, M ⊨ a.sentence := by
  simp [Theory.model_iff, basicAxioms]

/-- A model satisfies `RCA₀` iff it satisfies the basic axioms, `Σ⁰₁` induction and `Δ⁰₁`
comprehension. -/
theorem models_RCA0_iff :
    M ⊨ RCA0 ↔ M ⊨ basicAxioms ∧ M ⊨ sigma0kInd 1 ∧ M ⊨ delta01CA := by
  rw [RCA0_def, Theory.model_union_iff, Theory.model_union_iff, and_assoc]

/-- A model satisfies `ACA₀` iff it satisfies the basic axioms, `setInd` and arithmetical
comprehension. -/
theorem models_ACA0_iff :
    M ⊨ ACA0 ↔ M ⊨ basicAxioms ∧ M ⊨ setInd ∧ M ⊨ arithCA := by
  rw [ACA0_def, Theory.model_union_iff, Theory.model_union_iff, Theory.model_singleton_iff,
    and_assoc]

end Models

end TauCeti.SecondOrderArithmetic

namespace TauCeti.SecondOrder.Model

open TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] (M : SecondOrder.Model N)

section BasicAxioms

/-- Semantics of the basic axiom `n + 1 ≠ 0`. -/
@[simp] theorem satisfies_succNeZero :
    M ⊨ BasicAxiom.succNeZero.sentence ↔ ∀ x : N, L2.add x L2.one ≠ L2.zero := by
  simp [BasicAxiom.sentence, Fin.forall_fin_succ_pi]

/-- Semantics of the basic axiom `m + 1 = n + 1 → m = n`. -/
@[simp] theorem satisfies_succInj :
    M ⊨ BasicAxiom.succInj.sentence ↔
      ∀ x y : N, L2.add x L2.one = L2.add y L2.one → x = y := by
  simp [BasicAxiom.sentence, Fin.forall_fin_succ_pi]

/-- Semantics of the basic axiom `m + 0 = m`. -/
@[simp] theorem satisfies_addZero :
    M ⊨ BasicAxiom.addZero.sentence ↔ ∀ x : N, L2.add x L2.zero = x := by
  simp [BasicAxiom.sentence, Fin.forall_fin_succ_pi]

/-- Semantics of the basic axiom `m + (n + 1) = (m + n) + 1`. -/
@[simp] theorem satisfies_addSucc :
    M ⊨ BasicAxiom.addSucc.sentence ↔
      ∀ x y : N, L2.add x (L2.add y L2.one) = L2.add (L2.add x y) L2.one := by
  simp [BasicAxiom.sentence, Fin.forall_fin_succ_pi]

/-- Semantics of the basic axiom `m · 0 = 0`. -/
@[simp] theorem satisfies_mulZero :
    M ⊨ BasicAxiom.mulZero.sentence ↔ ∀ x : N, L2.mul x L2.zero = L2.zero := by
  simp [BasicAxiom.sentence, Fin.forall_fin_succ_pi]

/-- Semantics of the basic axiom `m · (n + 1) = m · n + m`. -/
@[simp] theorem satisfies_mulSucc :
    M ⊨ BasicAxiom.mulSucc.sentence ↔
      ∀ x y : N, L2.mul x (L2.add y L2.one) = L2.add (L2.mul x y) x := by
  simp [BasicAxiom.sentence, Fin.forall_fin_succ_pi]

/-- Semantics of the basic axiom `¬ m < 0`. -/
@[simp] theorem satisfies_notLtZero :
    M ⊨ BasicAxiom.notLtZero.sentence ↔ ∀ x : N, ¬ L2.lt x L2.zero := by
  simp [BasicAxiom.sentence, Fin.forall_fin_succ_pi]

/-- Semantics of the basic axiom `m < n + 1 ↔ m < n ∨ m = n`. -/
@[simp] theorem satisfies_ltSucc :
    M ⊨ BasicAxiom.ltSucc.sentence ↔
      ∀ x y : N, L2.lt x (L2.add y L2.one) ↔ L2.lt x y ∨ x = y := by
  simp [BasicAxiom.sentence, Fin.forall_fin_succ_pi]

end BasicAxioms

section Schemes

/-- Semantics of the second-order induction axiom `setInd`. -/
@[simp] theorem satisfies_setInd :
    M ⊨ setInd ↔
      ∀ X : CodedSet M, L2.zero ∈ X → (∀ x : N, x ∈ X → L2.add x L2.one ∈ X) →
        ∀ x : N, x ∈ X := by
  simp [setInd, Fin.forall_fin_succ_pi, Fin.snoc_zero]

/-- Semantic characterization of an induction instance `indInstance φ`: for all parameters, if
`φ` holds at `0` and is preserved by successor, then it holds everywhere. -/
@[simp] theorem satisfies_indInstance {n s : ℕ} (φ : BareFormula L2 (n + 1) s) :
    M ⊨ indInstance φ ↔
      ∀ (ρ : Fin n → N) (σ : Fin s → CodedSet M),
        φ.Realize M (Fin.snoc ρ L2.zero) σ →
        (∀ x : N, φ.Realize M (Fin.snoc ρ x) σ →
          φ.Realize M (Fin.snoc ρ (L2.add x L2.one)) σ) →
        ∀ x : N, φ.Realize M (Fin.snoc ρ x) σ := by
  simp [indInstance, Fin.snoc_castSucc]

/-- Semantic characterization of a comprehension instance `caInstance φ`: for all parameters,
the set defined by `φ` is coded in `M`. -/
@[simp] theorem satisfies_caInstance {n s : ℕ} (φ : BareFormula L2 (n + 1) s) :
    M ⊨ caInstance φ ↔
      ∀ (ρ : Fin n → N) (σ : Fin s → CodedSet M),
        ∃ X : CodedSet M, ∀ x : N, x ∈ X ↔ φ.Realize M (Fin.snoc ρ x) σ := by
  simp [caInstance, Fin.snoc_castSucc]

/-- Semantic characterization of a `Δ⁰ₖ` comprehension instance `deltaCAInstance φ ψ`: for all
parameters at which `φ` and `ψ` agree, the set defined by `φ` is coded in `M`. -/
@[simp] theorem satisfies_deltaCAInstance {n s : ℕ} (φ ψ : BareFormula L2 (n + 1) s) :
    M ⊨ deltaCAInstance φ ψ ↔
      ∀ (ρ : Fin n → N) (σ : Fin s → CodedSet M),
        (∀ x : N, φ.Realize M (Fin.snoc ρ x) σ ↔ ψ.Realize M (Fin.snoc ρ x) σ) →
        ∃ X : CodedSet M, ∀ x : N, x ∈ X ↔ φ.Realize M (Fin.snoc ρ x) σ := by
  simp [deltaCAInstance, Fin.snoc_castSucc]

/-- Semantic characterization of a separation instance `sepInstance φ₀ φ₁`: for all parameters
at which `φ₀` and `φ₁` are never simultaneously true, some coded set contains every `x`
satisfying `φ₀` and no `x` satisfying `φ₁`. -/
@[simp] theorem satisfies_sepInstance {n s : ℕ} (φ₀ φ₁ : BareFormula L2 (n + 1) s) :
    M ⊨ sepInstance φ₀ φ₁ ↔
      ∀ (ρ : Fin n → N) (σ : Fin s → CodedSet M),
        (¬ ∃ x : N, φ₀.Realize M (Fin.snoc ρ x) σ ∧ φ₁.Realize M (Fin.snoc ρ x) σ) →
        ∃ X : CodedSet M, ∀ x : N,
          (φ₀.Realize M (Fin.snoc ρ x) σ → x ∈ X) ∧ (φ₁.Realize M (Fin.snoc ρ x) σ → x ∉ X) := by
  simp [sepInstance, Fin.snoc_castSucc]

/-- Semantic characterization of a bounding instance `boundInstance φ`: for all parameters and
all `z`, if every `x < z` has a witness `y` with `φ(x, y)`, then the witnesses can be chosen
below a common bound `w`. -/
@[simp] theorem satisfies_boundInstance {n s : ℕ} (φ : BareFormula L2 (n + 2) s) :
    M ⊨ boundInstance φ ↔
      ∀ (ρ : Fin n → N) (σ : Fin s → CodedSet M) (z : N),
        (∀ x : N, L2.lt x z → ∃ y : N, φ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ) →
        ∃ w : N, ∀ x : N, L2.lt x z →
          ∃ y : N, L2.lt y w ∧ φ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ := by
  simp [boundInstance, BoundedFormula.realize_substBoundN_snoc_snoc,
    -BoundedFormula.realize_substBoundN, Fin.snoc_castSucc]

end Schemes

end TauCeti.SecondOrder.Model

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

/-- The `Σ⁰ₖ` induction schemes increase with `k`. -/
theorem sigma0kInd_mono {k k' : ℕ} (hk : k ≤ k') : sigma0kInd k ⊆ sigma0kInd k' :=
  fun _ ⟨n, s, φ, hφ, hσ⟩ => ⟨n, s, φ, hφ.of_le hk, hσ⟩

/-- The `Π⁰ₖ` induction schemes increase with `k`. -/
theorem pi0kInd_mono {k k' : ℕ} (hk : k ≤ k') : pi0kInd k ⊆ pi0kInd k' :=
  fun _ ⟨n, s, φ, hφ, hσ⟩ => ⟨n, s, φ, hφ.of_le hk, hσ⟩

/-- At level `0`, `Π⁰₀` and `Σ⁰₀` induction are literally the same theory. -/
@[simp] theorem pi0kInd_zero_eq_sigma0kInd_zero : pi0kInd 0 = sigma0kInd 0 := by
  ext τ
  simp [mem_pi0kInd, mem_sigma0kInd, BoundedFormula.IsPi0, BoundedFormula.IsSigma0]

/-- Monotonicity of `boundScheme` in the formula class (on formulas of arity `n + 2`). -/
theorem boundScheme_mono {Γ Γ' : ∀ {n s : ℕ}, BareFormula L2 n s → Prop}
    (h : ∀ {n s : ℕ} {φ : BareFormula L2 (n + 2) s}, Γ φ → Γ' φ) :
    boundScheme Γ ⊆ boundScheme Γ' :=
  fun _ ⟨n, s, φ, hφ, hσ⟩ => ⟨n, s, φ, h hφ, hσ⟩

/-- The `Σ⁰ₖ` bounding schemes increase with `k`. -/
theorem sigma0kBound_mono {k k' : ℕ} (hk : k ≤ k') : sigma0kBound k ⊆ sigma0kBound k' :=
  boundScheme_mono fun h => h.of_le hk

/-- The `Π⁰ₖ` bounding schemes increase with `k`. -/
theorem pi0kBound_mono {k k' : ℕ} (hk : k ≤ k') : pi0kBound k ⊆ pi0kBound k' :=
  boundScheme_mono fun h => h.of_le hk

/-- At level `0`, `BΠ⁰₀` and `BΣ⁰₀` coincide because both classes are `Σ⁰₀`. -/
@[simp] theorem pi0kBound_zero_eq_sigma0kBound_zero : pi0kBound 0 = sigma0kBound 0 := by
  ext σ
  simp [pi0kBound, sigma0kBound, mem_boundScheme]

/-- Every `Π⁰ₖ` bounding instance is a `Σ⁰ₖ₊₁` bounding instance. -/
theorem pi0kBound_subset_sigma0kBound_succ (k : ℕ) : pi0kBound k ⊆ sigma0kBound (k + 1) :=
  boundScheme_mono fun h => .lift (by simpa using h)

/-- Every `Σ⁰ₖ` bounding instance is a `Π⁰ₖ₊₁` bounding instance. -/
theorem sigma0kBound_subset_pi0kBound_succ (k : ℕ) : sigma0kBound k ⊆ pi0kBound (k + 1) :=
  boundScheme_mono fun h => .lift (by simpa using h)

/-- The `Δ⁰ₖ` comprehension schemes increase with `k`. -/
theorem delta0kCA_mono {k k' : ℕ} (hk : k ≤ k') : delta0kCA k ⊆ delta0kCA k' :=
  fun _ ⟨n, s, φ, ψ, hφ, hψ, hσ⟩ => ⟨n, s, φ, ψ, hφ.of_le hk, hψ.of_le hk, hσ⟩

/-- The `Σ⁰ₖ` comprehension schemes increase with `k`. -/
theorem sigma0kCA_mono {k k' : ℕ} (hk : k ≤ k') : sigma0kCA k ⊆ sigma0kCA k' :=
  fun _ ⟨n, s, φ, hφ, hσ⟩ => ⟨n, s, φ, hφ.of_le hk, hσ⟩

/-- Every `Σ⁰ₖ` comprehension scheme is part of arithmetical comprehension. -/
theorem sigma0kCA_subset_arithCA (k : ℕ) : sigma0kCA k ⊆ arithCA :=
  fun _ ⟨n, s, φ, hφ, hσ⟩ => ⟨n, s, φ, hφ.isSetQF, hσ⟩

section Relations

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- `Δ⁰ₖ` comprehension implies `Σ⁰₀` comprehension, for every `k`. -/
theorem models_sigma0kCA_zero_of_models_delta0kCA {k : ℕ} (h : M ⊨ delta0kCA k) :
    M ⊨ sigma0kCA 0 := by
  refine models_sigma0kCA_iff.mpr fun n s φ hφ => ?_
  -- A `Σ⁰₀` formula is both `Σ⁰ₖ` and `Π⁰ₖ`, so `Δ⁰ₖ` comprehension applies to it.
  have h₀ : φ.IsSigma00 := BoundedFormula.isArithLevel_zero_iff.mp hφ
  have hca := (M.satisfies_deltaCAInstance φ φ).mp
    (models_delta0kCA_iff.mp h n s φ φ (.of_isSigma00 h₀) (.of_isSigma00 h₀))
  exact (M.satisfies_caInstance φ).mpr fun ρ σ => hca ρ σ fun _ => Iff.rfl

/-- Every model of `RCA₀` satisfies `Σ⁰₀` comprehension [S, II.1.5]. -/
theorem models_sigma0kCA_zero_of_models_RCA0 (hM : M ⊨ RCA0) : M ⊨ sigma0kCA 0 :=
  models_sigma0kCA_zero_of_models_delta0kCA (models_RCA0_iff.mp hM).2.2

/-- In any model of `Σ⁰₀` comprehension, coded sets are closed under binary intersection. -/
theorem exists_inter_codedSet (hCA : M ⊨ sigma0kCA 0) (A B : CodedSet M) :
    ∃ Y : CodedSet M, ∀ i : N, i ∈ Y ↔ i ∈ A ∧ i ∈ B := by
  let φ : BareFormula L2 1 2 := .bdMem (&0) 0 ⊓ .bdMem (&0) 1
  obtain ⟨Y, hY⟩ := (M.satisfies_caInstance φ).mp
    (models_sigma0kCA_iff.mp hCA 0 2 φ (.of_isSigma00 (by simp [φ]))) Fin.elim0 ![A, B]
  exact ⟨Y, fun i => by simpa [φ, Fin.snoc_zero] using hY i⟩

/-- In any model of `Σ⁰₀` comprehension, coded sets are closed under complementation. -/
theorem exists_compl_codedSet (hCA : M ⊨ sigma0kCA 0) (A : CodedSet M) :
    ∃ Y : CodedSet M, ∀ i : N, i ∈ Y ↔ i ∉ A := by
  let φ : BareFormula L2 1 1 := ∼(.bdMem (&0) 0)
  obtain ⟨Y, hY⟩ := (M.satisfies_caInstance φ).mp
    (models_sigma0kCA_iff.mp hCA 0 1 φ (.of_isSigma00 (by simp [φ]))) Fin.elim0 ![A]
  exact ⟨Y, fun i => by simpa [φ, Fin.snoc_zero] using hY i⟩

/-- If every `r`-bounded initial segment `{i | r i b ∧ P i}` of a predicate `P` is a coded set,
then for every `r`-bounded coded set `F` the subset `{i ∈ F | P i}` is a coded set under `Σ⁰₀`
comprehension. -/
theorem exists_codedSet_subset_of_bounded (hCA : M ⊨ sigma0kCA 0) {r : N → N → Prop}
    (F : CodedSet M) (hF : Set.Bounded r (F : Set N)) {P : N → Prop}
    (hP : ∀ b : N, ∃ Z : CodedSet M, ∀ i : N, i ∈ Z ↔ r i b ∧ P i) :
    ∃ Y : CodedSet M, ∀ i : N, i ∈ Y ↔ i ∈ F ∧ P i := by
  obtain ⟨b, hb⟩ := hF
  obtain ⟨Z, hZ⟩ := hP b
  obtain ⟨Y, hY⟩ := exists_inter_codedSet hCA F Z
  exact ⟨Y, fun i => (hY i).trans (and_congr_right fun hi => by rw [hZ i]; simp [hb i hi])⟩

/-- The full carrier `Set.univ` is coded in any model of `Σ⁰₀` comprehension. -/
theorem univ_mem_sets (hCA : M ⊨ sigma0kCA 0) : (Set.univ : Set N) ∈ M.sets := by
  let φ : BareFormula L2 1 0 := ⊤
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨U, hU⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 0 0 φ hφ) Fin.elim0 Fin.elim0
  have heq : (U : Set N) = Set.univ := Set.ext fun x => by simpa [φ] using hU x
  exact heq ▸ U.coe_mem_sets

/-- The universal coded set `N` in a model of `Σ⁰₀` comprehension. -/
def codedUniv (hCA : M ⊨ sigma0kCA 0) : CodedSet M :=
  ⟨Set.univ, univ_mem_sets hCA⟩

@[simp] theorem coe_codedUniv (hCA : M ⊨ sigma0kCA 0) : (codedUniv hCA : Set N) = Set.univ :=
  (rfl)

@[simp] theorem mem_codedUniv (hCA : M ⊨ sigma0kCA 0) (x : N) : x ∈ codedUniv hCA := by
  rw [codedUniv, CodedSet.mem_mk]
  exact Set.mem_univ x

/-- Induction along a `Σ⁰ₖ` formula in a model of `Σ⁰ₖ` induction, for a predicate `P` on `N`
that the formula defines with number parameters `ρ` and set parameters `σ`: if `P 0` holds and
`P` is preserved by successor, then `P` holds everywhere. -/
theorem induction_of_models_sigma0kInd {k : ℕ} (hI : M ⊨ sigma0kInd k) {n s : ℕ}
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 k) (ρ : Fin n → N)
    (σ : Fin s → CodedSet M) {P : N → Prop} (hP : ∀ x, φ.Realize M (Fin.snoc ρ x) σ ↔ P x)
    (h0 : P L2.zero) (hs : ∀ x, P x → P (L2.add x L2.one)) : ∀ x, P x := by
  have h := (M.satisfies_indInstance φ).mp (models_sigma0kInd_iff.mp hI n s φ hφ) ρ σ
  simp only [hP] at h
  exact h h0 hs

/-- Induction along a `Π⁰ₖ` formula in a model of `Π⁰ₖ` induction, mirroring
`induction_of_models_sigma0kInd`. -/
theorem induction_of_models_pi0kInd {k : ℕ} (hI : M ⊨ pi0kInd k) {n s : ℕ}
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsPi0 k) (ρ : Fin n → N)
    (σ : Fin s → CodedSet M) {P : N → Prop} (hP : ∀ x, φ.Realize M (Fin.snoc ρ x) σ ↔ P x)
    (h0 : P L2.zero) (hs : ∀ x, P x → P (L2.add x L2.one)) : ∀ x, P x := by
  have h := (M.satisfies_indInstance φ).mp (models_pi0kInd_iff.mp hI n s φ hφ) ρ σ
  simp only [hP] at h
  exact h h0 hs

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

/-- Helper: bounding principle for arbitrary open `IsArithLevel b k` formulas, derived from
`boundScheme (fun φ => φ.IsArithLevel b k)` by abstracting the finitely many occurring free
number and set variables into leading parameters. -/
private theorem bounding_of_models_isArithLevel {α β : Type*} {b : Bool} {k n s : ℕ}
    (hBk : M ⊨ boundScheme (fun φ => φ.IsArithLevel b k))
    {ψ : BoundedFormula L2 α β (n + 2) s} (hψ : ψ.IsArithLevel b k)
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (z : N)
    (hz : ∀ x : N, L2.lt x z → ∃ y : N, ψ.Realize M v (Fin.snoc (Fin.snoc xs x) y) V Xs) :
    ∃ w : N, ∀ x : N, L2.lt x z →
      ∃ y : N, L2.lt y w ∧ ψ.Realize M v (Fin.snoc (Fin.snoc xs x) y) V Xs := by
  classical
  let eN := ψ.freeVarN.equivFin
  let eS := ψ.freeVarS.equivFin
  let dN : N := Classical.choice M.nonempty_carrier
  let dS : CodedSet M := Classical.choice inferInstance
  let f : α → Fin (ψ.freeVarN.card + 1) := fun a =>
    if h : a ∈ ψ.freeVarN then (eN ⟨a, h⟩).castSucc else Fin.last _
  let g : β → Fin (ψ.freeVarS.card + 1) := fun c =>
    if h : c ∈ ψ.freeVarS then (eS ⟨c, h⟩).castSucc else Fin.last _
  let v₀ : Fin (ψ.freeVarN.card + 1) → N := Fin.snoc (fun i => v (eN.symm i).val) dN
  let V₀ : Fin (ψ.freeVarS.card + 1) → CodedSet M := Fin.snoc (fun i => V (eS.symm i).val) dS
  have hcongr : ∀ ys : Fin (n + 2) → N,
      (ψ.relabel f g).Realize M v₀ ys V₀ Xs ↔ ψ.Realize M v ys V Xs := by
    intro ys
    rw [BoundedFormula.realize_relabel]
    refine BoundedFormula.realize_congr_freeVars (fun a ha => ?_) (fun c hc => ?_)
    · have ha' : a ∈ ψ.freeVarN := Finset.mem_coe.mp ha
      simp [Function.comp_apply, f, ha', v₀]
    · have hc' : c ∈ ψ.freeVarS := Finset.mem_coe.mp hc
      simp [Function.comp_apply, g, hc', V₀]
  let ψ₀ : BareFormula L2 ((ψ.freeVarN.card + 1 + n) + 2) (ψ.freeVarS.card + 1 + s) :=
    (ψ.relabel f g).bindFree
  have hψ₀ : ψ₀.IsArithLevel b k := (hψ.relabel f g).bindFree
  have hreal : ∀ x y : N,
      ψ₀.Realize M (Fin.snoc (Fin.snoc (Fin.append v₀ xs) x) y) (Fin.append V₀ Xs) ↔
        ψ.Realize M v (Fin.snoc (Fin.snoc xs x) y) V Xs := fun x y => by
    have hsnoc : Fin.snoc (Fin.snoc (Fin.append v₀ xs) x) y =
        Fin.append v₀ (Fin.snoc (Fin.snoc xs x) y) := by
      simp [Fin.append_snoc]
    rw [hsnoc]
    exact (BoundedFormula.realize_bindFree (ψ.relabel f g)).trans (hcongr _)
  exact exists_bound_of_models_boundScheme hBk ψ₀ hψ₀
    (Fin.append v₀ xs) (Fin.append V₀ Xs) hreal z hz

/-- Bounding principle for arbitrary open `Σ⁰ₖ` formulas, derived from `sigma0kBound k` by
abstracting the finitely many occurring free number and set variables into leading parameters. -/
theorem bounding_of_models_sigma0kBound {α β : Type*} {k n s : ℕ} (hBk : M ⊨ sigma0kBound k)
    {ψ : BoundedFormula L2 α β (n + 2) s} (hψ : ψ.IsSigma0 k)
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (z : N)
    (hz : ∀ x : N, L2.lt x z → ∃ y : N, ψ.Realize M v (Fin.snoc (Fin.snoc xs x) y) V Xs) :
    ∃ w : N, ∀ x : N, L2.lt x z →
      ∃ y : N, L2.lt y w ∧ ψ.Realize M v (Fin.snoc (Fin.snoc xs x) y) V Xs :=
  bounding_of_models_isArithLevel hBk hψ z hz

/-- Bounding principle for arbitrary open `Π⁰ₖ` formulas, derived from `pi0kBound k` by
abstracting the finitely many occurring free number and set variables into leading parameters. -/
theorem bounding_of_models_pi0kBound {α β : Type*} {k n s : ℕ} (hBk : M ⊨ pi0kBound k)
    {ψ : BoundedFormula L2 α β (n + 2) s} (hψ : ψ.IsPi0 k)
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (z : N)
    (hz : ∀ x : N, L2.lt x z → ∃ y : N, ψ.Realize M v (Fin.snoc (Fin.snoc xs x) y) V Xs) :
    ∃ w : N, ∀ x : N, L2.lt x z →
      ∃ y : N, L2.lt y w ∧ ψ.Realize M v (Fin.snoc (Fin.snoc xs x) y) V Xs :=
  bounding_of_models_isArithLevel hBk hψ z hz

/-- Every model of `RCA₀` satisfies `Σ⁰₀` induction. -/
theorem models_sigma0kInd_zero_of_models_RCA0 (hM : M ⊨ RCA0) : M ⊨ sigma0kInd 0 :=
  (models_RCA0_iff.mp hM).2.1.mono (sigma0kInd_mono zero_le_one)

/-- `Σ⁰ₖ` induction implies the second-order induction axiom `setInd`, for every `k`. -/
theorem models_setInd_of_models_sigma0kInd {k : ℕ} (h : M ⊨ sigma0kInd k) : M ⊨ setInd := by
  -- `setInd` is the `Σ⁰₀` induction instance for `x ∈ X` with set parameter `X`.
  let φ : BareFormula L2 1 1 := BoundedFormula.bdMem (&(Fin.last 0)) 0
  have hφ : φ.IsSigma0 k := .of_isSigma00 (by simp [φ])
  have hind := (M.satisfies_indInstance φ).mp (models_sigma0kInd_iff.mp h 0 1 φ hφ)
  refine (M.satisfies_setInd).mpr fun X h0 hs x => ?_
  simpa [φ, Fin.snoc_zero] using hind Fin.elim0 ![X] (by simpa [φ, Fin.snoc_zero] using h0)
    (by simpa [φ, Fin.snoc_zero] using hs) x

/-- Every model of `RCA₀` satisfies the second-order induction axiom `setInd` [S, II.1.5]. -/
theorem models_setInd_of_models_RCA0 (hM : M ⊨ RCA0) : M ⊨ setInd :=
  models_setInd_of_models_sigma0kInd (models_RCA0_iff.mp hM).2.1

/-- In a model of `setInd`, the comprehension instance of a formula implies its induction
instance. In particular every model of `ACA₀` satisfies the induction instance of every
arithmetical formula [S, III.1]. -/
theorem satisfies_indInstance_of_satisfies_caInstance (hInd : M ⊨ setInd) {n s : ℕ}
    {φ : BareFormula L2 (n + 1) s} (hCA : M ⊨ caInstance φ) : M ⊨ indInstance φ := by
  -- Comprehension turns `φ` into a coded set, to which `setInd` applies.
  refine (M.satisfies_indInstance φ).mpr fun ρ σ h0 hs x => ?_
  obtain ⟨X, hX⟩ := (M.satisfies_caInstance φ).mp hCA ρ σ
  exact (hX x).mp <| (M.satisfies_setInd).mp hInd X ((hX _).mpr h0)
    (fun y hy => (hX _).mpr (hs y ((hX y).mp hy))) x

/-- In a model of `setInd`, `Σ⁰ₖ` comprehension implies `Σ⁰ₖ` induction, for every `k`. -/
theorem models_sigma0kInd_of_models_sigma0kCA (hInd : M ⊨ setInd) {k : ℕ}
    (hCA : M ⊨ sigma0kCA k) : M ⊨ sigma0kInd k :=
  models_sigma0kInd_iff.mpr fun n s φ hφ =>
    satisfies_indInstance_of_satisfies_caInstance hInd (models_sigma0kCA_iff.mp hCA n s φ hφ)

/-- The comprehension instance of a formula `φ` implies the `Δ⁰ₖ` comprehension instance of `φ`
and any `ψ`. -/
theorem satisfies_deltaCAInstance_of_satisfies_caInstance {n s : ℕ}
    {φ : BareFormula L2 (n + 1) s} (ψ : BareFormula L2 (n + 1) s) (h : M ⊨ caInstance φ) :
    M ⊨ deltaCAInstance φ ψ :=
  (M.satisfies_deltaCAInstance φ ψ).mpr fun ρ σ _ => (M.satisfies_caInstance φ).mp h ρ σ

/-- `Σ⁰ₖ` comprehension implies `Δ⁰ₖ` comprehension, for every `k`. -/
theorem models_delta0kCA_of_models_sigma0kCA {k : ℕ} (h : M ⊨ sigma0kCA k) : M ⊨ delta0kCA k :=
  models_delta0kCA_iff.mpr fun n s φ ψ hφ _ =>
    satisfies_deltaCAInstance_of_satisfies_caInstance ψ (models_sigma0kCA_iff.mp h n s φ hφ)

/-- Arithmetical comprehension implies `Δ⁰ₖ` comprehension, for every `k`. -/
theorem models_delta0kCA_of_models_arithCA (k : ℕ) (h : M ⊨ arithCA) : M ⊨ delta0kCA k :=
  models_delta0kCA_of_models_sigma0kCA (h.mono (sigma0kCA_subset_arithCA k))

/-- The comprehension instance of a formula `φ₀` implies the separation instance of `φ₀` and
any `φ₁`: the set defined by `φ₀` separates. -/
theorem satisfies_sepInstance_of_satisfies_caInstance {n s : ℕ}
    {φ₀ : BareFormula L2 (n + 1) s} (φ₁ : BareFormula L2 (n + 1) s) (h : M ⊨ caInstance φ₀) :
    M ⊨ sepInstance φ₀ φ₁ :=
  (M.satisfies_sepInstance φ₀ φ₁).mpr fun ρ σ hdisj => by
    obtain ⟨X, hX⟩ := (M.satisfies_caInstance φ₀).mp h ρ σ
    exact ⟨X, fun x => ⟨(hX x).mpr, fun h₁ h₀ => hdisj ⟨x, (hX x).mp h₀, h₁⟩⟩⟩

/-- Arithmetical comprehension implies `Σ⁰₁` separation. -/
theorem models_sigma01Sep_of_models_arithCA (h : M ⊨ arithCA) : M ⊨ sigma01Sep :=
  models_sigma01Sep_iff.mpr fun n s φ₀ φ₁ h₀ _ =>
    satisfies_sepInstance_of_satisfies_caInstance φ₁
      (models_arithCA_iff.mp h n s φ₀ h₀.isSetQF)

/-- Arithmetical comprehension implies `Π⁰₁` separation. -/
theorem models_pi01Sep_of_models_arithCA (h : M ⊨ arithCA) : M ⊨ pi01Sep :=
  models_pi01Sep_iff.mpr fun n s φ₀ φ₁ h₀ _ =>
    satisfies_sepInstance_of_satisfies_caInstance φ₁
      (models_arithCA_iff.mp h n s φ₀ h₀.isSetQF)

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

/-- Every model of `ACA₀` is a model of `RCA₀` [S, III.1]. -/
theorem models_RCA0_of_models_ACA0 (hM : M ⊨ ACA0) : M ⊨ RCA0 := by
  obtain ⟨hBasic, hInd, hCA⟩ := models_ACA0_iff.mp hM
  refine models_RCA0_iff.mpr ⟨hBasic, ?_, models_delta0kCA_of_models_arithCA 1 hCA⟩
  exact models_sigma0kInd_iff.mpr fun n s φ hφ =>
    satisfies_indInstance_of_satisfies_caInstance hInd
      (models_arithCA_iff.mp hCA n s φ hφ.isSetQF)

end Relations

/-- `ACA₀` semantically entails `RCA₀ ∪ sigma01Sep`. -/
theorem ACA0_entailsTheory_RCA0_union_sigma01Sep :
    ACA0.EntailsTheory (RCA0 ∪ sigma01Sep) :=
  Theory.entailsTheory_def.mpr fun _ _ _ hM =>
    (models_RCA0_of_models_ACA0 hM).union
      (models_sigma01Sep_of_models_arithCA (models_ACA0_iff.mp hM).2.2)

end TauCeti.SecondOrderArithmetic
