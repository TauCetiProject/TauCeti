/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Pairing
public import TauCeti.SecondOrderArithmetic.Syntax.Prenex
import TauCeti.ModelTheory.Semantics

/-!
# `Π⁰ₖ` induction, minimization, and `Σ⁰ₖ` bounding in models of `RCA₀`

This file proves the induction equivalences, least-number principles, bounding (collection)
schemes, and bounded-quantifier closure properties for arithmetical formulas in models of
`basicAxioms` and `Σ⁰ₖ` induction, together with their `RCA₀` specializations:

* `TauCeti.SecondOrder.BoundedFormula.contractPair` and `contractExN`: contraction of leading
  existential number-quantifier blocks into a single existential quantifier over a `Π⁰ₖ` matrix
  via the quadratic pairing map `L2.pair`, with an explicit `Σ⁰₀` pair-decoding guard so
  non-pairs cannot satisfy the universal clause vacuously.
* `TauCeti.SecondOrder.BoundedFormula.boundAllLtN` and `boundExLtN`: syntactic closure of `Σ⁰ₖ`
  under bounded universal quantification (and dually `Π⁰ₖ` under bounded existential
  quantification), equivalent to `L2.allLtN` (and `L2.exLtN`) in any model of `basicAxioms`,
  `Σ⁰₀` induction, and `BΣ⁰ₖ`.
* `TauCeti.SecondOrderArithmetic.models_pi0kInd_iff_models_sigma0kInd` and `models_pi01Ind`:
  equivalence of `Π⁰ₖ` and `Σ⁰ₖ` induction over `basicAxioms`, and in particular `M ⊨ pi0kInd 1`
  for every `M ⊨ RCA0`.
* `TauCeti.SecondOrderArithmetic.exists_least_of_models_sigma0kInd`, `exists_least_sigma01`,
  `exists_least_pi0_of_models_sigma0kInd`, and `exists_least_pi01`: `Σ⁰ₖ` and `Π⁰ₖ` minimization.
* `TauCeti.SecondOrderArithmetic.models_sigma0kBound_of_models_sigma0kInd`,
  `models_sigma0kBound_zero_of_models_sigma0kInd_one`, and `models_sigma01Bound`: derivation of
  the bounding scheme `BΣ⁰ₖ₊₁` from `basicAxioms` and `Σ⁰ₖ₊₁` induction, and hence
  `M ⊨ sigma0kBound 1` for every `M ⊨ RCA0`.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, Cor. II.3.10 and Ex. II.3.14.
* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, Thms. 6.1.2–6.1.3 and §6.1.5.
-/

public section

universe u' v' w

namespace TauCeti.SecondOrder.BoundedFormula

open FirstOrder.Language TauCeti.SecondOrderArithmetic
open scoped FirstOrder TauCeti.SecondOrder

section QuantifierCombinators

variable {α : Type u'} {β : Type v'}

/-- Bounded universal quantifier preserving `IsPi0 k` (using `L2.allLtN` at `k = 0` and
`prenexAllLtN` at `k + 1`). -/
def allLtNPi0 : (k : ℕ) → {n s : ℕ} → L2.Term (α ⊕ Fin n) →
    BoundedFormula L2 α β (n + 1) s → BoundedFormula L2 α β n s
  | 0, _, _, t, φ => L2.allLtN t φ
  | k + 1, _, _, t, φ => prenexAllLtN k t φ

@[simp] theorem allLtNPi0_zero {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    allLtNPi0 0 t φ = L2.allLtN t φ :=
  (rfl)

@[simp] theorem allLtNPi0_succ (k : ℕ) {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    allLtNPi0 (k + 1) t φ = prenexAllLtN k t φ :=
  (rfl)

/-- Semantic characterization of `allLtNPi0 k t φ`. -/
@[simp] theorem realize_allLtNPi0 {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (k : ℕ) {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M}
    {Xs : Fin s → CodedSet M} (t : L2.Term (α ⊕ Fin n)) (φ : BoundedFormula L2 α β (n + 1) s) :
    (allLtNPi0 k t φ).Realize M v xs V Xs ↔
      ∀ x : N, L2.lt x (t.realize (Sum.elim v xs)) → φ.Realize M v (Fin.snoc xs x) V Xs := by
  cases k <;> simp [allLtNPi0]

/-- `allLtNPi0 k t` preserves membership in `IsPi0 k`. -/
theorem IsArithLevel.allLtNPi0 {k n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsPi0 k) :
    (allLtNPi0 k t φ).IsPi0 k := by
  cases k with
  | zero => exact .sigma00 (.allLtN t (isArithLevel_zero_iff.mp hφ))
  | succ _ => exact hφ.prenexAllLtN t

/-- Contract two adjacent bound number variables `(x, y)` of `ψ` into a single variable `p`
representing `L2.pair x y`, using an explicit `Σ⁰₀` pair-decoding guard so non-pairs do not
satisfy the universal clause vacuously, while preserving `IsPi0 k`. -/
def contractPair (k : ℕ) {n s : ℕ} (ψ : BoundedFormula L2 α β (n + 2) s) :
    BoundedFormula L2 α β (n + 1) s :=
  let p3 : L2.Term (α ⊕ Fin (n + 3)) := &((Fin.last n).castSucc.castSucc)
  let x3 : L2.Term (α ⊕ Fin (n + 3)) := &((Fin.last (n + 1)).castSucc)
  let y3 : L2.Term (α ⊕ Fin (n + 3)) := &(Fin.last (n + 2))
  let eqPair : BoundedFormula L2 α β (n + 3) s := p3 =' L2.pairTerm x3 y3
  let ψ3 : BoundedFormula L2 α β (n + 3) s :=
    ψ.substBoundN (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc)) x3) y3)
  let guard : BoundedFormula L2 α β (n + 1) s :=
    L2.exLtN (&(Fin.last n) + 1) (L2.exLtN (&((Fin.last n).castSucc) + 1) eqPair)
  let body : BoundedFormula L2 α β (n + 1) s :=
    allLtNPi0 k (&(Fin.last n) + 1)
      (allLtNPi0 k (&((Fin.last n).castSucc) + 1) (prenexImp false k eqPair ψ3))
  prenexInf false k guard body

/-- `contractPair k` preserves membership in `IsPi0 k`. -/
theorem IsArithLevel.contractPair {k n s : ℕ} {ψ : BoundedFormula L2 α β (n + 2) s}
    (hψ : ψ.IsPi0 k) : (contractPair k ψ).IsPi0 k := by
  have heq : ∀ {m : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin m)),
      (t₁ =' t₂ : BoundedFormula L2 α β m s).IsSigma00 := fun _ _ => isSigma00_equal _ _
  refine (IsArithLevel.of_isSigma00 (by simp [heq])).prenexInf ?_
  refine IsArithLevel.allLtNPi0 _ (IsArithLevel.allLtNPi0 _ ?_)
  exact (IsArithLevel.of_isSigma00 (heq _ _)).prenexImp (hψ.substBoundN _)

/-- Semantic characterization of `contractPair k ψ` in any model of `basicAxioms` and `Σ⁰₀`
induction. -/
theorem realize_contractPair {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (k : ℕ) {n s : ℕ}
    {v : α → N} {xs : Fin n → N} {p : N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (ψ : BoundedFormula L2 α β (n + 2) s) :
    (contractPair k ψ).Realize M v (Fin.snoc xs p) V Xs ↔
      ∃ x y : N, p = L2.pair x y ∧ ψ.Realize M v (Fin.snoc (Fin.snoc xs x) y) V Xs := by
  simp only [contractPair, realize_prenexInf, L2.realize_exLtN, realize_allLtNPi0,
    realize_prenexImp, realize_equal, L2.realize_pairTerm, L2.realize_add, L2.realize_one,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    realize_substBoundN_snoc_snoc]
  constructor
  · rintro ⟨⟨x, hx, y, hy, hpair⟩, hall⟩
    exact ⟨x, y, hpair, hall x hx y hy hpair⟩
  · rintro ⟨x, y, rfl, hψ⟩
    refine ⟨⟨x, (L2.lt_add_one_iff hB).mpr (L2.left_le_pair hB hI x y),
      y, (L2.lt_add_one_iff hB).mpr (L2.right_le_pair hB hI x y), rfl⟩, ?_⟩
    intro x' _ y' _ heq
    obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp heq.symm
    exact hψ

/-- Existentially quantifying the contracted variable recovers `∃ x y, ψ(xs, x, y)` in any model
of `basicAxioms` and `Σ⁰₀` induction. -/
theorem realize_exN_contractPair {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (k : ℕ) {n s : ℕ}
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (ψ : BoundedFormula L2 α β (n + 2) s) :
    (∃ⁿ (contractPair k ψ)).Realize M v xs V Xs ↔
      ∃ x y : N, ψ.Realize M v (Fin.snoc (Fin.snoc xs x) y) V Xs := by
  simp only [realize_exN, realize_contractPair hB hI]
  exact ⟨fun ⟨_, x, y, _, h⟩ => ⟨x, y, h⟩, fun ⟨x, y, h⟩ => ⟨L2.pair x y, x, y, rfl, h⟩⟩

/-- Contract any leading block of unbounded existential number quantifiers of `φ` into a single
`Π⁰ₖ` matrix so `∃ⁿ (contractExN k φ)` is equivalent to `φ` in every model of `basicAxioms` and
`sigma0kInd 0`. -/
def contractExN (k : ℕ) :
    {n s : ℕ} → BoundedFormula L2 α β n s → BoundedFormula L2 α β (n + 1) s
  | _, _, φ@(.imp (.allN (.imp ψ .falsum)) .falsum) =>
    if φ.IsSigma00 then φ.liftN
    else contractPair k (contractExN k ψ)
  | _, _, φ => φ.liftN
termination_by _ _ φ => sizeOf φ

/-- On a `Σ⁰₀` formula, `contractExN k` simply weakens bound number variables. -/
@[simp] theorem contractExN_of_isSigma00 (k : ℕ) {n s : ℕ}
    {φ : BoundedFormula L2 α β n s} (h : φ.IsSigma00) :
    contractExN k φ = φ.liftN := by
  unfold contractExN
  split <;> simp [h]

/-- On a non-`Σ⁰₀` existential formula `∃ⁿ ψ`, `contractExN k` recurses and contracts pairs. -/
@[simp] theorem contractExN_exN_of_not_isSigma00 (k : ℕ) {n s : ℕ}
    {ψ : BoundedFormula L2 α β (n + 1) s} (h : ¬ (∃ⁿ ψ).IsSigma00) :
    contractExN k (∃ⁿ ψ) = contractPair k (contractExN k ψ) := by
  conv_lhs => rw [exN_eq_imp_allN]; unfold contractExN
  simp [← exN_eq_imp_allN, h]

/-- On a formula not of the form `∃ⁿ ψ`, `contractExN k` simply weakens bound number variables. -/
theorem contractExN_of_ne_exN (k : ℕ) {n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (hne : ∀ ψ, φ ≠ ∃ⁿ ψ) :
    contractExN k φ = φ.liftN := by
  unfold contractExN
  split
  · exact absurd rfl (hne _)
  · rfl

private theorem exNInduction {P : ∀ {n s : ℕ}, BoundedFormula L2 α β n s → Prop}
    (sigma00 : ∀ {n s : ℕ} {φ : BoundedFormula L2 α β n s}, φ.IsSigma00 → P φ)
    (exN : ∀ {n s : ℕ} {ψ : BoundedFormula L2 α β (n + 1) s},
      ¬ (∃ⁿ ψ).IsSigma00 → P ψ → P (∃ⁿ ψ))
    (other : ∀ {n s : ℕ} {φ : BoundedFormula L2 α β n s},
      ¬ φ.IsSigma00 → (∀ ψ, φ ≠ ∃ⁿ ψ) → P φ)
    {n s : ℕ} (φ : BoundedFormula L2 α β n s) : P φ := by
  by_cases hsig : φ.IsSigma00
  · exact sigma00 hsig
  · by_cases hex : ∃ ψ, φ = ∃ⁿ ψ
    · obtain ⟨ψ, hψ⟩ := hex
      have hlt : sizeOf ψ < sizeOf φ := hψ ▸ sizeOf_lt_sizeOf_exN ψ
      subst hψ
      exact exN hsig (exNInduction sigma00 exN other ψ)
    · push Not at hex
      exact other hsig hex
termination_by sizeOf φ

/-- `contractExN k` maps any `Σ⁰_{k+1}` formula to a `Π⁰ₖ` formula. -/
theorem IsArithLevel.contractExN {k n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (hφ : φ.IsSigma0 (k + 1)) : (contractExN k φ).IsPi0 k := by
  induction φ using exNInduction with
  | sigma00 hsig =>
    rw [contractExN_of_isSigma00 k hsig]
    exact .of_isSigma00 hsig.liftN
  | exN hsig ih =>
    rw [contractExN_exN_of_not_isSigma00 k hsig]
    exact (ih (isArithLevel_of_exN hφ)).contractPair
  | other _ hex =>
    rw [contractExN_of_ne_exN k hex]
    exact (isArithLevel_false_of_not_exN hφ hex).liftN

/-- In any model of `basicAxioms` and `Σ⁰₀` induction, `∃ⁿ (contractExN k φ)` is semantically
equivalent to `φ`. -/
theorem realize_exN_contractExN {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) (k : ℕ) {n s : ℕ}
    {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (φ : BoundedFormula L2 α β n s) :
    (∃ⁿ (contractExN k φ)).Realize M v xs V Xs ↔ φ.Realize M v xs V Xs := by
  have : Nonempty N := M.nonempty_carrier
  induction φ using exNInduction generalizing v V with
  | sigma00 hsig =>
    rw [contractExN_of_isSigma00 k hsig]
    simp
  | exN hsig ih =>
    rw [contractExN_exN_of_not_isSigma00 k hsig, realize_exN_contractPair hB hI]
    simp only [realize_exN]
    refine exists_congr fun x => ?_
    simpa [realize_exN] using ih (xs := Fin.snoc xs x)
  | other _ hex =>
    rw [contractExN_of_ne_exN k hex]
    simp

/-- Syntactic closure of `Σ⁰ₖ` under bounded universal quantification `(∀ x < t) φ`: produces a
`Σ⁰ₖ` formula equivalent to `L2.allLtN t φ` in every model of `basicAxioms`, `sigma0kInd 0`,
and `sigma0kBound k` (for `k ≥ 1`; unconditionally equal to `L2.allLtN t φ` at `k = 0`). -/
def boundAllLtN : (k : ℕ) → {n s : ℕ} → L2.Term (α ⊕ Fin n) →
    BoundedFormula L2 α β (n + 1) s → BoundedFormula L2 α β n s
  | 0, _, _, t, φ => L2.allLtN t φ
  | k + 1, n, s, t, φ =>
    let ψ : BoundedFormula L2 α β (n + 2) s := contractExN k φ
    let ψ' : BoundedFormula L2 α β (n + 3) s :=
      ψ.substBoundN (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc))
        (&((Fin.last (n + 1)).castSucc))) (&(Fin.last (n + 2))))
    let exY : BoundedFormula L2 α β (n + 2) s :=
      (boundAllLtN k (&((Fin.last n).castSucc)) ψ'.pushNot).pushNot
    ∃ⁿ (allLtNPi0 k (t.liftAt 1 n) exY)

/-- Syntactic closure of `Π⁰ₖ` under bounded existential quantification `(∃ x < t) φ`, defined
by duality as `(boundAllLtN k t φ.pushNot).pushNot`. -/
def boundExLtN (k : ℕ) {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) : BoundedFormula L2 α β n s :=
  (boundAllLtN k t φ.pushNot).pushNot

@[simp] theorem boundAllLtN_zero {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    boundAllLtN 0 t φ = L2.allLtN t φ :=
  (rfl)

theorem boundExLtN_def (k : ℕ) {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    boundExLtN k t φ = (boundAllLtN k t φ.pushNot).pushNot :=
  (rfl)

/-- `boundAllLtN k t` preserves membership in `IsSigma0 k`. -/
theorem IsArithLevel.boundAllLtN {k n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsSigma0 k) :
    (BoundedFormula.boundAllLtN k t φ).IsSigma0 k := by
  induction k generalizing n with
  | zero => exact .sigma00 (.allLtN t (isArithLevel_zero_iff.mp hφ))
  | succ k ih =>
    dsimp only [BoundedFormula.boundAllLtN]
    refine .exN (.lift (IsArithLevel.allLtNPi0 _ ?_))
    exact (ih _ ((hφ.contractExN.substBoundN _).pushNot)).pushNot

/-- `boundExLtN k t` preserves membership in `IsPi0 k`. -/
theorem IsArithLevel.boundExLtN {k n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    {φ : BoundedFormula L2 α β (n + 1) s} (hφ : φ.IsPi0 k) :
    (BoundedFormula.boundExLtN k t φ).IsPi0 k :=
  (IsArithLevel.boundAllLtN t hφ.pushNot).pushNot

/-- At level `0`, `boundAllLtN` realizes identically to `L2.allLtN`. -/
theorem realize_boundAllLtN_zero {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t : L2.Term (α ⊕ Fin n)) (φ : BoundedFormula L2 α β (n + 1) s) :
    (boundAllLtN 0 t φ).Realize M v xs V Xs ↔
      ∀ x : N, L2.lt x (t.realize (Sum.elim v xs)) → φ.Realize M v (Fin.snoc xs x) V Xs :=
  L2.realize_allLtN t φ

/-- At level `0`, `boundExLtN` realizes identically to `∃ x < t, φ(x)`. -/
@[simp] theorem realize_boundExLtN_zero {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (t : L2.Term (α ⊕ Fin n)) (φ : BoundedFormula L2 α β (n + 1) s) :
    (boundExLtN 0 t φ).Realize M v xs V Xs ↔
      ∃ x : N, L2.lt x (t.realize (Sum.elim v xs)) ∧ φ.Realize M v (Fin.snoc xs x) V Xs := by
  simp [boundExLtN_def]

/-- Helper: `boundAllLtN (k + 1) t φ` unfolds to `∃ⁿ (allLtNPi0 k (t.liftAt 1 n) ...)`. -/
private theorem boundAllLtN_succ_eq (k : ℕ) {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : BoundedFormula L2 α β (n + 1) s) :
    boundAllLtN (k + 1) t φ =
      ∃ⁿ (allLtNPi0 k (t.liftAt 1 n)
        (boundExLtN k (&((Fin.last n).castSucc))
          ((contractExN k φ).substBoundN
            (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc))
              (&((Fin.last (n + 1)).castSucc))) (&(Fin.last (n + 2))))))) :=
  (rfl)

/-- Semantic equivalence of `boundAllLtN (k + 1) t φ` and `(∀ x < t) φ` for `Σ⁰_{k+1}` formulas
in any model of `basicAxioms`, `Σ⁰₀` induction, and `BΣ⁰_{k+1}`. -/
theorem realize_boundAllLtN_succ {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) :
    ∀ {k n s : ℕ}, M ⊨ sigma0kBound (k + 1) →
      (t : L2.Term (Empty ⊕ Fin n)) → {φ : BareFormula L2 (n + 1) s} → φ.IsSigma0 (k + 1) →
      ∀ {xs : Fin n → N} {Xs : Fin s → CodedSet M},
      (boundAllLtN (k + 1) t φ).Realize M Empty.elim xs Empty.elim Xs ↔
        ∀ x : N, L2.lt x (t.realize (Sum.elim Empty.elim xs)) →
          BareFormula.Realize φ M (Fin.snoc xs x) Xs
  | k, n, s, hBk, t, φ, hφ, xs, Xs => by
    let ψ : BareFormula L2 (n + 2) s := contractExN k φ
    have hψ : ψ.IsPi0 k := hφ.contractExN
    let ψ' : BareFormula L2 (n + 3) s :=
      ψ.substBoundN (Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc))
        (&((Fin.last (n + 1)).castSucc))) (&(Fin.last (n + 2))))
    have hψ'_real : ∀ w x y : N,
        BareFormula.Realize ψ' M (Fin.snoc (Fin.snoc (Fin.snoc xs w) x) y) Xs ↔
          BareFormula.Realize ψ M (Fin.snoc (Fin.snoc xs x) y) Xs := by
      intro w x y
      simp only [ψ', BareFormula.Realize, realize_substBoundN_snoc_snoc, Function.comp_apply,
        Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    have hexY : ∀ w x : N,
        BareFormula.Realize (boundExLtN k (&((Fin.last n).castSucc)) ψ') M
            (Fin.snoc (Fin.snoc xs w) x) Xs ↔
          ∃ y : N, L2.lt y w ∧ BareFormula.Realize ψ M (Fin.snoc (Fin.snoc xs x) y) Xs := by
      intro w x
      cases k with
      | zero =>
        simp [BareFormula.Realize, hψ'_real]
      | succ k' =>
        have ih := realize_boundAllLtN_succ hB hI (hBk.mono (sigma0kBound_mono (Nat.le_succ _)))
          (&((Fin.last n).castSucc)) (φ := ψ'.pushNot) ((hψ.substBoundN _).pushNot)
          (xs := Fin.snoc (Fin.snoc xs w) x) (Xs := Xs)
        simp only [boundExLtN_def, BareFormula.Realize, realize_pushNot] at ih ⊢
        rw [ih]
        simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_castSucc,
          Fin.snoc_last, not_forall, not_not, exists_prop]
        exact exists_congr fun y => and_congr_right fun _ => hψ'_real w x y
    rw [boundAllLtN_succ_eq]
    simp only [realize_exN, realize_allLtNPi0]
    have hLHS :
        (∃ w : N, ∀ x : N, L2.lt x ((t.liftAt 1 n).realize (Sum.elim Empty.elim (Fin.snoc xs w))) →
            BareFormula.Realize (boundExLtN k (&((Fin.last n).castSucc)) ψ') M
              (Fin.snoc (Fin.snoc xs w) x) Xs) ↔
          ∃ w : N, ∀ x : N, L2.lt x (t.realize (Sum.elim Empty.elim xs)) →
            ∃ y : N, L2.lt y w ∧ BareFormula.Realize ψ M (Fin.snoc (Fin.snoc xs x) y) Xs :=
      exists_congr fun w => by
        rw [Term.realize_liftAt_one_snoc]
        exact forall₂_congr fun x _ => hexY w x
    refine hLHS.trans ⟨fun ⟨w, hw⟩ x hx => ?_, fun h => ?_⟩
    · obtain ⟨y, -, hy⟩ := hw x hx
      exact (realize_exN_contractExN hB hI k φ).mp (by simp only [realize_exN]; exact ⟨y, hy⟩)
    · exact ((M.satisfies_boundInstance ψ).mp (models_sigma0kBound_iff.mp hBk n s ψ (.lift hψ)))
        xs Xs (t.realize (Sum.elim Empty.elim xs)) fun x hx => by
          simpa only [BareFormula.Realize, realize_exN] using
            (realize_exN_contractExN hB hI k φ).mpr (h x hx)

/-- Dual semantic equivalence: `boundExLtN (k + 1) t φ` is equivalent to `(∃ x < t) φ` for
`Π⁰_{k+1}` formulas in any model of `basicAxioms`, `Σ⁰₀` induction, and `BΣ⁰_{k+1}`. -/
theorem realize_boundExLtN_succ {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) {k n s : ℕ}
    (hBk : M ⊨ sigma0kBound (k + 1)) (t : L2.Term (Empty ⊕ Fin n))
    {φ : BareFormula L2 (n + 1) s} (hφ : φ.IsPi0 (k + 1))
    {xs : Fin n → N} {Xs : Fin s → CodedSet M} :
    BareFormula.Realize (boundExLtN (k + 1) t φ) M xs Xs ↔
      ∃ x : N, L2.lt x (t.realize (Sum.elim Empty.elim xs)) ∧
        BareFormula.Realize φ M (Fin.snoc xs x) Xs := by
  simp only [boundExLtN_def, BareFormula.Realize, realize_pushNot,
    realize_boundAllLtN_succ hB hI hBk t hφ.pushNot, not_forall, not_not, exists_prop]

end QuantifierCombinators

end TauCeti.SecondOrder.BoundedFormula

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Induction along a `Π⁰ₖ` formula in a model of `Π⁰ₖ` induction, mirroring
`induction_of_models_sigma0kInd`. -/
theorem induction_of_models_pi0kInd {k : ℕ} (hI : M ⊨ pi0kInd k) {n s : ℕ}
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsPi0 k) (ρ : Fin n → N)
    (σ : Fin s → CodedSet M) {P : N → Prop} (hP : ∀ x, φ.Realize M (Fin.snoc ρ x) σ ↔ P x)
    (h0 : P L2.zero) (hs : ∀ x, P x → P (L2.add x L2.one)) : ∀ x, P x := by
  have h := (M.satisfies_indInstance φ).mp (models_pi0kInd_iff.mp hI n s φ hφ) ρ σ
  simp only [hP] at h
  exact h h0 hs

/-- At level `0`, `Π⁰₀` and `Σ⁰₀` induction are literally the same theory. -/
@[simp] theorem pi0kInd_zero_eq_sigma0kInd_zero : pi0kInd 0 = sigma0kInd 0 := by
  ext τ
  simp [mem_pi0kInd, mem_sigma0kInd, BoundedFormula.IsPi0, BoundedFormula.IsSigma0]

/-- Over `basicAxioms`, `Σ⁰ₖ` induction implies `Π⁰ₖ` induction [S, Ex. II.3.14]. -/
theorem models_pi0kInd_of_models_sigma0kInd (hB : M ⊨ basicAxioms) {k : ℕ}
    (hI : M ⊨ sigma0kInd k) : M ⊨ pi0kInd k := by
  cases k with
  | zero => rwa [pi0kInd_zero_eq_sigma0kInd_zero]
  | succ k =>
    have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono (Nat.zero_le _))
    refine models_pi0kInd_iff.mpr fun n s φ hφ =>
      (M.satisfies_indInstance φ).mpr fun ρ σ h0 hs a => ?_
    by_contra hna
    let ltA : BareFormula L2 (n + 2) s :=
      L2.ltFormula (&((Fin.last n).castSucc)) (&(Fin.last (n + 1)))
    let eqSum : BareFormula L2 (n + 3) s :=
      ((&(Fin.last (n + 2)) + &((Fin.last (n + 1)).castSucc)) ='
        (&((Fin.last n).castSucc.castSucc)))
    let φNot : BareFormula L2 (n + 3) s :=
      (φ.substBoundN (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc))
        (&(Fin.last (n + 2))))).pushNot
    let indF : BareFormula L2 (n + 2) s :=
      BoundedFormula.prenexSup true (k + 1) ltA
        (∃ⁿ (BoundedFormula.prenexInf true (k + 1) eqSum φNot))
    have hindF : indF.IsSigma0 (k + 1) :=
      (BoundedFormula.IsArithLevel.of_isSigma00 (by simp [ltA])).prenexSup
        (.exN ((BoundedFormula.IsArithLevel.of_isSigma00 (by simp [eqSum])).prenexInf
          ((hφ.substBoundN _).pushNot)))
    have hP : ∀ j : N, indF.Realize M (Fin.snoc (Fin.snoc ρ a) j) σ ↔
        L2.lt a j ∨ ∃ x : N, L2.add x j = a ∧ ¬ φ.Realize M (Fin.snoc ρ x) σ := by
      intro j
      simp only [indF, ltA, eqSum, φNot, BareFormula.Realize, BoundedFormula.realize_prenexSup,
        BoundedFormula.realize_prenexInf, BoundedFormula.realize_exN,
        BoundedFormula.realize_pushNot,
        L2.realize_ltFormula, BoundedFormula.realize_equal, L2.realize_add,
        BoundedFormula.realize_substBoundN_snoc, Function.comp_apply, Term.realize_var,
        Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    have hall : ∀ j : N, L2.lt a j ∨ ∃ x : N, L2.add x j = a ∧ ¬ φ.Realize M (Fin.snoc ρ x) σ := by
      refine induction_of_models_sigma0kInd hI indF hindF (Fin.snoc ρ a) σ hP
        (.inr ⟨a, L2.add_zero hB a, hna⟩) fun j hj => ?_
      rcases hj with hlt | ⟨x, hx, hnx⟩
      · exact .inl (L2.lt_trans hB hI0 hlt (L2.lt_add_one hB j))
      · by_cases hx0 : x = L2.zero
        · exact absurd (hx0 ▸ h0) hnx
        · obtain ⟨y, -, rfl⟩ := L2.exists_eq_add_one_of_ne_zero hB hI0 hx0
          refine .inr ⟨y, ?_, fun hy => hnx (hs y hy)⟩
          rw [L2.add_add_one hB, ← L2.add_one_add hB hI0, hx]
    rcases hall a with hlt | ⟨x, hx, hnx⟩
    · exact L2.lt_irrefl hB hI0 a hlt
    · have hx0 : x = L2.zero := L2.add_right_cancel hB hI0 (hx.trans (L2.zero_add hB hI0 a).symm)
      exact hnx (hx0 ▸ h0)

/-- Over `basicAxioms`, `Π⁰ₖ` induction implies `Σ⁰ₖ` induction [S, Ex. II.3.14]. -/
theorem models_sigma0kInd_of_models_pi0kInd (hB : M ⊨ basicAxioms) {k : ℕ}
    (hI : M ⊨ pi0kInd k) : M ⊨ sigma0kInd k := by
  cases k with
  | zero => rwa [← pi0kInd_zero_eq_sigma0kInd_zero]
  | succ k =>
    have hI0 : M ⊨ sigma0kInd 0 := by
      rw [← pi0kInd_zero_eq_sigma0kInd_zero]
      exact hI.mono (pi0kInd_mono (Nat.zero_le _))
    refine models_sigma0kInd_iff.mpr fun n s φ hφ =>
      (M.satisfies_indInstance φ).mpr fun ρ σ h0 hs a => ?_
    by_contra hna
    let eqSum : BareFormula L2 (n + 3) s :=
      ((&(Fin.last (n + 2)) + &((Fin.last (n + 1)).castSucc)) ='
        (&((Fin.last n).castSucc.castSucc)))
    let φNot : BareFormula L2 (n + 3) s :=
      (φ.substBoundN (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc.castSucc))
        (&(Fin.last (n + 2))))).pushNot
    let indF : BareFormula L2 (n + 2) s :=
      ∀ⁿ (BoundedFormula.prenexImp false (k + 1) eqSum φNot)
    have hindF : indF.IsPi0 (k + 1) :=
      .allN ((BoundedFormula.IsArithLevel.of_isSigma00 (by simp [eqSum])).prenexImp
        ((hφ.substBoundN _).pushNot))
    have hP : ∀ j : N, indF.Realize M (Fin.snoc (Fin.snoc ρ a) j) σ ↔
        ∀ x : N, L2.add x j = a → ¬ φ.Realize M (Fin.snoc ρ x) σ := by
      intro j
      simp only [indF, eqSum, φNot, BareFormula.Realize, BoundedFormula.realize_allN,
        BoundedFormula.realize_prenexImp, BoundedFormula.realize_equal, L2.realize_add,
        BoundedFormula.realize_pushNot, BoundedFormula.realize_substBoundN_snoc,
        Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    have hall : ∀ j : N, ∀ x : N, L2.add x j = a → ¬ φ.Realize M (Fin.snoc ρ x) σ := by
      refine induction_of_models_pi0kInd hI indF hindF (Fin.snoc ρ a) σ hP
        (fun x hx => by rw [L2.add_zero hB] at hx; exact hx ▸ hna) fun j hj x hx => ?_
      have hx' : L2.add (L2.add x L2.one) j = a := by
        rw [L2.add_one_add hB hI0, ← L2.add_add_one hB, hx]
      exact fun hφx => hj (L2.add x L2.one) hx' (hs x hφx)
    exact hall a L2.zero (L2.zero_add hB hI0 a) h0

/-- Over `basicAxioms`, `Π⁰ₖ` induction and `Σ⁰ₖ` induction are equivalent [S, Ex. II.3.14]. -/
theorem models_pi0kInd_iff_models_sigma0kInd (hB : M ⊨ basicAxioms) (k : ℕ) :
    M ⊨ pi0kInd k ↔ M ⊨ sigma0kInd k :=
  ⟨models_sigma0kInd_of_models_pi0kInd hB, models_pi0kInd_of_models_sigma0kInd hB⟩

/-- Every model of `RCA₀` satisfies `Π⁰₁` induction [S, Cor. II.3.10]. -/
theorem models_pi01Ind (hM : M ⊨ RCA0) : M ⊨ pi0kInd 1 :=
  let ⟨hB, hI, _⟩ := models_RCA0_iff.mp hM
  models_pi0kInd_of_models_sigma0kInd hB hI

/-- `Σ⁰ₖ` minimization (least-number principle) in any model of `basicAxioms` and `Σ⁰ₖ` induction
[S, Cor. II.3.10]. -/
theorem exists_least_of_models_sigma0kInd {k : ℕ} (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd k) {n s : ℕ} (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 k)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M) {P : N → Prop}
    (hP : ∀ x, φ.Realize M (Fin.snoc ρ x) σ ↔ P x) (hx : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, L2.lt y x → ¬ P y := by
  cases k with
  | zero =>
    exact exists_least_of_models_sigma0kInd_zero hB hI φ
      (BoundedFormula.isArithLevel_zero_iff.mp hφ) ρ σ hP hx
  | succ k =>
    by_contra hno
    let φ' : BareFormula L2 (n + 2) s :=
      φ.substBoundN (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc)) (&(Fin.last (n + 1))))
    let indF : BareFormula L2 (n + 1) s :=
      BoundedFormula.prenexAllLtN k (&(Fin.last n)) φ'.pushNot
    have hindF : indF.IsPi0 (k + 1) :=
      ((hφ.substBoundN _).pushNot).prenexAllLtN (&(Fin.last n))
    have hall : ∀ b y : N, L2.lt y b → ¬ P y := by
      refine induction_of_models_pi0kInd (models_pi0kInd_of_models_sigma0kInd hB hI)
        indF hindF ρ σ ?_ (fun y hy => absurd hy (L2.not_lt_zero hB y)) fun b ih y hy => ?_
      · intro b
        simp only [indF, φ', BareFormula.Realize, BoundedFormula.realize_prenexAllLtN,
          BoundedFormula.realize_pushNot, Function.comp_apply, Term.realize_var, Sum.elim_inr,
          Fin.snoc_last]
        refine forall₂_congr fun y _ => not_congr ?_
        refine (BoundedFormula.realize_substBoundN_snoc _ _ φ).trans ?_
        simpa [BareFormula.Realize, Fin.snoc_castSucc] using hP y
      · rcases (L2.le_def y b).mp ((L2.lt_add_one_iff hB).mp hy) with hlt | rfl
        · exact ih y hlt
        · exact fun hb => hno ⟨y, hb, ih⟩
    obtain ⟨x, hx⟩ := hx
    exact hall (L2.add x L2.one) x (L2.lt_add_one hB x) hx

/-- `Σ⁰₁` minimization in any model of `RCA₀` [S, Cor. II.3.10]. -/
theorem exists_least_sigma01 (hM : M ⊨ RCA0) {n s : ℕ} (φ : BareFormula L2 (n + 1) s)
    (hφ : φ.IsSigma0 1) (ρ : Fin n → N) (σ : Fin s → CodedSet M)
    (hx : ∃ x : N, φ.Realize M (Fin.snoc ρ x) σ) :
    ∃ x : N, φ.Realize M (Fin.snoc ρ x) σ ∧
      ∀ y : N, L2.lt y x → ¬ φ.Realize M (Fin.snoc ρ y) σ :=
  let ⟨hB, hI, _⟩ := models_RCA0_iff.mp hM
  exists_least_of_models_sigma0kInd hB hI φ hφ ρ σ (fun _ => Iff.rfl) hx

/-- Bounding for `Π⁰ₖ` formulas implies `Σ⁰_{k+1}` bounding via quantifier-block contraction
[DM, Thm. 6.1.3]. -/
theorem models_sigma0kBound_succ_of_pi0kBound (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k : ℕ}
    (hBPi : ∀ (n s : ℕ) (ψ : BareFormula L2 (n + 2) s), ψ.IsPi0 k → M ⊨ boundInstance ψ) :
    M ⊨ sigma0kBound (k + 1) := by
  refine models_sigma0kBound_iff.mpr fun n s φ hφ =>
    (M.satisfies_boundInstance φ).mpr fun ρ σ z hz => ?_
  let ψ : BareFormula L2 (n + 3) s := BoundedFormula.contractExN k φ
  let θ : BareFormula L2 (n + 2) s := BoundedFormula.contractPair k ψ
  have hθ : θ.IsPi0 k := hφ.contractExN.contractPair
  obtain ⟨w, hw⟩ := (M.satisfies_boundInstance θ).mp (hBPi n s θ hθ) ρ σ z fun x hx => by
    obtain ⟨y, hy⟩ := hz x hx
    have h1 := (BoundedFormula.realize_exN_contractExN hB hI k φ).mpr hy
    simp only [BoundedFormula.realize_exN] at h1
    obtain ⟨u, hu⟩ := h1
    have h2 : (∃ⁿ (BoundedFormula.contractPair k ψ)).Realize M Empty.elim (Fin.snoc ρ x)
        Empty.elim σ :=
      (BoundedFormula.realize_exN_contractPair hB hI k ψ).mpr ⟨y, u, hu⟩
    simpa only [BareFormula.Realize, BoundedFormula.realize_exN] using h2
  refine ⟨w, fun x hx => ?_⟩
  obtain ⟨p, hp, hθp⟩ := hw x hx
  obtain ⟨y, u, rfl, hψ⟩ := (BoundedFormula.realize_contractPair hB hI k ψ).mp hθp
  refine ⟨y, L2.lt_of_le_of_lt hB hI (L2.left_le_pair hB hI y u) hp, ?_⟩
  exact (BoundedFormula.realize_exN_contractExN hB hI k φ).mp
    (by simp only [BoundedFormula.realize_exN]; exact ⟨u, hψ⟩)

/-- Helper: level-uniform realization of `boundExLtN k` for `satisfies_boundInstance_of_isPi0`. -/
private theorem realize_boundExLtN_of_bound (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k n s : ℕ} (hBk : k ≠ 0 → M ⊨ sigma0kBound k) (t : L2.Term (Empty ⊕ Fin n))
    {φ : BareFormula L2 (n + 1) s} (hφ : φ.IsPi0 k) {xs : Fin n → N} {Xs : Fin s → CodedSet M} :
    BareFormula.Realize (BoundedFormula.boundExLtN k t φ) M xs Xs ↔
      ∃ x : N, L2.lt x (t.realize (Sum.elim Empty.elim xs)) ∧
        BareFormula.Realize φ M (Fin.snoc xs x) Xs := by
  cases k with
  | zero => exact BoundedFormula.realize_boundExLtN_zero t φ
  | succ k' =>
    exact BoundedFormula.realize_boundExLtN_succ hB hI (hBk (Nat.succ_ne_zero k')) t hφ

/-- Helper: `boundInstance φ` holds for `Π⁰ₖ` formulas in any model of `basicAxioms`, `Σ⁰_{k+1}`
induction, and (when `k ≠ 0`) `BΣ⁰ₖ`. -/
private theorem satisfies_boundInstance_of_isPi0 (hB : M ⊨ basicAxioms) {k : ℕ}
    (hI : M ⊨ sigma0kInd (k + 1)) (hBk : k ≠ 0 → M ⊨ sigma0kBound k)
    {n s : ℕ} {φ : BareFormula L2 (n + 2) s} (hφ : φ.IsPi0 k) :
    M ⊨ boundInstance φ := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono (Nat.zero_le _))
  refine (M.satisfies_boundInstance φ).mpr fun ρ σ z hz => ?_
  let φ5 : BareFormula L2 (n + 5) s :=
    φ.substBoundN (Fin.snoc (Fin.snoc
      (fun i : Fin n => &(i.castSucc.castSucc.castSucc.castSucc.castSucc))
      (&((Fin.last (n + 3)).castSucc))) (&(Fin.last (n + 4))))
  let indF : BareFormula L2 (n + 2) s :=
    BoundedFormula.prenexSup true (k + 1)
      (L2.ltFormula (&((Fin.last n).castSucc)) (&(Fin.last (n + 1))))
      (∃ⁿ (BoundedFormula.allLtNPi0 k (&((Fin.last (n + 1)).castSucc))
        (BoundedFormula.boundExLtN k (&((Fin.last (n + 2)).castSucc)) φ5)))
  have hindF : indF.IsSigma0 (k + 1) :=
    (BoundedFormula.IsArithLevel.of_isSigma00 (by simp)).prenexSup
      (.exN (.lift (BoundedFormula.IsArithLevel.allLtNPi0 _ ((hφ.substBoundN _).boundExLtN _))))
  have hP : ∀ u : N, indF.Realize M (Fin.snoc (Fin.snoc ρ z) u) σ ↔
      L2.lt z u ∨ ∃ w : N, ∀ x : N, L2.lt x u →
        ∃ y : N, L2.lt y w ∧ φ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ := by
    intro u
    simp only [indF, BareFormula.Realize, BoundedFormula.realize_prenexSup,
      L2.realize_ltFormula, BoundedFormula.realize_exN, BoundedFormula.realize_allLtNPi0,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    refine or_congr_right (exists_congr fun w => forall₂_congr fun x _ => ?_)
    refine (realize_boundExLtN_of_bound hB hI0 hBk _ (hφ.substBoundN _)).trans ?_
    simp only [BareFormula.Realize, BoundedFormula.realize_substBoundN_snoc_snoc,
      Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
  have hall : ∀ u : N, L2.lt z u ∨ ∃ w : N, ∀ x : N, L2.lt x u →
      ∃ y : N, L2.lt y w ∧ φ.Realize M (Fin.snoc (Fin.snoc ρ x) y) σ := by
    refine induction_of_models_sigma0kInd hI indF hindF (Fin.snoc ρ z) σ hP
      (.inr ⟨L2.zero, fun x hx => absurd hx (L2.not_lt_zero hB x)⟩) fun u hu => ?_
    rcases hu with hzu | ⟨w, hw⟩
    · exact .inl (L2.lt_trans hB hI0 hzu (L2.lt_add_one hB u))
    · rcases L2.lt_trichotomy hB hI0 u z with huz | rfl | hzu
      · obtain ⟨y, hy⟩ := hz u huz
        refine .inr ⟨L2.add (L2.add w y) L2.one, fun x hx => ?_⟩
        rcases (L2.le_def x u).mp ((L2.lt_add_one_iff hB).mp hx) with hxu | rfl
        · obtain ⟨y', hy', hφy'⟩ := hw x hxu
          exact ⟨y', L2.lt_of_lt_of_le hB hI0 hy'
            (L2.le_trans hB hI0 (L2.le_add_right hB hI0 w y) (L2.le_add_right hB hI0 _ _)), hφy'⟩
        · exact ⟨y, (L2.lt_add_one_iff hB).mpr (L2.le_add_left hB hI0 w y), hy⟩
      · exact .inl (L2.lt_add_one hB u)
      · exact .inl (L2.lt_trans hB hI0 hzu (L2.lt_add_one hB u))
  exact (hall z).resolve_left (L2.lt_irrefl hB hI0 z)

/-- Over `basicAxioms`, `Σ⁰_{k+1}` induction implies `Σ⁰_{k+1}` bounding (`BΣ⁰_{k+1}`)
[S, Ex. II.3.14; DM, Thm. 6.1.3]. -/
theorem models_sigma0kBound_of_models_sigma0kInd (hB : M ⊨ basicAxioms) :
    ∀ {k : ℕ}, M ⊨ sigma0kInd (k + 1) → M ⊨ sigma0kBound (k + 1)
  | 0, hI =>
    models_sigma0kBound_succ_of_pi0kBound hB (hI.mono (sigma0kInd_mono zero_le_one))
      fun _ _ _ hψ => satisfies_boundInstance_of_isPi0 hB hI (fun h => absurd rfl h) hψ
  | k + 1, hI =>
    have hprev : M ⊨ sigma0kBound (k + 1) :=
      models_sigma0kBound_of_models_sigma0kInd hB (hI.mono (sigma0kInd_mono (Nat.le_succ _)))
    models_sigma0kBound_succ_of_pi0kBound hB (hI.mono (sigma0kInd_mono (Nat.zero_le _)))
      fun _ _ _ hψ => satisfies_boundInstance_of_isPi0 hB hI (fun _ => hprev) hψ

/-- Over `basicAxioms`, `Σ⁰₁` induction implies `Σ⁰₀` bounding (`BΣ⁰₀`). -/
theorem models_sigma0kBound_zero_of_models_sigma0kInd_one (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd 1) : M ⊨ sigma0kBound 0 :=
  (models_sigma0kBound_of_models_sigma0kInd hB hI).mono (sigma0kBound_mono zero_le_one)

/-- Every model of `RCA₀` satisfies `Σ⁰₁` bounding (`BΣ⁰₁`) [S, Ex. II.3.14; DM, §6.1.5]. -/
theorem models_sigma01Bound (hM : M ⊨ RCA0) : M ⊨ sigma0kBound 1 :=
  let ⟨hB, hI, _⟩ := models_RCA0_iff.mp hM
  models_sigma0kBound_of_models_sigma0kInd hB hI

/-- Specialization of `BoundedFormula.realize_boundAllLtN_succ` to models of `RCA₀`: for any
`Σ⁰₁` formula `φ`, `boundAllLtN 1 t φ` is a `Σ⁰₁` formula equivalent to `(∀ x < t) φ`. -/
theorem realize_boundAllLtN_sigma01 (hM : M ⊨ RCA0) {n s : ℕ}
    (t : L2.Term (Empty ⊕ Fin n)) {φ : BareFormula L2 (n + 1) s} (hφ : φ.IsSigma0 1)
    {xs : Fin n → N} {Xs : Fin s → CodedSet M} :
    (BoundedFormula.boundAllLtN 1 t φ).Realize M Empty.elim xs Empty.elim Xs ↔
      ∀ x : N, L2.lt x (t.realize (Sum.elim Empty.elim xs)) →
        BareFormula.Realize φ M (Fin.snoc xs x) Xs :=
  let ⟨hB, _, _⟩ := models_RCA0_iff.mp hM
  BoundedFormula.realize_boundAllLtN_succ hB (models_sigma0kInd_zero_of_models_RCA0 hM)
    (models_sigma01Bound hM) t hφ

/-- `Π⁰ₖ` minimization (least-number principle) in any model of `basicAxioms` and `Σ⁰ₖ` induction
[S, Cor. II.3.10]. -/
theorem exists_least_pi0_of_models_sigma0kInd {k : ℕ} (hB : M ⊨ basicAxioms)
    (hI : M ⊨ sigma0kInd k) {n s : ℕ} (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsPi0 k)
    (ρ : Fin n → N) (σ : Fin s → CodedSet M) {P : N → Prop}
    (hP : ∀ x, φ.Realize M (Fin.snoc ρ x) σ ↔ P x) (hx : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, L2.lt y x → ¬ P y := by
  cases k with
  | zero =>
    exact exists_least_of_models_sigma0kInd_zero hB hI φ
      (BoundedFormula.isArithLevel_zero_iff.mp hφ) ρ σ hP hx
  | succ k =>
    by_contra hno
    have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono (Nat.zero_le _))
    have hBk : M ⊨ sigma0kBound (k + 1) := models_sigma0kBound_of_models_sigma0kInd hB hI
    let φ' : BareFormula L2 (n + 2) s :=
      φ.substBoundN (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc)) (&(Fin.last (n + 1))))
    let indF : BareFormula L2 (n + 1) s :=
      BoundedFormula.boundAllLtN (k + 1) (&(Fin.last n)) φ'.pushNot
    have hindF : indF.IsSigma0 (k + 1) :=
      BoundedFormula.IsArithLevel.boundAllLtN (&(Fin.last n)) ((hφ.substBoundN _).pushNot)
    have hall : ∀ b y : N, L2.lt y b → ¬ P y := by
      refine induction_of_models_sigma0kInd hI indF hindF ρ σ ?_
        (fun y hy => absurd hy (L2.not_lt_zero hB y)) fun b ih y hy => ?_
      · intro b
        have hreal := BoundedFormula.realize_boundAllLtN_succ hB hI0 hBk (&(Fin.last n))
          (φ := φ'.pushNot) ((hφ.substBoundN _).pushNot) (xs := Fin.snoc ρ b) (Xs := σ)
        refine hreal.trans ?_
        simp only [φ', BareFormula.Realize, Function.comp_apply, Term.realize_var, Sum.elim_inr,
          Fin.snoc_last, BoundedFormula.realize_pushNot]
        refine forall₂_congr fun y _ => not_congr ?_
        refine (BoundedFormula.realize_substBoundN_snoc _ _ φ).trans ?_
        simpa [BareFormula.Realize, Fin.snoc_castSucc] using hP y
      · rcases (L2.le_def y b).mp ((L2.lt_add_one_iff hB).mp hy) with hlt | rfl
        · exact ih y hlt
        · exact fun hb => hno ⟨y, hb, ih⟩
    obtain ⟨x, hx⟩ := hx
    exact hall (L2.add x L2.one) x (L2.lt_add_one hB x) hx

/-- `Π⁰₁` minimization in any model of `RCA₀` [S, Cor. II.3.10]. -/
theorem exists_least_pi01 (hM : M ⊨ RCA0) {n s : ℕ} (φ : BareFormula L2 (n + 1) s)
    (hφ : φ.IsPi0 1) (ρ : Fin n → N) (σ : Fin s → CodedSet M)
    (hx : ∃ x : N, φ.Realize M (Fin.snoc ρ x) σ) :
    ∃ x : N, φ.Realize M (Fin.snoc ρ x) σ ∧
      ∀ y : N, L2.lt y x → ¬ φ.Realize M (Fin.snoc ρ y) σ :=
  let ⟨hB, hI, _⟩ := models_RCA0_iff.mp hM
  exists_least_pi0_of_models_sigma0kInd hB hI φ hφ ρ σ (fun _ => Iff.rfl) hx

end TauCeti.SecondOrderArithmetic
