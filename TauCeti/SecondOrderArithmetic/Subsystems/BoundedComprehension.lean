/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.FiniteSet
import TauCeti.ModelTheory.Semantics

/-!
# Bounded `Σ⁰₁` and `Π⁰₁` comprehension in models of `RCA₀`

This file proves bounded `Σ⁰₁` and `Π⁰₁` comprehension and Gödel `β`-coding of bounded `Σ⁰₁`- and
`Π⁰₁`-definable subsets inside arbitrary models of `basicAxioms` and `Σ⁰₁` induction (together
with `Σ⁰₀` comprehension for coded-set existence), and specializes these results to models of
`RCA₀` [S, II.3.9; DM, 5.5.11].

For a `Σ⁰₁` formula `φ(i)` with number and set parameters and a bound `b`, we first truncate its
leading existential number quantifiers by a single numeric bound `u` (`boundExN φ`), yielding a
`Σ⁰₀` matrix `θ(i, u)`. By `Σ⁰₁` induction on the length `m`, we obtain a `<`-maximal Gödel
`β`-code of a strictly increasing list of elements `i < b` together with witnesses `u` satisfying
`θ(i, u)`. Any element `i < b` satisfying `∃ u, θ(i, u)` must already appear in this list, since
otherwise it could be inserted to produce a list of length `m + 1`; thus `{i < b | φ(i)}` is
`Σ⁰₀`-definable from the maximal list code and admits a Gödel `β`-representative and a unique
least code. Bounded `Π⁰₁` comprehension follows by applying the `Σ⁰₁` result to `φ.pushNot` and
taking the bounded complement below `b`.

## Main results

* `TauCeti.SecondOrderArithmetic.exists_representsFiniteSet_bounded_sigma01` and
  `existsUnique_codesFiniteSet_bounded_sigma01`: every bounded `Σ⁰₁`-definable subset in a model
  of `basicAxioms` and `Σ⁰₁` induction has a `β`-representative and a unique least `β`-code.
* `TauCeti.SecondOrderArithmetic.exists_representsFiniteSet_bounded_pi01` and
  `existsUnique_codesFiniteSet_bounded_pi01`: dual results for bounded `Π⁰₁`-definable subsets.
* `TauCeti.SecondOrderArithmetic.exists_bounded_sigma01_set_of_models` and
  `exists_bounded_sigma01_set`: bounded `Σ⁰₁` comprehension for `{i < b | φ(i)}` under
  `basicAxioms`, `Σ⁰₁` induction, and `Σ⁰₀` comprehension, and hence in every model of `RCA₀`.
* `TauCeti.SecondOrderArithmetic.exists_bounded_pi01_set_of_models` and `exists_bounded_pi01_set`:
  bounded `Π⁰₁` comprehension for `{i < b | φ(i)}`.
* `TauCeti.SecondOrderArithmetic.exists_bounded_sigma01_subset_of_models`,
  `exists_bounded_sigma01_subset`, `exists_bounded_pi01_subset_of_models`, and
  `exists_bounded_pi01_subset`: bounded `Σ⁰₁` and `Π⁰₁` separation of subsets of any bounded coded
  set `F`.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.3.9.
* [DM] D. D. Dzhafarov and C. Mummert, *Reverse Mathematics: Problems, Reductions, and Proofs*,
  Springer, 2022, §5.5.11.
-/

public section

universe u' v' w

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

/-! ### Bounded-witness truncation for `Σ⁰₁` formulas -/

section BoundExN

variable {α : Type u'} {β : Type v'}

/-- Substitution swapping the last two bound number variables. -/
private def swapLastTwo (n : ℕ) : Fin (n + 2) → L2.Term (α ⊕ Fin (n + 2)) :=
  Fin.snoc (Fin.snoc (fun i : Fin n => &(i.castSucc.castSucc)) (&(Fin.last (n + 1))))
    (&(Fin.last n).castSucc)

private theorem realize_swapLastTwo {N : Type w} [L2.Structure N] {n : ℕ}
    (v : α → N) (xs : Fin n → N) (u y : N) :
    (fun i : Fin (n + 2) =>
        (swapLastTwo n i).realize (Sum.elim v (Fin.snoc (Fin.snoc xs u) y))) =
      Fin.snoc (Fin.snoc xs y) u := by
  funext i
  refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) i) i
  · simp [swapLastTwo]
  · simp [swapLastTwo]
  · simp [swapLastTwo]

/-- Replace every leading unbounded existential number quantifier of a `Σ⁰₁` formula by a bounded
existential quantifier `< &(Fin.last n)` sharing a single fresh bound variable `u`. -/
private def boundExN : {n s : ℕ} → BoundedFormula L2 α β n s → BoundedFormula L2 α β (n + 1) s
  | n, _, φ =>
    if φ.IsSigma00 then φ.liftN
    else
      match φ with
      | .imp (.allN (.imp ψ .falsum)) .falsum =>
        L2.exLtN (&(Fin.last n)) ((boundExN ψ).substBoundN (swapLastTwo n))
      | _ => φ.liftN
termination_by _ _ φ => sizeOf φ

private theorem boundExN_of_isSigma00 {n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (h : φ.IsSigma00) : boundExN φ = φ.liftN := by
  unfold boundExN; simp [h]

private theorem boundExN_exN_of_not_isSigma00 {n s : ℕ}
    {ψ : BoundedFormula L2 α β (n + 1) s} (h : ¬ (∃ⁿ ψ).IsSigma00) :
    boundExN (∃ⁿ ψ) = L2.exLtN (&(Fin.last n)) ((boundExN ψ).substBoundN (swapLastTwo n)) := by
  conv_lhs => rw [BoundedFormula.exN_eq_imp_allN]; unfold boundExN
  simp [← BoundedFormula.exN_eq_imp_allN, h]

private theorem isSigma00_boundExN {n s : ℕ} {φ : BoundedFormula L2 α β n s}
    (hφ : φ.IsSigma0 1) : (boundExN φ).IsSigma00 := by
  by_cases h0 : φ.IsSigma00
  · rw [boundExN_of_isSigma00 h0]; exact h0.liftN
  · by_cases hex : ∃ ψ, φ = ∃ⁿ ψ
    · obtain ⟨ψ, hψeq⟩ := hex
      have hlt : sizeOf ψ < sizeOf φ := hψeq ▸ BoundedFormula.sizeOf_lt_sizeOf_exN ψ
      subst hψeq
      have hψ : ψ.IsSigma0 1 := BoundedFormula.isArithLevel_of_exN hφ
      rw [boundExN_exN_of_not_isSigma00 h0]
      exact (BoundedFormula.isSigma00_exLtN_iff _).mpr ((isSigma00_boundExN hψ).substBoundN _)
    · push Not at hex
      exact absurd (BoundedFormula.isArithLevel_zero_iff.mp
        (BoundedFormula.isArithLevel_false_of_not_exN hφ hex)) h0
termination_by sizeOf φ

private theorem realize_boundExN_mono {N : Type w} [L2.Structure N] {M : Model N}
    (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0) {n s : ℕ}
    {φ : BoundedFormula L2 α β n s} (hφ : φ.IsSigma0 1) {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} {u u' : N} (hu : L2.le u u') :
    (boundExN φ).Realize M v (Fin.snoc xs u) V Xs →
      (boundExN φ).Realize M v (Fin.snoc xs u') V Xs := by
  by_cases h0 : φ.IsSigma00
  · simp [boundExN_of_isSigma00 h0]
  · by_cases hex : ∃ ψ, φ = ∃ⁿ ψ
    · obtain ⟨ψ, hψeq⟩ := hex
      have hlt : sizeOf ψ < sizeOf φ := hψeq ▸ BoundedFormula.sizeOf_lt_sizeOf_exN ψ
      subst hψeq
      have hψ : ψ.IsSigma0 1 := BoundedFormula.isArithLevel_of_exN hφ
      rw [boundExN_exN_of_not_isSigma00 h0]
      simp only [L2.realize_exLtN, SecondOrder.BoundedFormula.realize_substBoundN,
        FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
        Fin.snoc_last, realize_swapLastTwo]
      rintro ⟨y, hy, hsat⟩
      exact ⟨y, L2.lt_of_lt_of_le hB hI0 hy hu, realize_boundExN_mono hB hI0 hψ hu hsat⟩
    · push Not at hex
      exact absurd (BoundedFormula.isArithLevel_zero_iff.mp
        (BoundedFormula.isArithLevel_false_of_not_exN hφ hex)) h0
termination_by sizeOf φ

private theorem realize_iff_exists_boundExN {N : Type w} [L2.Structure N] {M : Model N}
    (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0) {n s : ℕ}
    {φ : BoundedFormula L2 α β n s} (hφ : φ.IsSigma0 1) {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} :
    φ.Realize M v xs V Xs ↔ ∃ u : N, (boundExN φ).Realize M v (Fin.snoc xs u) V Xs := by
  by_cases h0 : φ.IsSigma00
  · rw [boundExN_of_isSigma00 h0]
    simp only [SecondOrder.BoundedFormula.realize_liftN, Fin.snoc_castSucc]
    exact ⟨fun h => ⟨L2.zero, h⟩, fun ⟨_, h⟩ => h⟩
  · by_cases hex : ∃ ψ, φ = ∃ⁿ ψ
    · obtain ⟨ψ, hψeq⟩ := hex
      have hlt : sizeOf ψ < sizeOf φ := hψeq ▸ BoundedFormula.sizeOf_lt_sizeOf_exN ψ
      subst hψeq
      have hψ : ψ.IsSigma0 1 := BoundedFormula.isArithLevel_of_exN hφ
      rw [boundExN_exN_of_not_isSigma00 h0]
      simp only [SecondOrder.BoundedFormula.realize_exN, L2.realize_exLtN,
        SecondOrder.BoundedFormula.realize_substBoundN, FirstOrder.Language.Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_last, realize_swapLastTwo]
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨u₁, hu₁⟩ := (realize_iff_exists_boundExN hB hI0 hψ).mp hy
        let u := L2.add (L2.add y u₁) L2.one
        have hyu : L2.lt y u := (L2.lt_add_one_iff hB).mpr (L2.le_add_right hB hI0 y u₁)
        have hu₁u : L2.le u₁ u :=
          L2.le_trans hB hI0 (L2.le_add_left hB hI0 y u₁) (L2.le_of_lt (L2.lt_add_one hB _))
        exact ⟨u, y, hyu, realize_boundExN_mono hB hI0 hψ hu₁u hu₁⟩
      · rintro ⟨u, y, -, hsat⟩
        exact ⟨y, (realize_iff_exists_boundExN hB hI0 hψ).mpr ⟨u, hsat⟩⟩
    · push Not at hex
      exact absurd (BoundedFormula.isArithLevel_zero_iff.mp
        (BoundedFormula.isArithLevel_false_of_not_exN hφ hex)) h0
termination_by sizeOf φ

end BoundExN

/-! ### Sorted `β`-coded witness lists -/

section WitnessList

variable {N : Type w} [L2.Structure N]

private theorem lt_of_betaMem_pair_pair {M : Model N}
    (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0) {k p q j x u : N}
    (h : L2.BetaMem k p q (L2.pair j (L2.pair x u))) : L2.lt u k :=
  L2.lt_of_le_of_lt hB hI0
    (L2.le_trans hB hI0 (L2.right_le_pair hB hI0 x u)
      (L2.right_le_pair hB hI0 j (L2.pair x u))) ((L2.betaMem_def _ _ _ _).mp h).1

/-- Entry predicate: `β`-triple `(k, p, q)` contains a pair `(j, (x, u))` with `u < k`. -/
private def BetaEntry (k p q j x : N) : Prop :=
  ∃ u : N, L2.lt u k ∧ L2.BetaMem k p q (L2.pair j (L2.pair x u))

/-- Bounded `Σ⁰₀` formula expressing `BetaEntry k p q j x`. -/
private def betaEntryFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (k p q j x : L2.Term (α ⊕ Fin n)) : BoundedFormula L2 α β n s :=
  L2.exLtN k (L2.betaMemFormula (k.liftAt 1 n) (p.liftAt 1 n) (q.liftAt 1 n)
    (L2.pairTerm (j.liftAt 1 n) (L2.pairTerm (x.liftAt 1 n) (&(Fin.last n)))))

private theorem isSigma00_betaEntryFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (k p q j x : L2.Term (α ⊕ Fin n)) :
    (betaEntryFormula (β := β) (s := s) k p q j x).IsSigma00 := by
  simp [betaEntryFormula]

private theorem realize_betaEntryFormula {α : Type u'} {β : Type v'} {M : Model N}
    (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0) {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (k p q j x : L2.Term (α ⊕ Fin n)) :
    (betaEntryFormula k p q j x).Realize M v xs V Xs ↔
      BetaEntry (k.realize (Sum.elim v xs)) (p.realize (Sum.elim v xs))
        (q.realize (Sum.elim v xs)) (j.realize (Sum.elim v xs)) (x.realize (Sum.elim v xs)) := by
  simp [betaEntryFormula, BetaEntry, L2.realize_betaMemFormula hB hI0]

/-- Strictly increasing order on the first `m` entries (with values `< b`) coded in `(k, p, q)`. -/
private def BetaListSorted (k p q m b : N) : Prop :=
  ∀ j₁ j₂ x₁ x₂ : N, L2.lt j₁ m → L2.lt j₂ m → L2.lt x₁ b → L2.lt x₂ b →
    BetaEntry k p q j₁ x₁ → BetaEntry k p q j₂ x₂ →
      (L2.lt j₁ j₂ → L2.lt x₁ x₂) ∧ (j₁ = j₂ → x₁ = x₂)

/-- Bounded `Σ⁰₀` formula expressing `BetaListSorted k p q m b`. -/
private def betaListSortedFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (k p q m b : L2.Term (α ⊕ Fin n)) : BoundedFormula L2 α β n s :=
  L2.allLtN m
    (L2.allLtN (m.liftAt 1 n)
      (L2.allLtN (b.liftAt 2 n)
        (L2.allLtN (b.liftAt 3 n)
          (betaEntryFormula (k.liftAt 4 n) (p.liftAt 4 n) (q.liftAt 4 n)
              (&(Fin.last n).castSucc.castSucc.castSucc) (&(Fin.last (n + 2)).castSucc) ⟹
            betaEntryFormula (k.liftAt 4 n) (p.liftAt 4 n) (q.liftAt 4 n)
              (&(Fin.last (n + 1)).castSucc.castSucc) (&(Fin.last (n + 3))) ⟹
            ((L2.ltFormula (&(Fin.last n).castSucc.castSucc.castSucc)
                (&(Fin.last (n + 1)).castSucc.castSucc) ⟹
              L2.ltFormula (&(Fin.last (n + 2)).castSucc) (&(Fin.last (n + 3)))) ⊓
            ((&(Fin.last n).castSucc.castSucc.castSucc =' (&(Fin.last (n + 1)).castSucc.castSucc)) ⟹
              (&(Fin.last (n + 2)).castSucc =' (&(Fin.last (n + 3))))))))))

private theorem isSigma00_betaListSortedFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (k p q m b : L2.Term (α ⊕ Fin n)) :
    (betaListSortedFormula (β := β) (s := s) k p q m b).IsSigma00 := by
  simp [betaListSortedFormula, isSigma00_betaEntryFormula]

private theorem realize_betaListSortedFormula {α : Type u'} {β : Type v'} {M : Model N}
    (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0) {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (k p q m b : L2.Term (α ⊕ Fin n)) :
    (betaListSortedFormula k p q m b).Realize M v xs V Xs ↔
      BetaListSorted (k.realize (Sum.elim v xs)) (p.realize (Sum.elim v xs))
        (q.realize (Sum.elim v xs)) (m.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)) := by
  simp only [betaListSortedFormula, BetaListSorted, L2.realize_allLtN,
    SecondOrder.BoundedFormula.realize_imp, SecondOrder.BoundedFormula.realize_inf,
    L2.realize_ltFormula, SecondOrder.BoundedFormula.realize_equal,
    realize_betaEntryFormula hB hI0, FirstOrder.Language.Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_self (k := 1), Term.realize_liftAt_self (k := 2),
    Term.realize_liftAt_self (k := 3), Term.realize_liftAt_self (k := 4),
    Fin.snoc_comp_castAdd (m := 3), Fin.snoc_comp_castAdd (m := 2),
    Fin.snoc_comp_castAdd (m := 1), Fin.snoc_comp_castAdd (m := 0),
    Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  exact ⟨fun h j₁ j₂ x₁ x₂ hj₁ hj₂ hx₁ hx₂ => h j₁ hj₁ j₂ hj₂ x₁ hx₁ x₂ hx₂,
    fun h j₁ hj₁ j₂ hj₂ x₁ hx₁ x₂ hx₂ => h j₁ j₂ x₁ x₂ hj₁ hj₂ hx₁ hx₂⟩

/-- A sorted `β`-coded list of `m` distinct elements `< b`, each accompanied by a witness `u < k`
satisfying `P x u`. -/
private def GoodBetaWitness (P : N → N → Prop) (k p q m b : N) : Prop :=
  BetaListSorted k p q m b ∧
    ∀ j : N, L2.lt j m → ∃ x : N, L2.lt x b ∧ ∃ u : N, L2.lt u k ∧
      L2.BetaMem k p q (L2.pair j (L2.pair x u)) ∧ P x u

/-- Bounded `Σ⁰₀` formula expressing `GoodBetaWitness P k p q m b` on variables
`xs (0..n-1), b (n), m (n+1), k (n+2), p (n+3), q (n+4)`. -/
private def goodBetaWitnessFormula {n s : ℕ} (θ : BareFormula L2 (n + 2) s) :
    BareFormula L2 (n + 5) s :=
  let tb : L2.Term (Empty ⊕ Fin (n + 5)) := &(Fin.last n).castSucc.castSucc.castSucc.castSucc
  let tm : L2.Term (Empty ⊕ Fin (n + 5)) := &(Fin.last (n + 1)).castSucc.castSucc.castSucc
  let tk : L2.Term (Empty ⊕ Fin (n + 5)) := &(Fin.last (n + 2)).castSucc.castSucc
  let tp : L2.Term (Empty ⊕ Fin (n + 5)) := &(Fin.last (n + 3)).castSucc
  let tq : L2.Term (Empty ⊕ Fin (n + 5)) := &(Fin.last (n + 4))
  let σ : Fin (n + 2) → L2.Term (Empty ⊕ Fin (n + 8)) :=
    Fin.snoc (Fin.snoc (fun i : Fin n => &(Fin.castAdd 8 i)) (&(Fin.last (n + 6)).castSucc))
      (&(Fin.last (n + 7)))
  betaListSortedFormula tk tp tq tm tb ⊓
    L2.allLtN tm
      (L2.exLtN (tb.liftAt 1 (n + 5))
        (L2.exLtN (tk.liftAt 2 (n + 5))
          (L2.betaMemFormula (tk.liftAt 3 (n + 5)) (tp.liftAt 3 (n + 5)) (tq.liftAt 3 (n + 5))
              (L2.pairTerm (&(Fin.last (n + 5)).castSucc.castSucc)
                (L2.pairTerm (&(Fin.last (n + 6)).castSucc) (&(Fin.last (n + 7))))) ⊓
            θ.substBoundN σ)))

private theorem isSigma00_goodBetaWitnessFormula {n s : ℕ} {θ : BareFormula L2 (n + 2) s}
    (hθ : θ.IsSigma00) : (goodBetaWitnessFormula θ).IsSigma00 := by
  simp [goodBetaWitnessFormula, isSigma00_betaListSortedFormula, hθ.substBoundN]

private theorem realize_goodBetaWitnessFormula {M : Model N}
    (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0) {n s : ℕ}
    (θ : BareFormula L2 (n + 2) s) (xs : Fin n → N) (Xs : Fin s → CodedSet M)
    (b m k p q : N) :
    (goodBetaWitnessFormula θ).Realize M
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs b) m) k) p) q) Xs ↔
      GoodBetaWitness (fun x u => θ.Realize M (Fin.snoc (Fin.snoc xs x) u) Xs) k p q m b := by
  simp only [goodBetaWitnessFormula, GoodBetaWitness, BareFormula.Realize,
    SecondOrder.BoundedFormula.realize_inf, realize_betaListSortedFormula hB hI0,
    L2.realize_allLtN, L2.realize_exLtN, L2.realize_betaMemFormula hB hI0, L2.realize_pairTerm,
    SecondOrder.BoundedFormula.realize_substBoundN_snoc_snoc,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr, Fin.snoc_last,
    Fin.snoc_castSucc, Term.realize_liftAt_self (k := 1), Term.realize_liftAt_self (k := 2),
    Term.realize_liftAt_self (k := 3),
    Fin.snoc_comp_castAdd (m := 2), Fin.snoc_comp_castAdd (m := 1),
    Fin.snoc_comp_castAdd (m := 0), Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  refine and_congr_right fun _ => forall₂_congr fun j _ =>
    exists_congr fun x => and_congr_right fun _ =>
    exists_congr fun u => and_congr_right fun _ => and_congr_right fun _ => ?_
  have hxs : (fun i : Fin n =>
      Fin.snoc (α := fun _ => N)
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs b) m) k) p) q)
          j) x) u (Fin.castAdd 8 i)) = xs := by
    funext i
    simp only [Fin.snoc, Fin.val_castAdd, Fin.val_castLT]
    split_ifs <;> first | rfl | omega
  rw [hxs]

/-! ### Base case, upper bound, and insertion into `GoodBetaWitness` -/

private theorem goodBetaWitness_zero {M : Model N} (hB : M ⊨ basicAxioms)
    (P : N → N → Prop) (b : N) :
    GoodBetaWitness P L2.zero L2.zero L2.zero L2.zero b :=
  ⟨fun _ _ _ _ hj => absurd hj (L2.not_lt_zero hB _), fun _ hj => absurd hj (L2.not_lt_zero hB _)⟩

private theorem not_goodBetaWitness_add_one {M : Model N}
    (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0) {P : N → N → Prop} {k p q b : N} :
    ¬ GoodBetaWitness P k p q (L2.add b L2.one) b := by
  intro hgood
  let m := L2.add b L2.one
  let φ : BareFormula L2 6 0 :=
    L2.ltFormula (&5) (&3) ⟹
      L2.allLtN (&4)
        (betaEntryFormula (&0) (&1) (&2) (&5) (&6) ⟹ L2.leFormula (&5) (&6))
  have hle : ∀ j : N, L2.lt j m → ∀ x : N, L2.lt x b → BetaEntry k p q j x → L2.le j x := by
    refine induction_of_models_sigma0kInd hI0 φ
      (.of_isSigma00 (by simp [φ, isSigma00_betaEntryFormula]))
      ![k, p, q, m, b] Fin.elim0 (fun j => ?_) ?_ ?_
    · simp [φ, realize_betaEntryFormula hB hI0]
    · intro _ x _ _; exact L2.zero_le hB hI0 x
    · intro j ih hjm x hxb hjx
      obtain ⟨y, hyb, u, huk, hmem, -⟩ := hgood.2 j (L2.lt_trans hB hI0 (L2.lt_add_one hB j) hjm)
      have hjy : L2.le j y := ih (L2.lt_trans hB hI0 (L2.lt_add_one hB j) hjm) y hyb ⟨u, huk, hmem⟩
      have hyx : L2.lt y x := (hgood.1 j (L2.add j L2.one) y x
        (L2.lt_trans hB hI0 (L2.lt_add_one hB j) hjm) hjm hyb hxb ⟨u, huk, hmem⟩ hjx).1
        (L2.lt_add_one hB j)
      exact (L2.add_one_le_iff hB hI0).mpr (L2.lt_of_le_of_lt hB hI0 hjy hyx)
  obtain ⟨x, hxb, u, huk, hmem, -⟩ := hgood.2 b (L2.lt_add_one hB b)
  exact L2.lt_irrefl hB hI0 x
    (L2.lt_of_lt_of_le hB hI0 hxb (hle b (L2.lt_add_one hB b) x hxb ⟨u, huk, hmem⟩))

private theorem exists_insert_pos {M : Model N}
    (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0) {P : N → N → Prop}
    {k p q m b x₀ : N} (hgood : GoodBetaWitness P k p q m b) (hx₀ : L2.lt x₀ b)
    (hnot : ∀ j : N, L2.lt j m → ¬ BetaEntry k p q j x₀) :
    ∃ j₀ : N, L2.le j₀ m ∧
      (∀ j x : N, L2.lt j j₀ → L2.lt x b → BetaEntry k p q j x → L2.lt x x₀) ∧
      (∀ j x : N, L2.le j₀ j → L2.lt j m → L2.lt x b → BetaEntry k p q j x → L2.lt x₀ x) := by
  by_cases hex : ∃ j : N, L2.lt j m ∧ ∃ x : N, L2.lt x b ∧ BetaEntry k p q j x ∧ L2.lt x₀ x
  · let φ : BareFormula L2 7 0 :=
      L2.ltFormula (&6) (&3) ⊓
        L2.exLtN (&4) (betaEntryFormula (&0) (&1) (&2) (&6) (&7) ⊓ L2.ltFormula (&5) (&7))
    obtain ⟨j₀, ⟨hj₀m, x₁, hx₁b, hE₁, hx₀x₁⟩, hmin⟩ :=
      exists_least_of_models_sigma0kInd_zero hB hI0 φ (by simp [φ, isSigma00_betaEntryFormula])
        ![k, p, q, m, b, x₀] Fin.elim0
        (fun j => by simp [φ, realize_betaEntryFormula hB hI0]) hex
    refine ⟨j₀, L2.le_of_lt hj₀m, fun j x hjj₀ hxb hE => ?_, fun j x hj₀j hjm hxb hE => ?_⟩
    · rcases L2.lt_trichotomy hB hI0 x x₀ with hlt | rfl | hgt
      · exact hlt
      · exact absurd hE (hnot j (L2.lt_trans hB hI0 hjj₀ hj₀m))
      · exact absurd ⟨L2.lt_trans hB hI0 hjj₀ hj₀m, x, hxb, hE, hgt⟩ (hmin j hjj₀)
    · rcases (L2.le_def j₀ j).mp hj₀j with hlt | rfl
      · exact L2.lt_trans hB hI0 hx₀x₁ ((hgood.1 j₀ j x₁ x hj₀m hjm hx₁b hxb hE₁ hE).1 hlt)
      · have heq := (hgood.1 j₀ j₀ x₁ x hj₀m hj₀m hx₁b hxb hE₁ hE).2 rfl
        exact heq ▸ hx₀x₁
  · refine ⟨m, L2.le_refl m, fun j x hjm hxb hE => ?_, fun j _ hmj hjm =>
      absurd hjm ((L2.not_lt hB hI0).mpr hmj)⟩
    rcases L2.lt_trichotomy hB hI0 x x₀ with hlt | rfl | hgt
    · exact hlt
    · exact absurd hE (hnot j hjm)
    · exact absurd ⟨j, hjm, x, hxb, hE, hgt⟩ hex

private theorem pair_pair_lt_of_lt {M : Model N}
    (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0) {j M₁ x B u U : N}
    (hj : L2.lt j M₁) (hx : L2.lt x B) (hu : L2.lt u U) :
    L2.lt (L2.pair j (L2.pair x u)) (L2.pair M₁ (L2.pair B U)) :=
  L2.pair_lt_pair_of_add_lt_add hB hI0
    (L2.add_lt_add hB hI0 hj
      (L2.pair_lt_pair_of_add_lt_add hB hI0 (L2.add_lt_add hB hI0 hx hu)))

/-- Bounded `Σ⁰₀` formula describing the coded set obtained by inserting `(x₀, u₀)` at index `j₀`
into the witness list `(k, p, q)` of length `m`. Parameters: `k, p, q, m, b, j₀, x₀, u₀`;
candidate code: `w` (`&8`). -/
private def insertWitnessFormula : BareFormula L2 9 0 :=
  L2.exLtN (&3 + 1)
    (L2.exLtN (&4)
      (L2.exLtN (&0 + &7 + 1)
        ((&8 =' L2.pairTerm (&9) (L2.pairTerm (&10) (&11))) ⊓
          ((L2.ltFormula (&9) (&5) ⊓ L2.ltFormula (&11) (&0) ⊓
              L2.betaMemFormula (&0) (&1) (&2) (&8)) ⊔
           ((&9 =' &5) ⊓ (&10 =' &6) ⊓ (&11 =' &7)) ⊔
           (L2.ltFormula (&5) (&9) ⊓ L2.ltFormula (&11) (&0) ⊓
              L2.exLtN (&3)
                (SecondOrder.BoundedFormula.equal (&9) (&12 + 1) ⊓
                  L2.betaMemFormula (&0) (&1) (&2)
                    (L2.pairTerm (&12) (L2.pairTerm (&10) (&11)))))))))

private theorem realize_insertWitnessFormula {M : Model N}
    (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (k p q m b j₀ x₀ u₀ w : N) :
    insertWitnessFormula.Realize M (Fin.snoc ![k, p, q, m, b, j₀, x₀, u₀] w) Fin.elim0 ↔
      ∃ j' x u : N, L2.lt j' (L2.add m L2.one) ∧ L2.lt x b ∧
        L2.lt u (L2.add (L2.add k u₀) L2.one) ∧ w = L2.pair j' (L2.pair x u) ∧
        ((L2.lt j' j₀ ∧ L2.lt u k ∧ L2.BetaMem k p q w) ∨
         (j' = j₀ ∧ x = x₀ ∧ u = u₀) ∨
         (L2.lt j₀ j' ∧ L2.lt u k ∧
           ∃ j : N, L2.lt j m ∧ j' = L2.add j L2.one ∧
             L2.BetaMem k p q (L2.pair j (L2.pair x u)))) := by
  simp only [insertWitnessFormula, BareFormula.Realize, L2.realize_exLtN,
    SecondOrder.BoundedFormula.realize_inf, SecondOrder.BoundedFormula.realize_sup,
    SecondOrder.BoundedFormula.realize_equal, L2.realize_ltFormula,
    L2.realize_betaMemFormula hB hI0, L2.realize_pairTerm, L2.realize_add, L2.realize_one,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr]
  have hsnoc {r : ℕ} (f : Fin r → N) (a : N) (i : Fin (r + 1)) :
      Fin.snoc (α := fun _ => N) f a i = if h : i.val < r then f ⟨i.val, h⟩ else a := by
    simp [Fin.snoc]; rfl
  simp only [hsnoc, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceLT, dite_true,
    and_assoc, or_assoc]
  constructor
  · rintro ⟨j', hj', x, hx, u, hu, hw, hc⟩
    exact ⟨j', x, u, hj', hx, hu, hw, hc⟩
  · rintro ⟨j', x, u, hj', hx, hu, hw, hc⟩
    exact ⟨j', hj', x, hx, u, hu, hw, hc⟩

private theorem insert_mem_pair_iff {M : Model N}
    (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {k p q m b j₀ x₀ u₀ k' p' q' j' x u : N}
    (hmem' : ∀ w : N, L2.BetaMem k' p' q' w ↔
      L2.lt w (L2.pair (L2.add m L2.one) (L2.pair b (L2.add (L2.add k u₀) L2.one))) ∧
        insertWitnessFormula.Realize M (Fin.snoc ![k, p, q, m, b, j₀, x₀, u₀] w) Fin.elim0)
    (hj' : L2.lt j' (L2.add m L2.one)) (hx : L2.lt x b) :
    L2.BetaMem k' p' q' (L2.pair j' (L2.pair x u)) ↔
      (L2.lt j' j₀ ∧ L2.lt u k ∧ L2.BetaMem k p q (L2.pair j' (L2.pair x u))) ∨
      (j' = j₀ ∧ x = x₀ ∧ u = u₀) ∨
      (L2.lt j₀ j' ∧ L2.lt u k ∧
        ∃ j : N, L2.lt j m ∧ j' = L2.add j L2.one ∧
          L2.BetaMem k p q (L2.pair j (L2.pair x u))) := by
  rw [hmem', realize_insertWitnessFormula hB hI0]
  constructor
  · rintro ⟨-, j₁, x₁, u₁, -, -, -, hw, hcase⟩
    obtain ⟨rfl, hp⟩ := (L2.pair_inj hB hI0).mp hw
    obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI0).mp hp
    exact hcase
  · intro hcase
    have hu : L2.lt u (L2.add (L2.add k u₀) L2.one) := by
      rcases hcase with ⟨-, huk, -⟩ | ⟨-, -, heq⟩ | ⟨-, huk, -⟩
      · exact (L2.lt_add_one_iff hB).mpr
          (L2.le_trans hB hI0 (L2.le_of_lt huk) (L2.le_add_right hB hI0 k u₀))
      · rw [heq]; exact (L2.lt_add_one_iff hB).mpr (L2.le_add_left hB hI0 k u₀)
      · exact (L2.lt_add_one_iff hB).mpr
          (L2.le_trans hB hI0 (L2.le_of_lt huk) (L2.le_add_right hB hI0 k u₀))
    exact ⟨pair_pair_lt_of_lt hB hI0 hj' hx hu, j', x, u, hj', hx, hu, rfl, hcase⟩

private theorem betaEntry_insert_iff {M : Model N}
    (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {k p q m b j₀ x₀ u₀ k' p' q' j' x : N}
    (hmem' : ∀ w : N, L2.BetaMem k' p' q' w ↔
      L2.lt w (L2.pair (L2.add m L2.one) (L2.pair b (L2.add (L2.add k u₀) L2.one))) ∧
        insertWitnessFormula.Realize M (Fin.snoc ![k, p, q, m, b, j₀, x₀, u₀] w) Fin.elim0)
    (hj' : L2.lt j' (L2.add m L2.one)) (hx : L2.lt x b) :
    BetaEntry k' p' q' j' x ↔
      (L2.lt j' j₀ ∧ BetaEntry k p q j' x) ∨
      (j' = j₀ ∧ x = x₀) ∨
      (L2.lt j₀ j' ∧ ∃ j : N, L2.lt j m ∧ j' = L2.add j L2.one ∧ BetaEntry k p q j x) := by
  constructor
  · rintro ⟨u, -, hbm⟩
    rcases (insert_mem_pair_iff hB hI0 hmem' hj' hx).mp hbm with
      ⟨hlt, huk, hb⟩ | ⟨h1, h2, -⟩ | ⟨hgt, huk, j, hjm, hjeq, hb⟩
    · exact .inl ⟨hlt, u, huk, hb⟩
    · exact .inr (.inl ⟨h1, h2⟩)
    · exact .inr (.inr ⟨hgt, j, hjm, hjeq, u, huk, hb⟩)
  · rintro (⟨hlt, u, huk, hb⟩ | ⟨rfl, rfl⟩ | ⟨hgt, j, hjm, hjeq, u, huk, hb⟩)
    · have hbm := (insert_mem_pair_iff hB hI0 hmem' hj' hx).mpr (.inl ⟨hlt, huk, hb⟩)
      exact ⟨u, lt_of_betaMem_pair_pair hB hI0 hbm, hbm⟩
    · have hbm := (insert_mem_pair_iff hB hI0 hmem' hj' hx).mpr (.inr (.inl ⟨rfl, rfl, rfl⟩))
      exact ⟨u₀, lt_of_betaMem_pair_pair hB hI0 hbm, hbm⟩
    · have hbm := (insert_mem_pair_iff hB hI0 hmem' hj' hx).mpr
        (.inr (.inr ⟨hgt, huk, j, hjm, hjeq, hb⟩))
      exact ⟨u, lt_of_betaMem_pair_pair hB hI0 hbm, hbm⟩

private theorem betaListSorted_insert_lt {M : Model N}
    (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0) {P : N → N → Prop}
    {k p q m b j₀ x₀ j₁ j₂ x₁ x₂ : N} (hgood : GoodBetaWitness P k p q m b)
    (hj₀m : L2.le j₀ m)
    (hj₀_lt : ∀ j x : N, L2.lt j j₀ → L2.lt x b → BetaEntry k p q j x → L2.lt x x₀)
    (hj₀_gt : ∀ j x : N, L2.le j₀ j → L2.lt j m → L2.lt x b → BetaEntry k p q j x → L2.lt x₀ x)
    (hx₁ : L2.lt x₁ b) (hx₂ : L2.lt x₂ b) (hlt : L2.lt j₁ j₂)
    (h1' : (L2.lt j₁ j₀ ∧ BetaEntry k p q j₁ x₁) ∨ (j₁ = j₀ ∧ x₁ = x₀) ∨
      (L2.lt j₀ j₁ ∧ ∃ j : N, L2.lt j m ∧ j₁ = L2.add j L2.one ∧ BetaEntry k p q j x₁))
    (h2' : (L2.lt j₂ j₀ ∧ BetaEntry k p q j₂ x₂) ∨ (j₂ = j₀ ∧ x₂ = x₀) ∨
      (L2.lt j₀ j₂ ∧ ∃ j : N, L2.lt j m ∧ j₂ = L2.add j L2.one ∧ BetaEntry k p q j x₂)) :
    L2.lt x₁ x₂ := by
  rcases h1' with ⟨h1l, hE1⟩ | ⟨rfl, rfl⟩ | ⟨h1g, a₁, ha₁m, rfl, hE1⟩
  · rcases h2' with ⟨h2l, hE2⟩ | ⟨rfl, rfl⟩ | ⟨h2g, a₂, ha₂m, rfl, hE2⟩
    · exact (hgood.1 j₁ j₂ x₁ x₂ (L2.lt_of_lt_of_le hB hI0 h1l hj₀m)
        (L2.lt_of_lt_of_le hB hI0 h2l hj₀m) hx₁ hx₂ hE1 hE2).1 hlt
    · exact hj₀_lt j₁ x₁ h1l hx₁ hE1
    · exact L2.lt_trans hB hI0 (hj₀_lt j₁ x₁ h1l hx₁ hE1)
        (hj₀_gt a₂ x₂ ((L2.lt_add_one_iff hB).mp h2g) ha₂m hx₂ hE2)
  · rcases h2' with ⟨h2l, -⟩ | ⟨rfl, -⟩ | ⟨h2g, a₂, ha₂m, rfl, hE2⟩
    · exact absurd (L2.lt_trans hB hI0 hlt h2l) (L2.lt_irrefl hB hI0 _)
    · exact absurd hlt (L2.lt_irrefl hB hI0 _)
    · exact hj₀_gt a₂ x₂ ((L2.lt_add_one_iff hB).mp h2g) ha₂m hx₂ hE2
  · rcases h2' with ⟨h2l, -⟩ | ⟨rfl, -⟩ | ⟨_, a₂, ha₂m, rfl, hE2⟩
    · exact absurd (L2.lt_trans hB hI0 h1g (L2.lt_trans hB hI0 hlt h2l)) (L2.lt_irrefl hB hI0 _)
    · exact absurd (L2.lt_trans hB hI0 h1g hlt) (L2.lt_irrefl hB hI0 _)
    · exact (hgood.1 a₁ a₂ x₁ x₂ ha₁m ha₂m hx₁ hx₂ hE1 hE2).1
        ((L2.add_one_lt_add_one_iff hB hI0).mp hlt)

private theorem betaListSorted_insert {M : Model N}
    (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0) {P : N → N → Prop}
    {k p q m b j₀ x₀ k' p' q' : N} (hgood : GoodBetaWitness P k p q m b)
    (hj₀m : L2.le j₀ m)
    (hj₀_lt : ∀ j x : N, L2.lt j j₀ → L2.lt x b → BetaEntry k p q j x → L2.lt x x₀)
    (hj₀_gt : ∀ j x : N, L2.le j₀ j → L2.lt j m → L2.lt x b → BetaEntry k p q j x → L2.lt x₀ x)
    (hE' : ∀ j' x : N, L2.lt j' (L2.add m L2.one) → L2.lt x b →
      (BetaEntry k' p' q' j' x ↔
        (L2.lt j' j₀ ∧ BetaEntry k p q j' x) ∨ (j' = j₀ ∧ x = x₀) ∨
        (L2.lt j₀ j' ∧ ∃ j : N, L2.lt j m ∧ j' = L2.add j L2.one ∧ BetaEntry k p q j x))) :
    BetaListSorted k' p' q' (L2.add m L2.one) b := by
  intro j₁ j₂ x₁ x₂ hj₁ hj₂ hx₁ hx₂ h1 h2
  have h1' := (hE' j₁ x₁ hj₁ hx₁).mp h1
  have h2' := (hE' j₂ x₂ hj₂ hx₂).mp h2
  refine ⟨fun hlt => betaListSorted_insert_lt hB hI0 hgood hj₀m hj₀_lt hj₀_gt hx₁ hx₂ hlt h1' h2',
    fun heq => ?_⟩
  subst heq
  rcases h1' with ⟨h1l, hE1⟩ | ⟨rfl, rfl⟩ | ⟨h1g, a₁, ha₁m, ha₁eq, hE1⟩
  · rcases h2' with ⟨-, hE2⟩ | ⟨rfl, -⟩ | ⟨h2g, -⟩
    · exact (hgood.1 j₁ j₁ x₁ x₂ (L2.lt_of_lt_of_le hB hI0 h1l hj₀m)
        (L2.lt_of_lt_of_le hB hI0 h1l hj₀m) hx₁ hx₂ hE1 hE2).2 rfl
    · exact absurd h1l (L2.lt_irrefl hB hI0 _)
    · exact absurd (L2.lt_trans hB hI0 h1l h2g) (L2.lt_irrefl hB hI0 _)
  · rcases h2' with ⟨h2l, -⟩ | ⟨-, rfl⟩ | ⟨h2g, -⟩
    · exact absurd h2l (L2.lt_irrefl hB hI0 _)
    · rfl
    · exact absurd h2g (L2.lt_irrefl hB hI0 _)
  · rcases h2' with ⟨h2l, -⟩ | ⟨rfl, -⟩ | ⟨-, a₂, ha₂m, ha₂eq, hE2⟩
    · exact absurd (L2.lt_trans hB hI0 h1g h2l) (L2.lt_irrefl hB hI0 _)
    · exact absurd h1g (L2.lt_irrefl hB hI0 _)
    · have := L2.add_one_injective hB (ha₁eq.symm.trans ha₂eq)
      subst this
      exact (hgood.1 a₁ a₁ x₁ x₂ ha₁m ha₂m hx₁ hx₂ hE1 hE2).2 rfl

private theorem exists_goodBetaWitness_insert {M : Model N}
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1) {P : N → N → Prop}
    {k p q m b x₀ u₀ : N} (hgood : GoodBetaWitness P k p q m b)
    (hx₀ : L2.lt x₀ b) (hP₀ : P x₀ u₀)
    (hnot : ∀ j : N, L2.lt j m → ¬ BetaEntry k p q j x₀) :
    ∃ k' p' q' : N, GoodBetaWitness P k' p' q' (L2.add m L2.one) b := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨j₀, hj₀m, hj₀_lt, hj₀_gt⟩ := exists_insert_pos hB hI0 hgood hx₀ hnot
  let K' := L2.pair (L2.add m L2.one) (L2.pair b (L2.add (L2.add k u₀) L2.one))
  obtain ⟨c', hc'⟩ := L2.exists_representsFiniteSet_of_isSigma00 hB hI
    insertWitnessFormula (by simp [insertWitnessFormula]) ![k, p, q, m, b, j₀, x₀, u₀] Fin.elim0 K'
  obtain ⟨k', p', q', -, hmem'⟩ := (L2.representsFiniteSet_def _ _).mp hc'
  refine ⟨k', p', q',
    betaListSorted_insert hB hI0 hgood hj₀m hj₀_lt hj₀_gt
      (fun j' x hj' hx => betaEntry_insert_iff hB hI0 (fun w => (hmem' w).symm) hj' hx), ?_⟩
  intro j' hj'
  rcases L2.lt_trichotomy hB hI0 j' j₀ with hlt | rfl | hgt
  · obtain ⟨x, hxb, u, huk, hbm, hPxu⟩ := hgood.2 j' (L2.lt_of_lt_of_le hB hI0 hlt hj₀m)
    have hbm' := (insert_mem_pair_iff hB hI0 (fun w => (hmem' w).symm) hj' hxb).mpr
      (.inl ⟨hlt, huk, hbm⟩)
    exact ⟨x, hxb, u, lt_of_betaMem_pair_pair hB hI0 hbm', hbm', hPxu⟩
  · have hbm' := (insert_mem_pair_iff hB hI0 (fun w => (hmem' w).symm) hj' hx₀).mpr
      (.inr (.inl ⟨rfl, rfl, rfl⟩))
    exact ⟨x₀, hx₀, u₀, lt_of_betaMem_pair_pair hB hI0 hbm', hbm', hP₀⟩
  · have hj'ne : j' ≠ L2.zero := fun h => absurd (h ▸ hgt) (L2.not_lt_zero hB j₀)
    obtain ⟨j, -, rfl⟩ := L2.exists_eq_add_one_of_ne_zero hB hI0 hj'ne
    have hjm : L2.lt j m := (L2.add_one_lt_add_one_iff hB hI0).mp hj'
    obtain ⟨x, hxb, u, huk, hbm, hPxu⟩ := hgood.2 j hjm
    have hbm' := (insert_mem_pair_iff hB hI0 (fun w => (hmem' w).symm) hj' hxb).mpr
      (.inr (.inr ⟨hgt, huk, j, hjm, rfl, hbm⟩))
    exact ⟨x, hxb, u, lt_of_betaMem_pair_pair hB hI0 hbm', hbm', hPxu⟩

private theorem exists_maximal_goodBetaWitness {M : Model N}
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1) {n s : ℕ}
    (θ : BareFormula L2 (n + 2) s) (hθ : θ.IsSigma00)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) (b : N) :
    ∃ m k p q : N,
      GoodBetaWitness (fun x u => θ.Realize M (Fin.snoc (Fin.snoc xs x) u) Xs) k p q m b ∧
      ∀ x : N, (L2.lt x b ∧ ∃ j : N, L2.lt j m ∧ BetaEntry k p q j x) ↔
        (L2.lt x b ∧ ∃ u : N, θ.Realize M (Fin.snoc (Fin.snoc xs x) u) Xs) := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let P : N → N → Prop := fun x u => θ.Realize M (Fin.snoc (Fin.snoc xs x) u) Xs
  have hex : ∃ m k p q : N, GoodBetaWitness P k p q m b ∧
      ¬ ∃ k' p' q' : N, GoodBetaWitness P k' p' q' (L2.add m L2.one) b := by
    by_contra hno
    push Not at hno
    let ψ : BareFormula L2 (n + 2) s := ∃ⁿ (∃ⁿ (∃ⁿ (goodBetaWitnessFormula θ)))
    have hψ : ψ.IsSigma0 1 :=
      .exN (.exN (.exN (.of_isSigma00 (isSigma00_goodBetaWitnessFormula hθ))))
    obtain ⟨k, p, q, hgood⟩ := induction_of_models_sigma0kInd hI ψ hψ (Fin.snoc xs b) Xs
      (P := fun m => ∃ k p q : N, GoodBetaWitness P k p q m b)
      (fun m => by
        simp only [ψ, BareFormula.Realize, BoundedFormula.realize_exN,
          realize_goodBetaWitnessFormula hB hI0, P])
      ⟨L2.zero, L2.zero, L2.zero, goodBetaWitness_zero hB P b⟩
      (fun m ⟨k, p, q, hg⟩ => hno m k p q hg) (L2.add b L2.one)
    exact not_goodBetaWitness_add_one hB hI0 hgood
  obtain ⟨m, k, p, q, hgood, hmax⟩ := hex
  refine ⟨m, k, p, q, hgood, fun x => and_congr_right fun hxb => ⟨?_, ?_⟩⟩
  · rintro ⟨j, hjm, hE⟩
    obtain ⟨y, hyb, u, huk, hbm, hPyu⟩ := hgood.2 j hjm
    have hxy : x = y := (hgood.1 j j x y hjm hjm hxb hyb hE ⟨u, huk, hbm⟩).2 rfl
    exact ⟨u, hxy ▸ hPyu⟩
  · rintro ⟨u, hPxu⟩
    by_contra hnot
    push Not at hnot
    exact hmax (exists_goodBetaWitness_insert hB hI hgood hxb hPxu hnot)

end WitnessList

/-! ### Bounded `Σ⁰₁` and `Π⁰₁` comprehension and finite-set coding -/

section PublicAPI

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- In any model of `basicAxioms` and `Σ⁰₁` induction, every bounded `Σ⁰₁`-definable subset
(with number and set parameters) has a Gödel `β`-representative [S, II.3.9; DM, 5.5.11]. -/
theorem exists_representsFiniteSet_bounded_sigma01 (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {n s : ℕ} (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) (b : N) :
    ∃ c : N, L2.RepresentsFiniteSet c {i : N | L2.lt i b ∧ φ.Realize M (Fin.snoc xs i) Xs} := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨m, k, p, q, -, hiff⟩ :=
    exists_maximal_goodBetaWitness hB hI (boundExN φ) (isSigma00_boundExN hφ) xs Xs b
  let ψ : BareFormula L2 5 0 := L2.exLtN (&3) (betaEntryFormula (&0) (&1) (&2) (&5) (&4))
  obtain ⟨c, hc⟩ := L2.exists_representsFiniteSet_of_isSigma00 hB hI ψ
    (by simp [ψ, isSigma00_betaEntryFormula]) ![k, p, q, m] Fin.elim0 b
  have heq : {i : N | L2.lt i b ∧ ψ.Realize M (Fin.snoc ![k, p, q, m] i) Fin.elim0} =
      {i : N | L2.lt i b ∧ φ.Realize M (Fin.snoc xs i) Xs} := by
    ext i
    simp only [Set.mem_ofPred_eq, ψ, BareFormula.Realize, L2.realize_exLtN,
      realize_betaEntryFormula hB hI0]
    exact (hiff i).trans (and_congr_right fun _ => (realize_iff_exists_boundExN hB hI0 hφ).symm)
  exact ⟨c, heq ▸ hc⟩

/-- Every bounded `Σ⁰₁`-definable subset in a model of `basicAxioms` and `Σ⁰₁` induction has a
unique `<`-least Gödel `β`-code [S, II.3.9; DM, 5.5.11]. -/
theorem existsUnique_codesFiniteSet_bounded_sigma01 (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {n s : ℕ} (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) (b : N) :
    ∃! c : N, L2.CodesFiniteSet c {i : N | L2.lt i b ∧ φ.Realize M (Fin.snoc xs i) Xs} := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨c₀, hc₀⟩ := exists_representsFiniteSet_bounded_sigma01 hB hI φ hφ xs Xs b
  exact L2.existsUnique_codesFiniteSet_of_representsFiniteSet hB hI0 hc₀

/-- In any model of `basicAxioms` and `Σ⁰₁` induction, every bounded `Π⁰₁`-definable subset
(with number and set parameters) has a Gödel `β`-representative [S, II.3.9; DM, 5.5.11]. -/
theorem exists_representsFiniteSet_bounded_pi01 (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {n s : ℕ} (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsPi0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) (b : N) :
    ∃ c : N, L2.RepresentsFiniteSet c {i : N | L2.lt i b ∧ φ.Realize M (Fin.snoc xs i) Xs} := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨c₀, hc₀⟩ := exists_representsFiniteSet_bounded_sigma01 hB hI φ.pushNot hφ.pushNot xs Xs b
  obtain ⟨k, p, q, -, hmem⟩ := (L2.representsFiniteSet_def _ _).mp hc₀
  let ψ : BareFormula L2 4 0 := ∼(L2.betaMemFormula (&0) (&1) (&2) (&3))
  obtain ⟨c, hc⟩ := L2.exists_representsFiniteSet_of_isSigma00 hB hI ψ (by simp [ψ])
    ![k, p, q] Fin.elim0 b
  have heq : {i : N | L2.lt i b ∧ ψ.Realize M (Fin.snoc ![k, p, q] i) Fin.elim0} =
      {i : N | L2.lt i b ∧ φ.Realize M (Fin.snoc xs i) Xs} := by
    ext i
    have hψi : ψ.Realize M (Fin.snoc ![k, p, q] i) Fin.elim0 ↔ ¬ L2.BetaMem k p q i := by
      simp [ψ, BareFormula.Realize, L2.realize_betaMemFormula hB hI0]
    simp only [Set.mem_ofPred_eq]
    refine and_congr_right fun hi => ?_
    rw [hψi, ← hmem i]
    simp [hi, BoundedFormula.realize_pushNot, BareFormula.Realize]
  exact ⟨c, heq ▸ hc⟩

/-- Every bounded `Π⁰₁`-definable subset in a model of `basicAxioms` and `Σ⁰₁` induction has a
unique `<`-least Gödel `β`-code [S, II.3.9; DM, 5.5.11]. -/
theorem existsUnique_codesFiniteSet_bounded_pi01 (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {n s : ℕ} (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsPi0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) (b : N) :
    ∃! c : N, L2.CodesFiniteSet c {i : N | L2.lt i b ∧ φ.Realize M (Fin.snoc xs i) Xs} := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨c₀, hc₀⟩ := exists_representsFiniteSet_bounded_pi01 hB hI φ hφ xs Xs b
  exact L2.existsUnique_codesFiniteSet_of_representsFiniteSet hB hI0 hc₀

/-- Bounded `Σ⁰₁` comprehension in any model of `basicAxioms`, `Σ⁰₁` induction, and `Σ⁰₀`
comprehension [S, II.3.9; DM, 5.5.11]. -/
theorem exists_bounded_sigma01_set_of_models (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {n s : ℕ} (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) (b : N) :
    ∃ Y : CodedSet M, ∀ i : N, i ∈ Y ↔ L2.lt i b ∧ φ.Realize M (Fin.snoc xs i) Xs := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨c, hc⟩ := exists_representsFiniteSet_bounded_sigma01 hB hI φ hφ xs Xs b
  obtain ⟨k, p, q, -, hmem⟩ := (L2.representsFiniteSet_def _ _).mp hc
  obtain ⟨Y, hY⟩ := L2.exists_codedSet_betaMem hB hI0 hCA k p q
  exact ⟨Y, fun i => (hY i).trans (hmem i).symm⟩

/-- Bounded `Σ⁰₁` comprehension in `M ⊨ RCA₀`: for every `Σ⁰₁` formula `φ(x)` with parameters
and every bound `b : N`, `{i < b | φ(i)}` is a coded set in `M` [S, II.3.9; DM, 5.5.11]. -/
theorem exists_bounded_sigma01_set [hM : M ⊨ RCA0] {n s : ℕ}
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) (b : N) :
    ∃ Y : CodedSet M, ∀ i : N, i ∈ Y ↔ L2.lt i b ∧ φ.Realize M (Fin.snoc xs i) Xs :=
  exists_bounded_sigma01_set_of_models (models_RCA0_iff.mp hM).1 (models_RCA0_iff.mp hM).2.1
    (models_sigma0kCA_zero_of_models_RCA0 hM) φ hφ xs Xs b

/-- Bounded `Π⁰₁` comprehension in any model of `basicAxioms`, `Σ⁰₁` induction, and `Σ⁰₀`
comprehension [S, II.3.9; DM, 5.5.11]. -/
theorem exists_bounded_pi01_set_of_models (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {n s : ℕ} (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsPi0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) (b : N) :
    ∃ Y : CodedSet M, ∀ i : N, i ∈ Y ↔ L2.lt i b ∧ φ.Realize M (Fin.snoc xs i) Xs := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨c, hc⟩ := exists_representsFiniteSet_bounded_pi01 hB hI φ hφ xs Xs b
  obtain ⟨k, p, q, -, hmem⟩ := (L2.representsFiniteSet_def _ _).mp hc
  obtain ⟨Y, hY⟩ := L2.exists_codedSet_betaMem hB hI0 hCA k p q
  exact ⟨Y, fun i => (hY i).trans (hmem i).symm⟩

/-- Bounded `Π⁰₁` comprehension in `M ⊨ RCA₀`: for every `Π⁰₁` formula `φ(x)` with parameters
and every bound `b : N`, `{i < b | φ(i)}` is a coded set in `M` [S, II.3.9; DM, 5.5.11]. -/
theorem exists_bounded_pi01_set [hM : M ⊨ RCA0] {n s : ℕ}
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsPi0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) (b : N) :
    ∃ Y : CodedSet M, ∀ i : N, i ∈ Y ↔ L2.lt i b ∧ φ.Realize M (Fin.snoc xs i) Xs :=
  exists_bounded_pi01_set_of_models (models_RCA0_iff.mp hM).1 (models_RCA0_iff.mp hM).2.1
    (models_sigma0kCA_zero_of_models_RCA0 hM) φ hφ xs Xs b

private theorem exists_inter_codedSet (hCA : M ⊨ sigma0kCA 0) (A B : CodedSet M) :
    ∃ Y : CodedSet M, ∀ i : N, i ∈ Y ↔ i ∈ A ∧ i ∈ B := by
  let φ : BareFormula L2 1 2 := .bdMem (&0) 0 ⊓ .bdMem (&0) 1
  obtain ⟨Y, hY⟩ := (M.satisfies_caInstance φ).mp
    (models_sigma0kCA_iff.mp hCA 0 2 φ (.of_isSigma00 (by simp [φ]))) Fin.elim0 ![A, B]
  exact ⟨Y, fun i => by
    have h0 : Fin.snoc (α := fun _ => N) Fin.elim0 i 0 = i := by simp [Fin.snoc]
    simpa [φ, h0] using hY i⟩

/-- Bounded `Σ⁰₁` comprehension over an arbitrary bounded coded set `F` under `basicAxioms`,
`Σ⁰₁` induction, and `Σ⁰₀` comprehension [S, II.3.9]. -/
theorem exists_bounded_sigma01_subset_of_models (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {n s : ℕ} (F : CodedSet M) (hF : Set.Bounded L2.lt (F : Set N))
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) :
    ∃ Y : CodedSet M, ∀ i : N, i ∈ Y ↔ i ∈ F ∧ φ.Realize M (Fin.snoc xs i) Xs := by
  obtain ⟨b, hb⟩ := hF
  obtain ⟨Z, hZ⟩ := exists_bounded_sigma01_set_of_models hB hI hCA φ hφ xs Xs b
  obtain ⟨Y, hY⟩ := exists_inter_codedSet hCA F Z
  exact ⟨Y, fun i => (hY i).trans (and_congr_right fun hi => by rw [hZ i]; simp [hb i hi])⟩

/-- Bounded `Σ⁰₁` comprehension over any bounded coded set `F` in `M ⊨ RCA₀` [S, II.3.9]. -/
theorem exists_bounded_sigma01_subset [hM : M ⊨ RCA0] {n s : ℕ}
    (F : CodedSet M) (hF : Set.Bounded L2.lt (F : Set N))
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsSigma0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) :
    ∃ Y : CodedSet M, ∀ i : N, i ∈ Y ↔ i ∈ F ∧ φ.Realize M (Fin.snoc xs i) Xs :=
  exists_bounded_sigma01_subset_of_models (models_RCA0_iff.mp hM).1 (models_RCA0_iff.mp hM).2.1
    (models_sigma0kCA_zero_of_models_RCA0 hM) F hF φ hφ xs Xs

/-- Bounded `Π⁰₁` comprehension over an arbitrary bounded coded set `F` under `basicAxioms`,
`Σ⁰₁` induction, and `Σ⁰₀` comprehension [S, II.3.9]. -/
theorem exists_bounded_pi01_subset_of_models (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {n s : ℕ} (F : CodedSet M) (hF : Set.Bounded L2.lt (F : Set N))
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsPi0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) :
    ∃ Y : CodedSet M, ∀ i : N, i ∈ Y ↔ i ∈ F ∧ φ.Realize M (Fin.snoc xs i) Xs := by
  obtain ⟨b, hb⟩ := hF
  obtain ⟨Z, hZ⟩ := exists_bounded_pi01_set_of_models hB hI hCA φ hφ xs Xs b
  obtain ⟨Y, hY⟩ := exists_inter_codedSet hCA F Z
  exact ⟨Y, fun i => (hY i).trans (and_congr_right fun hi => by rw [hZ i]; simp [hb i hi])⟩

/-- Bounded `Π⁰₁` comprehension over any bounded coded set `F` in `M ⊨ RCA₀` [S, II.3.9]. -/
theorem exists_bounded_pi01_subset [hM : M ⊨ RCA0] {n s : ℕ}
    (F : CodedSet M) (hF : Set.Bounded L2.lt (F : Set N))
    (φ : BareFormula L2 (n + 1) s) (hφ : φ.IsPi0 1)
    (xs : Fin n → N) (Xs : Fin s → CodedSet M) :
    ∃ Y : CodedSet M, ∀ i : N, i ∈ Y ↔ i ∈ F ∧ φ.Realize M (Fin.snoc xs i) Xs :=
  exists_bounded_pi01_subset_of_models (models_RCA0_iff.mp hM).1 (models_RCA0_iff.mp hM).2.1
    (models_sigma0kCA_zero_of_models_RCA0 hM) F hF φ hφ xs Xs

end PublicAPI

end TauCeti.SecondOrderArithmetic
