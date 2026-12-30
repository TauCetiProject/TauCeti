/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.FiniteSet
public import TauCeti.SecondOrderArithmetic.Coding.Function.Basic
import Mathlib.Tactic.FinCases
import TauCeti.ModelTheory.Semantics

/-!
# Primitive recursion in models of `RCA₀`

This file proves uniqueness and existence of coded functions defined by primitive recursion inside
arbitrary models of `RCA₀`, using Gödel's `β`-encoding of finite computation traces
[S, §II.3.4]. As direct consequences, total exponentiation `m ↦ 2^m` and factorial `m ↦ m!` exist
as coded functions in every model of `RCA₀`.

## Main results

* `TauCeti.SecondOrderArithmetic.primrec_unique` and `primrec_unary_unique`: uniqueness of coded
  functions satisfying a parameterized or unary primitive recursion scheme.
* `TauCeti.SecondOrderArithmetic.exists_primrec`: closure of coded functions under primitive
  recursion with parameters.
* `TauCeti.SecondOrderArithmetic.exists_primrec_unary`: parameter-free unary primitive recursion.
* `TauCeti.SecondOrderArithmetic.exists_two_pow` and `exists_factorial`: totality of `m ↦ 2^m`
  and `m ↦ m!` as coded functions in every model of `RCA₀`.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.3.4.
-/

public section

universe w

namespace TauCeti.SecondOrderArithmetic

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

section PrimitiveRecursion

variable {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}

/-- Value predicate for a `β`-coded primitive-recursion trace: `c = (k, (a, b))` records
`(m, y)`. -/
private def PrimRecTraceVal (m y c : N) : Prop :=
  ∃ k : N, L2.lt k (L2.add c L2.one) ∧
    ∃ a : N, L2.lt a (L2.add c L2.one) ∧
    ∃ b : N, L2.lt b (L2.add c L2.one) ∧
      c = L2.pair k (L2.pair a b) ∧ L2.BetaMem k a b (L2.pair m y)

/-- Valid `β`-coded trace for the first `m + 1` steps of primitive recursion with parameter `n`,
base graph `F`, and step graph `G`. -/
private def PrimRecTrace (F G : CodedSet M) (n m c : N) : Prop :=
  ∃ k : N, L2.lt k (L2.add c L2.one) ∧
    ∃ a : N, L2.lt a (L2.add c L2.one) ∧
    ∃ b : N, L2.lt b (L2.add c L2.one) ∧
      c = L2.pair k (L2.pair a b) ∧
      (∃ y₀ : N, L2.lt y₀ k ∧ L2.BetaMem k a b (L2.pair L2.zero y₀) ∧ L2.pair n y₀ ∈ F) ∧
      (∀ i : N, L2.lt i m →
        ∃ y₁ : N, L2.lt y₁ k ∧ ∃ y₂ : N, L2.lt y₂ k ∧
          L2.BetaMem k a b (L2.pair i y₁) ∧
          L2.BetaMem k a b (L2.pair (L2.add i L2.one) y₂) ∧
          L2.pair (L2.pair (L2.pair y₁ i) n) y₂ ∈ G) ∧
      (∀ i : N, L2.lt i (L2.add m L2.one) →
        ∀ y₁ : N, L2.lt y₁ k → ∀ y₂ : N, L2.lt y₂ k →
          L2.BetaMem k a b (L2.pair i y₁) → L2.BetaMem k a b (L2.pair i y₂) → y₁ = y₂)

private theorem lt_of_betaMem_pair (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k a b i y : N} (hb : L2.BetaMem k a b (L2.pair i y)) : L2.lt y k :=
  L2.lt_of_le_of_lt hB hI (L2.right_le_pair hB hI i y) ((L2.betaMem_def _ _ _ _).mp hb).1

private theorem betaMem_and_lt_of_primRecTraceVal (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {k a b m y c : N} (hc : c = L2.pair k (L2.pair a b)) (hv : PrimRecTraceVal m y c) :
    L2.BetaMem k a b (L2.pair m y) ∧ L2.lt y k := by
  obtain ⟨k', _, a', _, b', _, hc', hbv⟩ := hv
  obtain ⟨rfl, hp⟩ := (L2.pair_inj hB hI).mp (hc.symm.trans hc')
  obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp hp
  exact ⟨hbv, lt_of_betaMem_pair hB hI hbv⟩

/-- Bounded `Σ⁰₀` formula expressing `PrimRecTraceVal m y c`. -/
private def primRecTraceValFormula {n s : ℕ} (m y c : L2.Term (Empty ⊕ Fin n)) :
    BareFormula L2 n s :=
  L2.exLtN (c + 1)
    (L2.exLtN (c.liftAt 1 n + 1)
      (L2.exLtN (c.liftAt 2 n + 1)
        ((c.liftAt 3 n =' L2.pairTerm (&(Fin.last n).castSucc.castSucc)
            (L2.pairTerm (&(Fin.last (n + 1)).castSucc) (&(Fin.last (n + 2))))) ⊓
          L2.betaMemFormula (&(Fin.last n).castSucc.castSucc)
            (&(Fin.last (n + 1)).castSucc) (&(Fin.last (n + 2)))
            (L2.pairTerm (m.liftAt 3 n) (y.liftAt 3 n)))))

private theorem isSigma00_primRecTraceValFormula {n s : ℕ}
    (m y c : L2.Term (Empty ⊕ Fin n)) :
    (primRecTraceValFormula (s := s) m y c).IsSigma00 := by
  simp [primRecTraceValFormula]

private theorem realize_primRecTraceValFormula (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {xs : Fin n → N} {Xs : Fin s → CodedSet M}
    (m y c : L2.Term (Empty ⊕ Fin n)) :
    (primRecTraceValFormula m y c).Realize M xs Xs ↔
      PrimRecTraceVal (m.realize (Sum.elim Empty.elim xs))
        (y.realize (Sum.elim Empty.elim xs)) (c.realize (Sum.elim Empty.elim xs)) := by
  simp only [primRecTraceValFormula, PrimRecTraceVal, BareFormula.Realize, L2.realize_exLtN,
    BoundedFormula.realize_inf, BoundedFormula.realize_equal, L2.realize_pairTerm,
    L2.realize_betaMemFormula hB hI, L2.realize_add, L2.realize_one,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc,
    FirstOrder.Language.Term.realize_liftAt_self (k := 1),
    FirstOrder.Language.Term.realize_liftAt_self (k := 2),
    FirstOrder.Language.Term.realize_liftAt_self (k := 3),
    Fin.snoc_comp_castAdd (m := 2), Fin.snoc_comp_castAdd (m := 1),
    Fin.snoc_comp_castAdd (m := 0), Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]

private def primRecBaseFormula {r : ℕ} (np : L2.Term (Empty ⊕ Fin r)) :
    BareFormula L2 (r + 3) 2 :=
  L2.exLtN (&(Fin.last r).castSucc.castSucc)
    (L2.betaMemFormula (&(Fin.last r).castSucc.castSucc.castSucc)
        (&(Fin.last (r + 1)).castSucc.castSucc) (&(Fin.last (r + 2)).castSucc)
        (L2.pairTerm 0 (&(Fin.last (r + 3)))) ⊓
      .bdMem (L2.pairTerm (np.liftAt 4 r) (&(Fin.last (r + 3)))) 0)

private def primRecStepFormula {r : ℕ} (np mp : L2.Term (Empty ⊕ Fin r)) :
    BareFormula L2 (r + 3) 2 :=
  L2.allLtN (mp.liftAt 3 r)
    (L2.exLtN (&(Fin.last r).castSucc.castSucc.castSucc)
      (L2.exLtN (&(Fin.last r).castSucc.castSucc.castSucc.castSucc)
        ((L2.betaMemFormula (&(Fin.last r).castSucc.castSucc.castSucc.castSucc.castSucc)
            (&(Fin.last (r + 1)).castSucc.castSucc.castSucc.castSucc)
            (&(Fin.last (r + 2)).castSucc.castSucc.castSucc)
            (L2.pairTerm (&(Fin.last (r + 3)).castSucc.castSucc)
              (&(Fin.last (r + 4)).castSucc)) ⊓
          L2.betaMemFormula (&(Fin.last r).castSucc.castSucc.castSucc.castSucc.castSucc)
            (&(Fin.last (r + 1)).castSucc.castSucc.castSucc.castSucc)
            (&(Fin.last (r + 2)).castSucc.castSucc.castSucc)
            (L2.pairTerm (&(Fin.last (r + 3)).castSucc.castSucc + 1)
              (&(Fin.last (r + 5))))) ⊓
          .bdMem (L2.pairTerm
            (L2.pairTerm
              (L2.pairTerm (&(Fin.last (r + 4)).castSucc)
                (&(Fin.last (r + 3)).castSucc.castSucc))
              (np.liftAt 6 r))
            (&(Fin.last (r + 5)))) 1)))

private def primRecUniqFormula {r : ℕ} (mp : L2.Term (Empty ⊕ Fin r)) :
    BareFormula L2 (r + 3) 2 :=
  L2.allLtN (mp.liftAt 3 r + 1)
    (L2.allLtN (&(Fin.last r).castSucc.castSucc.castSucc)
      (L2.allLtN (&(Fin.last r).castSucc.castSucc.castSucc.castSucc)
        ((L2.betaMemFormula (&(Fin.last r).castSucc.castSucc.castSucc.castSucc.castSucc)
            (&(Fin.last (r + 1)).castSucc.castSucc.castSucc.castSucc)
            (&(Fin.last (r + 2)).castSucc.castSucc.castSucc)
            (L2.pairTerm (&(Fin.last (r + 3)).castSucc.castSucc)
              (&(Fin.last (r + 4)).castSucc)) ⊓
          L2.betaMemFormula (&(Fin.last r).castSucc.castSucc.castSucc.castSucc.castSucc)
            (&(Fin.last (r + 1)).castSucc.castSucc.castSucc.castSucc)
            (&(Fin.last (r + 2)).castSucc.castSucc.castSucc)
            (L2.pairTerm (&(Fin.last (r + 3)).castSucc.castSucc)
              (&(Fin.last (r + 5))))) ⟹
          (&(Fin.last (r + 4)).castSucc =' &(Fin.last (r + 5))))))

/-- Bounded `Σ⁰₀` formula expressing `PrimRecTrace (Xs 0) (Xs 1) n m c`. -/
private def primRecTraceFormula {r : ℕ} (np mp cp : L2.Term (Empty ⊕ Fin r)) :
    BareFormula L2 r 2 :=
  L2.exLtN (cp + 1)
    (L2.exLtN (cp.liftAt 1 r + 1)
      (L2.exLtN (cp.liftAt 2 r + 1)
        ((cp.liftAt 3 r =' L2.pairTerm (&(Fin.last r).castSucc.castSucc)
            (L2.pairTerm (&(Fin.last (r + 1)).castSucc) (&(Fin.last (r + 2))))) ⊓
          primRecBaseFormula np ⊓ primRecStepFormula np mp ⊓ primRecUniqFormula mp)))

private theorem isSigma00_primRecTraceFormula {r : ℕ}
    (np mp cp : L2.Term (Empty ⊕ Fin r)) :
    (primRecTraceFormula np mp cp).IsSigma00 := by
  simp [primRecTraceFormula, primRecBaseFormula, primRecStepFormula, primRecUniqFormula]

private theorem realize_primRecTraceFormula (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {r : ℕ} {xs : Fin r → N} {F G : CodedSet M}
    (np mp cp : L2.Term (Empty ⊕ Fin r)) :
    (primRecTraceFormula np mp cp).Realize M xs ![F, G] ↔
      PrimRecTrace F G (np.realize (Sum.elim Empty.elim xs))
        (mp.realize (Sum.elim Empty.elim xs)) (cp.realize (Sum.elim Empty.elim xs)) := by
  simp only [primRecTraceFormula, primRecBaseFormula, primRecStepFormula, primRecUniqFormula,
    PrimRecTrace, BareFormula.Realize, L2.realize_exLtN, L2.realize_allLtN,
    BoundedFormula.realize_inf, BoundedFormula.realize_imp, BoundedFormula.realize_equal,
    BoundedFormula.realize_bdMem, L2.realize_pairTerm, L2.realize_betaMemFormula hB hI,
    L2.realize_add, L2.realize_one, L2.realize_zero,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero, Matrix.cons_val_one,
    FirstOrder.Language.Term.realize_liftAt_self (k := 1),
    FirstOrder.Language.Term.realize_liftAt_self (k := 2),
    FirstOrder.Language.Term.realize_liftAt_self (k := 3),
    FirstOrder.Language.Term.realize_liftAt_self (k := 4),
    FirstOrder.Language.Term.realize_liftAt_self (k := 6),
    Fin.snoc_comp_castAdd (m := 5), Fin.snoc_comp_castAdd (m := 4),
    Fin.snoc_comp_castAdd (m := 3), Fin.snoc_comp_castAdd (m := 2),
    Fin.snoc_comp_castAdd (m := 1), Fin.snoc_comp_castAdd (m := 0),
    Fin.castAdd_zero, Fin.cast_refl, Function.comp_id, and_assoc, and_imp]

private theorem primRecTrace_unique (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {D P : CodedSet M} {f : N → N} {g : N → N → N}
    (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 D P g) (hD : ∀ y m : N, L2.pair y m ∈ D)
    {n m c₁ c₂ y₁ y₂ : N} (hn : n ∈ P)
    (ht₁ : PrimRecTrace hf.graph hg.graph n m c₁)
    (ht₂ : PrimRecTrace hf.graph hg.graph n m c₂)
    (hv₁ : PrimRecTraceVal m y₁ c₁) (hv₂ : PrimRecTraceVal m y₂ c₂) :
    y₁ = y₂ := by
  obtain ⟨k₁, _, a₁, _, b₁, _, hc₁, ⟨z₁, hz₁, hb₁0, hf₁0⟩, hstep₁, huniq₁⟩ := ht₁
  obtain ⟨k₂, _, a₂, _, b₂, _, hc₂, ⟨z₂, hz₂, hb₂0, hf₂0⟩, hstep₂, huniq₂⟩ := ht₂
  let ψ : BareFormula L2 8 0 :=
    L2.ltFormula (&7) (&0 + 1) ⟹
      L2.allLtN (&1)
        (L2.allLtN (&4)
          ((L2.betaMemFormula (&1) (&2) (&3) (L2.pairTerm (&7) (&8)) ⊓
            L2.betaMemFormula (&4) (&5) (&6) (L2.pairTerm (&7) (&9))) ⟹
            (&8 =' &9)))
  have hind := induction_of_models_sigma0kInd hI ψ (.of_isSigma00 (by simp [ψ]))
    ![m, k₁, a₁, b₁, k₂, a₂, b₂] Fin.elim0
    (P := fun i => L2.lt i (L2.add m L2.one) →
      ∀ u₁ : N, L2.lt u₁ k₁ → ∀ u₂ : N, L2.lt u₂ k₂ →
        L2.BetaMem k₁ a₁ b₁ (L2.pair i u₁) →
        L2.BetaMem k₂ a₂ b₂ (L2.pair i u₂) → u₁ = u₂)
    (fun i => by simp [ψ, L2.realize_betaMemFormula hB hI])
    (fun hi u₁ hu₁ u₂ hu₂ h1 h2 => by
      rw [huniq₁ L2.zero hi u₁ hu₁ z₁ hz₁ h1 hb₁0, huniq₂ L2.zero hi u₂ hu₂ z₂ hz₂ h2 hb₂0,
        (hf.pair_mem_graph_iff hB hI hn).mp hf₁0, (hf.pair_mem_graph_iff hB hI hn).mp hf₂0])
    (fun i ih hi u₁ hu₁ u₂ hu₂ h1 h2 => by
      have him : L2.lt i m := (L2.add_one_le_iff hB hI).mp ((L2.lt_add_one_iff hB).mp hi)
      obtain ⟨v₁, hv₁k, w₁, hw₁k, hb1v, hb1w, hg1⟩ := hstep₁ i him
      obtain ⟨v₂, hv₂k, w₂, hw₂k, hb2v, hb2w, hg2⟩ := hstep₂ i him
      have hv := ih (L2.lt_trans hB hI him (L2.lt_add_one hB m)) v₁ hv₁k v₂ hv₂k hb1v hb2v
      rw [huniq₁ (L2.add i L2.one) hi u₁ hu₁ w₁ hw₁k h1 hb1w,
        huniq₂ (L2.add i L2.one) hi u₂ hu₂ w₂ hw₂k h2 hb2w,
        (hg.pair_mem_graph_iff hB hI (hD _ _) hn).mp hg1,
        (hg.pair_mem_graph_iff hB hI (hD _ _) hn).mp hg2, hv])
  obtain ⟨hbv₁, hy₁k⟩ := betaMem_and_lt_of_primRecTraceVal hB hI hc₁ hv₁
  obtain ⟨hbv₂, hy₂k⟩ := betaMem_and_lt_of_primRecTraceVal hB hI hc₂ hv₂
  exact hind m (L2.lt_add_one hB m) y₁ hy₁k y₂ hy₂k hbv₁ hbv₂

private theorem primRecTrace_val_of_trace (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {F G : CodedSet M} {n m c : N} (ht : PrimRecTrace F G n m c) :
    ∃ y : N, PrimRecTraceVal m y c := by
  obtain ⟨k, hk, a, ha, b, hb, hc, ⟨y₀, _, hb0, _⟩, hstep, _⟩ := ht
  by_cases hm : m = L2.zero
  · subst hm
    exact ⟨y₀, k, hk, a, ha, b, hb, hc, hb0⟩
  · obtain ⟨r, hr, rfl⟩ := L2.exists_eq_add_one_of_ne_zero hB hI hm
    obtain ⟨_, _, y₂, _, _, hby₂, _⟩ := hstep r hr
    exact ⟨y₂, k, hk, a, ha, b, hb, hc, hby₂⟩

/-- Build a coded set extending the `β`-set `(k, a, b)` restricted to indices `< m1` by `pnew`. -/
private theorem exists_trace_step_code (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) (k a b m1 pnew : N) :
    ∃ c₂ k₂ a₂ b₂ : N, c₂ = L2.pair k₂ (L2.pair a₂ b₂) ∧
      ∀ p : N, L2.BetaMem k₂ a₂ b₂ p ↔
        (L2.BetaMem k a b p ∧ ∃ i : N, L2.lt i m1 ∧ ∃ y : N, L2.lt y k ∧ p = L2.pair i y) ∨
          p = pnew := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let φ : BareFormula L2 6 0 :=
    (L2.betaMemFormula (&0) (&1) (&2) (&5) ⊓
      L2.exLtN (&3) (L2.exLtN (&0) (&5 =' L2.pairTerm (&6) (&7)))) ⊔
      (&5 =' &4)
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨S, hS⟩ := (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 5 0 φ hφ)
    ![k, a, b, m1, pnew] Fin.elim0
  have hmem : ∀ p : N, p ∈ S ↔
      (L2.BetaMem k a b p ∧ ∃ i : N, L2.lt i m1 ∧ ∃ y : N, L2.lt y k ∧ p = L2.pair i y) ∨
        p = pnew := fun p => by
    simpa [φ, L2.realize_betaMemFormula hB hI0] using hS p
  have hSbd : Set.Bounded L2.lt (S : Set N) := ⟨L2.add k (L2.add pnew L2.one), fun p hp => by
    rcases (hmem p).mp hp with ⟨hb, _⟩ | rfl
    · exact L2.lt_of_lt_of_le hB hI0 ((L2.betaMem_def _ _ _ _).mp hb).1
        (L2.le_add_right hB hI0 _ _)
    · exact L2.lt_of_lt_of_le hB hI0 (L2.lt_add_one hB _) (L2.le_add_left hB hI0 _ _)⟩
  obtain ⟨c₂, hc₂Rep⟩ := L2.exists_representsFiniteSet hB hI S hSbd
  obtain ⟨k₂, a₂, b₂, hc₂, hbeta₂⟩ := (L2.representsFiniteSet_def _ _).mp hc₂Rep
  exact ⟨c₂, k₂, a₂, b₂, hc₂, fun p => (hbeta₂ p).symm.trans (hmem p)⟩

private theorem primRecTrace_base (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {D P : CodedSet M} {f : N → N} {g : N → N → N}
    (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 D P g) {n : N} (hn : n ∈ P) :
    ∃ c : N, PrimRecTrace hf.graph hg.graph n L2.zero c ∧ PrimRecTraceVal L2.zero (f n) c := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let p₀ := L2.pair L2.zero (f n)
  obtain ⟨c, k, a, b, hc, hbeta⟩ :=
    exists_trace_step_code hB hI hCA L2.zero L2.zero L2.zero L2.zero p₀
  have hmem : ∀ p : N, L2.BetaMem k a b p ↔ p = p₀ := fun p => by
    simpa [L2.not_lt_zero hB] using hbeta p
  have hbp₀ : L2.BetaMem k a b p₀ := (hmem p₀).mpr rfl
  obtain ⟨hk, ha, hb⟩ := L2.lt_add_one_of_eq_pair_pair hB hI0 hc
  refine ⟨c, ⟨k, hk, a, ha, b, hb, hc,
    ⟨f n, lt_of_betaMem_pair hB hI0 hbp₀, hbp₀, (hf.pair_mem_graph_iff hB hI0 hn).mpr rfl⟩,
    fun i hi => absurd hi (L2.not_lt_zero hB i), fun i _ y₁ _ y₂ _ h1 h2 => ?_⟩,
    k, hk, a, ha, b, hb, hc, hbp₀⟩
  exact ((L2.pair_inj hB hI0).mp (((hmem _).mp h1).trans ((hmem _).mp h2).symm)).2

private theorem primRecTrace_step (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {D P : CodedSet M} {f : N → N} {g : N → N → N}
    (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 D P g) (hD : ∀ y m : N, L2.pair y m ∈ D)
    {n m c : N} (hn : n ∈ P) (ht : PrimRecTrace hf.graph hg.graph n m c) :
    ∃ c' : N, PrimRecTrace hf.graph hg.graph n (L2.add m L2.one) c' := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨ym, hvm⟩ := primRecTrace_val_of_trace hB hI0 ht
  obtain ⟨k, _, a, _, b, _, hc, hbase, hstep, huniq⟩ := ht
  obtain ⟨hbm, hym⟩ := betaMem_and_lt_of_primRecTraceVal hB hI0 hc hvm
  let yn := g (L2.pair ym m) n
  let m1 := L2.add m L2.one
  obtain ⟨c₂, k₂, a₂, b₂, hc₂, hbeta₂⟩ :=
    exists_trace_step_code hB hI hCA k a b m1 (L2.pair m1 yn)
  obtain ⟨hk₂, ha₂, hb₂⟩ := L2.lt_add_one_of_eq_pair_pair hB hI0 hc₂
  have hkeep : ∀ i y, L2.lt i m1 → L2.lt y k →
      L2.BetaMem k a b (L2.pair i y) → L2.BetaMem k₂ a₂ b₂ (L2.pair i y) :=
    fun i y hi hy hb => (hbeta₂ _).mpr (.inl ⟨hb, i, hi, y, hy, rfl⟩)
  have hnew : L2.BetaMem k₂ a₂ b₂ (L2.pair m1 yn) := (hbeta₂ _).mpr (.inr rfl)
  refine ⟨c₂, k₂, hk₂, a₂, ha₂, b₂, hb₂, hc₂, ?_, ?_, ?_⟩
  · obtain ⟨y₀, hy₀, hb0, hf0⟩ := hbase
    have hb0₂ := hkeep L2.zero y₀ ((L2.lt_add_one_iff hB).mpr (L2.zero_le hB hI0 m)) hy₀ hb0
    exact ⟨y₀, lt_of_betaMem_pair hB hI0 hb0₂, hb0₂, hf0⟩
  · intro i hi
    rcases (L2.le_def i m).mp ((L2.lt_add_one_iff hB).mp hi) with him | rfl
    · obtain ⟨y₁, hy₁, y₂, hy₂, hb1, hb2, hg12⟩ := hstep i him
      have hb1₂ := hkeep i y₁ (L2.lt_trans hB hI0 him (L2.lt_add_one hB m)) hy₁ hb1
      have hb2₂ := hkeep (L2.add i L2.one) y₂ ((L2.add_one_lt_add_one_iff hB hI0).mpr him) hy₂ hb2
      exact ⟨y₁, lt_of_betaMem_pair hB hI0 hb1₂, y₂, lt_of_betaMem_pair hB hI0 hb2₂,
        hb1₂, hb2₂, hg12⟩
    · have hbm₂ := hkeep i ym (L2.lt_add_one hB i) hym hbm
      exact ⟨ym, lt_of_betaMem_pair hB hI0 hbm₂, yn, lt_of_betaMem_pair hB hI0 hnew, hbm₂, hnew,
        (hg.pair_mem_graph_iff hB hI0 (hD _ _) hn).mpr rfl⟩
  · intro i _ y₁ _ y₂ _ h1 h2
    rcases (hbeta₂ _).mp h1 with ⟨hb1, _, hi₁, _, hu₁, he1⟩ | he1
    · rcases (hbeta₂ _).mp h2 with ⟨hb2, _, _, _, hu₂, he2⟩ | he2
      · obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI0).mp he1
        obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI0).mp he2
        exact huniq i hi₁ y₁ hu₁ y₂ hu₂ hb1 hb2
      · exact absurd (((L2.pair_inj hB hI0).mp he1).1.symm.trans
          ((L2.pair_inj hB hI0).mp he2).1 ▸ hi₁) (L2.lt_irrefl hB hI0 m1)
    · rcases (hbeta₂ _).mp h2 with ⟨_, _, hi₂, _, _, he2⟩ | he2
      · exact absurd (((L2.pair_inj hB hI0).mp he2).1.symm.trans
          ((L2.pair_inj hB hI0).mp he1).1 ▸ hi₂) (L2.lt_irrefl hB hI0 m1)
      · exact ((L2.pair_inj hB hI0).mp (he1.trans he2.symm)).2

private theorem primRecTrace_exists (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {D P : CodedSet M} {f : N → N} {g : N → N → N}
    (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 D P g) (hD : ∀ y m : N, L2.pair y m ∈ D)
    {n : N} (hn : n ∈ P) (m : N) :
    ∃ c : N, PrimRecTrace hf.graph hg.graph n m c := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let φ : BareFormula L2 2 2 :=
    ∃ⁿ (primRecTraceFormula (&(Fin.last 0).castSucc.castSucc)
      (&(Fin.last 1).castSucc) (&(Fin.last 2)))
  have hφ : φ.IsSigma0 1 := .exN (.of_isSigma00 (isSigma00_primRecTraceFormula _ _ _))
  exact induction_of_models_sigma0kInd hI φ hφ ![n] ![hf.graph, hg.graph]
    (P := fun m => ∃ c : N, PrimRecTrace hf.graph hg.graph n m c)
    (fun m => by
      simp only [φ, BareFormula.Realize, BoundedFormula.realize_exN,
        realize_primRecTraceFormula hB hI0, FirstOrder.Language.Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
        Fin.last_zero, Matrix.cons_val_zero])
    (let ⟨c, hc, _⟩ := primRecTrace_base hB hI hCA hf hg hn; ⟨c, hc⟩)
    (fun _ ⟨c, hc⟩ => primRecTrace_step hB hI hCA hf hg hD hn hc) m

private theorem primRecTrace_restrict (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {F G : CodedSet M} {n m c : N}
    (ht : PrimRecTrace F G n (L2.add m L2.one) c) :
    PrimRecTrace F G n m c := by
  obtain ⟨k, hk, a, ha, b, hb, hc, hbase, hstep, huniq⟩ := ht
  exact ⟨k, hk, a, ha, b, hb, hc, hbase,
    fun i hi => hstep i (L2.lt_trans hB hI hi (L2.lt_add_one hB m)),
    fun i hi => huniq i (L2.lt_trans hB hI hi (L2.lt_add_one hB (L2.add m L2.one)))⟩

private def primRecMat
    (op : BareFormula L2 5 3 → BareFormula L2 5 3 → BareFormula L2 5 3) :
    BareFormula L2 2 3 :=
  L2.exLtN (&(Fin.last 0).castSucc + 1)
    (L2.exLtN (&(Fin.last 0).castSucc.castSucc + 1)
      (L2.exLtN (&(Fin.last 0).castSucc.castSucc.castSucc + 1)
        (((&(Fin.last 0).castSucc.castSucc.castSucc.castSucc ='
            L2.pairTerm
              (L2.pairTerm (&(Fin.last 2).castSucc.castSucc) (&(Fin.last 3).castSucc))
              (&(Fin.last 4))) ⊓
            .bdMem (&(Fin.last 3).castSucc) 2) ⊓
          op ((primRecTraceFormula (&(Fin.last 3).castSucc) (&(Fin.last 2).castSucc.castSucc)
              (&(Fin.last 1).castSucc.castSucc.castSucc)).liftS)
            (primRecTraceValFormula (&(Fin.last 2).castSucc.castSucc) (&(Fin.last 4))
              (&(Fin.last 1).castSucc.castSucc.castSucc)))))

private theorem realize_primRecMat (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {op : BareFormula L2 5 3 → BareFormula L2 5 3 → BareFormula L2 5 3}
    {opR : Prop → Prop → Prop}
    (hop : ∀ (φ ψ : BareFormula L2 5 3) (xs : Fin 5 → N) (Xs : Fin 3 → CodedSet M),
      BoundedFormula.Realize (op φ ψ) M Empty.elim xs Empty.elim Xs ↔
        opR (BoundedFormula.Realize φ M Empty.elim xs Empty.elim Xs)
          (BoundedFormula.Realize ψ M Empty.elim xs Empty.elim Xs))
    {F G P : CodedSet M} {p c : N} :
    BoundedFormula.Realize (primRecMat op) M Empty.elim (Fin.snoc (Fin.snoc Fin.elim0 p) c)
      Empty.elim ![F, G, P] ↔
      ∃ m : N, L2.lt m (L2.add p L2.one) ∧
        ∃ n : N, L2.lt n (L2.add p L2.one) ∧
        ∃ y : N, L2.lt y (L2.add p L2.one) ∧
          (p = L2.pair (L2.pair m n) y ∧ n ∈ P) ∧
          opR (PrimRecTrace F G n m c) (PrimRecTraceVal m y c) := by
  have hset : (fun i : Fin 2 => ![F, G, P] i.castSucc) = ![F, G] :=
    funext fun i => by fin_cases i <;> rfl
  simp only [primRecMat, L2.realize_exLtN, BoundedFormula.realize_inf,
    BoundedFormula.realize_equal, L2.realize_pairTerm, BoundedFormula.realize_bdMem,
    BoundedFormula.realize_liftS, hop, hset,
    realize_primRecTraceFormula hB hI0, realize_primRecTraceValFormula hB hI0,
    L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val]

private theorem primRec_sigma_iff_pi (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {D P : CodedSet M} (hD : ∀ y m : N, L2.pair y m ∈ D) {f : N → N} {g : N → N → N}
    (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 D P g)
    (hex : ∀ m : N, ∀ n ∈ P, ∃ c : N, PrimRecTrace hf.graph hg.graph n m c) (p : N) :
    BareFormula.Realize (∃ⁿ primRecMat (· ⊓ ·)) M (Fin.snoc Fin.elim0 p)
        ![hf.graph, hg.graph, P] ↔
      BareFormula.Realize (∀ⁿ primRecMat (· ⟹ ·)) M (Fin.snoc Fin.elim0 p)
        ![hf.graph, hg.graph, P] := by
  simp only [BareFormula.Realize, BoundedFormula.realize_exN, BoundedFormula.realize_allN,
    realize_primRecMat hB hI0 (op := (· ⊓ ·)) (opR := (· ∧ ·))
      (fun _ _ _ _ => BoundedFormula.realize_inf),
    realize_primRecMat hB hI0 (op := (· ⟹ ·)) (opR := (· → ·))
      (fun _ _ _ _ => BoundedFormula.realize_imp)]
  constructor
  · rintro ⟨c, m, hm, n, hn, y, hy, ⟨hp, hnP⟩, ht, hv⟩ c'
    refine ⟨m, hm, n, hn, y, hy, ⟨hp, hnP⟩, fun ht' => ?_⟩
    obtain ⟨y', hv'⟩ := primRecTrace_val_of_trace hB hI0 ht'
    exact primRecTrace_unique hB hI0 hf hg hD hnP ht' ht hv' hv ▸ hv'
  · intro hall
    obtain ⟨m, hm, n, hn, y, hy, ⟨hp, hnP⟩, -⟩ := hall L2.zero
    obtain ⟨c₀, hc₀⟩ := hex m n hnP
    obtain ⟨_, _, _, _, _, _, ⟨hp', _⟩, himp⟩ := hall c₀
    obtain ⟨hmn, rfl⟩ := (L2.pair_inj hB hI0).mp (hp.symm.trans hp')
    obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI0).mp hmn
    exact ⟨c₀, m, hm, n, hn, y, hy, ⟨hp, hnP⟩, hc₀, himp hc₀⟩

/-- Graph coding for the primitive-recursion function defined by the unique output of valid
`β`-traces. -/
private theorem isCodedFun2_of_primRecTrace (hM : M ⊨ RCA0)
    {U D P : CodedSet M} (hU : ∀ x : N, x ∈ U) (hD : ∀ y m : N, L2.pair y m ∈ D)
    {f : N → N} {g h : N → N → N} (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 D P g)
    (hiff_trace : ∀ m n y : N, n ∈ P →
      (y = h m n ↔ ∃ c : N, PrimRecTrace hf.graph hg.graph n m c ∧ PrimRecTraceVal m y c)) :
    M.IsCodedFun2 U P h := by
  have hB := (models_RCA0_iff.mp hM).1
  have hCA := (models_RCA0_iff.mp hM).2.2
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hex : ∀ m : N, ∀ n ∈ P, ∃ c : N, PrimRecTrace hf.graph hg.graph n m c := fun m n hn =>
    let ⟨c, hc, _⟩ := (hiff_trace m n (h m n) hn).mp rfl
    ⟨c, hc⟩
  have hσ : (∃ⁿ primRecMat (· ⊓ ·)).IsSigma0 1 := .exN (.of_isSigma00 (by
    simp [primRecMat, (isSigma00_primRecTraceFormula _ _ _).liftS,
      isSigma00_primRecTraceValFormula]))
  have hπ : (∀ⁿ primRecMat (· ⟹ ·)).IsPi0 1 := .allN (.of_isSigma00 (by
    simp [primRecMat, (isSigma00_primRecTraceFormula _ _ _).liftS,
      isSigma00_primRecTraceValFormula]))
  obtain ⟨G, hG⟩ :=
    (M.satisfies_deltaCAInstance (∃ⁿ primRecMat (· ⊓ ·)) (∀ⁿ primRecMat (· ⟹ ·))).mp
      (models_delta0kCA_iff.mp hCA 0 3 (∃ⁿ primRecMat (· ⊓ ·)) (∀ⁿ primRecMat (· ⟹ ·)) hσ hπ)
      Fin.elim0 ![hf.graph, hg.graph, P] (primRec_sigma_iff_pi hB hI0 hD hf hg hex)
  rw [Model.isCodedFun2_def]
  have hGeq : (G : Set N) =
      Set.image2 (fun m n => L2.pair (L2.pair m n) (h m n)) (U : Set N) (P : Set N) :=
    Set.ext fun p => by
      rw [SetLike.mem_coe, hG p, Set.mem_image2]
      simp only [BareFormula.Realize, BoundedFormula.realize_exN,
        realize_primRecMat hB hI0 (op := (· ⊓ ·)) (fun _ _ _ _ => BoundedFormula.realize_inf),
        SetLike.mem_coe]
      constructor
      · rintro ⟨c, m, -, n, -, y, -, ⟨hp, hnP⟩, ht, hv⟩
        exact ⟨m, hU m, n, hnP, by rw [← (hiff_trace m n y hnP).mpr ⟨c, ht, hv⟩, hp]⟩
      · rintro ⟨m, -, n, hnP, rfl⟩
        obtain ⟨c, ht, hv⟩ := (hiff_trace m n (h m n) hnP).mp rfl
        have hmn := L2.left_le_pair hB hI0 (L2.pair m n) (h m n)
        exact ⟨c, m, (L2.lt_add_one_iff hB).mpr
            (L2.le_trans hB hI0 (L2.left_le_pair hB hI0 m n) hmn),
          n, (L2.lt_add_one_iff hB).mpr (L2.le_trans hB hI0 (L2.right_le_pair hB hI0 m n) hmn),
          h m n, (L2.lt_add_one_iff hB).mpr (L2.right_le_pair hB hI0 _ _), ⟨rfl, hnP⟩, ht, hv⟩
  exact hGeq ▸ G.coe_mem_sets

private theorem primrec_unique_of_graph (hI : M ⊨ sigma0kInd 1)
    {r : ℕ} (t : L2.Term (Empty ⊕ Fin (r + 1))) (ρ : Fin r → N)
    {G₁ G₂ : CodedSet M} {a : N} {g : N → N → N} {h₁ h₂ : N → N}
    (hmem₁ : ∀ m y : N, L2.pair (t.realize (Sum.elim Empty.elim (Fin.snoc ρ m))) y ∈ G₁ ↔
      y = h₁ m)
    (hmem₂ : ∀ m y : N, L2.pair (t.realize (Sum.elim Empty.elim (Fin.snoc ρ m))) y ∈ G₂ ↔
      y = h₂ m)
    (h1 : h₁ L2.zero = a ∧ ∀ m : N, h₁ (L2.add m L2.one) = g (h₁ m) m)
    (h2 : h₂ L2.zero = a ∧ ∀ m : N, h₂ (L2.add m L2.one) = g (h₂ m) m) :
    ∀ m : N, h₁ m = h₂ m := by
  let ψ : BareFormula L2 (r + 1) 2 :=
    ∃ⁿ (.bdMem (L2.pairTerm (t.liftAt 1 (r + 1)) (&(Fin.last (r + 1)))) 0 ⊓
      .bdMem (L2.pairTerm (t.liftAt 1 (r + 1)) (&(Fin.last (r + 1)))) 1)
  have hψ : ψ.IsSigma0 1 := .exN (.of_isSigma00 (by simp))
  intro m
  obtain ⟨y, hy₁, hy₂⟩ := induction_of_models_sigma0kInd hI ψ hψ ρ ![G₁, G₂]
    (P := fun m => ∃ y : N,
      L2.pair (t.realize (Sum.elim Empty.elim (Fin.snoc ρ m))) y ∈ G₁ ∧
      L2.pair (t.realize (Sum.elim Empty.elim (Fin.snoc ρ m))) y ∈ G₂)
    (fun m => by
      simp only [ψ, BareFormula.Realize, BoundedFormula.realize_exN, BoundedFormula.realize_inf,
        BoundedFormula.realize_bdMem, L2.realize_pairTerm,
        FirstOrder.Language.Term.realize_liftAt_one_snoc,
        FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
        Fin.snoc_last, Matrix.cons_val_zero, Matrix.cons_val_one])
    ⟨a, (hmem₁ L2.zero a).mpr h1.1.symm, (hmem₂ L2.zero a).mpr h2.1.symm⟩
    (fun m ⟨y, hy₁, hy₂⟩ => by
      have e1 : y = h₁ m := (hmem₁ m y).mp hy₁
      have e2 : y = h₂ m := (hmem₂ m y).mp hy₂
      exact ⟨g y m,
        e1 ▸ (hmem₁ (L2.add m L2.one) (g (h₁ m) m)).mpr (h1.2 m).symm,
        e2 ▸ (hmem₂ (L2.add m L2.one) (g (h₂ m) m)).mpr (h2.2 m).symm⟩) m
  rw [← (hmem₁ m y).mp hy₁, ← (hmem₂ m y).mp hy₂]

/-- Uniqueness of coded functions satisfying a primitive recursion scheme on `U × P`. -/
theorem primrec_unique (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {U P : CodedSet M} (hU : ∀ x : N, x ∈ U)
    {f : N → N} {g h₁ h₂ : N → N → N}
    (hh₁ : M.IsCodedFun2 U P h₁) (hh₂ : M.IsCodedFun2 U P h₂)
    (h1 : ∀ n ∈ P, h₁ L2.zero n = f n ∧
      ∀ m : N, h₁ (L2.add m L2.one) n = g (L2.pair (h₁ m n) m) n)
    (h2 : ∀ n ∈ P, h₂ L2.zero n = f n ∧
      ∀ m : N, h₂ (L2.add m L2.one) n = g (L2.pair (h₂ m n) m) n) :
    ∀ m : N, ∀ n ∈ P, h₁ m n = h₂ m n := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  intro m n hn
  exact primrec_unique_of_graph hI (L2.pairTerm (&(Fin.last 1)) (&(Fin.last 0).castSucc)) ![n]
    (G₁ := hh₁.graph) (G₂ := hh₂.graph)
    (fun k y => by
      simp only [L2.realize_pairTerm, Function.comp_apply, FirstOrder.Language.Term.realize_var,
        Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Fin.last_zero, Matrix.cons_val_zero]
      exact hh₁.pair_mem_graph_iff hB hI0 (hU k) hn)
    (fun k y => by
      simp only [L2.realize_pairTerm, Function.comp_apply, FirstOrder.Language.Term.realize_var,
        Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Fin.last_zero, Matrix.cons_val_zero]
      exact hh₂.pair_mem_graph_iff hB hI0 (hU k) hn)
    (g := fun y k => g (L2.pair y k) n) (h1 n hn) (h2 n hn) m

/-- Uniqueness of coded unary functions satisfying a unary primitive recursion scheme on `U`. -/
theorem primrec_unary_unique (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    {U : CodedSet M} (hU : ∀ x : N, x ∈ U)
    {a : N} {g : N → N → N} {h₁ h₂ : N → N}
    (hh₁ : M.IsCodedFun U h₁) (hh₂ : M.IsCodedFun U h₂)
    (h1 : h₁ L2.zero = a ∧ ∀ m : N, h₁ (L2.add m L2.one) = g (h₁ m) m)
    (h2 : h₂ L2.zero = a ∧ ∀ m : N, h₂ (L2.add m L2.one) = g (h₂ m) m) :
    ∀ m : N, h₁ m = h₂ m := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  exact primrec_unique_of_graph hI (&(Fin.last 0)) Fin.elim0
    (G₁ := hh₁.graph) (G₂ := hh₂.graph)
    (fun k y => by
      simp only [Function.comp_apply, FirstOrder.Language.Term.realize_var, Sum.elim_inr,
        Fin.snoc_last]
      exact hh₁.pair_mem_graph_iff hB hI0 (hU k))
    (fun k y => by
      simp only [Function.comp_apply, FirstOrder.Language.Term.realize_var, Sum.elim_inr,
        Fin.snoc_last]
      exact hh₂.pair_mem_graph_iff hB hI0 (hU k))
    h1 h2

private theorem primRec_step_eq (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {D P : CodedSet M} (hD : ∀ y m : N, L2.pair y m ∈ D) {f : N → N} {g h : N → N → N}
    (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 D P g) {n m : N} (hn : n ∈ P)
    (hiff_trace : ∀ m n y : N, n ∈ P →
      (y = h m n ↔ ∃ c : N, PrimRecTrace hf.graph hg.graph n m c ∧ PrimRecTraceVal m y c)) :
    h (L2.add m L2.one) n = g (L2.pair (h m n) m) n := by
  obtain ⟨c, ht, -⟩ := (hiff_trace (L2.add m L2.one) n (h (L2.add m L2.one) n) hn).mp rfl
  have htr : PrimRecTrace hf.graph hg.graph n m c := primRecTrace_restrict hB hI0 ht
  have ⟨k, hk, a, ha, b, hb, hc, _, hstep, _⟩ := ht
  obtain ⟨y₁, _, y₂, _, hbv1, hbv2, hgv⟩ := hstep m (L2.lt_add_one hB m)
  have heq2 : h (L2.add m L2.one) n = y₂ :=
    ((hiff_trace (L2.add m L2.one) n y₂ hn).mpr ⟨c, ht, k, hk, a, ha, b, hb, hc, hbv2⟩).symm
  have heq1 : y₁ = h m n :=
    (hiff_trace m n y₁ hn).mpr ⟨c, htr, k, hk, a, ha, b, hb, hc, hbv1⟩
  rw [heq2, (hg.pair_mem_graph_iff hB hI0 (hD _ _) hn).mp hgv, heq1]

/-- Closure under primitive recursion in any model of `RCA₀`: given a universal domain `U`, a
coded step domain `D` containing all quadratic pairs, a coded parameter domain `P`, and coded
functions `f` on `P` and `g` on `D × P`, there is a coded function `h` on `U × P` satisfying
`h(0, n) = f(n)` and `h(m + 1, n) = g((h(m, n), m), n)` [S, II.3.4]. -/
theorem exists_primrec (hM : M ⊨ RCA0) (U D P : CodedSet M) (hU : ∀ x : N, x ∈ U)
    (hD : ∀ y m : N, L2.pair y m ∈ D) (f : N → N) (g : N → N → N)
    (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 D P g) :
    ∃ h : N → N → N, M.IsCodedFun2 U P h ∧
      ∀ n ∈ P, h L2.zero n = f n ∧
        ∀ m : N, h (L2.add m L2.one) n = g (L2.pair (h m n) m) n := by
  classical
  have hB := (models_RCA0_iff.mp hM).1
  have hI := (models_RCA0_iff.mp hM).2.1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA0 := models_sigma0kCA_zero_of_models_RCA0 hM
  have hex : ∀ m : N, ∀ n ∈ P,
      ∃ y : N, ∃ c : N, PrimRecTrace hf.graph hg.graph n m c ∧ PrimRecTraceVal m y c := by
    intro m n hn
    obtain ⟨c, hc⟩ := primRecTrace_exists hB hI hCA0 hf hg hD hn m
    obtain ⟨y, hy⟩ := primRecTrace_val_of_trace hB hI0 hc
    exact ⟨y, c, hc, hy⟩
  let h : N → N → N := fun m n =>
    if hn : n ∈ P then (hex m n hn).choose else L2.zero
  have hh_spec : ∀ m : N, ∀ n ∈ P,
      ∃ c : N, PrimRecTrace hf.graph hg.graph n m c ∧ PrimRecTraceVal m (h m n) c := by
    intro m n hn
    simpa [h, dite_eq_left hn] using (hex m n hn).choose_spec
  have hiff_trace : ∀ m n y : N, n ∈ P →
      (y = h m n ↔ ∃ c : N, PrimRecTrace hf.graph hg.graph n m c ∧ PrimRecTraceVal m y c) := by
    intro m n y hn
    obtain ⟨c₀, hc₀, hv₀⟩ := hh_spec m n hn
    exact ⟨fun he => ⟨c₀, hc₀, he ▸ hv₀⟩,
      fun ⟨c, hc, hv⟩ => primRecTrace_unique hB hI0 hf hg hD hn hc hc₀ hv hv₀⟩
  refine ⟨h, isCodedFun2_of_primRecTrace hM hU hD hf hg hiff_trace,
    fun n hn => ⟨?_, fun m => primRec_step_eq hB hI0 hD hf hg hn hiff_trace⟩⟩
  obtain ⟨c, ht, hv⟩ := primRecTrace_base hB hI hCA0 hf hg hn
  exact ((hiff_trace L2.zero n (f n) hn).mpr ⟨c, ht, hv⟩).symm

/-- Unary primitive recursion in `RCA₀`: given a coded binary step function `g` and initial value
`a`, there is a coded unary function `h` with `h(0) = a` and `h(m + 1) = g(h(m), m)`. -/
theorem exists_primrec_unary (hM : M ⊨ RCA0) (U : CodedSet M) (hU : ∀ x : N, x ∈ U)
    (a : N) (g : N → N → N) (hg : M.IsCodedFun2 U U g) :
    ∃ h : N → N, M.IsCodedFun U h ∧ h L2.zero = a ∧
      ∀ m : N, h (L2.add m L2.one) = g (h m) m := by
  have hB := (models_RCA0_iff.mp hM).1
  have hCA := (models_RCA0_iff.mp hM).2.2
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA0 := models_sigma0kCA_zero_of_models_RCA0 hM
  let D : CodedSet M :=
    ⟨(U : Set N).codedProd (U : Set N), L2.codedProd_mem_sets hB hI0 hCA0 U U⟩
  have hD : ∀ y m : N, L2.pair y m ∈ D := fun y m =>
    (CodedSet.mem_mk _ _).mpr ((Set.pair_mem_codedProd_iff hB hI0).mpr ⟨hU y, hU m⟩)
  have hinj : Function.Injective (Function.uncurry (L2.pair : N → N → N)) :=
    Function.Injective2.uncurry fun _ _ _ _ h => (L2.pair_inj hB hI0).mp h
  let gStep : N → N → N := fun x _ =>
    Function.extend (Function.uncurry L2.pair) (Function.uncurry g) (fun _ => L2.zero) x
  have hgStep_pair : ∀ y m n : N, gStep (L2.pair y m) n = g y m := fun y m _ =>
    hinj.extend_apply (Function.uncurry g) (fun _ => L2.zero) (y, m)
  let φ : BareFormula L2 3 1 :=
    .bdMem (L2.pairTerm (&(Fin.last 0).castSucc.castSucc) (&(Fin.last 2))) 0
  have hgStep : M.IsCodedFun2 D U gStep :=
    Model.isCodedFun2_of_sigma00_graph hB hI0 hCA0 φ (by simp [φ]) Fin.elim0 ![hg.graph]
      fun x hx n _ z => by
        obtain ⟨y, -, m, -, rfl⟩ := Set.mem_codedProd.mp ((CodedSet.mem_mk _ _).mp hx)
        rw [hgStep_pair y m n]
        simp only [φ, BareFormula.Realize, BoundedFormula.realize_bdMem, L2.realize_pairTerm,
          FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
          Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero]
        exact hg.pair_mem_graph_iff hB hI0 (hU y) (hU m)
  obtain ⟨H, hH, hHrec⟩ := exists_primrec hM U D U hU hD (fun _ => a) gStep
    (Model.isCodedFun_const hB hI0 hCA0 U a) hgStep
  have hh : M.IsCodedFun U (fun m => H m L2.zero) :=
    Model.IsCodedFun2.comp hB hI0 hCA
      (Model.isCodedFun_id hB hI0 hCA0 U)
      (Model.isCodedFun_const hB hI0 hCA0 U L2.zero) hH
      (fun x _ => hU x) (fun _ _ => hU L2.zero)
  refine ⟨fun m => H m L2.zero, hh, (hHrec L2.zero (hU L2.zero)).1, fun m => ?_⟩
  dsimp only
  rw [(hHrec L2.zero (hU L2.zero)).2 m, hgStep_pair (H m L2.zero) m L2.zero]

/-- Total exponentiation `m ↦ 2^m` exists as a coded function in every model of `RCA₀`. -/
theorem exists_two_pow (hM : M ⊨ RCA0) :
    ∃ f : N → N, M.IsCodedFun (codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)) f ∧
      f L2.zero = L2.one ∧ ∀ m : N, f (L2.add m L2.one) = L2.add (f m) (f m) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA0 := models_sigma0kCA_zero_of_models_RCA0 hM
  let U := codedUniv hCA0
  have hdouble : M.IsCodedFun2 U U (fun y _ => L2.add y y) :=
    (Model.isCodedFun2_of_term hB hI0 hCA0 U U
      (&(Fin.last 0).castSucc + &(Fin.last 0).castSucc : L2.Term (Empty ⊕ Fin 2)) Fin.elim0).congr
      fun y _ m _ => by
        simp only [L2.realize_add, FirstOrder.Language.Term.realize_var, Function.comp_apply,
          Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
  exact exists_primrec_unary hM U (mem_codedUniv hCA0) L2.one (fun y _ => L2.add y y) hdouble

/-- Total factorial `m ↦ m!` exists as a coded function in every model of `RCA₀`. -/
theorem exists_factorial (hM : M ⊨ RCA0) :
    ∃ f : N → N, M.IsCodedFun (codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)) f ∧
      f L2.zero = L2.one ∧ ∀ m : N, f (L2.add m L2.one) = L2.mul (f m) (L2.add m L2.one) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA0 := models_sigma0kCA_zero_of_models_RCA0 hM
  let U := codedUniv hCA0
  have hstep : M.IsCodedFun2 U U (fun y m => L2.mul y (L2.add m L2.one)) :=
    (Model.isCodedFun2_of_term hB hI0 hCA0 U U
      (&(Fin.last 0).castSucc * (&(Fin.last 1) + 1) : L2.Term (Empty ⊕ Fin 2)) Fin.elim0).congr
      fun y _ m _ => by
        simp only [L2.realize_mul, L2.realize_add, L2.realize_one,
          FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
          Fin.snoc_castSucc, Fin.snoc_last]
  exact exists_primrec_unary hM U (mem_codedUniv hCA0) L2.one
    (fun y m => L2.mul y (L2.add m L2.one)) hstep

end PrimitiveRecursion

end TauCeti.SecondOrderArithmetic
