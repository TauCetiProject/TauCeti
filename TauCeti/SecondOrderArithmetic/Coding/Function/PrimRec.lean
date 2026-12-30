/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.FiniteSet
public import TauCeti.SecondOrderArithmetic.Coding.Function.Basic
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import TauCeti.ModelTheory.Semantics

/-!
# Primitive recursion in models of `RCA₀`

This file proves uniqueness and existence of coded functions defined by primitive recursion inside
arbitrary models of `RCA₀`, using Gödel's `β`-encoding of finite computation traces
[S, §II.3.4]. As direct consequences, total exponentiation `m ↦ 2^m` and factorial `m ↦ m!` exist
as coded functions in every model of `RCA₀`.

## Main results

* `TauCeti.SecondOrderArithmetic.primrec_unique`: uniqueness of coded functions satisfying a
  primitive recursion scheme on `U × P`.
* `TauCeti.SecondOrderArithmetic.exists_primrec`: closure of coded functions under primitive
  recursion with parameters.
* `TauCeti.SecondOrderArithmetic.exists_primrec_unary`: parameter-free unary primitive recursion.
* `TauCeti.SecondOrderArithmetic.exists_pow_two` and `exists_factorial`: totality of `m ↦ 2^m`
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

omit [L2.Structure N] in
private theorem snoc_castAdd_one {n : ℕ} (xs : Fin n → N) (a : N) :
    (fun i : Fin n => Fin.snoc (α := fun _ => N) xs a (i.castAdd 1)) = xs :=
  funext fun i => by rw [← Fin.castSucc_castAdd, Fin.snoc_castSucc]; rfl

omit [L2.Structure N] in
private theorem snoc_castAdd_two {n : ℕ} (xs : Fin n → N) (a b : N) :
    (fun i : Fin n => Fin.snoc (α := fun _ => N) (Fin.snoc xs a) b (i.castAdd 2)) = xs :=
  funext fun i => by
    rw [← Fin.castSucc_castAdd, Fin.snoc_castSucc, ← Fin.castSucc_castAdd, Fin.snoc_castSucc]; rfl

omit [L2.Structure N] in
private theorem snoc_castAdd_three {n : ℕ} (xs : Fin n → N) (a b c : N) :
    (fun i : Fin n =>
      Fin.snoc (α := fun _ => N) (Fin.snoc (Fin.snoc xs a) b) c (i.castAdd 3)) = xs :=
  funext fun i => by
    rw [← Fin.castSucc_castAdd, Fin.snoc_castSucc]
    exact congrFun (snoc_castAdd_two xs a b) i

omit [L2.Structure N] in
private theorem snoc_castAdd_four {n : ℕ} (xs : Fin n → N) (a b c d : N) :
    (fun i : Fin n =>
      Fin.snoc (α := fun _ => N) (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) d
        (i.castAdd 4)) = xs :=
  funext fun i => by
    rw [← Fin.castSucc_castAdd, Fin.snoc_castSucc]
    exact congrFun (snoc_castAdd_three xs a b c) i

omit [L2.Structure N] in
private theorem snoc_castAdd_six {n : ℕ} (xs : Fin n → N) (a b c d e f : N) :
    (fun i : Fin n =>
      Fin.snoc (α := fun _ => N)
        (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c) d) e) f
        (i.castAdd 6)) = xs :=
  funext fun i => by
    rw [← Fin.castSucc_castAdd, Fin.snoc_castSucc, ← Fin.castSucc_castAdd, Fin.snoc_castSucc]
    exact congrFun (snoc_castAdd_four xs a b c d) i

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
    Function.comp_def, snoc_castAdd_one, snoc_castAdd_two, snoc_castAdd_three]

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
    Function.comp_def, snoc_castAdd_one, snoc_castAdd_two, snoc_castAdd_three,
    snoc_castAdd_four, snoc_castAdd_six, and_assoc, and_imp]

private theorem primRecTrace_unique (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {U P : CodedSet M} {f : N → N} {g : N → N → N}
    (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 U P g) (hU : ∀ x : N, x ∈ U)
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
        (hg.pair_mem_graph_iff hB hI (hU _) hn).mp hg1,
        (hg.pair_mem_graph_iff hB hI (hU _) hn).mp hg2, hv])
  obtain ⟨k₁', _, a₁', _, b₁', _, hc₁', hbv₁⟩ := hv₁
  obtain ⟨k₂', _, a₂', _, b₂', _, hc₂', hbv₂⟩ := hv₂
  obtain ⟨rfl, hp₁⟩ := (L2.pair_inj hB hI).mp (hc₁.symm.trans hc₁')
  obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp hp₁
  obtain ⟨rfl, hp₂⟩ := (L2.pair_inj hB hI).mp (hc₂.symm.trans hc₂')
  obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI).mp hp₂
  exact hind m (L2.lt_add_one hB m)
    y₁ (L2.lt_of_le_of_lt hB hI (L2.right_le_pair hB hI m y₁) ((L2.betaMem_def _ _ _ _).mp hbv₁).1)
    y₂ (L2.lt_of_le_of_lt hB hI (L2.right_le_pair hB hI m y₂) ((L2.betaMem_def _ _ _ _).mp hbv₂).1)
    hbv₁ hbv₂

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

private theorem primRecTrace_base (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {U P : CodedSet M} {f : N → N} {g : N → N → N}
    (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 U P g) {n : N} (hn : n ∈ P) :
    ∃ c : N, PrimRecTrace hf.graph hg.graph n L2.zero c ∧ PrimRecTraceVal L2.zero (f n) c := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let p₀ := L2.pair L2.zero (f n)
  let φ : BareFormula L2 2 0 := (&1 =' &0 : BareFormula L2 2 0)
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨S, hS⟩ :=
    (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 1 0 φ hφ) ![p₀] Fin.elim0
  have hmem : ∀ x : N, x ∈ S ↔ x = p₀ := fun x => by simpa [φ] using hS x
  obtain ⟨c, hcRep⟩ := L2.exists_representsFiniteSet hB hI S
    ⟨L2.add p₀ L2.one, fun x hx => by rw [(hmem x).mp hx]; exact L2.lt_add_one hB p₀⟩
  obtain ⟨k, a, b, hc, hbeta⟩ := (L2.representsFiniteSet_def _ _).mp hcRep
  have hbp₀ : L2.BetaMem k a b p₀ := (hbeta p₀).mp ((hmem p₀).mpr rfl)
  have hfnk : L2.lt (f n) k :=
    L2.lt_of_le_of_lt hB hI0 (L2.right_le_pair hB hI0 L2.zero (f n))
      ((L2.betaMem_def _ _ _ _).mp hbp₀).1
  obtain ⟨hk, ha, hb⟩ := L2.lt_add_one_of_eq_pair_pair hB hI0 hc
  refine ⟨c, ⟨k, hk, a, ha, b, hb, hc,
    ⟨f n, hfnk, hbp₀, (hf.pair_mem_graph_iff hB hI0 hn).mpr rfl⟩,
    fun i hi => absurd hi (L2.not_lt_zero hB i), fun i _ y₁ _ y₂ _ h1 h2 => ?_⟩,
    k, hk, a, ha, b, hb, hc, hbp₀⟩
  have e1 : L2.pair i y₁ = p₀ := (hmem _).mp ((hbeta _).mpr h1)
  have e2 : L2.pair i y₂ = p₀ := (hmem _).mp ((hbeta _).mpr h2)
  exact ((L2.pair_inj hB hI0).mp (e1.trans e2.symm)).2

/-- Build a coded set extending the `β`-set `(k, a, b)` restricted to indices `< m1` by `pnew`. -/
private theorem exists_trace_step_code (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) (k a b m1 pnew : N) :
    ∃ c₂ k₂ a₂ b₂ : N, c₂ = L2.pair k₂ (L2.pair a₂ b₂) ∧
      ∀ p : N, L2.BetaMem k₂ a₂ b₂ p ↔
        (L2.BetaMem k a b p ∧ ∃ i : N, L2.lt i m1 ∧ ∃ y : N, L2.lt y k ∧ p = L2.pair i y) ∨
          p = pnew := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  let φ : BareFormula L2 6 0 :=
    (L2.exLtN (&0) (L2.exLtN (&0) ((&5 =' L2.pairTerm (&6) (&7)) ⊓
        L2.betaMemFormula (&0) (&1) (&2) (&5))) ⊓
      L2.exLtN (&3) (L2.exLtN (&0) (&5 =' L2.pairTerm (&6) (&7)))) ⊔
      (&5 =' &4)
  have hφ : φ.IsSigma0 0 := .of_isSigma00 (by simp [φ])
  obtain ⟨S, hS⟩ := (M.satisfies_caInstance φ).mp (models_sigma0kCA_iff.mp hCA 5 0 φ hφ)
    ![k, a, b, m1, pnew] Fin.elim0
  have hmem : ∀ p : N, p ∈ S ↔
      (L2.BetaMem k a b p ∧ ∃ i : N, L2.lt i m1 ∧ ∃ y : N, L2.lt y k ∧ p = L2.pair i y) ∨
        p = pnew := fun p => by
    have hraw := hS p
    simp only [φ, BareFormula.Realize, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
      L2.realize_exLtN, BoundedFormula.realize_equal, L2.realize_pairTerm,
      L2.realize_betaMemFormula hB hI0, FirstOrder.Language.Term.realize_var,
      Function.comp_apply, Sum.elim_inr] at hraw
    rw [hraw]
    refine or_congr_left ⟨fun ⟨⟨_, _, _, _, _, hb⟩, h⟩ => ⟨hb, h⟩,
      fun ⟨hb, i, hi, y, hy, hp⟩ => ⟨⟨i,
        L2.lt_of_le_of_lt hB hI0 (hp ▸ L2.left_le_pair hB hI0 i y)
          ((L2.betaMem_def _ _ _ _).mp hb).1, y, hy, hp, hb⟩, ⟨i, hi, y, hy, hp⟩⟩⟩
  have hSbd : Set.Bounded L2.lt (S : Set N) := ⟨L2.add k (L2.add pnew L2.one), fun p hp => by
    rcases (hmem p).mp hp with ⟨hb, _⟩ | rfl
    · exact L2.lt_of_lt_of_le hB hI0 ((L2.betaMem_def _ _ _ _).mp hb).1
        (L2.le_add_right hB hI0 _ _)
    · exact L2.lt_of_lt_of_le hB hI0 (L2.lt_add_one hB _) (L2.le_add_left hB hI0 _ _)⟩
  obtain ⟨c₂, hc₂Rep⟩ := L2.exists_representsFiniteSet hB hI S hSbd
  obtain ⟨k₂, a₂, b₂, hc₂, hbeta₂⟩ := (L2.representsFiniteSet_def _ _).mp hc₂Rep
  exact ⟨c₂, k₂, a₂, b₂, hc₂, fun p => (hbeta₂ p).symm.trans (hmem p)⟩

private theorem primRecTrace_step (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (hCA : M ⊨ sigma0kCA 0) {U P : CodedSet M} {f : N → N} {g : N → N → N}
    (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 U P g) (hU : ∀ x : N, x ∈ U)
    {n m c : N} (hn : n ∈ P) (ht : PrimRecTrace hf.graph hg.graph n m c) :
    ∃ c' : N, PrimRecTrace hf.graph hg.graph n (L2.add m L2.one) c' := by
  have hI0 : M ⊨ sigma0kInd 0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨ym, hvm⟩ := primRecTrace_val_of_trace hB hI0 ht
  obtain ⟨k, _, a, _, b, _, hc, hbase, hstep, huniq⟩ := ht
  obtain ⟨k', _, a', _, b', _, hc', hbm⟩ := hvm
  obtain ⟨rfl, hp'⟩ := (L2.pair_inj hB hI0).mp (hc.symm.trans hc')
  obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI0).mp hp'
  let yn := g (L2.pair ym m) n
  let m1 := L2.add m L2.one
  obtain ⟨c₂, k₂, a₂, b₂, hc₂, hbeta₂⟩ :=
    exists_trace_step_code hB hI hCA k a b m1 (L2.pair m1 yn)
  obtain ⟨hk₂, ha₂, hb₂⟩ := L2.lt_add_one_of_eq_pair_pair hB hI0 hc₂
  have hkeep : ∀ i y, L2.lt i m1 → L2.lt y k →
      L2.BetaMem k a b (L2.pair i y) → L2.BetaMem k₂ a₂ b₂ (L2.pair i y) :=
    fun i y hi hy hb => (hbeta₂ _).mpr (.inl ⟨hb, i, hi, y, hy, rfl⟩)
  have hnew : L2.BetaMem k₂ a₂ b₂ (L2.pair m1 yn) := (hbeta₂ _).mpr (.inr rfl)
  have hlt_k : ∀ {c₀ i y}, L2.BetaMem c₀ a₂ b₂ (L2.pair i y) → L2.lt y c₀ :=
    fun hb => L2.lt_of_le_of_lt hB hI0 (L2.right_le_pair hB hI0 _ _)
      ((L2.betaMem_def _ _ _ _).mp hb).1
  refine ⟨c₂, k₂, hk₂, a₂, ha₂, b₂, hb₂, hc₂, ?_, ?_, ?_⟩
  · obtain ⟨y₀, hy₀, hb0, hf0⟩ := hbase
    have hb0₂ := hkeep L2.zero y₀ ((L2.lt_add_one_iff hB).mpr (L2.zero_le hB hI0 m)) hy₀ hb0
    exact ⟨y₀, hlt_k hb0₂, hb0₂, hf0⟩
  · intro i hi
    rcases (L2.le_def i m).mp ((L2.lt_add_one_iff hB).mp hi) with him | rfl
    · obtain ⟨y₁, hy₁, y₂, hy₂, hb1, hb2, hg12⟩ := hstep i him
      have hb1₂ := hkeep i y₁ (L2.lt_trans hB hI0 him (L2.lt_add_one hB m)) hy₁ hb1
      have hb2₂ := hkeep (L2.add i L2.one) y₂ ((L2.add_one_lt_add_one_iff hB hI0).mpr him) hy₂ hb2
      exact ⟨y₁, hlt_k hb1₂, y₂, hlt_k hb2₂, hb1₂, hb2₂, hg12⟩
    · have hbm₂ := hkeep i ym (L2.lt_add_one hB i)
        (L2.lt_of_le_of_lt hB hI0 (L2.right_le_pair hB hI0 i ym)
          ((L2.betaMem_def _ _ _ _).mp hbm).1) hbm
      exact ⟨ym, hlt_k hbm₂, yn, hlt_k hnew, hbm₂, hnew,
        (hg.pair_mem_graph_iff hB hI0 (hU _) hn).mpr rfl⟩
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
    (hCA : M ⊨ sigma0kCA 0) {U P : CodedSet M} {f : N → N} {g : N → N → N}
    (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 U P g) (hU : ∀ x : N, x ∈ U)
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
    (fun _ ⟨c, hc⟩ => primRecTrace_step hB hI hCA hf hg hU hn hc) m

private theorem primRecTrace_restrict (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {F G : CodedSet M} {n m c : N}
    (ht : PrimRecTrace F G n (L2.add m L2.one) c) :
    PrimRecTrace F G n m c := by
  obtain ⟨k, hk, a, ha, b, hb, hc, hbase, hstep, huniq⟩ := ht
  exact ⟨k, hk, a, ha, b, hb, hc, hbase,
    fun i hi => hstep i (L2.lt_trans hB hI hi (L2.lt_add_one hB m)),
    fun i hi => huniq i (L2.lt_trans hB hI hi (L2.lt_add_one hB (L2.add m L2.one)))⟩

private def primRecSigmaMat : BareFormula L2 2 3 :=
  L2.exLtN (&(Fin.last 0).castSucc + 1)
    (L2.exLtN (&(Fin.last 0).castSucc.castSucc + 1)
      (L2.exLtN (&(Fin.last 0).castSucc.castSucc.castSucc + 1)
        (((&(Fin.last 0).castSucc.castSucc.castSucc.castSucc ='
            L2.pairTerm
              (L2.pairTerm (&(Fin.last 2).castSucc.castSucc) (&(Fin.last 3).castSucc))
              (&(Fin.last 4))) ⊓
            .bdMem (&(Fin.last 3).castSucc) 2) ⊓
          ((primRecTraceFormula (&(Fin.last 3).castSucc) (&(Fin.last 2).castSucc.castSucc)
              (&(Fin.last 1).castSucc.castSucc.castSucc)).liftS ⊓
            primRecTraceValFormula (&(Fin.last 2).castSucc.castSucc) (&(Fin.last 4))
              (&(Fin.last 1).castSucc.castSucc.castSucc)))))

private def primRecPiMat : BareFormula L2 2 3 :=
  L2.exLtN (&(Fin.last 0).castSucc + 1)
    (L2.exLtN (&(Fin.last 0).castSucc.castSucc + 1)
      (L2.exLtN (&(Fin.last 0).castSucc.castSucc.castSucc + 1)
        (((&(Fin.last 0).castSucc.castSucc.castSucc.castSucc ='
            L2.pairTerm
              (L2.pairTerm (&(Fin.last 2).castSucc.castSucc) (&(Fin.last 3).castSucc))
              (&(Fin.last 4))) ⊓
            .bdMem (&(Fin.last 3).castSucc) 2) ⊓
          ((primRecTraceFormula (&(Fin.last 3).castSucc) (&(Fin.last 2).castSucc.castSucc)
              (&(Fin.last 1).castSucc.castSucc.castSucc)).liftS ⟹
            primRecTraceValFormula (&(Fin.last 2).castSucc.castSucc) (&(Fin.last 4))
              (&(Fin.last 1).castSucc.castSucc.castSucc)))))

private theorem primRec_sigma_iff_pi (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {U P : CodedSet M} (hU : ∀ x : N, x ∈ U) {f : N → N} {g h : N → N → N}
    (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 U P g)
    (hh_spec : ∀ m : N, ∀ n ∈ P,
      ∃ c : N, PrimRecTrace hf.graph hg.graph n m c ∧ PrimRecTraceVal m (h m n) c) (p : N) :
    BareFormula.Realize (∃ⁿ primRecSigmaMat) M (Fin.snoc Fin.elim0 p) ![hf.graph, hg.graph, P] ↔
      BareFormula.Realize (∀ⁿ primRecPiMat) M (Fin.snoc Fin.elim0 p) ![hf.graph, hg.graph, P] := by
  have hset : (fun i : Fin 2 => ![hf.graph, hg.graph, P] i.castSucc) = ![hf.graph, hg.graph] :=
    funext fun i => by fin_cases i <;> rfl
  simp only [primRecSigmaMat, primRecPiMat, BareFormula.Realize, BoundedFormula.realize_exN,
    BoundedFormula.realize_allN, L2.realize_exLtN, BoundedFormula.realize_inf,
    BoundedFormula.realize_imp, BoundedFormula.realize_equal, L2.realize_pairTerm,
    BoundedFormula.realize_bdMem, BoundedFormula.realize_liftS, hset,
    realize_primRecTraceFormula hB hI0, realize_primRecTraceValFormula hB hI0,
    L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val]
  constructor
  · rintro ⟨c, m, hm, n, hn, y, hy, ⟨hp, hnP⟩, ht, hv⟩ c'
    refine ⟨m, hm, n, hn, y, hy, ⟨hp, hnP⟩, fun ht' => ?_⟩
    obtain ⟨y', hv'⟩ := primRecTrace_val_of_trace hB hI0 ht'
    exact primRecTrace_unique hB hI0 hf hg hU hnP ht' ht hv' hv ▸ hv'
  · intro hall
    obtain ⟨m, hm, n, hn, y, hy, ⟨hp, hnP⟩, -⟩ := hall L2.zero
    obtain ⟨c₀, hc₀, -⟩ := hh_spec m n hnP
    obtain ⟨_, _, _, _, _, _, ⟨hp', _⟩, himp⟩ := hall c₀
    obtain ⟨hmn, rfl⟩ := (L2.pair_inj hB hI0).mp (hp.symm.trans hp')
    obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI0).mp hmn
    exact ⟨c₀, m, hm, n, hn, y, hy, ⟨hp, hnP⟩, hc₀, himp hc₀⟩

/-- Graph coding for the primitive-recursion function defined via unique `β`-traces. -/
private theorem isCodedFun2_of_primRecTrace (hM : M ⊨ RCA0)
    {U P : CodedSet M} (hU : ∀ x : N, x ∈ U) {f : N → N} {g h : N → N → N}
    (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 U P g)
    (hh_spec : ∀ m : N, ∀ n ∈ P,
      ∃ c : N, PrimRecTrace hf.graph hg.graph n m c ∧ PrimRecTraceVal m (h m n) c)
    (hiff_trace : ∀ m n y : N, n ∈ P →
      (y = h m n ↔ ∃ c : N, PrimRecTrace hf.graph hg.graph n m c ∧ PrimRecTraceVal m y c)) :
    M.IsCodedFun2 U P h := by
  have hB := (models_RCA0_iff.mp hM).1
  have hCA := (models_RCA0_iff.mp hM).2.2
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hσ : (∃ⁿ primRecSigmaMat).IsSigma0 1 := .exN (.of_isSigma00 (by
    simp [primRecSigmaMat, (isSigma00_primRecTraceFormula _ _ _).liftS,
      isSigma00_primRecTraceValFormula]))
  have hπ : (∀ⁿ primRecPiMat).IsPi0 1 := .allN (.of_isSigma00 (by
    simp [primRecPiMat, (isSigma00_primRecTraceFormula _ _ _).liftS,
      isSigma00_primRecTraceValFormula]))
  obtain ⟨G, hG⟩ := (M.satisfies_deltaCAInstance (∃ⁿ primRecSigmaMat) (∀ⁿ primRecPiMat)).mp
    (models_delta0kCA_iff.mp hCA 0 3 (∃ⁿ primRecSigmaMat) (∀ⁿ primRecPiMat) hσ hπ)
    Fin.elim0 ![hf.graph, hg.graph, P] (primRec_sigma_iff_pi hB hI0 hU hf hg hh_spec)
  have hset : (fun i : Fin 2 => ![hf.graph, hg.graph, P] i.castSucc) = ![hf.graph, hg.graph] :=
    funext fun i => by fin_cases i <;> rfl
  rw [Model.isCodedFun2_def]
  have hGeq : (G : Set N) =
      {p : N | ∃ m ∈ U, ∃ n ∈ P, p = L2.pair (L2.pair m n) (h m n)} := Set.ext fun p => by
    rw [SetLike.mem_coe, hG p]
    simp only [primRecSigmaMat, BareFormula.Realize, BoundedFormula.realize_exN, L2.realize_exLtN,
      BoundedFormula.realize_inf, BoundedFormula.realize_equal, L2.realize_pairTerm,
      BoundedFormula.realize_bdMem, BoundedFormula.realize_liftS, hset,
      realize_primRecTraceFormula hB hI0, realize_primRecTraceValFormula hB hI0,
      L2.realize_add, L2.realize_one, FirstOrder.Language.Term.realize_var,
      Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
      Matrix.cons_val, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, m, -, n, -, y, -, ⟨hp, hnP⟩, ht, hv⟩
      exact ⟨m, hU m, n, hnP, by rwa [(hiff_trace m n y hnP).mpr ⟨c, ht, hv⟩] at hp⟩
    · rintro ⟨m, -, n, hnP, rfl⟩
      obtain ⟨c, ht, hv⟩ := hh_spec m n hnP
      have hmn := L2.left_le_pair hB hI0 (L2.pair m n) (h m n)
      exact ⟨c, m, (L2.lt_add_one_iff hB).mpr
          (L2.le_trans hB hI0 (L2.left_le_pair hB hI0 m n) hmn),
        n, (L2.lt_add_one_iff hB).mpr (L2.le_trans hB hI0 (L2.right_le_pair hB hI0 m n) hmn),
        h m n, (L2.lt_add_one_iff hB).mpr (L2.right_le_pair hB hI0 _ _), ⟨rfl, hnP⟩, ht, hv⟩
  exact hGeq ▸ G.coe_mem_sets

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
  let ψ : BareFormula L2 2 2 :=
    ∃ⁿ (.bdMem (L2.pairTerm (L2.pairTerm (&(Fin.last 1).castSucc) (&(Fin.last 0).castSucc.castSucc))
          (&(Fin.last 2))) 0 ⊓
      .bdMem (L2.pairTerm (L2.pairTerm (&(Fin.last 1).castSucc) (&(Fin.last 0).castSucc.castSucc))
          (&(Fin.last 2))) 1)
  have hψ : ψ.IsSigma0 1 := .exN (.of_isSigma00 (by simp))
  obtain ⟨y, hy₁, hy₂⟩ := induction_of_models_sigma0kInd hI ψ hψ ![n] ![hh₁.graph, hh₂.graph]
    (P := fun m => ∃ y : N, L2.pair (L2.pair m n) y ∈ hh₁.graph ∧
      L2.pair (L2.pair m n) y ∈ hh₂.graph)
    (fun m => by
      simp only [ψ, BareFormula.Realize, BoundedFormula.realize_exN, BoundedFormula.realize_inf,
        BoundedFormula.realize_bdMem, L2.realize_pairTerm, FirstOrder.Language.Term.realize_var,
        Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rfl)
    ⟨f n, (hh₁.pair_mem_graph_iff hB hI0 (hU _) hn).mpr (h1 n hn).1.symm,
      (hh₂.pair_mem_graph_iff hB hI0 (hU _) hn).mpr (h2 n hn).1.symm⟩
    (fun m ⟨y, hy₁, hy₂⟩ => by
      have e1 : y = h₁ m n := (hh₁.pair_mem_graph_iff hB hI0 (hU _) hn).mp hy₁
      have e2 : y = h₂ m n := (hh₂.pair_mem_graph_iff hB hI0 (hU _) hn).mp hy₂
      exact ⟨g (L2.pair y m) n,
        e1 ▸ (hh₁.pair_mem_graph_iff hB hI0 (hU _) hn).mpr ((h1 n hn).2 m).symm,
        e2 ▸ (hh₂.pair_mem_graph_iff hB hI0 (hU _) hn).mpr ((h2 n hn).2 m).symm⟩) m
  rw [← (hh₁.pair_mem_graph_iff hB hI0 (hU _) hn).mp hy₁,
    ← (hh₂.pair_mem_graph_iff hB hI0 (hU _) hn).mp hy₂]

private theorem primRec_step_eq (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    {U P : CodedSet M} (hU : ∀ x : N, x ∈ U) {f : N → N} {g h : N → N → N}
    (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 U P g)
    {n m c : N} (hn : n ∈ P)
    (ht : PrimRecTrace hf.graph hg.graph n (L2.add m L2.one) c)
    (hv : PrimRecTraceVal (L2.add m L2.one) (h (L2.add m L2.one) n) c)
    (hiff_trace : ∀ m n y : N, n ∈ P →
      (y = h m n ↔ ∃ c : N, PrimRecTrace hf.graph hg.graph n m c ∧ PrimRecTraceVal m y c)) :
    h (L2.add m L2.one) n = g (L2.pair (h m n) m) n := by
  have htr : PrimRecTrace hf.graph hg.graph n m c := primRecTrace_restrict hB hI0 ht
  obtain ⟨k, _, a, _, b, _, hc, _, hstep, huniq⟩ := ht
  obtain ⟨y₁, _, y₂, hy₂, hbv1, hbv2, hgv⟩ := hstep m (L2.lt_add_one hB m)
  obtain ⟨k', _, a', _, b', _, hc', hbm1⟩ := hv
  obtain ⟨rfl, hp'⟩ := (L2.pair_inj hB hI0).mp (hc.symm.trans hc')
  obtain ⟨rfl, rfl⟩ := (L2.pair_inj hB hI0).mp hp'
  have hy₂k : L2.lt (h (L2.add m L2.one) n) k :=
    L2.lt_of_le_of_lt hB hI0 (L2.right_le_pair hB hI0 _ _)
      ((L2.betaMem_def _ _ _ _).mp hbm1).1
  have heq2 : h (L2.add m L2.one) n = y₂ :=
    huniq (L2.add m L2.one) (L2.lt_add_one hB _) _ hy₂k y₂ hy₂ hbm1 hbv2
  obtain ⟨hk, ha, hb⟩ := L2.lt_add_one_of_eq_pair_pair hB hI0 hc
  have heq1 : y₁ = h m n :=
    (hiff_trace m n y₁ hn).mpr ⟨c, htr, k, hk, a, ha, b, hb, hc, hbv1⟩
  rw [heq2, (hg.pair_mem_graph_iff hB hI0 (hU _) hn).mp hgv, heq1]

/-- Closure under primitive recursion in any model of `RCA₀`: given a universal domain `U`, a
coded parameter domain `P`, and coded functions `f` on `P` and `g` on `U × P`, there is a coded
function `h` on `U × P` satisfying `h(0, n) = f(n)` and `h(m + 1, n) = g((h(m, n), m), n)`
[S, II.3.4]. -/
theorem exists_primrec (hM : M ⊨ RCA0) (U P : CodedSet M) (hU : ∀ x : N, x ∈ U)
    (f : N → N) (g : N → N → N) (hf : M.IsCodedFun P f) (hg : M.IsCodedFun2 U P g) :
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
    obtain ⟨c, hc⟩ := primRecTrace_exists hB hI hCA0 hf hg hU hn m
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
      fun ⟨c, hc, hv⟩ => primRecTrace_unique hB hI0 hf hg hU hn hc hc₀ hv hv₀⟩
  refine ⟨h, isCodedFun2_of_primRecTrace hM hU hf hg hh_spec hiff_trace,
    fun n hn => ⟨?_, fun m => ?_⟩⟩
  · obtain ⟨c, ht, hv⟩ := primRecTrace_base hB hI hCA0 hf hg hn
    exact ((hiff_trace L2.zero n (f n) hn).mpr ⟨c, ht, hv⟩).symm
  · obtain ⟨c, ht, hv⟩ := hh_spec (L2.add m L2.one) n hn
    exact primRec_step_eq hB hI0 hU hf hg hn ht hv hiff_trace

private def unpairStepFormula : BareFormula L2 3 1 :=
  (L2.exLtN (&(Fin.last 0).castSucc.castSucc + 1)
    (L2.exLtN (&(Fin.last 0).castSucc.castSucc.castSucc + 1)
      ((&(Fin.last 0).castSucc.castSucc.castSucc.castSucc ='
          L2.pairTerm (&(Fin.last 3).castSucc) (&(Fin.last 4))) ⊓
        .bdMem (L2.pairTerm (L2.pairTerm (&(Fin.last 3).castSucc) (&(Fin.last 4)))
          (&(Fin.last 2).castSucc.castSucc)) 0))) ⊔
  ((∼(L2.exLtN (&(Fin.last 0).castSucc.castSucc + 1)
      (L2.exLtN (&(Fin.last 0).castSucc.castSucc.castSucc + 1)
        (&(Fin.last 0).castSucc.castSucc.castSucc.castSucc ='
          L2.pairTerm (&(Fin.last 3).castSucc) (&(Fin.last 4)))))) ⊓
    (&(Fin.last 2) =' 0))

private theorem isCodedFun2_unpair_step (hB : M ⊨ basicAxioms) (hI0 : M ⊨ sigma0kInd 0)
    (hCA0 : M ⊨ sigma0kCA 0) {U : CodedSet M} (hU : ∀ x : N, x ∈ U)
    {g : N → N → N} (hg : M.IsCodedFun2 U U g) :
    ∃ gStep : N → N → N, M.IsCodedFun2 U U gStep ∧
      ∀ y m n : N, gStep (L2.pair y m) n = g y m := by
  classical
  let gStep : N → N → N := fun x _ =>
    if hx : ∃ y m : N, x = L2.pair y m then g hx.choose hx.choose_spec.choose else L2.zero
  have hgStep_pair : ∀ y m n : N, gStep (L2.pair y m) n = g y m := by
    intro y m n
    have hex : ∃ y' m' : N, L2.pair y m = L2.pair y' m' := ⟨y, m, rfl⟩
    simp only [gStep, dite_eq_left hex]
    obtain ⟨hye, hme⟩ := (L2.pair_inj hB hI0).mp hex.choose_spec.choose_spec
    exact congrArg₂ g hye.symm hme.symm
  refine ⟨gStep, Model.isCodedFun2_of_sigma00_graph hB hI0 hCA0 unpairStepFormula
    (by simp [unpairStepFormula]) Fin.elim0 ![hg.graph] fun x _ n _ z => ?_, hgStep_pair⟩
  simp only [unpairStepFormula, BareFormula.Realize, BoundedFormula.realize_sup,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, L2.realize_exLtN,
    BoundedFormula.realize_equal, L2.realize_pairTerm, BoundedFormula.realize_bdMem,
    L2.realize_add, L2.realize_one, L2.realize_zero, FirstOrder.Language.Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero]
  by_cases hex : ∃ y m : N, x = L2.pair y m
  · obtain ⟨y, m, rfl⟩ := hex
    have hpair : ∃ y', L2.lt y' (L2.add (L2.pair y m) L2.one) ∧
        ∃ m', L2.lt m' (L2.add (L2.pair y m) L2.one) ∧ L2.pair y m = L2.pair y' m' :=
      ⟨y, (L2.lt_add_one_iff hB).mpr (L2.left_le_pair hB hI0 y m),
        m, (L2.lt_add_one_iff hB).mpr (L2.right_le_pair hB hI0 y m), rfl⟩
    rw [hgStep_pair y m n]
    constructor
    · rintro (⟨_, -, _, -, hp, hmem⟩ | ⟨hnot, _⟩)
      · obtain ⟨h1, h2⟩ := (L2.pair_inj hB hI0).mp hp
        exact (hg.pair_mem_graph_iff hB hI0 (hU _) (hU _)).mp (h1 ▸ h2 ▸ hmem)
      · exact absurd hpair hnot
    · exact fun hz => .inl ⟨y, (L2.lt_add_one_iff hB).mpr (L2.left_le_pair hB hI0 y m),
        m, (L2.lt_add_one_iff hB).mpr (L2.right_le_pair hB hI0 y m),
        rfl, (hg.pair_mem_graph_iff hB hI0 (hU _) (hU _)).mpr hz⟩
  · have hnot : ¬ ∃ y', L2.lt y' (L2.add x L2.one) ∧
        ∃ m', L2.lt m' (L2.add x L2.one) ∧ x = L2.pair y' m' :=
      fun ⟨y', _, m', _, hp⟩ => hex ⟨y', m', hp⟩
    simp only [gStep, dite_eq_right hex]
    constructor
    · rintro (⟨y', -, m', -, hp, _⟩ | ⟨_, hz⟩)
      · exact absurd ⟨y', m', hp⟩ hex
      · exact hz
    · exact fun hz => .inr ⟨hnot, hz⟩

/-- Unary primitive recursion in `RCA₀`: given a coded binary step function `g` and initial value
`a`, there is a coded unary function `h` with `h(0) = a` and `h(m + 1) = g(h(m), m)`. -/
theorem exists_primrec_unary (hM : M ⊨ RCA0) (U : CodedSet M) (hU : ∀ x : N, x ∈ U)
    (a : N) (g : N → N → N) (hg : M.IsCodedFun2 U U g) :
    ∃ h : N → N, M.IsCodedFun U h ∧ h L2.zero = a ∧
      ∀ m : N, h (L2.add m L2.one) = g (h m) m := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA0 := models_sigma0kCA_zero_of_models_RCA0 hM
  obtain ⟨gStep, hgStep, hgStep_pair⟩ := isCodedFun2_unpair_step hB hI0 hCA0 hU hg
  obtain ⟨H, hH, hHrec⟩ := exists_primrec hM U U hU (fun _ => a) gStep
    (Model.isCodedFun_const hB hI0 hCA0 U a) hgStep
  let ψ : BareFormula L2 2 1 :=
    .bdMem (L2.pairTerm (L2.pairTerm (&(Fin.last 0).castSucc) 0) (&(Fin.last 1))) 0
  have hh : M.IsCodedFun U (fun m => H m L2.zero) :=
    Model.isCodedFun_of_sigma00_graph hB hI0 hCA0 ψ (by simp [ψ]) Fin.elim0 ![hH.graph]
      fun m _ y => by
        simp only [ψ, BareFormula.Realize, BoundedFormula.realize_bdMem, L2.realize_pairTerm,
          L2.realize_zero, FirstOrder.Language.Term.realize_var, Function.comp_apply,
          Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc, Matrix.cons_val_zero]
        exact hH.pair_mem_graph_iff hB hI0 (hU m) (hU L2.zero)
  refine ⟨fun m => H m L2.zero, hh, (hHrec L2.zero (hU L2.zero)).1, fun m => ?_⟩
  dsimp only
  rw [(hHrec L2.zero (hU L2.zero)).2 m, hgStep_pair (H m L2.zero) m L2.zero]

/-- Total exponentiation `m ↦ 2^m` exists as a coded function in every model of `RCA₀`. -/
theorem exists_pow_two (hM : M ⊨ RCA0) :
    ∃ f : N → N, M.IsCodedFun (L2.codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)) f ∧
      f L2.zero = L2.one ∧ ∀ m : N, f (L2.add m L2.one) = L2.add (f m) (f m) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA0 := models_sigma0kCA_zero_of_models_RCA0 hM
  let U := L2.codedUniv hCA0
  have hdouble : M.IsCodedFun2 U U (fun y _ => L2.add y y) :=
    (Model.isCodedFun2_of_term hB hI0 hCA0 U U
      (&(Fin.last 0).castSucc + &(Fin.last 0).castSucc : L2.Term (Empty ⊕ Fin 2)) Fin.elim0).congr
      fun y _ m _ => by
        simp only [L2.realize_add, FirstOrder.Language.Term.realize_var, Function.comp_apply,
          Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
  exact exists_primrec_unary hM U (L2.mem_codedUniv hCA0) L2.one (fun y _ => L2.add y y) hdouble

/-- Total factorial `m ↦ m!` exists as a coded function in every model of `RCA₀`. -/
theorem exists_factorial (hM : M ⊨ RCA0) :
    ∃ f : N → N, M.IsCodedFun (L2.codedUniv (models_sigma0kCA_zero_of_models_RCA0 hM)) f ∧
      f L2.zero = L2.one ∧ ∀ m : N, f (L2.add m L2.one) = L2.mul (f m) (L2.add m L2.one) := by
  have hB := (models_RCA0_iff.mp hM).1
  have hI0 := models_sigma0kInd_zero_of_models_RCA0 hM
  have hCA0 := models_sigma0kCA_zero_of_models_RCA0 hM
  let U := L2.codedUniv hCA0
  have hstep : M.IsCodedFun2 U U (fun y m => L2.mul y (L2.add m L2.one)) :=
    (Model.isCodedFun2_of_term hB hI0 hCA0 U U
      (&(Fin.last 0).castSucc * (&(Fin.last 1) + 1) : L2.Term (Empty ⊕ Fin 2)) Fin.elim0).congr
      fun y _ m _ => by
        simp only [L2.realize_mul, L2.realize_add, L2.realize_one,
          FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
          Fin.snoc_castSucc, Fin.snoc_last]
  exact exists_primrec_unary hM U (L2.mem_codedUniv hCA0) L2.one
    (fun y m => L2.mul y (L2.add m L2.one)) hstep

end PrimitiveRecursion

end TauCeti.SecondOrderArithmetic
