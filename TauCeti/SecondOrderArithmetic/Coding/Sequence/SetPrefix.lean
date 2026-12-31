/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Sequence.Formula
import TauCeti.SecondOrderArithmetic.Subsystems.BoundedComprehension
import TauCeti.ModelTheory.Semantics

/-!
# Finite prefixes of coded sets

A set `X` determines a binary sequence by its characteristic function. We identify `X[m]`
with the canonical sequence code of its first `m` bits, including when `m` is nonstandard.
The bounded formula `L2.isSetPrefixFormula` lets a number quantifier range over these
prefixes in the formalized Kleene normal form theorem.

## References

* S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., §§II.2.6–7.
-/

public section

universe u u' v v' w

open TauCeti.SecondOrderArithmetic TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

namespace TauCeti.SecondOrder.CodedSet

variable {N : Type w} [L2.Structure N] {M : Model N}

-- Code just the bounded graph. This avoids a comprehension assumption for the
-- characteristic function on the whole carrier.
private theorem exists_bit_graph (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (X : CodedSet M) [DecidablePred (· ∈ X)] (m : N) :
    ∃ c : N, L2.IsSeqCode c m ∧ ∀ i j : N, L2.lt i m →
      (L2.SeqAt c i j ↔ j = if i ∈ X then L2.one else L2.zero) := by
  have hI0 := hI.mono (sigma0kInd_mono zero_le_one)
  let φ : BareFormula L2 2 1 :=
    L2.exPairFormula (&1) (L2.ltFormula (&2) (&0) ⊓
      ((.bdMem (&2) 0 ⊓ (&3 =' 1)) ⊔ (∼(.bdMem (&2) 0) ⊓ (&3 =' 0))))
  let bound := L2.pair m (L2.add L2.one L2.one)
  obtain ⟨c, hc, -⟩ := existsUnique_codesFiniteSet_bounded_sigma01 hB hI φ
    (.of_isSigma00 (by simp [φ])) ![m] ![X] bound
  obtain ⟨k, a, b, hc, hmem⟩ := L2.codesFiniteSet_iff_exists_isCanonBeta.mp hc
  have bits (p : N) : L2.BetaMem k a b p ↔
      ∃ i, L2.lt i m ∧ p = L2.pair i (if i ∈ X then L2.one else L2.zero) := by
    rw [← hmem]
    simp only [Set.mem_ofPred_eq, φ, BareFormula.Realize, L2.realize_exPairFormula hB hI0,
      BoundedFormula.realize_inf, BoundedFormula.realize_sup, BoundedFormula.realize_not,
      L2.realize_ltFormula, BoundedFormula.realize_bdMem, BoundedFormula.realize_equal,
      FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr, L2.realize_one,
      L2.realize_zero, Matrix.Fin.snoc_vecCons, Matrix.Fin.snoc_vecEmpty, Matrix.cons_val]
    constructor
    · rintro ⟨-, i, j, rfl, hi, ⟨hx, rfl⟩ | ⟨hx, rfl⟩⟩ <;> exact ⟨i, hi, by simp [hx]⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨L2.pair_lt_pair_of_lt hB hI0 hi ((L2.lt_add_one_iff hB).mpr ?_),
        i, _, rfl, hi, ?_⟩
      · split
        · exact L2.le_refl _
        · exact L2.zero_le hB hI0 _
      · by_cases hx : i ∈ X <;> simp [hx]
  have hval (i j : N) (hi : L2.lt i m) :
      L2.BetaMem k a b (L2.pair i j) ↔ j = if i ∈ X then L2.one else L2.zero := by
    simp [bits, L2.pair_inj hB hI0, hi, and_left_comm]
  refine ⟨c, (L2.isSeqCode_def _ _).mpr ⟨k, a, b, hc, ?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := (bits p).mp hp
    exact ⟨i, _, hi, rfl⟩
  · exact fun i hi => (existsUnique_congr fun j => hval i j hi).mpr existsUnique_eq
  · exact fun i j hi => (L2.seqAt_iff_betaMem_of_isCanonBeta hB hI0 hc).trans (hval i j hi)

/-- The first `m` bits of `X` have a unique canonical binary sequence code. -/
theorem existsUnique_binaryPrefix (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 1)
    (X : CodedSet M) (m : N) :
    ∃! c : N, L2.IsBinarySeqCode c m ∧
      ∀ i : N, L2.lt i m → (L2.SeqAt c i L2.one ↔ i ∈ X) := by
  classical
  have hI0 := hI.mono (sigma0kInd_mono zero_le_one)
  obtain ⟨c, hc, hval⟩ := exists_bit_graph hB hI X m
  refine ⟨c, ⟨(L2.isBinarySeqCode_def _ _).mpr ⟨hc, ?_⟩, ?_⟩, ?_⟩
  · intro i j hi hj
    rw [(hval i j hi).mp hj]
    split <;> simp
  · intro i hi
    rw [hval i _ hi]
    by_cases h : i ∈ X <;> simp [h, L2.one_ne_zero hB]
  · rintro d ⟨hd, hbits⟩
    refine hd.isSeqCode.ext hB hI0 hc fun i j hi => ?_
    rw [hval i j hi]
    have hentry : L2.SeqAt d i (if i ∈ X then L2.one else L2.zero) := by
      split
      · exact (hbits i hi).mpr ‹i ∈ X›
      · obtain ⟨y, hy, -⟩ := hd.isSeqCode.existsUnique_seqAt hB hI0 hi
        rcases ((L2.isBinarySeqCode_def _ _).mp hd).2 i y hi hy with rfl | rfl
        · exact hy
        · exact absurd ((hbits i hi).mp hy) ‹i ∉ X›
    exact ⟨fun hj => hd.isSeqCode.eq_of_seqAt hB hI0 hj hentry, fun e => e ▸ hentry⟩

end TauCeti.SecondOrder.CodedSet

namespace TauCeti.SecondOrderArithmetic.L2

open FirstOrder.Language (Term)

variable {α : Type u} {β : Type v} {n s : ℕ}

/-- The bounded test that `c` codes the first `m` bits of the set variable `X`. -/
def isSetPrefixFormula (c m : L2.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    BoundedFormula L2 α β n s :=
  isBinarySeqCodeFormula c m ⊓ allLtN m
    (seqAtFormula (c.liftAt 1 n) (&(Fin.last n)) 1 ⇔ .mem (&(Fin.last n)) X)

theorem isSetPrefixFormula_def (c m : L2.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    isSetPrefixFormula c m X = isBinarySeqCodeFormula c m ⊓ allLtN m
      (seqAtFormula (c.liftAt 1 n) (&(Fin.last n)) 1 ⇔ .mem (&(Fin.last n)) X) :=
  (rfl)

@[simp] theorem subst_isSetPrefixFormula {α' : Type u'} (σ : α → L2.Term α')
    (c m : L2.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    (isSetPrefixFormula c m X).subst σ =
      isSetPrefixFormula (c.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (m.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) X := by
  simp [isSetPrefixFormula_def, term_one_def, Term.subst_liftAt]

@[simp] theorem substBoundN_isSetPrefixFormula {k : ℕ} (σ : Fin n → L2.Term (α ⊕ Fin k))
    (c m : L2.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    (isSetPrefixFormula c m X).substBoundN σ =
      isSetPrefixFormula (c.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (m.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) X := by
  simp [isSetPrefixFormula_def, term_one_def, Term.subst_liftAt_one_self_liftSubst]

@[simp] theorem relabel_isSetPrefixFormula {α' : Type u'} {β' : Type v'} (f : α → α') (g : β → β')
    (c m : L2.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    (isSetPrefixFormula c m X).relabel f g =
      isSetPrefixFormula (c.relabel (Sum.map f id)) (m.relabel (Sum.map f id))
        (Sum.map g id X) := by
  simp [isSetPrefixFormula_def, Term.liftAt_one_self, Sum.map_comp_map, term_one_def]
  simp only [Term.relabel_eq_subst, Term.subst_constants]

@[simp] theorem renameS_isSetPrefixFormula {r : ℕ} (τ : Fin s → Fin r)
    (c m : L2.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    (isSetPrefixFormula c m X).renameS τ = isSetPrefixFormula c m (Sum.map id τ X) := by
  cases X <;> simp [isSetPrefixFormula_def]

@[simp] theorem isSigma00_isSetPrefixFormula (c m : L2.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    (isSetPrefixFormula c m X).IsSigma00 := by
  simp [isSetPrefixFormula_def]

/-- A prefix code is binary, and its ones are exactly the members of the set below `m`. -/
@[simp] theorem realize_isSetPrefixFormula {N : Type w} [L2.Structure N] {M : SecondOrder.Model N}
    (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0) {v : α → N} {xs : Fin n → N}
    {V : β → CodedSet M} {Xs : Fin s → CodedSet M} (c m : L2.Term (α ⊕ Fin n)) (X : β ⊕ Fin s) :
    (isSetPrefixFormula c m X).Realize M v xs V Xs ↔
      IsBinarySeqCode (c.realize (Sum.elim v xs)) (m.realize (Sum.elim v xs)) ∧
      ∀ i : N, lt i (m.realize (Sum.elim v xs)) →
        (SeqAt (c.realize (Sum.elim v xs)) i one ↔ i ∈ Sum.elim V Xs X) := by
  simp only [isSetPrefixFormula_def, BoundedFormula.realize_inf,
    realize_isBinarySeqCodeFormula hB hI, realize_allLtN, BoundedFormula.realize_iff,
    realize_seqAtFormula hB hI,
    BoundedFormula.realize_mem, Term.realize_liftAt_one_snoc, Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, realize_one]

end TauCeti.SecondOrderArithmetic.L2
