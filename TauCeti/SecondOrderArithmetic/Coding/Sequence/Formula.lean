/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Coding.Sequence.Basic
import TauCeti.ModelTheory.Semantics

/-!
# Bounded `Σ⁰₀` formulas for coded finite sequences

This file expresses all seven finite-sequence predicates from `Coding.Sequence.Basic` as bounded
`Σ⁰₀` formulas in the language `L₂` of second-order arithmetic [S, II.2.6]:

* `L2.seqAtFormula` for `L2.SeqAt`,
* `L2.isSeqCodeFormula` for `L2.IsSeqCode`,
* `L2.isBinarySeqCodeFormula` for `L2.IsBinarySeqCode`,
* `L2.isSeqPrefixFormula` for `L2.IsSeqPrefix`,
* `L2.extendsSeqFormula` for `L2.ExtendsSeq`,
* `L2.concatSeqFormula` for `L2.ConcatSeq`,
* `L2.isIncSeqFormula` for `L2.IsIncSeq`.

Each formula is equipped with its `*_def` equation, free/bound substitution (`subst_*`,
`substBoundN_*`), relabelling (`relabel_*`), bound set-variable renaming (`renameS_*`),
`IsSigma00` proof, and realization theorem in models of `basicAxioms` and `Σ⁰₀` induction.

## References

* [S] S. G. Simpson, *Subsystems of Second Order Arithmetic*, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §II.2.6.
-/

public section

universe u' u'' v' v'' w

namespace TauCeti.SecondOrderArithmetic.L2

open TauCeti.SecondOrder FirstOrder.Language
open scoped FirstOrder TauCeti.SecondOrder

/-! ### Bounded `Σ⁰₀` formulas for sequence predicates -/

/-- Bounded `Σ⁰₀` formula expressing `L2.SeqAt sc i j`. -/
def seqAtFormula {α : Type u'} {β : Type v'} {n s : ℕ} (sc i j : L2.Term (α ⊕ Fin n)) :
    SecondOrder.BoundedFormula L2 α β n s :=
  exLtN (sc + 1)
    (exLtN (sc.liftAt 1 n + 1)
      (exLtN (sc.liftAt 2 n + 1)
        (isCanonBetaFormula (sc.liftAt 3 n)
            (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 1)).castSucc)
            (&(Fin.last (n + 2))) ⊓
          betaMemFormula (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 1)).castSucc)
            (&(Fin.last (n + 2))) (pairTerm (i.liftAt 3 n) (j.liftAt 3 n)))))

theorem seqAtFormula_def {α : Type u'} {β : Type v'} {n s : ℕ} (sc i j : L2.Term (α ⊕ Fin n)) :
    (seqAtFormula (β := β) (s := s) sc i j) =
      exLtN (sc + 1)
        (exLtN (sc.liftAt 1 n + 1)
          (exLtN (sc.liftAt 2 n + 1)
            (isCanonBetaFormula (sc.liftAt 3 n)
                (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 1)).castSucc)
                (&(Fin.last (n + 2))) ⊓
              betaMemFormula (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 1)).castSucc)
                (&(Fin.last (n + 2))) (pairTerm (i.liftAt 3 n) (j.liftAt 3 n))))) :=
  (rfl)

@[simp] theorem subst_seqAtFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (sc i j : L2.Term (α ⊕ Fin n)) :
    (seqAtFormula sc i j : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      seqAtFormula (sc.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (i.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (j.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [seqAtFormula_def, term_one_def, term_add_def, Term.subst_liftAt]

@[simp] theorem substBoundN_seqAtFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (sc i j : L2.Term (α ⊕ Fin m')) :
    (seqAtFormula sc i j : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      seqAtFormula (sc.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (i.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (j.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [seqAtFormula_def, term_one_def, term_add_def, Term.liftAt_add_one 2,
    Term.liftAt_add_one 1, Term.subst_liftAt_one_self_liftSubst]

@[simp] theorem relabel_seqAtFormula {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (sc i j : L2.Term (α ⊕ Fin n)) :
    (seqAtFormula sc i j : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      seqAtFormula (sc.relabel (Sum.map f id)) (i.relabel (Sum.map f id))
        (j.relabel (Sum.map f id)) := by
  simp only [seqAtFormula_def, relabel_exLtN, SecondOrder.BoundedFormula.relabel_inf,
    relabel_isCanonBetaFormula, relabel_betaMemFormula,
    term_one_def, term_add_def, Term.relabel_eq_subst, Term.subst_functions_apply₂,
    Term.subst_constants, Term.subst, Function.comp_apply, Sum.map_inr, id_eq]
  simp only [← Term.relabel_eq_subst, relabel_pairTerm, Term.relabel_liftAt 1 n f sc,
    Term.relabel_liftAt 2 n f sc, Term.relabel_liftAt 3 n f sc,
    Term.relabel_liftAt 3 n f i, Term.relabel_liftAt 3 n f j]

@[simp] theorem renameS_seqAtFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (sc i j : L2.Term (α ⊕ Fin n)) :
    (seqAtFormula sc i j : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      seqAtFormula sc i j := by
  simp [seqAtFormula_def]

@[simp] theorem isSigma00_seqAtFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (sc i j : L2.Term (α ⊕ Fin n)) :
    (seqAtFormula (β := β) (s := s) sc i j).IsSigma00 := by
  rw [seqAtFormula_def]
  simp

@[simp] theorem realize_seqAtFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (sc i j : L2.Term (α ⊕ Fin n)) :
    (seqAtFormula sc i j).Realize M v xs V Xs ↔
      SeqAt (sc.realize (Sum.elim v xs)) (i.realize (Sum.elim v xs))
        (j.realize (Sum.elim v xs)) := by
  simp only [seqAtFormula_def, seqAt_def, realize_exLtN, SecondOrder.BoundedFormula.realize_inf,
    realize_isCanonBetaFormula hB hI, realize_betaMemFormula hB hI, realize_pairTerm,
    realize_add, realize_one, FirstOrder.Language.Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_self (k := 1), Term.realize_liftAt_self (k := 2),
    Term.realize_liftAt_self (k := 3),
    Fin.snoc_comp_castAdd (m := 2), Fin.snoc_comp_castAdd (m := 1),
    Fin.snoc_comp_castAdd (m := 0), Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  refine ⟨fun ⟨k, _, m, _, nr, _, hc, hm⟩ => ⟨k, m, nr, hc, hm⟩,
    fun ⟨k, m, nr, hc, hm⟩ => ?_⟩
  obtain ⟨hkl, hml, hnl⟩ := lt_add_one_of_eq_pair_pair hB hI ((isCanonBeta_def _ _ _ _).mp hc).1
  exact ⟨k, hkl, m, hml, nr, hnl, hc, hm⟩

/-- Bounded `Σ⁰₀` formula expressing `L2.IsSeqCode sc lc`. -/
def isSeqCodeFormula {α : Type u'} {β : Type v'} {n s : ℕ} (sc lc : L2.Term (α ⊕ Fin n)) :
    SecondOrder.BoundedFormula L2 α β n s :=
  exLtN (sc + 1)
    (exLtN (sc.liftAt 1 n + 1)
      (exLtN (sc.liftAt 2 n + 1)
        (isCanonBetaFormula (sc.liftAt 3 n)
            (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 1)).castSucc)
            (&(Fin.last (n + 2))) ⊓
          allLtN (&(Fin.last n).castSucc.castSucc)
            (betaMemFormula (&(Fin.last n).castSucc.castSucc.castSucc)
                (&(Fin.last (n + 1)).castSucc.castSucc) (&(Fin.last (n + 2)).castSucc)
                (&(Fin.last (n + 3))) ⟹
              exLtN (lc.liftAt 4 n)
                (exLtN (&(Fin.last n).castSucc.castSucc.castSucc.castSucc)
                  (&(Fin.last (n + 3)).castSucc.castSucc ='
                    pairTerm (&(Fin.last (n + 4)).castSucc) (&(Fin.last (n + 5)))))) ⊓
          allLtN (lc.liftAt 3 n)
            (exLtN (&(Fin.last n).castSucc.castSucc.castSucc)
              (betaMemFormula (&(Fin.last n).castSucc.castSucc.castSucc.castSucc)
                  (&(Fin.last (n + 1)).castSucc.castSucc.castSucc)
                  (&(Fin.last (n + 2)).castSucc.castSucc)
                  (pairTerm (&(Fin.last (n + 3)).castSucc) (&(Fin.last (n + 4)))) ⊓
                allLtN (&(Fin.last n).castSucc.castSucc.castSucc.castSucc)
                  (betaMemFormula (&(Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc)
                      (&(Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc)
                      (&(Fin.last (n + 2)).castSucc.castSucc.castSucc)
                      (pairTerm (&(Fin.last (n + 3)).castSucc.castSucc) (&(Fin.last (n + 5)))) ⟹
                    (&(Fin.last (n + 5)) =' &(Fin.last (n + 4)).castSucc)))))))

theorem isSeqCodeFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (sc lc : L2.Term (α ⊕ Fin n)) :
    (isSeqCodeFormula (β := β) (s := s) sc lc) =
      exLtN (sc + 1)
        (exLtN (sc.liftAt 1 n + 1)
          (exLtN (sc.liftAt 2 n + 1)
            (isCanonBetaFormula (sc.liftAt 3 n)
                (&(Fin.last n).castSucc.castSucc) (&(Fin.last (n + 1)).castSucc)
                (&(Fin.last (n + 2))) ⊓
              allLtN (&(Fin.last n).castSucc.castSucc)
                (betaMemFormula (&(Fin.last n).castSucc.castSucc.castSucc)
                    (&(Fin.last (n + 1)).castSucc.castSucc) (&(Fin.last (n + 2)).castSucc)
                    (&(Fin.last (n + 3))) ⟹
                  exLtN (lc.liftAt 4 n)
                    (exLtN (&(Fin.last n).castSucc.castSucc.castSucc.castSucc)
                      (&(Fin.last (n + 3)).castSucc.castSucc ='
                        pairTerm (&(Fin.last (n + 4)).castSucc) (&(Fin.last (n + 5)))))) ⊓
              allLtN (lc.liftAt 3 n)
                (exLtN (&(Fin.last n).castSucc.castSucc.castSucc)
                  (betaMemFormula (&(Fin.last n).castSucc.castSucc.castSucc.castSucc)
                      (&(Fin.last (n + 1)).castSucc.castSucc.castSucc)
                      (&(Fin.last (n + 2)).castSucc.castSucc)
                      (pairTerm (&(Fin.last (n + 3)).castSucc) (&(Fin.last (n + 4)))) ⊓
                    allLtN (&(Fin.last n).castSucc.castSucc.castSucc.castSucc)
                      (betaMemFormula (&(Fin.last n).castSucc.castSucc.castSucc.castSucc.castSucc)
                          (&(Fin.last (n + 1)).castSucc.castSucc.castSucc.castSucc)
                          (&(Fin.last (n + 2)).castSucc.castSucc.castSucc)
                          (pairTerm (&(Fin.last (n + 3)).castSucc.castSucc) (&(Fin.last (n + 5)))) ⟹
                        (&(Fin.last (n + 5)) =' &(Fin.last (n + 4)).castSucc))))))) :=
  (rfl)

@[simp] theorem subst_isSeqCodeFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (sc lc : L2.Term (α ⊕ Fin n)) :
    (isSeqCodeFormula sc lc : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      isSeqCodeFormula (sc.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (lc.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [isSeqCodeFormula_def, term_one_def, term_add_def, Term.subst_liftAt]

@[simp] theorem substBoundN_isSeqCodeFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (sc lc : L2.Term (α ⊕ Fin m')) :
    (isSeqCodeFormula sc lc : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      isSeqCodeFormula (sc.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (lc.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [isSeqCodeFormula_def, term_one_def, term_add_def, Term.liftAt_add_one 3,
    Term.liftAt_add_one 2, Term.liftAt_add_one 1, Term.subst_liftAt_one_self_liftSubst]

@[simp] theorem relabel_isSeqCodeFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β') (sc lc : L2.Term (α ⊕ Fin n)) :
    (isSeqCodeFormula sc lc : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      isSeqCodeFormula (sc.relabel (Sum.map f id)) (lc.relabel (Sum.map f id)) := by
  simp only [isSeqCodeFormula_def, relabel_exLtN, relabel_allLtN,
    SecondOrder.BoundedFormula.relabel_inf, SecondOrder.BoundedFormula.relabel_imp,
    SecondOrder.BoundedFormula.relabel_equal, relabel_isCanonBetaFormula, relabel_betaMemFormula,
    term_one_def, term_add_def, Term.relabel_eq_subst,
    Term.subst_functions_apply₂, Term.subst_constants, Term.subst, Function.comp_apply,
    Sum.map_inr, id_eq]
  simp only [← Term.relabel_eq_subst, relabel_pairTerm, Term.relabel_liftAt 1 n f sc,
    Term.relabel_liftAt 2 n f sc, Term.relabel_liftAt 3 n f sc,
    Term.relabel_liftAt 3 n f lc, Term.relabel_liftAt 4 n f lc]
  simp only [Term.relabel, Sum.map_inr, id_eq]

@[simp] theorem renameS_isSeqCodeFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (sc lc : L2.Term (α ⊕ Fin n)) :
    (isSeqCodeFormula sc lc : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      isSeqCodeFormula sc lc := by
  simp [isSeqCodeFormula_def]

@[simp] theorem isSigma00_isSeqCodeFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (sc lc : L2.Term (α ⊕ Fin n)) :
    (isSeqCodeFormula (β := β) (s := s) sc lc).IsSigma00 := by
  rw [isSeqCodeFormula_def]
  simp

@[simp] theorem realize_isSeqCodeFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (sc lc : L2.Term (α ⊕ Fin n)) :
    (isSeqCodeFormula sc lc).Realize M v xs V Xs ↔
      IsSeqCode (sc.realize (Sum.elim v xs)) (lc.realize (Sum.elim v xs)) := by
  simp only [isSeqCodeFormula_def, isSeqCode_def, realize_exLtN, realize_allLtN,
    SecondOrder.BoundedFormula.realize_inf, SecondOrder.BoundedFormula.realize_imp,
    SecondOrder.BoundedFormula.realize_equal, realize_isCanonBetaFormula hB hI,
    realize_betaMemFormula hB hI, realize_pairTerm, realize_add, realize_one,
    FirstOrder.Language.Term.realize_var, Function.comp_apply, Sum.elim_inr,
    Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_self (k := 1), Term.realize_liftAt_self (k := 2),
    Term.realize_liftAt_self (k := 3), Term.realize_liftAt_self (k := 4),
    Fin.snoc_comp_castAdd (m := 3), Fin.snoc_comp_castAdd (m := 2),
    Fin.snoc_comp_castAdd (m := 1), Fin.snoc_comp_castAdd (m := 0),
    Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  constructor
  · rintro ⟨k, -, m, -, nr, -, ⟨hc, hdom⟩, huniq⟩
    refine ⟨k, m, nr, hc, fun p hp => ?_, fun i hi => ?_⟩
    · obtain ⟨i, hi, j, -, rfl⟩ := hdom p ((betaMem_def _ _ _ _).mp hp).1 hp
      exact ⟨i, j, hi, rfl⟩
    · obtain ⟨j, -, hj, hj_uniq⟩ := huniq i hi
      refine ⟨j, hj, fun j' hj' => hj_uniq j' ?_ hj'⟩
      exact lt_of_le_of_lt hB hI (right_le_pair hB hI i j') ((betaMem_def _ _ _ _).mp hj').1
  · rintro ⟨k, m, nr, hc, hdom, huniq⟩
    obtain ⟨hkl, hml, hnl⟩ := lt_add_one_of_eq_pair_pair hB hI ((isCanonBeta_def _ _ _ _).mp hc).1
    refine ⟨k, hkl, m, hml, nr, hnl, ⟨hc, fun p hpk hp => ?_⟩, fun i hi => ?_⟩
    · obtain ⟨i, j, hi, rfl⟩ := hdom p hp
      exact ⟨i, hi, j, lt_of_le_of_lt hB hI (right_le_pair hB hI i j) hpk, rfl⟩
    · obtain ⟨j, hj, hj_uniq⟩ := huniq i hi
      exact ⟨j, lt_of_le_of_lt hB hI (right_le_pair hB hI i j) ((betaMem_def _ _ _ _).mp hj).1, hj,
        fun j' _ hj' => hj_uniq j' hj'⟩

/-- Bounded `Σ⁰₀` formula expressing `L2.IsBinarySeqCode sc lc`. -/
def isBinarySeqCodeFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (sc lc : L2.Term (α ⊕ Fin n)) : SecondOrder.BoundedFormula L2 α β n s :=
  isSeqCodeFormula sc lc ⊓
    allLtN lc
      (allLtN (sc.liftAt 1 n)
        (seqAtFormula (sc.liftAt 2 n) (&(Fin.last n).castSucc) (&(Fin.last (n + 1))) ⟹
          ((&(Fin.last (n + 1)) =' 0) ⊔ (&(Fin.last (n + 1)) =' 1))))

theorem isBinarySeqCodeFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (sc lc : L2.Term (α ⊕ Fin n)) :
    (isBinarySeqCodeFormula (β := β) (s := s) sc lc) =
      isSeqCodeFormula sc lc ⊓
        allLtN lc
          (allLtN (sc.liftAt 1 n)
            (seqAtFormula (sc.liftAt 2 n) (&(Fin.last n).castSucc) (&(Fin.last (n + 1))) ⟹
              ((&(Fin.last (n + 1)) =' 0) ⊔ (&(Fin.last (n + 1)) =' 1)))) :=
  (rfl)

@[simp] theorem subst_isBinarySeqCodeFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (sc lc : L2.Term (α ⊕ Fin n)) :
    (isBinarySeqCodeFormula sc lc : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      isBinarySeqCodeFormula (sc.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (lc.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [isBinarySeqCodeFormula_def, term_zero_def, term_one_def, Term.subst_liftAt]

@[simp] theorem substBoundN_isBinarySeqCodeFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (sc lc : L2.Term (α ⊕ Fin m')) :
    (isBinarySeqCodeFormula sc lc : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      isBinarySeqCodeFormula (sc.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (lc.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [isBinarySeqCodeFormula_def, term_zero_def, term_one_def, Term.liftAt_add_one 1,
    Term.subst_liftAt_one_self_liftSubst]

@[simp] theorem relabel_isBinarySeqCodeFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β') (sc lc : L2.Term (α ⊕ Fin n)) :
    (isBinarySeqCodeFormula sc lc : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      isBinarySeqCodeFormula (sc.relabel (Sum.map f id)) (lc.relabel (Sum.map f id)) := by
  simp only [isBinarySeqCodeFormula_def, SecondOrder.BoundedFormula.relabel_inf,
    relabel_isSeqCodeFormula, relabel_allLtN, SecondOrder.BoundedFormula.relabel_imp,
    relabel_seqAtFormula, SecondOrder.BoundedFormula.relabel_sup,
    SecondOrder.BoundedFormula.relabel_equal, term_zero_def, term_one_def,
    Term.relabel_eq_subst, Term.subst_constants, Term.subst, Function.comp_apply,
    Sum.map_inr, id_eq]
  simp only [← Term.relabel_eq_subst]
  rw [Term.relabel_liftAt 1 n f sc, Term.relabel_liftAt 2 n f sc]

@[simp] theorem renameS_isBinarySeqCodeFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (sc lc : L2.Term (α ⊕ Fin n)) :
    (isBinarySeqCodeFormula sc lc : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      isBinarySeqCodeFormula sc lc := by
  simp [isBinarySeqCodeFormula_def]

@[simp] theorem isSigma00_isBinarySeqCodeFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (sc lc : L2.Term (α ⊕ Fin n)) :
    (isBinarySeqCodeFormula (β := β) (s := s) sc lc).IsSigma00 := by
  rw [isBinarySeqCodeFormula_def]
  simp

@[simp] theorem realize_isBinarySeqCodeFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (sc lc : L2.Term (α ⊕ Fin n)) :
    (isBinarySeqCodeFormula sc lc).Realize M v xs V Xs ↔
      IsBinarySeqCode (sc.realize (Sum.elim v xs)) (lc.realize (Sum.elim v xs)) := by
  simp only [isBinarySeqCodeFormula_def, isBinarySeqCode_def,
    SecondOrder.BoundedFormula.realize_inf, realize_isSeqCodeFormula hB hI, realize_allLtN,
    SecondOrder.BoundedFormula.realize_imp, realize_seqAtFormula hB hI,
    SecondOrder.BoundedFormula.realize_sup, SecondOrder.BoundedFormula.realize_equal,
    realize_zero, realize_one, FirstOrder.Language.Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_self (k := 1), Term.realize_liftAt_self (k := 2),
    Fin.snoc_comp_castAdd (m := 1), Fin.snoc_comp_castAdd (m := 0),
    Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  exact and_congr_right fun _ =>
    ⟨fun h i j hi hj => h i hi j (hj.lt_right hB hI) hj, fun h i hi j _ hj => h i j hi hj⟩

/-- Bounded `Σ⁰₀` formula expressing `L2.IsSeqPrefix sc tc`. -/
def isSeqPrefixFormula {α : Type u'} {β : Type v'} {n s : ℕ} (sc tc : L2.Term (α ⊕ Fin n)) :
    SecondOrder.BoundedFormula L2 α β n s :=
  exLtN (sc + 1)
    (exLtN (tc.liftAt 1 n + 1)
      (isSeqCodeFormula (sc.liftAt 2 n) (&(Fin.last n).castSucc) ⊓
        isSeqCodeFormula (tc.liftAt 2 n) (&(Fin.last (n + 1))) ⊓
        leFormula (&(Fin.last n).castSucc) (&(Fin.last (n + 1))) ⊓
        allLtN (&(Fin.last n).castSucc)
          (allLtN (sc.liftAt 3 n + tc.liftAt 3 n)
            (seqAtFormula (sc.liftAt 4 n) (&(Fin.last (n + 2)).castSucc) (&(Fin.last (n + 3))) ⇔
              seqAtFormula (tc.liftAt 4 n) (&(Fin.last (n + 2)).castSucc) (&(Fin.last (n + 3)))))))

theorem isSeqPrefixFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (sc tc : L2.Term (α ⊕ Fin n)) :
    (isSeqPrefixFormula (β := β) (s := s) sc tc) =
      exLtN (sc + 1)
        (exLtN (tc.liftAt 1 n + 1)
          (isSeqCodeFormula (sc.liftAt 2 n) (&(Fin.last n).castSucc) ⊓
            isSeqCodeFormula (tc.liftAt 2 n) (&(Fin.last (n + 1))) ⊓
            leFormula (&(Fin.last n).castSucc) (&(Fin.last (n + 1))) ⊓
            allLtN (&(Fin.last n).castSucc)
              (allLtN (sc.liftAt 3 n + tc.liftAt 3 n)
                (seqAtFormula (sc.liftAt 4 n) (&(Fin.last (n + 2)).castSucc)
                    (&(Fin.last (n + 3))) ⇔
                  seqAtFormula (tc.liftAt 4 n) (&(Fin.last (n + 2)).castSucc)
                    (&(Fin.last (n + 3))))))) :=
  (rfl)

@[simp] theorem subst_isSeqPrefixFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (sc tc : L2.Term (α ⊕ Fin n)) :
    (isSeqPrefixFormula sc tc : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      isSeqPrefixFormula (sc.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (tc.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [isSeqPrefixFormula_def, term_one_def, term_add_def, Term.subst_liftAt]

@[simp] theorem substBoundN_isSeqPrefixFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (sc tc : L2.Term (α ⊕ Fin m')) :
    (isSeqPrefixFormula sc tc : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      isSeqPrefixFormula (sc.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (tc.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [isSeqPrefixFormula_def, term_one_def, term_add_def, Term.liftAt_add_one 3,
    Term.liftAt_add_one 2, Term.liftAt_add_one 1, Term.subst_liftAt_one_self_liftSubst]

@[simp] theorem relabel_isSeqPrefixFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β') (sc tc : L2.Term (α ⊕ Fin n)) :
    (isSeqPrefixFormula sc tc : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      isSeqPrefixFormula (sc.relabel (Sum.map f id)) (tc.relabel (Sum.map f id)) := by
  simp only [isSeqPrefixFormula_def, relabel_exLtN, relabel_allLtN,
    SecondOrder.BoundedFormula.relabel_inf, SecondOrder.BoundedFormula.relabel_iff,
    relabel_isSeqCodeFormula, relabel_leFormula, relabel_seqAtFormula,
    term_one_def, term_add_def, Term.relabel_eq_subst, Term.subst_functions_apply₂,
    Term.subst_constants, Term.subst, Function.comp_apply, Sum.map_inr, id_eq]
  simp only [← Term.relabel_eq_subst]
  rw [Term.relabel_liftAt 1 n f tc, Term.relabel_liftAt 2 n f sc, Term.relabel_liftAt 2 n f tc,
    Term.relabel_liftAt 3 n f sc, Term.relabel_liftAt 3 n f tc, Term.relabel_liftAt 4 n f sc,
    Term.relabel_liftAt 4 n f tc]

@[simp] theorem renameS_isSeqPrefixFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (sc tc : L2.Term (α ⊕ Fin n)) :
    (isSeqPrefixFormula sc tc : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      isSeqPrefixFormula sc tc := by
  simp [isSeqPrefixFormula_def]

@[simp] theorem isSigma00_isSeqPrefixFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (sc tc : L2.Term (α ⊕ Fin n)) :
    (isSeqPrefixFormula (β := β) (s := s) sc tc).IsSigma00 := by
  rw [isSeqPrefixFormula_def]
  simp

@[simp] theorem realize_isSeqPrefixFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (sc tc : L2.Term (α ⊕ Fin n)) :
    (isSeqPrefixFormula sc tc).Realize M v xs V Xs ↔
      IsSeqPrefix (sc.realize (Sum.elim v xs)) (tc.realize (Sum.elim v xs)) := by
  simp only [isSeqPrefixFormula_def, isSeqPrefix_def, realize_exLtN, realize_allLtN,
    SecondOrder.BoundedFormula.realize_inf, SecondOrder.BoundedFormula.realize_iff,
    realize_isSeqCodeFormula hB hI, realize_leFormula, realize_seqAtFormula hB hI,
    realize_add, realize_one, FirstOrder.Language.Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_self (k := 1), Term.realize_liftAt_self (k := 2),
    Term.realize_liftAt_self (k := 3), Term.realize_liftAt_self (k := 4),
    Fin.snoc_comp_castAdd (m := 3), Fin.snoc_comp_castAdd (m := 2),
    Fin.snoc_comp_castAdd (m := 1), Fin.snoc_comp_castAdd (m := 0),
    Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  constructor
  · rintro ⟨l₁, -, l₂, -, ⟨⟨hs, ht⟩, h12⟩, heq⟩
    exact ⟨l₁, l₂, hs, ht, h12, fun i j hi =>
      iff_of_lt_add hB hI (fun _ h => h.lt_right hB hI) (fun _ h => h.lt_right hB hI)
        (fun y hy => heq i hi y hy) j⟩
  · rintro ⟨l₁, l₂, hs, ht, h12, heq⟩
    exact ⟨l₁, hs.lt_add_one hB hI, l₂, ht.lt_add_one hB hI, ⟨⟨hs, ht⟩, h12⟩,
      fun i hi j _ => heq i j hi⟩

/-- Bounded `Σ⁰₀` formula expressing `L2.ExtendsSeq sc lc jc s'c`. -/
def extendsSeqFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (sc lc jc s'c : L2.Term (α ⊕ Fin n)) : SecondOrder.BoundedFormula L2 α β n s :=
  isSeqCodeFormula sc lc ⊓
    isSeqCodeFormula s'c (lc + 1) ⊓
    allLtN lc
      (allLtN (sc.liftAt 1 n + s'c.liftAt 1 n)
        (seqAtFormula (sc.liftAt 2 n) (&(Fin.last n).castSucc) (&(Fin.last (n + 1))) ⇔
          seqAtFormula (s'c.liftAt 2 n) (&(Fin.last n).castSucc) (&(Fin.last (n + 1))))) ⊓
    seqAtFormula s'c lc jc

theorem extendsSeqFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (sc lc jc s'c : L2.Term (α ⊕ Fin n)) :
    (extendsSeqFormula (β := β) (s := s) sc lc jc s'c) =
      isSeqCodeFormula sc lc ⊓
        isSeqCodeFormula s'c (lc + 1) ⊓
        allLtN lc
          (allLtN (sc.liftAt 1 n + s'c.liftAt 1 n)
            (seqAtFormula (sc.liftAt 2 n) (&(Fin.last n).castSucc) (&(Fin.last (n + 1))) ⇔
              seqAtFormula (s'c.liftAt 2 n) (&(Fin.last n).castSucc) (&(Fin.last (n + 1))))) ⊓
        seqAtFormula s'c lc jc :=
  (rfl)

@[simp] theorem subst_extendsSeqFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (sc lc jc s'c : L2.Term (α ⊕ Fin n)) :
    (extendsSeqFormula sc lc jc s'c : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      extendsSeqFormula (sc.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (lc.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (jc.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (s'c.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [extendsSeqFormula_def, term_one_def, term_add_def, Term.subst_liftAt]

@[simp] theorem substBoundN_extendsSeqFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (sc lc jc s'c : L2.Term (α ⊕ Fin m')) :
    (extendsSeqFormula sc lc jc s'c : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      extendsSeqFormula (sc.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (lc.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (jc.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (s'c.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [extendsSeqFormula_def, term_one_def, term_add_def, Term.liftAt_add_one 1,
    Term.subst_liftAt_one_self_liftSubst]

@[simp] theorem relabel_extendsSeqFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β')
    (sc lc jc s'c : L2.Term (α ⊕ Fin n)) :
    (extendsSeqFormula sc lc jc s'c : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      extendsSeqFormula (sc.relabel (Sum.map f id)) (lc.relabel (Sum.map f id))
        (jc.relabel (Sum.map f id)) (s'c.relabel (Sum.map f id)) := by
  simp only [extendsSeqFormula_def, SecondOrder.BoundedFormula.relabel_inf,
    relabel_isSeqCodeFormula, relabel_allLtN, SecondOrder.BoundedFormula.relabel_iff,
    relabel_seqAtFormula, term_one_def, term_add_def, Term.relabel_eq_subst,
    Term.subst_functions_apply₂, Term.subst_constants, Term.subst, Function.comp_apply,
    Sum.map_inr, id_eq]
  simp only [← Term.relabel_eq_subst]
  rw [Term.relabel_liftAt 1 n f sc, Term.relabel_liftAt 1 n f s'c,
    Term.relabel_liftAt 2 n f sc, Term.relabel_liftAt 2 n f s'c]

@[simp] theorem renameS_extendsSeqFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (sc lc jc s'c : L2.Term (α ⊕ Fin n)) :
    (extendsSeqFormula sc lc jc s'c : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      extendsSeqFormula sc lc jc s'c := by
  simp [extendsSeqFormula_def]

@[simp] theorem isSigma00_extendsSeqFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (sc lc jc s'c : L2.Term (α ⊕ Fin n)) :
    (extendsSeqFormula (β := β) (s := s) sc lc jc s'c).IsSigma00 := by
  rw [extendsSeqFormula_def]
  simp

@[simp] theorem realize_extendsSeqFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (sc lc jc s'c : L2.Term (α ⊕ Fin n)) :
    (extendsSeqFormula sc lc jc s'c).Realize M v xs V Xs ↔
      ExtendsSeq (sc.realize (Sum.elim v xs)) (lc.realize (Sum.elim v xs))
        (jc.realize (Sum.elim v xs)) (s'c.realize (Sum.elim v xs)) := by
  simp only [extendsSeqFormula_def, extendsSeq_def, SecondOrder.BoundedFormula.realize_inf,
    realize_isSeqCodeFormula hB hI, realize_allLtN, SecondOrder.BoundedFormula.realize_iff,
    realize_seqAtFormula hB hI, realize_add, realize_one, FirstOrder.Language.Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_self (k := 1), Term.realize_liftAt_self (k := 2),
    Fin.snoc_comp_castAdd (m := 1), Fin.snoc_comp_castAdd (m := 0),
    Fin.castAdd_zero, Fin.cast_refl, Function.comp_id, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ Iff.rfl
  refine ⟨fun h i y hi => iff_of_lt_add hB hI (fun _ h => h.lt_right hB hI)
    (fun _ h => h.lt_right hB hI) (fun z hz => h i hi z hz) y,
    fun h i hi y _ => h i y hi⟩

/-- Bounded `Σ⁰₀` formula expressing `L2.ConcatSeq s₁c l₁c s₂c l₂c tc`. -/
def concatSeqFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (s₁c l₁c s₂c l₂c tc : L2.Term (α ⊕ Fin n)) : SecondOrder.BoundedFormula L2 α β n s :=
  isSeqCodeFormula s₁c l₁c ⊓
    isSeqCodeFormula s₂c l₂c ⊓
    isSeqCodeFormula tc (l₁c + l₂c) ⊓
    allLtN l₁c
      (allLtN (tc.liftAt 1 n + s₁c.liftAt 1 n)
        (seqAtFormula (tc.liftAt 2 n) (&(Fin.last n).castSucc) (&(Fin.last (n + 1))) ⇔
          seqAtFormula (s₁c.liftAt 2 n) (&(Fin.last n).castSucc) (&(Fin.last (n + 1))))) ⊓
    allLtN l₂c
      (allLtN (tc.liftAt 1 n + s₂c.liftAt 1 n)
        (seqAtFormula (tc.liftAt 2 n) (l₁c.liftAt 2 n + &(Fin.last n).castSucc)
            (&(Fin.last (n + 1))) ⇔
          seqAtFormula (s₂c.liftAt 2 n) (&(Fin.last n).castSucc) (&(Fin.last (n + 1)))))

theorem concatSeqFormula_def {α : Type u'} {β : Type v'} {n s : ℕ}
    (s₁c l₁c s₂c l₂c tc : L2.Term (α ⊕ Fin n)) :
    (concatSeqFormula (β := β) (s := s) s₁c l₁c s₂c l₂c tc) =
      isSeqCodeFormula s₁c l₁c ⊓
        isSeqCodeFormula s₂c l₂c ⊓
        isSeqCodeFormula tc (l₁c + l₂c) ⊓
        allLtN l₁c
          (allLtN (tc.liftAt 1 n + s₁c.liftAt 1 n)
            (seqAtFormula (tc.liftAt 2 n) (&(Fin.last n).castSucc) (&(Fin.last (n + 1))) ⇔
              seqAtFormula (s₁c.liftAt 2 n) (&(Fin.last n).castSucc) (&(Fin.last (n + 1))))) ⊓
        allLtN l₂c
          (allLtN (tc.liftAt 1 n + s₂c.liftAt 1 n)
            (seqAtFormula (tc.liftAt 2 n) (l₁c.liftAt 2 n + &(Fin.last n).castSucc)
                (&(Fin.last (n + 1))) ⇔
              seqAtFormula (s₂c.liftAt 2 n) (&(Fin.last n).castSucc) (&(Fin.last (n + 1))))) :=
  (rfl)

@[simp] theorem subst_concatSeqFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (s₁c l₁c s₂c l₂c tc : L2.Term (α ⊕ Fin n)) :
    (concatSeqFormula s₁c l₁c s₂c l₂c tc : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      concatSeqFormula (s₁c.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (l₁c.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (s₂c.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (l₂c.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (tc.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [concatSeqFormula_def, term_add_def, Term.subst_liftAt]

@[simp] theorem substBoundN_concatSeqFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (s₁c l₁c s₂c l₂c tc : L2.Term (α ⊕ Fin m')) :
    (concatSeqFormula s₁c l₁c s₂c l₂c tc : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      concatSeqFormula (s₁c.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (l₁c.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (s₂c.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (l₂c.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (tc.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [concatSeqFormula_def, term_add_def, Term.liftAt_add_one 1,
    Term.subst_liftAt_one_self_liftSubst]

@[simp] theorem relabel_concatSeqFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β')
    (s₁c l₁c s₂c l₂c tc : L2.Term (α ⊕ Fin n)) :
    (concatSeqFormula s₁c l₁c s₂c l₂c tc : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      concatSeqFormula (s₁c.relabel (Sum.map f id)) (l₁c.relabel (Sum.map f id))
        (s₂c.relabel (Sum.map f id)) (l₂c.relabel (Sum.map f id))
        (tc.relabel (Sum.map f id)) := by
  simp only [concatSeqFormula_def, SecondOrder.BoundedFormula.relabel_inf,
    relabel_isSeqCodeFormula, relabel_allLtN, SecondOrder.BoundedFormula.relabel_iff,
    relabel_seqAtFormula, term_add_def, Term.relabel_eq_subst, Term.subst_functions_apply₂,
    Term.subst, Function.comp_apply, Sum.map_inr, id_eq]
  simp only [← Term.relabel_eq_subst]
  rw [Term.relabel_liftAt 1 n f tc, Term.relabel_liftAt 1 n f s₁c, Term.relabel_liftAt 1 n f s₂c,
    Term.relabel_liftAt 2 n f tc, Term.relabel_liftAt 2 n f s₁c, Term.relabel_liftAt 2 n f s₂c,
    Term.relabel_liftAt 2 n f l₁c]

@[simp] theorem renameS_concatSeqFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (s₁c l₁c s₂c l₂c tc : L2.Term (α ⊕ Fin n)) :
    (concatSeqFormula s₁c l₁c s₂c l₂c tc : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      concatSeqFormula s₁c l₁c s₂c l₂c tc := by
  simp [concatSeqFormula_def]

@[simp] theorem isSigma00_concatSeqFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (s₁c l₁c s₂c l₂c tc : L2.Term (α ⊕ Fin n)) :
    (concatSeqFormula (β := β) (s := s) s₁c l₁c s₂c l₂c tc).IsSigma00 := by
  rw [concatSeqFormula_def]
  simp

@[simp] theorem realize_concatSeqFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (s₁c l₁c s₂c l₂c tc : L2.Term (α ⊕ Fin n)) :
    (concatSeqFormula s₁c l₁c s₂c l₂c tc).Realize M v xs V Xs ↔
      ConcatSeq (s₁c.realize (Sum.elim v xs)) (l₁c.realize (Sum.elim v xs))
        (s₂c.realize (Sum.elim v xs)) (l₂c.realize (Sum.elim v xs))
        (tc.realize (Sum.elim v xs)) := by
  simp only [concatSeqFormula_def, concatSeq_def, SecondOrder.BoundedFormula.realize_inf,
    realize_isSeqCodeFormula hB hI, realize_allLtN, SecondOrder.BoundedFormula.realize_iff,
    realize_seqAtFormula hB hI, realize_add, FirstOrder.Language.Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_self (k := 1), Term.realize_liftAt_self (k := 2),
    Fin.snoc_comp_castAdd (m := 1), Fin.snoc_comp_castAdd (m := 0),
    Fin.castAdd_zero, Fin.cast_refl, Function.comp_id, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine and_congr ?_ ?_
  · exact ⟨fun h i y hi => iff_of_lt_add hB hI (fun _ h => h.lt_right hB hI)
      (fun _ h => h.lt_right hB hI) (fun z hz => h i hi z hz) y,
      fun h i hi y _ => h i y hi⟩
  · exact ⟨fun h i y hi => iff_of_lt_add hB hI (fun _ h => h.lt_right hB hI)
      (fun _ h => h.lt_right hB hI) (fun z hz => h i hi z hz) y,
      fun h i hi y _ => h i y hi⟩

/-- Bounded `Σ⁰₀` formula expressing `L2.IsIncSeq sc nc`. -/
def isIncSeqFormula {α : Type u'} {β : Type v'} {n s : ℕ} (sc nc : L2.Term (α ⊕ Fin n)) :
    SecondOrder.BoundedFormula L2 α β n s :=
  isSeqCodeFormula sc nc ⊓
    allLtN nc
      (allLtN (&(Fin.last n))
        (allLtN (sc.liftAt 2 n)
          (allLtN (sc.liftAt 3 n)
            (seqAtFormula (sc.liftAt 4 n) (&(Fin.last (n + 1)).castSucc.castSucc)
                (&(Fin.last (n + 2)).castSucc) ⟹
              seqAtFormula (sc.liftAt 4 n) (&(Fin.last n).castSucc.castSucc.castSucc)
                (&(Fin.last (n + 3))) ⟹
              ltFormula (&(Fin.last (n + 2)).castSucc) (&(Fin.last (n + 3)))))))

theorem isIncSeqFormula_def {α : Type u'} {β : Type v'} {n s : ℕ} (sc nc : L2.Term (α ⊕ Fin n)) :
    (isIncSeqFormula (β := β) (s := s) sc nc) =
      isSeqCodeFormula sc nc ⊓
        allLtN nc
          (allLtN (&(Fin.last n))
            (allLtN (sc.liftAt 2 n)
              (allLtN (sc.liftAt 3 n)
                (seqAtFormula (sc.liftAt 4 n) (&(Fin.last (n + 1)).castSucc.castSucc)
                    (&(Fin.last (n + 2)).castSucc) ⟹
                  seqAtFormula (sc.liftAt 4 n) (&(Fin.last n).castSucc.castSucc.castSucc)
                    (&(Fin.last (n + 3))) ⟹
                  ltFormula (&(Fin.last (n + 2)).castSucc) (&(Fin.last (n + 3))))))) :=
  (rfl)

@[simp] theorem subst_isIncSeqFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (sc nc : L2.Term (α ⊕ Fin n)) :
    (isIncSeqFormula sc nc : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      isIncSeqFormula (sc.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (nc.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [isIncSeqFormula_def, Term.subst_liftAt]

@[simp] theorem substBoundN_isIncSeqFormula {α : Type u'} {β : Type v'} {m' n s : ℕ}
    (σ : Fin m' → L2.Term (α ⊕ Fin n)) (sc nc : L2.Term (α ⊕ Fin m')) :
    (isIncSeqFormula sc nc : SecondOrder.BoundedFormula L2 α β m' s).substBoundN σ =
      isIncSeqFormula (sc.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (nc.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [isIncSeqFormula_def, Term.liftAt_add_one 3, Term.liftAt_add_one 2,
    Term.liftAt_add_one 1, Term.subst_liftAt_one_self_liftSubst]

@[simp] theorem relabel_isIncSeqFormula {α : Type u'} {α' : Type u''} {β : Type v'}
    {β' : Type v''} {n s : ℕ} (f : α → α') (g : β → β') (sc nc : L2.Term (α ⊕ Fin n)) :
    (isIncSeqFormula sc nc : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      isIncSeqFormula (sc.relabel (Sum.map f id)) (nc.relabel (Sum.map f id)) := by
  simp only [isIncSeqFormula_def, SecondOrder.BoundedFormula.relabel_inf,
    relabel_isSeqCodeFormula, relabel_allLtN, SecondOrder.BoundedFormula.relabel_imp,
    relabel_seqAtFormula, relabel_ltFormula, Term.relabel_eq_subst, Term.subst,
    Function.comp_apply, Sum.map_inr, id_eq]
  simp only [← Term.relabel_eq_subst]
  rw [Term.relabel_liftAt 2 n f sc, Term.relabel_liftAt 3 n f sc, Term.relabel_liftAt 4 n f sc]

@[simp] theorem renameS_isIncSeqFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (sc nc : L2.Term (α ⊕ Fin n)) :
    (isIncSeqFormula sc nc : SecondOrder.BoundedFormula L2 α β n s).renameS τ =
      isIncSeqFormula sc nc := by
  simp [isIncSeqFormula_def]

@[simp] theorem isSigma00_isIncSeqFormula {α : Type u'} {β : Type v'} {n s : ℕ}
    (sc nc : L2.Term (α ⊕ Fin n)) :
    (isIncSeqFormula (β := β) (s := s) sc nc).IsSigma00 := by
  rw [isIncSeqFormula_def]
  simp

@[simp] theorem realize_isIncSeqFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} (hB : M ⊨ basicAxioms) (hI : M ⊨ sigma0kInd 0)
    {n s : ℕ} {v : α → N} {xs : Fin n → N} {V : β → CodedSet M} {Xs : Fin s → CodedSet M}
    (sc nc : L2.Term (α ⊕ Fin n)) :
    (isIncSeqFormula sc nc).Realize M v xs V Xs ↔
      IsIncSeq (sc.realize (Sum.elim v xs)) (nc.realize (Sum.elim v xs)) := by
  simp only [isIncSeqFormula_def, isIncSeq_def, SecondOrder.BoundedFormula.realize_inf,
    realize_isSeqCodeFormula hB hI, realize_allLtN, SecondOrder.BoundedFormula.realize_imp,
    realize_seqAtFormula hB hI, realize_ltFormula, FirstOrder.Language.Term.realize_var,
    Function.comp_apply, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc,
    Term.realize_liftAt_self (k := 2), Term.realize_liftAt_self (k := 3),
    Term.realize_liftAt_self (k := 4),
    Fin.snoc_comp_castAdd (m := 3), Fin.snoc_comp_castAdd (m := 2),
    Fin.snoc_comp_castAdd (m := 1), Fin.snoc_comp_castAdd (m := 0),
    Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h i₁ i₂ y₁ y₂ h12 hi₂ h₁ h₂
    exact h i₂ hi₂ i₁ h12 y₁ (h₁.lt_right hB hI) y₂ (h₂.lt_right hB hI) h₁ h₂
  · intro h i₂ hi₂ i₁ h12 y₁ _ y₂ _ h₁ h₂
    exact h i₁ i₂ y₁ y₂ h12 hi₂ h₁ h₂

end TauCeti.SecondOrderArithmetic.L2
