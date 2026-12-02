/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.Order.SupIndep
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable

/-!
# Existence of a decomposition into indecomposable submodules

The Krull-Schmidt theorem has two halves: every module of finite length is a finite internal direct
sum of indecomposable submodules, and that decomposition is unique up to a matching of the summands.
This file proves the first half. Uniqueness, whose proof is the exchange argument on the local
endomorphism rings supplied by `TauCeti.isLocalRing_end_of_isIndecomposable`, is
`TauCeti.exists_equiv_linearEquiv_of_iSupIndep`, in
`TauCeti/RingTheory/KrullSchmidt/Uniqueness.lean`.

Every Artinian or Noetherian module admits a finite internal direct sum decomposition into
indecomposable submodules, provided as `DirectSum.IsInternal`. The finite-set form
with `Finset.SupIndep` applies to any submodule accessible under passage to proper direct
summands, in particular to submodules of Artinian modules.

## Main results

* `TauCeti.isIndecomposableModule_coe_iff`: a submodule `P` is indecomposable exactly when it is
  nonzero and admits no splitting `P = N ⊕ Q` into two nonzero submodules of the ambient module.
* `Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq_of_acc`: the shared recursion
  over proper direct summands, giving a finite independent set of indecomposables spanning the
  given submodule. `Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq` applies it to
  submodules of Artinian modules.
* `Submodule.IsProperDirectSummand.acc_of_isNoetherian`: every submodule of a Noetherian module
  is accessible under passage to proper direct summands.
* `TauCeti.exists_isInternal_isIndecomposableModule_of_acc` packages the decomposition of the
  top submodule as `DirectSum.IsInternal`. Its Artinian and Noetherian applications are
  `TauCeti.exists_isInternal_isIndecomposableModule` and
  `TauCeti.exists_isInternal_isIndecomposableModule_of_isNoetherian`.
* `TauCeti.exists_indecomposable_decomposition`: the same for a module of finite length, the form
  the Krull-Schmidt statement uses, and
  `TauCeti.exists_isInternal_isIndecomposableModule_of_finiteDimensional` for a module that is
  finite-dimensional over a division ring acting through a scalar tower.
* `TauCeti.exists_isCompl_isIndecomposableModule`: a nonzero Artinian module has an indecomposable
  direct summand.

## Implementation notes

The two lattice lemmas read indecomposability off the submodule lattice and need no subtraction,
so they are stated for a semimodule over a semiring, matching the generality of
`IsIndecomposableModule` itself. The decomposition statements are over a ring: assembling the two
halves of the induction is `Finset.SupIndep.union`, which needs `IsModularLattice (Submodule A M)`,
and Mathlib establishes that instance only for `[Ring A] [AddCommGroup M]`, its proof going through
`Submodule.sup_inf_assoc_of_le_of_neg_le`.

## References

See I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
Algebras, Vol. 1*, Section I.4.
-/

public section

namespace TauCeti

universe u v

section Semiring

variable {A : Type u} {M : Type v} [Semiring A] [AddCommMonoid M] [Module A M] {P : Submodule A M}

/-! ### Reading a submodule's decompositions in the ambient lattice -/

/-- **Indecomposability of a submodule, read in the ambient lattice.** The module `↥P` is
indecomposable exactly when `P` is nonzero and every splitting of `P` as an internal direct sum of
two submodules of `M` has a zero summand. -/
theorem isIndecomposableModule_coe_iff (P : Submodule A M) :
    IsIndecomposableModule A P ↔
      P ≠ ⊥ ∧ ∀ N Q : Submodule A M, N ≤ P → Q ≤ P → Disjoint N Q → N ⊔ Q = P →
        N = ⊥ ∨ Q = ⊥ := by
  rw [isIndecomposableModule_iff_nontrivial_and_forall_isCompl,
    Submodule.nontrivial_iff_ne_bot]
  refine and_congr_right fun _ ↦ ⟨fun h N Q hN hQ hd hs ↦ ?_, fun h N' Q' hNQ ↦ ?_⟩
  · have h' := h (P.mapIic.symm ⟨N, hN⟩) (P.mapIic.symm ⟨Q, hQ⟩) (P.mapIic.isCompl_iff.mpr ?_)
    · simpa [P.mapIic.symm.injective.eq_iff' P.mapIic.symm.map_bot, Subtype.ext_iff] using h'
    · simpa only [OrderIso.apply_symm_apply, Set.Iic.isCompl_iff] using ⟨hd, hs⟩
  · have h' := Set.Iic.isCompl_iff.mp (P.mapIic.isCompl_iff.mp hNQ)
    simp only [Submodule.coe_mapIic_apply] at h'
    refine (h _ _ (Submodule.map_subtype_le _ _) (Submodule.map_subtype_le _ _) h'.1 h'.2).imp
      (fun hX ↦ ?_) (fun hX ↦ ?_) <;>
      exact P.mapIic.injective (Subtype.ext (by simpa using hX))

/-- A nonzero submodule that is not indecomposable splits into two nonzero submodules of the
ambient module, each of them strictly smaller. -/
theorem exists_lt_lt_of_not_isIndecomposableModule (hP : P ≠ ⊥)
    (h : ¬IsIndecomposableModule A P) :
    ∃ N Q : Submodule A M, N < P ∧ Q < P ∧ Disjoint N Q ∧ N ⊔ Q = P := by
  rw [isIndecomposableModule_coe_iff] at h
  push Not at h
  obtain ⟨N, Q, hN, hQ, hd, hs, hN0, hQ0⟩ := h hP
  refine ⟨N, Q, lt_of_le_of_ne hN fun hNP ↦ hQ0 ?_, lt_of_le_of_ne hQ fun hQP ↦ hN0 ?_, hd, hs⟩
  · exact hd.symm.eq_bot_of_le (hNP ▸ hQ)
  · exact hd.eq_bot_of_le (hQP ▸ hN)

/-- `N` is a proper direct summand of `P` if it is strictly smaller and has a complement in `P`. -/
abbrev _root_.Submodule.IsProperDirectSummand (N P : Submodule A M) : Prop :=
  N < P ∧ ∃ Q, Disjoint N Q ∧ N ⊔ Q = P

end Semiring

/-! ### Existence of the decomposition -/

section Ring

variable {A : Type u} {M : Type v} [Ring A] [AddCommGroup M] [Module A M]

/-- A finite family of submodules is an internal direct sum exactly when it is
supremum-independent and its supremum is the whole module. -/
theorem _root_.Finset.isInternal_iff_supIndep_and_sup_eq_top {ι : Type*}
    (s : Finset ι) [DecidableEq ↥s] (f : ι → Submodule A M) :
    DirectSum.IsInternal (f ∘ (Subtype.val : s → ι)) ↔ s.SupIndep f ∧ s.sup f = ⊤ := by
  simp only [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top,
    iSupIndep_comp_coe_iff_supIndep, Finset.sup_eq_iSup, iSup_subtype, Function.comp_apply]

/-- Every submodule of a Noetherian module is accessible under passage to proper direct summands. -/
theorem _root_.Submodule.IsProperDirectSummand.acc_of_isNoetherian [IsNoetherian A M]
    (P : Submodule A M) : Acc Submodule.IsProperDirectSummand P := by
  -- Each proper splitting adds a nonzero summand to the disjoint submodule C.
  have hacc (C : Submodule A M) : ∀ P : Submodule A M, Disjoint P C →
      Acc Submodule.IsProperDirectSummand P := by
    induction C using WellFoundedGT.induction with
    | ind C ih =>
      intro P hPC
      refine Acc.intro P ?_
      rintro N ⟨hNP, Q, hd, rfl⟩
      have hQ : Q ≠ ⊥ := fun h ↦ hNP.ne (by rw [h, sup_bot_eq])
      have hCQ : C < C ⊔ Q :=
        left_lt_sup.mpr fun h ↦ hQ ((hPC.mono_left le_sup_right).eq_bot_of_le h)
      have hd' : Disjoint N (C ⊔ Q) :=
        sup_comm Q C ▸ hd.disjoint_sup_right_of_disjoint_sup_left hPC
      exact ih (C ⊔ Q) hCQ N hd'
  exact hacc ⊥ P disjoint_bot_right

/-- A submodule accessible under passage to proper direct summands splits into a
finite independent set of indecomposable submodules. -/
theorem _root_.Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq_of_acc
    (P : Submodule A M)
    (hP : Acc Submodule.IsProperDirectSummand P) :
    ∃ s : Finset (Submodule A M), (∀ N ∈ s, IsIndecomposableModule A N) ∧
      s.SupIndep id ∧ s.sup id = P := by
  classical
  induction hP with
  | intro P _ ih =>
  rcases eq_or_ne P ⊥ with rfl | hP
  · exact ⟨∅, by simp, Finset.supIndep_empty _, by simp⟩
  by_cases hind : IsIndecomposableModule A P
  · exact ⟨{P}, by simpa using hind, Finset.supIndep_singleton _ _, by simp⟩
  obtain ⟨N, Q, hNP, hQP, hd, hs⟩ := exists_lt_lt_of_not_isIndecomposableModule hP hind
  obtain ⟨sN, hsN, hsNi, hsNs⟩ := ih N ⟨hNP, Q, hd, hs⟩
  obtain ⟨sQ, hsQ, hsQi, hsQs⟩ := ih Q ⟨hQP, N, hd.symm, (sup_comm Q N).trans hs⟩
  refine ⟨sN ∪ sQ, fun X hX ↦ ?_, hsNi.union hsQi ?_, ?_⟩
  · rcases Finset.mem_union.mp hX with h | h
    exacts [hsN X h, hsQ X h]
  · rwa [hsNs, hsQs]
  · rw [Finset.sup_union, hsNs, hsQs, hs]

/-- Every submodule of an Artinian module is the internal direct sum of a finite set of
indecomposable submodules, recorded as a `Finset` of submodules that is `Finset.SupIndep` with
supremum the given submodule.

For the module itself, see `TauCeti.exists_isInternal_isIndecomposableModule`. -/
theorem _root_.Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq [IsArtinian A M]
    (P : Submodule A M) :
    ∃ s : Finset (Submodule A M), (∀ N ∈ s, IsIndecomposableModule A N) ∧
      s.SupIndep id ∧ s.sup id = P := by
  apply P.exists_finset_isIndecomposableModule_supIndep_sup_eq_of_acc
  exact (wellFounded_lt.mono fun _ _ h ↦ h.1).apply P

/-- A module whose top submodule is accessible under passage to proper direct summands is the
internal direct sum of finitely many indecomposable submodules. -/
theorem exists_isInternal_isIndecomposableModule_of_acc
    (h : Acc Submodule.IsProperDirectSummand (⊤ : Submodule A M)) :
    ∃ s : Finset (Submodule A M), (∀ N ∈ s, IsIndecomposableModule A N) ∧
      DirectSum.IsInternal fun N : s ↦ (N : Submodule A M) := by
  obtain ⟨s, hs, hsi, hsup⟩ :=
    (⊤ : Submodule A M).exists_finset_isIndecomposableModule_supIndep_sup_eq_of_acc h
  exact ⟨s, hs, (Finset.isInternal_iff_supIndep_and_sup_eq_top s id).mpr ⟨hsi, hsup⟩⟩

/-- **Existence of an indecomposable decomposition.** An Artinian module is the internal direct sum
of a finite set of indecomposable submodules. -/
theorem exists_isInternal_isIndecomposableModule [IsArtinian A M] :
    ∃ s : Finset (Submodule A M), (∀ N ∈ s, IsIndecomposableModule A N) ∧
      DirectSum.IsInternal fun N : s ↦ (N : Submodule A M) :=
  exists_isInternal_isIndecomposableModule_of_acc ((wellFounded_lt.mono fun _ _ h ↦ h.1).apply ⊤)

/-- A Noetherian module is the internal direct sum of a finite set of indecomposable
submodules. -/
theorem exists_isInternal_isIndecomposableModule_of_isNoetherian [IsNoetherian A M] :
    ∃ s : Finset (Submodule A M), (∀ N ∈ s, IsIndecomposableModule A N) ∧
      DirectSum.IsInternal fun N : s ↦ (N : Submodule A M) :=
  exists_isInternal_isIndecomposableModule_of_acc
    (Submodule.IsProperDirectSummand.acc_of_isNoetherian (⊤ : Submodule A M))

/-- A nonzero Artinian module has an indecomposable direct summand: some indecomposable submodule
`N` admits a complement. -/
theorem exists_isCompl_isIndecomposableModule [IsArtinian A M] [Nontrivial M] :
    ∃ N Q : Submodule A M, IsCompl N Q ∧ IsIndecomposableModule A N := by
  classical
  obtain ⟨s, hs, hsi, hss⟩ :=
    Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq (⊤ : Submodule A M)
  obtain ⟨N, hN⟩ : s.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    exact top_ne_bot (α := Submodule A M) (by simpa using hss.symm)
  exact ⟨N, (s.erase N).sup id, hsi.isCompl_sup_erase hss hN, hs N hN⟩

/-- **Existence of an indecomposable decomposition** for a module of finite length: it is the
internal direct sum of a finite set of indecomposable submodules.

This is the existence half of the Krull-Schmidt theorem, in the hypotheses that theorem is usually
stated with; `TauCeti.exists_isInternal_isIndecomposableModule` is the same statement under the
weaker Artinian hypothesis. -/
theorem exists_indecomposable_decomposition (hM : IsFiniteLength A M) :
    ∃ s : Finset (Submodule A M), (∀ N ∈ s, IsIndecomposableModule A N) ∧
      DirectSum.IsInternal fun N : s ↦ (N : Submodule A M) :=
  have : IsArtinian A M := (isFiniteLength_iff_isNoetherian_isArtinian.mp hM).2
  exists_isInternal_isIndecomposableModule

/-- A module that is finite-dimensional over a division ring acting through a scalar tower — in
particular a finite-dimensional module over a finite-dimensional algebra — is the internal direct
sum of a finite set of indecomposable submodules. -/
theorem exists_isInternal_isIndecomposableModule_of_finiteDimensional (k : Type*) [DivisionRing k]
    [SMul k A] [Module k M] [IsScalarTower k A M] [FiniteDimensional k M] :
    ∃ s : Finset (Submodule A M), (∀ N ∈ s, IsIndecomposableModule A N) ∧
      DirectSum.IsInternal fun N : s ↦ (N : Submodule A M) :=
  have : IsArtinian A M := isArtinian_of_tower k inferInstance
  exists_isInternal_isIndecomposableModule

end Ring

end TauCeti
