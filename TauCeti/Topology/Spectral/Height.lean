/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Basic
public import TauCeti.Topology.Spectral.Visibility

import Mathlib.Data.ENat.Lattice
import TauCeti.Topology.LocallyClosed

/-!
# Visibility on the chromatic height chain

The spectrum of finite p-local spectra has heights ordered by specialization as
`0 < 1 < … < ∞`, numbering the generic point zero. Given this description, we compute
both visibility loci and classify the nonempty Thomason sets as tails starting at
a finite height. At a finite height two successive tails isolate the point. At the
closed end every nonempty Thomason set contains the point, but its singleton is not
Thomason.

## References

* P. Balmer and G. Favi, *Generalized tensor idempotents and the telescope conjecture*,
  Example 7.11.
* T. Barthel, D. Heard and B. Sanders, *Stratification in tensor triangular geometry with
  applications to spectral Mackey functors*, Remark 11.11.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] (e : ℕ∞ ≃ X)
  (he : ∀ i j, e i ⤳ e j ↔ i ≤ j)

include he

/-- On a specialization chain of type ω + 1 precisely the finite heights are visible. -/
theorem isOpen_closure_singleton_inverseTopology_iff_height_ne_top (i : ℕ∞) :
    IsOpen[inverseTopology X] (closure {e i}) ↔ i ≠ ⊤ := by
  have mem (j : ℕ∞) : e j ∈ (closure ({e i} : Set X))ᶜ ↔ j < i := by
    rw [mem_compl_iff, ← specializes_iff_mem_closure, he, not_le]
  constructor
  · rintro h rfl
    have chain : IsChain (· ⤳ ·) (closure ({e ⊤} : Set X))ᶜ := by
      rintro a _ b _ _
      obtain ⟨j, rfl⟩ := e.surjective a
      obtain ⟨k, rfl⟩ := e.surjective b
      simp only [he]
      exact le_total _ _
    obtain ⟨y, hy, last⟩ :=
      (isOpen_closure_singleton_inverseTopology_iff_exists_forall_specializes (e ⊤)
        ⟨e 0, (mem 0).mpr (by simp)⟩ chain).mp h
    obtain ⟨j, rfl⟩ := e.surjective y
    obtain ⟨n, hn⟩ := ENat.exists_nat_gt ((mem j).mp hy).ne
    exact hn.not_ge ((he _ _).mp (last _ ((mem n).mpr (ENat.natCast_lt_top n))))
  · intro hi
    have fin : (Iio i).Finite :=
      ENat.finite_of_sSup_lt_top ((sSup_le fun _ h ↦ (mem_Iio.mp h).le).trans_lt hi.lt_top)
    apply (isOpen_closure_singleton_inverseTopology_iff _).mpr
    refine ((fin.image e).subset ?_).isCompact
    intro x hx
    obtain ⟨j, rfl⟩ := e.surjective x
    exact ⟨j, (mem j).mp hx, rfl⟩

/-- The Thomason sets of the height chain are the empty set and the tails starting at
finite heights. In particular an arbitrary nonempty union of such tails is a single tail. -/
theorem isOpen_inverseTopology_iff_height_tail (s : Set X) :
    IsOpen[inverseTopology X] s ↔ s = ∅ ∨ ∃ n : ℕ, s = closure {e n} := by
  have visible := isOpen_closure_singleton_inverseTopology_iff_height_ne_top e he
  constructor
  · intro hs
    rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact Or.inl h
    obtain ⟨j, rfl⟩ := e.surjective x
    have hne : (e ⁻¹' s).Nonempty := ⟨j, hx⟩
    let i := wellFounded_lt.min (e ⁻¹' s) hne
    have hi : e i ∈ s := wellFounded_lt.min_mem _ hne
    have eq : s = closure {e i} := by
      ext y
      obtain ⟨k, rfl⟩ := e.surjective y
      rw [← specializes_iff_mem_closure, he]
      exact ⟨fun hk ↦ le_of_not_gt (wellFounded_lt.not_lt_min (e ⁻¹' s) (x := k) hk),
        fun h ↦ stableUnderSpecialization_of_isOpen_inverseTopology hs ((he i k).mpr h) hi⟩
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp ((visible i).mp (eq ▸ hs))
    exact Or.inr ⟨n, by rwa [hn]⟩
  · rintro (rfl | ⟨n, rfl⟩)
    · exact @isOpen_empty X (inverseTopology X)
    · exact (visible n).mpr (ENat.natCast_lt_top n).ne

/-- A difference of Thomason sets containing the closed point is itself a finite-height
tail, since the subtracted set must be empty. -/
theorem isLocallyClosed_inverseTopology_iff_height_tail {s : Set X} (ht : e ⊤ ∈ s) :
    @IsLocallyClosed X (inverseTopology X) s ↔ ∃ n : ℕ, s = closure {e n} := by
  rw [@isLocallyClosed_iff_exists_sdiff X (inverseTopology X)]
  constructor
  · rintro ⟨U, V, hU, hV, eq⟩
    have hx : e ⊤ ∈ U \ V := eq ▸ ht
    have empty : V = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ hx.2 ?_
      obtain ⟨j, rfl⟩ := e.surjective y
      exact stableUnderSpecialization_of_isOpen_inverseTopology hV ((he _ _).mpr le_top) hy
    rw [empty, sdiff_empty] at eq
    rw [eq]
    exact ((isOpen_inverseTopology_iff_height_tail e he U).mp hU).resolve_left
      (Set.ne_empty_iff_nonempty.mpr ⟨_, hx.1⟩)
  · intro h
    exact ⟨s, ∅, (isOpen_inverseTopology_iff_height_tail e he s).mpr (.inr h),
      @isOpen_empty X (inverseTopology X), sdiff_empty.symm⟩

/-- In the height chain the closed point alone fails weak visibility. -/
theorem isLocallyClosed_singleton_inverseTopology_iff_height_ne_top (i : ℕ∞) :
    @IsLocallyClosed X (inverseTopology X) {e i} ↔ i ≠ ⊤ := by
  have visible := isOpen_closure_singleton_inverseTopology_iff_height_ne_top e he
  constructor
  · rintro h rfl
    obtain ⟨n, eq⟩ :=
      (isLocallyClosed_inverseTopology_iff_height_tail e he (mem_singleton _)).mp h
    have hn : e n ∈ ({e ⊤} : Set X) := eq.symm ▸ subset_closure (mem_singleton _)
    exact (ENat.natCast_lt_top n).ne (e.injective hn)
  · intro hi
    rw [@isLocallyClosed_iff_exists_sdiff X (inverseTopology X)]
    induction i using ENat.recTopCoe with
    | top => exact (hi rfl).elim
    | coe n =>
      refine ⟨_, _, (visible n).mpr (ENat.natCast_lt_top n).ne,
        (visible (n + 1 : ℕ)).mpr (ENat.natCast_lt_top _).ne, ?_⟩
      ext y
      obtain ⟨j, rfl⟩ := e.surjective y
      rw [mem_singleton_iff, e.injective.eq_iff, mem_sdiff, ← specializes_iff_mem_closure,
        ← specializes_iff_mem_closure, he, he]
      induction j using ENat.recTopCoe with
      | top => simp
      | coe k => simp only [ENat.natCast_inj, ENat.natCast_le_natCast]; omega

end TauCeti
