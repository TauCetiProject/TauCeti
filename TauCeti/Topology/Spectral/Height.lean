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
both visibility loci. At a finite height two successive tails isolate the point. At the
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

/-- In the height chain the closed point alone fails weak visibility. -/
theorem isLocallyClosed_singleton_inverseTopology_iff_height_ne_top (i : ℕ∞) :
    @IsLocallyClosed X (inverseTopology X) {e i} ↔ i ≠ ⊤ := by
  have visible := isOpen_closure_singleton_inverseTopology_iff_height_ne_top e he
  rw [@isLocallyClosed_iff_exists_sdiff X (inverseTopology X)]
  constructor
  · rintro ⟨U, V, hU, hV, eq⟩ rfl
    have hx : e ⊤ ∈ U \ V := eq ▸ mem_singleton _
    have empty : V = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ hx.2 ?_
      obtain ⟨j, rfl⟩ := e.surjective y
      exact stableUnderSpecialization_of_isOpen_inverseTopology hV ((he _ _).mpr le_top) hy
    rw [empty, sdiff_empty] at eq
    apply (visible ⊤).mp _ rfl
    have closed : closure {e ⊤} = {e ⊤} := by
      ext y
      obtain ⟨j, rfl⟩ := e.surjective y
      rw [← specializes_iff_mem_closure, he, top_le_iff, mem_singleton_iff, e.injective.eq_iff]
    rwa [closed, eq]
  · intro hi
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

/-- The nonempty Thomason sets on the chromatic chain are exactly the closures of finite
heights. The least height in such a set generates it under specialization. -/
theorem isOpen_inverseTopology_iff_eq_empty_or_closure_height {s : Set X} :
    IsOpen[inverseTopology X] s ↔ s = ∅ ∨ ∃ n : ℕ, s = closure {e n} := by
  have visible := isOpen_closure_singleton_inverseTopology_iff_height_ne_top e he
  constructor
  · intro hs
    rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact Or.inl h
    obtain ⟨j, rfl⟩ := e.surjective x
    obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min (e ⁻¹' s) ⟨j, hx⟩
    have eq : s = closure {e i} := by
      ext y
      obtain ⟨k, rfl⟩ := e.surjective y
      rw [← specializes_iff_mem_closure]
      exact ⟨fun hk ↦ (he _ _).mpr (le_of_not_gt (hmin k hk)),
        fun hik ↦ stableUnderSpecialization_of_isOpen_inverseTopology hs hik hi⟩
    rw [eq] at hs
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp ((visible i).mp hs)
    exact Or.inr ⟨n, eq⟩
  · rintro (rfl | ⟨n, rfl⟩)
    · exact @isOpen_empty X (inverseTopology X)
    · exact (visible n).mpr (ENat.natCast_lt_top n).ne

/-- Differences of Thomason sets on the chromatic chain are precisely finite intervals
and tails starting at a finite height. In particular, a difference containing the closed
point must contain all sufficiently large finite heights. -/
theorem isLocallyClosed_inverseTopology_iff_height_interval {s : Set X} :
    @IsLocallyClosed X (inverseTopology X) s ↔
      ∃ n : ℕ, e ⁻¹' s = Ici (n : ℕ∞) ∨ ∃ m : ℕ, e ⁻¹' s = Ico (n : ℕ∞) m := by
  have tail (n : ℕ) : e ⁻¹' closure {e n} = Ici (n : ℕ∞) := by
    ext i
    rw [mem_preimage, ← specializes_iff_mem_closure, he, mem_Ici]
  have visible (n : ℕ) := (isOpen_closure_singleton_inverseTopology_iff_height_ne_top
    e he n).mpr (ENat.natCast_lt_top n).ne
  rw [@isLocallyClosed_iff_exists_sdiff X (inverseTopology X)]
  constructor
  · rintro ⟨U, V, hU, hV, rfl⟩
    rcases (isOpen_inverseTopology_iff_eq_empty_or_closure_height e he).mp hU with
      rfl | ⟨n, rfl⟩
    · exact ⟨0, Or.inr ⟨0, by simp⟩⟩
    refine ⟨n, ?_⟩
    rcases (isOpen_inverseTopology_iff_eq_empty_or_closure_height e he).mp hV with
      rfl | ⟨m, rfl⟩
    · exact Or.inl (by rw [sdiff_empty, tail])
    · exact Or.inr ⟨m, by rw [preimage_sdiff, tail, tail, Ici_sdiff_Ici]⟩
  · rintro ⟨n, hn | ⟨m, hm⟩⟩
    · exact ⟨_, ∅, visible n, @isOpen_empty X (inverseTopology X),
        e.surjective.preimage_injective (by rw [sdiff_empty, hn, tail])⟩
    · exact ⟨_, _, visible n, visible m, e.surjective.preimage_injective (by
        rw [preimage_sdiff, tail, tail, Ici_sdiff_Ici, hm])⟩

end TauCeti
