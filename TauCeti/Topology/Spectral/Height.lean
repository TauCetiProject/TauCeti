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
# Visibility and Thomason sets on the chromatic height chain

The spectrum of finite p-local spectra has heights ordered by specialization as
`0 < 1 < … < ∞`, numbering the generic point zero. Given this description, we compute
both visibility loci. To test weak visibility we classify the possible witnesses.
Nonempty Thomason sets are tails beginning at finite heights. Their differences are
such tails or half-open intervals with finite endpoints.

At a finite height two successive tails isolate the point. At the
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

/-- The closure of a point pulls back to the tail beginning at its height. -/
theorem preimage_closure_singleton_eq_Ici (i : ℕ∞) : e ⁻¹' closure {e i} = Ici i := by
  ext j
  rw [mem_preimage, ← specializes_iff_mem_closure, he, mem_Ici]

/-- On a specialization chain of type ω + 1 precisely the finite heights are visible. -/
theorem isOpen_closure_singleton_inverseTopology_iff_height_ne_top (i : ℕ∞) :
    IsOpen[inverseTopology X] (closure {e i}) ↔ i ≠ ⊤ := by
  have mem (j : ℕ∞) : e j ∈ (closure ({e i} : Set X))ᶜ ↔ j < i := by
    rw [mem_compl_iff, ← mem_preimage, preimage_closure_singleton_eq_Ici e he, mem_Ici, not_le]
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

/-- The nonempty Thomason sets on the chromatic chain are exactly the closures of finite
heights. The least height in such a set generates it under specialization. -/
theorem isOpen_inverseTopology_iff_eq_empty_or_closure_singleton {s : Set X} :
    IsOpen[inverseTopology X] s ↔ s = ∅ ∨ ∃ n : ℕ, s = closure {e n} := by
  have visible := isOpen_closure_singleton_inverseTopology_iff_height_ne_top e he
  constructor
  · intro hs
    have hup : IsUpperSet (e ⁻¹' s) := fun i j hij hi ↦
      stableUnderSpecialization_of_isOpen_inverseTopology hs ((he i j).mpr hij) hi
    rcases hup.eq_empty_or_Ici with h | ⟨i, h⟩
    · exact Or.inl (e.surjective.preimage_injective (h.trans preimage_empty.symm))
    have eq : s = closure {e i} := e.surjective.preimage_injective
      (h.trans (preimage_closure_singleton_eq_Ici e he i).symm)
    rw [eq] at hs
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp ((visible i).mp hs)
    exact Or.inr ⟨n, eq⟩
  · rintro (rfl | ⟨n, rfl⟩)
    · exact @isOpen_empty X (inverseTopology X)
    · exact (visible n).mpr (ENat.natCast_lt_top n).ne

/-- Differences of Thomason sets on the chromatic chain are precisely finite intervals
and tails starting at a finite height. In particular, a difference containing the closed
point must contain all sufficiently large finite heights. -/
theorem isLocallyClosed_inverseTopology_iff_exists_preimage_eq_Ici_or_Ico {s : Set X} :
    @IsLocallyClosed X (inverseTopology X) s ↔
      ∃ n : ℕ, e ⁻¹' s = Ici (n : ℕ∞) ∨ ∃ m : ℕ, e ⁻¹' s = Ico (n : ℕ∞) m := by
  have tail := preimage_closure_singleton_eq_Ici e he
  have visible (n : ℕ) := (isOpen_closure_singleton_inverseTopology_iff_height_ne_top
    e he n).mpr (ENat.natCast_lt_top n).ne
  rw [@isLocallyClosed_iff_exists_sdiff X (inverseTopology X)]
  constructor
  · rintro ⟨U, V, hU, hV, rfl⟩
    rcases (isOpen_inverseTopology_iff_eq_empty_or_closure_singleton e he).mp hU with
      rfl | ⟨n, rfl⟩
    · exact ⟨0, Or.inr ⟨0, by simp⟩⟩
    refine ⟨n, ?_⟩
    rcases (isOpen_inverseTopology_iff_eq_empty_or_closure_singleton e he).mp hV with
      rfl | ⟨m, rfl⟩
    · exact Or.inl (by rw [sdiff_empty, tail])
    · exact Or.inr ⟨m, by rw [preimage_sdiff, tail, tail, Ici_sdiff_Ici]⟩
  · rintro ⟨n, hn | ⟨m, hm⟩⟩
    · exact ⟨_, ∅, visible n, @isOpen_empty X (inverseTopology X),
        e.surjective.preimage_injective (by rw [sdiff_empty, hn, tail])⟩
    · exact ⟨_, _, visible n, visible m, e.surjective.preimage_injective (by
        rw [preimage_sdiff, tail, tail, Ici_sdiff_Ici, hm])⟩

/-- In the height chain the closed point alone fails weak visibility. -/
theorem isLocallyClosed_singleton_inverseTopology_iff_height_ne_top (i : ℕ∞) :
    @IsLocallyClosed X (inverseTopology X) {e i} ↔ i ≠ ⊤ := by
  have singleton : e ⁻¹' {e i} = {i} := by ext; simp
  rw [isLocallyClosed_inverseTopology_iff_exists_preimage_eq_Ici_or_Ico e he, singleton]
  constructor
  · rintro ⟨n, hn | ⟨m, hm⟩⟩ rfl
    · have h : (n : ℕ∞) ∈ ({⊤} : Set ℕ∞) := by rw [hn, mem_Ici]
      exact (ENat.natCast_lt_top n).ne (mem_singleton_iff.mp h)
    · have h : (⊤ : ℕ∞) ∈ Ico (n : ℕ∞) m := hm ▸ mem_singleton _
      exact not_top_lt h.2
  · intro hi
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hi
    refine ⟨n, Or.inr ⟨n + 1, ?_⟩⟩
    ext j
    induction j using ENat.recTopCoe with
    | top => simp
    | coe k => simp only [mem_singleton_iff, mem_Ico, ENat.natCast_inj,
        ENat.natCast_le_natCast, ENat.natCast_lt_natCast]; omega

end TauCeti
