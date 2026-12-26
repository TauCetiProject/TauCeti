/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Basic
public import TauCeti.Topology.Spectral.Visibility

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
    obtain ⟨n, hn⟩ := ENat.exists_nat_gt hi
    apply (isOpen_closure_singleton_inverseTopology_iff _).mpr
    apply Set.Finite.isCompact
    refine ((Set.finite_Iio n).image fun k : ℕ ↦ e k).subset ?_
    intro x hx
    obtain ⟨j, rfl⟩ := e.surjective x
    have hj := ((mem j).mp hx).trans hn
    induction j using ENat.recTopCoe with
    | top => simp at hj
    | coe k => exact ⟨k, ENat.natCast_lt_natCast.mp hj, rfl⟩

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

end TauCeti
