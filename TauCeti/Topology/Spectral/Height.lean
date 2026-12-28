/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ENat.Basic
public import TauCeti.Topology.Spectral.Visibility

import Mathlib.Data.ENat.Lattice
import Mathlib.Order.SuccPred.ENat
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

/-- The only Thomason presentations of single heights are pairs of tails
starting at successive finite heights `n` and `n + 1`.
Thus the pair used for the Balmer–Favi point idempotent is forced by the height. -/
theorem _root_.Equiv.isOpen_inverseTopology_singleton_eq_sdiff_iff_height (i : ℕ∞) (U V : Set X) :
    (IsOpen[inverseTopology X] U ∧ IsOpen[inverseTopology X] V ∧ {e i} = U \ V) ↔
      ∃ n : ℕ, i = n ∧ U = closure {e n} ∧ V = closure {e (n + 1 : ℕ)} := by
  have visible := isOpen_closure_singleton_inverseTopology_iff_height_ne_top e he
  have tail (n : ℕ) : closure {e n} \ {e n} = closure {e (n + 1 : ℕ)} := by
    ext y
    obtain ⟨j, rfl⟩ := e.surjective y
    rw [mem_sdiff, ← specializes_iff_mem_closure, ← specializes_iff_mem_closure,
      he, he, mem_singleton_iff, e.injective.eq_iff]
    rw [Nat.cast_add_one, ENat.natCast_add_one_le_iff, lt_iff_le_and_ne']
  constructor
  · rintro ⟨hU, hV, eq⟩
    have comparable (y : X) : y ⤳ e i ∨ e i ⤳ y := by
      obtain ⟨j, rfl⟩ := e.surjective y
      rw [he, he]
      exact le_total _ _
    obtain ⟨hu, hv⟩ := eq_closure_of_sdiff_eq_singleton _ comparable
      (stableUnderSpecialization_of_isOpen_inverseTopology hU)
      (stableUnderSpecialization_of_isOpen_inverseTopology hV) eq.symm
    rw [hu] at hU
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp ((visible i).mp hU)
    exact ⟨n, rfl, hu, hv.trans (tail n)⟩
  · rintro ⟨n, rfl, rfl, rfl⟩
    refine ⟨(visible _).mpr (ENat.natCast_lt_top _).ne,
      (visible _).mpr (ENat.natCast_lt_top _).ne, ?_⟩
    rw [← tail, Set.sdiff_sdiff_cancel_left subset_closure]

/-- In the height chain the closed point alone fails weak visibility. -/
theorem isLocallyClosed_singleton_inverseTopology_iff_height_ne_top (i : ℕ∞) :
    @IsLocallyClosed X (inverseTopology X) {e i} ↔ i ≠ ⊤ := by
  rw [@isLocallyClosed_iff_exists_sdiff X (inverseTopology X)]
  constructor
  · rintro ⟨U, V, h⟩
    obtain ⟨n, rfl, -⟩ := (e.isOpen_inverseTopology_singleton_eq_sdiff_iff_height he i U V).mp h
    exact (ENat.natCast_lt_top n).ne
  · intro hi
    obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hi
    exact ⟨_, _, (e.isOpen_inverseTopology_singleton_eq_sdiff_iff_height he n _ _).mpr
      ⟨n, rfl, rfl, rfl⟩⟩

end TauCeti
