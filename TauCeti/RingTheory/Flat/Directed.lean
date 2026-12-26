/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.Algebra.Module.Submodule.Finite

/-!
# Flatness on directed unions of submodules

The equational criterion for flatness only involves the image of a finite free module.
It therefore suffices that each finitely generated submodule lie in some flat submodule.
In particular, a directed union is flat when its flat stages are cofinal.
-/

public section

open LinearMap in
/-- A module exhausted by flat submodules is flat. It suffices that each finitely generated
submodule be contained in some flat submodule. -/
theorem Module.Flat.of_forall_fg_le_flat {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h : ∀ U : Submodule R M, U.FG → ∃ P : Submodule R M, U ≤ P ∧ Module.Flat R P) :
    Module.Flat R M := by
  refine Module.Flat.of_forall_exists_factorization fun {l f x} hx ↦ ?_
  obtain ⟨P, hp, hflat⟩ := h x.range (Submodule.fg_range x)
  let y := x.codRestrict P fun i ↦ hp (LinearMap.mem_range_self x i)
  have hy : y f = 0 := Subtype.ext hx
  obtain ⟨k, a, z, hz, ha⟩ := Module.Flat.iff_forall_exists_factorization.mp hflat hy
  refine ⟨k, a, P.subtype ∘ₗ z, ?_, ha⟩
  rw [LinearMap.comp_assoc, ← hz, LinearMap.subtype_comp_codRestrict]

/-- Flatness of cofinally many members of a directed exhaustion implies flatness of the
whole module. No finiteness of the stages or splitting of the inclusions is required. -/
theorem Module.Flat.of_directed {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Nonempty ι] (P : ι → Submodule R M) (hp : Directed (· ≤ ·) P) (hP : ⨆ i, P i = ⊤)
    (h : ∀ i, ∃ j, P i ≤ P j ∧ Module.Flat R (P j)) : Module.Flat R M := by
  apply Module.Flat.of_forall_fg_le_flat
  intro U hU
  obtain ⟨i, hi⟩ := hU.exists_le_of_le_iSup hp (hP ▸ le_top)
  obtain ⟨j, hj, hflat⟩ := h i
  exact ⟨P j, hi.trans hj, hflat⟩
