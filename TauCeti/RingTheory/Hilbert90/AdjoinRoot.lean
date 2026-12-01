/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.Hilbert90.TameLevel
import Mathlib.Data.Fintype.Perm

/-!
# Tameness of the coefficient action on `AdjoinRoot`

Let a group `G` act on a field `L` by ring automorphisms, and let `f : L[X]` be fixed by `σ : G`.
Then `σ` acts on `AdjoinRoot f` through the coefficients. When `L` is finite and the order of `σ`
is the order of the permutation of `L` by which it acts, this action is tame at level `1` with
exponent `orderOf σ` (`TauCeti.TameHilbert90.IsTameAtLevel`), so Hilbert's Theorem 90 applies to
it.

## Main results

* `TauCeti.TameHilbert90.isTameAtLevel_adjoinRootMap`: the action of `σ` on the coefficients of
  `AdjoinRoot f` is tame at level `1` with exponent `orderOf σ`.
-/

public section

open Polynomial

namespace TauCeti.TameHilbert90

variable {L G : Type*} [Field L] [Group G] [MulSemiringAction G L]

/-- Let `σ : G` act on a finite field `L` by a permutation of order `orderOf σ`, and let `f : L[X]`
be fixed by `σ`. Then the action of `σ` on the coefficients of `AdjoinRoot f` is tame at level `1`
with exponent `orderOf σ`. -/
theorem isTameAtLevel_adjoinRootMap [Finite L] {σ : G}
    (hσ : orderOf (MulAction.toPermHom G L σ) = orderOf σ) {f : L[X]}
    (hf : f.map (MulSemiringAction.toRingHom G L σ) = f) :
    IsTameAtLevel (AdjoinRoot.map (MulSemiringAction.toRingHom G L σ) f f (dvd_of_eq hf.symm))
      (orderOf σ) 1 := by
  set τ := AdjoinRoot.map (MulSemiringAction.toRingHom G L σ) f f (dvd_of_eq hf.symm)
  -- `AdjoinRoot.of` carries the action of `σ` to `τ`, and `τ` fixes the root.
  have hsemi : Function.Semiconj (AdjoinRoot.of f) (σ • ·) τ := fun b ↦
    (AdjoinRoot.map_of (MulSemiringAction.toRingHom G L σ) f f _ b).symm
  have hof (k : ℕ) (a : L) : (τ ^ k) (AdjoinRoot.of f a) = AdjoinRoot.of f ((σ ^ k) • a) := by
    rw [RingHom.coe_pow, ← smul_iterate_apply]
    exact (hsemi.iterate_right k a).symm
  have hroot (k : ℕ) : (τ ^ k) (AdjoinRoot.root f) = AdjoinRoot.root f := by
    rw [RingHom.coe_pow]
    exact Function.iterate_fixed (AdjoinRoot.map_root _ _ _ _) k
  exact
    { map_level := map_one _
      exists_dvd_sum_range_pow_sub_one := ⟨0, one_dvd _⟩
      pow_eq_one := AdjoinRoot.ringHom_ext
        (RingHom.ext fun a ↦ by
          rw [RingHom.comp_apply, RingHom.comp_apply, hof, pow_orderOf_eq_one, one_smul,
            RingHom.one_def, RingHom.id_apply])
        (by rw [hroot, RingHom.one_def, RingHom.id_apply])
      pos := by
        rw [← hσ]
        exact orderOf_pos _
      mem_of_forall_sub_mem i hi P _ hP := by
        have hne : MulAction.toPermHom G L σ ^ i ≠ 1 :=
          pow_ne_one_of_lt_orderOf hi.1.ne' (by rw [hσ]; exact hi.2)
        obtain ⟨a, ha⟩ : ∃ a : L, (σ ^ i) • a ≠ a := by
          by_contra! h
          refine hne (Equiv.ext fun a ↦ ?_)
          rw [← map_pow, MulAction.toPermHom_apply, MulAction.toPerm_apply, h, Equiv.Perm.one_apply]
        have hmem := hP (AdjoinRoot.of f a)
        rw [hof, ← map_sub] at hmem
        have hunit : IsUnit (AdjoinRoot.of f ((σ ^ i) • a - a)) := (sub_ne_zero.mpr ha).isUnit.map _
        exact P.eq_top_of_isUnit_mem hmem hunit ▸ Submodule.mem_top }

end TauCeti.TameHilbert90
