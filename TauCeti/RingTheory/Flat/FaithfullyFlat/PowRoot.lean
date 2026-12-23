/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Roots of units over faithfully flat extensions

For `n ≠ 0`, every unit `c` of a commutative ring `A` has an `n`th root over a faithfully flat
`A`-algebra (`TauCeti.exists_faithfullyFlat_units_map_eq_pow`): the ring `A[X]/(X ^ n - c)` is free
of rank `n` over `A`, and the class of `X` in it is a unit with `n`th power `c`.
-/

public section

universe u

namespace TauCeti

/-- **Every unit has an `n`th root over a faithfully flat extension**, for `n ≠ 0`. -/
theorem exists_faithfullyFlat_units_map_eq_pow {A : Type u} [CommRing A] (c : Aˣ) {n : ℕ}
    (hn : n ≠ 0) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Module.FaithfullyFlat A B) (s : Bˣ),
      Units.map (algebraMap A B : A →* B) c = s ^ n := by
  obtain _ | _ := subsingleton_or_nontrivial A
  · exact ⟨A, inferInstance, inferInstance, inferInstance, 1, Subsingleton.elim _ _⟩
  have hf : (Polynomial.X ^ n - Polynomial.C (c : A)).Monic := Polynomial.monic_X_pow_sub_C _ hn
  have := hf.free_adjoinRoot
  have : Nontrivial (AdjoinRoot (Polynomial.X ^ n - Polynomial.C (c : A))) :=
    (AdjoinRoot.nontrivial_iff_of_monic hf).mpr
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by
        rw [Polynomial.natDegree_X_pow_sub_C]
        exact Nat.pos_of_ne_zero hn))
  exact ⟨AdjoinRoot (Polynomial.X ^ n - Polynomial.C (c : A)), inferInstance, inferInstance,
    inferInstance, (AdjoinRoot.isUnit_root_X_pow_sub_C c.isUnit hn).unit, Units.ext (by simp)⟩

end TauCeti
