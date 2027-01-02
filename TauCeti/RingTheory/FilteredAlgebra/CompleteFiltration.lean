/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
public import TauCeti.RingTheory.FilteredAlgebra.Basic

/-!
# Complete filtered rings

Let `A` be a ring, not necessarily commutative, with a decreasing multiplicative filtration `F` by
two-sided ideals (`TauCeti.AlgFiltration`) that is complete and separated
(`TauCeti.IsCompleteFiltration`). Then `F¹`, and so every step `Fᵐ` with `m ≠ 0`, lies in the
Jacobson radical of `A`.

The main examples are the powers of a two-sided ideal `I` for which `A` is `I`-adically complete.
This includes every nilpotent ideal (`Ideal.isCompleteFiltration_algFiltration_of_isNilpotent`),
and the ideal extended from a commutative ring `R` to an `R`-algebra that is adically complete as
an `R`-module (`Ideal.isCompleteFiltration_algFiltration_map`).

## Main results

* `Ideal.isCompleteFiltration_algFiltration_of_isNilpotent`: the filtration by the powers of a
  nilpotent two-sided ideal is complete and separated.
* `TauCeti.AlgFiltration.ideal_le_jacobson`: `Fᵐ` lies in the Jacobson radical for `m ≠ 0`.

## References

* T. Y. Lam, *A First Course in Noncommutative Rings*, §21.
-/

public section

/-- The filtration by the powers of a nilpotent two-sided ideal is complete and separated. -/
theorem Ideal.isCompleteFiltration_algFiltration_of_isNilpotent {A : Type*} [Ring A] {I : Ideal A}
    [I.IsTwoSided] (hI : IsNilpotent I) :
    TauCeti.IsCompleteFiltration I.algFiltration.ideal := by
  obtain ⟨N, hN⟩ := hI
  exact .of_eq_bot I.algFiltration.antitone (N := N) (by simpa using hN)

namespace TauCeti.AlgFiltration

variable {A : Type*} [Ring A] {F : AlgFiltration A}

/-- **A complete filtration starts in the radical.** In a ring complete and separated for the
filtration `F`, every step `Fᵐ` with `m ≠ 0` lies in the Jacobson radical. -/
theorem ideal_le_jacobson (hF : IsCompleteFiltration F.ideal) {m : ℕ} (hm : m ≠ 0) :
    F.ideal m ≤ Ring.jacobson A := by
  intro x hx
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  -- Right multiplication by `y * x` raises the filtration, so `1 + y * x` has a left inverse.
  have hT (n : ℕ) : Submodule.map (LinearMap.toSpanSingleton A A (y * x)) (F.ideal n) ≤
      F.ideal (n + 1) := by
    rw [Submodule.map_le_iff_le_comap]
    exact fun a ha ↦ F.mul_mem ha
      (Ideal.mul_mem_left _ y (F.antitone (Nat.one_le_iff_ne_zero.2 hm) hx))
  obtain ⟨z, hz⟩ := ((Module.End.isUnit_iff _).1 (hF.isUnit_one_add F.ideal_zero hT)).2 1
  refine ⟨z, ?_⟩
  rw [← hz]
  simp [mul_assoc, add_comm]

end TauCeti.AlgFiltration
