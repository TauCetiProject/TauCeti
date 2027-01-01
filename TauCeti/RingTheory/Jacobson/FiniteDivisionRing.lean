/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.Nakayama

/-!
# Module-finite algebras with a finite division ring as fibre are commutative

Let `S` be an algebra over a commutative ring `R`, finitely generated as an `R`-module, and `I` an
ideal of `R` in the Jacobson radical. If `S ⧸ I S` is a finite division ring, then `S` is
commutative (`TauCeti.commute_of_surjective_finite_divisionRing`).

By Wedderburn's little theorem `S ⧸ I S` is a field. Its group of units is cyclic; if `s` lifts a
generator, then `R[s]` maps onto `S ⧸ I S`, so `S = R[s]` by Nakayama's lemma.

Finiteness of the division ring is needed: a finite-dimensional division algebra over a field `R`,
with `I = 0`, need not be commutative.
-/

public section

namespace TauCeti

/-- **A module-finite algebra whose fibre is a finite division ring is commutative.** Let `S` be a
module-finite `R`-algebra, `I` an ideal of `R` in the Jacobson radical, and `f` a surjective ring
homomorphism from `S` to a finite division ring whose kernel lies in `I S`. Then any two elements of
`S` commute. -/
theorem commute_of_surjective_finite_divisionRing {R S D : Type*} [CommRing R] [Ring S]
    [Algebra R S] [Module.Finite R S] [DivisionRing D] [Finite D] {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) {f : S →+* D} (hf : Function.Surjective f)
    (hker : ∀ x, f x = 0 → x ∈ I • (⊤ : Submodule R S)) (x y : S) : Commute x y := by
  let : Field D := littleWedderburn D
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Dˣ)
  obtain ⟨s, hs⟩ := hf ζ
  let P := Algebra.adjoin R {s}
  have hsP : s ∈ P := Algebra.self_mem_adjoin_singleton R s
  -- Every element of `S` agrees modulo `I S` with zero or a power of `s`.
  have hP : (⊤ : Submodule R S) ≤ Subalgebra.toSubmodule P := by
    refine Submodule.le_of_le_smul_of_le_jacobson (I := I) Module.Finite.fg_top
      hI fun z _ ↦ ?_
    obtain ⟨p, hp, hpz⟩ : ∃ p ∈ P, f p = f z := by
      by_cases hz : f z = 0
      · exact ⟨0, zero_mem _, by rw [map_zero, hz]⟩
      · obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.mpr (hζ (Units.mk0 _ hz)))
        refine ⟨s ^ n, pow_mem hsP n, ?_⟩
        have := congrArg Units.val hn
        simpa [hs] using this
    rw [← add_sub_cancel p z]
    exact Submodule.add_mem_sup hp (hker _ (by rw [map_sub, hpz, sub_self]))
  have hx : x ∈ P := hP Submodule.mem_top
  have hy : y ∈ P := hP Submodule.mem_top
  exact Algebra.commute_of_mem_adjoin_singleton_of_commute hy
    (Algebra.commute_of_mem_adjoin_self hx).symm

end TauCeti
