/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.HopkinsLevitzki

/-!
# Finiteness of Artinian quotients of local algebras

Let `A` be a local `O`-algebra whose residue field is finite over `O`. An Artinian ring `R` which
is a quotient of `A` is local, with residue field a quotient of that of `A`. Its Jacobson radical
is nilpotent and its quotient by the Jacobson radical is finite over `O`, so `R` is finite over
`O` by the Hopkins–Levitzki argument `IsSemiprimaryRing.finite_of_isNoetherian`.

## Main results

* `Module.Finite.of_isArtinianRing_of_surjective`: an Artinian quotient of a local `O`-algebra with
  residue field finite over `O` is finite over `O`.
-/

public section

open IsLocalRing

variable {O A R : Type*} [CommRing O] [CommRing A] [IsLocalRing A] [Algebra O A]
  [Module.Finite O (ResidueField A)] [CommRing R] [IsArtinianRing R] [Algebra O R]

/-- An Artinian ring `R` which is a quotient of a local `O`-algebra `A` with residue field finite
over `O` is finite over `O`. -/
theorem Module.Finite.of_isArtinianRing_of_surjective (e : A →ₐ[O] R)
    (he : Function.Surjective e) : Module.Finite O R := by
  nontriviality R
  have : IsLocalRing R := .of_surjective' e.toRingHom he
  have : IsLocalHom e := ⟨(IsLocalHom.of_surjective e.toRingHom he).map_nonunit⟩
  have : Module.Finite O (R ⧸ Ring.jacobson R) := by
    rw [ringJacobson_eq_maximalIdeal]
    refine .of_surjective (ResidueField.mapAlgHom e).toLinearMap fun y ↦ ?_
    obtain ⟨y, rfl⟩ := residue_surjective y
    obtain ⟨a, rfl⟩ := he y
    exact ⟨residue A a, ResidueField.mapAlgHom_residue e a⟩
  exact IsSemiprimaryRing.finite_of_isNoetherian O R R
