/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.Algebra.Module.NatInt
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.Module

/-!
# Finite torsion-free modules over valuation rings

`Module.free_of_fg_torsionFree_valuationRing` combines the flatness criterion
`Module.Flat.flat_iff_torsion_eq_bot_of_isBezout` with `Module.free_of_flat_of_isLocalRing`.
`Submodule.free_of_fg_of_valuationRing` applies this to finitely generated submodules of
torsion-free modules.
-/

public section

variable {R M : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
  [AddCommMonoid M] [Module R M]

/-- A finitely generated torsion-free module over a valuation ring is free, by flatness
(Stacks, Tags 0539 and 00NZ). -/
theorem Module.free_of_fg_torsionFree_valuationRing [Module.Finite R M]
    [Module.IsTorsionFree R M] : Module.Free R M := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  have : Module.Flat R M := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  exact Module.free_of_flat_of_isLocalRing

/-- A finitely generated submodule of a torsion-free module over a valuation ring is free.
In particular, the ambient module can be free of any rank (cf. Stacks, Tag 0ASU). -/
theorem Submodule.free_of_fg_of_valuationRing [Module.IsTorsionFree R M] (S : Submodule R M)
    (hS : S.FG) : Module.Free R S := by
  have : Module.Finite R S := Module.Finite.of_fg hS
  exact Module.free_of_fg_torsionFree_valuationRing

example [Module.Free R M] (S : Submodule R M) (hS : S.FG) : Module.Free R S :=
  S.free_of_fg_of_valuationRing hS
