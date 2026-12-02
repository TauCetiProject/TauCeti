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

Over a valuation ring, finitely generated torsion-free modules are free
(`Module.free_of_finite_of_isTorsionFree_of_valuationRing`), as are finitely generated submodules
of torsion-free modules (`Submodule.free_of_fg_of_valuationRing`). These results are useful
for studying Fitting ideals over valuation rings.
-/

public section

variable {R M : Type*} [CommRing R] [IsDomain R] [ValuationRing R]
  [AddCommMonoid M] [Module R M]

/-- A finitely generated torsion-free module over a valuation ring is free
(Stacks, Tags 0539 and 00NZ). -/
instance (priority := 100) Module.free_of_finite_of_isTorsionFree_of_valuationRing
    [Module.Finite R M] [Module.IsTorsionFree R M] : Module.Free R M := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  have : Module.Flat R M := Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr
    (Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance)
  exact Module.free_of_flat_of_isLocalRing

/-- A finitely generated submodule of a torsion-free module over a valuation ring is free.
In particular, the ambient module can be free of any rank (cf. Stacks, Tag 0ASU). -/
theorem Submodule.free_of_fg_of_valuationRing [Module.IsTorsionFree R M] {S : Submodule R M}
    (hS : S.FG) : Module.Free R S := by
  have : Module.Finite R S := Module.Finite.of_fg hS
  infer_instance

example [Module.Free R M] (S : Submodule R M) (hS : S.FG) : Module.Free R S :=
  Submodule.free_of_fg_of_valuationRing hS
