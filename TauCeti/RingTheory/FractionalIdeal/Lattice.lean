/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Basic
public import TauCeti.Algebra.Module.Lattice
import TauCeti.RingTheory.FractionalIdeal.BaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Full lattices from fractional ideals

A nonzero finitely generated fractional ideal is a full lattice in the fraction field.
-/

public section

open scoped nonZeroDivisors

namespace FractionalIdeal

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K]

/-- A nonzero finitely generated fractional ideal is a full lattice in the fraction field. -/
theorem isFullLattice (I : FractionalIdeal A⁰ K) (hI : I ≠ 0) (hfg : (I : Submodule A K).FG) :
    (I : Submodule A K).IsFullLattice K where
  __ := Submodule.IsLattice.of_fg K hfg
  span_eq_top := by
    rw [← Submodule.range_subtype (I : Submodule A K), ← LinearMap.range_liftBaseChange]
    exact LinearMap.range_eq_top.mpr (isBaseChange_subtype hI).liftBaseChange_bijective.2

end FractionalIdeal
