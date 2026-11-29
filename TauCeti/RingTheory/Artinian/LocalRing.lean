/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.RingTheory.Artinian.Torsion

/-!
# Artinian modules over commutative local rings

Let `R` be a commutative local ring with maximal ideal `𝔪`, and let `M` be an Artinian
`R`-module. Since `𝔪` equals the Jacobson radical of `R`,
`Ideal.primaryComponent_eq_top_of_isArtinian` shows that `M` equals its `𝔪`-primary component
(`TauCeti.primaryComponent_maximalIdeal_eq_top_of_isArtinian`), with no Noetherian or
finitely-generated maximal ideal hypothesis on `R`.

## Main results

* `TauCeti.primaryComponent_maximalIdeal_eq_top_of_isArtinian`: over a local ring, every Artinian
  module is maximal-ideal-power torsion.
* `TauCeti.mem_primaryComponent_maximalIdeal_of_isArtinian`: every element of an Artinian module
  over a local ring is annihilated by a power of the maximal ideal.

## References

* [Stacks Project, Section 47.7](https://stacks.math.columbia.edu/tag/08Z1) and
  [Proposition 47.7.8](https://stacks.math.columbia.edu/tag/08Z9).
* W. Bruns, J. Herzog, *Cohen–Macaulay rings*, Section 3.2.
-/

public section

open IsLocalRing Submodule

namespace TauCeti

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

variable (R M) in
/-- Over a local ring, every Artinian module equals its maximal-ideal primary component: each
element is annihilated by some power of the maximal ideal. -/
theorem primaryComponent_maximalIdeal_eq_top_of_isArtinian [IsArtinian R M] :
    (maximalIdeal R).primaryComponent M = ⊤ :=
  (maximalIdeal R).primaryComponent_eq_top_of_isArtinian
    (IsLocalRing.ringJacobson_eq_maximalIdeal (R := R)).ge

/-- Every element of an Artinian module over a local ring is annihilated by a power of the
maximal ideal. -/
theorem mem_primaryComponent_maximalIdeal_of_isArtinian [IsArtinian R M] (x : M) :
    x ∈ (maximalIdeal R).primaryComponent M := by
  rw [primaryComponent_maximalIdeal_eq_top_of_isArtinian]
  exact mem_top

end TauCeti
