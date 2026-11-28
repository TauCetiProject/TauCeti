/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries
import TauCeti.RingTheory.Iwasawa.PseudoNull.ProjectiveDimension

/-!
# Projective dimension and finite Iwasawa submodules

`TauCeti.Iwasawa.hasProjectiveDimensionLE_one_iff_forall_finite_eq_bot` says that a finitely
generated module over a power series ring over a discrete valuation ring with finite residue field
has projective dimension at most one exactly when every submodule with finitely many elements
is zero.
It specializes
`TauCeti.Iwasawa.hasProjectiveDimensionLE_one_iff_forall_finite_eq_bot_of_ringKrullDim_eq_two`.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, (5.3.19).
-/

public section

open CategoryTheory IsLocalRing
open scoped PowerSeries

namespace TauCeti.Iwasawa

universe u v

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M]

/-- For a finitely generated module over `R⟦X⟧`, with `R` a discrete valuation ring of finite
residue field, projective dimension is at most one if and only if every submodule with finitely
many elements is zero (NSW (5.3.19)). -/
theorem hasProjectiveDimensionLE_one_iff_forall_finite_eq_bot [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (ResidueField R)] [Small.{v} (R⟦X⟧)] [Module R⟦X⟧ M]
    [Module.Finite R⟦X⟧ M] :
    HasProjectiveDimensionLE (ModuleCat.of R⟦X⟧ M) 1 ↔
      ∀ N : Submodule R⟦X⟧ M, Finite N → N = ⊥ :=
  hasProjectiveDimensionLE_one_iff_forall_finite_eq_bot_of_ringKrullDim_eq_two
    (PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := R))

end TauCeti.Iwasawa
