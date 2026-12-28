/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RegularLocalRing.PowerSeries
public import TauCeti.RingTheory.Iwasawa.Char.Divisorial
import TauCeti.RingTheory.RegularLocalRing.AuslanderBuchsbaum.Basic

/-!
# Projective dimension, finite Iwasawa submodules and Fitting ideals

`TauCeti.Iwasawa.hasProjectiveDimensionLE_one_iff_forall_finite_eq_bot` says that a finitely
generated module over a power series ring over a discrete valuation ring with finite residue field
has projective dimension at most one exactly when every submodule with finitely many elements
is zero.
It specializes `TauCeti.projectiveDimension_lt_ringKrullDim_iff_forall_finite_eq_bot`, which
uses Auslander–Buchsbaum and the associated-prime criterion for positive depth.

`TauCeti.Iwasawa.fittingIdeal_eq_charIdeal_of_forall_finite_eq_bot` says that for a finitely
generated torsion `R⟦X⟧`-module `N` with no nonzero finite submodule, `Fitt₀(N) = char(N)`.
Such a module has projective dimension at most one, so its zeroth Fitting ideal is divisorial
and equals the characteristic ideal.

## Main results

* `TauCeti.Iwasawa.hasProjectiveDimensionLE_one_iff_forall_finite_eq_bot`: projective dimension
  at most one is equivalent to having no nonzero finite submodule.
* `TauCeti.Iwasawa.fittingIdeal_eq_charIdeal_of_forall_finite_eq_bot`: `Fitt₀(N) = char(N)` for
  a finitely generated torsion module with no nonzero finite submodule.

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
      ∀ N : Submodule R⟦X⟧ M, Finite N → N = ⊥ := by
  -- Over the power series ring, projective dimension at most one is strictly below dimension.
  rw [← projectiveDimension_le_iff, ← ENat.WithBot.lt_add_one_iff, Nat.cast_one, one_add_one_eq_two,
    ← PowerSeries.ringKrullDim_of_isDiscreteValuationRing (R := R),
    projectiveDimension_lt_ringKrullDim_iff_forall_finite_eq_bot]

/-- **Fitting ideal equals characteristic ideal over `R⟦X⟧`.** Let `R` be a discrete valuation ring
with finite residue field, and `N` a finitely generated torsion `R⟦X⟧`-module with no nonzero
finite submodule. Then `Fitt₀(N) = char(N)`. -/
theorem fittingIdeal_eq_charIdeal_of_forall_finite_eq_bot [IsDomain R] [IsDiscreteValuationRing R]
    [Finite (ResidueField R)] [Small.{v} R⟦X⟧] {N : Type v} [AddCommGroup N] [Module R⟦X⟧ N]
    [Module.Finite R⟦X⟧ N]
    (hN : Module.IsTorsion R⟦X⟧ N) (h : ∀ K : Submodule R⟦X⟧ N, Finite K → K = ⊥) :
    fittingIdeal R⟦X⟧ N 0 = charIdeal R⟦X⟧ N := by
  rw [fittingIdeal_eq_divisorialCharIdeal hN
    ((hasProjectiveDimensionLE_one_iff_forall_finite_eq_bot (R := R) (M := N)).mpr h),
    divisorialCharIdeal_eq_charIdeal]

end TauCeti.Iwasawa
