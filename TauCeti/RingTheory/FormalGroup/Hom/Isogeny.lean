/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.RingTheory.FormalGroup.Hom.Basic

/-!
# Isogenies of formal group laws

A homomorphism `f : F → G` of formal group laws over a local ring `R` is an *isogeny* if it is
nonzero modulo the maximal ideal of `R`. Isogenies contain the identities and are closed under
composition, because over a field the substitution of a nonzero power series with zero constant
coefficient into a nonzero power series is nonzero.

Over a complete local ring, `f` is an isogeny exactly when `R⟦X⟧ ⧸ (f)` is a finite `R`-module
(`TauCeti.FormalGroupHom.isIsogeny_iff_finite_kernelAlgebra`).

## Main definitions

* `TauCeti.FormalGroupHom.IsIsogeny`: `f` is nonzero modulo the maximal ideal.

## Main results

* `TauCeti.FormalGroupHom.IsIsogeny.comp`: the composite of two isogenies is an isogeny.

## References

* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer (1967), 158–183, §2.2.
-/

public section

open IsLocalRing PowerSeries

namespace TauCeti.FormalGroupHom

variable {R : Type*} [CommRing R] [IsLocalRing R] {F G H : FormalGroup R}

/-- A homomorphism of formal group laws over a local ring is an *isogeny* if it is nonzero modulo
the maximal ideal. Over a complete local ring this says that the coordinate ring of its kernel is a
finite module (`TauCeti.FormalGroupHom.isIsogeny_iff_finite_kernelAlgebra`). -/
class IsIsogeny (f : FormalGroupHom F G) : Prop where
  /-- The reduction of an isogeny is nonzero. -/
  map_residue_ne_zero (f) : f.toPowerSeries.map (residue R) ≠ 0

export IsIsogeny (map_residue_ne_zero)

theorem isIsogeny_iff (f : FormalGroupHom F G) :
    f.IsIsogeny ↔ f.toPowerSeries.map (residue R) ≠ 0 :=
  ⟨fun _ ↦ f.map_residue_ne_zero, fun h ↦ ⟨h⟩⟩

instance : (id F).IsIsogeny := (isIsogeny_iff _).mpr <| by simp

/-- The composite of two isogenies is an isogeny. -/
theorem IsIsogeny.comp (g : FormalGroupHom G H) (f : FormalGroupHom F G) [g.IsIsogeny]
    [f.IsIsogeny] : (g.comp f).IsIsogeny := by
  rw [isIsogeny_iff, comp_toPowerSeries, map_subst' _ f.hasSubst]
  have h : constantCoeff (f.toPowerSeries.map (residue R)) = 0 := by
    rw [← map_toPowerSeries, zero_constantCoeff]
  exact (subst_eq_zero_iff h f.map_residue_ne_zero).not.mpr g.map_residue_ne_zero

end TauCeti.FormalGroupHom
