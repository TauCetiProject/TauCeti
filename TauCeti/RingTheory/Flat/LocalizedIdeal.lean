/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Localization.Ideal

/-!
# Localizations of flat ideals

If `I` is an ideal of `R` that is flat as an `R`-module and `S` is a localization of `R`, then the
extended ideal `I S` is flat as an `S`-module: the map `I → I S` is a localization of modules.

## Main statements

* `Ideal.flat_map_algebraMap_of_isLocalization`: the extension of a flat ideal to a localization
  is flat.
-/

public section

namespace Ideal

/-- The extension `I S` of a flat ideal `I` of `R` to a localization `S` of `R` is flat over
`S`. -/
theorem flat_map_algebraMap_of_isLocalization {R : Type*} [CommSemiring R] (M : Submonoid R)
    (S : Type*) [CommSemiring S] [Algebra R S] [IsLocalization M S] (I : Ideal R)
    [Module.Flat R I] : Module.Flat S (I.map (algebraMap R S)) :=
  -- The map from `I` to its localization is a localization of modules, and the localization of
  -- `I` is `I S` as an ideal.
  have := Module.Flat.of_isLocalizedModule S M (I.toLocalized' S M (Algebra.linearMap R S))
  Module.Flat.of_linearEquiv (LinearEquiv.ofEq _ _ (Ideal.localized'_eq_map S M I).symm)

end Ideal
