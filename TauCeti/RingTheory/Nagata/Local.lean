/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Japanese.Finite
public import TauCeti.RingTheory.Nagata

import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.RingTheory.Localization.LocalizationLocalization

/-!
# Testing the Nagata property on finite algebras

For a Noetherian ring, testing the Nagata property reduces to checking N-1 for finite
domain algebras. We also show that the local ring of a finite algebra at a prime is
Nagata if the local ring of the base at the contracted prime is Nagata.

Testing finite extension domains requires an injective structure map. Here we apply
`TauCeti.Ring.isJapanese_iff_forall_isN1_of_finite` to each prime quotient, so the
resulting finite domain algebras over the original ring may have nonzero kernel.

## References

* [Stacks Project, Tag 0351](https://stacks.math.columbia.edu/tag/0351)
-/

public section

universe u v

namespace TauCeti.Ring

variable {R : Type u} [CommRing R]

/-- A Noetherian ring is Nagata if and only if every module-finite algebra that is a
domain is N-1. It suffices to test algebras in the universe of the base. The structure
maps may have nonzero kernel. -/
theorem isNagata_iff_forall_isN1_of_finite [IsNoetherianRing R] :
    IsNagata R ↔ ∀ (S : Type u) [CommRing S] [IsDomain S] [Algebra R S]
      [Module.Finite R S], IsN1 S := by
  refine ⟨fun _ S _ _ _ _ ↦ ?_, fun h ↦ ?_⟩
  · have := IsNagata.of_finite R S
    infer_instance
  refine { isJapanese_quotient := fun p _ ↦ isJapanese_iff_forall_isN1_of_finite.mpr ?_ }
  intro S _ _ _ _ _
  let : Algebra R S := ((algebraMap (R ⧸ p) S).comp (Ideal.Quotient.mk p)).toAlgebra
  have : IsScalarTower R (R ⧸ p) S := .of_algebraMap_eq' rfl
  have : Module.Finite R S := .trans (R ⧸ p) _
  exact h S

/-- If the localization of the base at the contraction of a prime is Nagata, the
corresponding local ring of a finite algebra is Nagata. -/
theorem IsNagata.localization_atPrime_of_finite (R : Type u) [CommRing R] {S : Type v}
    [CommRing S] [Algebra R S] [Module.Finite R S] (q : Ideal S) [q.IsPrime]
    [IsNagata (Localization.AtPrime (q.under R))] : IsNagata (Localization.AtPrime q) := by
  let p := q.under R
  let T := Localization (Algebra.algebraMapSubmonoid S p.primeCompl)
  have : IsNagata T := IsNagata.of_finite (Localization.AtPrime p) T
  obtain ⟨Q, _, _, ⟨e⟩⟩ :=
    (Algebra.algebraMapSubmonoid S p.primeCompl).exists_algEquiv_localization_atPrime T
      (Localization.AtPrime q) q (Ideal.disjoint_primeCompl_of_liesOver q p)
  exact e.symm.toRingEquiv.isNagata

end TauCeti.Ring
