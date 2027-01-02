/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.RingTheory.Flat.Localization

/-!
# Smoothness at a prime: flatness of the local ring

Let `S` be a finitely presented `R`-algebra and `q` a prime of `S`. If `S` is smooth over `R` at
`q` (`Algebra.IsSmoothAt R q`), then the local ring `S_q` is flat over `R`.

## Main results

* `Algebra.IsSmoothAt.flat_localization`: if `S` is finitely presented over `R` and smooth at `q`,
  then `S_q` is flat over `R`.
-/

public section

namespace Algebra

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- If `S` is finitely presented over `R` and smooth at a prime `q`, then `S_q` is flat over
`R`. -/
theorem IsSmoothAt.flat_localization [FinitePresentation R S] (q : Ideal S) [q.IsPrime]
    [IsSmoothAt R q] : Module.Flat R (Localization.AtPrime q) := by
  obtain ⟨f, hfq, _⟩ := IsSmoothAt.exists_notMem_smooth R q
  exact .of_isLocalization_of_le (Submonoid.powers_le.mpr (Ideal.mem_primeCompl_iff.mpr hfq))
    (Localization.Away f) (Localization.AtPrime q)

end Algebra
