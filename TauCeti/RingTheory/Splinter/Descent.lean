/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import TauCeti.RingTheory.Splinter.Basic

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Reduced
import TauCeti.RingTheory.Flat.Noetherian
import TauCeti.RingTheory.SplitAlgebra.Descent

/-!
# Descent and local detection of splinters

A finite algebra `S` with injective structure map over a noetherian ring `R` stays finite with
injective structure map after base change to a flat `R`-algebra `R'`
(`Algebra.TensorProduct.includeLeft_injective`). Splitting of `S` descends
from `R' ⊗[R] S` along a faithfully flat `R'`, and it can be detected after localizing at every
maximal ideal (`TauCeti.SplitAlgebra`, in `TauCeti.RingTheory.SplitAlgebra.Descent`). A ring with
a faithfully flat noetherian algebra is noetherian (`IsNoetherianRing.of_faithfullyFlat`). Being a
splinter therefore descends along faithfully flat maps and is detected at maximal ideals.

These are the reductions that bring the direct summand theorem for a noetherian regular ring
down to complete regular local rings, and then to complete regular local rings with a convenient
residue field.

## Main results

* `TauCeti.Splinter.of_faithfullyFlat`: a ring with a faithfully flat algebra that is a splinter
  is a splinter.
* `TauCeti.Splinter.of_localization_maximal`: a noetherian ring whose localizations at all maximal
  ideals are splinters is a splinter.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), §3.1 and Annexe A.2.
* B. Bhatt, *On the direct summand conjecture and its derived variant*, Invent. Math. 212 (2018),
  proof of Theorem 5.4.
-/

public section

open TensorProduct

namespace TauCeti.Splinter

universe u v

variable {R : Type u} [CommRing R]

/-- **Splinters descend along faithfully flat maps.** A ring `R` with a faithfully flat algebra
`R'` that is a splinter is itself a splinter. -/
theorem of_faithfullyFlat (R' : Type v) [CommRing R'] [Algebra R R'] [Module.FaithfullyFlat R R']
    (h : Splinter R') : Splinter R := by
  have := h.isNoetherianRing
  have := h.isReduced
  have := IsNoetherianRing.of_faithfullyFlat (A := R) R'
  refine ⟨‹_›, isReduced_of_injective (algebraMap R R') (FaithfulSMul.algebraMap_injective R R'),
    fun S _ _ _ hinj ↦ ?_⟩
  have : Module.FinitePresentation R S := Module.finitePresentation_of_finite R S
  exact (splitAlgebra_tensorProduct_iff_of_faithfullyFlat R').1
    (h.splitAlgebra (Algebra.TensorProduct.includeLeft_injective (S := R') hinj))

/-- **Being a splinter is detected at maximal ideals.** A noetherian ring whose localizations at
all maximal ideals are splinters is a splinter. -/
theorem of_localization_maximal [IsNoetherianRing R]
    (h : ∀ (m : Ideal R) [m.IsMaximal], Splinter (Localization.AtPrime m)) : Splinter R := by
  refine ⟨‹_›, isReduced_ofLocalizationMaximal R fun m _ ↦ (h m).isReduced,
    fun S _ _ _ hinj ↦ ?_⟩
  have : Module.FinitePresentation R S := Module.finitePresentation_of_finite R S
  exact splitAlgebra_iff_localized_maximal.2 fun m _ ↦ (h m).splitAlgebra
    (Algebra.TensorProduct.includeLeft_injective (S := Localization.AtPrime m) hinj)

end TauCeti.Splinter
