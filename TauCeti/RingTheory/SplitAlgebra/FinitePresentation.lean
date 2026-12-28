/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.SplitAlgebra.Basic
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.RingTheory.Pure.FinitePresentation

/-!
# Split algebras that are finitely presented modules

For an `R`-algebra `S` that is finitely presented as an `R`-module, the structure map `R → S` is
pure exactly when `S` is split over `R` (`TauCeti.SplitAlgebra`: some `R`-linear form on `S` takes
`1` to `1`), and exactly when `S` is a generator of the category of `R`-modules
(`TauCeti.Module.IsGenerator`).

## Main results

* `TauCeti.splitAlgebra_iff_isPure_of_finitePresentation`: the retraction criterion.
* `RingHom.isPure_algebraMap_iff_isGenerator`: the generator criterion.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), Annexe A,
  Lemmes A.1.1 and A.2.1.
* H. Matsumura, *Commutative ring theory*, Appendix to §7 (pure submodules).
-/

public section

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.FinitePresentation R S]

/-- An `R`-algebra `S` that is finitely presented as an `R`-module is split over `R`, that is,
`R → S` has an `R`-linear retraction, if and only if its structure map is pure. -/
theorem splitAlgebra_iff_isPure_of_finitePresentation :
    SplitAlgebra R S ↔ (algebraMap R S).IsPure := by
  refine ⟨SplitAlgebra.isPure_algebraMap, fun h ↦ ?_⟩
  have : Module.FinitePresentation R (S ⧸ LinearMap.range (Algebra.linearMap R S)) :=
    Module.FinitePresentation.quotient (Submodule.fg_range _)
  obtain ⟨ρ, hρ⟩ := (LinearMap.isPure_iff_exists_retraction (LinearMap.exact_map_mkQ_range _)
    (Submodule.mkQ_surjective _)).mp (RingHom.isPure_algebraMap_iff.mp h)
  exact SplitAlgebra.of_map_one ρ (by simpa using LinearMap.congr_fun hρ 1)

end TauCeti

namespace RingHom

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.FinitePresentation R S]

/-- **The generator criterion.** For an `R`-algebra `S` that is finitely presented as an
`R`-module, the structure map `R → S` is pure if and only if `S` is a generator of the category of
`R`-modules: finitely many linear forms `φᵢ` on `S` and elements `sᵢ` satisfy `∑ᵢ φᵢ(sᵢ) = 1`. -/
theorem isPure_algebraMap_iff_isGenerator :
    (algebraMap R S).IsPure ↔ TauCeti.Module.IsGenerator R S := by
  rw [← TauCeti.splitAlgebra_iff_isPure_of_finitePresentation, TauCeti.isGenerator_iff_splitAlgebra]

end RingHom
