/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Local homomorphisms into subalgebras

Unit reflection (`IsLocalHom`) passes from an algebra `R → S` to every subalgebra `T` of `S`
(`Subalgebra.isLocalHom_algebraMap`), and to the image of `S` under an injective homomorphism of
`R`-algebras (`AlgHom.isLocalHom_algebraMap_range`). If `R → S` is injective, the map from `R` to
its image in `S` is local (`Subalgebra.isLocalHom_algebraMap_bot`).

## Main results

* `Subalgebra.isLocalHom_algebraMap`: if `R → S` is a local homomorphism, then `R → T` is a local
  homomorphism for every `T : Subalgebra R S`.
* `Subalgebra.isLocalHom_algebraMap_bot`: if `R → S` is injective, then `R → ⊥` is a local
  homomorphism for `⊥ : Subalgebra R S`.
* `AlgHom.isLocalHom_algebraMap_range`: if `R → S` is a local homomorphism and `f : S →ₐ[R] A` is
  injective, then `R → f.range` is a local homomorphism.
-/

public section

namespace Subalgebra

variable {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]

/-- If `R → S` reflects units, then so does `R → T` for every subalgebra `T` of `S`. -/
instance isLocalHom_algebraMap [IsLocalHom (algebraMap R S)] (T : Subalgebra R S) :
    IsLocalHom (algebraMap R T) :=
  have : IsLocalHom ((T.val : T →+* S).comp (algebraMap R T)) := by
    rwa [T.val.comp_algebraMap]
  isLocalHom_of_comp _ (T.val : T →+* S)

/-- If `R → S` is injective, the map from `R` to its image in `S` reflects units. -/
instance isLocalHom_algebraMap_bot [FaithfulSMul R S] :
    IsLocalHom (algebraMap R (⊥ : Subalgebra R S)) where
  map_nonunit r hr := by
    simpa using hr.map (Algebra.botEquivOfInjective (FaithfulSMul.algebraMap_injective R S))

end Subalgebra

namespace AlgHom

variable {R S A : Type*} [CommSemiring R] [Semiring S] [Algebra R S] [Semiring A] [Algebra R A]

/-- If `R → S` reflects units, then so does the map from `R` to the image of `S` under an injective
homomorphism of `R`-algebras. -/
theorem isLocalHom_algebraMap_range [IsLocalHom (algebraMap R S)] (f : S →ₐ[R] A)
    (hf : Function.Injective f) : IsLocalHom (algebraMap R f.range) where
  map_nonunit r hr := isUnit_of_map_unit (algebraMap R S) r <| by
    simpa using hr.map (AlgEquiv.ofInjective f hf).symm

end AlgHom
