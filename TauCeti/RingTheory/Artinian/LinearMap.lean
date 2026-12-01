/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
import TauCeti.Algebra.Module.LinearMap.Finite

/-!
# Linear maps into Artinian modules

Let `S` be a semiring and `R` a ring acting on an `S`-module `E` through `S`-linear maps. If `M`
is finitely generated over `S` and `E` is Artinian over `R`, then the `R`-module `Hom_S(M, E)` is
Artinian (`TauCeti.isArtinian_linearMap_of_finite`), by embedding it into a finite power of `E`.
-/

public section

namespace TauCeti

/-- If `E` is Artinian over `R` and `S` acts on `E` commuting with `R`, then `Hom_S(M, E)` is
Artinian over `R` for every finitely generated `S`-module `M`. -/
theorem isArtinian_linearMap_of_finite {R S E : Type*} [Ring R] [Semiring S]
    [AddCommGroup E] [Module R E] [Module S E] [SMulCommClass S R E] [IsArtinian R E]
    (M : Type*) [AddCommMonoid M] [Module S M] [Module.Finite S M] :
    IsArtinian R (M →ₗ[S] E) := by
  obtain ⟨n, f, hf⟩ := exists_injective_linearMap_pi_of_finite R S M E
  exact isArtinian_of_injective f hf

end TauCeti
