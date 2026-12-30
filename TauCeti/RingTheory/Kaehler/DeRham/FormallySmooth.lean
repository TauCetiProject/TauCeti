/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.Kaehler.DeRham.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.RingTheory.Kaehler.BaseChange
import TauCeti.RingTheory.Kaehler.DeRham.BaseChange

/-!
# The de Rham complex of a formally smooth extension

Let `B` be a formally smooth `A`-algebra over a base ring `R`. The map `B ⊗[A] Ω[A⁄R] → Ω[B⁄R]` has
a `B`-linear retraction, so it induces an injection of exterior algebras over `B`. Hence the
pullback of differential forms from `A` to `B` is injective when `Ω[A⁄R]` is projective and `A → B`
is injective. This applies to formally étale extensions, and so to every separable algebraic
extension of fields, finite or not.

## Main results

* `TauCeti.KaehlerDeRham.map_toAlgHom_injective_of_formallySmooth`: the pullback of differential
  forms to a formally smooth extension is injective.

## References

* The Stacks Project, Tag 00S2, for the Jacobi–Zariski sequence, which gives the retraction of
  `B ⊗[A] Ω[A⁄R] → Ω[B⁄R]`.
-/

public section

open KaehlerDifferential TensorProduct

namespace TauCeti.KaehlerDeRham

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Algebra A B] [IsScalarTower R A B]

/-- **Injectivity of the pullback of forms along a formally smooth extension.** If `B` is a faithful
formally smooth `A`-algebra and `Ω[A⁄R]` is projective, then `⋀_A Ω[A⁄R] → ⋀_B Ω[B⁄R]` is
injective. -/
theorem map_toAlgHom_injective_of_formallySmooth [Algebra.FormallySmooth A B]
    [Module.Projective A Ω[A⁄R]] [FaithfulSMul A B] :
    Function.Injective (map (IsScalarTower.toAlgHom R A B)) := by
  intro x y h
  rw [map_toAlgHom_eq_map_mapBaseChange, map_toAlgHom_eq_map_mapBaseChange] at h
  exact Module.Flat.tensorProduct_mk_injective A _ B
    ((ExteriorAlgebra.baseChangeEquiv A Ω[A⁄R] B).injective
      (ExteriorAlgebra.map_injective (exists_retraction_mapBaseChange R A B) h))

end TauCeti.KaehlerDeRham
