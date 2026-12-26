/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Kaehler.DeRham.Basic
public import Mathlib.RingTheory.Etale.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Semilinear.Basis
import TauCeti.RingTheory.Kaehler.FormallyEtale

/-!
# The de Rham complex of a formally étale extension

Let `B` be a formally étale `A`-algebra over a base ring `R`. A basis of `Ω[A⁄R]` is carried to a
basis of `Ω[B⁄R]`, so the pullback of differential forms from `A` to `B` is injective when `Ω[A⁄R]`
is free and `A → B` is injective. This applies to every separable algebraic extension of fields,
finite or not.

## Main results

* `TauCeti.KaehlerDeRham.coe_map_eq_semilinearMap`: the pullback of differential forms is the
  semilinear functoriality of the exterior algebra applied to the pullback of `1`-forms.
* `TauCeti.KaehlerDeRham.map_toAlgHom_injective_of_formallyEtale`: the pullback of differential
  forms to a formally étale extension is injective.

## References

* The Stacks Project, Tag 00S2, for the Jacobi–Zariski sequence, which gives
  `B ⊗[A] Ω[A⁄R] ≃ Ω[B⁄R]`.
-/

public section

open KaehlerDifferential Module

namespace TauCeti.KaehlerDeRham

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- The pullback of differential forms along an `R`-algebra map is the map induced on exterior
algebras by the semilinear pullback `Ω[A⁄R] → Ω[B⁄R]` of `1`-forms. -/
theorem coe_map_eq_semilinearMap (f : A →ₐ[R] B) :
    (map f : ExteriorAlgebra A Ω[A⁄R] →+* ExteriorAlgebra B Ω[B⁄R]) =
      ExteriorAlgebra.semilinearMap (mapSemilinear f) :=
  ExteriorAlgebra.ringHom_ext
    (fun a ↦ (map_algebraMap f a).trans (ExteriorAlgebra.semilinearMap_algebraMap _ a).symm)
    fun ω ↦ (map_ι f ω).trans (ExteriorAlgebra.semilinearMap_ι _ ω).symm

variable [Algebra A B] [IsScalarTower R A B]

/-- **Injectivity of the pullback of forms along a formally étale extension.** If `B` is a faithful
formally étale `A`-algebra and `Ω[A⁄R]` is free, then `⋀_A Ω[A⁄R] → ⋀_B Ω[B⁄R]` is injective. -/
theorem map_toAlgHom_injective_of_formallyEtale [Algebra.FormallyEtale A B]
    [Module.Free A Ω[A⁄R]] [FaithfulSMul A B] :
    Function.Injective (map (IsScalarTower.toAlgHom R A B)) := by
  classical
  let b := Free.chooseBasis A Ω[A⁄R]
  let : LinearOrder (Free.ChooseBasisIndex A Ω[A⁄R]) := IsWellOrder.linearOrder WellOrderingRel
  let b' := kaehlerBasisOfFormallyEtale R A B b
  intro x y h
  refine b.ExteriorAlgebra.ext_elem fun s ↦ FaithfulSMul.algebraMap_injective A B ?_
  have hb (i) : mapSemilinear (IsScalarTower.toAlgHom R A B) (b i) = b' i :=
    (mapSemilinear_toAlgHom_apply _).trans (kaehlerBasisOfFormallyEtale_apply R A B b i).symm
  have hr (z) := ExteriorAlgebra.repr_semilinearMap_apply _ b b' hb z s
  simp only [← coe_map_eq_semilinearMap] at hr
  exact (hr x).symm.trans ((congrArg (b'.ExteriorAlgebra.repr · s) h).trans (hr y))

end TauCeti.KaehlerDeRham
