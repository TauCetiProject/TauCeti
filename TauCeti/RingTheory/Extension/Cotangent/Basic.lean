/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import TauCeti.RingTheory.Ideal.Quotient.EquivOfEqKer

/-!
# The conormal module of an extension and ideals equal to its kernel

For an extension `E` of an `R`-algebra `S`, the conormal module `E.Cotangent` is `J ⧸ J²` for `J`
the kernel of `E.Ring → S`. This file compares it with `I ⧸ I²` for an ideal `I` which is equal to
`J` but given in another form, for instance by generators. It also records that linear maps out of
`E.Cotangent` are determined by their values on classes of elements of `J`, and that a homomorphism
of extensions is compatible with the differentials `J ⧸ J² → S ⊗ Ω` tensored with a module, and
with their transposes.

## Main definitions

* `Algebra.Extension.cotangentEquivOfEqKer`: the conormal module of an extension is that of any
  ideal equal to its kernel, linearly over the ring of the extension.
* `Algebra.Extension.cotangentEquivOfEqKerₛₗ`: the same map, semilinear along the isomorphism from
  the quotient by the ideal.

## Main results

* `Algebra.Extension.Cotangent.hom_ext`: linear maps out of the conormal module agree when they
  agree on classes of elements of the kernel.
* `Algebra.Extension.lTensor_cotangentComplex_map`: the maps induced by a homomorphism of extensions
  commute with the differentials, after tensoring with a module.
* `Algebra.Extension.dualMap_map_comp_dualMap_cotangentComplex`: the transposes of these maps
  commute with the transposes of the differentials.
* `Algebra.Extension.Hom.finite_cotangentSpace`: finiteness of the cotangent space passes along
  homomorphisms of extensions with finite relative differentials.
-/

public section

open TensorProduct KaehlerDifferential

namespace Algebra.Extension

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (E : Algebra.Extension R S)
  {I : Ideal E.Ring} (hI : I = E.ker)

/-- Two linear maps out of the conormal module `J ⧸ J²` of an extension agree when they agree on the
classes of elements of the kernel `J`. -/
@[ext]
theorem Cotangent.hom_ext {E : Algebra.Extension R S} {T M : Type*} [Semiring T] [AddCommMonoid M]
    [Module T E.Cotangent]
    [Module T M] {f g : E.Cotangent →ₗ[T] M} (H : ∀ x, f (Cotangent.mk x) = g (Cotangent.mk x)) :
    f = g :=
  LinearMap.ext fun z ↦ by
    obtain ⟨x, rfl⟩ := Cotangent.mk_surjective z
    exact H x

/-- The conormal module `I ⧸ I²` of an ideal equal to the kernel of an extension `E` is the conormal
module of `E`. The map is the identity on classes of elements of the ideal. -/
noncomputable def cotangentEquivOfEqKer : I.Cotangent ≃ₗ[E.Ring] E.Cotangent :=
  Ideal.Cotangent.equivOfEq I E.ker hI ≪≫ₗ E.cotangentEquivCotangentKer.symm

@[simp]
theorem cotangentEquivOfEqKer_toCotangent (x : I) :
    E.cotangentEquivOfEqKer hI (I.toCotangent x) = Cotangent.mk ⟨x, hI.le x.property⟩ :=
  congrArg E.cotangentEquivCotangentKer.symm (Ideal.Cotangent.equivOfEq_toCotangent I E.ker hI x)

@[simp]
theorem cotangentEquivOfEqKer_symm_mk (x : E.ker) :
    (E.cotangentEquivOfEqKer hI).symm (Cotangent.mk x) = I.toCotangent ⟨x, hI.ge x.property⟩ :=
  (LinearEquiv.symm_apply_eq _).2 (E.cotangentEquivOfEqKer_toCotangent hI ⟨x, _⟩).symm

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The conormal module `I ⧸ I²` of an ideal equal to the kernel of an extension `E` of `S` is the
conormal module of `E`, compatibly with the actions of `E.Ring ⧸ I` and `S`: the equivalence
`cotangentEquivOfEqKer` is semilinear along the isomorphism `E.Ring ⧸ I ≃+* S`. -/
noncomputable def cotangentEquivOfEqKerₛₗ :
    I.Cotangent ≃ₛₗ[(RingHom.quotientEquivOfEqKer E.algebraMap_surjective hI : E.Ring ⧸ I →+* S)]
      E.Cotangent where
  __ := (E.cotangentEquivOfEqKer hI).toAddEquiv
  map_smul' c x := by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [RingHom.coe_coe, RingHom.quotientEquivOfEqKer_mk, algebraMap_smul]
    exact map_smul (E.cotangentEquivOfEqKer hI) r x

@[simp]
theorem cotangentEquivOfEqKerₛₗ_apply (x : I.Cotangent) :
    E.cotangentEquivOfEqKerₛₗ hI x = E.cotangentEquivOfEqKer hI x := (rfl)

@[simp]
theorem cotangentEquivOfEqKerₛₗ_symm_apply (x : E.Cotangent) :
    (E.cotangentEquivOfEqKerₛₗ hI).symm x = (E.cotangentEquivOfEqKer hI).symm x := (rfl)

/-- The maps of naive cotangent complexes induced by a homomorphism of extensions over `S → S'`
commute with the differentials, after tensoring with an `S'`-module `N`. -/
theorem lTensor_cotangentComplex_map {R' S' : Type*} [CommRing R'] [CommRing S'] [Algebra R' S']
    [Algebra R R'] [Algebra S S'] [Algebra R S'] [IsScalarTower R R' S'] {P : Extension R S}
    {P' : Extension R' S'} (N : Type*) [AddCommMonoid N] [Module S N] [Module S' N]
    [IsScalarTower S S' N] (f : P.Hom P') (x : N ⊗[S] P.Cotangent) :
    P'.cotangentComplex.lTensor N
        (mapOfCompatibleSMul S' S S' N P'.Cotangent ((Cotangent.map f).lTensor N x)) =
      mapOfCompatibleSMul S' S S' N P'.CotangentSpace
        ((CotangentSpace.map f).lTensor N (P.cotangentComplex.lTensor N x)) := by
  induction x with
  | tmul n m => simp [CotangentSpace.map_cotangentComplex]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The transposes of the maps of naive cotangent complexes induced by a homomorphism of extensions
over `S → S'` commute with the transposes of the differentials. For `S = S'`, the restriction of
scalars is removed by `LinearMap.restrictScalars_self`. -/
theorem dualMap_map_comp_dualMap_cotangentComplex {R' S' : Type*} [CommRing R'] [CommRing S']
    [Algebra R' S'] [Algebra R R'] [Algebra S S'] [Algebra R S'] [IsScalarTower R R' S']
    {P : Extension R S} {P' : Extension R' S'} (f : P.Hom P') :
    (Cotangent.map f).dualMap ∘ₗ (P'.cotangentComplex.restrictScalars S).dualMap =
      P.cotangentComplex.dualMap ∘ₗ (CotangentSpace.map f).dualMap := by
  rw [LinearMap.dualMap_comp_dualMap, LinearMap.dualMap_comp_dualMap,
    CotangentSpace.map_comp_cotangentComplex]

/-- Let `P → E` be a homomorphism of extensions over `S → T` such that `T ⊗[E] Ω[E⁄P]` is finite
over `T`, for instance one whose map of rings is essentially of finite type. If `S ⊗[P] Ω[P⁄R]` is
finite over `S`, then `T ⊗[E] Ω[E⁄R]` is finite over `T`. -/
theorem Hom.finite_cotangentSpace {T : Type*} [CommRing T] [Algebra R T] [Algebra S T]
    {P : Extension R S} {E : Extension R T} [Module.Finite S P.CotangentSpace] (f : P.Hom E)
    (hf : letI := f.toRingHom.toAlgebra; Module.Finite T (T ⊗[E.Ring] Ω[E.Ring⁄P.Ring])) :
    Module.Finite T E.CotangentSpace := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R P.Ring E.Ring := .of_algHom f.toAlgHom
  let := ((algebraMap S T).comp (algebraMap P.Ring S)).toAlgebra
  have : IsScalarTower P.Ring S T := .of_algebraMap_eq' rfl
  have : IsScalarTower P.Ring E.Ring T :=
    .of_algebraMap_eq fun r ↦ (f.algebraMap_toRingHom r).symm
  have : Module.Finite T (T ⊗[E.Ring] (E.Ring ⊗[P.Ring] Ω[P.Ring⁄R])) :=
    .equiv (AlgebraTensorModule.cancelBaseChange P.Ring S T T Ω[P.Ring⁄R] ≪≫ₗ
      (AlgebraTensorModule.cancelBaseChange P.Ring E.Ring T T Ω[P.Ring⁄R]).symm)
  -- Tensor the exact sequence `E ⊗[P] Ω[P⁄R] → Ω[E⁄R] → Ω[E⁄P] → 0` with `T`. As functions, the
  -- maps of `AlgebraTensorModule` are those of `LinearMap.lTensor`.
  exact .of_exact
    (f := AlgebraTensorModule.lTensor T T (KaehlerDifferential.mapBaseChange R P.Ring E.Ring))
    (g := AlgebraTensorModule.lTensor T T (KaehlerDifferential.map R P.Ring E.Ring E.Ring))
    (lTensor_exact T (KaehlerDifferential.exact_mapBaseChange_map R P.Ring E.Ring)
      (KaehlerDifferential.map_surjective R P.Ring E.Ring))
    (LinearMap.lTensor_surjective T (KaehlerDifferential.map_surjective R P.Ring E.Ring))

end Algebra.Extension
