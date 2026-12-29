/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.Extension.Smooth
import TauCeti.RingTheory.Extension.Basic
import TauCeti.RingTheory.Kaehler.BaseChange

/-!
# Cotangent modules of formally smooth extensions

For an extension `P → S` of `R`-algebras with `P` and `S` formally smooth over `R`, the
cotangent module `I / I²` of its kernel is projective over `S`
(`Algebra.Extension.projective_cotangent_of_formallySmooth`): Mathlib's splitting criterion
for formal smoothness exhibits it as a direct summand of the projective module
`S ⊗[P] Ω[P⁄R]`.

If only `P` is formally smooth over `R`, Mathlib's
`Algebra.Extension.equivH1CotangentOfFormallySmooth` identifies the first homology of the naive
cotangent complex of `P → S` with `Algebra.H1Cotangent R S`. These identifications
are compatible with homomorphisms of extensions
(`Algebra.Extension.H1Cotangent.map_equivH1CotangentOfFormallySmooth_symm`).

A homomorphism of extensions `P → E` over `S → T` whose map of rings is formally smooth makes
`T ⊗[S] (S ⊗[P] Ω[P⁄R])` a direct summand of `T ⊗[E] Ω[E⁄R]`
(`Algebra.Extension.CotangentSpace.exists_retraction_liftBaseChange`).

## References

* The Stacks Project, Tags 00TH and 031I (cotangent sequence and formal smoothness).
-/

public section

open TensorProduct KaehlerDifferential

namespace Algebra.Extension

universe w w'

attribute [local instance] SMulCommClass.of_commMonoid

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The cotangent module of an extension of formally smooth algebras is projective: it is a
direct summand of `S ⊗[P] Ω[P⁄R]` via the cotangent complex. -/
theorem projective_cotangent_of_formallySmooth (P : Extension R S)
    [FormallySmooth R P.Ring] [FormallySmooth R S] : Module.Projective S P.Cotangent :=
  have ⟨l, hl⟩ := P.formallySmooth_iff_split_injection.mp ‹_›
  .of_split P.cotangentComplex l hl

/-- The inverse of `equivH1CotangentOfFormallySmooth` is induced by any homomorphism from the
standard presentation of `S` by a polynomial algebra. -/
theorem equivH1CotangentOfFormallySmooth_symm_apply (P : Extension R S) [FormallySmooth R P.Ring]
    (f : (Generators.self R S).toExtension.Hom P) (x : Algebra.H1Cotangent R S) :
    P.equivH1CotangentOfFormallySmooth.symm x = H1Cotangent.map f x := by
  rw [equivH1CotangentOfFormallySmooth, H1Cotangent.equivOfFormallySmooth_symm,
    H1Cotangent.equivOfFormallySmooth_apply f]

/-- The identifications of `Algebra.H1Cotangent R S` with the first homology of the naive cotangent
complexes of formally smooth extensions are compatible with homomorphisms of extensions. -/
@[simp]
theorem H1Cotangent.map_equivH1CotangentOfFormallySmooth_symm {P P' : Extension R S}
    [FormallySmooth R P.Ring] [FormallySmooth R P'.Ring] (f : P.Hom P')
    (x : Algebra.H1Cotangent R S) :
    H1Cotangent.map f (P.equivH1CotangentOfFormallySmooth.symm x) =
      P'.equivH1CotangentOfFormallySmooth.symm x := by
  rw [P.equivH1CotangentOfFormallySmooth_symm_apply P.defaultHom,
    P'.equivH1CotangentOfFormallySmooth_symm_apply (f.comp P.defaultHom),
    H1Cotangent.map_comp_apply]

/-- Let `f` be a homomorphism of presentations over `S → T` whose map of rings is formally smooth.
Then `T ⊗[S] (S ⊗[P] Ω[P⁄R])` is a direct summand of `T ⊗[E] Ω[E⁄R]`. -/
theorem CotangentSpace.exists_retraction_liftBaseChange {T : Type*} [CommRing T] [Algebra R T]
    [Algebra S T] {P : Extension.{w} R S} {E : Extension.{w'} R T} (f : P.Hom E)
    (hf : f.toRingHom.FormallySmooth) :
    ∃ ρ : E.CotangentSpace →ₗ[T] T ⊗[S] P.CotangentSpace,
      ρ ∘ₗ (CotangentSpace.map f).liftBaseChange T = LinearMap.id := by
  have := f.isScalarTower
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R P.Ring E.Ring :=
    .of_algebraMap_eq fun r ↦ (f.toRingHom_algebraMap r).symm
  let := ((algebraMap S T).comp (algebraMap P.Ring S)).toAlgebra
  have : IsScalarTower P.Ring S T := .of_algebraMap_eq' rfl
  have : IsScalarTower P.Ring E.Ring T :=
    .of_algebraMap_eq fun r ↦ (f.algebraMap_toRingHom r).symm
  have : FormallySmooth P.Ring E.Ring := hf
  obtain ⟨ρ, hρ⟩ := exists_retraction_mapBaseChange R P.Ring E.Ring
  refine ⟨((TensorProduct.mk S T P.CotangentSpace 1).restrictScalars P.Ring ∘ₗ
    TensorProduct.mk P.Ring S Ω[P.Ring⁄R] 1).liftBaseChange E.Ring ∘ₗ ρ |>.liftBaseChange T, ?_⟩
  ext a
  have ha : ρ (D R E.Ring (f.toRingHom a)) = 1 ⊗ₜ D R P.Ring a := by
    simpa [RingHom.algebraMap_toAlgebra] using LinearMap.congr_fun hρ (1 ⊗ₜ D R P.Ring a)
  simp [ha]

end Algebra.Extension
