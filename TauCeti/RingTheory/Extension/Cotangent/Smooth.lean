/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.Extension.Smooth
import Mathlib.RingTheory.Finiteness.Prod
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
(`Algebra.Extension.H1Cotangent.map_equivH1CotangentOfFormallySmooth_symm`), and so is the
comparison of two formally smooth extensions
(`Algebra.Extension.H1Cotangent.equivOfFormallySmooth_map`).

For two formally smooth extensions `P → S` and `Q → S`, the conormal module of `Q` is a direct
summand of the sum of the conormal module of `P` and `S ⊗[Q] Ω[Q⁄R]`
(`Algebra.Extension.Cotangent.exists_comp_eq_id_of_formallySmooth`). So projectivity of the conormal
module passes from `P` to `Q`, and so does finiteness if `S ⊗[Q] Ω[Q⁄R]` is finite.

A homomorphism of extensions `P → E` over `S → T` whose map of rings is formally smooth makes
`T ⊗[S] (S ⊗[P] Ω[P⁄R])` a direct summand of `T ⊗[E] Ω[E⁄R]`
(`Algebra.Extension.CotangentSpace.exists_retraction_liftBaseChange`).

## References

* The Stacks Project, Tags 00TH and 031I (cotangent sequence and formal smoothness).
-/

public section

open TensorProduct KaehlerDifferential

namespace Algebra.Extension

universe w w' w''

attribute [local instance] SMulCommClass.of_commMonoid

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The cotangent module of an extension of formally smooth algebras is projective: it is a
direct summand of `S ⊗[P] Ω[P⁄R]` via the cotangent complex. -/
theorem projective_cotangent_of_formallySmooth (P : Extension R S)
    [FormallySmooth R P.Ring] [FormallySmooth R S] : Module.Projective S P.Cotangent :=
  have ⟨l, hl⟩ := P.formallySmooth_iff_split_injection.mp ‹_›
  .of_split P.cotangentComplex l hl

/-- For formally smooth presentations `P` and `Q` of `S`, the conormal module of `Q` is a direct
summand of the sum of the conormal module of `P` and `S ⊗[Q] Ω[Q⁄R]`. -/
theorem Cotangent.exists_comp_eq_id_of_formallySmooth (P : Extension.{w} R S)
    (Q : Extension.{w'} R S) [FormallySmooth R P.Ring] [FormallySmooth R Q.Ring] :
    ∃ (i : Q.Cotangent →ₗ[S] P.Cotangent × Q.CotangentSpace)
      (r : P.Cotangent × Q.CotangentSpace →ₗ[S] Q.Cotangent), r ∘ₗ i = LinearMap.id := by
  let a := LinearEquiv.ofBijective _ (Cotangent.map_toInfinitesimal_bijective P)
  let b := LinearEquiv.ofBijective _ (Cotangent.map_toInfinitesimal_bijective Q)
  let c := LinearEquiv.ofBijective _ (CotangentSpace.map_toInfinitesimal_bijective Q)
  let f := P.homInfinitesimal Q
  let g := Q.homInfinitesimal P
  let h := (Hom.id Q.infinitesimal).sub (f.comp g)
  refine ⟨(a.symm.toLinearMap ∘ₗ Cotangent.map g ∘ₗ b.toLinearMap).prod Q.cotangentComplex,
    (b.symm.toLinearMap ∘ₗ Cotangent.map f ∘ₗ a.toLinearMap).coprod
      (b.symm.toLinearMap ∘ₗ h ∘ₗ c.toLinearMap), LinearMap.ext fun x ↦ b.injective ?_⟩
  have hx : c (Q.cotangentComplex x) = Q.infinitesimal.cotangentComplex (b x) := by
    simpa only [b, c, LinearEquiv.ofBijective_apply] using
      CotangentSpace.map_cotangentComplex Q.toInfinitesimal x
  have hh := LinearMap.congr_fun (Cotangent.map_sub_map (.id Q.infinitesimal) (f.comp g)) (b x)
  simp only [Cotangent.map_id, Cotangent.map_comp, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply] at hh
  -- The composite of the comparison maps `Q → P → Q` is homotopic to the identity.
  simp [hx, h, ← hh]

/-- Finiteness of the conormal module passes from a formally smooth presentation `P` to a formally
smooth presentation `Q` for which `S ⊗[Q] Ω[Q⁄R]` is finite. -/
theorem finite_cotangent_of_finite (P : Extension.{w} R S) (Q : Extension.{w'} R S)
    [FormallySmooth R P.Ring] [FormallySmooth R Q.Ring] [Module.Finite S P.Cotangent]
    [Module.Finite S Q.CotangentSpace] : Module.Finite S Q.Cotangent :=
  have ⟨_, r, h⟩ := Cotangent.exists_comp_eq_id_of_formallySmooth P Q
  .of_surjective r (LinearMap.surjective_of_comp_eq_id _ _ h)

/-- Projectivity of the conormal module passes from one formally smooth presentation to another. -/
theorem projective_cotangent_of_projective (P : Extension.{w} R S) (Q : Extension.{w'} R S)
    [FormallySmooth R P.Ring] [FormallySmooth R Q.Ring] [Module.Projective S P.Cotangent] :
    Module.Projective S Q.Cotangent :=
  have ⟨i, r, h⟩ := Cotangent.exists_comp_eq_id_of_formallySmooth P Q
  .of_split i r h

/-- The isomorphism `Algebra.Extension.H1Cotangent.equivOfFormallySmooth` is compatible with the
maps induced by homomorphisms from a third presentation, which may present an algebra over which `S`
is an algebra. -/
theorem H1Cotangent.equivOfFormallySmooth_map {R₀ S₀ : Type*} [CommRing R₀] [CommRing S₀]
    [Algebra R₀ S₀] [Algebra R₀ R] [Algebra R₀ S] [Algebra S₀ S] [IsScalarTower R₀ R S]
    {P : Extension.{w''} R₀ S₀} {P₁ : Extension.{w} R S} {P₂ : Extension.{w'} R S}
    [FormallySmooth R P₁.Ring] [FormallySmooth R P₂.Ring] (f : P.Hom P₁) (g : P.Hom P₂)
    (x : P.H1Cotangent) :
    H1Cotangent.equivOfFormallySmooth P₁ P₂ (H1Cotangent.map f x) = H1Cotangent.map g x := by
  have := f.isScalarTower
  -- By definition, the function underlying `H1Cotangent.equiv f₁ f₂` is `H1Cotangent.map f₁`.
  have h (z) : H1Cotangent.equiv (P₁.homInfinitesimal P₂) (P₂.homInfinitesimal P₁) z =
      H1Cotangent.map (P₁.homInfinitesimal P₂) z := rfl
  rw [H1Cotangent.equivOfFormallySmooth, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, LinearEquiv.ofBijective_apply, h,
    ← H1Cotangent.map_comp_apply, ← H1Cotangent.map_comp_apply, ← H1Cotangent.map_comp_apply,
    H1Cotangent.map_eq]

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
  have : IsScalarTower R P.Ring E.Ring := .of_algHom f.toAlgHom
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
