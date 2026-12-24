/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Condensed.AffinePoints.RelativelyDiscrete
public import TauCeti.RepresentationTheory.Langlands.LParameter.Basic

/-!
# L-parameters as condensed crossed cocycles

Let `R` be a topological ring, let a discrete group `Q` act on an affine group `G` over `R` with
coordinate ring `H`, by `ρ : Q →* Aut H`, and let `η : Γ → Q` be a continuous homomorphism from a
Hausdorff topological group. Fargues and Scholze define an L-parameter with values in an
`R`-algebra `A` as a condensed crossed cocycle: a morphism of condensed sets from `Γ` to the
condensed group of points of `G` in the relatively discrete condensed algebra of `A`, which
satisfies the crossed cocycle identity on the sections over each compact Hausdorff space. This file
defines these and shows that they are the L-parameters of `TauCeti.LParameter`, which are functions
on `Γ`.

The sections over `S` of the condensed group of points are identified with the group
`TauCeti.condensedFamilies` of condensed families of points indexed by `S`. For this group see
`TauCeti.relativelyDiscretePoints.sectionsEquiv` and `TauCeti.fgContinuousPointsMulEquiv`.

## Main definitions

* `TauCeti.CondensedCrossedCocycle ρ η A`: the condensed crossed cocycles.
* `TauCeti.LParameter.condensedEquiv`: they are the L-parameters. The equivalence is natural in `A`
  (`TauCeti.LParameter.condensedEquiv_map_hom`) and compatible with gauge
  (`TauCeti.LParameter.sectionFamily_condensedEquiv_smul`).

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

universe w u

open CategoryTheory Opposite WithConv
open TauCeti.relativelyDiscretePoints
open TauCeti.CommHopfAlgCat (pointsAction)

namespace TauCeti

variable {R : Type w} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {H : _root_.CommHopfAlgCat.{u + 1} R} {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  {Q : Type*} [Group Q] [TopologicalSpace Q]
  {A B : Type (u + 1)} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- The value of a morphism from the condensed set of `Γ` to the condensed group of points at a
continuous map `γ : S → Γ`, as an element of the group of condensed families indexed by `S`. -/
noncomputable def sectionFamily
    (F : (TopCat.of (ULift.{u + 1} Γ)).toCondensedSet ⟶ relativelyDiscretePoints R H A)
    {S : CompHaus.{u}} (γ : C(S, Γ)) : condensedFamilies R H A S :=
  let x := sectionsEquiv R H A S (F.hom.app _ (toCondensedSetSection γ))
  ⟨x.val, mem_condensedFamilies.2 x.property⟩

omit [Group Γ] in
@[simp]
theorem coe_sectionFamily_apply
    (F : (TopCat.of (ULift.{u + 1} Γ)).toCondensedSet ⟶ relativelyDiscretePoints R H A)
    {S : CompHaus.{u}} (γ : C(S, Γ)) (s : S) :
    (sectionFamily F γ).val s = familyOfHom F (γ s) :=
  sectionsEquiv_app F γ s

variable [DiscreteTopology Q] [ContinuousMul Γ]

variable (ρ : Q →* Aut H) (η : Γ →ₜ* Q)

/-- A **condensed crossed cocycle**: a morphism from the condensed set of `Γ` to the condensed group
of points of `G` in the relatively discrete condensed algebra of `A` that satisfies the crossed
cocycle identity `F (γ * δ) = F γ * (η γ • F δ)` on the sections `γ`, `δ` of `Γ` over each compact
Hausdorff space `S`. This is the definition of an L-parameter by Fargues and Scholze. -/
@[ext]
structure CondensedCrossedCocycle (A : Type (u + 1)) [CommRing A] [Algebra R A] where
  /-- The underlying morphism of condensed sets. -/
  hom : (TopCat.of (ULift.{u + 1} Γ)).toCondensedSet ⟶ relativelyDiscretePoints R H A
  /-- The crossed cocycle identity on sections. -/
  sectionFamily_mul (S : CompHaus.{u}) (γ δ : C(S, Γ)) : sectionFamily hom (γ * δ) =
    sectionFamily hom γ *
      condensedFamiliesAction A S ρ (η.toContinuousMap.comp γ) (sectionFamily hom δ)

variable {ρ η}

/-- **Extensionality on test objects.** Two condensed crossed cocycles are equal if they agree on
every section of `Γ` over every profinite set. -/
theorem CondensedCrossedCocycle.ext_sectionFamily {F G : CondensedCrossedCocycle ρ η A}
    (h : ∀ (S : Profinite.{u}) (γ : C(S, Γ)),
      sectionFamily (S := profiniteToCompHaus.obj S) F.hom γ =
        sectionFamily (S := profiniteToCompHaus.obj S) G.hom γ) : F = G :=
  CondensedCrossedCocycle.ext <| familyOfHom_injective <| funext fun γ ↦ by
    have hγ := congr(($(h (.of PUnit) (.const _ γ))).val PUnit.unit)
    have (F : CondensedCrossedCocycle ρ η A) := coe_sectionFamily_apply
      (S := profiniteToCompHaus.obj (.of PUnit)) F.hom (.const _ γ) PUnit.unit
    exact (this F).symm.trans (hγ.trans (this G))

namespace LParameter

variable [T2Space Γ]

/-- **L-parameters are condensed crossed cocycles.** The condensed crossed cocycle of an L-parameter
`φ` sends a section `γ : S → Γ` to the condensed family `φ ∘ γ`. -/
noncomputable def condensedEquiv : LParameter ρ η A ≃ CondensedCrossedCocycle ρ η A where
  toFun φ :=
    { hom := homOfFamily φ.isCondensedFamily
      sectionFamily_mul S γ δ := by
        ext s : 2
        simp [φ.apply_mul] }
  invFun F :=
    { toCrossedCocycle := ⟨familyOfHom F.hom, fun γ δ ↦ by
        have h := congr(($(F.sectionFamily_mul (.of PUnit) (.const _ γ) (.const _ δ))).val
          PUnit.unit)
        simpa using h⟩
      isCondensedFamily' := isCondensedFamily_familyOfHom F.hom }
  left_inv φ := ext fun γ ↦ by simp
  right_inv F := CondensedCrossedCocycle.ext (familyOfHom_injective <|
    (familyOfHom_homOfFamily _).trans <| funext fun γ ↦ by simp)

/-- The family of points of the condensed crossed cocycle of an L-parameter `φ` is `φ`. -/
@[simp]
theorem familyOfHom_condensedEquiv (φ : LParameter ρ η A) :
    familyOfHom (condensedEquiv φ).hom = φ :=
  familyOfHom_homOfFamily φ.isCondensedFamily

@[simp]
theorem condensedEquiv_symm_apply (F : CondensedCrossedCocycle ρ η A) (γ : Γ) :
    condensedEquiv.symm F γ = familyOfHom F.hom γ := (rfl)

/-- The equivalence of L-parameters with condensed crossed cocycles is natural in the algebra. -/
theorem condensedEquiv_map_hom (f : A →ₐ[R] B) (φ : LParameter ρ η A) :
    (condensedEquiv (φ.map f)).hom = (condensedEquiv φ).hom ≫
      ((condensedPoints R).obj (op (.of R H))).map
        ((relativelyDiscrete R).map (CommAlgCat.ofHom f)) :=
  familyOfHom_injective <| funext fun γ ↦ by
    simp [familyOfHom_comp_map]

/-- Gauge of an L-parameter by a point `g` is gauge of the condensed crossed cocycle by the constant
sections with value `g`. -/
theorem sectionFamily_condensedEquiv_smul (g : WithConv (H →ₐ[R] A)) (φ : LParameter ρ η A)
    {S : CompHaus.{u}} (γ : C(S, Γ)) :
    let g' : condensedFamilies R H A S := ⟨fun _ ↦ g, mem_condensedFamilies.2 (.const g)⟩
    sectionFamily (condensedEquiv (g • φ)).hom γ =
      g' * sectionFamily (condensedEquiv φ).hom γ *
        (condensedFamiliesAction A S ρ (η.toContinuousMap.comp γ) g')⁻¹ := by
  ext s : 2
  simp

end LParameter

end TauCeti
