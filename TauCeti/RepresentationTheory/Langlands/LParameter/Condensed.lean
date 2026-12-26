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
`TauCeti.relativelyDiscretePoints.sectionsEquiv` and `TauCeti.fgContinuousPointsMulEquiv`. The value
of a morphism on a section, as an element of this group, is
`TauCeti.relativelyDiscretePoints.sectionFamily`.

## Main definitions

* `TauCeti.CondensedCrossedCocycle ρ η A`: the condensed crossed cocycles, with the gauge action of
  `G(A)`.
* `TauCeti.CondensedCrossedCocycle.toCrossedCocycle`: the crossed cocycle on `Γ` that a condensed
  crossed cocycle gives by its values at points.
* `TauCeti.CondensedCrossedCocycle.map`: change of coefficients.
* `TauCeti.CondensedCrossedCocycle.comap`: restriction along a continuous homomorphism.
* `TauCeti.LParameter.condensedEquiv`: the condensed crossed cocycles are the L-parameters. The
  equivalence is natural in `A` (`TauCeti.LParameter.condensedEquiv_map`) and compatible with
  restriction (`TauCeti.LParameter.condensedEquiv_comap`) and gauge
  (`TauCeti.LParameter.condensedEquiv_smul`).

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

universe w u

open CategoryTheory Opposite WithConv
open TauCeti.relativelyDiscretePoints
open TauCeti.CommHopfAlgCat (pointsAction mapValue_pointsAction)

namespace TauCeti

variable {R : Type w} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  {H : _root_.CommHopfAlgCat.{u + 1} R} {Γ Δ Θ : Type u} [Group Γ] [TopologicalSpace Γ]
  [Group Δ] [TopologicalSpace Δ] [Group Θ] [TopologicalSpace Θ]
  {Q : Type*} [Group Q] [TopologicalSpace Q]
  {A B C : Type (u + 1)} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
  [CommRing C] [Algebra R C]

variable [DiscreteTopology Q] [ContinuousMul Γ] [ContinuousMul Δ] [ContinuousMul Θ]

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
    -- The space underlying `profiniteToCompHaus.obj S` is that of `S` by definition, but not
    -- syntactically, so `coe_sectionFamily_apply` and `ContinuousMap.const_apply` are used as
    -- terms.
    have hF (F : CondensedCrossedCocycle ρ η A) := (coe_sectionFamily_apply
      (S := profiniteToCompHaus.obj (.of PUnit)) F.hom (.const _ γ) PUnit.unit).trans
        (congrArg (familyOfHom F.hom) (ContinuousMap.const_apply γ PUnit.unit.{u + 1}))
    exact (hF F).symm.trans (hγ.trans (hF G))

namespace CondensedCrossedCocycle

/-- The crossed cocycle on `Γ` of a condensed crossed cocycle: its value at `γ` is the value of the
morphism of condensed sets at the point `γ`. -/
noncomputable def toCrossedCocycle (F : CondensedCrossedCocycle ρ η A) :
    CrossedCocycle ((pointsAction ρ A).comp (η : Γ →* Q)) :=
  ⟨familyOfHom F.hom, fun γ δ ↦ by
    simpa using congr(($(F.sectionFamily_mul (.of PUnit) (.const _ γ) (.const _ δ))).val
      PUnit.unit)⟩

@[simp]
theorem toCrossedCocycle_apply (F : CondensedCrossedCocycle ρ η A) (γ : Γ) :
    F.toCrossedCocycle γ = familyOfHom F.hom γ := (rfl)

/-- A condensed crossed cocycle is determined by its crossed cocycle on `Γ`. -/
theorem toCrossedCocycle_injective :
    Function.Injective (toCrossedCocycle (ρ := ρ) (η := η) (A := A)) :=
  fun _ _ h ↦ CondensedCrossedCocycle.ext (familyOfHom_injective (congrArg DFunLike.coe h))

/-- The condensed crossed cocycle of a crossed cocycle `c` on `Γ` whose composite with each
continuous map from a compact Hausdorff space to `Γ` is a condensed family. -/
noncomputable def ofCrossedCocycle (c : CrossedCocycle ((pointsAction ρ A).comp (η : Γ →* Q)))
    (hc : ∀ (S : CompHaus.{u}) (γ : C(S, Γ)), IsCondensedFamily fun s ↦ c (γ s)) :
    CondensedCrossedCocycle ρ η A where
  hom := homOfFamily hc
  sectionFamily_mul S γ δ := by
    ext s : 2
    simp [c.apply_mul]

@[simp]
theorem ofCrossedCocycle_hom (c : CrossedCocycle ((pointsAction ρ A).comp (η : Γ →* Q)))
    (hc : ∀ (S : CompHaus.{u}) (γ : C(S, Γ)), IsCondensedFamily fun s ↦ c (γ s)) :
    (ofCrossedCocycle c hc).hom = homOfFamily hc := (rfl)

@[simp]
theorem toCrossedCocycle_ofCrossedCocycle
    (c : CrossedCocycle ((pointsAction ρ A).comp (η : Γ →* Q)))
    (hc : ∀ (S : CompHaus.{u}) (γ : C(S, Γ)), IsCondensedFamily fun s ↦ c (γ s)) :
    (ofCrossedCocycle c hc).toCrossedCocycle = c := CrossedCocycle.ext fun γ ↦ by simp

/-- The unit condensed crossed cocycle, which has the value `1` on each section. -/
noncomputable instance : One (CondensedCrossedCocycle ρ η A) :=
  ⟨ofCrossedCocycle 1 fun _ _ ↦ by simpa using .const 1⟩

@[simp]
theorem toCrossedCocycle_one : (1 : CondensedCrossedCocycle ρ η A).toCrossedCocycle = 1 :=
  toCrossedCocycle_ofCrossedCocycle _ _

@[simp]
theorem familyOfHom_one_hom : familyOfHom (1 : CondensedCrossedCocycle ρ η A).hom = 1 := by
  ext γ : 1
  rw [← toCrossedCocycle_apply, toCrossedCocycle_one, CrossedCocycle.one_apply, Pi.one_apply]

/-! ### Change of coefficients -/

/-- Change of coefficients of a condensed crossed cocycle along an algebra homomorphism `f`: the
composition with the morphism of condensed groups of points given by `f`. -/
noncomputable def map (f : A →ₐ[R] B) (F : CondensedCrossedCocycle ρ η A) :
    CondensedCrossedCocycle ρ η B where
  hom := F.hom ≫ ((condensedPoints R).obj (op (.of R H))).map
    ((relativelyDiscrete R).map (CommAlgCat.ofHom f))
  sectionFamily_mul S γ δ := by
    ext s : 2
    have h := (F.toCrossedCocycle.map (α' := (pointsAction ρ B).comp (η : Γ →* Q))
      (AlgHom.mapValue f) fun γ x ↦ mapValue_pointsAction ρ f (η γ) x).apply_mul (γ s) (δ s)
    simpa using h

@[simp]
theorem map_hom (f : A →ₐ[R] B) (F : CondensedCrossedCocycle ρ η A) :
    (F.map f).hom = F.hom ≫ ((condensedPoints R).obj (op (.of R H))).map
      ((relativelyDiscrete R).map (CommAlgCat.ofHom f)) := (rfl)

/-- The crossed cocycle on `Γ` of `F.map f` is the change of coefficients of that of `F`. -/
@[simp]
theorem toCrossedCocycle_map (f : A →ₐ[R] B) (F : CondensedCrossedCocycle ρ η A) :
    (F.map f).toCrossedCocycle = F.toCrossedCocycle.map (AlgHom.mapValue f)
      fun γ x ↦ mapValue_pointsAction ρ f (η γ) x := CrossedCocycle.ext fun γ ↦ by simp

@[simp]
theorem map_id (F : CondensedCrossedCocycle ρ η A) : F.map (.id R A) = F :=
  toCrossedCocycle_injective <| CrossedCocycle.ext fun γ ↦ by simp

@[simp]
theorem map_map (f : A →ₐ[R] B) (g : B →ₐ[R] C) (F : CondensedCrossedCocycle ρ η A) :
    (F.map f).map g = F.map (g.comp f) :=
  toCrossedCocycle_injective <| CrossedCocycle.ext fun γ ↦ by simp [AlgHom.comp_assoc]

@[simp]
theorem map_one (f : A →ₐ[R] B) : (1 : CondensedCrossedCocycle ρ η A).map f = 1 :=
  toCrossedCocycle_injective <| CrossedCocycle.ext fun γ ↦ by simp

/-! ### Restriction -/

/-- Restriction of a condensed crossed cocycle along a continuous homomorphism `f`: the composition
with the morphism of condensed sets given by `f`. -/
noncomputable def comap (F : CondensedCrossedCocycle ρ η A) (f : Δ →ₜ* Γ) :
    CondensedCrossedCocycle ρ (η.comp f) A where
  hom := f.toContinuousMap.toCondensedSetMap ≫ F.hom
  sectionFamily_mul S γ δ := by
    ext s : 2
    simpa using F.toCrossedCocycle.apply_mul (f (γ s)) (f (δ s))

@[simp]
theorem comap_hom (F : CondensedCrossedCocycle ρ η A) (f : Δ →ₜ* Γ) :
    (F.comap f).hom = f.toContinuousMap.toCondensedSetMap ≫ F.hom := (rfl)

@[simp]
theorem comap_id (F : CondensedCrossedCocycle ρ η A) : F.comap (.id Γ) = F :=
  CondensedCrossedCocycle.ext <| familyOfHom_injective <| funext fun δ ↦ by simp

@[simp]
theorem comap_comap (F : CondensedCrossedCocycle ρ η A) (f : Δ →ₜ* Γ) (g : Θ →ₜ* Δ) :
    (F.comap f).comap g = F.comap (f.comp g) :=
  CondensedCrossedCocycle.ext <| familyOfHom_injective <| funext fun δ ↦ by simp

@[simp]
theorem one_comap (f : Δ →ₜ* Γ) : (1 : CondensedCrossedCocycle ρ η A).comap f = 1 :=
  CondensedCrossedCocycle.ext <| familyOfHom_injective <| funext fun δ ↦ by simp

/-- Restriction commutes with change of coefficients. -/
@[simp]
theorem comap_map (f : Δ →ₜ* Γ) (g : A →ₐ[R] B) (F : CondensedCrossedCocycle ρ η A) :
    (F.map g).comap f = (F.comap f).map g :=
  CondensedCrossedCocycle.ext <| familyOfHom_injective <| funext fun δ ↦ by simp

/-! ### Gauge -/

/-- Gauge of a condensed crossed cocycle `F` by a point `g` of the group: on sections `γ` of `Γ` it
is `g * F γ * (η γ • g)⁻¹`, where `g` is regarded as a constant section. -/
noncomputable instance : SMul (WithConv (H →ₐ[R] A)) (CondensedCrossedCocycle ρ η A) where
  smul g F := ofCrossedCocycle (g • F.toCrossedCocycle) fun S γ ↦ by
    have hη : IsLocallyConstant fun s ↦ η (γ s) :=
      (IsLocallyConstant.iff_continuous _).2 (by fun_prop)
    simpa using ((IsCondensedFamily.const g).mul (isCondensedFamily_familyOfHom_comp F.hom γ)).mul
      ((IsCondensedFamily.const g).pointsAction ρ hη).inv

@[simp]
theorem toCrossedCocycle_smul (g : WithConv (H →ₐ[R] A)) (F : CondensedCrossedCocycle ρ η A) :
    (g • F).toCrossedCocycle = g • F.toCrossedCocycle :=
  toCrossedCocycle_ofCrossedCocycle _ _

/-- Gauge by a point `g` sends the family of points `x` of a condensed crossed cocycle to
`γ ↦ g * x γ * (η γ • g)⁻¹`. -/
@[simp]
theorem familyOfHom_smul_hom (g : WithConv (H →ₐ[R] A)) (F : CondensedCrossedCocycle ρ η A)
    (γ : Γ) : familyOfHom (g • F).hom γ =
      g * familyOfHom F.hom γ * (pointsAction ρ A (η γ) g)⁻¹ := by
  rw [← toCrossedCocycle_apply, toCrossedCocycle_smul, CrossedCocycle.smul_apply,
    toCrossedCocycle_apply, MonoidHom.comp_apply, MonoidHom.coe_ofClass]

/-- The gauge action of `G(A)` on the condensed crossed cocycles. -/
noncomputable instance : MulAction (WithConv (H →ₐ[R] A)) (CondensedCrossedCocycle ρ η A) :=
  toCrossedCocycle_injective.mulAction _ toCrossedCocycle_smul

/-- Change of coefficients commutes with gauge. -/
@[simp]
theorem map_smul (f : A →ₐ[R] B) (g : WithConv (H →ₐ[R] A)) (F : CondensedCrossedCocycle ρ η A) :
    (g • F).map f = AlgHom.mapValue f g • F.map f :=
  toCrossedCocycle_injective <| by
    rw [toCrossedCocycle_map, toCrossedCocycle_smul, toCrossedCocycle_smul, toCrossedCocycle_map,
      CrossedCocycle.map_smul]

/-- Restriction commutes with gauge. -/
@[simp]
theorem comap_smul (f : Δ →ₜ* Γ) (g : WithConv (H →ₐ[R] A)) (F : CondensedCrossedCocycle ρ η A) :
    (g • F).comap f = g • F.comap f :=
  CondensedCrossedCocycle.ext <| familyOfHom_injective <| funext fun δ ↦ by simp

end CondensedCrossedCocycle

namespace LParameter

variable [T2Space Γ]

/-- **L-parameters are condensed crossed cocycles.** The condensed crossed cocycle of an L-parameter
`φ` sends a section `γ : S → Γ` to the condensed family `φ ∘ γ`. -/
noncomputable def condensedEquiv : LParameter ρ η A ≃ CondensedCrossedCocycle ρ η A where
  toFun φ := .ofCrossedCocycle φ.toCrossedCocycle fun _ γ ↦ φ.isCondensedFamily.comp γ.continuous
  invFun F := ⟨F.toCrossedCocycle, isCondensedFamily_familyOfHom F.hom⟩
  left_inv φ := toCrossedCocycle_injective (by simp)
  right_inv F := CondensedCrossedCocycle.toCrossedCocycle_injective (by simp)

/-- The family of points of the condensed crossed cocycle of an L-parameter `φ` is `φ`. -/
@[simp]
theorem familyOfHom_condensedEquiv (φ : LParameter ρ η A) :
    familyOfHom (condensedEquiv φ).hom = φ := by
  ext γ : 1
  simp [condensedEquiv]

@[simp]
theorem condensedEquiv_symm_apply (F : CondensedCrossedCocycle ρ η A) (γ : Γ) :
    condensedEquiv.symm F γ = familyOfHom F.hom γ := (rfl)

@[simp]
theorem condensedEquiv_one : condensedEquiv (1 : LParameter ρ η A) = 1 :=
  CondensedCrossedCocycle.ext <| familyOfHom_injective <| funext fun γ ↦ by simp

/-- The equivalence of L-parameters with condensed crossed cocycles is natural in the algebra. -/
@[simp]
theorem condensedEquiv_map (f : A →ₐ[R] B) (φ : LParameter ρ η A) :
    condensedEquiv (φ.map f) = (condensedEquiv φ).map f :=
  CondensedCrossedCocycle.toCrossedCocycle_injective <| CrossedCocycle.ext fun γ ↦ by simp

/-- The equivalence of L-parameters with condensed crossed cocycles is compatible with
restriction. -/
@[simp]
theorem condensedEquiv_comap [T2Space Δ] (f : Δ →ₜ* Γ) (φ : LParameter ρ η A) :
    condensedEquiv (φ.comap f) = (condensedEquiv φ).comap f :=
  CondensedCrossedCocycle.ext <| familyOfHom_injective <| funext fun δ ↦ by simp

/-- The equivalence of L-parameters with condensed crossed cocycles is compatible with gauge. -/
@[simp]
theorem condensedEquiv_smul (g : WithConv (H →ₐ[R] A)) (φ : LParameter ρ η A) :
    condensedEquiv (g • φ) = g • condensedEquiv φ :=
  CondensedCrossedCocycle.toCrossedCocycle_injective <| CrossedCocycle.ext fun γ ↦ by simp

end LParameter

end TauCeti
