/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.Units
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.RingTheory.Extension.SquareZero.Units
public import TauCeti.RingTheory.Perfectoid.PadicTest.Thickening.Basic

/-!
# The units sequence of the thickening on `p`-adic tests

For a `p`-adic test `S` with generic ring `T = S[1/p]` and thickening
`B_S = W(S♭)[1/p] ⧸ (ker θ)²`, the square-zero extension `0 → T → B_S → T → 0`
(`TauCeti.PadicTest.thickeningSquareZero`) gives the sequence of groups
`0 → T → B_Sˣ → Tˣ → 0`, whose first map is `t ↦ 1 + ι t`. We prove that it is a short exact
sequence of functors on `p`-adic tests:

* `TauCeti.PadicTest.thickeningRingFunctor`: the functor `S ↦ B_S` to commutative rings, and
  `thickeningProjNatTrans`, the projection `B_S → T`.
* `TauCeti.PadicTest.oneAddThickeningιNatTrans`: the map `t ↦ 1 + ι t`, which at each test is
  `TauCeti.SquareZeroExtension.oneAddHom` for `thickeningSquareZero`.
* `TauCeti.PadicTest.thickeningUnitsShortComplex`: the short complex
  `T → Additive B_Sˣ → Additive Tˣ` of functors to abelian groups.
* `TauCeti.PadicTest.thickeningUnitsShortComplex_shortExact`: it is short exact.

This is the extension of COH 7.3 (a), with the map `t ↦ 1 + ι t` for main's inclusion
`ι = thickeningι hker hτ` in place of `t ↦ 1 - μ t`.

## References

* [ShortProof]: `src/Lib/Cohomology/PointClass/ProjectiveNonvanishing.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
  `New.Variety.thickeningOver.oneSubMu` and `New.Variety.thickeningOver.shortExact_oneSubMu`.
-/

public section

open CategoryTheory WittVector

universe u

namespace TauCeti.PadicTest

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]

/-- The functor `S ↦ B_S` from `p`-adic tests to commutative rings. -/
@[expose]
noncomputable def thickeningRingFunctor : PadicTest p R ⥤ CommRingCat.{u} where
  obj c := CommRingCat.of c.Thickening
  map f := CommRingCat.ofHom (thickeningMap f)
  map_id c := CommRingCat.hom_ext (thickeningMap_id c)
  map_comp f g := CommRingCat.hom_ext (thickeningMap_comp f g)

/-- On elements, `thickeningRingFunctor` acts by `thickeningMap`. -/
@[simp]
theorem thickeningRingFunctor_map_apply {c d : PadicTest p R} (f : c ⟶ d) (x : c.Thickening) :
    (thickeningRingFunctor.map f).hom x = thickeningMap f x :=
  rfl

variable [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]

/-- The projection `B_S → T = S[1/p]`, as a natural transformation of ring functors. -/
@[expose]
noncomputable def thickeningProjNatTrans :
    (thickeningRingFunctor : PadicTest p R ⥤ _) ⟶
      genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u} where
  app c := CommRingCat.ofHom c.thickeningProj
  naturality _ _ f := CommRingCat.hom_ext (thickeningProj_comp_thickeningMap f)

variable [Perfectoid.IsIntegralPerfectoid p R] {ξ τ : WittVector p (PreTilt R p)}
  (hker : RingHom.ker (fontaineTheta R p) = Ideal.span {ξ})
  (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))

/-- The value of `SquareZeroExtension.oneAddHom` for `thickeningSquareZero` is `1 + ι t`, for
`ι = thickeningι hker hτ`. -/
private theorem val_oneAddHom_thickeningSquareZero (c : PadicTest p R) (t : c.GenericRing) :
    (Additive.toMul ((c.thickeningSquareZero hker hτ).oneAddHom t)).val =
      (1 + c.thickeningι hker hτ t : c.Thickening) := by
  rw [SquareZeroExtension.oneAddHom_apply, toMul_ofMul, SquareZeroExtension.val_oneAdd,
    thickeningSquareZero_ι_apply]
  rfl

/-- The map `t ↦ 1 + ι t` from `T = S[1/p]` to the units of `B_S`, written additively, where
`ι = thickeningι hker hτ` is the inclusion of the square-zero extension
`0 → T → B_S → T → 0`. At each test it is `SquareZeroExtension.oneAddHom`. -/
@[expose]
noncomputable def oneAddThickeningιNatTrans :
    genericAddCommGrp p R ⟶ (thickeningRingFunctor : PadicTest p R ⥤ _) ⋙
      CommRingCat.additiveUnits where
  app c := AddCommGrpCat.ofHom (c.thickeningSquareZero hker hτ).oneAddHom
  naturality c d f := by
    ext t
    refine Additive.toMul.injective (Units.ext ?_)
    have h (x : c.GenericRing) :
        (1 + d.thickeningι hker hτ (genericRingMap (c := c) f x) : d.Thickening) =
          thickeningMap f (1 + c.thickeningι hker hτ x) := by
      rw [map_add, map_one, thickeningMap_thickeningι]
    exact (val_oneAddHom_thickeningSquareZero hker hτ d _).trans ((h t).trans
      (congrArg (thickeningMap f) (val_oneAddHom_thickeningSquareZero hker hτ c t).symm))

/-- The value of `oneAddThickeningιNatTrans` at a test `c` is `t ↦ 1 + ι t`. -/
theorem val_oneAddThickeningιNatTrans_app (c : PadicTest p R) (t : c.GenericRing) :
    (Additive.toMul (((oneAddThickeningιNatTrans hker hτ).app c).hom t)).val =
      (1 + c.thickeningι hker hτ t : c.Thickening) :=
  val_oneAddHom_thickeningSquareZero hker hτ c t

/-- On units, the projection of `thickeningSquareZero` is `thickeningProj`. -/
private theorem unitsMap_thickeningProj (c : PadicTest p R) (u : c.Thickeningˣ) :
    Units.map (c.thickeningProj : c.Thickening →* c.GenericRing) u =
      Units.map ((c.thickeningSquareZero hker hτ).π :
        (c.thickeningSquareZero hker hτ).Ring →* c.GenericRing) u :=
  Units.ext (c.thickeningSquareZero_π_apply hker hτ u.val).symm

/-- The short complex `0 → T → Additive B_Sˣ → Additive Tˣ → 0` of functors on `p`-adic tests,
with first map `t ↦ 1 + ι t` and second map induced by the projection `B_S → T`. -/
@[expose]
noncomputable def thickeningUnitsShortComplex :
    ShortComplex (PadicTest p R ⥤ AddCommGrpCat.{u}) where
  X₁ := genericAddCommGrp p R
  X₂ := (thickeningRingFunctor : PadicTest p R ⥤ _) ⋙ CommRingCat.additiveUnits
  X₃ := (genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) ⋙ CommRingCat.additiveUnits
  f := oneAddThickeningιNatTrans hker hτ
  g := Functor.whiskerRight (thickeningProjNatTrans (p := p) (R := R)) CommRingCat.additiveUnits
  zero := by
    ext c t
    exact (congrArg Additive.ofMul (unitsMap_thickeningProj hker hτ c _)).trans
      (DFunLike.congr_fun (c.thickeningSquareZero hker hτ).unitsMap_comp_oneAddHom t)

/-- **The units sequence of the thickening.** On `p`-adic tests,
`0 → T → Additive B_Sˣ → Additive Tˣ → 0` is short exact. -/
theorem thickeningUnitsShortComplex_shortExact :
    (thickeningUnitsShortComplex hker hτ).ShortExact := by
  refine ShortComplex.shortExact_of_forall_evaluation _ fun c ↦ ?_
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (S₁ := (c.thickeningSquareZero hker hτ).unitsShortComplex)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_)
    (c.thickeningSquareZero hker hτ).unitsShortComplex_shortExact
  · rfl
  · ext u
    exact congrArg Additive.ofMul (unitsMap_thickeningProj hker hτ c (Additive.toMul u))

end TauCeti.PadicTest
