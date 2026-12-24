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

* `TauCeti.PadicTest.oneAddThickeningιNatTrans`: the map `t ↦ 1 + ι t`, which at each test is
  `TauCeti.SquareZeroExtension.oneAddHom` for `thickeningSquareZero`.
* `TauCeti.PadicTest.thickeningUnitsShortComplex`: the short complex
  `T → Additive B_Sˣ → Additive Tˣ` of functors to abelian groups.
* `TauCeti.PadicTest.thickeningUnitsShortComplex_shortExact`: it is short exact.

Here `ι = thickeningι hker hτ` sends `θ[1/p](x)` to the class of `ξτx`, where `ξ` generates the
kernel of `θ_R` and `θ_R(τ)` is a unit in `R[1/p]`.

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
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Perfectoid.IsIntegralPerfectoid p R] {ξ τ : WittVector p (PreTilt R p)}
  (hker : RingHom.ker (fontaineTheta R p) = Ideal.span {ξ})
  (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))

/-- The value of `SquareZeroExtension.oneAddHom` for `thickeningSquareZero` is `1 + ι t`, for
`ι = thickeningι hker hτ`. -/
private theorem val_oneAddHom_thickeningSquareZero (c : PadicTest p R) (t : c.GenericRing) :
    (Additive.toMul ((c.thickeningSquareZero hker hτ).oneAddHom t)).val =
      (1 + c.thickeningι hker hτ t : c.Thickening) := by
  rw [SquareZeroExtension.oneAddHom_apply, toMul_ofMul, SquareZeroExtension.val_oneAdd,
    thickeningSquareZero_ι_apply]
  -- The underlying ring of `thickeningSquareZero` is `c.Thickening` by definition, so the two
  -- sides have the same `1` and the same `+`.
  rfl

/-- The map `t ↦ 1 + ι t` from `T = S[1/p]` to the units of `B_S`, written additively, where
`ι = thickeningι hker hτ` is the inclusion of the square-zero extension
`0 → T → B_S → T → 0`. At each test it is `SquareZeroExtension.oneAddHom`. -/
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
    -- By definition, the composites send `t` to the units `1 + ι (genericRingMap f t)` and
    -- `Units.map (thickeningMap f) (1 + ι t)`, both formed in the ring of `thickeningSquareZero`.
    exact (val_oneAddHom_thickeningSquareZero hker hτ d _).trans ((h t).trans
      (congrArg (thickeningMap f) (val_oneAddHom_thickeningSquareZero hker hτ c t).symm))

/-- The component of `oneAddThickeningιNatTrans` at a test is `SquareZeroExtension.oneAddHom` for
`thickeningSquareZero`. -/
@[simp]
theorem oneAddThickeningιNatTrans_app (c : PadicTest p R) :
    (oneAddThickeningιNatTrans hker hτ).app c =
      AddCommGrpCat.ofHom (c.thickeningSquareZero hker hτ).oneAddHom :=
  (rfl)

/-- The value of `oneAddThickeningιNatTrans` at a test `c` is `t ↦ 1 + ι t`. Not `@[simp]`:
`oneAddThickeningιNatTrans_app` already rewrites its left-hand side. -/
theorem val_oneAddThickeningιNatTrans_app (c : PadicTest p R) (t : c.GenericRing) :
    (Additive.toMul (((oneAddThickeningιNatTrans hker hτ).app c).hom t)).val =
      (1 + c.thickeningι hker hτ t : c.Thickening) :=
  val_oneAddHom_thickeningSquareZero hker hτ c t

/-- On units, `thickeningProjNatTrans` acts by `thickeningProj`, which is the projection of
`thickeningSquareZero`. -/
private theorem additiveUnits_map_thickeningProjNatTrans_app (c : PadicTest p R) :
    CommRingCat.additiveUnits.map (thickeningProjNatTrans.app c) =
      AddCommGrpCat.ofHom (Units.map ((c.thickeningSquareZero hker hτ).π :
        (c.thickeningSquareZero hker hτ).Ring →* c.GenericRing)).toAdditive := by
  ext u
  refine Additive.toMul.injective (Units.ext ?_)
  rw [CommRingCat.additiveUnits_map_apply, thickeningProjNatTrans_app]
  -- Both sides are now values of ring maps at the unit `u`, since the underlying ring of
  -- `thickeningSquareZero` is `c.Thickening` by definition.
  exact (c.thickeningSquareZero_π_apply hker hτ (Additive.toMul u).val).symm

/-- The short complex `0 → T → Additive B_Sˣ → Additive Tˣ → 0` of functors on `p`-adic tests,
with first map `t ↦ 1 + ι t` and second map induced by the projection `B_S → T`. -/
@[expose, simps]
noncomputable def thickeningUnitsShortComplex :
    ShortComplex (PadicTest p R ⥤ AddCommGrpCat.{u}) where
  X₁ := genericAddCommGrp p R
  X₂ := (thickeningRingFunctor : PadicTest p R ⥤ _) ⋙ CommRingCat.additiveUnits
  X₃ := (genericFunctor ⋙ forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) ⋙ CommRingCat.additiveUnits
  f := oneAddThickeningιNatTrans hker hτ
  g := Functor.whiskerRight (thickeningProjNatTrans (p := p) (R := R)) CommRingCat.additiveUnits
  zero := by
    ext c : 2
    rw [NatTrans.comp_app, Functor.whiskerRight_app, oneAddThickeningιNatTrans_app,
      additiveUnits_map_thickeningProjNatTrans_app hker hτ]
    exact (c.thickeningSquareZero hker hτ).unitsShortComplex.zero

/-- The second map of `thickeningUnitsShortComplex` acts on the units of `B_S` by the projection
`B_S → T`. -/
theorem toMul_thickeningUnitsShortComplex_g_app (c : PadicTest p R) (u : c.Thickeningˣ) :
    Additive.toMul (((thickeningUnitsShortComplex hker hτ).g.app c).hom (Additive.ofMul u)) =
      Units.map (c.thickeningProj : c.Thickening →* c.GenericRing) u := by
  rw [thickeningUnitsShortComplex_g, Functor.whiskerRight_app, thickeningProjNatTrans_app]
  exact CommRingCat.additiveUnits_map_apply _ _

/-- **The units sequence of the thickening.** On `p`-adic tests,
`0 → T → Additive B_Sˣ → Additive Tˣ → 0` is short exact. -/
theorem thickeningUnitsShortComplex_shortExact :
    (thickeningUnitsShortComplex hker hτ).ShortExact := by
  refine ShortComplex.shortExact_of_forall_evaluation _ fun c ↦ ?_
  -- `Iso.refl` typechecks because, by definition, the functors of the complex take at `c` the
  -- values `c.GenericRing`, `Additive c.Thickeningˣ` and `Additive c.GenericRingˣ`, and
  -- `c.Thickening` is the underlying ring of `thickeningSquareZero`.
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk
    (S₁ := (c.thickeningSquareZero hker hτ).unitsShortComplex)
    (S₂ := (thickeningUnitsShortComplex hker hτ).map ((evaluation _ _).obj c))
    (Iso.refl (AddCommGrpCat.of c.GenericRing))
    (Iso.refl (AddCommGrpCat.of (Additive c.Thickeningˣ)))
    (Iso.refl (AddCommGrpCat.of (Additive c.GenericRingˣ))) ?_ ?_)
    (c.thickeningSquareZero hker hτ).unitsShortComplex_shortExact
  · exact (Category.id_comp _).trans
      ((oneAddThickeningιNatTrans_app hker hτ c).trans (Category.comp_id _).symm)
  · exact (Category.id_comp _).trans
      ((additiveUnits_map_thickeningProjNatTrans_app hker hτ c).trans (Category.comp_id _).symm)

end TauCeti.PadicTest
