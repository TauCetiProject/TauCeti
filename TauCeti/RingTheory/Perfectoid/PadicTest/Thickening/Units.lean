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

/-- The unit `1 + ι t` of `B_S`, for `ι = thickeningι hker hτ`; its inverse is `1 - ι t`. -/
@[expose]
noncomputable def oneAddThickeningι (c : PadicTest p R) (t : c.GenericRing) : c.Thickeningˣ where
  val := 1 + c.thickeningι hker hτ t
  inv := 1 - c.thickeningι hker hτ t
  val_inv := by linear_combination -(c.thickeningι_mul_thickeningι hker hτ t t)
  inv_val := by linear_combination -(c.thickeningι_mul_thickeningι hker hτ t t)

/-- The value of `oneAddThickeningι` is `1 + ι t`. -/
@[simp]
theorem val_oneAddThickeningι (c : PadicTest p R) (t : c.GenericRing) :
    (oneAddThickeningι hker hτ c t : c.Thickening) = 1 + c.thickeningι hker hτ t :=
  rfl

/-- The map `t ↦ 1 + ι t` from `T = S[1/p]` to the units of `B_S`, written additively. -/
@[expose]
noncomputable def oneAddThickeningιHom (c : PadicTest p R) :
    (genericAddCommGrp p R).obj c →+
      CommRingCat.additiveUnits.obj (thickeningRingFunctor.obj c) where
  toFun t := Additive.ofMul (oneAddThickeningι hker hτ c t)
  map_zero' := by
    have h : oneAddThickeningι hker hτ c 0 = 1 := Units.ext (by simp)
    exact congrArg Additive.ofMul h
  map_add' s t := by
    have h : oneAddThickeningι hker hτ c (s + t) =
        oneAddThickeningι hker hτ c s * oneAddThickeningι hker hτ c t := by
      refine Units.ext ?_
      have hst (a b : c.GenericRing) : (1 + c.thickeningι hker hτ (a + b) : c.Thickening) =
          (1 + c.thickeningι hker hτ a) * (1 + c.thickeningι hker hτ b) := by
        rw [map_add]
        linear_combination -(c.thickeningι_mul_thickeningι hker hτ a b)
      exact hst s t
    exact congrArg Additive.ofMul h

/-- The map `t ↦ 1 + ι t` from `T = S[1/p]` to the units of `B_S`, written additively, where
`ι = thickeningι hker hτ` is the inclusion of the square-zero extension
`0 → T → B_S → T → 0`. -/
@[expose]
noncomputable def oneAddThickeningιNatTrans :
    genericAddCommGrp p R ⟶ (thickeningRingFunctor : PadicTest p R ⥤ _) ⋙
      CommRingCat.additiveUnits where
  app c := AddCommGrpCat.ofHom (oneAddThickeningιHom hker hτ c)
  naturality c d f := by
    ext t
    refine Additive.toMul.injective (Units.ext ?_)
    have h (x : c.GenericRing) :
        (1 + d.thickeningι hker hτ (genericRingMap (c := c) f x) : d.Thickening) =
          thickeningMap f (1 + c.thickeningι hker hτ x) := by
      rw [map_add, map_one, thickeningMap_thickeningι]
    exact h t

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
    refine Additive.toMul.injective (Units.ext ?_)
    have h (x : c.GenericRing) :
        c.thickeningProj (1 + c.thickeningι hker hτ x) = 1 := by
      rw [map_add, map_one, thickeningProj_thickeningι, add_zero]
    exact h t

/-- **The units sequence of the thickening.** On `p`-adic tests,
`0 → T → Additive B_Sˣ → Additive Tˣ → 0` is short exact. -/
theorem thickeningUnitsShortComplex_shortExact :
    (thickeningUnitsShortComplex hker hτ).ShortExact := by
  refine ShortComplex.shortExact_of_forall_evaluation _ fun c ↦ ?_
  have hmono : Function.Injective fun t : c.GenericRing ↦ oneAddThickeningι hker hτ c t :=
    fun s t h ↦ c.thickeningι_injective hker hτ
      (add_left_cancel (congrArg Units.val h : (1 + c.thickeningι hker hτ s : c.Thickening) = _))
  have hepi :
      Function.Surjective (Units.map (c.thickeningProj : c.Thickening →* c.GenericRing)) := by
    intro u
    obtain ⟨v, hv⟩ := (c.thickeningSquareZero hker hτ).unitsMap_surjective u
    refine ⟨v, Units.ext ?_⟩
    rw [← hv]
    exact (c.thickeningSquareZero_π_apply hker hτ v.val).symm
  have hexact (w : c.Thickeningˣ)
      (hw : Units.map (c.thickeningProj : c.Thickening →* c.GenericRing) w = 1) :
      ∃ t : c.GenericRing, oneAddThickeningι hker hτ c t = w := by
    have h0 : c.thickeningProj (w.val - 1) = 0 := by
      rw [map_sub, map_one, sub_eq_zero]
      exact congrArg Units.val hw
    obtain ⟨t, ht⟩ := (c.exact_thickeningι_thickeningProj hker hτ (w.val - 1)).mp h0
    exact ⟨t, Units.ext (by rw [val_oneAddThickeningι, ht, add_sub_cancel])⟩
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.ab_exact_iff]
    intro x hx
    obtain ⟨t, ht⟩ := hexact (Additive.toMul x) (congrArg Additive.toMul hx)
    exact ⟨t, congrArg Additive.ofMul ht⟩
  · exact (AddCommGrpCat.mono_iff_injective _).mpr fun s t h ↦
      hmono (congrArg Additive.toMul h)
  · exact (AddCommGrpCat.epi_iff_surjective _).mpr fun u ↦
      let ⟨v, hv⟩ := hepi (Additive.toMul u)
      ⟨Additive.ofMul v, congrArg Additive.ofMul hv⟩

end TauCeti.PadicTest
