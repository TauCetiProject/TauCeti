/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.UniversalPoints
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.Dense
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.ZariskiDescent
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Composition

/-!
# Restriction to Hodge–Tate pairs for chart-covered functors

For a functor `X` on `k`-algebras each field-valued point of which lies in an étale chart (for
instance, a functor with an atlas), restriction to Hodge–Tate pairs along the
projections `B_{S,M} → T` is bijective on the cohomology of `S ↦ ℤ[X(T)]` with coefficients `T`
(PadicComparison 6.3 (c),
`TauCeti.PadicTest.HodgeTatePair.isExtComparisonBijective_pairAlgToGeneric`). The coefficients
are raised to the universe of the categories of tests and pairs, where Zariski descent holds. So
pull-back along a map of such functors is injective on pairs where it is injective on tests
(`TauCeti.PadicTest.HodgeTatePair.injective_precomp_pairAlg`, the step to pairs of
CohomologyOfFunctorsOnTestRings 7.2 (b)).

The union `V` of the chart loci is Zariski-locally everything. Every point of `V` lies
in the locus of a chart of `V` (`TauCeti.FunctorOfPoints.EtaleChart.codRestrict`), so restriction to
pairs has universal points on `V` (`hasUniversalPoints_pairAlgToGeneric`) and the comparison is
bijective there. The ranges of `V` in `S ↦ X(T)` and `(S, M) ↦ X(B_{S,M})` are Zariski-locally
everything, hence dense by Zariski descent, and the comparison for `X` is the comparison for `V`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/HodgeTate/Map.lean`: declaration
  `New.Variety.IsChartCovered.pairRestrictBijective`.
-/

public section

noncomputable section

universe t t' t₁ t₂ u

open CategoryTheory Opposite Abelian WittVector TauCeti.FunctorOfPoints

namespace TauCeti.FunctorOfPoints.EtaleChart

variable {k : Type u} [CommRing k] {F : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ}

/-- An étale chart of `F` whose locus lies in a subfunctor `V` is an étale chart of `V`, with the
same algebra and coordinates. -/
@[expose]
def codRestrict (c : EtaleChart F d) (V : Subfunctor F) (hc : c.locus ≤ V) :
    EtaleChart V.toFunctor d where
  R := c.R
  coord := c.coord
  etale_aeval := c.etale_aeval
  pt := ⟨c.pt, hc _ c.pt_mem_locus⟩
  isOpenImmersion := IsOpenImmersion.of_comp (p := V.ι) <| by
    rw [yonedaEquiv_symm_naturality_right]
    exact c.isOpenImmersion

/-- A point of `V` lies in the locus of the chart `c.codRestrict V hc` of `V` exactly when it lies
in the locus of `c`. -/
theorem mem_locus_codRestrict_obj_iff (c : EtaleChart F d) (V : Subfunctor F) (hc : c.locus ≤ V)
    {A : CommAlgCat.{u} k} {x : V.toFunctor.obj (op (op A))} :
    x ∈ (c.codRestrict V hc).locus.obj (op (op A)) ↔ x.val ∈ c.locus.obj (op (op A)) := by
  rw [mem_locus_obj_iff, mem_locus_obj_iff]
  exact ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ, congrArg Subtype.val hφ⟩, fun ⟨φ, hφ⟩ ↦ ⟨φ, Subtype.ext hφ⟩⟩

end TauCeti.FunctorOfPoints.EtaleChart

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R k : Type u} [CommRing R] [CommRing k]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Perfectoid.IsIntegralPerfectoid p R] {ξ τ : WittVector p (PreTilt R p)}
  (hker : RingHom.ker (fontaineTheta R p) = Ideal.span {ξ})
  (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
  (ρ : k →+* fontaineThickening R p 2)

/-- A map `f : X ⟶ Y` of functors on `k`-algebras, on raised points. -/
abbrev raisedMap {X Y : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    raisedPoints X ⟶ raisedPoints Y :=
  Functor.whiskerLeft (opOp _) (Functor.whiskerRight f uliftFunctor.{u + 1})

/-- If `V` is Zariski-locally everything, so is the range of its raised points in `G ⋙ X`, for
the rings of `G`. -/
theorem isZariskiLocallyTop_range_raisedMap {C : Type*} [Category* C] (G : C ⥤ CommAlgCat.{u} k)
    {X : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {V : Subfunctor X}
    (hV : (V.whiskerLeft (opOp _)).IsZariskiLocallyTop
      (forget₂ (CommAlgCat.{u} k) CommRingCat.{u})) :
    (Subfunctor.range (Functor.whiskerLeft G (raisedMap V.ι))).IsZariskiLocallyTop
      (G ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u}) := by
  refine (Subfunctor.isZariskiLocallyTop_iff _ _).2 fun A y m hm ↦ ?_
  obtain ⟨a, ha, h⟩ := (Subfunctor.isZariskiLocallyTop_iff _ _).1 hV (G.obj A) y.down m hm
  -- the raised inclusion sends `⟨⟨x, hx⟩⟩` to `⟨x⟩`
  exact ⟨a, ha, fun B f hf ↦ ⟨ULift.up ⟨_,
    (Subfunctor.mem_whiskerLeft_obj_iff _ _ _).1 (h (G.obj B) (G.map f) hf)⟩, rfl⟩⟩

/-- The square comparing restriction to pairs for `X` and `Y` along `f : X ⟶ Y`. -/
theorem raisedMap_comp_pairAlgToGeneric {X Y : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} (f : X ⟶ Y) :
    Functor.whiskerLeft (pairAlg hker hτ ρ) (raisedMap f) ≫
        Functor.whiskerRight (pairAlgToGeneric hker hτ ρ) (raisedPoints Y) =
      Functor.whiskerRight (pairAlgToGeneric hker hτ ρ) (raisedPoints X) ≫
        (forgetTest p R).whiskerLeft (Functor.whiskerLeft
          (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)) (raisedMap f)) :=
  NatTrans.ext (funext fun P ↦ ((raisedMap f).naturality ((pairAlgToGeneric hker hτ ρ).app P)).symm)

section Comparison

variable [HasExt.{t} (PadicTest p R ⥤ AddCommGrpCat.{u + 1})]
  [HasExt.{t'} (HodgeTatePair p R ⥤ AddCommGrpCat.{u + 1})]
  [∀ Y : PadicTest p R ⥤ Type (u + 1), HasExt.{t₁} (Y.Elements ⥤ AddCommGrpCat.{u + 1})]
  [∀ Y : HodgeTatePair p R ⥤ Type (u + 1), HasExt.{t₂} (Y.Elements ⥤ AddCommGrpCat.{u + 1})]
  [EnoughInjectives (PadicTest p R ⥤ AddCommGrpCat.{u + 1})]
  [EnoughInjectives (HodgeTatePair p R ⥤ AddCommGrpCat.{u + 1})]

/-- **Restriction to pairs for chart-covered functors** (PadicComparison 6.3 (c)). If every
field-valued point of `X` lies in the locus of an étale chart, then pulling back along the
projections `B_{S,M} → T` is bijective in every degree from the cohomology of `S ↦ ℤ[X(T)]` on
`p`-adic tests to that of `(S, M) ↦ ℤ[X(B_{S,M})]` on Hodge–Tate pairs, with coefficients `T`
raised to the universe of tests and pairs. -/
theorem isExtComparisonBijective_pairAlgToGeneric {X : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u}
    (hX : ∀ K : CommAlgCat.{u} k, IsField K → ∀ x : X.obj (op (op K)),
      ∃ (n : ℕ) (c : EtaleChart X n), x ∈ c.locus.obj (op (op K))) :
    Functor.IsExtComparisonBijective.{t, t'}
      (F := PadicTest.genericAddCommGrp p R ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})
      (F' := genericAddCommGrp p R ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})
      (forgetTest p R) (𝟙 _) (Functor.freeComparisonMap (forgetTest p R)
        (Y := genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) ⋙
          raisedPoints X)
        (Functor.whiskerRight (pairAlgToGeneric hker hτ ρ) (raisedPoints X))) := by
  -- `V`, the union of the chart loci, is Zariski-locally everything.
  have hV := isZariskiLocallyTop_iSup_of_isField
    (U := fun c : Σ n, EtaleChart X n ↦ c.2.locus) (fun c ↦ c.2.isOpenSubfunctor_locus)
    fun K hK x ↦ (hX K hK x).elim fun n ⟨c, hc⟩ ↦ ⟨⟨n, c⟩, hc⟩
  -- Every point of `V` lies in the locus of a chart of `V`.
  have hW (A : CommAlgCat.{u} k)
      (x : (⨆ c : Σ n, EtaleChart X n, c.2.locus).toFunctor.obj (op (op A))) :
      ∃ (n : ℕ) (a : EtaleChart (⨆ c : Σ n, EtaleChart X n, c.2.locus).toFunctor n),
        x ∈ a.locus.obj (op (op A)) := by
    have hx := x.property
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    obtain ⟨⟨n, c⟩, hxc⟩ := hx
    exact ⟨n, c.codRestrict _ (le_iSup (fun c : Σ n, EtaleChart X n ↦ c.2.locus) ⟨n, c⟩),
      (c.mem_locus_codRestrict_obj_iff _ _).2 hxc⟩
  refine (Functor.isExtComparisonBijective_iff_of_isExtEquivFor (forgetTest p R) (𝟙 _)
    (a' := Functor.whiskerRight
      (Functor.whiskerLeft (pairAlg hker hτ ρ) (raisedMap (Subfunctor.ι _))) AddCommGrpCat.free)
    (γ := Functor.whiskerRight
      (Functor.whiskerLeft (genericAlgFunctor _) (raisedMap (Subfunctor.ι _))) AddCommGrpCat.free)
    ?_ ?_ ?_).2
    (hasUniversalPoints_pairAlgToGeneric hker hτ ρ _ hW).isExtComparisonBijective
  · exact Functor.whiskerRight_comp_freeComparisonMap _
      (raisedMap_comp_pairAlgToGeneric hker hτ ρ (Subfunctor.ι _))
  · refine Subfunctor.IsDenseFor.isExtEquivFor_whiskerRight_of_range.{t, u + 1, u, u + 1} _
      (fun A x y h ↦ ULift.ext (Subtype.ext (congrArg ULift.down h))) ?_
    exact (hasZariskiDescent_iff _ _).1 (PadicTest.hasZariskiDescent_genericAddCommGrp.{t, t₁} _)
      _ (isZariskiLocallyTop_range_raisedMap _ hV)
  · refine Subfunctor.IsDenseFor.isExtEquivFor_whiskerRight_of_range.{t', u + 1, u, u + 1} _
      (fun A x y h ↦ ULift.ext (Subtype.ext (congrArg ULift.down h))) ?_
    exact (hasZariskiDescent_iff _ _).1 (hasZariskiDescent_pairAlg.{t', t₂} hker hτ ρ)
      _ (isZariskiLocallyTop_range_raisedMap _ hV)

/-- **Restriction to pairs for functors with an atlas** (PadicComparison 6.3 (c)): the charts of
an atlas contain every field-valued point. -/
theorem isExtComparisonBijective_pairAlgToGeneric_of_hasAtlas
    {X : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u} {d : ℕ} (hX : HasAtlas X d) :
    Functor.IsExtComparisonBijective.{t, t'}
      (F := PadicTest.genericAddCommGrp p R ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})
      (F' := genericAddCommGrp p R ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})
      (forgetTest p R) (𝟙 _) (Functor.freeComparisonMap (forgetTest p R)
        (Y := genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ) ⋙
          raisedPoints X)
        (Functor.whiskerRight (pairAlgToGeneric hker hτ ρ) (raisedPoints X))) :=
  isExtComparisonBijective_pairAlgToGeneric.{t, t', t₁, t₂} hker hτ ρ fun K hK x ↦
    let ⟨_, _, h⟩ := hX.exists_finite_charts
    let ⟨c, _, hc⟩ := h K hK x
    ⟨d, c, hc⟩

/-- **Injectivity on pairs from injectivity on tests** (COH 7.2 (b), the step to pairs). Let
`f : X ⟶ Y` be a map of functors each field-valued point of which lies in an étale chart. If
pulling back along `ℤ[f]` is injective in degree `n` on `p`-adic tests, on the cohomology of
`S ↦ ℤ[Y(T)]` with coefficients `T`, then it is injective in degree `n` on Hodge–Tate pairs, on
the cohomology of `(S, M) ↦ ℤ[Y(B_{S,M})]`: both are identified by restriction to pairs
(`isExtComparisonBijective_pairAlgToGeneric`). Coefficients are raised to the universe of tests
and pairs. -/
theorem injective_precomp_pairAlg {X Y : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u}
    (hX : ∀ K : CommAlgCat.{u} k, IsField K → ∀ x : X.obj (op (op K)),
      ∃ (n : ℕ) (c : EtaleChart X n), x ∈ c.locus.obj (op (op K)))
    (hY : ∀ K : CommAlgCat.{u} k, IsField K → ∀ y : Y.obj (op (op K)),
      ∃ (n : ℕ) (c : EtaleChart Y n), y ∈ c.locus.obj (op (op K)))
    (f : X ⟶ Y) (n : ℕ)
    (hf : Function.Injective ((Ext.mk₀ (Functor.whiskerRight
      (Functor.whiskerLeft (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ))
        (raisedMap f)) AddCommGrpCat.free)).precomp
        (PadicTest.genericAddCommGrp p R ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) (zero_add n))) :
    Function.Injective ((Ext.mk₀ (Functor.whiskerRight
      (Functor.whiskerLeft (pairAlg hker hτ ρ) (raisedMap f)) AddCommGrpCat.free)).precomp
        (genericAddCommGrp p R ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) (zero_add n)) :=
  Functor.injective_precomp_of_isExtComparisonBijective (forgetTest p R) (𝟙 _)
    (Functor.whiskerRight_comp_freeComparisonMap _ (raisedMap_comp_pairAlgToGeneric hker hτ ρ f))
    (isExtComparisonBijective_pairAlgToGeneric.{t, t', t₁, t₂} hker hτ ρ hY)
    (isExtComparisonBijective_pairAlgToGeneric.{t, t', t₁, t₂} hker hτ ρ hX) n hf

end Comparison

end TauCeti.PadicTest.HodgeTatePair
