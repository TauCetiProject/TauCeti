/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.BasisPoint
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Thickening
public import TauCeti.RingTheory.Perfectoid.PadicTest.HodgeTatePair.Restrict
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.UniversalPoints
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart.Basic
public import TauCeti.RingTheory.Etale.Coordinates

/-!
# Universal points of restriction to Hodge–Tate pairs

Let `W` be a functor on `k`-algebras each of whose points lies in the locus of an étale chart.
Restriction to pairs along the projections `B_{S,M} → T` has universal points
(`TauCeti.PadicTest.HodgeTatePair.hasUniversalPoints_pairAlgToGeneric`): a point of `W(T)` in a
chart with `n` coordinates is `W(ζ)(y)` for a map `ζ` out of the algebra of the chart; lift the
values of the coordinates to `B_S` and add the basis vectors of `T ^ n`, and étaleness gives a lift
`s` of `ζ` to `B_{S, T ^ n}`. Every point over a `B_{S', M'}` lying over the given point lies in the
chart, the chart being open and `B_{S', M'} → T'` a nilpotent thickening
(`exists_map_pt_eq_of_pairAlgToGeneric`), and it comes from `s` by exactly one map of pairs
(`existsUnique_hom_map_pt_eq`, from `existsUnique_hom_pairRingMap_basisPoint` and the uniqueness
of lifts `eq_of_comp_pairAlgToGeneric_eq`). The coefficient of `(S, T ^ n)` is the coefficient
`T` of `S`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/PadicComparison/HodgeTate/Map.lean`: declaration
  `New.Variety.IsChartCovered.pairRestrictBijective`.
-/

public section

noncomputable section

universe u

open CategoryTheory Opposite TrivSqZeroExt WittVector TauCeti.FunctorOfPoints

namespace TauCeti.PadicTest.HodgeTatePair

variable {p : ℕ} [Fact p.Prime] {R k : Type u} [CommRing R] [CommRing k]
  [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R]
  [Perfectoid.IsIntegralPerfectoid p R] {ξ τ : WittVector p (PreTilt R p)}
  (hker : RingHom.ker (fontaineTheta R p) = Ideal.span {ξ})
  (hτ : IsUnit (algebraMap R (Localization.Away (p : R)) (fontaineTheta R p τ)))
  (ρ : k →+* fontaineThickening R p 2)

/-- On elements, the component of `pairAlgToGeneric` at `P` is `pairRingToGeneric`. -/
theorem pairAlgToGeneric_app_hom_apply (P : HodgeTatePair p R) (x : P.pairRing) :
    ((pairAlgToGeneric hker hτ ρ).app P).hom x = P.pairRingToGeneric x :=
  pairAlgToGeneric_app_apply hker hτ ρ P x

/-- The projection `B_{S,M} → T` is onto. -/
theorem surjective_pairAlgToGeneric_app (P : HodgeTatePair p R) :
    Function.Surjective ((pairAlgToGeneric hker hτ ρ).app P).hom := fun y ↦ by
  obtain ⟨x, hx⟩ := P.pairRingToGeneric_surjective y
  exact ⟨x, (pairAlgToGeneric_app_hom_apply hker hτ ρ P x).trans hx⟩

/-- The kernel of the projection `B_{S,M} → T` consists of nilpotent elements. -/
theorem isNilpotent_of_pairAlgToGeneric_app_eq_zero (P : HodgeTatePair p R) (x : P.pairRing)
    (hx : ((pairAlgToGeneric hker hτ ρ).app P).hom x = 0) : IsNilpotent x :=
  ⟨2, by
    rw [← Ideal.mem_bot, ← P.ker_pairRingToGeneric_sq_eq_bot]
    exact Ideal.pow_mem_pow ((RingHom.mem_ker).2
      ((pairAlgToGeneric_app_hom_apply hker hτ ρ P x).symm.trans hx)) 2⟩

/-- The kernel of the projection `B_{S,M} → T` is a nilpotent ideal. -/
theorem isNilpotent_ker_pairAlgToGeneric_app (P : HodgeTatePair p R) :
    IsNilpotent (RingHom.ker ((pairAlgToGeneric hker hτ ρ).app P).hom.toRingHom) := by
  refine ⟨2, ?_⟩
  rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  have hx' : P.pairRingToGeneric x = 0 :=
    (pairAlgToGeneric_app_hom_apply hker hτ ρ P x).symm.trans hx
  have hy' : P.pairRingToGeneric y = 0 :=
    (pairAlgToGeneric_app_hom_apply hker hτ ρ P y).symm.trans hy
  have h := Ideal.mul_mem_mul (RingHom.mem_ker.2 hx') (RingHom.mem_ker.2 hy')
  rw [← pow_two, P.ker_pairRingToGeneric_sq_eq_bot] at h
  exact h

variable (W : (CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u)

/-- The points of `W`, raised to the universe of the categories of tests and pairs. -/
abbrev raisedPoints : CommAlgCat.{u} k ⥤ Type (u + 1) :=
  opOp _ ⋙ W ⋙ uliftFunctor.{u + 1}

/-- Two maps into `B_{S,M}` out of an algebra étale over coordinates `x`, which agree after the
projection to `T` and at the coordinates, are equal: the projection is onto with nilpotent
kernel. -/
theorem eq_of_comp_pairAlgToGeneric_eq {A : CommAlgCat.{u} k} {n : ℕ} {x : Fin n → A}
    (hx : (MvPolynomial.aeval (R := k) x).toRingHom.Etale) {P : HodgeTatePair p R}
    {φ χ : A ⟶ (pairAlg hker hτ ρ).obj P}
    (h : φ ≫ (pairAlgToGeneric hker hτ ρ).app P = χ ≫ (pairAlgToGeneric hker hτ ρ).app P)
    (hc : ∀ i, φ.hom (x i) = χ.hom (x i)) : φ = χ := by
  have hu := RingHom.FormallyEtale.existsUnique_algHom_aeval
    (@Algebra.Etale.formallyEtale _ _ _ _ _ hx)
    (π := ((pairAlgToGeneric hker hτ ρ).app P).hom) (surjective_pairAlgToGeneric_app hker hτ ρ P)
    (isNilpotent_ker_pairAlgToGeneric_app hker hτ ρ P)
    (χ ≫ (pairAlgToGeneric hker hτ ρ).app P).hom (fun i ↦ χ.hom (x i)) fun i ↦ by
      rw [CommAlgCat.hom_comp, AlgHom.comp_apply]
  ext1
  exact hu.unique ⟨by rw [← CommAlgCat.hom_comp, h], hc⟩
    ⟨(CommAlgCat.hom_comp _ _).symm, fun _ ↦ rfl⟩

/-- A point `z` of `W(B_{S,M})` whose image in `W(T)` is `W(ζ)` of the point of an étale chart
is `W(χ)` of that point, for a lift `χ` of `ζ` to `B_{S,M}`: `z` lies in the open locus of the
chart, since its image does and `B_{S,M} → T` is onto with nilpotent kernel. -/
theorem exists_map_pt_eq_of_pairAlgToGeneric {n : ℕ} (a : EtaleChart W n) {P : HodgeTatePair p R}
    {ζ : a.R ⟶ (forgetTest p R ⋙
      genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)).obj P}
    {z : W.obj (op (op ((pairAlg hker hτ ρ).obj P)))}
    (hz : W.map ((pairAlgToGeneric hker hτ ρ).app P).op.op z = W.map ζ.op.op a.pt) :
    ∃ χ : a.R ⟶ (pairAlg hker hτ ρ).obj P,
      W.map χ.op.op a.pt = z ∧ χ ≫ (pairAlgToGeneric hker hτ ρ).app P = ζ := by
  have hzmem : z ∈ a.locus.obj (op (op ((pairAlg hker hτ ρ).obj P))) :=
    IsOpenSubfunctor.mem_of_surjective a.isOpenSubfunctor_locus
      ((pairAlgToGeneric hker hτ ρ).app P) (surjective_pairAlgToGeneric_app hker hτ ρ P)
      (isNilpotent_of_pairAlgToGeneric_app_eq_zero hker hτ ρ P)
      (hz ▸ a.mem_locus_obj_iff.2 ⟨ζ, rfl⟩)
  obtain ⟨χ, hχ⟩ := a.mem_locus_obj_iff.1 hzmem
  refine ⟨χ, hχ, a.map_injective ?_⟩
  dsimp only
  rw [op_comp, op_comp, Functor.map_comp_apply, hχ, hz]

/-- **The universal property of `(S, T ^ n)`.** Let `a` be an étale chart of `W` with `n`
coordinates, `ζ : a.R ⟶ T` with lifts `b i` to `B_S` of the values at the coordinates, and
`s : a.R ⟶ B_{S, T ^ n}` a lift of `ζ` sending the coordinates to the points `basisPoint`. For a
map `f : S ⟶ S'` of tests and a point `z` of `W(B_{S',M'})` lying over `W(ζ ≫ f)` of the point of
the chart, exactly one map of pairs `g` over `f` carries `W(s)` of the point of the chart to
`z`. -/
theorem existsUnique_hom_map_pt_eq {n : ℕ} (a : EtaleChart W n) {c : PadicTest p R}
    {ζ : a.R ⟶ (genericAlgFunctor ((fontaineThickeningProj R p 2 two_ne_zero).comp ρ)).obj c}
    {b : Fin n → c.Thickening}
    (hb : ∀ i, c.thickeningProj (b i) = ζ.hom (a.coord i))
    {s : a.R ⟶ (pairAlg hker hτ ρ).obj ⟨c, n⟩}
    (hsπ : s ≫ (pairAlgToGeneric hker hτ ρ).app ⟨c, n⟩ = ζ)
    (hs : ∀ i, s.hom (a.coord i) = basisPoint c (b i) i) {D : HodgeTatePair p R}
    (f : c ⟶ D.test) {z : W.obj (op (op ((pairAlg hker hτ ρ).obj D)))}
    (hz : W.map ((pairAlgToGeneric hker hτ ρ).app D).op.op z =
      W.map (ζ ≫ (genericAlgFunctor _).map f).op.op a.pt) :
    ∃! g : (⟨c, n⟩ : HodgeTatePair p R) ⟶ D,
      W.map (s ≫ (pairAlg hker hτ ρ).map g).op.op a.pt = z ∧ g.testHom = f := by
  obtain ⟨χ, hχ, hχπ⟩ := exists_map_pt_eq_of_pairAlgToGeneric hker hτ ρ W a hz
  have hχ' (i : Fin n) : D.pairRingToGeneric (χ.hom (a.coord i)) =
      genericRingMap (c := c) f (c.thickeningProj (b i)) := by
    have h := congrArg (fun φ ↦ φ.hom (a.coord i)) hχπ
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at h
    rw [hb i]
    exact (pairAlgToGeneric_app_hom_apply hker hτ ρ D _).symm.trans
      (h.trans (genericAlgFunctor_map_apply (ψ := _) (f := f) (x := _)))
  have hcoord (g : (⟨c, n⟩ : HodgeTatePair p R) ⟶ D) (i : Fin n) :
      (s ≫ (pairAlg hker hτ ρ).map g).hom (a.coord i) =
        pairRingMap hker hτ g (basisPoint c (b i) i) := by
    rw [CommAlgCat.hom_comp, AlgHom.comp_apply]
    exact (pairAlg_map_apply hker hτ ρ g _).trans (congrArg _ (hs i))
  have hiff (g : (⟨c, n⟩ : HodgeTatePair p R) ⟶ D) (hg : g.testHom = f) :
      W.map (s ≫ (pairAlg hker hτ ρ).map g).op.op a.pt = z ↔
        ∀ i, pairRingMap hker hτ g (basisPoint c (b i) i) = χ.hom (a.coord i) := by
    have hcomp : (s ≫ (pairAlg hker hτ ρ).map g) ≫ (pairAlgToGeneric hker hτ ρ).app D =
        χ ≫ (pairAlgToGeneric hker hτ ρ).app D := by
      rw [Category.assoc, (pairAlgToGeneric hker hτ ρ).naturality g, ← Category.assoc, hsπ,
        hχπ, ← hg]
      -- `(forgetTest p R ⋙ G).map g` is `G.map g.testHom` (`forgetTest_map`)
      rfl
    rw [← hχ]
    refine (a.map_injective.eq_iff (a := s ≫ (pairAlg hker hτ ρ).map g) (b := χ)).trans
      ⟨fun h i ↦ (hcoord g i).symm.trans (congrArg (fun φ ↦ φ.hom (a.coord i)) h),
        fun h ↦ eq_of_comp_pairAlgToGeneric_eq hker hτ ρ a.etale_aeval hcomp
          fun i ↦ (hcoord g i).trans (h i)⟩
  obtain ⟨g, ⟨hgf, hgχ⟩, hg⟩ := existsUnique_hom_pairRingMap_basisPoint hker hτ f b _ hχ'
  exact ⟨g, ⟨(hiff g hgf).2 hgχ, hgf⟩, fun g' ⟨h₁, h₂⟩ ↦ hg g' ⟨h₂, (hiff g' h₂).1 h₁⟩⟩

/-- **Universal points of restriction to pairs.** If every point of `W` lies in the locus of an
étale chart, then the map `W(B_{S,M}) → W(T)` of restriction to pairs has universal points for
the coefficients `T`: over a point in a chart with `n` coordinates, the universal pair is
`(S, T ^ n)`. -/
theorem hasUniversalPoints_pairAlgToGeneric
    (hW : ∀ (A : CommAlgCat.{u} k) (x : W.obj (op (op A))),
      ∃ (n : ℕ) (a : EtaleChart W n), x ∈ a.locus.obj (op (op A))) :
    Functor.HasUniversalPoints.{u + 1, u, u + 1, u, u + 1}
      (F := PadicTest.genericAddCommGrp p R ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})
      (F' := genericAddCommGrp p R ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})
      (forgetTest p R) (𝟙 _) (Y := genericAlgFunctor ((fontaineThickeningProj R p 2
        two_ne_zero).comp ρ) ⋙ raisedPoints W) (Y' := pairAlg hker hτ ρ ⋙ raisedPoints W)
      (Functor.whiskerRight (pairAlgToGeneric hker hτ ρ) (raisedPoints W)) := by
  refine (Functor.hasUniversalPoints_iff _ _ _).2 fun c y ↦ ?_
  obtain ⟨n, a, ha⟩ := hW _ y.down
  obtain ⟨ζ, hζ⟩ := a.mem_locus_obj_iff.1 ha
  -- Lift the values of the coordinates to `B_S`, add the basis vectors, and lift `ζ`.
  choose b hb using fun i ↦ c.thickeningProj_surjective (ζ.hom (a.coord i))
  obtain ⟨s, ⟨hsπ, hs⟩, -⟩ := RingHom.FormallyEtale.existsUnique_algHom_aeval
    (@Algebra.Etale.formallyEtale _ _ _ _ _ a.etale_aeval)
    (π := ((pairAlgToGeneric hker hτ ρ).app ⟨c, n⟩).hom)
    (surjective_pairAlgToGeneric_app hker hτ ρ _) (isNilpotent_ker_pairAlgToGeneric_app hker hτ ρ _)
    ζ.hom (fun i ↦ (basisPoint c (b i) i : (pairAlg hker hτ ρ).obj ⟨c, n⟩)) fun i ↦ by
      rw [pairAlgToGeneric_app_hom_apply, pairRingToGeneric_apply, basisPoint_val_fst]
      exact hb i
  let s' : a.R ⟶ (pairAlg hker hτ ρ).obj ⟨c, n⟩ := ConcreteCategory.ofHom s
  have hs'π : s' ≫ (pairAlgToGeneric hker hτ ρ).app ⟨c, n⟩ = ζ := by
    ext r
    rw [CommAlgCat.hom_comp]
    exact AlgHom.congr_fun hsπ r
  refine ⟨⟨c, n⟩, ULift.up (W.map s'.op.op a.pt), 𝟙 c, ⟨?_, fun D z f hz ↦ ?_, ?_⟩⟩
  · have key : W.map ((pairAlgToGeneric hker hτ ρ).app ⟨c, n⟩).op.op (W.map s'.op.op a.pt) =
        y.down := by
      rw [← hζ, ← hs'π]
      -- `(s' ≫ π).op.op` is `s'.op.op ≫ π.op.op` by definition of composition in `Cᵒᵖ`
      exact (Functor.map_comp_apply W s'.op.op _ a.pt).symm
    exact (congrArg ULift.up key).trans
      (Functor.map_id_apply (genericAlgFunctor _ ⋙ raisedPoints W) (X := c) y).symm
  · have hz₀ : W.map ((pairAlgToGeneric hker hτ ρ).app D).op.op z.down =
        W.map ((genericAlgFunctor _).map f).op.op y.down :=
      congrArg ULift.down hz
    have hz' : W.map ((pairAlgToGeneric hker hτ ρ).app D).op.op z.down =
        W.map (ζ ≫ (genericAlgFunctor _).map f).op.op a.pt := by
      rw [hz₀, ← hζ, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    have htest (g : (⟨c, n⟩ : HodgeTatePair p R) ⟶ D) :
        𝟙 c ≫ (forgetTest p R).map g = g.testHom :=
      Category.id_comp g.testHom
    obtain ⟨g, ⟨hgz, hgf⟩, hg⟩ :=
      existsUnique_hom_map_pt_eq hker hτ ρ W a hb hs'π (fun i ↦ hs i) f hz'
    have hY (g : (⟨c, n⟩ : HodgeTatePair p R) ⟶ D) :
        (pairAlg hker hτ ρ ⋙ raisedPoints W).map g (ULift.up (W.map s'.op.op a.pt)) =
          ULift.up (W.map (s' ≫ (pairAlg hker hτ ρ).map g).op.op a.pt) :=
      congrArg ULift.up (Functor.map_comp_apply W s'.op.op _ a.pt).symm
    exact ⟨g, ⟨(hY g).trans (ULift.ext hgz), (htest g).trans hgf⟩, fun g' ⟨h₁, h₂⟩ ↦
      hg g' ⟨congrArg ULift.down ((hY g').symm.trans h₁), (htest g').symm.trans h₂⟩⟩
  · -- The coefficient map is the identity of `T`.
    refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mpr Function.bijective_id
    exact (ConcreteCategory.id_apply _).trans
      ((congrArg (fun φ : AddCommGrpCat.of (ULift.{u + 1} c.GenericRing) ⟶ _ ↦ φ x)
        ((PadicTest.genericAddCommGrp p R ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}).map_id c)).trans
          (ConcreteCategory.id_apply x))

end TauCeti.PadicTest.HodgeTatePair
