/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.ExteriorPowerCoords.Wedge
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateFunctor
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Monoidal
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.WhitneySum
public import TauCeti.Topology.VectorBundle.FiniteRank.ExteriorPower

/-!
# Exterior powers of variable-rank bundle atlases

The `j`th exterior power of a variable-rank bundle atlas `A` is
`(TauCeti.CoordinateFunctor.exteriorPower 𝕜 j).mapAtlas A`, the bundle operation of the coordinate
functor that sends `𝕜ⁿ` to `⋀ʲ (𝕜ⁿ)`. Its rank is `x ↦ (A.rank x).choose j`, so it vanishes when `j`
exceeds the rank of `A` at every point. In degrees zero and one it is the trivial line and `A`.

The wedge products `⋀ᵖ A ⊗ ⋀^q A ⟶ ⋀ⁿ A`, for `p + q = n`, are bundle maps
(`TauCeti.FiniteRankAtlas.exteriorPowerWedge`). Applied to the images of the exterior powers of the
two summands of a Whitney sum they give the decomposition

```text
⨁ i ≤ n, ⋀ⁱ A ⊗ ⋀ⁿ⁻ⁱ D ≅ ⋀ⁿ (A ⊕ D)
```

(`TauCeti.FiniteRankAtlas.exteriorPowerWhitneySumIso`): a bundle map out of a finite biproduct is an
isomorphism when it is one on every fibre, and on the fibres this is the decomposition
`exteriorPower.bijective_sum_wedgeCoords_kronecker` of the exterior powers of a direct sum of
coordinate spaces. All these maps are natural. The base is an arbitrary topological space, ranks
need not be bounded, and the scalars are any nontrivially normed field.

## Main definitions

* `TauCeti.FiniteRankAtlas.exteriorPowerZeroIso`, `TauCeti.FiniteRankAtlas.exteriorPowerOneIso`:
  `⋀⁰ A ≅ 𝟙_` and `⋀¹ A ≅ A`.
* `TauCeti.FiniteRankAtlas.exteriorPowerWedge`: the wedge product `⋀ᵖ A ⊗ ⋀^q A ⟶ ⋀ⁿ A`.
* `TauCeti.FiniteRankAtlas.exteriorPowerWhitneySumIso`: the exterior powers of a Whitney sum.

## Main results

* `TauCeti.FiniteRankAtlas.isZero_mapAtlas_exteriorPower_iff`: vanishing above the rank.
* `TauCeti.FiniteRankAtlas.exteriorPowerWedge_naturality` and
  `TauCeti.FiniteRankAtlas.exteriorPowerWhitneySumIso_hom_naturality`: naturality.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.2 and §3.1.
-/

public section

open CategoryTheory CategoryTheory.Limits Filter MonoidalCategory Topology

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

/-- An exterior power is a zero object exactly when its degree exceeds the rank at every point. -/
theorem isZero_mapAtlas_exteriorPower_iff {j : ℕ} {A : FiniteRankAtlas 𝕜 X} :
    IsZero ((CoordinateFunctor.exteriorPower 𝕜 j).mapAtlas A) ↔ ∀ x, A.rank x < j := by
  simp [isZero_iff_rank_eq_zero, LocallyConstant.ext_iff, Nat.choose_eq_zero_iff]

-- By definition, the fibre of `(CoordinateFunctor.exteriorPower 𝕜 j).mapAtlas A` over `x` is the
-- coordinate space `Fin ((A.rank x).choose j) → 𝕜`. The `exact` steps below apply statements about
-- compound matrices, which are about these coordinate spaces, to fibre maps.

/-- The degree-zero exterior power of a bundle is the trivial line bundle. -/
noncomputable def exteriorPowerZeroIso (A : FiniteRankAtlas 𝕜 X) :
    (CoordinateFunctor.exteriorPower 𝕜 0).mapAtlas A ≅ 𝟙_ (FiniteRankAtlas 𝕜 X) :=
  isoOfChart (D := trivial 𝕜 X 1)
    (fun x ↦ exteriorPower.piZeroContinuousEquiv 𝕜 (A.rank x)) fun z ↦ by
    filter_upwards [A.rank.isLocallyConstant.eventually_eq z] with x hA
    rw [CoordinateFunctor.chartCLM_mapAtlas _ A hA, chartCLM_trivial_one,
      CoordinateFunctor.map_exteriorPower]
    exact (ContinuousLinearMap.id_comp _).trans
      (exteriorPower.piZeroContinuousEquiv_comp_exteriorPowerCoords _).symm

@[simp] theorem fiberCLM_exteriorPowerZeroIso_hom (A : FiniteRankAtlas 𝕜 X) (x : X) :
    (exteriorPowerZeroIso A).hom.fiberCLM x =
      (exteriorPower.piZeroContinuousEquiv 𝕜 (A.rank x)).toContinuousLinearMap :=
  fiberCLM_isoOfChart_hom _ _ x

@[simp] theorem fiberCLM_exteriorPowerZeroIso_inv (A : FiniteRankAtlas 𝕜 X) (x : X) :
    (exteriorPowerZeroIso A).inv.fiberCLM x =
      (exteriorPower.piZeroContinuousEquiv 𝕜 (A.rank x)).symm.toContinuousLinearMap :=
  fiberCLM_isoOfChart_inv _ _ x

/-- The degree-zero exterior power of every bundle map is the identity of the trivial line. -/
@[reassoc (attr := simp)]
theorem exteriorPowerZeroIso_hom_naturality {A D : FiniteRankAtlas 𝕜 X} (f : A ⟶ D) :
    (CoordinateFunctor.exteriorPower 𝕜 0).mapAtlasHom f ≫ (exteriorPowerZeroIso D).hom =
      (exteriorPowerZeroIso A).hom :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_comp, fiberCLM_exteriorPowerZeroIso_hom, fiberCLM_exteriorPowerZeroIso_hom,
      CoordinateFunctor.fiberCLM_mapAtlasHom, CoordinateFunctor.map_exteriorPower]
    exact exteriorPower.piZeroContinuousEquiv_comp_exteriorPowerCoords _

/-- The degree-one exterior power of a bundle is the bundle itself. -/
noncomputable def exteriorPowerOneIso (A : FiniteRankAtlas 𝕜 X) :
    (CoordinateFunctor.exteriorPower 𝕜 1).mapAtlas A ≅ A :=
  isoOfChart (fun x ↦ exteriorPower.piOneContinuousEquiv 𝕜 (A.rank x)) fun z ↦ by
    filter_upwards [A.rank.isLocallyConstant.eventually_eq z] with x hA
    rw [CoordinateFunctor.chartCLM_mapAtlas _ A hA, CoordinateFunctor.map_exteriorPower]
    exact (exteriorPower.piOneContinuousEquiv_comp_exteriorPowerCoords _).symm

@[simp] theorem fiberCLM_exteriorPowerOneIso_hom (A : FiniteRankAtlas 𝕜 X) (x : X) :
    (exteriorPowerOneIso A).hom.fiberCLM x =
      (exteriorPower.piOneContinuousEquiv 𝕜 (A.rank x)).toContinuousLinearMap :=
  fiberCLM_isoOfChart_hom _ _ x

@[simp] theorem fiberCLM_exteriorPowerOneIso_inv (A : FiniteRankAtlas 𝕜 X) (x : X) :
    (exteriorPowerOneIso A).inv.fiberCLM x =
      (exteriorPower.piOneContinuousEquiv 𝕜 (A.rank x)).symm.toContinuousLinearMap :=
  fiberCLM_isoOfChart_inv _ _ x

/-- The degree-one exterior power of a bundle map is the bundle map itself. -/
@[reassoc]
theorem exteriorPowerOneIso_hom_naturality {A D : FiniteRankAtlas 𝕜 X} (f : A ⟶ D) :
    (CoordinateFunctor.exteriorPower 𝕜 1).mapAtlasHom f ≫ (exteriorPowerOneIso D).hom =
      (exteriorPowerOneIso A).hom ≫ f :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_comp, fiberCLM_comp, fiberCLM_exteriorPowerOneIso_hom,
      fiberCLM_exteriorPowerOneIso_hom, CoordinateFunctor.fiberCLM_mapAtlasHom,
      CoordinateFunctor.map_exteriorPower]
    exact exteriorPower.piOneContinuousEquiv_comp_exteriorPowerCoords _

/-! ### Wedge products -/

/-- The wedge product `⋀ᵖ A ⊗ ⋀^q A ⟶ ⋀ⁿ A`, for `p + q = n`, as a bundle map: on every fibre it is
the product of the exterior algebra (`exteriorPower.coe_piEquiv_symm_wedgeCoords`). -/
noncomputable def exteriorPowerWedge (A : FiniteRankAtlas 𝕜 X) (p q n : ℕ) (h : p + q = n) :
    (CoordinateFunctor.exteriorPower 𝕜 p).mapAtlas A ⊗
      (CoordinateFunctor.exteriorPower 𝕜 q).mapAtlas A ⟶
        (CoordinateFunctor.exteriorPower 𝕜 n).mapAtlas A where
  fiberMap x := (exteriorPower.wedgeCoords 𝕜 (A.rank x) p q n h).toLinearMap
  continuous_totalSpaceMap := by
    refine continuous_totalSpaceMap_of_chart
      (A := (CoordinateFunctor.exteriorPower 𝕜 p).mapAtlas A ⊗
        (CoordinateFunctor.exteriorPower 𝕜 q).mapAtlas A)
      (D := (CoordinateFunctor.exteriorPower 𝕜 n).mapAtlas A)
      (φ := fun x ↦ exteriorPower.wedgeCoords 𝕜 (A.rank x) p q n h) fun z ↦ ?_
    filter_upwards [A.rank.isLocallyConstant.eventually_eq z] with x hA
    have ht := chartCLM_tensor ((CoordinateFunctor.exteriorPower 𝕜 p).mapAtlas A)
      ((CoordinateFunctor.exteriorPower 𝕜 q).mapAtlas A)
      (congrArg (Nat.choose · p) hA) (congrArg (Nat.choose · q) hA)
    rw [CoordinateFunctor.chartCLM_mapAtlas _ A hA,
      CoordinateFunctor.chartCLM_mapAtlas _ A hA, CoordinateFunctor.map_exteriorPower,
      CoordinateFunctor.map_exteriorPower] at ht
    rw [CoordinateFunctor.chartCLM_mapAtlas _ A hA, CoordinateFunctor.map_exteriorPower]
    exact (exteriorPower.wedgeCoords_comp_kronecker h _).symm.trans
      (congrArg (ContinuousLinearMap.comp _) ht.symm)

/-- On every fibre, the wedge product is `exteriorPower.wedgeCoords`. -/
@[simp] theorem fiberCLM_exteriorPowerWedge (A : FiniteRankAtlas 𝕜 X) (p q n : ℕ) (h : p + q = n)
    (x : X) :
    (exteriorPowerWedge A p q n h).fiberCLM x = exteriorPower.wedgeCoords 𝕜 (A.rank x) p q n h :=
  ContinuousLinearMap.ext fun v ↦ Hom.fiberCLM_apply _ x v

/-- The wedge product is natural in bundle maps. -/
@[reassoc]
theorem exteriorPowerWedge_naturality {A D : FiniteRankAtlas 𝕜 X} (f : A ⟶ D) (p q n : ℕ)
    (h : p + q = n) :
    ((CoordinateFunctor.exteriorPower 𝕜 p).mapAtlasHom f ⊗ₘ
        (CoordinateFunctor.exteriorPower 𝕜 q).mapAtlasHom f) ≫ exteriorPowerWedge D p q n h =
      exteriorPowerWedge A p q n h ≫ (CoordinateFunctor.exteriorPower 𝕜 n).mapAtlasHom f :=
  hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_comp, fiberCLM_comp, fiberCLM_exteriorPowerWedge, fiberCLM_exteriorPowerWedge,
      fiberCLM_tensorHom_monoidal, CoordinateFunctor.fiberCLM_mapAtlasHom,
      CoordinateFunctor.fiberCLM_mapAtlasHom, CoordinateFunctor.fiberCLM_mapAtlasHom,
      CoordinateFunctor.map_exteriorPower, CoordinateFunctor.map_exteriorPower,
      CoordinateFunctor.map_exteriorPower]
    exact exteriorPower.wedgeCoords_comp_kronecker h _

/-! ### Exterior powers of a Whitney sum -/

section WhitneySum

variable (n : ℕ) (A D : FiniteRankAtlas 𝕜 X)

/-- The wedge product `⋀ⁱ A ⊗ ⋀ⁿ⁻ⁱ D ⟶ ⋀ⁿ (A ⊕ D)` of the exterior powers of the two summands of a
Whitney sum. -/
noncomputable def exteriorPowerWhitneySumι (i : Fin (n + 1)) :
    (CoordinateFunctor.exteriorPower 𝕜 i).mapAtlas A ⊗
      (CoordinateFunctor.exteriorPower 𝕜 (n - i)).mapAtlas D ⟶
        (CoordinateFunctor.exteriorPower 𝕜 n).mapAtlas (whitneySum A D) :=
  ((CoordinateFunctor.exteriorPower 𝕜 i).mapAtlasHom (whitneyInl A D) ⊗ₘ
      (CoordinateFunctor.exteriorPower 𝕜 (n - i)).mapAtlasHom (whitneyInr A D)) ≫
    exteriorPowerWedge (whitneySum A D) i (n - i) n (by omega)

/-- On every fibre, `exteriorPowerWhitneySumι n A D i` is the wedge product after the exterior
powers of the two inclusions. -/
@[simp] theorem fiberCLM_exteriorPowerWhitneySumι (i : Fin (n + 1)) (x : X) :
    (exteriorPowerWhitneySumι n A D i).fiberCLM x =
      (exteriorPower.wedgeCoords 𝕜 ((whitneySum A D).rank x) i (n - i) n (by omega)).comp
        ((((whitneyInl A D).fiberCLM x).exteriorPowerCoords i).kronecker
          (((whitneyInr A D).fiberCLM x).exteriorPowerCoords (n - i))) := by
  rw [exteriorPowerWhitneySumι, fiberCLM_comp, fiberCLM_exteriorPowerWedge,
    fiberCLM_tensorHom_monoidal, CoordinateFunctor.fiberCLM_mapAtlasHom,
    CoordinateFunctor.fiberCLM_mapAtlasHom, CoordinateFunctor.map_exteriorPower,
    CoordinateFunctor.map_exteriorPower]
  -- The sides differ only in how the implicit dimensions of the operators are written, as ranks of
  -- exterior powers or as binomial coefficients, which agree by definition.
  rfl

private instance isIso_biproductDesc_exteriorPowerWhitneySumι :
    IsIso (biproduct.desc (exteriorPowerWhitneySumι n A D)) :=
  isIso_biproductDesc_of_bijective _ fun x ↦ by
    have hs : Function.Bijective
        (((whitneyInl A D).fiberCLM x).coprod ((whitneyInr A D).fiberCLM x)) := by
      rw [fiberCLM_whitneyInl_coprod_fiberCLM_whitneyInr]
      exact (whitneySumFiberEquiv A D x).symm.bijective
    simp only [← Hom.fiberCLM_apply, fiberCLM_exteriorPowerWhitneySumι]
    -- This is the coordinate decomposition for the two inclusions, since the fibre of a tensor
    -- product of exterior powers is by definition the coordinate space of its rank.
    exact exteriorPower.bijective_sum_wedgeCoords_kronecker n _ _ hs

/-- **The exterior powers of a Whitney sum**: `⨁ᵢ ⋀ⁱ A ⊗ ⋀ⁿ⁻ⁱ D ≅ ⋀ⁿ (A ⊕ D)`, given on
the `i`th summand by the wedge product. -/
noncomputable def exteriorPowerWhitneySumIso :
    (⨁ fun i : Fin (n + 1) ↦ (CoordinateFunctor.exteriorPower 𝕜 i).mapAtlas A ⊗
      (CoordinateFunctor.exteriorPower 𝕜 (n - i)).mapAtlas D) ≅
        (CoordinateFunctor.exteriorPower 𝕜 n).mapAtlas (whitneySum A D) :=
  asIso (biproduct.desc (exteriorPowerWhitneySumι n A D))

/-- On the `i`th summand, `exteriorPowerWhitneySumIso` is the wedge product
`exteriorPowerWhitneySumι`. -/
@[reassoc (attr := simp)] theorem ι_exteriorPowerWhitneySumIso_hom (i : Fin (n + 1)) :
    biproduct.ι _ i ≫ (exteriorPowerWhitneySumIso n A D).hom = exteriorPowerWhitneySumι n A D i :=
  biproduct.ι_desc _ i

variable {A D} {A' D' : FiniteRankAtlas 𝕜 X}

/-- The wedge products of the exterior powers of two summands are natural in both summands. -/
@[reassoc]
theorem exteriorPowerWhitneySumι_naturality (f : A ⟶ A') (g : D ⟶ D') (i : Fin (n + 1)) :
    ((CoordinateFunctor.exteriorPower 𝕜 i).mapAtlasHom f ⊗ₘ
        (CoordinateFunctor.exteriorPower 𝕜 (n - i)).mapAtlasHom g) ≫
          exteriorPowerWhitneySumι n A' D' i =
      exteriorPowerWhitneySumι n A D i ≫
        (CoordinateFunctor.exteriorPower 𝕜 n).mapAtlasHom (whitneyMap f g) := by
  simp [exteriorPowerWhitneySumι, ← exteriorPowerWedge_naturality,
    ← CoordinateFunctor.mapAtlasHom_comp]

/-- The decomposition `exteriorPowerWhitneySumIso` is natural in both summands. -/
@[reassoc]
theorem exteriorPowerWhitneySumIso_hom_naturality (f : A ⟶ A') (g : D ⟶ D') :
    biproduct.map (fun i : Fin (n + 1) ↦ (CoordinateFunctor.exteriorPower 𝕜 i).mapAtlasHom f ⊗ₘ
        (CoordinateFunctor.exteriorPower 𝕜 (n - i)).mapAtlasHom g) ≫
          (exteriorPowerWhitneySumIso n A' D').hom =
      (exteriorPowerWhitneySumIso n A D).hom ≫
        (CoordinateFunctor.exteriorPower 𝕜 n).mapAtlasHom (whitneyMap f g) :=
  biproduct.hom_ext' _ _ fun i ↦ by
    rw [biproduct.ι_map_assoc, ι_exteriorPowerWhitneySumIso_hom,
      ι_exteriorPowerWhitneySumIso_hom_assoc, exteriorPowerWhitneySumι_naturality]

end WhitneySum

end TauCeti.FiniteRankAtlas
