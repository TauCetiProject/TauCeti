/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Tensor
public import TauCeti.Topology.VectorBundle.FiberCast
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The symmetric monoidal category of variable-rank bundle atlases

The tensor product `FiniteRankAtlas.tensor`, with the trivial line bundle `trivial 𝕜 X 1` as unit,
makes `FiniteRankAtlas 𝕜 X` a symmetric monoidal category in which the tensor product of bundle
maps is additive in each variable (`MonoidalPreadditive`). The structure isomorphisms are actual
bundle isomorphisms, given on every fibre by the Kronecker coordinate isomorphisms:

* the associator `(A ⊗ D) ⊗ C ≅ A ⊗ (D ⊗ C)` is `ContinuousLinearEquiv.kroneckerAssoc`;
* the unitors `𝟙 ⊗ A ≅ A` and `A ⊗ 𝟙 ≅ A` are `ContinuousLinearEquiv.kroneckerLid` and
  `ContinuousLinearEquiv.kroneckerRid`;
* the braiding `A ⊗ D ≅ D ⊗ A` is the coordinate swap `ContinuousLinearEquiv.kroneckerComm`.

These coordinate isomorphisms intertwine Kronecker products, so near each point they are given in
the charts at that point by a single matrix, and `FiniteRankAtlas.isoOfChart` makes them bundle
isomorphisms. Naturality and the coherence laws hold fibrewise as the corresponding identities of
the Kronecker coordinate isomorphisms.

With the Whitney-sum biproducts this is the structure from which the split Grothendieck group of
bundles inherits a commutative ring structure (`TauCeti.SplitK0.instCommRing`). The base is an
arbitrary topological space, the ranks need not be bounded, and the scalar field need not be
complete.

## Main definitions

* `FiniteRankAtlas.tensorComm`: the braiding `A ⊗ D ≅ D ⊗ A`.

## Main results

* `FiniteRankAtlas.instMonoidalCategory`, `FiniteRankAtlas.instSymmetricCategory` and
  `FiniteRankAtlas.instMonoidalPreadditive`: the symmetric monoidal preadditive structure.
* `FiniteRankAtlas.instMonoidalPullbackFunctor`: pullback along a continuous map is a monoidal
  functor, with tensor comparison `FiniteRankAtlas.pullbackTensorIso`
  (`FiniteRankAtlas.pullbackFunctor_μ`).
* `FiniteRankAtlas.isMonoidal_pullbackFunctorCompIsoOfCommSq_hom`: the identification of the two
  ways of pulling bundles back along a commutative square is monoidal.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.2.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton (1974), §3.
-/

public section

open CategoryTheory MonoidalCategory Filter Topology
open scoped MonoidalCategory

namespace TauCeti.FiniteRankAtlas

open ContinuousLinearEquiv ContinuousLinearMap

universe u v w

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

/-- The tensor product of atlases, with the trivial line bundle as unit. The associator and the
unitors are the bundle isomorphisms given on every fibre by the Kronecker coordinate isomorphisms.
-/
noncomputable instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (FiniteRankAtlas 𝕜 X) where
  tensorObj := tensor
  whiskerLeft A _ _ g := tensorHom (𝟙 A) g
  whiskerRight f D := tensorHom f (𝟙 D)
  tensorHom := tensorHom
  tensorUnit := trivial 𝕜 X 1
  associator A D C :=
    isoOfChart (fun x ↦ kroneckerAssoc 𝕜 (A.rank x) (D.rank x) (C.rank x)) fun z ↦ by
      filter_upwards [A.rank.isLocallyConstant.eventually_eq z,
        D.rank.isLocallyConstant.eventually_eq z, C.rank.isLocallyConstant.eventually_eq z]
        with x hA hD hC
      rw [chartCLM_tensor A (tensor D C) hA (congrArg₂ (· * ·) hD hC), chartCLM_tensor D C hD hC,
        chartCLM_tensor (tensor A D) C (congrArg₂ (· * ·) hA hD) hC, chartCLM_tensor A D hA hD]
      exact (kroneckerAssoc_comp_kronecker _ _ _).symm
  leftUnitor A := isoOfChart (fun x ↦ kroneckerLid 𝕜 (A.rank x)) fun z ↦ by
    filter_upwards [A.rank.isLocallyConstant.eventually_eq z] with x hA
    exact (kroneckerLid_comp_kronecker (A.chartCLM z x)).symm.trans <| congrArg _ <|
      ((chartCLM_tensor (z := z) (x := x) (trivial 𝕜 X 1) A rfl hA).trans
        (congrArg (fun T ↦ T.kronecker (A.chartCLM z x)) (chartCLM_trivial_one z x))).symm
  rightUnitor A := isoOfChart (fun x ↦ kroneckerRid 𝕜 (A.rank x)) fun z ↦ by
    filter_upwards [A.rank.isLocallyConstant.eventually_eq z] with x hA
    exact (kroneckerRid_comp_kronecker (A.chartCLM z x)).symm.trans <| congrArg _ <|
      ((chartCLM_tensor (z := z) (x := x) A (trivial 𝕜 X 1) hA rfl).trans
        (congrArg (fun T ↦ (A.chartCLM z x).kronecker T) (chartCLM_trivial_one z x))).symm

variable {A A' D D' : FiniteRankAtlas 𝕜 X}

/-- The monoidal tensor product of atlases is `FiniteRankAtlas.tensor`. -/
theorem tensorObj_def (A D : FiniteRankAtlas 𝕜 X) : A ⊗ D = tensor A D := (rfl)

/-- The tensor unit is the trivial line bundle `trivial 𝕜 X 1`. -/
theorem tensorUnit_def : 𝟙_ (FiniteRankAtlas 𝕜 X) = trivial 𝕜 X 1 := (rfl)

/-- The rank of a tensor product is the product of the ranks. -/
@[simp] theorem rank_tensorObj (A D : FiniteRankAtlas 𝕜 X) : (A ⊗ D).rank = A.rank * D.rank := by
  rw [tensorObj_def, rank_tensor]

/-- The tensor unit is the trivial line bundle, of constant rank one. -/
@[simp] theorem rank_tensorUnit : (𝟙_ (FiniteRankAtlas 𝕜 X)).rank = 1 := by
  rw [tensorUnit_def, rank_trivial]

/-- The pullback of the trivial line bundle is the trivial line bundle. -/
@[simp] theorem pullback_tensorUnit {Y : Type w} [TopologicalSpace Y] (f : C(X, Y)) :
    (𝟙_ (FiniteRankAtlas 𝕜 Y)).pullback f = 𝟙_ (FiniteRankAtlas 𝕜 X) :=
  (rfl)

/-- On the trivial line bundle, the identification of the fibres over two equal points is the
identity of `𝕜¹`. -/
@[simp]
theorem fiberCast_tensorUnit {a b : X} (h : a = b) (w : (𝟙_ (FiniteRankAtlas 𝕜 X)).Fiber a) :
    fiberCast (R := 𝕜) (E := (𝟙_ (FiniteRankAtlas 𝕜 X)).Fiber) h w = w := by
  subst h
  rw [fiberCast_rfl]
  rfl

/-- On a tensor product, the identification of the fibres over two equal points, after a Kronecker
product, is the Kronecker product of the identifications of the fibres of the two factors. -/
theorem fiberCast_comp_kronecker {c a b : X} (h : a = b) (u : A.Fiber c →L[𝕜] A.Fiber a)
    (w : D.Fiber c →L[𝕜] D.Fiber a) :
    (fiberCast (R := 𝕜) (E := (A ⊗ D).Fiber) h : (A ⊗ D).Fiber a →L[𝕜] (A ⊗ D).Fiber b).comp
        (u.kronecker w) =
      ((fiberCast (R := 𝕜) (E := A.Fiber) h : A.Fiber a →L[𝕜] A.Fiber b).comp u).kronecker
        ((fiberCast (R := 𝕜) (E := D.Fiber) h : D.Fiber a →L[𝕜] D.Fiber b).comp w) := by
  subst h
  simp only [fiberCast_rfl, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_comp]

/-- The monoidal tensor product of bundle maps is the Kronecker product on every fibre. -/
-- `fiberCLM_tensorHom` for the notation `f ⊗ₘ g`, which `simp` and `rw` do not unfold to
-- `tensorHom f g`.
@[simp] theorem fiberCLM_tensorHom_monoidal (f : A ⟶ A') (g : D ⟶ D') (x : X) :
    (f ⊗ₘ g).fiberCLM x = (f.fiberCLM x).kronecker (g.fiberCLM x) :=
  fiberCLM_tensorHom f g x

/-- Whiskering on the left is the Kronecker product with the identity of the left fibre. -/
@[simp] theorem fiberCLM_whiskerLeft (A : FiniteRankAtlas 𝕜 X) (g : D ⟶ D') (x : X) :
    (A ◁ g).fiberCLM x = (ContinuousLinearMap.id 𝕜 (A.Fiber x)).kronecker (g.fiberCLM x) :=
  (fiberCLM_tensorHom (𝟙 A) g x).trans (by rw [fiberCLM_id])

/-- Whiskering on the right is the Kronecker product with the identity of the right fibre. -/
@[simp] theorem fiberCLM_whiskerRight (f : A ⟶ A') (D : FiniteRankAtlas 𝕜 X) (x : X) :
    (f ▷ D).fiberCLM x = (f.fiberCLM x).kronecker (ContinuousLinearMap.id 𝕜 (D.Fiber x)) :=
  (fiberCLM_tensorHom f (𝟙 D) x).trans (by rw [fiberCLM_id])

/-- The associator is `kroneckerAssoc` on every fibre. -/
@[simp] theorem fiberCLM_associator_hom (A D C : FiniteRankAtlas 𝕜 X) (x : X) :
    (α_ A D C).hom.fiberCLM x =
      (kroneckerAssoc 𝕜 (A.rank x) (D.rank x) (C.rank x)).toContinuousLinearMap :=
  fiberCLM_isoOfChart_hom _ _ x

/-- The inverse associator is the inverse of `kroneckerAssoc` on every fibre. -/
@[simp] theorem fiberCLM_associator_inv (A D C : FiniteRankAtlas 𝕜 X) (x : X) :
    (α_ A D C).inv.fiberCLM x =
      (kroneckerAssoc 𝕜 (A.rank x) (D.rank x) (C.rank x)).symm.toContinuousLinearMap :=
  fiberCLM_isoOfChart_inv _ _ x

/-- The left unitor is `kroneckerLid` on every fibre. -/
@[simp] theorem fiberCLM_leftUnitor_hom (A : FiniteRankAtlas 𝕜 X) (x : X) :
    (λ_ A).hom.fiberCLM x = (kroneckerLid 𝕜 (A.rank x)).toContinuousLinearMap :=
  fiberCLM_isoOfChart_hom _ _ x

/-- The inverse left unitor is the inverse of `kroneckerLid` on every fibre. -/
@[simp] theorem fiberCLM_leftUnitor_inv (A : FiniteRankAtlas 𝕜 X) (x : X) :
    (λ_ A).inv.fiberCLM x = (kroneckerLid 𝕜 (A.rank x)).symm.toContinuousLinearMap :=
  fiberCLM_isoOfChart_inv _ _ x

/-- The right unitor is `kroneckerRid` on every fibre. -/
@[simp] theorem fiberCLM_rightUnitor_hom (A : FiniteRankAtlas 𝕜 X) (x : X) :
    (ρ_ A).hom.fiberCLM x = (kroneckerRid 𝕜 (A.rank x)).toContinuousLinearMap :=
  fiberCLM_isoOfChart_hom _ _ x

/-- The inverse right unitor is the inverse of `kroneckerRid` on every fibre. -/
@[simp] theorem fiberCLM_rightUnitor_inv (A : FiniteRankAtlas 𝕜 X) (x : X) :
    (ρ_ A).inv.fiberCLM x = (kroneckerRid 𝕜 (A.rank x)).symm.toContinuousLinearMap :=
  fiberCLM_isoOfChart_inv _ _ x

/-- Variable-rank atlases form a monoidal category under the tensor product. The coherence laws
hold fibrewise as the coherence laws of the Kronecker coordinate isomorphisms. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (FiniteRankAtlas 𝕜 X) :=
  .ofTensorHom (id_tensorHom_id := id_tensorHom_id) (id_tensorHom := fun _ _ _ _ ↦ rfl)
    (tensorHom_id := fun _ _ ↦ rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ ↦ tensorHom_comp_tensorHom f₁ g₁ f₂ g₂)
    (associator_naturality := fun f g h ↦ hom_ext_fiberCLM fun x ↦ by
      simp only [fiberCLM_comp, fiberCLM_tensorHom_monoidal, fiberCLM_associator_hom]
      exact kroneckerAssoc_comp_kronecker _ _ _)
    (leftUnitor_naturality := fun f ↦ hom_ext_fiberCLM fun x ↦ by
      simp only [fiberCLM_comp, fiberCLM_tensorHom_monoidal, fiberCLM_id, fiberCLM_leftUnitor_hom]
      exact kroneckerLid_comp_kronecker _)
    (rightUnitor_naturality := fun f ↦ hom_ext_fiberCLM fun x ↦ by
      simp only [fiberCLM_comp, fiberCLM_tensorHom_monoidal, fiberCLM_id,
        fiberCLM_rightUnitor_hom]
      exact kroneckerRid_comp_kronecker _)
    (pentagon := fun A D C E ↦ hom_ext_fiberCLM fun x ↦ by
      simp only [fiberCLM_comp, fiberCLM_tensorHom_monoidal, fiberCLM_id, fiberCLM_associator_hom]
      exact kroneckerAssoc_pentagon _ _ _ _)
    (triangle := fun A D ↦ hom_ext_fiberCLM fun x ↦ by
      simp only [fiberCLM_comp, fiberCLM_tensorHom_monoidal, fiberCLM_id, fiberCLM_associator_hom,
        fiberCLM_leftUnitor_hom, fiberCLM_rightUnitor_hom]
      exact kroneckerAssoc_triangle _ _)

/-- The tensor product of bundle maps is additive in each variable. -/
instance instMonoidalPreadditive : MonoidalPreadditive (FiniteRankAtlas 𝕜 X) where
  whiskerLeft_zero := tensorHom_zero _
  zero_whiskerRight := zero_tensorHom _
  whiskerLeft_add _ _ := tensorHom_add _ _ _
  add_whiskerRight _ _ := add_tensorHom _ _ _

/-- The braiding `A ⊗ D ≅ D ⊗ A` of atlases, the coordinate swap `kroneckerComm` on every
fibre. -/
noncomputable def tensorComm (A D : FiniteRankAtlas 𝕜 X) : A ⊗ D ≅ D ⊗ A :=
  isoOfChart (fun x ↦ kroneckerComm 𝕜 (A.rank x) (D.rank x)) fun z ↦ by
    filter_upwards [A.rank.isLocallyConstant.eventually_eq z,
      D.rank.isLocallyConstant.eventually_eq z] with x hA hD
    exact (congrArg (fun T ↦ T.comp (kroneckerComm 𝕜 (A.rank x) (D.rank x) :
        (Fin (A.rank x * D.rank x) → 𝕜) →L[𝕜] Fin (D.rank x * A.rank x) → 𝕜))
      (chartCLM_tensor (z := z) (x := x) D A hD hA)).trans <|
      (kroneckerComm_comp_kronecker (A.chartCLM z x) (D.chartCLM z x)).symm.trans <|
        congrArg _ (chartCLM_tensor (z := z) (x := x) A D hA hD).symm

/-- The braiding is the coordinate swap `kroneckerComm` on every fibre. -/
@[simp] theorem fiberCLM_tensorComm_hom (A D : FiniteRankAtlas 𝕜 X) (x : X) :
    (tensorComm A D).hom.fiberCLM x =
      (kroneckerComm 𝕜 (A.rank x) (D.rank x)).toContinuousLinearMap :=
  fiberCLM_isoOfChart_hom _ _ x

/-- The inverse braiding is the coordinate swap back on every fibre. -/
@[simp] theorem fiberCLM_tensorComm_inv (A D : FiniteRankAtlas 𝕜 X) (x : X) :
    (tensorComm A D).inv.fiberCLM x =
      (kroneckerComm 𝕜 (D.rank x) (A.rank x)).toContinuousLinearMap := by
  rw [← kroneckerComm_symm]
  exact fiberCLM_isoOfChart_inv _ _ x

/-- The braiding `tensorComm` makes the monoidal category of atlases symmetric. -/
noncomputable instance instSymmetricCategory : SymmetricCategory (FiniteRankAtlas 𝕜 X) where
  braiding := tensorComm
  braiding_naturality_right A _ _ g := hom_ext_fiberCLM fun x ↦ by
    simp only [fiberCLM_comp, fiberCLM_whiskerLeft, fiberCLM_whiskerRight,
      fiberCLM_tensorComm_hom]
    exact kroneckerComm_comp_kronecker _ _
  braiding_naturality_left f D := hom_ext_fiberCLM fun x ↦ by
    simp only [fiberCLM_comp, fiberCLM_whiskerLeft, fiberCLM_whiskerRight,
      fiberCLM_tensorComm_hom]
    exact kroneckerComm_comp_kronecker _ _
  hexagon_forward A D C := hom_ext_fiberCLM fun x ↦ by
    simp only [fiberCLM_comp, fiberCLM_whiskerLeft, fiberCLM_whiskerRight,
      fiberCLM_associator_hom, fiberCLM_tensorComm_hom]
    exact kroneckerComm_hexagon_forward _ _ _
  hexagon_reverse A D C := hom_ext_fiberCLM fun x ↦ by
    simp only [fiberCLM_comp, fiberCLM_whiskerLeft, fiberCLM_whiskerRight,
      fiberCLM_associator_inv, fiberCLM_tensorComm_hom]
    exact kroneckerComm_hexagon_reverse _ _ _
  symmetry A D := hom_ext_fiberCLM fun x ↦ by
    rw [fiberCLM_comp, fiberCLM_tensorComm_hom, fiberCLM_tensorComm_hom, fiberCLM_id,
      ← kroneckerComm_symm]
    exact (kroneckerComm 𝕜 (A.rank x) (D.rank x)).coe_symm_comp_coe

/-- The monoidal braiding is `tensorComm`. -/
theorem braiding_eq_tensorComm (A D : FiniteRankAtlas 𝕜 X) : β_ A D = tensorComm A D := (rfl)

section Pullback

variable {Y : Type w} [TopologicalSpace Y] (f : C(X, Y))

-- The coherence laws of the pullback functor state its action and comparison maps with the
-- objects written as `(pullbackFunctor 𝕜 f).obj A`. These agree with `A.pullback f` only after
-- unfolding the functor, which `simp` does not do inside implicit arguments, so the fibre maps
-- are restated in that form here.
private theorem fiberCLM_pullbackFunctor_map {A B : FiniteRankAtlas 𝕜 Y} (g : A ⟶ B) (x : X) :
    ((pullbackFunctor 𝕜 f).map g).fiberCLM x = g.fiberCLM (f x) :=
  fiberCLM_pullbackMap f g x

private theorem fiberCLM_pullbackFunctor_εIso_hom (x : X) :
    (Iso.hom (X := 𝟙_ (FiniteRankAtlas 𝕜 X)) (Y := (pullbackFunctor 𝕜 f).obj (𝟙_ _))
      (Iso.refl _)).fiberCLM x = ContinuousLinearMap.id 𝕜 _ :=
  fiberCLM_id _ x

private theorem fiberCLM_pullbackFunctor_μIso_hom (A D : FiniteRankAtlas 𝕜 Y) (x : X) :
    (Iso.hom (X := (pullbackFunctor 𝕜 f).obj A ⊗ (pullbackFunctor 𝕜 f).obj D)
      (Y := (pullbackFunctor 𝕜 f).obj (A ⊗ D)) (pullbackTensorIso f A D)).fiberCLM x =
      ContinuousLinearMap.id 𝕜 _ :=
  fiberCLM_pullbackTensorIso_hom f A D x

/-- Pullback of variable-rank atlases is a monoidal functor. The unit comparison is the identity,
since the trivial line bundle pulls back to itself, and the tensor comparison is
`pullbackTensorIso`; both are the identity on every fibre, so the coherence laws hold fibrewise. -/
noncomputable instance instMonoidalPullbackFunctor : (pullbackFunctor 𝕜 f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := pullbackTensorIso f
      -- In each law the two fibre maps agree after unfolding the pullback functor, which `rw` and
      -- `simp` cannot do inside the fibre types, so the identity comparisons and the Kronecker
      -- products of identities are cancelled by `comp_id`, `id_comp` and `id_kronecker_id`
      -- applied up to that unfolding.
      μIso_hom_natural_left g D := hom_ext_fiberCLM fun x ↦ by
        simp only [fiberCLM_comp, fiberCLM_whiskerRight, fiberCLM_pullbackFunctor_map,
          fiberCLM_pullbackFunctor_μIso_hom]
        exact (ContinuousLinearMap.id_comp _).trans (ContinuousLinearMap.comp_id _).symm
      μIso_hom_natural_right A g := hom_ext_fiberCLM fun x ↦ by
        simp only [fiberCLM_comp, fiberCLM_whiskerLeft, fiberCLM_pullbackFunctor_map,
          fiberCLM_pullbackFunctor_μIso_hom]
        exact (ContinuousLinearMap.id_comp _).trans (ContinuousLinearMap.comp_id _).symm
      associativity A D C := hom_ext_fiberCLM fun x ↦ by
        simp only [fiberCLM_comp, fiberCLM_whiskerLeft, fiberCLM_whiskerRight,
          fiberCLM_associator_hom, fiberCLM_pullbackFunctor_map,
          fiberCLM_pullbackFunctor_μIso_hom]
        exact ContinuousLinearMap.ext fun v ↦ (congrArg (kroneckerAssoc 𝕜 _ _ _)
          (DFunLike.congr_fun ContinuousLinearMap.id_kronecker_id v)).trans
          (DFunLike.congr_fun ContinuousLinearMap.id_kronecker_id _).symm
      left_unitality A := hom_ext_fiberCLM fun x ↦ by
        simp only [fiberCLM_comp, fiberCLM_whiskerRight, fiberCLM_leftUnitor_hom,
          fiberCLM_pullbackFunctor_map, fiberCLM_pullbackFunctor_μIso_hom,
          fiberCLM_pullbackFunctor_εIso_hom]
        exact ContinuousLinearMap.ext fun v ↦ congrArg (kroneckerLid 𝕜 _)
          (DFunLike.congr_fun ContinuousLinearMap.id_kronecker_id v).symm
      right_unitality A := hom_ext_fiberCLM fun x ↦ by
        simp only [fiberCLM_comp, fiberCLM_whiskerLeft, fiberCLM_rightUnitor_hom,
          fiberCLM_pullbackFunctor_map, fiberCLM_pullbackFunctor_μIso_hom,
          fiberCLM_pullbackFunctor_εIso_hom]
        exact ContinuousLinearMap.ext fun v ↦ congrArg (kroneckerRid 𝕜 _)
          (DFunLike.congr_fun ContinuousLinearMap.id_kronecker_id v).symm }

/-- The unit comparison of the pullback functor is the identity. -/
@[simp] theorem pullbackFunctor_ε : Functor.LaxMonoidal.ε (pullbackFunctor 𝕜 f) = 𝟙 _ := (rfl)

/-- The inverse unit comparison of the pullback functor is the identity. -/
@[simp] theorem pullbackFunctor_η : Functor.OplaxMonoidal.η (pullbackFunctor 𝕜 f) = 𝟙 _ := (rfl)

/-- The tensor comparison of the pullback functor is `pullbackTensorIso`. -/
@[simp] theorem pullbackFunctor_μ (A D : FiniteRankAtlas 𝕜 Y) :
    Functor.LaxMonoidal.μ (pullbackFunctor 𝕜 f) A D = (pullbackTensorIso f A D).hom := (rfl)

/-- The inverse tensor comparison of the pullback functor is the inverse of
`pullbackTensorIso`. -/
@[simp] theorem pullbackFunctor_δ (A D : FiniteRankAtlas 𝕜 Y) :
    Functor.OplaxMonoidal.δ (pullbackFunctor 𝕜 f) A D = (pullbackTensorIso f A D).inv := (rfl)

end Pullback

section CommSq

variable {S Y T : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace T]
  {m : C(S, X)} {g : C(S, Y)} {i : C(X, T)} {j : C(Y, T)}

/-- The tensor comparison of an iterated pullback is that of the pullback along the composite. -/
theorem pullbackFunctor_comp_μ (D D' : FiniteRankAtlas 𝕜 T) :
    Functor.LaxMonoidal.μ (pullbackFunctor 𝕜 i ⋙ pullbackFunctor 𝕜 m) D D' =
      (pullbackTensorIso (i.comp m) D D').hom := by
  rw [Functor.LaxMonoidal.comp_μ, pullbackFunctor_μ, pullbackFunctor_μ]
  refine hom_ext_fiberCLM fun s ↦ ?_
  -- All three comparisons are identities, on fibres that agree after unfolding `pullback`.
  refine (fiberCLM_comp _ _ s).trans ?_
  refine (congrArg₂ ContinuousLinearMap.comp ((fiberCLM_pullbackMap m _ s).trans
    (fiberCLM_pullbackTensorIso_hom i D D' (m s)))
      (fiberCLM_pullbackTensorIso_hom m (D.pullback i) (D'.pullback i) s)).trans ?_
  exact (ContinuousLinearMap.id_comp _).trans
    (fiberCLM_pullbackTensorIso_hom (i.comp m) D D' s).symm

/-- The unit comparison of an iterated pullback is the identity of the trivial line bundle. -/
theorem pullbackFunctor_comp_ε :
    Functor.LaxMonoidal.ε (pullbackFunctor 𝕜 i ⋙ pullbackFunctor 𝕜 m) =
      𝟙 (𝟙_ (FiniteRankAtlas 𝕜 S)) := by
  rw [Functor.LaxMonoidal.comp_ε, pullbackFunctor_ε, pullbackFunctor_ε]
  -- The pullbacks of the trivial line bundle are literally equal (`pullback_tensorUnit`).
  exact (Category.id_comp _).trans ((pullbackFunctor 𝕜 m).map_id _)

/-- The tensor comparisons for pullbacks along equal maps agree. -/
theorem pullbackTensorIso_hom_comp_eqToHom {f f' : C(S, T)} (h : f = f')
    (D D' : FiniteRankAtlas 𝕜 T) :
    (pullbackTensorIso f D D').hom ≫ eqToHom (congrArg (D ⊗ D').pullback h) =
      (eqToHom (congrArg D.pullback h) ⊗ₘ eqToHom (congrArg D'.pullback h)) ≫
        (pullbackTensorIso f' D D').hom := by
  subst h
  simp only [eqToHom_refl, MonoidalCategory.id_tensorHom_id]
  -- The product `⊗` is `tensor` by definition (`tensorObj_def`), so the identity laws are applied
  -- by unification.
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The identification of the two ways of pulling bundles back along a commutative square is
compatible with tensor products. -/
instance isMonoidal_pullbackFunctorCompIsoOfCommSq_hom (h : i.comp m = j.comp g) :
    NatTrans.IsMonoidal (pullbackFunctorCompIsoOfCommSq 𝕜 h).hom where
  unit := by
    rw [pullbackFunctor_comp_ε, pullbackFunctor_comp_ε, pullbackFunctorCompIsoOfCommSq_hom_app]
    -- The pullbacks of the trivial line bundle are literally equal (`pullback_tensorUnit`).
    exact (Category.id_comp _).trans (eqToHom_refl (𝟙_ (FiniteRankAtlas 𝕜 S)) rfl)
  tensor D D' := by
    rw [pullbackFunctor_comp_μ, pullbackFunctor_comp_μ]
    simp only [pullbackFunctorCompIsoOfCommSq_hom_app]
    -- The iterated pullbacks are literally the pullbacks along the composites (`pullback_comp`).
    exact pullbackTensorIso_hom_comp_eqToHom h D D'

end CommSq

end TauCeti.FiniteRankAtlas
