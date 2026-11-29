/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.ExteriorPowerCoords
public import TauCeti.Topology.VectorBundle.FiniteRank.CoordinateFunctor
public import TauCeti.Topology.VectorBundle.FiniteRank.Monoidal
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Prod

/-!
# Exterior powers of finite-rank bundle cores

The `j`th exterior power of a finite-rank core `A` of rank `r` is the core of rank `r.choose j`
with the same charts, whose transitions are the `j`th compound matrices of the transitions of `A`
(`ContinuousLinearMap.exteriorPowerCoords`): its fibre is `⋀^j` of the fibre of `A`, read in the
basis of wedges of standard basis vectors. This arises from the
continuous coordinate functor `TauCeti.CoordinateFunctor.exteriorPower 𝕜 j`, so it is a functor

* `FiniteRankBundleCore.exteriorPower B j : FiniteRankBundleCore 𝕜 B ⥤ FiniteRankBundleCore 𝕜 B`,

acting on bundle maps by taking compound matrices of their fibre maps. It sends trivial cores to
trivial cores (`TauCeti.CoordinateFunctor.mapCoreTrivialIso`) and commutes strictly with
pullback (`TauCeti.CoordinateFunctor.functor_comp_pullbackFunctor`).

In low degrees the exterior powers are identified explicitly:

* `FiniteRankBundleCore.exteriorPowerZeroIso`: `⋀^0 A` is the trivial line bundle, and every
  bundle map acts on it as the identity (`exteriorPowerZeroIso_hom_naturality`);
* `FiniteRankBundleCore.exteriorPowerOneNatIso`: `⋀^1` is naturally isomorphic to the identity
  functor;
* `FiniteRankBundleCore.isZero_exteriorPower_obj`: `⋀^j A` is a zero object when `j` exceeds the
  rank of `A`.

In the top degree, the rank `r` of `A`, the exterior power is the determinant line
`FiniteRankBundleCore.det A = ⋀^r A`. It has rank one (`FiniteRankBundleCore.rank_det`), its
coordinate fibre is canonically identified with `𝕜` by `FiniteRankBundleCore.detScalarEquiv`
(with `det_fiber_apply_eq_detScalarEquiv` and `detScalarEquiv_eqToIso_hom_comp_inv`), and its
transitions are multiplication by the determinants of the transitions of `A`
(`FiniteRankBundleCore.coordChange_det`).

Twisting by a line bundle `L`, a core of rank one, multiplies the `j`th exterior power by the
`j`th tensor power of `L`: `FiniteRankBundleCore.exteriorPowerLineTensorIso` identifies
`⋀^j (L ⊗ E)` with `L^⊗j ⊗ ⋀^j E`, naturally in `E`
(`FiniteRankBundleCore.exteriorPowerLineTensorNatIso`). In the charts the transitions of `L` are
multiplication by scalars, and the `j`th compound matrix is homogeneous of degree `j`
(`ContinuousLinearMap.exteriorPowerCoords_smul`), so the isomorphism is a fixed reindexing of
coordinates on every fibre.

These are the bundle operations whose classes form the coefficients of `λ_t(E) = Σ [⋀^j E] tʲ`
in topological K-theory.

## References

* M. F. Atiyah, *K-Theory*, §1.2 and §3.1.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

namespace CoordinateFunctor

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]

/-- The `j`th exterior power of coordinate spaces: `Fin n → 𝕜` is sent to the coordinates
`Fin (n.choose j) → 𝕜` of its `j`th exterior power, and operators to their compound matrices. -/
-- Expose the dimension function so that coordinate spaces of exterior powers reduce.
@[expose]
noncomputable def exteriorPower (j : ℕ) : CoordinateFunctor 𝕜 𝕜 where
  rank n := n.choose j
  map g := g.exteriorPowerCoords j
  continuous_map m n := ContinuousLinearMap.continuous_exteriorPowerCoords j m n
  map_id n := ContinuousLinearMap.exteriorPowerCoords_id j n
  map_comp g f := ContinuousLinearMap.exteriorPowerCoords_comp j g f

@[simp] theorem rank_exteriorPower (j n : ℕ) : (exteriorPower 𝕜 j).rank n = n.choose j := (rfl)

@[simp] theorem map_exteriorPower (j : ℕ) {m n : ℕ} (g : (Fin m → 𝕜) →L[𝕜] (Fin n → 𝕜)) :
    (exteriorPower 𝕜 j).map g = g.exteriorPowerCoords j := (rfl)

end CoordinateFunctor

namespace FiniteRankBundleCore

universe u

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

variable (B : Type u) [TopologicalSpace B]

variable (𝕜) in
/-- The `j`th exterior power of finite-rank bundle cores: a bundle of rank `r` is sent to the
bundle of rank `r.choose j` whose fibres are the `j`th exterior powers of the original fibres. -/
-- Expose the object map so that coordinate spaces of exterior powers reduce.
@[expose]
noncomputable def exteriorPower (j : ℕ) : FiniteRankBundleCore 𝕜 B ⥤ FiniteRankBundleCore 𝕜 B :=
  (CoordinateFunctor.exteriorPower 𝕜 j).functor B

variable {B}

theorem exteriorPower_obj (j : ℕ) (A : FiniteRankBundleCore 𝕜 B) :
    (exteriorPower 𝕜 B j).obj A = (CoordinateFunctor.exteriorPower 𝕜 j).mapCore A := (rfl)

@[simp] theorem rank_exteriorPower_obj (j : ℕ) (A : FiniteRankBundleCore 𝕜 B) :
    ((exteriorPower 𝕜 B j).obj A).rank = A.rank.choose j := (rfl)

@[simp] theorem localTriv_baseSet_exteriorPower_obj (j : ℕ) (A : FiniteRankBundleCore 𝕜 B)
    (i : B) : (((exteriorPower 𝕜 B j).obj A).core.localTriv i).baseSet = A.core.baseSet i := (rfl)

/-- The transitions of an exterior power are the compound matrices of the transitions. -/
@[simp] theorem coordChange_exteriorPower_obj (j : ℕ) (A : FiniteRankBundleCore 𝕜 B)
    (i i' x : B) :
    ((exteriorPower 𝕜 B j).obj A).core.coordChange i i' x =
      (A.core.coordChange i i' x).exteriorPowerCoords j := (rfl)

/-- On every fibre, the exterior power of a bundle map is the compound matrix of its fibre map. -/
@[simp] theorem fiberMap_exteriorPower_map (j : ℕ) {A D : FiniteRankBundleCore 𝕜 B} (f : A ⟶ D)
    (x : B) :
    ((exteriorPower 𝕜 B j).map f).fiberMap x = (f.fiberMap x).exteriorPowerCoords j :=
  CoordinateFunctor.fiberMap_mapHom _ f x

/-! ### Vanishing above the rank -/

/-- An exterior power of degree larger than the rank is a zero object. -/
theorem isZero_exteriorPower_obj {j : ℕ} {A : FiniteRankBundleCore 𝕜 B} (h : A.rank < j) :
    IsZero ((exteriorPower 𝕜 B j).obj A) :=
  isZero_of_rank_eq_zero _ (Nat.choose_eq_zero_of_lt h)

/-! ### Degree zero -/

/-- The bundle map from the degree-zero exterior power to the trivial line bundle, given by
`exteriorPower.piZeroContinuousEquiv` on every fibre. -/
private noncomputable def exteriorPowerZeroHom (A : FiniteRankBundleCore 𝕜 B) :
    (exteriorPower 𝕜 B 0).obj A ⟶ trivial 𝕜 B 1 :=
  constHom (fun _ => Set.subset_univ _)
    (exteriorPower.piZeroContinuousEquiv 𝕜 A.rank :
      (Fin (A.rank.choose 0) → 𝕜) →L[𝕜] (Fin 1 → 𝕜))
    -- The transitions of the trivial core are identities, stated on `Fin 1 → 𝕜`.
    fun _ _ _ _ _ => (exteriorPower.piZeroContinuousEquiv_comp_exteriorPowerCoords _).trans
      (ContinuousLinearMap.id_comp _).symm

private theorem fiberMap_exteriorPowerZeroHom (A : FiniteRankBundleCore 𝕜 B) (x : B) :
    (exteriorPowerZeroHom A).fiberMap x =
      (exteriorPower.piZeroContinuousEquiv 𝕜 A.rank :
        (Fin (A.rank.choose 0) → 𝕜) →L[𝕜] (Fin 1 → 𝕜)) :=
  fiberMap_constHom _ _ _ x

/-- The bundle map from the trivial line bundle to the degree-zero exterior power, given by the
inverse of `exteriorPower.piZeroContinuousEquiv` on every fibre. -/
private noncomputable def exteriorPowerZeroInv (A : FiniteRankBundleCore 𝕜 B) :
    trivial 𝕜 B 1 ⟶ (exteriorPower 𝕜 B 0).obj A where
  operator _ _ := ContinuousMap.const _
    ((exteriorPower.piZeroContinuousEquiv 𝕜 A.rank).symm :
      (Fin 1 → 𝕜) →L[𝕜] (Fin (A.rank.choose 0) → 𝕜))
  compatible _ _ j j' x _ _ _ _ v := by
    -- Every compound matrix of degree zero fixes the image of the inverse equivalence.
    apply (exteriorPower.piZeroContinuousEquiv 𝕜 A.rank).injective
    have h := congrArg (fun T => T ((exteriorPower.piZeroContinuousEquiv 𝕜 A.rank).symm v))
      (exteriorPower.piZeroContinuousEquiv_comp_exteriorPowerCoords (A.core.coordChange j j' x))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
    exact h

private theorem fiberMap_exteriorPowerZeroInv (A : FiniteRankBundleCore 𝕜 B) (x : B) :
    (exteriorPowerZeroInv A).fiberMap x =
      ((exteriorPower.piZeroContinuousEquiv 𝕜 A.rank).symm :
        (Fin 1 → 𝕜) →L[𝕜] (Fin (A.rank.choose 0) → 𝕜)) := by
  rw [VectorBundleCore.CoordinateHom.fiberMap_def]
  rfl

/-- The degree-zero exterior power of a bundle is the trivial line bundle. -/
noncomputable def exteriorPowerZeroIso (A : FiniteRankBundleCore 𝕜 B) :
    (exteriorPower 𝕜 B 0).obj A ≅ trivial 𝕜 B 1 where
  hom := exteriorPowerZeroHom A
  inv := exteriorPowerZeroInv A
  hom_inv_id := hom_ext fun x => by
    rw [fiberMap_comp, fiberMap_exteriorPowerZeroHom, fiberMap_exteriorPowerZeroInv, fiberMap_id]
    exact (exteriorPower.piZeroContinuousEquiv 𝕜 A.rank).coe_symm_comp_coe
  inv_hom_id := hom_ext fun x => by
    rw [fiberMap_comp, fiberMap_exteriorPowerZeroHom, fiberMap_exteriorPowerZeroInv, fiberMap_id]
    exact (exteriorPower.piZeroContinuousEquiv 𝕜 A.rank).coe_comp_coe_symm

@[simp] theorem fiberMap_exteriorPowerZeroIso_hom (A : FiniteRankBundleCore 𝕜 B) (x : B) :
    (exteriorPowerZeroIso A).hom.fiberMap x =
      (exteriorPower.piZeroContinuousEquiv 𝕜 A.rank :
        (Fin (A.rank.choose 0) → 𝕜) →L[𝕜] (Fin 1 → 𝕜)) :=
  fiberMap_exteriorPowerZeroHom A x

@[simp] theorem fiberMap_exteriorPowerZeroIso_inv (A : FiniteRankBundleCore 𝕜 B) (x : B) :
    (exteriorPowerZeroIso A).inv.fiberMap x =
      ((exteriorPower.piZeroContinuousEquiv 𝕜 A.rank).symm :
        (Fin 1 → 𝕜) →L[𝕜] (Fin (A.rank.choose 0) → 𝕜)) :=
  fiberMap_exteriorPowerZeroInv A x

/-- Every bundle map acts as the identity on degree-zero exterior powers. -/
@[reassoc (attr := simp)]
theorem exteriorPowerZeroIso_hom_naturality {A D : FiniteRankBundleCore 𝕜 B} (f : A ⟶ D) :
    (exteriorPower 𝕜 B 0).map f ≫ (exteriorPowerZeroIso D).hom = (exteriorPowerZeroIso A).hom :=
  hom_ext fun x => by
    rw [fiberMap_comp, fiberMap_exteriorPower_map, fiberMap_exteriorPowerZeroIso_hom,
      fiberMap_exteriorPowerZeroIso_hom]
    -- The coordinate models of the exterior powers reduce to `Fin (_.choose 0) → 𝕜`.
    exact exteriorPower.piZeroContinuousEquiv_comp_exteriorPowerCoords _

/-! ### Degree one -/

/-- The degree-one exterior power of a bundle is the bundle itself. -/
noncomputable def exteriorPowerOneIso (A : FiniteRankBundleCore 𝕜 B) :
    (exteriorPower 𝕜 B 1).obj A ≅ A :=
  constIso (fun _ => subset_rfl) (exteriorPower.piOneContinuousEquiv 𝕜 A.rank)
    -- The transitions of the exterior power are compound matrices on `Fin (A.rank.choose 1) → 𝕜`.
    fun _ _ _ _ _ => exteriorPower.piOneContinuousEquiv_comp_exteriorPowerCoords _

@[simp] theorem fiberMap_exteriorPowerOneIso_hom (A : FiniteRankBundleCore 𝕜 B) (x : B) :
    (exteriorPowerOneIso A).hom.fiberMap x =
      (exteriorPower.piOneContinuousEquiv 𝕜 A.rank :
        (Fin (A.rank.choose 1) → 𝕜) →L[𝕜] (Fin A.rank → 𝕜)) :=
  fiberMap_constIso_hom _ _ _ x

@[simp] theorem fiberMap_exteriorPowerOneIso_inv (A : FiniteRankBundleCore 𝕜 B) (x : B) :
    (exteriorPowerOneIso A).inv.fiberMap x =
      ((exteriorPower.piOneContinuousEquiv 𝕜 A.rank).symm :
        (Fin A.rank → 𝕜) →L[𝕜] (Fin (A.rank.choose 1) → 𝕜)) :=
  fiberMap_constIso_inv _ _ _ x

/-- The identification of degree-one exterior powers is natural in bundle maps. -/
@[reassoc]
theorem exteriorPowerOneIso_hom_naturality {A D : FiniteRankBundleCore 𝕜 B} (f : A ⟶ D) :
    (exteriorPower 𝕜 B 1).map f ≫ (exteriorPowerOneIso D).hom =
      (exteriorPowerOneIso A).hom ≫ f :=
  hom_ext fun x => by
    rw [fiberMap_comp, fiberMap_comp, fiberMap_exteriorPower_map,
      fiberMap_exteriorPowerOneIso_hom, fiberMap_exteriorPowerOneIso_hom]
    -- The coordinate models of the exterior powers reduce to `Fin (_.choose 1) → 𝕜`.
    exact exteriorPower.piOneContinuousEquiv_comp_exteriorPowerCoords _

variable (𝕜 B) in
/-- The degree-one exterior power functor is naturally isomorphic to the identity functor. -/
noncomputable def exteriorPowerOneNatIso :
    exteriorPower 𝕜 B 1 ≅ 𝟭 (FiniteRankBundleCore 𝕜 B) :=
  NatIso.ofComponents exteriorPowerOneIso exteriorPowerOneIso_hom_naturality

@[simp] theorem exteriorPowerOneNatIso_app (A : FiniteRankBundleCore 𝕜 B) :
    (exteriorPowerOneNatIso 𝕜 B).app A = exteriorPowerOneIso A := (rfl)

/-! ### The top degree -/

/-- The determinant line of a finite-rank core of rank `r`: its exterior power `⋀^r A` in the top
degree, with fibres the top exterior powers of the fibres of `A`. -/
noncomputable def det (A : FiniteRankBundleCore 𝕜 B) : FiniteRankBundleCore 𝕜 B :=
  (exteriorPower 𝕜 B A.rank).obj A

/-- The determinant line is the exterior power in the degree of the rank. -/
theorem det_def (A : FiniteRankBundleCore 𝕜 B) : A.det = (exteriorPower 𝕜 B A.rank).obj A := (rfl)

/-- The determinant line has rank one. -/
@[simp] theorem rank_det (A : FiniteRankBundleCore 𝕜 B) : A.det.rank = 1 := by
  rw [det_def, rank_exteriorPower_obj, Nat.choose_self]

@[simp] theorem localTriv_baseSet_det (A : FiniteRankBundleCore 𝕜 B) (i : B) :
    (A.det.core.localTriv i).baseSet = A.core.baseSet i := (rfl)

/-- The transitions of the determinant line are multiplication by the determinants of the
transitions of the core. -/
@[simp] theorem coordChange_det (A : FiniteRankBundleCore 𝕜 B) (i i' x : B) :
    A.det.core.coordChange i i' x =
      (A.core.coordChange i i' x).det • ContinuousLinearMap.id 𝕜 (Fin A.det.rank → 𝕜) := by
  rw [det_def, coordChange_exteriorPower_obj]
  exact ContinuousLinearMap.exteriorPowerCoords_self _

/-- Canonical identification of the rank-one coordinate fibre `Fin A.det.rank → 𝕜` of the
determinant line bundle core with the scalar field `𝕜`. -/
noncomputable def detScalarEquiv (A : FiniteRankBundleCore 𝕜 B) :
    (Fin A.det.rank → 𝕜) ≃L[𝕜] 𝕜 :=
  (ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ : Fin 1 ↦ 𝕜) (finCongr A.rank_det)).trans
    (ContinuousLinearEquiv.funUnique (Fin 1) 𝕜 𝕜)

theorem detScalarEquiv_apply (A : FiniteRankBundleCore 𝕜 B) (v : Fin A.det.rank → 𝕜) :
    detScalarEquiv A v = v ⟨0, A.rank_det ▸ Nat.zero_lt_one⟩ := (rfl)

@[simp]
theorem detScalarEquiv_symm_apply (A : FiniteRankBundleCore 𝕜 B) (c : 𝕜) (i : Fin A.det.rank) :
    (detScalarEquiv A).symm c i = c := (rfl)

@[simp]
theorem detScalarEquiv_const (A : FiniteRankBundleCore 𝕜 B) (c : 𝕜) :
    detScalarEquiv A (fun _ ↦ c) = c := (rfl)

/-- Every coordinate vector in the rank-one fibre `Fin A.det.rank → 𝕜` is constant with value
`detScalarEquiv A v`. -/
theorem det_fiber_apply_eq_detScalarEquiv (A : FiniteRankBundleCore 𝕜 B) (v : Fin A.det.rank → 𝕜)
    (i : Fin A.det.rank) :
    v i = detScalarEquiv A v :=
  congrArg v (Fin.ext (Nat.lt_one_iff.mp (A.rank_det ▸ i.isLt)))

/-- Transporting a bundle morphism `g : Z₁ ⟶ Z₂` along equalities `h₁ : A₁.det = Z₁` and
`h₂ : A₂.det = Z₂` scales the `detScalarEquiv` coordinate by `c` whenever `g` scales the
corresponding coordinate by `c`. -/
theorem detScalarEquiv_eqToIso_hom_comp_inv {A₁ A₂ Z₁ Z₂ : FiniteRankBundleCore 𝕜 B}
    (h₁ : A₁.det = Z₁) (h₂ : A₂.det = Z₂) (g : Z₁ ⟶ Z₂) (x : B)
    (w : Fin A₁.det.rank → 𝕜) (c : 𝕜)
    (hg : ∀ (u : Fin Z₁.rank → 𝕜) (j₁ : Fin Z₁.rank) (j₂ : Fin Z₂.rank),
      j₁.val = j₂.val → g.fiberMap x u j₂ = c * u j₁) :
    detScalarEquiv A₂ (((eqToIso h₁).hom ≫ g ≫ (eqToIso h₂).inv).fiberMap x w) =
      c * detScalarEquiv A₁ w :=
  (detScalarEquiv_apply A₂ _).trans <|
    (fiberMap_eqToIso_hom_comp_inv_apply h₁ h₂ g x w _).trans <|
      (hg (w ∘ Fin.cast (congrArg rank h₁).symm)
        (Fin.cast (congrArg rank h₁) ⟨0, A₁.rank_det ▸ Nat.zero_lt_one⟩)
        (Fin.cast (congrArg rank h₂) ⟨0, A₂.rank_det ▸ Nat.zero_lt_one⟩) rfl).trans <|
        congrArg (c * ·) ((congrArg w (Fin.ext rfl)).trans (detScalarEquiv_apply A₁ w).symm)

/-- The determinant core of a bundle has transition scalar equal to the determinant of the
bundle transition in the preferred charts, independent of the coordinate equivalence `e`. -/
theorem coordChange_det_ofBundle {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {r : ℕ} (e : F ≃L[𝕜] (Fin r → 𝕜)) (E : B → Type*)
    [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (Bundle.TotalSpace F E)]
    [FiberBundle F E] [VectorBundle 𝕜 F E] (i i' x : B) :
    (ofBundle 𝕜 e E).det.core.coordChange i i' x =
      ((trivializationAt F E i).coordChangeL 𝕜
        (trivializationAt F E i') x : F →L[𝕜] F).det •
        ContinuousLinearMap.id 𝕜 _ := by
  rw [coordChange_det, coordChange_ofBundle]
  congr 1
  have hconj : ((e.toContinuousLinearMap.comp
      (((trivializationAt F E i).coordChangeL 𝕜 (trivializationAt F E i') x : F →L[𝕜] F).comp
        e.symm.toContinuousLinearMap) : (Fin r → 𝕜) →L[𝕜] (Fin r → 𝕜)) :
        (Fin r → 𝕜) →ₗ[𝕜] (Fin r → 𝕜)) =
      e.toLinearEquiv.conj
        (((trivializationAt F E i).coordChangeL 𝕜 (trivializationAt F E i') x : F →L[𝕜] F) :
          F →ₗ[𝕜] F) := by
    ext v k
    simp [LinearEquiv.conj_apply]
  rw [ContinuousLinearMap.det, hconj]
  exact LinearMap.det_conj _ e.toLinearEquiv

/-! ### Twisting by a line bundle -/

section LineTensor

open MonoidalCategory ContinuousLinearMap ContinuousLinearEquiv

/-- For a line bundle `L`, the fibres of `⋀^j (L ⊗ E)` and `L^⊗j ⊗ ⋀^j E` have the same
dimension. -/
theorem choose_rank_mul_rank_of_rank_eq_one {L : FiniteRankBundleCore 𝕜 B} (hL : L.rank = 1)
    (E : FiniteRankBundleCore 𝕜 B) (j : ℕ) :
    (L.rank * E.rank).choose j = (tensorPow L j).rank * E.rank.choose j := by
  rw [rank_tensorPow_of_rank_eq_one hL, hL, one_mul, one_mul]

variable (j : ℕ) (L : FiniteRankBundleCore 𝕜 B)

/-- For a line bundle `L`, the `j`th exterior power of `L ⊗ E` is `L^⊗j ⊗ ⋀^j E`. On every fibre
the isomorphism reindexes the coordinates of the two spaces, both of dimension
`E.rank.choose j`: in the charts the transition maps of `L` are multiplication by scalars `c`, and
the `j`th compound matrix of `c • g` is `c ^ j` times the compound matrix of `g`. -/
noncomputable def exteriorPowerLineTensorIso (hL : L.rank = 1) (E : FiniteRankBundleCore 𝕜 B) :
    (exteriorPower 𝕜 B j).obj (L ⊗ E) ≅ tensorPow L j ⊗ (exteriorPower 𝕜 B j).obj E :=
  constIso (fun i ↦ Set.inter_subset_inter_left _ (baseSet_subset_baseSet_tensorPow L i j))
    (piCongrLeft 𝕜 (fun _ ↦ 𝕜) (finCongr (choose_rank_mul_rank_of_rank_eq_one hL E j)))
    fun i i' x _ _ ↦ by
      let : Unique (Fin L.rank) := ⟨⟨⟨0, by omega⟩⟩, fun k ↦ Fin.ext (by omega)⟩
      obtain ⟨c, hc⟩ : ∃ c : 𝕜, L.core.coordChange i i' x =
          c • ContinuousLinearMap.id 𝕜 (Fin L.rank → 𝕜) :=
        ⟨_, (L.core.coordChange i i' x).eq_smul_id_of_unique⟩
      simp only [coordChange_exteriorPower_obj, coordChange_tensorObj,
        coordChange_tensorPow_of_eq_smul_id L hc j, hc]
      exact piCongrLeft_comp_exteriorPowerCoords_kronecker j hL
        (rank_tensorPow_of_rank_eq_one hL j) _ _ _ _

@[simp] theorem fiberMap_exteriorPowerLineTensorIso_hom (hL : L.rank = 1)
    (E : FiniteRankBundleCore 𝕜 B) (x : B) :
    (exteriorPowerLineTensorIso j L hL E).hom.fiberMap x =
      ContinuousLinearEquiv.toContinuousLinearMap (piCongrLeft 𝕜 (fun _ ↦ 𝕜)
        (finCongr (choose_rank_mul_rank_of_rank_eq_one hL E j))) :=
  fiberMap_constIso_hom _ _ _ x

@[simp] theorem fiberMap_exteriorPowerLineTensorIso_inv (hL : L.rank = 1)
    (E : FiniteRankBundleCore 𝕜 B) (x : B) :
    (exteriorPowerLineTensorIso j L hL E).inv.fiberMap x =
      ContinuousLinearEquiv.toContinuousLinearMap (piCongrLeft 𝕜 (fun _ ↦ 𝕜)
        (finCongr (choose_rank_mul_rank_of_rank_eq_one hL E j).symm)) :=
  (fiberMap_constIso_inv _ _ _ x).trans (congrArg _ (piCongrLeft_finCongr_symm _))

/-- The identification `⋀^j (L ⊗ E) ≅ L^⊗j ⊗ ⋀^j E` is natural in `E`. -/
@[reassoc]
theorem exteriorPowerLineTensorIso_hom_naturality (hL : L.rank = 1)
    {E E' : FiniteRankBundleCore 𝕜 B} (f : E ⟶ E') :
    (exteriorPower 𝕜 B j).map (L ◁ f) ≫ (exteriorPowerLineTensorIso j L hL E').hom =
      (exteriorPowerLineTensorIso j L hL E).hom ≫ tensorPow L j ◁ (exteriorPower 𝕜 B j).map f :=
  hom_ext fun x ↦ by
    have h := piCongrLeft_comp_exteriorPowerCoords_kronecker j hL
      (rank_tensorPow_of_rank_eq_one hL j) 1 (f.fiberMap x)
      (choose_rank_mul_rank_of_rank_eq_one hL E j) (choose_rank_mul_rank_of_rank_eq_one hL E' j)
    simp only [one_smul, one_pow] at h
    simp only [fiberMap_comp, fiberMap_exteriorPower_map, fiberMap_whiskerLeft,
      fiberMap_exteriorPowerLineTensorIso_hom]
    exact h

/-- For a line bundle `L`, the functors `E ↦ ⋀^j (L ⊗ E)` and `E ↦ L^⊗j ⊗ ⋀^j E` are naturally
isomorphic. -/
noncomputable def exteriorPowerLineTensorNatIso (hL : L.rank = 1) :
    tensorLeft L ⋙ exteriorPower 𝕜 B j ≅ exteriorPower 𝕜 B j ⋙ tensorLeft (tensorPow L j) :=
  NatIso.ofComponents (exteriorPowerLineTensorIso j L hL)
    (exteriorPowerLineTensorIso_hom_naturality j L hL)

@[simp] theorem exteriorPowerLineTensorNatIso_app (hL : L.rank = 1)
    (E : FiniteRankBundleCore 𝕜 B) :
    (exteriorPowerLineTensorNatIso j L hL).app E = exteriorPowerLineTensorIso j L hL E := (rfl)

end LineTensor

/-! ### Pullback -/

section Pullback

variable {X : Type*} [TopologicalSpace X]

/-- Pulling back commutes strictly with exterior powers of finite-rank cores. -/
@[simp] theorem pullback_exteriorPower_obj (j : ℕ) (A : FiniteRankBundleCore 𝕜 B) (f : C(X, B)) :
    ((exteriorPower 𝕜 B j).obj A).pullback f = (exteriorPower 𝕜 X j).obj (A.pullback f) := (rfl)

/-- Pulling back commutes with the action of exterior powers on bundle maps. -/
@[simp] theorem pullbackMap_exteriorPower_map (j : ℕ) {A D : FiniteRankBundleCore 𝕜 B}
    (a : A ⟶ D) (f : C(X, B)) :
    pullbackMap ((exteriorPower 𝕜 B j).map a) f =
      (exteriorPower 𝕜 X j).map (pullbackMap a f) :=
  ((CoordinateFunctor.exteriorPower 𝕜 j).mapHom_pullbackMap a f).symm

/-- Exterior powers commute strictly with pullback as functors. -/
theorem exteriorPower_comp_pullbackFunctor (j : ℕ) (f : C(X, B)) :
    exteriorPower 𝕜 B j ⋙ pullbackFunctor f = pullbackFunctor f ⋙ exteriorPower 𝕜 X j :=
  (CoordinateFunctor.exteriorPower 𝕜 j).functor_comp_pullbackFunctor f

@[simp] theorem pullbackMap_exteriorPowerZeroIso_hom (A : FiniteRankBundleCore 𝕜 B)
    (f : C(X, B)) :
    pullbackMap (exteriorPowerZeroIso A).hom f = (exteriorPowerZeroIso (A.pullback f)).hom :=
  hom_ext fun x => by
    simp only [fiberMap_pullbackMap, fiberMap_exteriorPowerZeroIso_hom]
    -- `((exteriorPower 𝕜 B 0).obj A).pullback f` and `(trivial 𝕜 B 1).pullback f` coincide with
    -- `(exteriorPower 𝕜 X 0).obj (A.pullback f)` and `trivial 𝕜 X 1` at default transparency.
    exact (fiberMap_exteriorPowerZeroIso_hom (A.pullback f) x).symm

@[simp] theorem pullbackMap_exteriorPowerZeroIso_inv (A : FiniteRankBundleCore 𝕜 B)
    (f : C(X, B)) :
    pullbackMap (exteriorPowerZeroIso A).inv f = (exteriorPowerZeroIso (A.pullback f)).inv :=
  hom_ext fun x => by
    simp only [fiberMap_pullbackMap, fiberMap_exteriorPowerZeroIso_inv]
    exact (fiberMap_exteriorPowerZeroIso_inv (A.pullback f) x).symm

@[simp] theorem pullbackMap_exteriorPowerOneIso_hom (A : FiniteRankBundleCore 𝕜 B)
    (f : C(X, B)) :
    pullbackMap (exteriorPowerOneIso A).hom f = (exteriorPowerOneIso (A.pullback f)).hom :=
  pullbackMap_constIso_hom _ _ _ f

@[simp] theorem pullbackMap_exteriorPowerOneIso_inv (A : FiniteRankBundleCore 𝕜 B)
    (f : C(X, B)) :
    pullbackMap (exteriorPowerOneIso A).inv f = (exteriorPowerOneIso (A.pullback f)).inv :=
  pullbackMap_constIso_inv _ _ _ f

/-- Pulling back commutes strictly with forming the determinant line of a finite-rank core. -/
@[simp] theorem pullback_det (A : FiniteRankBundleCore 𝕜 B) (f : C(X, B)) :
    A.det.pullback f = (A.pullback f).det := (rfl)

end Pullback

end FiniteRankBundleCore
end TauCeti
