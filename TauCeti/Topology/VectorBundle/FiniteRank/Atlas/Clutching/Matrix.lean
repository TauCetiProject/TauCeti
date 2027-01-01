/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Stable.BlockSum
public import TauCeti.Topology.Algebra.Group.Connected
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Biproduct
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Existence
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Trivial.Matrix
import Mathlib.Analysis.Complex.Tietze
import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import TauCeti.LinearAlgebra.Matrix.Submatrix.FinAdd
import TauCeti.Topology.TietzeExtension
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Homotopy

/-!
# Bundles clutched by invertible matrices of functions

Let `X` be the pushout of a closed embedding `m : S ⟶ A` into a paracompact normal space and of a
map `g : S ⟶ B` to a regular space, for instance a sphere glued from two discs. An invertible matrix
`u` of size `n` of continuous functions on `S`, with real or complex values, is a clutching datum
for the trivial bundles of rank `n` over `A` and `B`, and so clutches a bundle of rank `n` over `X`
(`TauCeti.FiniteRankAtlas.matrixClutching`), with transition from `A` to `B`.

These bundles are described by matrices. The bundles clutched by `u` and `v` are isomorphic exactly
when `v (a|S) = (b|S) u` for invertible matrices `a` over `A` and `b` over `B`. Block sums clutch
Whitney sums, and `E_u ⊕ E_v ≅ E_{uv} ⊕ 𝕜ⁿ`, since `diag(u, v)` and `diag(uv, 1)` differ by a
product of elementary matrices, which extends to `A`. If `A` is R₁ and `S` is weakly locally
compact, homotopic matrices clutch isomorphic bundles. Every bundle over `X` whose pullbacks to `A`
and `B` are trivial of the same constant rank is clutched by a matrix.

For a pushout in `CompHaus`, `TauCeti.ClutchingFrames` describes when a given vector bundle is
clutched by a matrix, by means of frames.

## Main definitions

* `TauCeti.FiniteRankAtlas.matrixClutchingData`: the clutching datum of an invertible matrix.
* `TauCeti.FiniteRankAtlas.matrixClutching`: the bundle clutched by an invertible matrix.
* `TauCeti.FiniteRankAtlas.matrixClutchingPullbackInlIso` and
  `TauCeti.FiniteRankAtlas.matrixClutchingPullbackInrIso`: its trivializations over the two sides.

## Main results

* `TauCeti.FiniteRankAtlas.pullbackMap_matrixClutchingPullbackInlIso_hom_comp`: the two
  trivializations differ over `S` by the matrix, and
  `TauCeti.FiniteRankAtlas.pullbackMap_matrixClutchingPullbackInlIso_inv_comp`, the same for their
  inverses.
* `TauCeti.FiniteRankAtlas.mulVec_fiberMap_matrixClutchingPullbackInlIso_hom_eq_iff`: the same for
  the coordinates of a vector over a point of `S`.
* `TauCeti.FiniteRankAtlas.nonempty_matrixClutching_iso_matrixClutching_iff`: when two matrices
  clutch isomorphic bundles.
* `TauCeti.FiniteRankAtlas.exists_nonempty_matrixClutching_iso`: bundles that are trivial on the two
  sides are clutched by matrices.
* `TauCeti.FiniteRankAtlas.nonempty_matrixClutching_blockSumGL_iso`: block sums clutch Whitney sums.
* `TauCeti.FiniteRankAtlas.nonempty_matrixClutching_iso_of_joined`: homotopic matrices clutch
  isomorphic bundles, for `A` R₁ and `S` weakly locally compact.
* `TauCeti.FiniteRankAtlas.nonempty_whitneySum_matrixClutching_iso`: `E_u ⊕ E_v ≅ E_{uv} ⊕ 𝕜ⁿ`.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4.
* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §1.2, for clutching functions over
  spheres and the homotopy from `diag(u, v)` to `diag(uv, 1)`.
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits Matrix Topology
open scoped CategoryTheory.Limits.CategoricalPullback

namespace TauCeti.FiniteRankAtlas

universe u v

variable {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B} {i : A ⟶ X} {j : B ⟶ X} {k n : ℕ}

section Data

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]

variable (m g) in
/-- The clutching datum of an invertible matrix `u` of functions on `S`: the trivial bundles of rank
`n` over the two sides, glued by `u`. -/
-- Exposed because the type of the gluing isomorphism depends on the two bundles: the statement of
-- `matrixClutchingData_iso_hom` is type-correct only after unfolding them to trivial bundles.
@[expose] def matrixClutchingData (u : GL (Fin n) C(S, 𝕜)) :
    (pullbackFunctor 𝕜 m.hom) ⊡ (pullbackFunctor 𝕜 g.hom) :=
  -- The pullbacks of trivial bundles are literally trivial bundles (`pullback_trivial`).
  ⟨trivial 𝕜 A (.const A n), trivial 𝕜 B (.const B n), trivialGLIso u⟩

/-- The bundle over `A` in the clutching datum of an invertible matrix is trivial. -/
@[simp] theorem matrixClutchingData_fst (u : GL (Fin n) C(S, 𝕜)) :
    (matrixClutchingData m g u).fst = trivial 𝕜 A (.const A n) := (rfl)

/-- The bundle over `B` in the clutching datum of an invertible matrix is trivial. -/
@[simp] theorem matrixClutchingData_snd (u : GL (Fin n) C(S, 𝕜)) :
    (matrixClutchingData m g u).snd = trivial 𝕜 B (.const B n) := (rfl)

/-- The gluing isomorphism of the clutching datum of `u` is the bundle map of the matrix `u`. -/
theorem matrixClutchingData_iso_hom (u : GL (Fin n) C(S, 𝕜)) :
    (matrixClutchingData m g u).iso.hom = trivialMatrixHom u.val :=
  trivialGLIso_hom u

/-- Matrices `M` and `N` of functions on the two sides intertwine the clutching data of `u` and `v`
exactly when their restrictions to `S` intertwine the matrices `u` and `v`. -/
theorem pullbackMap_trivialMatrixHom_comp_iso_hom_eq_iff {u : GL (Fin k) C(S, 𝕜)}
    {v : GL (Fin n) C(S, 𝕜)} {M : Matrix (Fin n) (Fin k) C(A, 𝕜)}
    {N : Matrix (Fin n) (Fin k) C(B, 𝕜)} :
    (pullbackFunctor 𝕜 m.hom).map (trivialMatrixHom M) ≫ (matrixClutchingData m g v).iso.hom =
        (matrixClutchingData m g u).iso.hom ≫ (pullbackFunctor 𝕜 g.hom).map (trivialMatrixHom N) ↔
      v.val * M.map (·.comp m.hom) = N.map (·.comp g.hom) * u.val := by
  rw [matrixClutchingData_iso_hom, matrixClutchingData_iso_hom,
    ← trivialMatrixHom.injective.eq_iff, trivialMatrixHom_mul, trivialMatrixHom_mul]
  -- The pullbacks of trivial bundles are literally trivial bundles (`pullback_trivial`).
  exact Eq.congr
    (congrArg (· ≫ trivialMatrixHom v.val) <|
      (pullbackFunctor_map ..).trans (pullbackMap_trivialMatrixHom m.hom M))
    (congrArg (trivialMatrixHom u.val ≫ ·) <|
      (pullbackFunctor_map ..).trans (pullbackMap_trivialMatrixHom g.hom N))

/-- The morphism of clutching data given by a constant matrix, one with entries `0` and `1`. -/
private noncomputable def matrixClutchingDataHom {l l' : ℕ} {u : GL (Fin l) C(S, 𝕜)}
    {v : GL (Fin l') C(S, 𝕜)} (r : Fin l' → Fin (k + n)) (c : Fin l → Fin (k + n))
    (h : v.val * (1 : Matrix (Fin (k + n)) _ C(S, 𝕜)).submatrix r c =
      (1 : Matrix (Fin (k + n)) _ C(S, 𝕜)).submatrix r c * u.val) :
    matrixClutchingData m g u ⟶ matrixClutchingData m g v where
  fst := trivialMatrixHom ((1 : Matrix (Fin (k + n)) _ C(A, 𝕜)).submatrix r c)
  snd := trivialMatrixHom ((1 : Matrix (Fin (k + n)) _ C(B, 𝕜)).submatrix r c)
  w := pullbackMap_trivialMatrixHom_comp_iso_hom_eq_iff.2 <| by
    -- By definition `ContinuousMap.compRightAlgHom` is composition.
    have hS {Y : TopCat.{u}} (f : S ⟶ Y) :
        ((1 : Matrix (Fin (k + n)) _ C(Y, 𝕜)).submatrix r c).map (·.comp f.hom) =
          (1 : Matrix (Fin (k + n)) _ C(S, 𝕜)).submatrix r c :=
      map_submatrix_one (ContinuousMap.compRightAlgHom 𝕜 𝕜 f.hom) r c
    rw [hS, hS, h]

end Data

variable {𝕜 : Type v} [RCLike 𝕜]

section Clutching

variable [NormalSpace A] [ParacompactSpace A] [RegularSpace B]
  (sq : IsPushout m g i j) (hm : IsClosedEmbedding m)

/-- **The bundle clutched by an invertible matrix.** The bundle of rank `n` over the pushout `X` of
`m : S ⟶ A` and `g : S ⟶ B` glued from the trivial bundles over `A` and `B` by the invertible matrix
`u` of functions on `S`, which carries coordinates over `A` to coordinates over `B`. -/
noncomputable def matrixClutching (u : GL (Fin n) C(S, 𝕜)) : FiniteRankAtlas 𝕜 X :=
  (clutchingEquivalence 𝕜 sq hm).inverse.obj (matrixClutchingData m g u)

/-- The bundle clutched by `u` corresponds to the clutching datum of `u`. -/
theorem matrixClutching_def (u : GL (Fin n) C(S, 𝕜)) : matrixClutching sq hm u =
    (clutchingEquivalence 𝕜 sq hm).inverse.obj (matrixClutchingData m g u) := (rfl)

/-- The trivialization over `A` of the bundle clutched by an invertible matrix. -/
noncomputable def matrixClutchingPullbackInlIso (u : GL (Fin n) C(S, 𝕜)) :
    (matrixClutching sq hm u).pullback i.hom ≅ trivial 𝕜 A (.const A n) :=
  -- By definition the trivial bundle is the first bundle of the datum (`matrixClutchingData_fst`).
  (clutchingInverseCompPullbackInlIso 𝕜 sq hm).app (matrixClutchingData m g u)

/-- The trivialization over `B` of the bundle clutched by an invertible matrix. -/
noncomputable def matrixClutchingPullbackInrIso (u : GL (Fin n) C(S, 𝕜)) :
    (matrixClutching sq hm u).pullback j.hom ≅ trivial 𝕜 B (.const B n) :=
  -- By definition the trivial bundle is the second bundle of the datum (`matrixClutchingData_snd`).
  (clutchingInverseCompPullbackInrIso 𝕜 sq hm).app (matrixClutchingData m g u)

/-- Over `S`, the matrix `u` carries the trivialization over `A` of the bundle clutched by `u` to
the trivialization over `B`. -/
theorem pullbackMap_matrixClutchingPullbackInlIso_hom_comp (u : GL (Fin n) C(S, 𝕜)) :
    pullbackMap m.hom (matrixClutchingPullbackInlIso sq hm u).hom ≫ trivialMatrixHom u.val =
      (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq).hom.app
          (matrixClutching sq hm u) ≫
        pullbackMap g.hom (matrixClutchingPullbackInrIso sq hm u).hom :=
  -- By definition the trivializations are the components at the datum of `u` of the isomorphisms
  -- `clutchingInverseCompPullbackInlIso` and `clutchingInverseCompPullbackInrIso`. Rewriting is not
  -- available, since their targets are trivial bundles only after unfolding `matrixClutchingData`.
  (congrArg (pullbackMap m.hom (matrixClutchingPullbackInlIso sq hm u).hom ≫ ·)
    (matrixClutchingData_iso_hom u).symm).trans
      (pullbackMap_clutchingInverseCompPullbackInlIso_hom_app_comp sq hm
        (matrixClutchingData m g u))

/-- Over `S`, the matrix `u` carries coordinates over `A` to coordinates over `B`, for the inverses
of the two trivializations of the bundle clutched by `u`. -/
theorem pullbackMap_matrixClutchingPullbackInlIso_inv_comp (u : GL (Fin n) C(S, 𝕜)) :
    pullbackMap m.hom (matrixClutchingPullbackInlIso sq hm u).inv ≫
        (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq).hom.app
          (matrixClutching sq hm u) =
      trivialMatrixHom u.val ≫ pullbackMap g.hom (matrixClutchingPullbackInrIso sq hm u).inv :=
  -- By unification, as for `pullbackMap_matrixClutchingPullbackInlIso_hom_comp`.
  (pullbackMap_clutchingInverseCompPullbackInlIso_inv_app_comp sq hm
    (matrixClutchingData m g u)).trans
      (congrArg (· ≫ pullbackMap g.hom (matrixClutchingPullbackInrIso sq hm u).inv)
        (matrixClutchingData_iso_hom u))

/-- In the two trivializations of the bundle clutched by an invertible matrix `u`, a vector over the
point `s` of the attaching space, read in the two pullbacks, has coordinates that differ by the
matrix `u(s)`. -/
theorem mulVec_fiberMap_matrixClutchingPullbackInlIso_hom_eq_iff (u : GL (Fin n) C(S, 𝕜)) (s : S)
    (v : (matrixClutching sq hm u).Fiber (i (m s)))
    (w : (matrixClutching sq hm u).Fiber (j (g s))) :
    (u : Matrix (Fin n) (Fin n) C(S, 𝕜)).map (· s) *ᵥ
        (matrixClutchingPullbackInlIso sq hm u).hom.fiberMap (m s) v =
      (matrixClutchingPullbackInrIso sq hm u).hom.fiberMap (g s) w ↔
      (⟨i (m s), v⟩ : TotalSpace Unit (matrixClutching sq hm u).Fiber) = ⟨j (g s), w⟩ := by
  let E := matrixClutching sq hm u
  let eA := matrixClutchingPullbackInlIso sq hm u
  let eB := matrixClutchingPullbackInrIso sq hm u
  -- The fibres of pullbacks and of trivial bundles agree with those of `E` and with `𝕜ⁿ` only by
  -- definition, so the formulas below are applied by unification.
  have hv : (⟨i (m s), v⟩ : TotalSpace Unit E.Fiber) = ⟨j (g s), eB.inv.fiberMap (g s)
      ((u : Matrix (Fin n) (Fin n) C(S, 𝕜)).map (· s) *ᵥ eA.hom.fiberMap (m s) v)⟩ :=
    (congrArg (TotalSpace.mk (i (m s)))
      (eA.finiteRankAtlas_fiberMap_hom_inv_id_apply (m s) v).symm).trans <|
    ((pullbackMap_comp_hom_app_eq_iff sq.toCommSq.hom_comp_eq).1
      (pullbackMap_matrixClutchingPullbackInlIso_inv_comp sq hm u) s
        (eA.hom.fiberMap (m s) v)).trans <|
    congrArg (fun x ↦ (⟨j (g s), eB.inv.fiberMap (g s) x⟩ : TotalSpace Unit E.Fiber))
      (LinearMap.congr_fun (fiberMap_trivialMatrixHom u.val s) _)
  refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ (Eq.congr_left hv).symm
  · exact congrArg (TotalSpace.mk (j (g s))) <|
      (congrArg (eB.inv.fiberMap (g s)) h).trans
        (eB.finiteRankAtlas_fiberMap_hom_inv_id_apply (g s) w)
  · rw [← (TotalSpace.mk_inj (E := E.Fiber)).1 h]
    exact (eB.finiteRankAtlas_fiberMap_inv_hom_id_apply (g s) _).symm

/-- A bundle clutched by a matrix of size `n` has rank `n`. -/
@[simp] theorem rank_matrixClutching (u : GL (Fin n) C(S, 𝕜)) :
    (matrixClutching sq hm u).rank = .const X n := by
  have hi := (matrixClutchingPullbackInlIso sq hm u).finiteRankAtlas_rank_eq
  have hj := (matrixClutchingPullbackInrIso sq hm u).finiteRankAtlas_rank_eq
  rw [rank_pullback, rank_trivial] at hi hj
  ext x
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := (TopCat.range_union_range_of_isPushout sq).ge (Set.mem_univ x)
  · simpa using DFunLike.congr_fun hi a
  · simpa using DFunLike.congr_fun hj b

/-- A bundle is clutched by `u` exactly when its clutching datum is that of `u`. -/
theorem nonempty_matrixClutching_iso_iff {u : GL (Fin n) C(S, 𝕜)} {D : FiniteRankAtlas 𝕜 X} :
    Nonempty (matrixClutching sq hm u ≅ D) ↔
      Nonempty (matrixClutchingData m g u ≅ (clutchingEquivalence 𝕜 sq hm).functor.obj D) := by
  rw [matrixClutching_def]
  let e := clutchingEquivalence 𝕜 sq hm
  exact ⟨fun ⟨a⟩ ↦ ⟨(e.counitIso.app _).symm ≪≫ e.functor.mapIso a⟩,
    fun ⟨b⟩ ↦ ⟨e.inverse.mapIso b ≪≫ (e.unitIso.app D).symm⟩⟩

/-- **Change of frames.** Two invertible matrices clutch isomorphic bundles exactly when they differ
by invertible matrices of functions `a` on `A` and `b` on `B`. -/
theorem nonempty_matrixClutching_iso_matrixClutching_iff {u v : GL (Fin n) C(S, 𝕜)} :
    Nonempty (matrixClutching sq hm u ≅ matrixClutching sq hm v) ↔
      ∃ (a : GL (Fin n) C(A, 𝕜)) (b : GL (Fin n) C(B, 𝕜)),
        v * GeneralLinearGroup.map (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom).toRingHom a =
          GeneralLinearGroup.map (ContinuousMap.compRightAlgHom 𝕜 𝕜 g.hom).toRingHom b * u := by
  rw [matrixClutching_def, matrixClutching_def]
  refine (clutchingEquivalence 𝕜 sq hm).fullyFaithfulInverse.isoEquiv.nonempty_congr.symm.trans <|
    CategoricalPullback.nonempty_iso_iff.trans ?_
  -- The entries of `GeneralLinearGroup.map f a` are by definition the images of those of `a`.
  have key (a : GL (Fin n) C(A, 𝕜)) (b : GL (Fin n) C(B, 𝕜)) :=
    (pullbackMap_trivialMatrixHom_comp_iso_hom_eq_iff (m := m) (g := g) (u := u) (v := v)
      (M := a.val) (N := b.val)).trans
      (Units.ext_iff (u := v * GeneralLinearGroup.map (ContinuousMap.compRightAlgHom 𝕜 𝕜
        m.hom).toRingHom a) (v := GeneralLinearGroup.map (ContinuousMap.compRightAlgHom 𝕜 𝕜
          g.hom).toRingHom b * u)).symm
  -- The bundles in the clutching data are literally trivial (`matrixClutchingData_fst` and
  -- `matrixClutchingData_snd`), so `e` and `f` are automorphisms of trivial bundles.
  constructor
  · rintro ⟨e, f, h⟩
    obtain ⟨a, rfl⟩ := trivialGLIso_surjective e
    obtain ⟨b, rfl⟩ := trivialGLIso_surjective f
    rw [trivialGLIso_hom, trivialGLIso_hom] at h
    exact ⟨a, b, (key a b).1 h⟩
  · rintro ⟨a, b, h⟩
    refine ⟨trivialGLIso a, trivialGLIso b, ?_⟩
    rw [trivialGLIso_hom, trivialGLIso_hom]
    exact (key a b).2 h

/-- The bundle clutched by the identity matrix is trivial. -/
theorem nonempty_matrixClutching_one_iso :
    Nonempty (matrixClutching sq hm (1 : GL (Fin n) C(S, 𝕜)) ≅ trivial 𝕜 X (.const X n)) := by
  refine (nonempty_matrixClutching_iso_iff sq hm).2 ?_
  rw [clutchingEquivalence_functor]
  refine CategoricalPullback.nonempty_iso_iff.2 ⟨.refl _, .refl _, ?_⟩
  rw [matrixClutchingData_iso_hom, Units.val_one, trivialMatrixHom_one]
  -- The pullbacks of trivial bundles are literally trivial bundles, so all four maps are
  -- identities of the trivial bundle over `S`.
  have h : (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq).hom.app
      (trivial 𝕜 X (.const X n)) = 𝟙 (trivial 𝕜 S (.const S n)) :=
    (pullbackFunctorCompIsoOfCommSq_hom_app _ _).trans
      (eqToHom_refl (trivial 𝕜 S (.const S n)) rfl)
  exact (congrArg₂ (· ≫ ·) ((pullbackFunctor 𝕜 m.hom).map_id _) h).trans <|
    (congrArg (𝟙 (trivial 𝕜 S (.const S n)) ≫ ·) ((pullbackFunctor 𝕜 g.hom).map_id _)).symm

/-- A bundle whose pullbacks to the two sides are trivial of rank `n` is clutched by an invertible
matrix. -/
theorem exists_nonempty_matrixClutching_iso {D : FiniteRankAtlas 𝕜 X}
    (a : D.pullback i.hom ≅ trivial 𝕜 A (.const A n))
    (b : D.pullback j.hom ≅ trivial 𝕜 B (.const B n)) :
    ∃ u : GL (Fin n) C(S, 𝕜), Nonempty (matrixClutching sq hm u ≅ D) := by
  let P := (CategoricalPullback.patchingFunctor
    (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq)).obj D
  -- The components of `P` are by definition the pullbacks of `D` to the two sides.
  let a' : P.fst ≅ trivial 𝕜 A (.const A n) := a
  let b' : P.snd ≅ trivial 𝕜 B (.const B n) := b
  let φ :=
    ((pullbackFunctor 𝕜 m.hom).mapIso a').symm ≪≫ P.iso ≪≫ (pullbackFunctor 𝕜 g.hom).mapIso b'
  -- The pullbacks of trivial bundles are literally trivial bundles (`pullback_trivial`).
  obtain ⟨u, hu⟩ := trivialGLIso_surjective (𝕜 := 𝕜) (X := S) (n := n) φ
  refine ⟨u, (nonempty_matrixClutching_iso_iff sq hm).2 ?_⟩
  rw [clutchingEquivalence_functor]
  refine CategoricalPullback.nonempty_iso_iff.2 ⟨a'.symm, b'.symm, ?_⟩
  have h : (matrixClutchingData m g u).iso = φ := hu
  have hφ : (pullbackFunctor 𝕜 m.hom).map a'.symm.hom ≫ P.iso.hom =
      φ.hom ≫ (pullbackFunctor 𝕜 g.hom).map b'.symm.hom := by
    simp only [φ, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_inv, Functor.mapIso_hom,
      Category.assoc, Iso.hom_inv_id_map, Category.comp_id]
  rw [h]
  exact hφ

section BlockSum

/-- **Block sums clutch direct sums.** The bundle clutched by `diag(u, v)` is the Whitney sum of the
bundles clutched by `u` and by `v`. -/
theorem nonempty_matrixClutching_blockSumGL_iso (u : GL (Fin k) C(S, 𝕜)) (v : GL (Fin n) C(S, 𝕜)) :
    Nonempty (matrixClutching sq hm (blockSumGL _ (u, v)) ≅
      whitneySum (matrixClutching sq hm u) (matrixClutching sq hm v)) := by
  -- Composites of these morphisms are computed by multiplying matrices on both sides.
  have comp {Y : TopCat.{u}} {l p : ℕ} (r : Fin p → Fin (k + n)) (c : Fin l → Fin (k + n)) :
      trivialMatrixHom ((1 : Matrix (Fin (k + n)) _ C(Y, 𝕜)).submatrix id c) ≫
          trivialMatrixHom ((1 : Matrix (Fin (k + n)) _ C(Y, 𝕜)).submatrix r id) =
        trivialMatrixHom ((1 : Matrix (Fin (k + n)) _ C(Y, 𝕜)).submatrix r c) := by
    rw [← trivialMatrixHom_mul, ← submatrix_mul _ _ _ _ _ Function.bijective_id, one_mul]
  have one {Y : TopCat.{u}} {l : ℕ} {r : Fin l → Fin (k + n)} (hr : Function.Injective r) :
      trivialMatrixHom ((1 : Matrix (Fin (k + n)) _ C(Y, 𝕜)).submatrix id r) ≫
        trivialMatrixHom ((1 : Matrix (Fin (k + n)) _ C(Y, 𝕜)).submatrix r id) = 𝟙 _ := by
    rw [comp, submatrix_one _ hr, trivialMatrixHom_one]
  have zero {Y : TopCat.{u}} {l p : ℕ} {r : Fin p → Fin (k + n)} {c : Fin l → Fin (k + n)}
      (h : (1 : Matrix (Fin (k + n)) _ C(Y, 𝕜)).submatrix r c = 0) :
      trivialMatrixHom ((1 : Matrix (Fin (k + n)) _ C(Y, 𝕜)).submatrix id c) ≫
        trivialMatrixHom ((1 : Matrix (Fin (k + n)) _ C(Y, 𝕜)).submatrix r id) = 0 := by
    rw [comp, h, map_zero]
  have total {Y : TopCat.{u}} :
      trivialMatrixHom ((1 : Matrix (Fin (k + n)) _ C(Y, 𝕜)).submatrix (Fin.castAdd n) id) ≫
            trivialMatrixHom ((1 : Matrix (Fin (k + n)) _ C(Y, 𝕜)).submatrix id (Fin.castAdd n)) +
          trivialMatrixHom ((1 : Matrix (Fin (k + n)) _ C(Y, 𝕜)).submatrix (Fin.natAdd k) id) ≫
            trivialMatrixHom ((1 : Matrix (Fin (k + n)) _ C(Y, 𝕜)).submatrix id (Fin.natAdd k)) =
        𝟙 _ := by
    rw [← trivialMatrixHom_mul, ← trivialMatrixHom_mul, ← map_add,
      submatrix_castAdd_mul_add_submatrix_natAdd_mul, one_mul, trivialMatrixHom_one]
  have hl := Fin.castAdd_injective k n
  have hr := Fin.natAdd_injective n k
  -- The components of `matrixClutchingDataHom` are by definition the bundle maps of the constant
  -- matrices, and composites, identities and zero morphisms are formed componentwise. The
  -- identities above are applied by unification and not by rewriting, since the bundles in the
  -- clutching data agree with the trivial bundles only after unfolding `matrixClutchingData`.
  let b : BinaryBicone (matrixClutchingData m g u) (matrixClutchingData m g v) :=
    { pt := matrixClutchingData m g (blockSumGL _ (u, v))
      fst := matrixClutchingDataHom _ _ (one_submatrix_castAdd_mul_blockSumGL (u, v)).symm
      snd := matrixClutchingDataHom _ _ (one_submatrix_natAdd_mul_blockSumGL (u, v)).symm
      inl := matrixClutchingDataHom _ _ (blockSumGL_mul_one_submatrix_castAdd (u, v))
      inr := matrixClutchingDataHom _ _ (blockSumGL_mul_one_submatrix_natAdd (u, v))
      inl_fst := CategoricalPullback.hom_ext (one hl) (one hl)
      inl_snd := CategoricalPullback.hom_ext (zero one_submatrix_natAdd_castAdd)
        (zero one_submatrix_natAdd_castAdd)
      inr_fst := CategoricalPullback.hom_ext (zero one_submatrix_castAdd_natAdd)
        (zero one_submatrix_castAdd_natAdd)
      inr_snd := CategoricalPullback.hom_ext (one hr) (one hr) }
  have hb : b.IsBilimit := isBinaryBilimitOfTotal b <| CategoricalPullback.hom_ext
    ((CategoricalPullback.add_fst _ _).trans total)
    ((CategoricalPullback.add_snd _ _).trans total)
  let G := (clutchingEquivalence 𝕜 sq hm).inverse
  have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBiproducts G
  exact ⟨G.mapIso (biprod.uniqueUpToIso _ _ hb) ≪≫ G.mapBiprod _ _ ≪≫ biprodIsoWhitneySum _ _⟩

/-- **The rotation isomorphism** `E_u ⊕ E_v ≅ E_{uv} ⊕ 𝕜ⁿ`. For invertible matrices `u` and `v` of
size `n`, the Whitney sum of the bundles clutched by `u` and by `v` is isomorphic to the Whitney sum
of the bundle clutched by `uv` and the trivial bundle of rank `n`. -/
theorem nonempty_whitneySum_matrixClutching_iso (u v : GL (Fin n) C(S, 𝕜)) :
    Nonempty (whitneySum (matrixClutching sq hm u) (matrixClutching sq hm v) ≅
      whitneySum (matrixClutching sq hm (u * v)) (trivial 𝕜 X (.const X n))) := by
  -- By Whitehead's lemma `diag(u, v)` and `diag(uv, 1)` differ by a product of elementary matrices,
  -- which extends to an invertible matrix over `A`.
  obtain ⟨w, -, hw⟩ := RingHom.exists_mem_elementarySubgroup_unitsMap_mapMatrix_eq_fromBlocksGL_inv
    (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom).toRingHom
    (ContinuousMap.surjective_compRightAlgHom_of_isClosedEmbedding 𝕜 hm) v⁻¹
  have h : blockSumGL C(S, 𝕜) (u * v, 1) * GeneralLinearGroup.map
      (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom).toRingHom (finSumFinEquiv.reindexGL _ w) =
        blockSumGL C(S, 𝕜) (u, v) := by
    have hw' : GeneralLinearGroup.map (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom).toRingHom
        (finSumFinEquiv.reindexGL _ w) = blockSumGL C(S, 𝕜) (v⁻¹, v⁻¹⁻¹) := by
      refine Units.ext ?_
      rw [coe_blockSumGL, ← coe_fromBlocksGL, ← hw]
      ext
      simp
    rw [hw', ← map_mul]
    simp
  obtain ⟨e⟩ := nonempty_matrixClutching_blockSumGL_iso sq hm u v
  obtain ⟨f⟩ := nonempty_matrixClutching_blockSumGL_iso sq hm (u * v) 1
  obtain ⟨t⟩ := nonempty_matrixClutching_one_iso (𝕜 := 𝕜) (n := n) sq hm
  obtain ⟨c⟩ := (nonempty_matrixClutching_iso_matrixClutching_iff sq hm).2
    ⟨finSumFinEquiv.reindexGL _ w, 1, by rw [h, map_one, one_mul]⟩
  exact ⟨e.symm ≪≫ c ≪≫ f ≪≫ whitneyMapIso (Iso.refl _) t⟩

end BlockSum

end Clutching

section Homotopy

variable [R1Space A] [ParacompactSpace A] [RegularSpace B]
  (sq : IsPushout m g i j) (hm : IsClosedEmbedding m)

/-- **Homotopic matrices clutch isomorphic bundles**, for `A` R₁ and `S` weakly locally compact. -/
theorem nonempty_matrixClutching_iso_of_joined [WeaklyLocallyCompactSpace S]
    {u v : GL (Fin n) C(S, 𝕜)} (h : Joined u v) :
    Nonempty (matrixClutching sq hm u ≅ matrixClutching sq hm v) := by
  rw [matrixClutching_def, matrixClutching_def]
  -- The gluing isomorphisms of the two data are by definition `trivialGLIso u` and
  -- `trivialGLIso v`, as pullbacks of trivial bundles are literally trivial (`pullback_trivial`).
  exact nonempty_clutchingEquivalence_inverse_obj_iso_of_finiteRankAtlasHomotopic sq hm
    (finiteRankAtlasHomotopic_trivialGLIso h)

/-- For `A` R₁ and `S` compact, matrices that differ by an element of the identity component clutch
isomorphic bundles. -/
theorem nonempty_matrixClutching_iso_of_inv_mul_mem_connectedComponentOfOne [CompactSpace S]
    {u v : GL (Fin n) C(S, 𝕜)}
    (h : u⁻¹ * v ∈ Subgroup.connectedComponentOfOne (GL (Fin n) C(S, 𝕜))) :
    Nonempty (matrixClutching sq hm u ≅ matrixClutching sq hm v) := by
  rw [Subgroup.mem_connectedComponentOfOne_iff_joined] at h
  refine nonempty_matrixClutching_iso_of_joined sq hm ?_
  simpa using h.map (continuous_const.mul continuous_id :
    Continuous fun z : GL (Fin n) C(S, 𝕜) ↦ u * z)

end Homotopy

end TauCeti.FiniteRankAtlas
