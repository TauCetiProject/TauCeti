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
import TauCeti.Analysis.Matrix.GeneralLinearGroup.IdentityComponent
import TauCeti.Data.Fin.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.StableComponent.Basic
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
Whitney sums. If `A` is R₁, homotopic matrices clutch isomorphic bundles, and the homotopy from
`diag(u, v)` to `diag(uv, 1)` for compact `S` gives `E_u ⊕ E_v ≅ E_{uv} ⊕ 𝕜ⁿ`. Every bundle over `X`
whose pullbacks to `A` and `B` are trivial of the same constant rank is clutched by a matrix.

For a pushout in `CompHaus`, `TauCeti.ClutchingFrames` describes when a given vector bundle is
clutched by a matrix, by means of frames.

## Main definitions

* `TauCeti.FiniteRankAtlas.matrixClutchingData`: the clutching datum of an invertible matrix.
* `TauCeti.FiniteRankAtlas.matrixClutching`: the bundle clutched by an invertible matrix.

## Main results

* `TauCeti.FiniteRankAtlas.nonempty_matrixClutching_iso_matrixClutching_iff`: when two matrices
  clutch isomorphic bundles.
* `TauCeti.FiniteRankAtlas.exists_nonempty_matrixClutching_iso`: bundles that are trivial on the two
  sides are clutched by matrices.
* `TauCeti.FiniteRankAtlas.nonempty_matrixClutching_blockSumGL_iso`: block sums clutch Whitney sums.
* `TauCeti.FiniteRankAtlas.nonempty_matrixClutching_iso_of_joined`: homotopic matrices clutch
  isomorphic bundles.
* `TauCeti.FiniteRankAtlas.nonempty_whitneySum_matrixClutching_iso`: `E_u ⊕ E_v ≅ E_{uv} ⊕ 𝕜ⁿ`.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4.
* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §1.2, for clutching functions over
  spheres and the homotopy from `diag(u, v)` to `diag(uv, 1)`.
-/

public section

open CategoryTheory CategoryTheory.Limits Matrix Topology
open scoped CategoryTheory.Limits.CategoricalPullback

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [RCLike 𝕜] {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B}
  {i : A ⟶ X} {j : B ⟶ X} {k n : ℕ}

variable (m g) in
/-- The clutching datum of an invertible matrix `u` of functions on `S`: the trivial bundles of rank
`n` over the two sides, glued by `u`. -/
@[expose] def matrixClutchingData (u : GL (Fin n) C(S, 𝕜)) :
    (pullbackFunctor 𝕜 m.hom) ⊡ (pullbackFunctor 𝕜 g.hom) :=
  -- The pullbacks of trivial bundles are literally trivial bundles (`pullback_trivial`).
  ⟨trivial 𝕜 A (.const A n), trivial 𝕜 B (.const B n), trivialGLIso u⟩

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

/-- A bundle clutched by a matrix of size `n` has rank `n`. -/
@[simp] theorem rank_matrixClutching (u : GL (Fin n) C(S, 𝕜)) :
    (matrixClutching sq hm u).rank = .const X n := by
  have hi := ((clutchingInverseCompPullbackInlIso 𝕜 sq hm).app
    (matrixClutchingData m g u)).finiteRankAtlas_rank_eq
  have hj := ((clutchingInverseCompPullbackInrIso 𝕜 sq hm).app
    (matrixClutchingData m g u)).finiteRankAtlas_rank_eq
  ext x
  -- The rank of a pullback is by definition the composite with the rank.
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := (TopCat.range_union_range_of_isPushout sq).ge (Set.mem_univ x)
  · exact congrArg (fun r : LocallyConstant A ℕ ↦ r a) hi
  · exact congrArg (fun r : LocallyConstant B ℕ ↦ r b) hj

/-- A bundle is clutched by `u` exactly when its clutching datum is that of `u`. -/
theorem nonempty_matrixClutching_iso_iff {u : GL (Fin n) C(S, 𝕜)} {D : FiniteRankAtlas 𝕜 X} :
    Nonempty (matrixClutching sq hm u ≅ D) ↔
      Nonempty (matrixClutchingData m g u ≅ (clutchingEquivalence 𝕜 sq hm).functor.obj D) :=
  let e := clutchingEquivalence 𝕜 sq hm
  ⟨fun ⟨a⟩ ↦ ⟨(e.counitIso.app _).symm ≪≫ e.functor.mapIso a⟩,
    fun ⟨b⟩ ↦ ⟨e.inverse.mapIso b ≪≫ (e.unitIso.app D).symm⟩⟩

/-- **Change of frames.** Two invertible matrices clutch isomorphic bundles exactly when they differ
by invertible matrices of functions `a` on `A` and `b` on `B`. -/
theorem nonempty_matrixClutching_iso_matrixClutching_iff {u v : GL (Fin n) C(S, 𝕜)} :
    Nonempty (matrixClutching sq hm u ≅ matrixClutching sq hm v) ↔
      ∃ (a : GL (Fin n) C(A, 𝕜)) (b : GL (Fin n) C(B, 𝕜)),
        v * GeneralLinearGroup.map (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom).toRingHom a =
          GeneralLinearGroup.map (ContinuousMap.compRightAlgHom 𝕜 𝕜 g.hom).toRingHom b * u := by
  refine (clutchingEquivalence 𝕜 sq hm).fullyFaithfulInverse.isoEquiv.nonempty_congr.symm.trans <|
    CategoricalPullback.nonempty_iso_iff.trans ?_
  have key (a : GL (Fin n) C(A, 𝕜)) (b : GL (Fin n) C(B, 𝕜)) :=
    (pullbackMap_trivialMatrixHom_comp_iso_hom_eq_iff (m := m) (g := g) (u := u) (v := v)
      (M := a.val) (N := b.val)).trans
      (Units.ext_iff (u := v * GeneralLinearGroup.map (ContinuousMap.compRightAlgHom 𝕜 𝕜
        m.hom).toRingHom a) (v := GeneralLinearGroup.map (ContinuousMap.compRightAlgHom 𝕜 𝕜
          g.hom).toRingHom b * u)).symm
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
  let α : (pullbackFunctor 𝕜 m.hom).obj P.fst ≅ (pullbackFunctor 𝕜 m.hom).obj _ :=
    (pullbackFunctor 𝕜 m.hom).mapIso a
  let β : (pullbackFunctor 𝕜 g.hom).obj P.snd ≅ (pullbackFunctor 𝕜 g.hom).obj _ :=
    (pullbackFunctor 𝕜 g.hom).mapIso b
  -- The pullbacks of trivial bundles are literally trivial bundles (`pullback_trivial`).
  obtain ⟨u, hu⟩ := trivialGLIso_surjective (𝕜 := 𝕜) (X := S) (n := n) (α.symm ≪≫ P.iso ≪≫ β)
  refine ⟨u, (nonempty_matrixClutching_iso_iff sq hm).2 ?_⟩
  rw [clutchingEquivalence_functor]
  refine CategoricalPullback.nonempty_iso_iff.2 ⟨a.symm, b.symm, ?_⟩
  have h : (matrixClutchingData m g u).iso = α.symm ≪≫ P.iso ≪≫ β := hu
  rw [h]
  -- `α` and `β` are the pullbacks of `a` and `b`, so their inverses are the pullbacks of `a.symm`
  -- and `b.symm`.
  change α.inv ≫ P.iso.hom = (α.inv ≫ P.iso.hom ≫ β.hom) ≫ β.inv
  simp

section BlockSum

/-- The columns and the rows of the identity matrix of size `k + n` indexed by each of the two
blocks intertwine a block sum with its blocks. -/
private theorem blockSumGL_mul_one_submatrix {R : Type*} [Ring R]
    (u : GL (Fin k) R) (v : GL (Fin n) R) :
    (blockSumGL R (u, v)).val * (1 : Matrix (Fin (k + n)) _ R).submatrix id (Fin.castAdd n) =
        (1 : Matrix (Fin (k + n)) _ R).submatrix id (Fin.castAdd n) * u.val ∧
      (blockSumGL R (u, v)).val * (1 : Matrix (Fin (k + n)) _ R).submatrix id (Fin.natAdd k) =
        (1 : Matrix (Fin (k + n)) _ R).submatrix id (Fin.natAdd k) * v.val ∧
      u.val * (1 : Matrix (Fin (k + n)) _ R).submatrix (Fin.castAdd n) id =
        (1 : Matrix (Fin (k + n)) _ R).submatrix (Fin.castAdd n) id * (blockSumGL R (u, v)).val ∧
      v.val * (1 : Matrix (Fin (k + n)) _ R).submatrix (Fin.natAdd k) id =
        (1 : Matrix (Fin (k + n)) _ R).submatrix (Fin.natAdd k) id * (blockSumGL R (u, v)).val := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a b
  · induction a using Fin.addCases <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.natAdd_ne_castAdd]
  · induction a using Fin.addCases <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.castAdd_ne_natAdd]
  · induction b using Fin.addCases <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.castAdd_ne_natAdd]
  · induction b using Fin.addCases <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.natAdd_ne_castAdd]

/-- The columns and rows of the identity matrix of size `k + n` indexed by the two blocks are the
inclusions and projections of a direct sum. -/
private theorem one_submatrix_mul_one_submatrix {R : Type*} [Ring R] (k n : ℕ) :
    let I : Matrix (Fin (k + n)) (Fin (k + n)) R := 1
    I.submatrix (Fin.castAdd n) id * I.submatrix id (Fin.castAdd n) = 1 ∧
      I.submatrix (Fin.natAdd k) id * I.submatrix id (Fin.castAdd n) = 0 ∧
      I.submatrix (Fin.castAdd n) id * I.submatrix id (Fin.natAdd k) = 0 ∧
      I.submatrix (Fin.natAdd k) id * I.submatrix id (Fin.natAdd k) = 1 ∧
      I.submatrix id (Fin.castAdd n) * I.submatrix (Fin.castAdd n) id +
        I.submatrix id (Fin.natAdd k) * I.submatrix (Fin.natAdd k) id = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext a b
  · simp [Matrix.mul_apply, Matrix.one_apply]
  · simp [Matrix.mul_apply, Matrix.one_apply, Fin.natAdd_ne_castAdd]
  · simp [Matrix.mul_apply, Matrix.one_apply, Fin.castAdd_ne_natAdd]
  · simp [Matrix.mul_apply, Matrix.one_apply]
  · induction a using Fin.addCases <;> induction b using Fin.addCases <;>
      simp [Matrix.mul_apply, Matrix.one_apply, Fin.castAdd_ne_natAdd, Fin.natAdd_ne_castAdd]

/-- The morphism of clutching data given by a constant matrix, one with entries `0` and `1`. -/
private noncomputable def matrixClutchingDataHom {l l' : ℕ} {u : GL (Fin l) C(S, 𝕜)}
    {v : GL (Fin l') C(S, 𝕜)} (r : Fin l' → Fin (k + n)) (c : Fin l → Fin (k + n))
    (h : v.val * (1 : Matrix (Fin (k + n)) _ C(S, 𝕜)).submatrix r c =
      (1 : Matrix (Fin (k + n)) _ C(S, 𝕜)).submatrix r c * u.val) :
    matrixClutchingData m g u ⟶ matrixClutchingData m g v where
  fst := trivialMatrixHom ((1 : Matrix (Fin (k + n)) _ C(A, 𝕜)).submatrix r c)
  snd := trivialMatrixHom ((1 : Matrix (Fin (k + n)) _ C(B, 𝕜)).submatrix r c)
  w := pullbackMap_trivialMatrixHom_comp_iso_hom_eq_iff.2 <| by
    have hS {Y : TopCat.{u}} (f : S ⟶ Y) :
        ((1 : Matrix (Fin (k + n)) _ C(Y, 𝕜)).submatrix r c).map (·.comp f.hom) =
          (1 : Matrix (Fin (k + n)) _ C(S, 𝕜)).submatrix r c := by
      ext a b
      by_cases hab : r a = c b <;> simp [Matrix.one_apply, hab]
    rw [hS, hS, h]

/-- **Block sums clutch direct sums.** The bundle clutched by `diag(u, v)` is the Whitney sum of the
bundles clutched by `u` and by `v`. -/
theorem nonempty_matrixClutching_blockSumGL_iso (u : GL (Fin k) C(S, 𝕜)) (v : GL (Fin n) C(S, 𝕜)) :
    Nonempty (matrixClutching sq hm (blockSumGL _ (u, v)) ≅
      whitneySum (matrixClutching sq hm u) (matrixClutching sq hm v)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := blockSumGL_mul_one_submatrix u v
  -- Composites of these morphisms are computed by multiplying matrices on both sides.
  have hA := one_submatrix_mul_one_submatrix (R := C(A, 𝕜)) k n
  have hB := one_submatrix_mul_one_submatrix (R := C(B, 𝕜)) k n
  have one {Y : TopCat.{u}} {l p : ℕ} {M : Matrix (Fin l) (Fin p) C(Y, 𝕜)}
      {N : Matrix (Fin p) (Fin l) C(Y, 𝕜)} (h : M * N = 1) :
      trivialMatrixHom N ≫ trivialMatrixHom M = 𝟙 _ := by
    rw [← trivialMatrixHom_mul, h, trivialMatrixHom_one]
  have zero {Y : TopCat.{u}} {l p q : ℕ} {M : Matrix (Fin l) (Fin p) C(Y, 𝕜)}
      {N : Matrix (Fin p) (Fin q) C(Y, 𝕜)} (h : M * N = 0) :
      trivialMatrixHom N ≫ trivialMatrixHom M = 0 := by
    rw [← trivialMatrixHom_mul, h, map_zero]
  have total {Y : TopCat.{u}} {M : Matrix (Fin (k + n)) (Fin k) C(Y, 𝕜)}
      {N : Matrix (Fin k) (Fin (k + n)) C(Y, 𝕜)} {M' : Matrix (Fin (k + n)) (Fin n) C(Y, 𝕜)}
      {N' : Matrix (Fin n) (Fin (k + n)) C(Y, 𝕜)} (h : M * N + M' * N' = 1) :
      trivialMatrixHom N ≫ trivialMatrixHom M + trivialMatrixHom N' ≫ trivialMatrixHom M' =
        𝟙 _ := by
    rw [← trivialMatrixHom_mul, ← trivialMatrixHom_mul, ← map_add, h, trivialMatrixHom_one]
  let b : BinaryBicone (matrixClutchingData m g u) (matrixClutchingData m g v) :=
    { pt := matrixClutchingData m g (blockSumGL _ (u, v))
      fst := matrixClutchingDataHom _ _ h₃
      snd := matrixClutchingDataHom _ _ h₄
      inl := matrixClutchingDataHom _ _ h₁
      inr := matrixClutchingDataHom _ _ h₂
      inl_fst := CategoricalPullback.hom_ext (one hA.1) (one hB.1)
      inl_snd := CategoricalPullback.hom_ext (zero hA.2.1) (zero hB.2.1)
      inr_fst := CategoricalPullback.hom_ext (zero hA.2.2.1) (zero hB.2.2.1)
      inr_snd := CategoricalPullback.hom_ext (one hA.2.2.2.1) (one hB.2.2.2.1) }
  have hb : b.IsBilimit := isBinaryBilimitOfTotal b <| CategoricalPullback.hom_ext
    ((CategoricalPullback.add_fst _ _).trans (total hA.2.2.2.2))
    ((CategoricalPullback.add_snd _ _).trans (total hB.2.2.2.2))
  let G := (clutchingEquivalence 𝕜 sq hm).inverse
  have : PreservesBinaryBiproducts G := preservesBinaryBiproducts_of_preservesBiproducts G
  exact ⟨G.mapIso (biprod.uniqueUpToIso _ _ hb) ≪≫ G.mapBiprod _ _ ≪≫ biprodIsoWhitneySum _ _⟩

end BlockSum

end Clutching

section Homotopy

variable [R1Space A] [ParacompactSpace A] [RegularSpace B]
  (sq : IsPushout m g i j) (hm : IsClosedEmbedding m)

/-- **Homotopic matrices clutch isomorphic bundles.** -/
theorem nonempty_matrixClutching_iso_of_joined [LocallyCompactSpace S] {u v : GL (Fin n) C(S, 𝕜)}
    (h : Joined u v) : Nonempty (matrixClutching sq hm u ≅ matrixClutching sq hm v) :=
  nonempty_clutchingEquivalence_inverse_obj_iso_of_finiteRankAtlasHomotopic sq hm
    (finiteRankAtlasHomotopic_trivialGLIso h)

/-- Matrices that differ by an element of the identity component clutch isomorphic bundles. -/
theorem nonempty_matrixClutching_iso_of_inv_mul_mem_connectedComponentOfOne [CompactSpace S]
    {u v : GL (Fin n) C(S, 𝕜)}
    (h : u⁻¹ * v ∈ Subgroup.connectedComponentOfOne (GL (Fin n) C(S, 𝕜))) :
    Nonempty (matrixClutching sq hm u ≅ matrixClutching sq hm v) := by
  have : R1Space S := hm.isInducing.r1Space
  rw [Subgroup.mem_connectedComponentOfOne_iff_joined] at h
  refine nonempty_matrixClutching_iso_of_joined sq hm ?_
  simpa using h.map (continuous_const.mul continuous_id :
    Continuous fun z : GL (Fin n) C(S, 𝕜) ↦ u * z)

/-- **The rotation homotopy.** The Whitney sum of the bundles clutched by `u` and by `v` is the
Whitney sum of the bundle clutched by `uv` and a trivial bundle: `diag(u, v)` and `diag(uv, 1)` are
homotopic. -/
theorem nonempty_whitneySum_matrixClutching_iso [CompactSpace S] (u v : GL (Fin n) C(S, 𝕜)) :
    Nonempty (whitneySum (matrixClutching sq hm u) (matrixClutching sq hm v) ≅
      whitneySum (matrixClutching sq hm (u * v)) (trivial 𝕜 X (.const X n))) := by
  obtain ⟨e⟩ := nonempty_matrixClutching_blockSumGL_iso sq hm u v
  obtain ⟨f⟩ := nonempty_matrixClutching_blockSumGL_iso sq hm (u * v) 1
  obtain ⟨t⟩ := nonempty_matrixClutching_one_iso (𝕜 := 𝕜) (n := n) sq hm
  obtain ⟨h⟩ := nonempty_matrixClutching_iso_of_inv_mul_mem_connectedComponentOfOne sq hm
    (inv_blockSumGL_mul_blockSumGL_mem_connectedComponentOfOne u v)
  exact ⟨e.symm ≪≫ h.symm ≪≫ f ≪≫ whitneyMapIso (Iso.refl _) t⟩

end Homotopy

end TauCeti.FiniteRankAtlas
