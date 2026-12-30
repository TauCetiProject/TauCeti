/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Monoidal
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Kronecker
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Matrix
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Monoidal
import TauCeti.CategoryTheory.CommSq

/-!
# Clutching and tensor products of vector bundles

Let `X` be the pushout of a closed embedding `m : S ⟶ A` into a paracompact normal space and of a
map `g : S ⟶ B` to a regular space. Clutching data for real or complex bundles over `X` have a
tensor product, formed on each side and on the isomorphisms over `S`, and the equivalence
`TauCeti.FiniteRankAtlas.clutchingEquivalence` between bundles over `X` and clutching data is
monoidal in both directions. In matrices, the bundle clutched by the Kronecker product of two
invertible matrices `u` and `v` is the tensor product of the bundles clutched by `u` and by `v`
(`TauCeti.FiniteRankAtlas.nonempty_matrixClutching_kroneckerHom_iso`). In particular the tensor
product of two clutched line bundles is clutched by the product of their clutching functions
(`TauCeti.FiniteRankAtlas.nonempty_matrixClutching_mul_iso_tensor`).

## Main results

* `TauCeti.FiniteRankAtlas.monoidalClutchingEquivalenceFunctor` and
  `TauCeti.FiniteRankAtlas.monoidalClutchingEquivalenceInverse`: clutching is monoidal, and
  `TauCeti.FiniteRankAtlas.isMonoidal_clutchingEquivalence`: so is the equivalence.
* `TauCeti.FiniteRankAtlas.patchingFunctor_μ_fst` and
  `TauCeti.FiniteRankAtlas.patchingFunctor_μ_snd`: the tensor comparison on the two sides is that of
  the pullbacks.
* `TauCeti.FiniteRankAtlas.nonempty_matrixClutching_kroneckerHom_iso`: Kronecker products clutch
  tensor products.
* `TauCeti.FiniteRankAtlas.nonempty_matrixClutching_mul_iso_tensor`: for line bundles, products of
  clutching functions clutch tensor products.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4.
-/

public section

open CategoryTheory CategoryTheory.Limits Matrix MonoidalCategory Topology
open scoped CategoryTheory.Limits.CategoricalPullback

namespace TauCeti.FiniteRankAtlas

universe u v

section Patching

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {S A B X : Type*} [TopologicalSpace S]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] {m : C(S, A)} {g : C(S, B)}
  {i : C(A, X)} {j : C(B, X)} (h : i.comp m = j.comp g)

/-- Pulling a bundle back to the two sides of a commutative square is compatible with tensor
products. -/
noncomputable instance monoidalPatchingFunctor :
    (CategoricalPullback.patchingFunctor (pullbackFunctorCompIsoOfCommSq 𝕜 h)).Monoidal :=
  -- `CategoricalPullback.patchingFunctor` is by definition the functor lifted here.
  CategoricalPullback.liftMonoidal (pullbackFunctor 𝕜 i) (pullbackFunctor 𝕜 j)
    (pullbackFunctorCompIsoOfCommSq 𝕜 h)

/-- On the first side, the unit comparison of the patching functor is the identity. -/
@[simp] theorem patchingFunctor_ε_fst :
    (Functor.LaxMonoidal.ε (CategoricalPullback.patchingFunctor
      (pullbackFunctorCompIsoOfCommSq 𝕜 h))).fst = 𝟙 (𝟙_ (FiniteRankAtlas 𝕜 A)) :=
  (CategoricalPullback.liftMonoidal_ε_fst _ _ _).trans (pullbackFunctor_ε i)

/-- On the second side, the unit comparison of the patching functor is the identity. -/
@[simp] theorem patchingFunctor_ε_snd :
    (Functor.LaxMonoidal.ε (CategoricalPullback.patchingFunctor
      (pullbackFunctorCompIsoOfCommSq 𝕜 h))).snd = 𝟙 (𝟙_ (FiniteRankAtlas 𝕜 B)) :=
  (CategoricalPullback.liftMonoidal_ε_snd _ _ _).trans (pullbackFunctor_ε j)

/-- On the first side, the tensor comparison of the patching functor is that of the pullback. -/
@[simp] theorem patchingFunctor_μ_fst (D D' : FiniteRankAtlas 𝕜 X) :
    (Functor.LaxMonoidal.μ (CategoricalPullback.patchingFunctor
      (pullbackFunctorCompIsoOfCommSq 𝕜 h)) D D').fst = (pullbackTensorIso i D D').hom :=
  (CategoricalPullback.liftMonoidal_μ_fst _ _ _ D D').trans (pullbackFunctor_μ i D D')

/-- On the second side, the tensor comparison of the patching functor is that of the pullback. -/
@[simp] theorem patchingFunctor_μ_snd (D D' : FiniteRankAtlas 𝕜 X) :
    (Functor.LaxMonoidal.μ (CategoricalPullback.patchingFunctor
      (pullbackFunctorCompIsoOfCommSq 𝕜 h)) D D').snd = (pullbackTensorIso j D D').hom :=
  (CategoricalPullback.liftMonoidal_μ_snd _ _ _ D D').trans (pullbackFunctor_μ j D D')

end Patching

variable {𝕜 : Type v} [RCLike 𝕜] {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B}
  {i : A ⟶ X} {j : B ⟶ X} [NormalSpace A] [ParacompactSpace A] [RegularSpace B]
  (sq : IsPushout m g i j) (hm : IsClosedEmbedding m)

/-- Pulling a bundle back to the two sides of a pushout square is compatible with tensor products.
-/
noncomputable instance monoidalClutchingEquivalenceFunctor :
    (clutchingEquivalence 𝕜 sq hm).functor.Monoidal :=
  .transport (eqToIso (clutchingEquivalence_functor sq hm).symm)

/-- The tensor structure on the clutching equivalence is that of the patching functor, described on
the two sides by `patchingFunctor_μ_fst` and `patchingFunctor_μ_snd`. -/
instance isMonoidal_eqToIso_clutchingEquivalence_functor :
    NatTrans.IsMonoidal (eqToIso (clutchingEquivalence_functor (𝕜 := 𝕜) sq hm).symm).hom :=
  Functor.Monoidal.natTransIsMonoidal_of_transport _

/-- **Clutching is compatible with tensor products**: the bundle clutched from the tensor product of
two clutching data is the tensor product of the clutched bundles, and the bundle clutched from the
trivial line bundles by the identity is the trivial line bundle. -/
noncomputable instance monoidalClutchingEquivalenceInverse :
    (clutchingEquivalence 𝕜 sq hm).inverse.Monoidal :=
  (clutchingEquivalence 𝕜 sq hm).inverseMonoidal

/-- The unit and the counit of the clutching equivalence are compatible with tensor products. -/
instance isMonoidal_clutchingEquivalence : (clutchingEquivalence 𝕜 sq hm).IsMonoidal :=
  inferInstanceAs (letI := (clutchingEquivalence 𝕜 sq hm).inverseMonoidal
    (clutchingEquivalence 𝕜 sq hm).IsMonoidal)

/-- **Kronecker products clutch tensor products.** The bundle clutched by the Kronecker product of
`u` and `v` is the tensor product of the bundles clutched by `u` and by `v`. -/
theorem nonempty_matrixClutching_kroneckerHom_iso {k n : ℕ} (u : GL (Fin k) C(S, 𝕜))
    (v : GL (Fin n) C(S, 𝕜)) :
    Nonempty (matrixClutching sq hm (finProdFinEquiv.reindexGL _
        (GeneralLinearGroup.kroneckerHom (R := C(S, 𝕜)) (m := Fin k) (n := Fin n) (u, v))) ≅
      tensor (matrixClutching sq hm u) (matrixClutching sq hm v)) := by
  let P := matrixClutchingData m g u
  let Q := matrixClutchingData m g v
  let w := finProdFinEquiv.reindexGL C(S, 𝕜)
    (GeneralLinearGroup.kroneckerHom (m := Fin k) (n := Fin n) (u, v))
  have hw : reindex finProdFinEquiv finProdFinEquiv (kronecker u.val v.val) = w.val := by
    simp [w, reindex_apply]
  -- The bundles on the two sides are literally trivial (`matrixClutchingData_fst` and
  -- `matrixClutchingData_snd`), and a product of constant functions is a constant function.
  let α : (P ⊗ Q).fst ≅ (matrixClutchingData m g w).fst :=
    tensorTrivialIso (.const A k) (.const A n)
  let β : (P ⊗ Q).snd ≅ (matrixClutchingData m g w).snd :=
    tensorTrivialIso (.const B k) (.const B n)
  let μ := Functor.Monoidal.μIso (pullbackFunctor 𝕜 m.hom) P.fst Q.fst
  let μ' := Functor.Monoidal.μIso (pullbackFunctor 𝕜 g.hom) P.snd Q.snd
  let z := tensorIso P.iso Q.iso
  -- By definition `μ.hom` and `μ'.hom` are tensor comparisons `pullbackTensorIso`
  -- (`pullbackFunctor_μ`), and the tensor product of morphisms of bundles is `tensorHom`. The
  -- lemmas on these are applied by unification, since the bundles agree only after unfolding.
  have h : Nonempty (P ⊗ Q ≅ matrixClutchingData m g w) := by
    refine CategoricalPullback.nonempty_iso_iff.2 ⟨α, β, (CommSq.vert_comp_w_of_eq
      (r := (μ.symm ≪≫ z ≪≫ μ').hom) (t := z.hom) (a := μ'.inv) (a' := μ.inv)
      (by simp) ?_ ((Iso.inv_comp_eq μ').2
        (pullbackTensorIso_hom_comp_pullbackMap_tensorTrivialIso g.hom (.const B k) _).symm)
      ((Iso.inv_comp_eq μ).2
        (pullbackTensorIso_hom_comp_pullbackMap_tensorTrivialIso m.hom (.const A k) _).symm)).symm⟩
    exact (congrArg₂ (tensorHom · · ≫ (tensorTrivialIso (.const S k) (.const S n)).hom)
      (matrixClutchingData_iso_hom u) (matrixClutchingData_iso_hom v)).trans <|
        (tensorHom_trivialMatrixHom_comp u.val v.val).trans <|
          congrArg ((tensorTrivialIso (.const S k) (.const S n)).hom ≫ ·)
            ((congrArg _ hw).trans (matrixClutchingData_iso_hom w).symm)
  rw [matrixClutching_def, matrixClutching_def, matrixClutching_def]
  -- The product `⊗` of bundles is `tensor` by definition (`tensorObj_def`).
  exact h.map fun e ↦ (clutchingEquivalence 𝕜 sq hm).inverse.mapIso e.symm ≪≫
    (Functor.Monoidal.μIso (clutchingEquivalence 𝕜 sq hm).inverse P Q).symm

/-- **Products of clutching functions clutch tensor products of line bundles.** The line bundle
clutched by the product of the `1 × 1` matrices `u` and `v` is the tensor product of the line
bundles clutched by `u` and by `v`. -/
theorem nonempty_matrixClutching_mul_iso_tensor (u v : GL (Fin 1) C(S, 𝕜)) :
    Nonempty (matrixClutching sq hm (u * v) ≅
      tensor (matrixClutching sq hm u) (matrixClutching sq hm v)) := by
  -- The Kronecker product of two matrices of size one is their product.
  have h : finProdFinEquiv.reindexGL _ (GeneralLinearGroup.kroneckerHom (R := C(S, 𝕜))
      (m := Fin 1) (n := Fin 1) (u, v)) = u * v := by
    ext i j
    simp [Matrix.mul_apply, Subsingleton.elim _ (0 : Fin 1)]
  rw [← h]
  exact nonempty_matrixClutching_kroneckerHom_iso sq hm u v

end TauCeti.FiniteRankAtlas
