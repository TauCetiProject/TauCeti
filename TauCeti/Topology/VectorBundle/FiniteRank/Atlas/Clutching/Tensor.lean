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

/-!
# Clutching and tensor products of vector bundles

Let `X` be the pushout of a closed embedding `m : S ⟶ A` into a paracompact normal space and of a
map `g : S ⟶ B` to a regular space. Clutching data for real or complex bundles over `X` have a
tensor product, formed on each side and on the isomorphisms over `S`, and the equivalence
`TauCeti.FiniteRankAtlas.clutchingEquivalence` between bundles over `X` and clutching data is
monoidal in both directions. In matrices, the bundle clutched by the Kronecker product of two
invertible matrices `u` and `v` is the tensor product of the bundles clutched by `u` and by `v`
(`TauCeti.FiniteRankAtlas.nonempty_matrixClutching_kroneckerHom_iso`). In particular the tensor
product of two clutched line bundles is clutched by the product of their clutching functions.

## Main results

* `TauCeti.FiniteRankAtlas.monoidalClutchingEquivalenceFunctor` and
  `TauCeti.FiniteRankAtlas.monoidalClutchingEquivalenceInverse`: clutching is monoidal.
* `TauCeti.FiniteRankAtlas.nonempty_matrixClutching_kroneckerHom_iso`: Kronecker products clutch
  tensor products.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4.
-/

public section

open CategoryTheory CategoryTheory.Limits Matrix MonoidalCategory Topology
open scoped CategoryTheory.Limits.CategoricalPullback

namespace TauCeti.FiniteRankAtlas

universe u v

section CommSq

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {S X Y T : Type*} [TopologicalSpace S]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T] {m : C(S, X)}
  {g : C(S, Y)} {i : C(X, T)} {j : C(Y, T)}

/-- The tensor comparison of an iterated pullback is that of the pullback along the composite. -/
private theorem comp_μ_pullbackFunctor (D D' : FiniteRankAtlas 𝕜 T) :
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
private theorem comp_ε_pullbackFunctor :
    Functor.LaxMonoidal.ε (pullbackFunctor 𝕜 i ⋙ pullbackFunctor 𝕜 m) =
      𝟙 (𝟙_ (FiniteRankAtlas 𝕜 S)) := by
  rw [Functor.LaxMonoidal.comp_ε, pullbackFunctor_ε, pullbackFunctor_ε]
  exact (Category.id_comp _).trans ((pullbackFunctor 𝕜 m).map_id _)

/-- The tensor comparisons for pullbacks along equal maps agree. -/
private theorem pullbackTensorIso_hom_comp_eqToHom {f f' : C(S, T)} (h : f = f')
    (D D' : FiniteRankAtlas 𝕜 T) :
    (pullbackTensorIso f D D').hom ≫ eqToHom (congrArg (D ⊗ D').pullback h) =
      (eqToHom (congrArg D.pullback h) ⊗ₘ eqToHom (congrArg D'.pullback h)) ≫
        (pullbackTensorIso f' D D').hom := by
  subst h
  simp only [eqToHom_refl, MonoidalCategory.id_tensorHom_id]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The identification of the two ways of pulling bundles back along a commutative square is
compatible with tensor products. -/
instance isMonoidal_pullbackFunctorCompIsoOfCommSq_hom (h : i.comp m = j.comp g) :
    NatTrans.IsMonoidal (pullbackFunctorCompIsoOfCommSq 𝕜 h).hom where
  unit := by
    rw [comp_ε_pullbackFunctor, comp_ε_pullbackFunctor, pullbackFunctorCompIsoOfCommSq_hom_app]
    -- The pullbacks of the trivial line bundle are literally equal (`pullback_tensorUnit`).
    exact (Category.id_comp _).trans (eqToHom_refl (𝟙_ (FiniteRankAtlas 𝕜 S)) rfl)
  tensor D D' := by
    rw [comp_μ_pullbackFunctor, comp_μ_pullbackFunctor]
    simp only [pullbackFunctorCompIsoOfCommSq_hom_app]
    exact pullbackTensorIso_hom_comp_eqToHom h D D'

end CommSq

variable {𝕜 : Type v} [RCLike 𝕜] {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B}
  {i : A ⟶ X} {j : B ⟶ X} [NormalSpace A] [ParacompactSpace A] [RegularSpace B]
  (sq : IsPushout m g i j) (hm : IsClosedEmbedding m)

/-- Pulling a bundle back to the two sides of a pushout square is compatible with tensor products.
-/
noncomputable instance monoidalClutchingEquivalenceFunctor :
    (clutchingEquivalence 𝕜 sq hm).functor.Monoidal :=
  letI := CategoricalPullback.liftMonoidal (pullbackFunctor 𝕜 i.hom) (pullbackFunctor 𝕜 j.hom)
    (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq)
  -- `CategoricalPullback.patchingFunctor` is by definition the functor lifted here.
  letI : (CategoricalPullback.patchingFunctor (pullbackFunctorCompIsoOfCommSq 𝕜
    sq.toCommSq.hom_comp_eq)).Monoidal := this
  .transport (eqToIso (clutchingEquivalence_functor sq hm).symm)

/-- **Clutching is compatible with tensor products**: the bundle clutched from the tensor product of
two clutching data is the tensor product of the clutched bundles, and the bundle clutched from the
trivial line bundles by the identity is the trivial line bundle. -/
noncomputable instance monoidalClutchingEquivalenceInverse :
    (clutchingEquivalence 𝕜 sq hm).inverse.Monoidal :=
  (clutchingEquivalence 𝕜 sq hm).inverseMonoidal

/-- The identification of a tensor product of trivial bundles with a trivial bundle is compatible
with pullbacks. -/
private theorem pullbackTensorIso_hom_comp_pullbackMap_tensorTrivialIso {S X : Type*}
    [TopologicalSpace S] [TopologicalSpace X] (f : C(S, X)) (r s : LocallyConstant X ℕ) :
    (pullbackTensorIso (𝕜 := 𝕜) f (trivial 𝕜 X r) (trivial 𝕜 X s)).hom ≫
        pullbackMap f (tensorTrivialIso r s).hom =
      (tensorTrivialIso (r.comap f) (s.comap f)).hom := by
  refine hom_ext_fiberCLM fun x ↦ (fiberCLM_comp _ _ x).trans ?_
  -- All three maps are identities, on fibres that agree after unfolding `pullback` and `trivial`.
  refine (congrArg₂ ContinuousLinearMap.comp ((fiberCLM_pullbackMap f _ x).trans
    (fiberCLM_tensorTrivialIso_hom r s (f x))) (fiberCLM_pullbackTensorIso_hom f _ _ x)).trans ?_
  exact (ContinuousLinearMap.id_comp _).trans (fiberCLM_tensorTrivialIso_hom _ _ x).symm

/-- Two commuting triangles over a commuting square give a commuting square between their third
vertices, after conjugating by the inverse of the first isomorphism. -/
private theorem comp_eq_conj_comp {C : Type*} [Category* C] {A A' D D' E E' : C} (μ : A ≅ A')
    (μ' : D ≅ D') (z : A ≅ D) {a : A' ⟶ E} {b : D' ⟶ E'} {t : A ⟶ E} {t' : D ⟶ E'} {w : E ⟶ E'}
    (h : μ.hom ≫ a = t) (h' : μ'.hom ≫ b = t') (hw : z.hom ≫ t' = t ≫ w) :
    a ≫ w = (μ.symm ≪≫ z ≪≫ μ').hom ≫ b := by
  subst h h'
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hw, Iso.inv_hom_id_assoc]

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
  -- A product of constant functions is literally a constant function.
  let α : (P ⊗ Q).fst ≅ (matrixClutchingData m g w).fst :=
    tensorTrivialIso (.const A k) (.const A n)
  let β : (P ⊗ Q).snd ≅ (matrixClutchingData m g w).snd :=
    tensorTrivialIso (.const B k) (.const B n)
  have h : Nonempty (P ⊗ Q ≅ matrixClutchingData m g w) := by
    refine CategoricalPullback.nonempty_iso_iff.2 ⟨α, β, ?_⟩
    exact comp_eq_conj_comp (Functor.Monoidal.μIso (pullbackFunctor 𝕜 m.hom) P.fst Q.fst)
      (Functor.Monoidal.μIso (pullbackFunctor 𝕜 g.hom) P.snd Q.snd) (tensorIso P.iso Q.iso)
      (pullbackTensorIso_hom_comp_pullbackMap_tensorTrivialIso m.hom (.const A k) (.const A n))
      (pullbackTensorIso_hom_comp_pullbackMap_tensorTrivialIso g.hom (.const B k) (.const B n))
      ((congrArg₂ (tensorHom · · ≫ (tensorTrivialIso (.const S k) (.const S n)).hom)
        (matrixClutchingData_iso_hom u) (matrixClutchingData_iso_hom v)).trans <|
          (tensorHom_trivialMatrixHom_comp u.val v.val).trans <|
            congrArg ((tensorTrivialIso (.const S k) (.const S n)).hom ≫ ·)
              ((congrArg _ hw).trans (matrixClutchingData_iso_hom w).symm))
  rw [matrixClutching_def, matrixClutching_def, matrixClutching_def]
  exact h.map fun e ↦ (clutchingEquivalence 𝕜 sq hm).inverse.mapIso e.symm ≪≫
    (Functor.Monoidal.μIso (clutchingEquivalence 𝕜 sq hm).inverse P Q).symm

end TauCeti.FiniteRankAtlas
