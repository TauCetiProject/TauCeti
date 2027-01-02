/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Circle.CoordinateUnit
public import TauCeti.Analysis.Convex.Contractible
public import TauCeti.Topology.Compactification.OnePoint.ClosedDiscs
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Product
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Tensor
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Laurent.Basic

/-!
# Clutching bundles over the two-sphere and over products with it

Let `X` be a paracompact regular space, for instance a paracompact Hausdorff space, and consider
real or complex vector bundles. Let `S² = ℂ ∪ {∞}` be the Riemann sphere, glued from the unit disc
`D₀` about `0` and the unit disc `D∞` about `∞` with its reciprocal coordinate. Given bundles `E`
and `F` over `X` and an isomorphism `φ` of their pullbacks to `X × S¹`, generalized clutching puts
`E` over `X × D₀` and `F` over `X × D∞` and glues them by `φ`, from `D₀` to `D∞`
(`TauCeti.FiniteRankAtlas.sphereClutchingFunctor`). For instance `φ = z ↦ z` on the trivial line
over a point has transition function `z` from the coordinate on `D₀` to the coordinate on `D∞`.

* Every bundle over `X × S²` is clutched from an automorphism `f` over `X × S¹` of the pullback of a
  bundle `E` over `X`, and `f` can be chosen to be the identity over `X × {1}`
  (`TauCeti.FiniteRankAtlas.exists_sliceIso_eq_refl_and_nonempty_sphereClutchingFunctor_obj_iso`).
* Two data give isomorphic bundles exactly when they differ by a change of trivialization over
  `X × D₀` and `X × D∞`
  (`TauCeti.FiniteRankAtlas.nonempty_sphereClutchingFunctor_obj_iso_obj_iff`).
* Clutching over the sphere commutes with pullback in `X`
  (`TauCeti.FiniteRankAtlas.nonempty_sphereClutchingFunctor_obj_pullback_iso`).

The sphere functor is an abbreviation of `TauCeti.FiniteRankAtlas.prodClutchingFunctor`, so all the
results on that functor apply to it. Among them are the description of the gluing on vectors, the
clutching of the identity, and the homotopy class of the clutching automorphism
(`TauCeti.FiniteRankAtlas.exists_finiteRankAtlasHomotopic_conj_of_prodClutchingFunctor_obj_iso`).
The last uses that the boundary circles are nullhomotopic in the discs
(`TauCeti.nullhomotopic_circleToClosedBall`).

Over `S²` itself, the line bundle `L` clutched by the function `z ↦ z` on the circle, from `D₀` to
`D∞`, is `TauCeti.sphereLine`. It satisfies `L ⊕ L ≅ L² ⊕ 1`
(`TauCeti.nonempty_whitneySum_sphereLine_iso`). Over `X × S²`, multiplying a clutching function by
`z` tensors the clutched bundle with the pullback of `L`
(`TauCeti.FiniteRankAtlas.nonempty_sphereClutchingFunctor_obj_trans_circlePowIso_one_iso`).

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter II, §2.2.
* A. Hatcher, *Vector Bundles and K-Theory*, §2.1, the construction of bundles over `X × S²`
  from clutching functions.
-/

public section

open Bundle CategoryTheory Matrix MonoidalCategory OnePoint
open scoped CategoryTheory.Limits.CategoricalPullback

namespace TauCeti.FiniteRankAtlas

universe u v

variable (𝕜 : Type v) [RCLike 𝕜] (X : Type u) [TopologicalSpace X] [ParacompactSpace X]
  [RegularSpace X]

/-- **Generalized clutching over the sphere.** The bundle over `X × S²` glued from the pullback of
`P.fst` to `X × D₀` and the pullback of `P.snd` to `X × D∞` by the isomorphism `P.iso` over
`X × S¹`, from `D₀` to `D∞`. A point `ζ` of the circle has coordinate `ζ` in `D₀` and `ζ⁻¹` in `D∞`.
-/
noncomputable abbrev sphereClutchingFunctor :
    ProdClutchingData 𝕜 X Circle ⥤ FiniteRankAtlas 𝕜 (X × OnePoint ℂ) :=
  prodClutchingFunctor 𝕜 (isPushout_prod_disc X) (isClosedEmbedding_circleToClosedBall zero_lt_one)

variable {𝕜 X}

/-- **Every bundle over `X × S²` is clutched** from an automorphism `f`, over `X × S¹`, of the
pullback of a bundle `E` over `X`, and `f` can be chosen to be the identity over `X × {1}`. -/
theorem exists_sliceIso_eq_refl_and_nonempty_sphereClutchingFunctor_obj_iso
    (D : FiniteRankAtlas 𝕜 (X × OnePoint ℂ)) :
    ∃ (E : FiniteRankAtlas 𝕜 X)
      (f : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ E.pullback ContinuousMap.fst),
      sliceIso f 1 = Iso.refl _ ∧ Nonempty ((sphereClutchingFunctor 𝕜 X).obj ⟨E, E, f⟩ ≅ D) :=
  exists_sliceIso_eq_refl_and_nonempty_prodClutchingFunctor_obj_iso D 1

/-- **Change of trivialization over the sphere.** Two clutching data over `X × S¹` give isomorphic
bundles over `X × S²` exactly when there are isomorphisms `α` over `X × D₀` and `β` over `X × D∞`
with `Q.iso (x, ζ) ∘ α (x, ζ) = β (x, ζ⁻¹) ∘ P.iso (x, ζ)` for all `x : X` and `ζ : S¹`. -/
theorem nonempty_sphereClutchingFunctor_obj_iso_obj_iff {P Q : ProdClutchingData 𝕜 X Circle} :
    Nonempty ((sphereClutchingFunctor 𝕜 X).obj P ≅ (sphereClutchingFunctor 𝕜 X).obj Q) ↔
      ∃ (α : P.fst.pullback (ContinuousMap.fst : C(X × Metric.closedBall (0 : ℂ) 1, X)) ≅
            Q.fst.pullback ContinuousMap.fst)
        (β : P.snd.pullback (ContinuousMap.fst : C(X × Metric.closedBall (0 : ℂ) 1, X)) ≅
            Q.snd.pullback ContinuousMap.fst),
        ∀ (x : X) (ζ : Circle) (v : P.fst.Fiber x),
          Q.iso.hom.fiberMap (x, ζ) (α.hom.fiberMap (x, circleToClosedBall zero_le_one ζ) v) =
            β.hom.fiberMap (x, circleToClosedBall zero_le_one ζ⁻¹)
              (P.iso.hom.fiberMap (x, ζ) v) :=
  nonempty_prodClutchingFunctor_obj_iso_obj_iff

/-- Clutching over the sphere commutes with base change along `h : X' → X`. -/
theorem nonempty_sphereClutchingFunctor_obj_pullback_iso {X' : Type*} [TopologicalSpace X']
    [ParacompactSpace X'] [RegularSpace X'] (h : C(X', X)) (P : ProdClutchingData 𝕜 X Circle) :
    Nonempty ((sphereClutchingFunctor 𝕜 X').obj ⟨P.fst.pullback h, P.snd.pullback h,
      (pullbackFunctor 𝕜 (h.prodMap (.id Circle))).mapIso P.iso⟩ ≅
        ((sphereClutchingFunctor 𝕜 X).obj P).pullback (h.prodMap (.id (OnePoint ℂ)))) :=
  nonempty_prodClutchingFunctor_obj_pullback_iso h P

end TauCeti.FiniteRankAtlas

namespace TauCeti

open FiniteRankAtlas

/-- The line bundle over `S² = ℂ ∪ {∞}` clutched by the function `z ↦ z` on the circle, from the
unit disc `D₀` about `0` to the unit disc `D∞` about `∞`. -/
noncomputable def sphereLine : FiniteRankAtlas ℂ (OnePoint ℂ) :=
  matrixClutching isPushout_disc (isClosedEmbedding_circleToClosedBall zero_lt_one)
    (GeneralLinearGroup.scalar (Fin 1) circleCoordinateUnit)

/-- The line bundle `L` is the bundle clutched by the `1 × 1` matrix `(z)`. -/
theorem sphereLine_def : sphereLine =
    matrixClutching isPushout_disc (isClosedEmbedding_circleToClosedBall zero_lt_one)
      (GeneralLinearGroup.scalar (Fin 1) circleCoordinateUnit) := (rfl)

/-- The bundle `L` has rank one. -/
@[simp] theorem rank_sphereLine : sphereLine.rank = .const (OnePoint ℂ) 1 := by
  rw [sphereLine_def]
  exact rank_matrixClutching ..

/-- **The rotation isomorphism on the two-sphere** `L ⊕ L ≅ L² ⊕ 1`. -/
theorem nonempty_whitneySum_sphereLine_iso :
    Nonempty (whitneySum sphereLine sphereLine ≅
      whitneySum (tensor sphereLine sphereLine) (trivial ℂ (OnePoint ℂ) (.const _ 1))) := by
  obtain ⟨e⟩ := nonempty_whitneySum_matrixClutching_iso isPushout_disc
    (isClosedEmbedding_circleToClosedBall zero_lt_one)
    (GeneralLinearGroup.scalar (Fin 1) circleCoordinateUnit)
    (GeneralLinearGroup.scalar (Fin 1) circleCoordinateUnit)
  obtain ⟨t⟩ := nonempty_matrixClutching_mul_iso_tensor isPushout_disc
    (isClosedEmbedding_circleToClosedBall zero_lt_one)
    (GeneralLinearGroup.scalar (Fin 1) circleCoordinateUnit)
    (GeneralLinearGroup.scalar (Fin 1) circleCoordinateUnit)
  rw [sphereLine_def]
  exact ⟨e ≪≫ whitneyMapIso t (.refl _)⟩

end TauCeti

namespace TauCeti.FiniteRankAtlas

universe u

section Twist

/-! ### Twisting by a line bundle over the sphere -/

variable {X : Type u} [TopologicalSpace X] {A T : Type} [TopologicalSpace A] [TopologicalSpace T]

/-- A bundle `M` over `X × T` and its tensor product with the pullback of a bundle `L` over `T` are
isomorphic over `X × A` if the pullback of `L` to `A` is a trivial line bundle. -/
private noncomputable def twistIso (M : FiniteRankAtlas ℂ (X × T)) (L : FiniteRankAtlas ℂ T)
    (i : C(A, T)) (a : trivial ℂ A (.const A 1) ≅ L.pullback i) :
    M.pullback ((ContinuousMap.id X).prodMap i) ≅
      (tensor M (L.pullback .snd)).pullback ((ContinuousMap.id X).prodMap i) :=
  -- The pullback of the trivial line bundle is literally the unit of the tensor product
  -- (`pullback_trivial`), and the two ways of pulling `L` back to `X × A` agree literally
  -- (`pullback_comp`).
  (ρ_ (M.pullback ((ContinuousMap.id X).prodMap i))).symm ≪≫
    tensorIso (.refl _) ((pullbackFunctor ℂ (ContinuousMap.snd : C(X × A, A))).mapIso a) ≪≫
    pullbackTensorIso ((ContinuousMap.id X).prodMap i) M (L.pullback .snd)

private theorem mk_fiberMap_twistIso_hom (M : FiniteRankAtlas ℂ (X × T)) (L : FiniteRankAtlas ℂ T)
    (i : C(A, T)) (a : trivial ℂ A (.const A 1) ≅ L.pullback i) (x : X) (t : A)
    (v : M.Fiber (x, i t)) :
    (⟨(x, i t), (twistIso M L i a).hom.fiberMap (x, t) v⟩ :
        TotalSpace Unit (tensor M (L.pullback .snd)).Fiber) =
      ⟨(x, i t), ((ContinuousLinearMap.id ℂ (M.Fiber (x, i t))).kronecker (a.hom.fiberCLM t))
        ((ContinuousLinearEquiv.kroneckerRid ℂ (M.rank (x, i t))).symm v)⟩ := by
  let r : C(X × A, X × T) := (ContinuousMap.id X).prodMap i
  have h₁ : (ρ_ (M.pullback r)).inv.fiberCLM (x, t) =
      (ContinuousLinearEquiv.kroneckerRid ℂ (M.rank (x, i t))).symm.toContinuousLinearMap :=
    fiberCLM_rightUnitor_inv _ _
  have h₂ : (tensorHom (𝟙 (M.pullback r))
      (pullbackMap (ContinuousMap.snd : C(X × A, A)) a.hom)).fiberCLM (x, t) =
        (ContinuousLinearMap.id ℂ (M.Fiber (x, i t))).kronecker (a.hom.fiberCLM t) :=
    (fiberCLM_tensorHom _ _ _).trans (congrArg₂ _ (fiberCLM_id _ _) (fiberCLM_pullbackMap _ _ _))
  have h₃ := fiberCLM_pullbackTensorIso_hom r M
    (L.pullback (ContinuousMap.snd : C(X × T, T))) (x, t)
  -- The bundles in these equations agree with those in `twistIso` only after unfolding `pullback`.
  have h := (fiberCLM_comp _ _ (x, t)).trans (congrArg₂ ContinuousLinearMap.comp
    ((fiberCLM_comp _ _ (x, t)).trans (congrArg₂ ContinuousLinearMap.comp h₃ h₂)) h₁)
  exact congrArg _ ((Hom.fiberCLM_apply _ _ _).symm.trans (congrArg (fun f ↦ f v) h))

/-- Equal vectors of `M` and of `L`, the latter up to a scalar `z`, have equal tensor products up to
`z`. -/
private theorem mk_kronecker_eq {M : FiniteRankAtlas ℂ (X × T)} {L : FiniteRankAtlas ℂ T} {x : X}
    {t t' : T} (ht : t = t') {c : (Fin 1 → ℂ) →L[ℂ] L.Fiber t} {c' : (Fin 1 → ℂ) →L[ℂ] L.Fiber t'}
    {z : ℂ} (h : ∀ w, (⟨t, c w⟩ : TotalSpace Unit L.Fiber) = ⟨t', c' (z • w)⟩)
    {v : M.Fiber (x, t)} {v' : M.Fiber (x, t')}
    (hv : (⟨(x, t), v⟩ : TotalSpace Unit M.Fiber) = ⟨(x, t'), v'⟩) :
    (⟨(x, t), ((ContinuousLinearMap.id ℂ (M.Fiber (x, t))).kronecker c)
        ((ContinuousLinearEquiv.kroneckerRid ℂ (M.rank (x, t))).symm v)⟩ :
        TotalSpace Unit (tensor M (L.pullback .snd)).Fiber) =
      ⟨(x, t'), ((ContinuousLinearMap.id ℂ (M.Fiber (x, t'))).kronecker c')
        ((ContinuousLinearEquiv.kroneckerRid ℂ (M.rank (x, t'))).symm (z • v'))⟩ := by
  subst ht
  obtain rfl : v = v' := by simpa using hv
  obtain rfl : c = z • c' := ContinuousLinearMap.ext fun w ↦ by simpa using h w
  -- Both sides are now `z` times the same vector, once as a multiple of a map.
  rw [ContinuousLinearMap.kronecker_smul, map_smul, map_smul]
  rfl

/-- The line bundle `L` has trivializations over the two discs that differ by the factor `z` over
the circle. -/
private theorem exists_trivial_iso_pullback_sphereLine :
    ∃ (a : trivial ℂ _ (.const _ 1) ≅ sphereLine.pullback discZero)
      (b : trivial ℂ _ (.const _ 1) ≅ sphereLine.pullback discInfty),
      ∀ (ζ : Circle) (w : Fin 1 → ℂ),
        (⟨discZero (circleToClosedBall zero_le_one ζ),
            a.hom.fiberCLM (circleToClosedBall zero_le_one ζ) w⟩ :
              TotalSpace Unit sphereLine.Fiber) =
          ⟨discInfty (circleToClosedBall zero_le_one ζ⁻¹),
            b.hom.fiberCLM (circleToClosedBall zero_le_one ζ⁻¹) ((ζ : ℂ) • w)⟩ := by
  let ι := circleToClosedBall (zero_le_one' ℝ)
  have hm := isClosedEmbedding_circleToClosedBall zero_lt_one
  let u := GeneralLinearGroup.scalar (Fin 1) circleCoordinateUnit
  let a := (matrixClutchingPullbackInlIso isPushout_disc hm u).symm
  let b := (matrixClutchingPullbackInrIso isPushout_disc hm u).symm
  -- By definition `pullbackFunctor` maps an isomorphism `e` to the one with components
  -- `pullbackMap _ e.hom` and `pullbackMap _ e.inv`. Rewriting is not available, since the objects
  -- in the equation are values of composite functors, which are iterated pullbacks only by
  -- definition.
  have H : pullbackMap ι a.hom ≫
      (pullbackFunctorCompIsoOfCommSq ℂ isPushout_disc.toCommSq.hom_comp_eq).hom.app _ =
        trivialMatrixHom u.val ≫ pullbackMap _ b.hom :=
    (Iso.inv_comp_eq ((pullbackFunctor ℂ _).mapIso
      (matrixClutchingPullbackInlIso isPushout_disc hm u))).2
      (((Iso.eq_comp_inv ((pullbackFunctor ℂ _).mapIso
        (matrixClutchingPullbackInrIso isPushout_disc hm u))).2
          (pullbackMap_matrixClutchingPullbackInlIso_hom_comp isPushout_disc hm u).symm).trans
            (Category.assoc _ _ _))
  rw [sphereLine_def]
  refine ⟨a, b, fun ζ w ↦ ?_⟩
  have hz : (trivialMatrixHom u.val).fiberMap ζ w = (ζ : ℂ) • w := by
    have hu : u.val.map (· ζ) = diagonal fun _ ↦ (ζ : ℂ) := by
      ext i j
      simp [u, Subsingleton.elim i j]
    refine (LinearMap.congr_fun ((fiberMap_trivialMatrixHom u.val ζ).trans
      (congrArg mulVecLin hu)) w).trans (funext fun i ↦ ?_)
    exact mulVec_diagonal (fun _ ↦ (ζ : ℂ)) w i
  rw [← hz]
  -- The fibres of the pullbacks of trivial bundles and of `L` are those of the bundles themselves
  -- after unfolding `pullback`, so `H` is evaluated and composed as a term.
  exact (congrArg (TotalSpace.mk (discZero _)) (Hom.fiberCLM_apply a.hom (ι ζ) w)).trans
    (((pullbackMap_comp_hom_app_eq_iff _).1 H ζ w).trans
      (congrArg (TotalSpace.mk (discInfty _)) (Hom.fiberCLM_apply b.hom (ι ζ⁻¹) _).symm))

/-- **Twisting by `L`.** Multiplying a clutching function over `X × S¹` by the coordinate `z` of the
circle tensors the clutched bundle with the pullback of the line bundle `L` over `S²`. -/
theorem nonempty_sphereClutchingFunctor_obj_trans_circlePowIso_one_iso [ParacompactSpace X]
    [RegularSpace X] {E F : FiniteRankAtlas ℂ X}
    (φ : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ F.pullback .fst) :
    Nonempty ((sphereClutchingFunctor ℂ X).obj ⟨E, F, φ ≪≫ circlePowIso _ 1⟩ ≅
      tensor ((sphereClutchingFunctor ℂ X).obj ⟨E, F, φ⟩) (sphereLine.pullback .snd)) := by
  let ι := circleToClosedBall (zero_le_one' ℝ)
  let L := sphereLine
  obtain ⟨a, b, hab⟩ := exists_trivial_iso_pullback_sphereLine
  let M := (sphereClutchingFunctor ℂ X).obj ⟨E, F, φ⟩
  obtain ⟨α, β, hαβ⟩ := nonempty_prodClutchingFunctor_obj_iso_iff.1
    (⟨.refl M⟩ : Nonempty ((sphereClutchingFunctor ℂ X).obj ⟨E, F, φ⟩ ≅ M))
  refine nonempty_prodClutchingFunctor_obj_iso_iff.2
    ⟨α ≪≫ twistIso M L discZero a, β ≪≫ twistIso M L discInfty b, fun x ζ v ↦ ?_⟩
  have key (w w' : F.Fiber x) (hw : w' = (ζ : ℂ) • w)
      (h : (⟨(x, discZero (ι ζ)), α.hom.fiberMap (x, ι ζ) v⟩ : TotalSpace Unit M.Fiber) =
        ⟨(x, discInfty (ι ζ⁻¹)), β.hom.fiberMap (x, ι ζ⁻¹) w⟩) :
      (⟨(x, discZero (ι ζ)), (α.hom ≫ (twistIso M L discZero a).hom).fiberMap (x, ι ζ) v⟩ :
          TotalSpace Unit (tensor M (L.pullback .snd)).Fiber) =
        ⟨(x, discInfty (ι ζ⁻¹)),
          (β.hom ≫ (twistIso M L discInfty b).hom).fiberMap (x, ι ζ⁻¹) w'⟩ := by
    have e₁ := congrArg (TotalSpace.mk (F := Unit) (E := (tensor M (L.pullback .snd)).Fiber)
      (x, discZero (ι ζ))) (LinearMap.congr_fun
        (fiberMap_comp α.hom (twistIso M L discZero a).hom (x, ι ζ)) v)
    have e₂ := congrArg (TotalSpace.mk (F := Unit) (E := (tensor M (L.pullback .snd)).Fiber)
      (x, discInfty (ι ζ⁻¹))) (LinearMap.congr_fun
        (fiberMap_comp β.hom (twistIso M L discInfty b).hom (x, ι ζ⁻¹)) w')
    -- The fibre of `F.pullback fst` over `(x, ι ζ⁻¹)` is that of `F` over `x` only after unfolding
    -- `pullback`, so `map_smul` is applied by unification.
    have e₃ : β.hom.fiberMap (x, ι ζ⁻¹) w' = (ζ : ℂ) • β.hom.fiberMap (x, ι ζ⁻¹) w := by
      rw [hw]
      exact map_smul _ _ _
    refine e₁.trans ((mk_fiberMap_twistIso_hom M L discZero a x (ι ζ) _).trans (Eq.trans ?_
      ((mk_fiberMap_twistIso_hom M L discInfty b x (ι ζ⁻¹) _).symm.trans e₂.symm)))
    rw [e₃]
    exact mk_kronecker_eq (congrArg (· ζ) isPushout_disc.toCommSq.hom_comp_eq) (hab ζ) h
  refine key _ _ ?_ (hαβ x ζ v)
  refine (LinearMap.congr_fun (fiberMap_comp φ.hom (circlePowIso _ 1).hom (x, ζ)) v).trans ?_
  rw [circlePowIso_hom, fiberMap_smul, fiberMap_id, circlePow_apply, zpow_one]
  -- Both sides are `ζ` times the same vector: the fibres of `F.pullback fst` are those of `F`.
  rfl

end Twist

end TauCeti.FiniteRankAtlas
