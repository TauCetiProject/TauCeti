/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Equivariant
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Monoidal
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
public import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The symmetric monoidal category of equivariant variable-rank vector bundles

Let a monoid `G` carrying a topology act continuously on a topological space `X`. The tensor
product of two `G`-vector bundles over `X` carries the diagonal action
`g • (v ⊗ w) = g • v ⊗ g • w`, the Kronecker product of the two actions on every fibre
(`TauCeti.FiniteRankAtlas.LinearAction.tensor`). With the trivial line bundle `X × 𝕜` and the
trivial action as unit, this makes the category `TauCeti.EquivariantFiniteRankAtlas 𝕜 G X` of
`G`-vector bundles a symmetric monoidal category, in which the tensor product of equivariant bundle
maps is additive in each variable. The forgetful functor to `TauCeti.FiniteRankAtlas 𝕜 X` is
strictly monoidal and braided: the tensor products, the unit and the associator, unitors and
braiding of `G`-vector bundles are those of the underlying bundles, all of which are equivariant.

Together with the Whitney-sum biproducts, this is the structure from which the split Grothendieck
group of `G`-vector bundles, the ring `K_G(X)`, inherits its commutative multiplication
(`TauCeti.SplitK0.instCommRing`), as the non-equivariant `K⁰(X)` does from
`TauCeti.FiniteRankAtlas.instMonoidalCategory`.

## The argument

The fibre maps of the diagonal action are Kronecker products of the fibre maps of the two actions,
so the unit and multiplication laws follow from the mixed-product law
`ContinuousLinearMap.kronecker_comp_kronecker`. Joint continuity in the group element and the point
of the total space is reduced to continuity of a bundle map over `G × X`: the fibre maps
`act g x : A.Fiber x → A.Fiber (g • x)` of an action are the fibre maps of a bundle map from the
pullback of `A` along the projection `(g, x) ↦ x` to its pullback along the action map
`(g, x) ↦ g • x` (`TauCeti.FiniteRankAtlas.LinearAction.toPullbackHom`), and conversely a bundle
map of this shape gives a jointly continuous family of fibre maps
(`TauCeti.FiniteRankAtlas.LinearAction.continuous_of_pullbackHom`). The diagonal action is then the
tensor product of two such bundle maps over `G × X`, conjugated by the comparison
`TauCeti.FiniteRankAtlas.pullbackTensorIso` of the pullback of a tensor product with the tensor
product of the pullbacks.

The structure isomorphisms of `TauCeti.FiniteRankAtlas.instMonoidalCategory` are the coordinate
isomorphisms `ContinuousLinearEquiv.kroneckerAssoc`, `kroneckerLid`, `kroneckerRid` and
`kroneckerComm` on every fibre, which intertwine Kronecker products, so they are equivariant. The
coherence laws are then inherited along the faithful forgetful functor
(`CategoryTheory.Monoidal.induced`, `CategoryTheory.BraidedCategory.ofFaithful`).

## Main definitions

* `TauCeti.FiniteRankAtlas.LinearAction.actCLM`: the fibre maps of an action as continuous linear
  maps.
* `TauCeti.FiniteRankAtlas.LinearAction.toPullbackHom`: an action as a bundle map over `G × X`.
* `TauCeti.FiniteRankAtlas.LinearAction.tensor`: the diagonal action on a tensor product.
* `TauCeti.EquivariantFiniteRankAtlas.tensor`: the tensor product of two `G`-vector bundles, and
  `TauCeti.EquivariantFiniteRankAtlas.tensorComm`, the braiding.
* `TauCeti.EquivariantFiniteRankAtlas.inducingFunctorData`: the forgetful functor preserves the
  monoidal data on the nose.

## Main results

* `TauCeti.FiniteRankAtlas.LinearAction.continuous_of_pullbackHom`: fibre maps forming a bundle
  map over `G × X` are jointly continuous on the total space.
* `TauCeti.FiniteRankAtlas.LinearAction.forall_fiberMap_act_iff` and
  `TauCeti.FiniteRankAtlas.LinearAction.fiberMap_tensorHom_tensor_act`: equivariance of a bundle
  map in terms of its continuous fibre maps; tensor products of equivariant maps are equivariant.
* `TauCeti.EquivariantFiniteRankAtlas.instMonoidalCategory`,
  `TauCeti.EquivariantFiniteRankAtlas.instSymmetricCategory` and
  `TauCeti.EquivariantFiniteRankAtlas.instMonoidalPreadditive`: the symmetric monoidal preadditive
  structure on `G`-vector bundles.
* `TauCeti.EquivariantFiniteRankAtlas.instMonoidalForget` and
  `TauCeti.EquivariantFiniteRankAtlas.instBraidedForget`: forgetting the action is a braided
  monoidal functor, with identity comparison maps (`TauCeti.EquivariantFiniteRankAtlas.forget_μ`,
  `TauCeti.EquivariantFiniteRankAtlas.forget_ε`).

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 and §2, for the tensor product
  of `G`-vector bundles and the ring `K_G(X)`.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.6.
-/

public section

open Bundle CategoryTheory MonoidalCategory

namespace TauCeti

universe u v w

namespace FiniteRankAtlas.LinearAction

open ContinuousLinearMap

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]
  {G : Type w} [Monoid G] [TopologicalSpace G] [MulAction G X] {A D : FiniteRankAtlas 𝕜 X}

/-- The fibre map of an action from the fibre over `x` to the fibre over `g • x`, as a continuous
linear map. Linear maps between finite coordinate spaces are continuous, without assuming
completeness of `𝕜`. -/
def actCLM (α : A.LinearAction G) (g : G) (x : X) : A.Fiber x →L[𝕜] A.Fiber (g • x) :=
  ⟨α.act g x, LinearMap.continuous_on_pi _⟩

/-- The continuous fibre map of an action is the fibre map of the action. -/
@[simp]
theorem coe_actCLM (α : A.LinearAction G) (g : G) (x : X) :
    (α.actCLM g x : A.Fiber x →ₗ[𝕜] A.Fiber (g • x)) = α.act g x := (rfl)

/-- The continuous fibre map of an action applies the fibre map of the action. -/
@[simp]
theorem actCLM_apply (α : A.LinearAction G) (g : G) (x : X) (v : A.Fiber x) :
    α.actCLM g x v = α.act g x v := (rfl)

section PullbackHom

variable [ContinuousSMul G X]

/-- **An action as a bundle map over `G × X`.** The fibre maps `act g x` of an action form a bundle
map over `G × X` from the pullback of `A` along the projection `(g, x) ↦ x` to its pullback along
the action map `(g, x) ↦ g • x`: over `(g, x)` both fibres are fibres of `A`, over `x` and over
`g • x`. -/
def toPullbackHom (α : A.LinearAction G) :
    A.pullback (ContinuousMap.snd : C(G × X, X)) ⟶
      A.pullback ⟨fun q : G × X ↦ q.1 • q.2, ContinuousSMul.continuous_smul⟩ where
  fiberMap q := α.act q.1 q.2
  continuous_totalSpaceMap := by
    refine (A.continuous_totalSpace_pullback_iff _).2 ⟨(A.pullback _).continuous_proj, ?_⟩
    refine (α.continuous_act.comp ((continuous_fst.comp (A.pullback _).continuous_proj).prodMk
      (A.continuous_pullbackLift (ContinuousMap.snd : C(G × X, X))))).congr fun p ↦ ?_
    rcases p with ⟨⟨g, x⟩, v⟩
    rw [Function.comp_apply, Function.comp_apply, pullbackLift_mk, pullbackLift_mk]
    -- Both sides are `⟨g • x, α.act g x v⟩` once the action map is applied to `(g, x)`.
    rfl

/-- Over `(g, x)`, the bundle map of an action is the action of `g` on the fibre over `x`. -/
@[simp]
theorem fiberCLM_toPullbackHom (α : A.LinearAction G) (q : G × X) :
    α.toPullbackHom.fiberCLM q = α.actCLM q.1 q.2 :=
  ContinuousLinearMap.ext fun v ↦ Hom.fiberCLM_apply _ q v

/-- **Joint continuity from a bundle map over `G × X`.** If linear maps
`a g x : A.Fiber x → A.Fiber (g • x)` are the fibre maps of a bundle map over `G × X` from the
pullback of `A` along the projection to its pullback along the action map, then
`(g, v) ↦ a g v` is jointly continuous on `G × TotalSpace`. This is the converse of
`TauCeti.FiniteRankAtlas.LinearAction.toPullbackHom`. -/
theorem continuous_of_pullbackHom (a : ∀ g x, A.Fiber x →ₗ[𝕜] A.Fiber (g • x))
    (F : A.pullback (ContinuousMap.snd : C(G × X, X)) ⟶
      A.pullback ⟨fun q : G × X ↦ q.1 • q.2, ContinuousSMul.continuous_smul⟩)
    (hF : ∀ g x, F.fiberMap (g, x) = a g x) :
    Continuous fun q : G × TotalSpace Unit A.Fiber ↦
      (⟨q.1 • q.2.proj, a q.1 q.2.proj q.2.snd⟩ : TotalSpace Unit A.Fiber) := by
  -- The map `(g, v) ↦ v`, read over `(g, π v)` in the pullback along the projection.
  have hb : Continuous fun q : G × TotalSpace Unit A.Fiber ↦ (q.1, q.2.proj) :=
    continuous_fst.prodMk (A.continuous_proj.comp continuous_snd)
  have hin : Continuous fun q : G × TotalSpace Unit A.Fiber ↦
      (⟨(q.1, q.2.proj), q.2.snd⟩ :
        TotalSpace Unit (A.pullback (ContinuousMap.snd : C(G × X, X))).Fiber) :=
    (A.continuous_mk_pullback_iff (ContinuousMap.snd : C(G × X, X)) hb fun q ↦ q.2.snd).2
      continuous_snd
  refine ((A.continuous_pullbackLift _).comp (F.continuous_totalSpaceMap.comp hin)).congr
    fun q ↦ ?_
  simp only [Function.comp_apply, pullbackLift_mk, hF]
  -- Both sides are `⟨q.1 • q.2.proj, a q.1 q.2.proj q.2.snd⟩` once the projection and the action
  -- map are applied to `(q.1, q.2.proj)`.
  rfl

end PullbackHom

/-! ### The diagonal action on a tensor product -/

section Tensor

/-- Kronecker products of fibre maps that agree on the total spaces of the two factors agree on the
total space of the tensor product. -/
private theorem mk_kronecker_congr {z y y' : X} (h : y = y')
    {f : A.Fiber z →L[𝕜] A.Fiber y} {f' : A.Fiber z →L[𝕜] A.Fiber y'}
    {k : D.Fiber z →L[𝕜] D.Fiber y} {k' : D.Fiber z →L[𝕜] D.Fiber y'}
    (hf : ∀ a, (⟨y, f a⟩ : TotalSpace Unit A.Fiber) = ⟨y', f' a⟩)
    (hk : ∀ d, (⟨y, k d⟩ : TotalSpace Unit D.Fiber) = ⟨y', k' d⟩)
    (v : (FiniteRankAtlas.tensor A D).Fiber z) :
    (⟨y, f.kronecker k v⟩ : TotalSpace Unit (FiniteRankAtlas.tensor A D).Fiber) =
      ⟨y', f'.kronecker k' v⟩ := by
  subst h
  obtain rfl : f = f' := ContinuousLinearMap.ext fun a ↦ TotalSpace.mk_inj.1 (hf a)
  obtain rfl : k = k' := ContinuousLinearMap.ext fun d ↦ TotalSpace.mk_inj.1 (hk d)
  rfl

/-- **The diagonal action on a tensor product.** Two actions of `G` on atlases `A` and `D` give the
action `g • (v ⊗ w) = g • v ⊗ g • w` on `tensor A D`, the Kronecker product of the two actions on
every fibre. -/
noncomputable def tensor (α : A.LinearAction G) (β : D.LinearAction G) :
    (FiniteRankAtlas.tensor A D).LinearAction G where
  act g x := ((α.actCLM g x).kronecker (β.actCLM g x)).toLinearMap
  mk_act_one x v :=
    (mk_kronecker_congr (one_smul G x) (f' := ContinuousLinearMap.id 𝕜 _)
      (k' := ContinuousLinearMap.id 𝕜 _) (by simpa using α.mk_act_one x)
      (by simpa using β.mk_act_one x) v).trans
      (TotalSpace.mk_inj.2 (DFunLike.congr_fun id_kronecker_id v))
  mk_act_mul g h x v :=
    (mk_kronecker_congr (mul_smul g h x) (f' := (α.actCLM g (h • x)).comp (α.actCLM h x))
      (k' := (β.actCLM g (h • x)).comp (β.actCLM h x)) (by simpa using α.mk_act_mul g h x)
      (by simpa using β.mk_act_mul g h x) v).trans
      (TotalSpace.mk_inj.2 (DFunLike.congr_fun (kronecker_comp_kronecker _ _ _ _) v).symm)
  continuous_act := by
    have := α.continuousSMul
    -- Over `G × X` the action is the tensor product of the bundle maps of the two actions.
    refine continuous_of_pullbackHom
      (fun g x ↦ ((α.actCLM g x).kronecker (β.actCLM g x)).toLinearMap)
      ((pullbackTensorIso _ A D).inv ≫
      FiniteRankAtlas.tensorHom α.toPullbackHom β.toPullbackHom ≫ (pullbackTensorIso _ A D).hom)
      fun g x ↦ ?_
    refine LinearMap.ext fun v ↦ ?_
    rw [← Hom.fiberCLM_apply, fiberCLM_comp, fiberCLM_comp, fiberCLM_pullbackTensorIso_inv,
      fiberCLM_pullbackTensorIso_hom, fiberCLM_tensorHom, fiberCLM_toPullbackHom,
      fiberCLM_toPullbackHom]
    -- The two comparison isomorphisms are identities between fibres that agree only after
    -- unfolding `pullback`, so `ContinuousLinearMap.id_comp` cannot rewrite them; they cancel by
    -- `rfl`.
    rfl

/-- On every fibre, the diagonal action on a tensor product is the Kronecker product of the two
actions. -/
@[simp]
theorem actCLM_tensor (α : A.LinearAction G) (β : D.LinearAction G) (g : G) (x : X) :
    (α.tensor β).actCLM g x = (α.actCLM g x).kronecker (β.actCLM g x) :=
  ContinuousLinearMap.ext fun _ ↦ rfl

end Tensor

/-- A bundle map intertwines two actions exactly when its continuous linear fibre maps do. -/
theorem forall_fiberMap_act_iff {α : A.LinearAction G} {β : D.LinearAction G} {φ : A ⟶ D} :
    (∀ g x v, φ.fiberMap (g • x) (α.act g x v) = β.act g x (φ.fiberMap x v)) ↔
      ∀ g x, (φ.fiberCLM (g • x)).comp (α.actCLM g x) = (β.actCLM g x).comp (φ.fiberCLM x) :=
  ⟨fun h g x ↦ ContinuousLinearMap.ext fun v ↦ by simpa using h g x v,
    fun h g x v ↦ by simpa using DFunLike.congr_fun (h g x) v⟩

/-- **Tensor products of equivariant bundle maps are equivariant.** -/
theorem fiberMap_tensorHom_tensor_act {A' D' : FiniteRankAtlas 𝕜 X} {α : A.LinearAction G}
    {α' : A'.LinearAction G} {β : D.LinearAction G} {β' : D'.LinearAction G} {f : A ⟶ A'}
    {k : D ⟶ D'} (hf : ∀ g x v, f.fiberMap (g • x) (α.act g x v) = α'.act g x (f.fiberMap x v))
    (hk : ∀ g x v, k.fiberMap (g • x) (β.act g x v) = β'.act g x (k.fiberMap x v)) (g : G)
    (x : X) (v : (FiniteRankAtlas.tensor A D).Fiber x) :
    (tensorHom f k).fiberMap (g • x) ((α.tensor β).act g x v) =
      (α'.tensor β').act g x ((tensorHom f k).fiberMap x v) := by
  refine forall_fiberMap_act_iff.2 (fun g x ↦ ?_) g x v
  rw [fiberCLM_tensorHom, fiberCLM_tensorHom, actCLM_tensor, actCLM_tensor,
    kronecker_comp_kronecker, kronecker_comp_kronecker, forall_fiberMap_act_iff.1 hf,
    forall_fiberMap_act_iff.1 hk]

end FiniteRankAtlas.LinearAction

namespace EquivariantFiniteRankAtlas

open ContinuousLinearMap FiniteRankAtlas.LinearAction

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {G : Type w} [Monoid G] [TopologicalSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X]

/-- The tensor product of two `G`-vector bundles, with the diagonal action. -/
-- Expose the underlying bundle so that tensor products of equivariant bundle maps, defined below on
-- the underlying bundles, have the right source and target.
@[expose]
noncomputable def tensor (A D : EquivariantFiniteRankAtlas 𝕜 G X) :
    EquivariantFiniteRankAtlas 𝕜 G X where
  toFiniteRankAtlas := A.toFiniteRankAtlas ⊗ D.toFiniteRankAtlas
  action := A.action.tensor D.action

variable [ContinuousSMul G X]

/-- The trivial representation acts on the trivial bundle `X × 𝕜ⁿ` by the identity of every
fibre. -/
@[simp]
theorem actCLM_trivial_representationTrivial {n : ℕ}
    (hρ : Continuous fun q : G × (Fin n → 𝕜) ↦ Representation.trivial 𝕜 G (Fin n → 𝕜) q.1 q.2)
    (g : G) (x : X) :
    (trivial X (Representation.trivial 𝕜 G (Fin n → 𝕜)) hρ).action.actCLM g x =
      ContinuousLinearMap.id 𝕜 (Fin n → 𝕜) :=
  ContinuousLinearMap.ext fun v ↦ Representation.trivial_apply 𝕜 g v

/-- The tensor product of `G`-vector bundles, with the trivial line bundle and the trivial action as
unit. The tensor products of equivariant bundle maps, the associator and the unitors are those of
the underlying bundles, which are equivariant. -/
noncomputable instance instMonoidalCategoryStruct :
    MonoidalCategoryStruct (EquivariantFiniteRankAtlas 𝕜 G X) where
  tensorObj := tensor
  whiskerLeft A _ _ k :=
    ⟨A.toFiniteRankAtlas ◁ k.hom, fiberMap_tensorHom_tensor_act (fun _ _ _ ↦ rfl) k.comm⟩
  whiskerRight f D :=
    ⟨f.hom ▷ D.toFiniteRankAtlas, fiberMap_tensorHom_tensor_act f.comm fun _ _ _ ↦ rfl⟩
  tensorHom f k := ⟨f.hom ⊗ₘ k.hom, fiberMap_tensorHom_tensor_act f.comm k.comm⟩
  tensorUnit := trivial X (Representation.trivial 𝕜 G (Fin 1 → 𝕜))
    (continuous_snd.congr fun q ↦ (Representation.trivial_apply 𝕜 q.1 q.2).symm)
  associator A D C :=
    isoMk (A := tensor (tensor A D) C) (D := tensor A (tensor D C))
      (α_ A.toFiniteRankAtlas D.toFiniteRankAtlas C.toFiniteRankAtlas) <|
      forall_fiberMap_act_iff.2 fun g x ↦ by
        simp only [tensor, actCLM_tensor, FiniteRankAtlas.fiberCLM_associator_hom]
        exact kroneckerAssoc_comp_kronecker _ _ _
  leftUnitor A := isoMk (λ_ A.toFiniteRankAtlas) <| forall_fiberMap_act_iff.2 fun g x ↦ by
    have h2 := FiniteRankAtlas.fiberCLM_leftUnitor_hom A.toFiniteRankAtlas
    simp only [tensor, actCLM_tensor, actCLM_trivial_representationTrivial]
    exact (congrArg (· ∘L _) (h2 (g • x))).trans
      ((kroneckerLid_comp_kronecker _).trans (congrArg (_ ∘L ·) (h2 x).symm))
  rightUnitor A := isoMk (ρ_ A.toFiniteRankAtlas) <| forall_fiberMap_act_iff.2 fun g x ↦ by
    have h2 := FiniteRankAtlas.fiberCLM_rightUnitor_hom A.toFiniteRankAtlas
    simp only [tensor, actCLM_tensor, actCLM_trivial_representationTrivial]
    exact (congrArg (· ∘L _) (h2 (g • x))).trans
      ((kroneckerRid_comp_kronecker _).trans (congrArg (_ ∘L ·) (h2 x).symm))

variable {A A' D D' C : EquivariantFiniteRankAtlas 𝕜 G X}

/-- The monoidal tensor product of `G`-vector bundles is
`TauCeti.EquivariantFiniteRankAtlas.tensor`. -/
theorem tensorObj_def (A D : EquivariantFiniteRankAtlas 𝕜 G X) : A ⊗ D = tensor A D := (rfl)

/-- The underlying bundle of a tensor product of `G`-vector bundles is the tensor product of the
underlying bundles. -/
@[simp]
theorem tensorObj_toFiniteRankAtlas (A D : EquivariantFiniteRankAtlas 𝕜 G X) :
    (A ⊗ D).toFiniteRankAtlas = A.toFiniteRankAtlas ⊗ D.toFiniteRankAtlas := (rfl)

/-- On every fibre, the action on a tensor product of `G`-vector bundles is the Kronecker product
of the two actions. -/
@[simp]
theorem actCLM_tensorObj (A D : EquivariantFiniteRankAtlas 𝕜 G X) (g : G) (x : X) :
    (A ⊗ D).action.actCLM g x = (A.action.actCLM g x).kronecker (D.action.actCLM g x) :=
  actCLM_tensor _ _ g x

/-- The underlying bundle of the tensor unit is the trivial line bundle. -/
@[simp]
theorem tensorUnit_toFiniteRankAtlas :
    (𝟙_ (EquivariantFiniteRankAtlas 𝕜 G X)).toFiniteRankAtlas = 𝟙_ (FiniteRankAtlas 𝕜 X) := (rfl)

/-- The group acts trivially on the tensor unit. -/
@[simp]
theorem actCLM_tensorUnit (g : G) (x : X) :
    (𝟙_ (EquivariantFiniteRankAtlas 𝕜 G X)).action.actCLM g x =
      ContinuousLinearMap.id 𝕜 (Fin 1 → 𝕜) :=
  actCLM_trivial_representationTrivial _ g x

/-- The tensor product of equivariant bundle maps is the tensor product of the bundle maps. -/
@[simp]
theorem tensorHom_hom (f : A ⟶ A') (k : D ⟶ D') : (f ⊗ₘ k).hom = f.hom ⊗ₘ k.hom := (rfl)

/-- Whiskering of `G`-vector bundles is whiskering of the underlying bundles. -/
@[simp]
theorem whiskerLeft_hom (A : EquivariantFiniteRankAtlas 𝕜 G X) (k : D ⟶ D') :
    (A ◁ k).hom = A.toFiniteRankAtlas ◁ k.hom := (rfl)

/-- Whiskering of `G`-vector bundles is whiskering of the underlying bundles. -/
@[simp]
theorem whiskerRight_hom (f : A ⟶ A') (D : EquivariantFiniteRankAtlas 𝕜 G X) :
    (f ▷ D).hom = f.hom ▷ D.toFiniteRankAtlas := (rfl)

/-- The associator of `G`-vector bundles is the associator of the underlying bundles. -/
@[simp]
theorem associator_hom_hom (A D C : EquivariantFiniteRankAtlas 𝕜 G X) :
    (α_ A D C).hom.hom = (α_ A.toFiniteRankAtlas D.toFiniteRankAtlas C.toFiniteRankAtlas).hom :=
  isoMk_hom_hom (G := G) _ _

/-- The inverse associator of `G`-vector bundles is that of the underlying bundles. -/
@[simp]
theorem associator_inv_hom (A D C : EquivariantFiniteRankAtlas 𝕜 G X) :
    (α_ A D C).inv.hom = (α_ A.toFiniteRankAtlas D.toFiniteRankAtlas C.toFiniteRankAtlas).inv :=
  isoMk_inv_hom (G := G) _ _

/-- The left unitor of `G`-vector bundles is the left unitor of the underlying bundles. -/
@[simp]
theorem leftUnitor_hom_hom (A : EquivariantFiniteRankAtlas 𝕜 G X) :
    (λ_ A).hom.hom = (λ_ A.toFiniteRankAtlas).hom := isoMk_hom_hom _ _

/-- The inverse left unitor of `G`-vector bundles is that of the underlying bundles. -/
@[simp]
theorem leftUnitor_inv_hom (A : EquivariantFiniteRankAtlas 𝕜 G X) :
    (λ_ A).inv.hom = (λ_ A.toFiniteRankAtlas).inv := isoMk_inv_hom _ _

/-- The right unitor of `G`-vector bundles is the right unitor of the underlying bundles. -/
@[simp]
theorem rightUnitor_hom_hom (A : EquivariantFiniteRankAtlas 𝕜 G X) :
    (ρ_ A).hom.hom = (ρ_ A.toFiniteRankAtlas).hom := isoMk_hom_hom _ _

/-- The inverse right unitor of `G`-vector bundles is that of the underlying bundles. -/
@[simp]
theorem rightUnitor_inv_hom (A : EquivariantFiniteRankAtlas 𝕜 G X) :
    (ρ_ A).inv.hom = (ρ_ A.toFiniteRankAtlas).inv := isoMk_inv_hom _ _

variable (𝕜 G X) in
/-- The forgetful functor preserves tensor products, the unit and the structure isomorphisms on the
nose, so the monoidal structure of `G`-vector bundles is induced from that of bundles. -/
noncomputable def inducingFunctorData : Monoidal.InducingFunctorData (forget 𝕜 G X) where
  -- In the laws below the identity comparisons have objects written through `forget`, which agree
  -- with the underlying bundles only after unfolding it, so `simp` cannot cancel them; each law
  -- is restated by `change` with explicit identities of the underlying bundles.
  μIso _ _ := Iso.refl _
  whiskerLeft_eq _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerRight_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  tensorHom_eq _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  εIso := Iso.refl _
  associator_eq A D C := by
    rw [forget_map, associator_hom_hom]
    change _ = (𝟙 ((A.toFiniteRankAtlas ⊗ D.toFiniteRankAtlas) ⊗ C.toFiniteRankAtlas) ≫
      (𝟙 (A.toFiniteRankAtlas ⊗ D.toFiniteRankAtlas) ⊗ₘ 𝟙 C.toFiniteRankAtlas)) ≫
        (α_ A.toFiniteRankAtlas D.toFiniteRankAtlas C.toFiniteRankAtlas).hom ≫
          ((𝟙 A.toFiniteRankAtlas ⊗ₘ 𝟙 (D.toFiniteRankAtlas ⊗ C.toFiniteRankAtlas)) ≫
            𝟙 (A.toFiniteRankAtlas ⊗ (D.toFiniteRankAtlas ⊗ C.toFiniteRankAtlas)))
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
  leftUnitor_eq A := by
    rw [forget_map, leftUnitor_hom_hom]
    change _ = (𝟙 (𝟙_ (FiniteRankAtlas 𝕜 X) ⊗ A.toFiniteRankAtlas) ≫
      (𝟙 (𝟙_ (FiniteRankAtlas 𝕜 X)) ⊗ₘ 𝟙 A.toFiniteRankAtlas)) ≫ (λ_ A.toFiniteRankAtlas).hom
    simp only [id_tensorHom_id, Category.id_comp]
  rightUnitor_eq A := by
    rw [forget_map, rightUnitor_hom_hom]
    change _ = (𝟙 (A.toFiniteRankAtlas ⊗ 𝟙_ (FiniteRankAtlas 𝕜 X)) ≫
      (𝟙 A.toFiniteRankAtlas ⊗ₘ 𝟙 (𝟙_ (FiniteRankAtlas 𝕜 X)))) ≫ (ρ_ A.toFiniteRankAtlas).hom
    simp only [id_tensorHom_id, Category.id_comp]

/-- `G`-vector bundles form a monoidal category under the tensor product with the diagonal action.
The coherence laws are those of the underlying bundles. -/
noncomputable instance instMonoidalCategory : MonoidalCategory (EquivariantFiniteRankAtlas 𝕜 G X) :=
  Monoidal.induced (forget 𝕜 G X) (inducingFunctorData 𝕜 G X)

/-- Forgetting the action is a monoidal functor, with identity comparison maps. -/
noncomputable instance instMonoidalForget : (forget 𝕜 G X).Monoidal :=
  Monoidal.fromInducedMonoidal (forget 𝕜 G X) (inducingFunctorData 𝕜 G X)

/-- The unit comparison of the forgetful functor is the identity. -/
@[simp]
theorem forget_ε : Functor.LaxMonoidal.ε (forget 𝕜 G X) = 𝟙 _ := (rfl)

/-- The inverse unit comparison of the forgetful functor is the identity. -/
@[simp]
theorem forget_η : Functor.OplaxMonoidal.η (forget 𝕜 G X) = 𝟙 _ := (rfl)

/-- The tensor comparison of the forgetful functor is the identity. -/
@[simp]
theorem forget_μ (A D : EquivariantFiniteRankAtlas 𝕜 G X) :
    Functor.LaxMonoidal.μ (forget 𝕜 G X) A D = 𝟙 _ := (rfl)

/-- The inverse tensor comparison of the forgetful functor is the identity. -/
@[simp]
theorem forget_δ (A D : EquivariantFiniteRankAtlas 𝕜 G X) :
    Functor.OplaxMonoidal.δ (forget 𝕜 G X) A D = 𝟙 _ := (rfl)

/-- The tensor product of equivariant bundle maps is additive in each variable. -/
instance instMonoidalPreadditive : MonoidalPreadditive (EquivariantFiniteRankAtlas 𝕜 G X) :=
  monoidalPreadditive_of_faithful (forget 𝕜 G X)

/-- The braiding `A ⊗ D ≅ D ⊗ A` of `G`-vector bundles, the braiding of the underlying bundles,
which swaps the Kronecker coordinates on every fibre and is equivariant. -/
noncomputable def tensorComm (A D : EquivariantFiniteRankAtlas 𝕜 G X) : A ⊗ D ≅ D ⊗ A :=
  isoMk (β_ A.toFiniteRankAtlas D.toFiniteRankAtlas) <|
    forall_fiberMap_act_iff.2 fun g x ↦ by
      have h := FiniteRankAtlas.fiberCLM_tensorComm_hom A.toFiniteRankAtlas D.toFiniteRankAtlas
      rw [actCLM_tensorObj, actCLM_tensorObj]
      exact (congrArg (· ∘L _) (h (g • x))).trans
        ((kroneckerComm_comp_kronecker _ _).trans (congrArg (_ ∘L ·) (h x).symm))

/-- The braiding of `G`-vector bundles is the braiding of the underlying bundles. -/
@[simp]
theorem tensorComm_hom_hom (A D : EquivariantFiniteRankAtlas 𝕜 G X) :
    (tensorComm A D).hom.hom = (β_ A.toFiniteRankAtlas D.toFiniteRankAtlas).hom :=
  isoMk_hom_hom _ _

/-- The inverse braiding of `G`-vector bundles is that of the underlying bundles. -/
@[simp]
theorem tensorComm_inv_hom (A D : EquivariantFiniteRankAtlas 𝕜 G X) :
    (tensorComm A D).inv.hom = (β_ A.toFiniteRankAtlas D.toFiniteRankAtlas).inv :=
  isoMk_inv_hom _ _

/-- The braiding `tensorComm` of `G`-vector bundles, inherited from the underlying bundles along the
faithful forgetful functor. -/
noncomputable instance instBraidedCategory : BraidedCategory (EquivariantFiniteRankAtlas 𝕜 G X) :=
  .ofFaithful (forget 𝕜 G X) tensorComm fun A D ↦ by
    rw [forget_μ, forget_μ, forget_map, tensorComm_hom_hom]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The braiding of `G`-vector bundles is `tensorComm`. -/
theorem braiding_eq_tensorComm (A D : EquivariantFiniteRankAtlas 𝕜 G X) :
    β_ A D = tensorComm A D := (rfl)

/-- Forgetting the action is a braided monoidal functor. -/
noncomputable instance instBraidedForget : (forget 𝕜 G X).Braided where
  braided A D := by
    rw [forget_μ, forget_μ, forget_map, braiding_eq_tensorComm, tensorComm_hom_hom]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- `G`-vector bundles form a symmetric monoidal category: the braiding is symmetric because it is
on the underlying bundles. -/
noncomputable instance instSymmetricCategory :
    SymmetricCategory (EquivariantFiniteRankAtlas 𝕜 G X) :=
  .ofFaithful (forget 𝕜 G X)

end EquivariantFiniteRankAtlas

end TauCeti
