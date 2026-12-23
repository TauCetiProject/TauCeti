/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Equivariant.Monoidal
public import TauCeti.Topology.VectorBundle.FiberCast

/-!
# Pullback of equivariant variable-rank vector bundles

Let a monoid `G` carrying a topology act on topological spaces `X` and `Y`, continuously on `Y`,
and let `f : C(Y, X)` be equivariant, `f (g • y) = g • f y`. A `G`-vector bundle `A` over `X`
pulls back to a `G`-vector bundle `A.pullback f hf` over `Y`: its underlying bundle is the pullback
`TauCeti.FiniteRankAtlas.pullback` of the underlying bundle of `A`, whose fibre over `y` is the
fibre of `A` over `f y`, and `g` maps it to the fibre over `g • y` by the action of `g` on `A`,
from the fibre over `f y` to the fibre over `g • f y = f (g • y)`. Read in the total space of `A`
through the canonical lift, the pulled-back action is the action on `A`
(`TauCeti.FiniteRankAtlas.LinearAction.pullbackLift_mk_pullback_act`).

Equivariant bundle maps pull back to equivariant bundle maps, giving an additive functor
`TauCeti.EquivariantFiniteRankAtlas.pullbackFunctor` from `G`-vector bundles over `X` to `G`-vector
bundles over `Y`, which lifts the non-equivariant pullback functor along the forgetful functors.
Pullback along the identity is naturally isomorphic to the identity functor, pullback along a
composite of equivariant maps is naturally isomorphic to the composite of the pullbacks, and
pullback is a monoidal functor: the tensor product and the trivial line bundle pull back to the
tensor product of the pullbacks and the trivial line bundle, by the identity on every fibre. In
particular `TauCeti.SplitK0.mapRingHom` of the pullback functor is a ring homomorphism between the
split Grothendieck rings of `G`-vector bundles over `X` and over `Y`, the equivariant counterpart
of `TauCeti.TopologicalKZero.pullbackRingHom`.

## Main definitions

* `TauCeti.FiniteRankAtlas.LinearAction.pullback`: the pullback of an action along an equivariant
  map.
* `TauCeti.EquivariantFiniteRankAtlas.pullback`: the pullback of a `G`-vector bundle, and
  `TauCeti.EquivariantFiniteRankAtlas.pullbackMap`, the pullback of an equivariant bundle map.
* `TauCeti.EquivariantFiniteRankAtlas.pullbackFunctor`: the additive pullback functor.
* `TauCeti.EquivariantFiniteRankAtlas.pullbackIdIso`, `pullbackCompIso` and their functorial forms
  `pullbackFunctorIdIso`, `pullbackFunctorCompIso`.

## Main results

* `TauCeti.EquivariantFiniteRankAtlas.pullbackFunctor_comp_forget`: forgetting the action after
  pulling back is pulling back the underlying bundle.
* `TauCeti.EquivariantFiniteRankAtlas.instMonoidalPullbackFunctor`: pullback is a monoidal functor.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1 and §2, for the pullback of
  `G`-vector bundles along `G`-maps and the induced ring homomorphisms of `K_G`.
-/

public section

open Bundle CategoryTheory MonoidalCategory

namespace TauCeti

universe u v w z z'

namespace FiniteRankAtlas.LinearAction

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]
  {Y : Type z} [TopologicalSpace Y] {G : Type w} [Monoid G] [TopologicalSpace G]
  [MulAction G X] [MulAction G Y] {A : FiniteRankAtlas 𝕜 X} {f : C(Y, X)}
  (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y)

/-- The fibre map of an action, followed by the identification of the fibres over `g • f y` and
`f (g • y)`, does not move points of the total space. -/
private theorem mk_fiberCast_act (α : A.LinearAction G) (g : G) (y : Y) (v : A.Fiber (f y)) :
    (⟨f (g • y), fiberCast (R := 𝕜) (E := A.Fiber) (hf g y).symm (α.act g (f y) v)⟩ :
      TotalSpace Unit A.Fiber) = ⟨g • f y, α.act g (f y) v⟩ :=
  mk_fiberCast _ _

variable [ContinuousSMul G Y]

/-- **The pullback of an action along an equivariant map.** An action of `G` on `A` and a
continuous map `f` intertwining the actions of `G` on `Y` and `X` give an action on `A.pullback f`:
the element `g` maps the fibre over `y`, the fibre of `A` over `f y`, to the fibre of `A` over
`g • f y` by the action on `A`, identified with the fibre over `f (g • y)`. -/
noncomputable def pullback (α : A.LinearAction G) : (A.pullback f).LinearAction G where
  act g y := (fiberCast (R := 𝕜) (E := A.Fiber) (hf g y).symm).toLinearMap ∘ₗ α.act g (f y)
  mk_act_one y v := A.pullback_totalSpace_ext f (one_smul G y) <| by
    rw [pullbackLift_mk, pullbackLift_mk]
    exact (mk_fiberCast_act hf α 1 y v).trans (α.mk_act_one (f y) v)
  mk_act_mul g h y v := A.pullback_totalSpace_ext f (mul_smul g h y) <| by
    rw [pullbackLift_mk, pullbackLift_mk]
    -- Read in `A`, both sides are the action of `g * h`, respectively of `g` after `h`, on `A`.
    exact (mk_fiberCast_act hf α (g * h) y v).trans <| (α.mk_act_mul g h (f y) v).trans <|
      (α.mk_act_congr g (mk_fiberCast_act hf α h y v)).symm.trans
        (mk_fiberCast_act hf α g (h • y) _).symm
  continuous_act := by
    refine (A.continuous_totalSpace_pullback_iff f).2
      ⟨continuous_fst.smul ((A.pullback f).continuous_proj.comp continuous_snd), ?_⟩
    -- Read in `A` through the canonical lift, the pulled-back action is the action on `A`.
    refine (α.continuous_act.comp (continuous_fst.prodMk
      ((A.continuous_pullbackLift f).comp continuous_snd))).congr fun ⟨g, ⟨y, v⟩⟩ ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, pullbackLift_mk, pullbackLift_mk]
    exact (mk_fiberCast_act hf α g y v).symm

variable (α : A.LinearAction G)

/-- The pulled-back action is the action on `A`, followed by the identification of the fibres over
`g • f y` and `f (g • y)`. -/
@[simp]
theorem pullback_act (g : G) (y : Y) (v : (A.pullback f).Fiber y) :
    (α.pullback hf).act g y v =
      fiberCast (R := 𝕜) (E := A.Fiber) (hf g y).symm (α.act g (f y) v) := (rfl)

/-- **Read in the total space of `A`, the pulled-back action is the action on `A`.** -/
theorem pullbackLift_mk_pullback_act (g : G) (y : Y) (v : (A.pullback f).Fiber y) :
    A.pullbackLift f ⟨g • y, (α.pullback hf).act g y v⟩ = ⟨g • f y, α.act g (f y) v⟩ :=
  (A.pullbackLift_mk f _ _).trans (mk_fiberCast_act hf α g y v)

/-- On every fibre, the pulled-back action is the action on `A`, followed by the identification of
the fibres over `g • f y` and `f (g • y)`. -/
@[simp]
theorem actCLM_pullback (g : G) (y : Y) :
    (α.pullback hf).actCLM g y =
      (fiberCast (R := 𝕜) (E := A.Fiber) (hf g y).symm :
        A.Fiber (g • f y) →L[𝕜] A.Fiber (f (g • y))).comp (α.actCLM g (f y)) :=
  ContinuousLinearMap.ext fun v ↦ (actCLM_apply _ g y v).trans <|
    congrArg (fiberCast (R := 𝕜) (E := A.Fiber) (hf g y).symm) (actCLM_apply α g (f y) v).symm

end FiniteRankAtlas.LinearAction

namespace EquivariantFiniteRankAtlas

open FiniteRankAtlas.LinearAction

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {G : Type w} [Monoid G] [TopologicalSpace G]
  {X : Type u} [TopologicalSpace X] [MulAction G X] {Y : Type z} [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {f : C(Y, X)} (hf : ∀ (g : G) (y : Y), f (g • y) = g • f y)

variable (f) in
/-- **The pullback of a `G`-vector bundle along an equivariant map**, the pullback of the
underlying bundle with the pulled-back action. -/
-- Expose the underlying bundle so that the fibres of the pullback reduce to fibres of `A`.
@[expose]
noncomputable def pullback (A : EquivariantFiniteRankAtlas 𝕜 G X) :
    EquivariantFiniteRankAtlas 𝕜 G Y where
  toFiniteRankAtlas := A.toFiniteRankAtlas.pullback f
  action := A.action.pullback hf

variable {A D C : EquivariantFiniteRankAtlas 𝕜 G X}

/-- The underlying bundle of the pullback of a `G`-vector bundle is the pullback of its underlying
bundle. -/
@[simp]
theorem toFiniteRankAtlas_pullback :
    (A.pullback f hf).toFiniteRankAtlas = A.toFiniteRankAtlas.pullback f := (rfl)

/-- The action on the pullback of a `G`-vector bundle is the pulled-back action. -/
-- Not `@[simp]`: after this rewrite the implicit atlas is still
-- `(A.pullback f hf).toFiniteRankAtlas`, so neither `FiniteRankAtlas.LinearAction.pullback_act` nor
-- `FiniteRankAtlas.LinearAction.actCLM_pullback` matches at reducible transparency, and simp would
-- block `act_pullback` and `actCLM_pullback`.
theorem pullback_action : (A.pullback f hf).action = A.action.pullback hf := (rfl)

/-- On every fibre, the action on the pullback of a `G`-vector bundle is the action on `A`,
followed by the identification of the fibres over `g • f y` and `f (g • y)`. -/
@[simp]
theorem actCLM_pullback (g : G) (y : Y) :
    (A.pullback f hf).action.actCLM g y =
      (fiberCast (R := 𝕜) (E := A.Fiber) (hf g y).symm :
        A.Fiber (g • f y) →L[𝕜] A.Fiber (f (g • y))).comp (A.action.actCLM g (f y)) :=
  FiniteRankAtlas.LinearAction.actCLM_pullback hf A.action g y

/-- The action on the pullback of a `G`-vector bundle applies the action on `A`, followed by the
identification of the fibres over `g • f y` and `f (g • y)`. -/
@[simp]
theorem act_pullback (g : G) (y : Y) (v : (A.pullback f hf).Fiber y) :
    (A.pullback f hf).action.act g y v =
      fiberCast (R := 𝕜) (E := A.Fiber) (hf g y).symm (A.action.act g (f y) v) := (rfl)

variable (f) in
/-- The pullback of an equivariant bundle map along an equivariant map. -/
noncomputable def pullbackMap (φ : A ⟶ D) : A.pullback f hf ⟶ D.pullback f hf where
  hom := FiniteRankAtlas.pullbackMap f φ.hom
  comm g y v := by
    rw [FiniteRankAtlas.fiberMap_pullbackMap, FiniteRankAtlas.fiberMap_pullbackMap]
    exact (apply_fiberCast (R := 𝕜) (E := A.Fiber) (E' := D.Fiber) (fun x ↦ φ.hom.fiberMap x)
      (hf g y).symm _).trans
        (congrArg (fiberCast (R := 𝕜) (E := D.Fiber) (hf g y).symm) (φ.comm g (f y) v))

/-- The pullback of an equivariant bundle map is the pullback of its underlying bundle map. -/
@[simp]
theorem pullbackMap_hom (φ : A ⟶ D) :
    (pullbackMap f hf φ).hom = FiniteRankAtlas.pullbackMap f φ.hom := (rfl)

variable (f) in
/-- Pullback preserves identities. -/
@[simp]
theorem pullbackMap_id : pullbackMap f hf (𝟙 A) = 𝟙 (A.pullback f hf) :=
  hom_ext (FiniteRankAtlas.pullbackMap_id f)

variable (f) in
/-- Pullback preserves composition. -/
@[simp]
theorem pullbackMap_comp (φ : A ⟶ D) (ψ : D ⟶ C) :
    pullbackMap f hf (φ ≫ ψ) = pullbackMap f hf φ ≫ pullbackMap f hf ψ :=
  hom_ext (FiniteRankAtlas.pullbackMap_comp f φ.hom ψ.hom)

variable (f) in
/-- Pullback is additive on equivariant bundle maps. -/
@[simp]
theorem pullbackMap_add (φ ψ : A ⟶ D) :
    pullbackMap f hf (φ + ψ) = pullbackMap f hf φ + pullbackMap f hf ψ :=
  hom_ext (FiniteRankAtlas.pullbackMap_add f φ.hom ψ.hom)

variable (𝕜 G f) in
/-- **Pullback of `G`-vector bundles** and their equivariant bundle maps along an equivariant
continuous map. -/
-- Expose the object and morphism assignments so that the pulled-back objects and maps are those of
-- `pullback` and `pullbackMap`.
@[expose]
noncomputable def pullbackFunctor :
    EquivariantFiniteRankAtlas 𝕜 G X ⥤ EquivariantFiniteRankAtlas 𝕜 G Y where
  obj A := A.pullback f hf
  map φ := pullbackMap f hf φ

@[simp]
theorem pullbackFunctor_obj (A : EquivariantFiniteRankAtlas 𝕜 G X) :
    (pullbackFunctor 𝕜 G f hf).obj A = A.pullback f hf := (rfl)

@[simp]
theorem pullbackFunctor_map (φ : A ⟶ D) :
    (pullbackFunctor 𝕜 G f hf).map φ = pullbackMap f hf φ := (rfl)

/-- The underlying bundle map of a pulled-back equivariant bundle map is the pulled-back bundle
map. -/
-- `pullbackFunctor_map` followed by `pullbackMap_hom`, in one step: inside the coherence laws below
-- `simp` cannot chain the two, because after the first rewrite the morphism is typed with objects
-- written through the functor.
theorem pullbackFunctor_map_hom (φ : A ⟶ D) :
    ((pullbackFunctor 𝕜 G f hf).map φ).hom = FiniteRankAtlas.pullbackMap f φ.hom := (rfl)

/-- Pullback of `G`-vector bundles is additive; in particular it preserves the zero bundle and
Whitney sums. -/
instance : (pullbackFunctor 𝕜 G f hf).Additive where
  map_add := pullbackMap_add f hf _ _

/-- Forgetting the action after pulling back a `G`-vector bundle is pulling back its underlying
bundle. -/
theorem pullbackFunctor_comp_forget :
    pullbackFunctor 𝕜 G f hf ⋙ forget 𝕜 G Y =
      forget 𝕜 G X ⋙ FiniteRankAtlas.pullbackFunctor 𝕜 f := (rfl)

/-! ### Pullback along the identity and along composites -/

section Functoriality

variable [ContinuousSMul G X]

variable (A) in
/-- Pullback along the identity is isomorphic to the original `G`-vector bundle, by the identity on
every fibre. -/
noncomputable def pullbackIdIso :
    A.pullback (ContinuousMap.id X) (fun _ _ ↦ rfl) ≅ A :=
  isoMk (FiniteRankAtlas.pullbackIdIso A.toFiniteRankAtlas) fun g x v ↦ by
    rw [FiniteRankAtlas.fiberMap_pullbackIdIso_hom, FiniteRankAtlas.fiberMap_pullbackIdIso_hom]
    -- Along the identity, the identification of fibres in the pulled-back action is the identity.
    exact DFunLike.congr_fun (fiberCast_rfl (R := 𝕜) (E := A.Fiber) (a := g • x))
      (A.action.act g x v)

@[simp]
theorem pullbackIdIso_hom_hom :
    (pullbackIdIso A).hom.hom = (FiniteRankAtlas.pullbackIdIso A.toFiniteRankAtlas).hom :=
  isoMk_hom_hom _ _

@[simp]
theorem pullbackIdIso_inv_hom :
    (pullbackIdIso A).inv.hom = (FiniteRankAtlas.pullbackIdIso A.toFiniteRankAtlas).inv :=
  isoMk_inv_hom _ _

variable (𝕜 G X) in
/-- Pullback of `G`-vector bundles along the identity is naturally isomorphic to the identity
functor. -/
noncomputable def pullbackFunctorIdIso :
    pullbackFunctor 𝕜 G (ContinuousMap.id X) (fun _ _ ↦ rfl) ≅
      𝟭 (EquivariantFiniteRankAtlas 𝕜 G X) :=
  NatIso.ofComponents (fun A ↦ pullbackIdIso A) fun φ ↦ hom_ext <| by
    have h := (FiniteRankAtlas.pullbackFunctorIdIso 𝕜 X).hom.naturality φ.hom
    rw [FiniteRankAtlas.pullbackFunctorIdIso_hom_app,
      FiniteRankAtlas.pullbackFunctorIdIso_hom_app, Functor.id_map] at h
    rw [comp_hom, comp_hom, pullbackIdIso_hom_hom, pullbackIdIso_hom_hom]
    exact h

@[simp]
theorem pullbackFunctorIdIso_hom_app :
    (pullbackFunctorIdIso 𝕜 G X).hom.app A = (pullbackIdIso A).hom := (rfl)

@[simp]
theorem pullbackFunctorIdIso_inv_app :
    (pullbackFunctorIdIso 𝕜 G X).inv.app A = (pullbackIdIso A).inv := (rfl)

variable {Z : Type z'} [TopologicalSpace Z] [MulAction G Z] {k : C(X, Z)}
  (hk : ∀ (g : G) (x : X), k (g • x) = g • k x)

variable (A : EquivariantFiniteRankAtlas 𝕜 G Z)

/-- Pullback along a composite of equivariant maps is isomorphic to the iterated pullback, by the
identity on every fibre; the underlying bundles are literally the same. -/
noncomputable def pullbackCompIso :
    (A.pullback k hk).pullback f hf ≅
      A.pullback (k.comp f) (fun g y ↦ (congrArg k (hf g y)).trans (hk g (f y))) :=
  isoMk (Iso.refl _) fun g y v ↦ by
    simp only [Iso.refl_hom, FiniteRankAtlas.fiberMap_id]
    -- Read both sides in the total space of `A` over `k (f (g • y))`.
    refine (TotalSpace.mk_inj (F := Unit) (E := A.Fiber) (b := k (f (g • y)))).1 ?_
    refine ((A.pullbackLift_mk k _ _).symm.trans (congrArg (A.pullbackLift k)
      (mk_fiberCast (R := 𝕜) (E := (A.toFiniteRankAtlas.pullback k).Fiber) (hf g y).symm
        _))).trans ?_
    refine (FiniteRankAtlas.pullbackLift_mk _ k _ _).trans ?_
    exact (mk_fiberCast (R := 𝕜) (E := A.Fiber) (hk g (f y)).symm _).trans
      (mk_fiberCast (R := 𝕜) (E := A.Fiber) _ _).symm

@[simp]
theorem pullbackCompIso_hom_hom : (pullbackCompIso hf hk A).hom.hom = 𝟙 _ := isoMk_hom_hom _ _

@[simp]
theorem pullbackCompIso_inv_hom : (pullbackCompIso hf hk A).inv.hom = 𝟙 _ := isoMk_inv_hom _ _

variable (𝕜) in
/-- Pullback of `G`-vector bundles along a composite of equivariant maps is naturally isomorphic to
the composite of the pullback functors. -/
noncomputable def pullbackFunctorCompIso :
    pullbackFunctor 𝕜 G k hk ⋙ pullbackFunctor 𝕜 G f hf ≅
      pullbackFunctor 𝕜 G (k.comp f) (fun g y ↦ (congrArg k (hf g y)).trans (hk g (f y))) :=
  NatIso.ofComponents (pullbackCompIso hf hk) fun φ ↦ hom_ext <| by
    -- The underlying pulled-back maps agree, as pullback along a composite is the composite of
    -- the pullback functors (`FiniteRankAtlas.pullbackFunctor_comp`).
    have h : (pullbackMap f hf (pullbackMap k hk φ)).hom =
        (pullbackMap (k.comp f) (fun g y ↦ (congrArg k (hf g y)).trans (hk g (f y))) φ).hom :=
      eq_of_heq (Functor.hcongr_hom (FiniteRankAtlas.pullbackFunctor_comp f k) φ.hom)
    rw [comp_hom, comp_hom, pullbackCompIso_hom_hom, pullbackCompIso_hom_hom]
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm)

@[simp]
theorem pullbackFunctorCompIso_hom_app :
    (pullbackFunctorCompIso 𝕜 hf hk).hom.app A = (pullbackCompIso hf hk A).hom := (rfl)

@[simp]
theorem pullbackFunctorCompIso_inv_app :
    (pullbackFunctorCompIso 𝕜 hf hk).inv.app A = (pullbackCompIso hf hk A).inv := (rfl)

end Functoriality

/-! ### Pullback is monoidal -/

section Monoidal

variable [ContinuousSMul G X]

/-- The Kronecker product of two pulled-back actions is the pulled-back diagonal action. -/
private theorem kronecker_actCLM_pullback (A D : EquivariantFiniteRankAtlas 𝕜 G X) (g : G)
    (y : Y) :
    ((A.action.pullback hf).actCLM g y).kronecker ((D.action.pullback hf).actCLM g y) =
      ((A ⊗ D).action.pullback hf).actCLM g y := by
  rw [FiniteRankAtlas.LinearAction.actCLM_pullback, FiniteRankAtlas.LinearAction.actCLM_pullback,
    FiniteRankAtlas.LinearAction.actCLM_pullback, actCLM_tensorObj]
  exact (FiniteRankAtlas.fiberCast_comp_kronecker _ _ _).symm

variable (A D) in
/-- The pullback of a tensor product of `G`-vector bundles is the tensor product of the pullbacks,
by the identity on every fibre. -/
noncomputable def pullbackTensorIso :
    A.pullback f hf ⊗ D.pullback f hf ≅ (A ⊗ D).pullback f hf :=
  isoMk (FiniteRankAtlas.pullbackTensorIso f A.toFiniteRankAtlas D.toFiniteRankAtlas) <|
    fiberMap_act_of_fiberCLM_eq (FiniteRankAtlas.fiberCLM_pullbackTensorIso_hom _ _ _)
      fun g y ↦ (ContinuousLinearMap.id_comp _).trans <| ((actCLM_tensorObj _ _ g y).trans
        (kronecker_actCLM_pullback hf A D g y)).trans (ContinuousLinearMap.comp_id _).symm

@[simp]
theorem pullbackTensorIso_hom_hom :
    (pullbackTensorIso hf A D).hom.hom =
      (FiniteRankAtlas.pullbackTensorIso f A.toFiniteRankAtlas D.toFiniteRankAtlas).hom :=
  isoMk_hom_hom _ _

@[simp]
theorem pullbackTensorIso_inv_hom :
    (pullbackTensorIso hf A D).inv.hom =
      (FiniteRankAtlas.pullbackTensorIso f A.toFiniteRankAtlas D.toFiniteRankAtlas).inv :=
  isoMk_inv_hom _ _

variable (𝕜 f) in
/-- The trivial line bundle with the trivial action pulls back to itself, by the identity on every
fibre. -/
noncomputable def pullbackTensorUnitIso :
    𝟙_ (EquivariantFiniteRankAtlas 𝕜 G Y) ≅ (𝟙_ (EquivariantFiniteRankAtlas 𝕜 G X)).pullback f hf :=
  isoMk (Iso.refl _) fun g y v ↦ by
    simp only [Iso.refl_hom, FiniteRankAtlas.fiberMap_id]
    -- Both actions are trivial: the identification of the fibres of the trivial line bundle is the
    -- identity.
    exact (Representation.trivial_apply 𝕜 g v).trans <|
      (FiniteRankAtlas.fiberCast_tensorUnit (hf g y).symm v).symm.trans <|
        congrArg (fiberCast (R := 𝕜) (E := (𝟙_ (FiniteRankAtlas 𝕜 X)).Fiber) (hf g y).symm)
          (Representation.trivial_apply 𝕜 g v).symm

@[simp]
theorem pullbackTensorUnitIso_hom_hom : (pullbackTensorUnitIso 𝕜 f hf).hom.hom = 𝟙 _ :=
  isoMk_hom_hom _ _

@[simp]
theorem pullbackTensorUnitIso_inv_hom : (pullbackTensorUnitIso 𝕜 f hf).inv.hom = 𝟙 _ :=
  isoMk_inv_hom _ _

/-- **Pullback of `G`-vector bundles is a monoidal functor**, with the identity on every fibre as
unit and tensor comparisons; the coherence laws are those of the pullback of the underlying
bundles. -/
noncomputable instance instMonoidalPullbackFunctor : (pullbackFunctor 𝕜 G f hf).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := pullbackTensorUnitIso 𝕜 f hf
      μIso A D := pullbackTensorIso hf A D
      μIso_hom_natural_left φ D := hom_ext <| by
        rw [comp_hom, comp_hom, pullbackTensorIso_hom_hom, pullbackTensorIso_hom_hom]
        exact Functor.LaxMonoidal.μ_natural_left (FiniteRankAtlas.pullbackFunctor 𝕜 f) φ.hom
          D.toFiniteRankAtlas
      μIso_hom_natural_right A φ := hom_ext <| by
        rw [comp_hom, comp_hom, pullbackTensorIso_hom_hom, pullbackTensorIso_hom_hom]
        exact Functor.LaxMonoidal.μ_natural_right (FiniteRankAtlas.pullbackFunctor 𝕜 f)
          A.toFiniteRankAtlas φ.hom
      associativity A D C := hom_ext <| by
        simp only [comp_hom, whiskerRight_hom, whiskerLeft_hom, pullbackTensorIso_hom_hom,
          pullbackFunctor_map_hom, associator_hom_hom]
        exact Functor.LaxMonoidal.associativity (FiniteRankAtlas.pullbackFunctor 𝕜 f)
          A.toFiniteRankAtlas D.toFiniteRankAtlas C.toFiniteRankAtlas
      left_unitality A := hom_ext <| by
        simp only [comp_hom, whiskerRight_hom, leftUnitor_hom_hom, pullbackTensorIso_hom_hom,
          pullbackTensorUnitIso_hom_hom, pullbackFunctor_map_hom]
        exact Functor.LaxMonoidal.left_unitality (FiniteRankAtlas.pullbackFunctor 𝕜 f)
          A.toFiniteRankAtlas
      right_unitality A := hom_ext <| by
        simp only [comp_hom, whiskerLeft_hom, rightUnitor_hom_hom, pullbackTensorIso_hom_hom,
          pullbackTensorUnitIso_hom_hom, pullbackFunctor_map_hom]
        exact Functor.LaxMonoidal.right_unitality (FiniteRankAtlas.pullbackFunctor 𝕜 f)
          A.toFiniteRankAtlas }

/-- The unit comparison of the pullback functor is the identity on every fibre. -/
@[simp]
theorem pullbackFunctor_ε :
    Functor.LaxMonoidal.ε (pullbackFunctor 𝕜 G f hf) = (pullbackTensorUnitIso 𝕜 f hf).hom := (rfl)

/-- The inverse unit comparison of the pullback functor. -/
@[simp]
theorem pullbackFunctor_η :
    Functor.OplaxMonoidal.η (pullbackFunctor 𝕜 G f hf) = (pullbackTensorUnitIso 𝕜 f hf).inv :=
  (rfl)

/-- The tensor comparison of the pullback functor is `pullbackTensorIso`. -/
@[simp]
theorem pullbackFunctor_μ (A D : EquivariantFiniteRankAtlas 𝕜 G X) :
    Functor.LaxMonoidal.μ (pullbackFunctor 𝕜 G f hf) A D = (pullbackTensorIso hf A D).hom := (rfl)

/-- The inverse tensor comparison of the pullback functor is the inverse of `pullbackTensorIso`. -/
@[simp]
theorem pullbackFunctor_δ (A D : EquivariantFiniteRankAtlas 𝕜 G X) :
    Functor.OplaxMonoidal.δ (pullbackFunctor 𝕜 G f hf) A D = (pullbackTensorIso hf A D).inv :=
  (rfl)

end Monoidal

end EquivariantFiniteRankAtlas

end TauCeti
