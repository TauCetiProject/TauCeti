/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Biproduct
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import Mathlib.RepresentationTheory.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# The small category of equivariant variable-rank vector bundles

Let a monoid `G` carrying a topology act on a topological space `X`. A *`G`-action* on a
variable-rank bundle atlas `A : FiniteRankAtlas 𝕜 X` (`TauCeti.FiniteRankAtlas.LinearAction G A`)
is a family of linear maps
`act g x : A.Fiber x →ₗ[𝕜] A.Fiber (g • x)` covering the action on the base, which is a monoid
action on the reconstructed total space and is jointly continuous on `G × TotalSpace Unit A.Fiber`.
The unit and multiplication laws are stated as equalities in the total space, so that no transport
of fibres along `1 • x = x` or `(g * h) • x = g • h • x` is needed.

`TauCeti.EquivariantFiniteRankAtlas 𝕜 G X` bundles an atlas with such an action. Its morphisms are
the bundle maps `A ⟶ D` of `FiniteRankAtlas 𝕜 X` intertwining the two actions. Objects and
morphisms only use the universes of `X`, `𝕜` and `G`, independently of the universe of any original
bundle's fibres, so this category of `G`-vector bundles over `X` is essentially small. Being
preadditive with binary biproducts given by the Whitney sum, it has a split Grothendieck group
`TauCeti.SplitK0`, as the non-equivariant `FiniteRankAtlas 𝕜 X` does for `K⁰(X)`.

## Main definitions

* `TauCeti.FiniteRankAtlas.LinearAction G A`: a continuous fibrewise linear `G`-action on `A`, and
  `TauCeti.FiniteRankAtlas.LinearAction.whitneySum`, the diagonal action on a Whitney sum.
* `TauCeti.FiniteRankAtlas.LinearAction.actCLM`: the fibre maps of an action as continuous linear
  maps.
* `TauCeti.EquivariantFiniteRankAtlas 𝕜 G X`: variable-rank `G`-vector bundles over `X`, with its
  `Category` instance of equivariant bundle maps.
* `TauCeti.EquivariantFiniteRankAtlas.forget`: the faithful forgetful functor to
  `FiniteRankAtlas 𝕜 X`, which is additive and reflects isomorphisms.
* `TauCeti.EquivariantFiniteRankAtlas.trivial X ρ hρ`: the trivial bundle `X × 𝕜ⁿ` with the action
  `g • (x, v) = (g • x, ρ g v)` of a representation `ρ` with jointly continuous action map.
* `TauCeti.EquivariantFiniteRankAtlas.whitneySum A D`: the Whitney sum with the diagonal action.

## Main results

* `TauCeti.FiniteRankAtlas.LinearAction.forall_fiberMap_act_iff`: a bundle map intertwines two
  actions exactly when its continuous linear fibre maps do.
* `TauCeti.EquivariantFiniteRankAtlas.isoMk`: a bundle isomorphism intertwining the actions in the
  forward direction is an isomorphism of `G`-bundles; its inverse is automatically equivariant.
  Hence the forgetful functor reflects isomorphisms.
* The category is preadditive, with zero object `trivial` of rank zero when the action of `G` on
  `X` is continuous, and has binary biproducts given by the Whitney sum
  (`TauCeti.EquivariantFiniteRankAtlas.whitneyBiconeIsBilimit`), hence finite biproducts.
* `TauCeti.EquivariantFiniteRankAtlas.isZero_iff_rank_eq_zero`: a `G`-bundle is a zero object
  exactly when its rank vanishes.

## References

* G. Segal, *Equivariant K-theory*, Publ. Math. IHÉS 34 (1968), §1, for `G`-vector bundles, their
  morphisms and the Whitney sum.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.6, for vector bundles with a group action.
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits

namespace TauCeti

universe u v w

namespace FiniteRankAtlas

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]
  (G : Type w) [Monoid G] [TopologicalSpace G] [MulAction G X]

/-- A continuous fibrewise linear action of `G` on a variable-rank bundle atlas `A`, covering the
action of `G` on the base: linear maps `act g x : A.Fiber x → A.Fiber (g • x)`, forming a monoid
action on the reconstructed total space which is jointly continuous in the group element and the
point of the total space. -/
@[ext]
structure LinearAction (A : FiniteRankAtlas 𝕜 X) where
  /-- The linear map from the fibre over `x` to the fibre over `g • x`. -/
  act (g : G) (x : X) : A.Fiber x →ₗ[𝕜] A.Fiber (g • x)
  /-- The unit acts trivially on the total space. -/
  mk_act_one (x : X) (v : A.Fiber x) :
    (⟨1 • x, act 1 x v⟩ : TotalSpace Unit A.Fiber) = ⟨x, v⟩
  /-- The action of a product is the composite of the actions on the total space. -/
  mk_act_mul (g h : G) (x : X) (v : A.Fiber x) :
    (⟨(g * h) • x, act (g * h) x v⟩ : TotalSpace Unit A.Fiber) =
      ⟨g • h • x, act g (h • x) (act h x v)⟩
  /-- The action on the total space is jointly continuous. -/
  continuous_act : Continuous fun q : G × TotalSpace Unit A.Fiber ↦
    (⟨q.1 • q.2.proj, act q.1 q.2.proj q.2.snd⟩ : TotalSpace Unit A.Fiber)

variable {G}

namespace LinearAction

variable {A D : FiniteRankAtlas 𝕜 X}

/-- For a fixed group element, the action on the total space is continuous. -/
theorem continuous_act_left (α : A.LinearAction G) (g : G) :
    Continuous fun p : TotalSpace Unit A.Fiber ↦
      (⟨g • p.proj, α.act g p.proj p.snd⟩ : TotalSpace Unit A.Fiber) :=
  α.continuous_act.comp (continuous_const.prodMk continuous_id)

/-- The action of `G` on the base is continuous as soon as some bundle carries a continuous action
covering it: restrict the action on the total space to the zero section. -/
theorem continuousSMul (α : A.LinearAction G) : ContinuousSMul G X where
  continuous_smul := A.continuous_proj.comp
    (α.continuous_act.comp (continuous_fst.prodMk (A.continuous_zeroSection.comp continuous_snd)))

/-- The action respects equalities of points of the total space: two vectors over possibly
different base points which are the same point of the total space are moved to the same point. -/
theorem mk_act_congr (α : A.LinearAction G) (g : G) {x x' : X} {v : A.Fiber x}
    {v' : A.Fiber x'} (h : (⟨x, v⟩ : TotalSpace Unit A.Fiber) = ⟨x', v'⟩) :
    (⟨g • x, α.act g x v⟩ : TotalSpace Unit A.Fiber) = ⟨g • x', α.act g x' v'⟩ :=
  congrArg (fun p : TotalSpace Unit A.Fiber ↦
    (⟨g • p.proj, α.act g p.proj p.snd⟩ : TotalSpace Unit A.Fiber)) h

section Group

variable {H : Type*} [Group H] [TopologicalSpace H] [MulAction H X]

/-- Moving a vector by `g⁻¹` and then by `g` gives it back, as a point of the total space. -/
theorem mk_act_act_inv (α : A.LinearAction H) (g : H) (x : X) (v : A.Fiber x) :
    (⟨g • g⁻¹ • x, α.act g (g⁻¹ • x) (α.act g⁻¹ x v)⟩ : TotalSpace Unit A.Fiber) = ⟨x, v⟩ := by
  rw [← α.mk_act_mul, mul_inv_cancel, α.mk_act_one]

/-- Moving a vector by `g` and then by `g⁻¹` gives it back, as a point of the total space. -/
theorem mk_act_inv_act (α : A.LinearAction H) (g : H) (x : X) (v : A.Fiber x) :
    (⟨g⁻¹ • g • x, α.act g⁻¹ (g • x) (α.act g x v)⟩ : TotalSpace Unit A.Fiber) = ⟨x, v⟩ := by
  rw [← α.mk_act_mul, inv_mul_cancel, α.mk_act_one]

end Group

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

/-- A bundle map intertwines two actions exactly when its continuous linear fibre maps do. -/
theorem forall_fiberMap_act_iff {α : A.LinearAction G} {β : D.LinearAction G} {φ : A ⟶ D} :
    (∀ g x v, φ.fiberMap (g • x) (α.act g x v) = β.act g x (φ.fiberMap x v)) ↔
      ∀ g x, (φ.fiberCLM (g • x)).comp (α.actCLM g x) = (β.actCLM g x).comp (φ.fiberCLM x) :=
  ⟨fun h g x ↦ ContinuousLinearMap.ext fun v ↦ by simpa using h g x v,
    fun h g x v ↦ by simpa using DFunLike.congr_fun (h g x) v⟩

/-- A bundle map intertwines two actions when its continuous linear fibre maps are a family `E`
of continuous linear maps intertwining the continuous fibre maps of the two actions. -/
theorem fiberMap_act_of_fiberCLM_eq {α : A.LinearAction G} {β : D.LinearAction G} {φ : A ⟶ D}
    {E : ∀ x, A.Fiber x →L[𝕜] D.Fiber x} (hφ : ∀ x, φ.fiberCLM x = E x)
    (hE : ∀ g x, (E (g • x)).comp (α.actCLM g x) = (β.actCLM g x).comp (E x)) (g : G) (x : X)
    (v : A.Fiber x) : φ.fiberMap (g • x) (α.act g x v) = β.act g x (φ.fiberMap x v) := by
  obtain rfl : φ.fiberCLM = E := funext hφ
  exact forall_fiberMap_act_iff.2 hE g x v

/-! ### The Whitney sum of two actions -/

section WhitneySum

/-- The diagonal action on the Whitney sum of two atlases with actions: each block is moved by the
action on its summand. -/
noncomputable def whitneySum (α : A.LinearAction G) (β : D.LinearAction G) :
    (FiniteRankAtlas.whitneySum A D).LinearAction G where
  act g x := (whitneyInl A D).fiberMap (g • x) ∘ₗ α.act g x ∘ₗ (whitneyFst A D).fiberMap x +
    (whitneyInr A D).fiberMap (g • x) ∘ₗ β.act g x ∘ₗ (whitneySnd A D).fiberMap x
  mk_act_one x v := (mk_whitneyInl_add_whitneyInr_congr (one_smul G x) (α.mk_act_one x _)
    (β.mk_act_one x _)).trans (TotalSpace.mk_inj.2 (whitney_total_apply A D x v))
  mk_act_mul g h x v := by
    refine (mk_whitneyInl_add_whitneyInr_congr (mul_smul g h x) (α.mk_act_mul g h x _)
      (β.mk_act_mul g h x _)).trans (TotalSpace.mk_inj.2 ?_)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, map_zero,
      fiberMap_whitneyFst_fiberMap_whitneyInl, fiberMap_whitneyFst_fiberMap_whitneyInr,
      fiberMap_whitneySnd_fiberMap_whitneyInl, fiberMap_whitneySnd_fiberMap_whitneyInr, add_zero,
      zero_add]
  continuous_act :=
    (FiniteRankAtlas.whitneySum A D).continuous_add
      ((whitneyInl A D).continuous_totalSpaceMap.comp (α.continuous_act.comp
        (continuous_fst.prodMk ((whitneyFst A D).continuous_totalSpaceMap.comp continuous_snd))))
      ((whitneyInr A D).continuous_totalSpaceMap.comp (β.continuous_act.comp
        (continuous_fst.prodMk ((whitneySnd A D).continuous_totalSpaceMap.comp continuous_snd))))

variable (α : A.LinearAction G) (β : D.LinearAction G)

/-- The diagonal action on a Whitney sum acts blockwise. -/
theorem whitneySum_act (g : G) (x : X) (v : (FiniteRankAtlas.whitneySum A D).Fiber x) :
    (α.whitneySum β).act g x v =
      (whitneyInl A D).fiberMap (g • x) (α.act g x ((whitneyFst A D).fiberMap x v)) +
        (whitneyInr A D).fiberMap (g • x) (β.act g x ((whitneySnd A D).fiberMap x v)) := (rfl)

/-- The first block of the diagonal action on a Whitney sum is the action on the first summand. -/
theorem fiberMap_whitneyFst_whitneySum_act (g : G) (x : X)
    (v : (FiniteRankAtlas.whitneySum A D).Fiber x) :
    (whitneyFst A D).fiberMap (g • x) ((α.whitneySum β).act g x v) =
      α.act g x ((whitneyFst A D).fiberMap x v) := by
  rw [whitneySum_act, map_add, fiberMap_whitneyFst_fiberMap_whitneyInl,
    fiberMap_whitneyFst_fiberMap_whitneyInr, add_zero]

/-- The second block of the diagonal action on a Whitney sum is the action on the second
summand. -/
theorem fiberMap_whitneySnd_whitneySum_act (g : G) (x : X)
    (v : (FiniteRankAtlas.whitneySum A D).Fiber x) :
    (whitneySnd A D).fiberMap (g • x) ((α.whitneySum β).act g x v) =
      β.act g x ((whitneySnd A D).fiberMap x v) := by
  rw [whitneySum_act, map_add, fiberMap_whitneySnd_fiberMap_whitneyInl,
    fiberMap_whitneySnd_fiberMap_whitneyInr, zero_add]

/-- The diagonal action on a Whitney sum commutes with the inclusion of the first summand. -/
theorem whitneySum_act_fiberMap_whitneyInl (g : G) (x : X) (a : A.Fiber x) :
    (α.whitneySum β).act g x ((whitneyInl A D).fiberMap x a) =
      (whitneyInl A D).fiberMap (g • x) (α.act g x a) := by
  rw [whitneySum_act, fiberMap_whitneyFst_fiberMap_whitneyInl,
    fiberMap_whitneySnd_fiberMap_whitneyInl, map_zero, map_zero, add_zero]

/-- The diagonal action on a Whitney sum commutes with the inclusion of the second summand. -/
theorem whitneySum_act_fiberMap_whitneyInr (g : G) (x : X) (d : D.Fiber x) :
    (α.whitneySum β).act g x ((whitneyInr A D).fiberMap x d) =
      (whitneyInr A D).fiberMap (g • x) (β.act g x d) := by
  rw [whitneySum_act, fiberMap_whitneyFst_fiberMap_whitneyInr,
    fiberMap_whitneySnd_fiberMap_whitneyInr, map_zero, map_zero, zero_add]

end WhitneySum

end LinearAction

end FiniteRankAtlas

variable (𝕜 : Type v) [NontriviallyNormedField 𝕜] (G : Type w) [Monoid G] [TopologicalSpace G]
  (X : Type u) [TopologicalSpace X] [MulAction G X]

/-- A variable-rank `G`-vector bundle over `X`: a variable-rank bundle atlas together with a
continuous fibrewise linear action of `G` covering the action of `G` on `X`. -/
structure EquivariantFiniteRankAtlas extends FiniteRankAtlas 𝕜 X where
  /-- The action of `G` on the bundle. -/
  action : toFiniteRankAtlas.LinearAction G

namespace EquivariantFiniteRankAtlas

variable {𝕜 G X}

/-- A morphism of `G`-vector bundles: a bundle map intertwining the two actions. -/
@[ext]
structure Hom (A D : EquivariantFiniteRankAtlas 𝕜 G X) where
  /-- The underlying bundle map. -/
  hom : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas
  /-- The bundle map intertwines the actions. -/
  comm (g : G) (x : X) (v : A.Fiber x) :
    hom.fiberMap (g • x) (A.action.act g x v) = D.action.act g x (hom.fiberMap x v)

attribute [simp] Hom.comm

/-- `G`-vector bundles over `X` form a category under equivariant bundle maps. -/
instance : Category (EquivariantFiniteRankAtlas 𝕜 G X) where
  Hom := Hom
  id A := ⟨𝟙 A.toFiniteRankAtlas, fun _ _ _ ↦ rfl⟩
  comp f g := ⟨f.hom ≫ g.hom, fun k x v ↦ by
    simp only [FiniteRankAtlas.fiberMap_comp, LinearMap.comp_apply, f.comm, g.comm]⟩

variable {A D C : EquivariantFiniteRankAtlas 𝕜 G X}

/-- Morphisms of `G`-vector bundles are determined by their underlying bundle maps. -/
@[ext]
theorem hom_ext {f g : A ⟶ D} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
theorem id_hom (A : EquivariantFiniteRankAtlas 𝕜 G X) :
    Hom.hom (𝟙 A) = 𝟙 A.toFiniteRankAtlas := (rfl)

@[simp]
theorem comp_hom (f : A ⟶ D) (g : D ⟶ C) : (f ≫ g).hom = f.hom ≫ g.hom := (rfl)

variable (𝕜 G X) in
/-- The forgetful functor from `G`-vector bundles to vector bundles. -/
-- Expose the object assignment so that the forgotten morphisms are the underlying bundle maps.
@[expose]
def forget : EquivariantFiniteRankAtlas 𝕜 G X ⥤ FiniteRankAtlas 𝕜 X where
  obj A := A.toFiniteRankAtlas
  map f := f.hom

@[simp]
theorem forget_obj (A : EquivariantFiniteRankAtlas 𝕜 G X) :
    (forget 𝕜 G X).obj A = A.toFiniteRankAtlas := (rfl)

@[simp]
theorem forget_map (f : A ⟶ D) : (forget 𝕜 G X).map f = f.hom := (rfl)

instance : (forget 𝕜 G X).Faithful where
  map_injective h := hom_ext h

/-! ### Isomorphisms -/

/-- If `k` is a two-sided inverse of a bundle map `f` intertwining the actions, then `k` intertwines
the actions too. -/
private theorem comm_inv {f : A.toFiniteRankAtlas ⟶ D.toFiniteRankAtlas}
    {k : D.toFiniteRankAtlas ⟶ A.toFiniteRankAtlas} (hfk : f ≫ k = 𝟙 _) (hkf : k ≫ f = 𝟙 _)
    (hf : ∀ g x v, f.fiberMap (g • x) (A.action.act g x v) = D.action.act g x (f.fiberMap x v))
    (g : G) (x : X) (w : D.Fiber x) :
    k.fiberMap (g • x) (D.action.act g x w) = A.action.act g x (k.fiberMap x w) := by
  have hfk' (y : X) (v : A.Fiber y) : k.fiberMap y (f.fiberMap y v) = v := by
    simpa using congrArg (fun e ↦ e.fiberMap y v) hfk
  have hkf' (y : X) (w : D.Fiber y) : f.fiberMap y (k.fiberMap y w) = w := by
    simpa using congrArg (fun e ↦ e.fiberMap y w) hkf
  -- The fibre map of `f` over `g • x` is injective, with left inverse the fibre map of `k`.
  refine (Function.LeftInverse.injective (hfk' (g • x))) ?_
  rw [hkf', hf, hkf']

/-- An isomorphism of the underlying bundles whose forward map intertwines the actions is an
isomorphism of `G`-vector bundles. -/
def isoMk (e : A.toFiniteRankAtlas ≅ D.toFiniteRankAtlas)
    (he : ∀ g x v, e.hom.fiberMap (g • x) (A.action.act g x v) =
      D.action.act g x (e.hom.fiberMap x v)) : A ≅ D where
  hom := ⟨e.hom, he⟩
  inv := ⟨e.inv, comm_inv e.hom_inv_id e.inv_hom_id he⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp]
theorem isoMk_hom_hom (e : A.toFiniteRankAtlas ≅ D.toFiniteRankAtlas) (he) :
    (isoMk e he).hom.hom = e.hom := (rfl)

@[simp]
theorem isoMk_inv_hom (e : A.toFiniteRankAtlas ≅ D.toFiniteRankAtlas) (he) :
    (isoMk e he).inv.hom = e.inv := (rfl)

/-- A morphism of `G`-vector bundles is an isomorphism once its underlying bundle map is: the
inverse bundle map is automatically equivariant. -/
instance : (forget 𝕜 G X).ReflectsIsomorphisms where
  reflects f hf := by
    have : IsIso f.hom := by rwa [forget_map] at hf
    exact (isoMk (asIso f.hom) f.comm).isIso_hom

/-! ### The preadditive structure -/

namespace Hom

instance : Zero (A ⟶ D) where
  zero := ⟨0, fun g x v ↦ by simp⟩

instance : Add (A ⟶ D) where
  add f f' := ⟨f.hom + f'.hom, fun g x v ↦ by simp⟩

instance : Neg (A ⟶ D) where
  neg f := ⟨-f.hom, fun g x v ↦ by simp⟩

instance : Sub (A ⟶ D) where
  sub f f' := ⟨f.hom - f'.hom, fun g x v ↦ by simp⟩

instance : SMul ℕ (A ⟶ D) where
  smul n f := ⟨n • f.hom, fun g x v ↦ by
    simp only [FiniteRankAtlas.fiberMap_nsmul, LinearMap.smul_apply, Hom.comm, map_nsmul]⟩

instance : SMul ℤ (A ⟶ D) where
  smul n f := ⟨n • f.hom, fun g x v ↦ by
    simp only [FiniteRankAtlas.fiberMap_zsmul, LinearMap.smul_apply, Hom.comm, map_zsmul]⟩

/-- Morphisms of `G`-vector bundles form an abelian group under fibrewise operations. -/
instance : AddCommGroup (A ⟶ D) :=
  Function.Injective.addCommGroup (fun f : A ⟶ D ↦ f.hom) (fun _ _ h ↦ hom_ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end Hom

@[simp]
theorem zero_hom : (0 : A ⟶ D).hom = 0 := (rfl)

@[simp]
theorem add_hom (f f' : A ⟶ D) : (f + f').hom = f.hom + f'.hom := (rfl)

@[simp]
theorem neg_hom (f : A ⟶ D) : (-f).hom = -f.hom := (rfl)

@[simp]
theorem sub_hom (f f' : A ⟶ D) : (f - f').hom = f.hom - f'.hom := (rfl)

@[simp]
theorem nsmul_hom (n : ℕ) (f : A ⟶ D) : (n • f).hom = n • f.hom := (rfl)

@[simp]
theorem zsmul_hom (n : ℤ) (f : A ⟶ D) : (n • f).hom = n • f.hom := (rfl)

/-- The category of `G`-vector bundles is preadditive. -/
instance : Preadditive (EquivariantFiniteRankAtlas 𝕜 G X) where
  add_comp _ _ _ f f' h := hom_ext (Preadditive.add_comp _ _ _ f.hom f'.hom h.hom)
  comp_add _ _ _ f h h' := hom_ext (Preadditive.comp_add _ _ _ f.hom h.hom h'.hom)

instance : (forget 𝕜 G X).Additive where

/-- A `G`-vector bundle is a zero object exactly when its underlying bundle is. -/
theorem isZero_iff_isZero_toFiniteRankAtlas : IsZero A ↔ IsZero A.toFiniteRankAtlas := by
  refine ⟨fun h ↦ (forget 𝕜 G X).map_isZero h, fun h ↦ ?_⟩
  rw [IsZero.iff_id_eq_zero] at h ⊢
  exact hom_ext h

/-- A `G`-vector bundle is a zero object exactly when its rank vanishes identically. -/
theorem isZero_iff_rank_eq_zero : IsZero A ↔ A.rank = 0 :=
  isZero_iff_isZero_toFiniteRankAtlas.trans FiniteRankAtlas.isZero_iff_rank_eq_zero

/-! ### Trivial `G`-vector bundles -/

section Trivial

variable [ContinuousSMul G X]

variable (X) in
-- Expose the underlying atlas so that the fibres of `trivial X ρ hρ` reduce to `Fin n → 𝕜`.
/-- **The trivial `G`-vector bundle of a representation.** A representation `ρ` of `G` on `𝕜ⁿ`
whose action map `(g, v) ↦ ρ g v` is jointly continuous gives the action
`g • (x, v) = (g • x, ρ g v)` on the trivial bundle `X × 𝕜ⁿ`. -/
@[expose]
def trivial {n : ℕ} (ρ : Representation 𝕜 G (Fin n → 𝕜))
    (hρ : Continuous fun q : G × (Fin n → 𝕜) ↦ ρ q.1 q.2) : EquivariantFiniteRankAtlas 𝕜 G X where
  toFiniteRankAtlas := FiniteRankAtlas.trivial 𝕜 X (LocallyConstant.const X n)
  action :=
    { act g _ := ρ g
      mk_act_one x v := TotalSpace.ext (one_smul G x)
        (heq_of_eq ((DFunLike.congr_fun (map_one ρ) v).trans (one_apply_eq_self v)))
      mk_act_mul g h x v := TotalSpace.ext (mul_smul g h x)
        (heq_of_eq ((DFunLike.congr_fun (map_mul ρ g h) v).trans (mul_apply_eq_comp _ _ v)))
      continuous_act := by
        -- The projection and the coordinate vector are continuous on the trivial total space.
        obtain ⟨hproj, hsnd⟩ := FiniteRankAtlas.continuous_mk_trivial_const_iff.1 (continuous_id
          (X := TotalSpace Unit (FiniteRankAtlas.trivial 𝕜 X (LocallyConstant.const X n)).Fiber))
        exact FiniteRankAtlas.continuous_mk_trivial_const_iff.2
          ⟨continuous_fst.smul (hproj.comp continuous_snd),
            hρ.comp (continuous_fst.prodMk (hsnd.comp continuous_snd))⟩ }

variable {n : ℕ} (ρ : Representation 𝕜 G (Fin n → 𝕜))
  (hρ : Continuous fun q : G × (Fin n → 𝕜) ↦ ρ q.1 q.2)

@[simp]
theorem rank_trivial : (trivial X ρ hρ).rank = LocallyConstant.const X n := (rfl)

/-- The action on the trivial `G`-vector bundle of a representation is the representation. -/
@[simp]
theorem trivial_action_act (g : G) (x : X) (v : Fin n → 𝕜) :
    (trivial X ρ hρ).action.act g x v = ρ g v := (rfl)

/-- The trivial representation acts on the trivial bundle `X × 𝕜ⁿ` by the identity of every
fibre. -/
@[simp]
theorem actCLM_trivial_representationTrivial
    (hρ : Continuous fun q : G × (Fin n → 𝕜) ↦ Representation.trivial 𝕜 G (Fin n → 𝕜) q.1 q.2)
    (g : G) (x : X) :
    (trivial X (Representation.trivial 𝕜 G (Fin n → 𝕜)) hρ).action.actCLM g x =
      ContinuousLinearMap.id 𝕜 (Fin n → 𝕜) :=
  ContinuousLinearMap.ext fun v ↦ Representation.trivial_apply 𝕜 g v

/-- The trivial `G`-vector bundle of rank zero is a zero object. -/
theorem isZero_trivial_zero (ρ : Representation 𝕜 G (Fin 0 → 𝕜))
    (hρ : Continuous fun q : G × (Fin 0 → 𝕜) ↦ ρ q.1 q.2) : IsZero (trivial X ρ hρ) :=
  isZero_iff_rank_eq_zero.2 (LocallyConstant.ext fun _ ↦ rfl)

/-- For a continuous action of `G` on `X`, the category of `G`-vector bundles over `X` has a zero
object, the trivial bundle of rank zero. -/
instance : HasZeroObject (EquivariantFiniteRankAtlas 𝕜 G X) :=
  ⟨⟨trivial X (Representation.trivial 𝕜 G (Fin 0 → 𝕜))
      (continuous_snd.congr fun _ ↦ rfl), isZero_trivial_zero _ _⟩⟩

end Trivial

/-! ### Whitney sums and biproducts -/

variable (A D) in
/-- The Whitney sum of two `G`-vector bundles, with the diagonal action. -/
-- Expose the underlying atlas so that the fibres of `whitneySum A D` reduce to those of the
-- Whitney sum of the underlying atlases.
@[expose]
noncomputable def whitneySum : EquivariantFiniteRankAtlas 𝕜 G X where
  toFiniteRankAtlas := FiniteRankAtlas.whitneySum A.toFiniteRankAtlas D.toFiniteRankAtlas
  action := A.action.whitneySum D.action

@[simp]
theorem toFiniteRankAtlas_whitneySum :
    (whitneySum A D).toFiniteRankAtlas =
      FiniteRankAtlas.whitneySum A.toFiniteRankAtlas D.toFiniteRankAtlas := (rfl)

theorem rank_whitneySum : (whitneySum A D).rank = A.rank + D.rank := (rfl)

@[simp]
theorem whitneySum_action : (whitneySum A D).action = A.action.whitneySum D.action := (rfl)

variable (A D) in
/-- Projection of the Whitney sum of `G`-vector bundles onto its first summand. -/
noncomputable def whitneyFst : whitneySum A D ⟶ A :=
  ⟨FiniteRankAtlas.whitneyFst A.toFiniteRankAtlas D.toFiniteRankAtlas, fun g x v ↦
    FiniteRankAtlas.LinearAction.fiberMap_whitneyFst_whitneySum_act _ _ g x v⟩

variable (A D) in
/-- Projection of the Whitney sum of `G`-vector bundles onto its second summand. -/
noncomputable def whitneySnd : whitneySum A D ⟶ D :=
  ⟨FiniteRankAtlas.whitneySnd A.toFiniteRankAtlas D.toFiniteRankAtlas, fun g x v ↦
    FiniteRankAtlas.LinearAction.fiberMap_whitneySnd_whitneySum_act _ _ g x v⟩

variable (A D) in
/-- Inclusion of the first summand into the Whitney sum of `G`-vector bundles. -/
noncomputable def whitneyInl : A ⟶ whitneySum A D :=
  ⟨FiniteRankAtlas.whitneyInl A.toFiniteRankAtlas D.toFiniteRankAtlas, fun g x v ↦
    (FiniteRankAtlas.LinearAction.whitneySum_act_fiberMap_whitneyInl _ _ g x v).symm⟩

variable (A D) in
/-- Inclusion of the second summand into the Whitney sum of `G`-vector bundles. -/
noncomputable def whitneyInr : D ⟶ whitneySum A D :=
  ⟨FiniteRankAtlas.whitneyInr A.toFiniteRankAtlas D.toFiniteRankAtlas, fun g x v ↦
    (FiniteRankAtlas.LinearAction.whitneySum_act_fiberMap_whitneyInr _ _ g x v).symm⟩

@[simp]
theorem whitneyFst_hom :
    (whitneyFst A D).hom = FiniteRankAtlas.whitneyFst A.toFiniteRankAtlas D.toFiniteRankAtlas :=
  (rfl)

@[simp]
theorem whitneySnd_hom :
    (whitneySnd A D).hom = FiniteRankAtlas.whitneySnd A.toFiniteRankAtlas D.toFiniteRankAtlas :=
  (rfl)

@[simp]
theorem whitneyInl_hom :
    (whitneyInl A D).hom = FiniteRankAtlas.whitneyInl A.toFiniteRankAtlas D.toFiniteRankAtlas :=
  (rfl)

@[simp]
theorem whitneyInr_hom :
    (whitneyInr A D).hom = FiniteRankAtlas.whitneyInr A.toFiniteRankAtlas D.toFiniteRankAtlas :=
  (rfl)

variable (A D) in
/-- Composing the first inclusion with the first projection is the identity on `A`. -/
@[reassoc (attr := simp)] theorem whitneyInl_fst : whitneyInl A D ≫ whitneyFst A D = 𝟙 A :=
  hom_ext (FiniteRankAtlas.whitneyInl_fst _ _)

variable (A D) in
/-- Composing the first inclusion with the second projection is zero. -/
@[reassoc (attr := simp)] theorem whitneyInl_snd : whitneyInl A D ≫ whitneySnd A D = 0 :=
  hom_ext (FiniteRankAtlas.whitneyInl_snd _ _)

variable (A D) in
/-- Composing the second inclusion with the first projection is zero. -/
@[reassoc (attr := simp)] theorem whitneyInr_fst : whitneyInr A D ≫ whitneyFst A D = 0 :=
  hom_ext (FiniteRankAtlas.whitneyInr_fst _ _)

variable (A D) in
/-- Composing the second inclusion with the second projection is the identity on `D`. -/
@[reassoc (attr := simp)] theorem whitneyInr_snd : whitneyInr A D ≫ whitneySnd A D = 𝟙 D :=
  hom_ext (FiniteRankAtlas.whitneyInr_snd _ _)

variable (A D) in
/-- The Whitney sum of `G`-vector bundles with its two projections and two inclusions. -/
-- Expose the point so that the types of the four legs reduce to `whitneySum A D`.
@[expose]
noncomputable def whitneyBicone : BinaryBicone A D where
  pt := whitneySum A D
  fst := whitneyFst A D
  snd := whitneySnd A D
  inl := whitneyInl A D
  inr := whitneyInr A D
  inl_fst := whitneyInl_fst A D
  inl_snd := whitneyInl_snd A D
  inr_fst := whitneyInr_fst A D
  inr_snd := whitneyInr_snd A D

@[simp]
theorem whitneyBicone_pt : (whitneyBicone A D).pt = whitneySum A D := (rfl)

@[simp]
theorem whitneyBicone_fst : (whitneyBicone A D).fst = whitneyFst A D := (rfl)

@[simp]
theorem whitneyBicone_snd : (whitneyBicone A D).snd = whitneySnd A D := (rfl)

@[simp]
theorem whitneyBicone_inl : (whitneyBicone A D).inl = whitneyInl A D := (rfl)

@[simp]
theorem whitneyBicone_inr : (whitneyBicone A D).inr = whitneyInr A D := (rfl)

variable (A D) in
/-- The projections and inclusions of the Whitney sum of `G`-vector bundles resolve its
identity. -/
@[simp]
theorem whitney_total :
    whitneyFst A D ≫ whitneyInl A D + whitneySnd A D ≫ whitneyInr A D = 𝟙 (whitneySum A D) := by
  ext1
  simp only [add_hom, comp_hom, whitneyFst_hom, whitneyInl_hom, whitneySnd_hom, whitneyInr_hom,
    id_hom]
  exact FiniteRankAtlas.whitney_total _ _

variable (A D) in
/-- The Whitney sum of `G`-vector bundles is both a product and a coproduct. -/
noncomputable def whitneyBiconeIsBilimit : (whitneyBicone A D).IsBilimit :=
  isBinaryBilimitOfTotal _ (whitney_total A D)

/-- `G`-vector bundles have binary biproducts, given by the Whitney sum. -/
instance : HasBinaryBiproducts (EquivariantFiniteRankAtlas 𝕜 G X) where
  has_binary_biproduct A D := ⟨⟨whitneyBicone A D, whitneyBiconeIsBilimit A D⟩⟩

/-- For a continuous action of `G` on `X`, `G`-vector bundles have all finite biproducts. -/
instance [ContinuousSMul G X] : HasFiniteBiproducts (EquivariantFiniteRankAtlas 𝕜 G X) :=
  hasFiniteBiproducts_of_hasBinaryBiproducts

end EquivariantFiniteRankAtlas

end TauCeti
