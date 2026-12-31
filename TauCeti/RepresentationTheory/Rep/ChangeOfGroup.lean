/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.Rep.Res
public import Mathlib.RepresentationTheory.Invariants

/-!
# Intertwining maps along a homomorphism of monoids

Mathlib's `Representation.IsIntertwiningMap` compares two representations of one and the same
monoid. For a homomorphism `f : G →* H`, a linear map intertwining `ρ : Representation R G V` with
`σ.comp f`, for `σ : Representation R H W`, is the same datum as a morphism of `G`-representations
`M ⟶ Res(f)(N)`, and, when `f` is an isomorphism, also as a morphism `Res(f⁻¹)(M) ⟶ N` of
`H`-representations. This file supplies those two adapters, the identity, composition and
inversion lemmas for intertwining maps along a homomorphism of monoids, and the compatibility of
such a map along an isomorphism of finite groups with the norms `∑ g, ρ g`.

These are the general representation-theoretic inputs of a change-of-group map in group homology
and cohomology: `groupHomology.chainsMap` consumes the first adapter and
`groupCohomology.cochainsMap` the second.

The file also records that restricting a trivial representation along a homomorphism of monoids
gives a trivial representation, so that `Rep.res f A` carries an `IsTrivial` instance whenever `A`
does.

Restriction along composites agrees with successive restriction as an equality of functors,
and restriction along a monoid isomorphism is an equivalence of representation categories.

## Main definitions

* `Representation.IsIntertwiningMap.toRes`: an intertwining map along `f : G →* H` read as
  a morphism `M ⟶ Res(f)(N)` of `G`-representations.
* `Representation.IsIntertwiningMap.ofRes`: an intertwining map along an isomorphism
  `e : G ≃* H` read as a morphism `Res(e⁻¹)(M) ⟶ N` of `H`-representations.
* `MulEquiv.resFunctorEquiv`: the equivalence induced by restriction along a monoid isomorphism.
* `Rep.resInclusionHom`: the identity of the restriction of a representation to a subgroup `K`,
  as a morphism into the restriction to `K` of its restriction to a larger subgroup `L`.

## Main results

* `Rep.resMap_comp` and `Rep.resMap_eqToHom`: restriction of morphisms respects composition and
  equality transports.
* `MonoidHom.resFunctor_comp`: restriction along a composite is successive restriction.
* `MonoidHom.resFunctor_id`: restriction along the identity is the identity functor.
* `Representation.isTrivial_comp`: the restriction of a trivial representation along a
  homomorphism of monoids is trivial; in particular `Rep.res f A` is trivial when `A` is.
* `Rep.bijective_isIntertwiningMap_trivial_toRes`: the comparison map between the trivial
  representations on `V` along a homomorphism is bijective.
* `Rep.isTrivial_of_injective`: a representation embedded in the restriction of a trivial one is
  trivial.
* `Representation.invariants_le_invariants_comp`: an invariant vector remains invariant under
  restriction along any homomorphism of groups.
* `Representation.isIntertwiningMap_conj`: the action of a group element intertwines the
  representation with its conjugate.
* `Representation.IsIntertwiningMap.trans` and `Representation.IsIntertwiningMap.symm`:
  intertwining maps along homomorphisms of monoids compose, and invert along an isomorphism when
  their linear part is an equivalence.
* `Representation.IsIntertwiningMap.comp_norm`: an intertwining map along an isomorphism of
  finite groups intertwines the two norms. So the norm does not change along such an isomorphism
  (`Representation.norm_comp_mulEquiv`).
* `Representation.IsIntertwiningMap.tensor`: the tensor product of two intertwining maps along
  one homomorphism of monoids is intertwining along it.
* `Rep.isIntertwiningMap_tensor_res`: restriction and tensor products are compatible along a
  homomorphism of monoids.
* `Rep.isIntertwiningMap_trivial`: the identity intertwines trivial representations along any
  homomorphism of monoids.
* `Representation.isIntertwiningMap_id`: the identity map of a representation is intertwining
  along the identity isomorphism of its monoid.
* `Rep.isIntertwiningMap_res`: the identity map is intertwining along `f` between a restricted
  representation and the representation it restricts.
* `Rep.isIntertwiningMap_hom_res`: the linear part of a morphism `M ⟶ Res(f)(N)` is intertwining
  along `f`, the converse of `Representation.IsIntertwiningMap.toRes`.
* `Rep.isIntertwiningMap_res_res` and `Rep.isIntertwiningMap_res_res_toRes_naturality`: the identity
  map is intertwining between the restrictions along two factorisations of one homomorphism,
  naturally in the representation.
-/

public noncomputable section

universe u uG uH uK uL uV uW uU uV₁ uV₂ uW₁ uW₂

namespace Representation

section Monoid

variable {R : Type u} {G : Type uG} {H : Type uH} {K : Type uK}
  {V : Type uV} {W : Type uW} {U : Type uU}
  [Semiring R] [Monoid G] [Monoid H] [Monoid K]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid U] [Module R U]

namespace IsIntertwiningMap

variable {ρ : Representation R G V} {σ : Representation R H W} {τ : Representation R K U}
  {f : G →* H} {e : G ≃* H} {φ : V →ₗ[R] W}

/-- **Intertwining maps along homomorphisms of monoids compose.** -/
theorem trans (hφ : ρ.IsIntertwiningMap (σ.comp f) φ)
    {g : H →* K} {ψ : W →ₗ[R] U}
    (hψ : σ.IsIntertwiningMap (τ.comp g) ψ) :
    ρ.IsIntertwiningMap (τ.comp (g.comp f)) (ψ ∘ₗ φ) :=
  ⟨fun x v ↦ by
    have hφ' : φ (ρ x v) = σ (f x) (φ v) := by
      simpa using hφ.isIntertwining x v
    have hψ' : ψ (σ (f x) (φ v)) = τ (g (f x)) (ψ (φ v)) := by
      simpa using hψ.isIntertwining (f x) (φ v)
    simp only [LinearMap.comp_apply, MonoidHom.coe_comp, Function.comp_apply,
      hφ', hψ']⟩

/-- **The inverse of an intertwining map along an isomorphism of monoids is intertwining**, when
its linear part is an equivalence. -/
theorem symm {e' : V ≃ₗ[R] W}
    (he : ρ.IsIntertwiningMap (σ.comp (e : G →* H)) (e' : V →ₗ[R] W)) :
    σ.IsIntertwiningMap (ρ.comp (e.symm : H →* G)) (e'.symm : W →ₗ[R] V) :=
  ⟨fun h v ↦ by
    have he' : ∀ g, (e' : V →ₗ[R] W) ∘ₗ ρ g = σ (e g) ∘ₗ (e' : V →ₗ[R] W) :=
      fun g ↦ by ext x; exact he.isIntertwining g x
    simpa using congr($(e'.isIntertwining_symm_isIntertwining
      (σ := σ.comp (e : G →* H)) he' (e.symm h)) v)⟩

end IsIntertwiningMap

/-- The identity map of a representation is intertwining along the identity isomorphism of its
monoid. -/
theorem isIntertwiningMap_id (ρ : Representation R G V) :
    ρ.IsIntertwiningMap (ρ.comp ((MulEquiv.refl G : G ≃* G) : G →* G)) LinearMap.id :=
  ⟨fun g v ↦ by simp⟩

/-- The restriction of a trivial representation along a homomorphism of monoids is trivial. -/
instance isTrivial_comp (σ : Representation R H W) [σ.IsTrivial] (f : G →* H) :
    Representation.IsTrivial (σ.comp f) :=
  ⟨fun g ↦ IsTrivial.out (f g)⟩

end Monoid

section Invariants

variable {R G H V : Type*} [Group G] [Group H] [CommRing R] [AddCommGroup V] [Module R V]

/-- A vector invariant under a group action remains invariant after restriction along any
homomorphism of groups. -/
theorem invariants_le_invariants_comp (ρ : Representation R G V) (f : H →* G) :
    ρ.invariants ≤ Representation.invariants (ρ.comp f) :=
  fun _ hx h ↦ hx (f h)

end Invariants

section Norm

variable {R : Type u} {G : Type uG} {H : Type uH} {V : Type uV} {W : Type uW}
  [Semiring R] [Group G] [Group H] [Fintype G] [Fintype H]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- **An intertwining map along an isomorphism of finite groups intertwines the two norms.** The
group isomorphism permutes the summands of `∑ g, ρ g`. -/
theorem IsIntertwiningMap.comp_norm {ρ : Representation R G V} {σ : Representation R H W}
    {e : G ≃* H} {φ : V →ₗ[R] W} (hφ : ρ.IsIntertwiningMap (σ.comp (e : G →* H)) φ) :
    φ ∘ₗ ρ.norm = σ.norm ∘ₗ φ := by
  ext x
  simpa [Representation.norm] using
    Fintype.sum_equiv e.toEquiv (fun g ↦ φ (ρ g x)) (fun h ↦ σ h (φ x))
      fun g ↦ hφ.isIntertwining g x

/-- **The norm does not change along an isomorphism of finite groups.** -/
@[simp]
theorem norm_comp_mulEquiv (ρ : Representation R H V) (e : G ≃* H) :
    norm (ρ.comp (e : G →* H)) = ρ.norm := by
  simpa using IsIntertwiningMap.comp_norm (σ := ρ) (e := e) (φ := LinearMap.id) ⟨fun _ _ ↦ rfl⟩

end Norm

/-- The action of `g` intertwines `ρ` with its pullback along inner conjugation by `g`. -/
theorem isIntertwiningMap_conj {R G V : Type*} [Semiring R] [Group G]
    [AddCommMonoid V] [Module R V] (ρ : Representation R G V) (g : G) :
    ρ.IsIntertwiningMap (ρ.comp (MulAut.conj g : G →* G)) (ρ g) := by
  refine ⟨fun h v ↦ ?_⟩
  have he : g * h = MulAut.conj g h * g := by
    rw [MulAut.conj_apply, mul_assoc (g * h), inv_mul_cancel, mul_one]
  have he' : g * h = (MulAut.conj g : G →* G) h * g := he
  simpa only [MonoidHom.comp_apply, map_mul, mul_apply_eq_comp] using
    congrArg (fun x : G ↦ ρ x v) he'

end Representation

section RepMorphisms

variable {R : Type u} {G : Type uG} {H : Type uH} [Semiring R] [Monoid G] [Monoid H]

namespace Rep

/-- The identity of `N`, read as a map from the restriction `Res(f)(N)` to `N`, is an intertwining
map along `f`. -/
theorem isIntertwiningMap_res (N : Rep.{uV} R H) (f : G →* H) :
    (Rep.res f N).ρ.IsIntertwiningMap (N.ρ.comp f)
      ((LinearEquiv.refl R N.V : N.V →ₗ[R] N.V) : (Rep.res f N).V →ₗ[R] N.V) :=
  ⟨fun g v ↦ by simp⟩

/-- The identity of `V` intertwines the trivial representations on `V` along any homomorphism of
monoids. -/
theorem isIntertwiningMap_trivial (V : Type uV) [AddCommGroup V] [Module R V] (f : G →* H) :
    (Rep.trivial R G V).ρ.IsIntertwiningMap ((Rep.trivial R H V).ρ.comp f)
      (LinearEquiv.refl R V : V →ₗ[R] V) :=
  isIntertwiningMap_res (Rep.trivial R H V) f

/-- The identity of `N` is intertwining along `g₁` from `Res(f₁)(Res(f₂)(N))` to `Res(g₂)(N)` when
`g₂ ∘ g₁ = f₂ ∘ f₁`; its `toRes` is the comparison morphism
`Res(f₁)(Res(f₂)(N)) ⟶ Res(g₁)(Res(g₂)(N))` of `K`-representations. -/
theorem isIntertwiningMap_res_res {K : Type uK} {L : Type uL} [Monoid K] [Monoid L]
    (N : Rep.{uV} R H) {f₁ : K →* G} {f₂ : G →* H} {g₁ : K →* L} {g₂ : L →* H}
    (hfg : g₂.comp g₁ = f₂.comp f₁) :
    (Rep.res f₁ (Rep.res f₂ N)).ρ.IsIntertwiningMap ((Rep.res g₂ N).ρ.comp g₁)
      (LinearMap.id : N.V →ₗ[R] N.V) :=
  ⟨fun k v ↦ congr(N.ρ ($hfg.symm k) v)⟩

/-- A representation embedded in the restriction of a trivial one along a homomorphism of monoids is
trivial. Over a ring the two conditions are Mathlib's `Rep.IsTrivial`, which is not defined over a
semiring. -/
theorem isTrivial_of_injective {A : Rep.{uV} R G} {B : Rep.{uV} R H} [B.ρ.IsTrivial] {f : G →* H}
    (φ : A ⟶ Rep.res f B) (hφ : Function.Injective φ.hom) : A.ρ.IsTrivial :=
  ⟨fun g ↦ LinearMap.ext fun a ↦ hφ ((Rep.hom_comm_apply φ g a).trans
    (Representation.isTrivial_apply B.ρ (f g) (φ.hom a)))⟩

end Rep

variable {M : Rep.{uV} R G} {N : Rep.{uV} R H} {φ : M.V →ₗ[R] N.V}

namespace Representation

namespace IsIntertwiningMap

/-- An intertwining map along `f : G →* H` read as a morphism `M ⟶ Res(f)(N)` of
`G`-representations. This is the datum that `groupHomology.chainsMap` consumes. -/
def toRes {f : G →* H} (hφ : M.ρ.IsIntertwiningMap (N.ρ.comp f) φ) : M ⟶ Rep.res f N :=
  Rep.ofHom ⟨φ, fun g ↦ by ext v; exact hφ.isIntertwining g v⟩

/-- An intertwining map along an isomorphism `e : G ≃* H` read as a morphism `Res(e⁻¹)(M) ⟶ N` of
`H`-representations. This is the datum that `groupCohomology.cochainsMap` consumes. -/
def ofRes {e : G ≃* H} (hφ : M.ρ.IsIntertwiningMap (N.ρ.comp (e : G →* H)) φ) :
    Rep.res (e.symm : H →* G) M ⟶ N :=
  Rep.ofHom ⟨φ, fun h ↦ by ext v; simpa using hφ.isIntertwining (e.symm h) v⟩

@[simp] theorem toRes_hom_toLinearMap {f : G →* H}
    (hφ : M.ρ.IsIntertwiningMap (N.ρ.comp f) φ) :
    (toRes hφ).hom.toLinearMap = φ := by simp [toRes]

/-- `toRes hφ` acts on vectors as `φ`. The coercion is stated at `IntertwiningMap M.ρ (N.ρ.comp f)`,
`simp`'s normal form of `IntertwiningMap M.ρ (Rep.res f N).ρ`, so that `simp` can use this lemma. -/
@[simp] theorem toRes_hom_apply {f : G →* H} (hφ : M.ρ.IsIntertwiningMap (N.ρ.comp f) φ) (v : M.V) :
    @DFunLike.coe (IntertwiningMap M.ρ (N.ρ.comp f)) _ _ _ (toRes hφ).hom v = φ v := by simp [toRes]

@[simp] theorem ofRes_hom_toLinearMap {e : G ≃* H}
    (hφ : M.ρ.IsIntertwiningMap (N.ρ.comp (e : G →* H)) φ) :
    (ofRes hφ).hom.toLinearMap = φ := by simp [ofRes]

end IsIntertwiningMap

end Representation

/-- The coefficient map between trivial representations on `V` along any homomorphism of monoids is
bijective: it is the identity of `V`. -/
theorem Rep.bijective_isIntertwiningMap_trivial_toRes (V : Type uV) [AddCommGroup V] [Module R V]
    (f : G →* H) : Function.Bijective (isIntertwiningMap_trivial (R := R) V f).toRes.hom := by
  have h : ⇑(isIntertwiningMap_trivial (R := R) V f).toRes.hom = id := funext fun v ↦
    Representation.IsIntertwiningMap.toRes_hom_apply _ v
  exact h ▸ Function.bijective_id

open CategoryTheory in
/-- The linear part of a morphism `M ⟶ Res(f)(N)` is an intertwining map along `f`. This is the
converse of `Representation.IsIntertwiningMap.toRes`. -/
theorem Rep.isIntertwiningMap_hom_res {f : G →* H} (φ : M ⟶ Rep.res f N) :
    M.ρ.IsIntertwiningMap (N.ρ.comp f) φ.hom.toLinearMap :=
  ⟨fun g v ↦ Rep.hom_comm_apply φ g v⟩

open CategoryTheory in
/-- The comparison morphisms `(isIntertwiningMap_res_res N hfg).toRes` from `Res(f₁)(Res(f₂)(N))`
to `Res(g₁)(Res(g₂)(N))` are natural in `N`. The square is oriented like the `comm₁₂` field
`τ₁ ≫ S₂.f = S₁.f ≫ τ₂` of a morphism of short complexes. -/
@[reassoc]
theorem Rep.isIntertwiningMap_res_res_toRes_naturality {K : Type uK} {L : Type uL} [Monoid K]
    [Monoid L] {f₁ : K →* G} {f₂ : G →* H} {g₁ : K →* L} {g₂ : L →* H}
    (hfg : g₂.comp g₁ = f₂.comp f₁) {N N' : Rep.{uV} R H} (ψ : N ⟶ N') :
    (isIntertwiningMap_res_res N hfg).toRes ≫ (resFunctor g₁).map ((resFunctor g₂).map ψ) =
      (resFunctor f₁).map ((resFunctor f₂).map ψ) ≫ (isIntertwiningMap_res_res N' hfg).toRes := by
  ext v
  simp

end RepMorphisms

section Subgroup

open CategoryTheory

variable {R : Type u} {G : Type uG} [Semiring R] [Group G]

namespace Rep

/-- The identity of the restriction of `A` to a subgroup `K`, viewed as a morphism into the
restriction to `K` (along `Subgroup.inclusion h`) of the restriction of `A` to a larger subgroup
`L`. The two representations of `K` have the same underlying module and action. -/
def resInclusionHom (A : Rep.{uV} R G) {K L : Subgroup G} (h : K ≤ L) :
    res K.subtype A ⟶ res (Subgroup.inclusion h) (res L.subtype A) :=
  𝟙 (res K.subtype A)

/-- `resInclusionHom A h` acts on vectors as the identity. The coercion is stated at
`IntertwiningMap (A.ρ.comp K.subtype) ((A.ρ.comp L.subtype).comp (Subgroup.inclusion h))`, `simp`'s
normal form of the coercion of a morphism between the two restrictions, so that `simp` can use
this lemma. -/
@[simp]
theorem resInclusionHom_hom_apply (A : Rep.{uV} R G) {K L : Subgroup G} (h : K ≤ L) (v : A.V) :
    @DFunLike.coe (Representation.IntertwiningMap (A.ρ.comp K.subtype)
      ((A.ρ.comp L.subtype).comp (Subgroup.inclusion h))) _ _ _ (resInclusionHom A h).hom v =
        v := by
  simp only [resInclusionHom]
  rfl

end Rep

end Subgroup

section Tensor

variable {R : Type u} {G : Type uG} {H : Type uH} [CommSemiring R] [Monoid G] [Monoid H]

/-- The tensor product of two intertwining maps along one homomorphism of monoids `f` is
intertwining along `f`. This is Mathlib's `Representation.IntertwiningMap.tensor`, stated for
intertwining maps along a homomorphism, over a commutative semiring and with no restriction on
the universes of the four modules. -/
theorem Representation.IsIntertwiningMap.tensor
    {V₁ : Type uV₁} {V₂ : Type uV₂} {W₁ : Type uW₁} {W₂ : Type uW₂}
    [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
    [AddCommMonoid W₁] [Module R W₁] [AddCommMonoid W₂] [Module R W₂]
    {f : G →* H} {ρ₁ : Representation R G V₁} {ρ₂ : Representation R G V₂}
    {σ₁ : Representation R H W₁} {σ₂ : Representation R H W₂}
    {φ₁ : V₁ →ₗ[R] W₁} {φ₂ : V₂ →ₗ[R] W₂}
    (h₁ : ρ₁.IsIntertwiningMap (σ₁.comp f) φ₁) (h₂ : ρ₂.IsIntertwiningMap (σ₂.comp f) φ₂) :
    (ρ₁.tprod ρ₂).IsIntertwiningMap ((σ₁.tprod σ₂).comp f) (TensorProduct.map φ₁ φ₂) :=
  ⟨((φ₁.intertwiningMap_of_isIntertwiningMap _ _ h₁.isIntertwining).tensor
    (φ₂.intertwiningMap_of_isIntertwiningMap _ _ h₂.isIntertwining)).isIntertwining⟩

variable {R : Type u} [CommRing R]

open CategoryTheory MonoidalCategory

/-- Restriction and tensor products are compatible: the tensor product of the identity maps
from the restricted representations to their originals intertwines the actions along `f`. -/
theorem Rep.isIntertwiningMap_tensor_res (N₁ N₂ : Rep.{u} R H) (f : G →* H) :
    (Rep.res f N₁ ⊗ Rep.res f N₂).ρ.IsIntertwiningMap ((N₁ ⊗ N₂).ρ.comp f)
      (TensorProduct.map ((LinearEquiv.refl R N₁.V : N₁.V →ₗ[R] N₁.V) :
          (Rep.res f N₁).V →ₗ[R] N₁.V)
        ((LinearEquiv.refl R N₂.V : N₂.V →ₗ[R] N₂.V) : (Rep.res f N₂).V →ₗ[R] N₂.V)) :=
  (isIntertwiningMap_res N₁ f).tensor (isIntertwiningMap_res N₂ f)

end Tensor

section ResMap

open CategoryTheory

variable {k : Type u} [Semiring k] {G : Type uG} {H : Type uH} [Monoid G] [Monoid H]

namespace Rep

/-- `Rep.resMap` respects composition, matching the beta-reduced form of `(Rep.resFunctor φ).map`.
-/
@[reassoc, simp]
theorem resMap_comp {M N P : Rep.{uV} k H} (φ : G →* H) (u : M ⟶ N) (v : N ⟶ P) :
    Rep.resMap φ (u ≫ v) = Rep.resMap φ u ≫ Rep.resMap φ v :=
  (Rep.resFunctor φ).map_comp u v

/-- Evaluate a composite whose first morphism is restricted along a monoid homomorphism. -/
theorem resMap_comp_hom_apply (M : Rep.{uV} k H) {N : Rep.{uV} k H} {P : Rep.{uV} k G}
    (φ : G →* H) (u : M ⟶ N) (v : Rep.res φ N ⟶ P) (x : M.V) :
    (Rep.resMap φ u ≫ v).hom x = v.hom (u.hom x) :=
  (Rep.comp_apply (Rep.resMap φ u) v x).trans
    (congrArg (fun y : N.V ↦ v.hom y) (Rep.resMap_hom_apply φ u x))

section Restricted

variable (M : Rep.{uV} k H) (N : Rep.{uV} k G)
  (r : G →* H) (L : M.V →ₗ[k] N.V)
  {src : H → M.V → M.V} {tgt : G → N.V → N.V}
  (hs : ∀ g x, M.ρ g x = src g x) (ht : ∀ g x, N.ρ g x = tgt g x)
  (he : ∀ g x, L (src (r g) x) = tgt g (L x))

/-- Construct a morphism from a restricted representation using pointwise action formulas. -/
noncomputable def homFromRes (hs : ∀ g x, M.ρ g x = src g x)
    (ht : ∀ g x, N.ρ g x = tgt g x) (he : ∀ g x, L (src (r g) x) = tgt g (L x)) :
    Rep.res r M ⟶ N :=
  Rep.ofHom ⟨L, fun g ↦ LinearMap.ext fun x ↦ by
    refine (congrArg L (LinearMap.congr_fun (Rep.coe_res_obj_ρ' r M g) x)).trans ?_
    exact (congrArg L (hs (r g) x)).trans ((he g x).trans (ht g (L x)).symm)⟩

/-- The morphism from the restricted representation acts by the given linear map. -/
@[simp] theorem homFromRes_apply (x : M.V) :
    -- The restricted action is written as a composite, as in Rep.resMap_hom_apply. Otherwise simp
    -- does not match the coercion.
    @DFunLike.coe (Representation.IntertwiningMap (M.ρ.comp r) N.ρ) _ _ _
      (homFromRes M N r L hs ht he).hom x = L x := by
  -- Rep.hom_ofHom removes the outer wrapper. The constructor stores L definitionally.
  unfold homFromRes
  rw [Rep.hom_ofHom]
  rfl

end Restricted

/-- Compare a restricted composite with a single morphism using their values at a vector. -/
theorem resMap_comp_hom_apply_eq (M : Rep.{uV} k H) {N : Rep.{uV} k H}
    {P : Rep.{uV} k G} (r : G →* H) (f : M ⟶ N) (g : Rep.res r N ⟶ P)
    (h : Rep.res r M ⟶ P)
    (x : M.V) {y : N.V} {z w : P.V} (hf : f.hom x = y) (hg : g.hom y = z)
    (hh : h.hom x = w) (e : z = w) : (Rep.resMap r f ≫ g).hom x = h.hom x :=
  (M.resMap_comp_hom_apply r f g x).trans
    ((congrArg g.hom hf).trans (hg.trans (e.trans hh.symm)))

/-- `Rep.resMap` carries `eqToHom` to `eqToHom` on restricted representations. -/
@[simp]
theorem resMap_eqToHom {M N : Rep.{uV} k H} (φ : G →* H) (h : M = N) :
    Rep.resMap φ (eqToHom h) = eqToHom (congrArg (Rep.res φ) h) :=
  eqToHom_map (Rep.resFunctor φ) h

end Rep

end ResMap

namespace TauCeti

open CategoryTheory

section Functor

variable {k : Type u} [Semiring k] {H K L : Type*} [Monoid H] [Monoid K] [Monoid L]

/-- Restricting representations along a composite homomorphism is restricting twice over.
Mathlib has no equality of this shape (`Action.resComp` is the natural isomorphism for `Action`),
so we record the equality form, which keeps the reduction out of proofs that state equalities of
restriction functors. -/
theorem _root_.MonoidHom.resFunctor_comp (φ : K →* L) (ψ : H →* K) :
    Rep.resFunctor (k := k) (φ.comp ψ) = Rep.resFunctor φ ⋙ Rep.resFunctor ψ :=
  rfl

/-- Restricting along the identity is the identity functor. -/
theorem _root_.MonoidHom.resFunctor_id :
    Rep.resFunctor (k := k) (MonoidHom.id H) = 𝟭 (Rep k H) :=
  rfl

/-- Restriction along a monoid isomorphism is an equivalence of categories, with inverse
restriction along the inverse isomorphism.  This is the `Rep` analogue of Mathlib's
`Action.resEquiv`, which does not apply because `Rep` is a structure rather than an `Action`.

Its two functors are identified with restriction by `MulEquiv.resFunctorEquiv_functor` and
`MulEquiv.resFunctorEquiv_inverse`, and its counit is the identity by
`MulEquiv.resFunctorEquiv_counitIso`. -/
def _root_.MulEquiv.resFunctorEquiv (e : H ≃* K) : Rep k K ≌ Rep k H :=
  -- Mathlib's `MulEquiv.toMonoidHom_comp_toMonoidHom_symm` and its mirror, restated for
  -- `MulEquiv.toMonoidHom`: the coercion in those lemmas is `toMonoidHom` definitionally but not
  -- syntactically, so `rw` needs this form.
  have comp_symm : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id K :=
    MulEquiv.toMonoidHom_comp_toMonoidHom_symm e
  have symm_comp : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id H :=
    MulEquiv.toMonoidHom_symm_comp_toMonoidHom e
  CategoryTheory.Equivalence.mk (Rep.resFunctor e.toMonoidHom) (Rep.resFunctor e.symm.toMonoidHom)
    (eqToIso (by rw [← MonoidHom.resFunctor_comp, comp_symm, MonoidHom.resFunctor_id]))
    (eqToIso (by rw [← MonoidHom.resFunctor_comp, symm_comp, MonoidHom.resFunctor_id]))

/-- The forward functor of the restriction equivalence is restriction along the isomorphism. -/
@[simp]
theorem _root_.MulEquiv.resFunctorEquiv_functor (e : H ≃* K) :
    (MulEquiv.resFunctorEquiv (k := k) e).functor = Rep.resFunctor e.toMonoidHom :=
  (rfl)

/-- The inverse functor of the restriction equivalence is restriction along the inverse. -/
@[simp]
theorem _root_.MulEquiv.resFunctorEquiv_inverse (e : H ≃* K) :
    (MulEquiv.resFunctorEquiv (k := k) e).inverse = Rep.resFunctor e.symm.toMonoidHom :=
  (rfl)

/-- The counit of the restriction equivalence is the identity: the two restrictions compose to
restriction along the identity, which is the identity functor. -/
theorem _root_.MulEquiv.resFunctorEquiv_counitIso (e : H ≃* K) :
    (MulEquiv.resFunctorEquiv (k := k) e).counitIso = eqToIso (by
      rw [MulEquiv.resFunctorEquiv_functor, MulEquiv.resFunctorEquiv_inverse,
        ← MonoidHom.resFunctor_comp]
      exact congrArg Rep.resFunctor (MulEquiv.toMonoidHom_symm_comp_toMonoidHom e)) :=
  (rfl)

end Functor

end TauCeti
