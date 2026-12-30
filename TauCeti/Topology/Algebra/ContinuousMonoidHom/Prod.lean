/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Monoid
import TauCeti.Algebra.Group.Prod

/-!
# Products and coproducts of continuous monoid homomorphisms

Mathlib's continuous projections `ContinuousMonoidHom.fst` and `ContinuousMonoidHom.snd` of a
product of topological monoids are built from the projections `MonoidHom.fst` and
`MonoidHom.snd`, and its coproduct `ContinuousMonoidHom.coprod` builds a continuous homomorphism
`A × B →ₜ* E` from a pair of continuous homomorphisms `A →ₜ* E` and `B →ₜ* E` into a commutative
topological monoid. This file supplies the missing projection coercions and the universal property
of `ContinuousMonoidHom.coprod`, mirroring `Mathlib.Algebra.Group.Prod`. It also characterizes
continuous homomorphisms trivial on the second factor for any target monoid with a topology,
without assuming commutativity.

## Main definitions

* `ContinuousMonoidHom.compFstEquiv` identifies continuous homomorphisms from `A` to `E` with
  those from `A × B` to `E` that are trivial on `{1} × B`.

* `ContinuousMonoidHom.coprodEquiv`: the multiplicative equivalence
  `(A →ₜ* E) × (B →ₜ* E) ≃* (A × B →ₜ* E)` sending `(f, g)` to `f.coprod g`, with inverse
  `h ↦ (h.comp (inl A B), h.comp (inr A B))`.
* `Subgroup.prodTopSnd`: the projection `K × J → J` on the subgroup `K × J` of `G × J`.
* `Subgroup.kerProdTopSndEquiv`: the kernel of this projection is `K`.

## Main statements

* `ContinuousMonoidHom.comp_inl_comp_fst_eq_iff` says that restricting `f` to `A` and extending
  along the first projection recovers `f` exactly when `f (1, b) = 1` for every `b`.

* `ContinuousMonoidHom.coe_fst` and `ContinuousMonoidHom.coe_snd`: the underlying homomorphisms
  of the continuous projections.
* `ContinuousMonoidHom.coprod_comp_inl` and `ContinuousMonoidHom.coprod_comp_inr`: restricting
  `f.coprod g` along the factor inclusions recovers `f` and `g`.
* `ContinuousMonoidHom.coprod_unique`: a continuous homomorphism `A × B →ₜ* E` is uniquely
  determined by its restrictions along `inl` and `inr`.
* `ContinuousMonoidHom.comp_coprod`: postcomposition commutes with `coprod`.
* `Subgroup.isOpenQuotientMap_prodTopSnd`: the projection `K × J → J` is an open quotient map.
-/

public section

namespace ContinuousMonoidHom

section Projections

variable (A B : Type*) [Monoid A] [Monoid B] [TopologicalSpace A] [TopologicalSpace B]

/-- The underlying homomorphism of the continuous first projection is `MonoidHom.fst`. -/
@[to_additive (attr := simp) /-- The underlying additive homomorphism of the continuous first
projection is `AddMonoidHom.fst`. -/]
theorem coe_fst : (fst A B : A × B →* A) = MonoidHom.fst A B :=
  rfl

/-- The underlying homomorphism of the continuous second projection is `MonoidHom.snd`. -/
@[to_additive (attr := simp) /-- The underlying additive homomorphism of the continuous second
projection is `AddMonoidHom.snd`. -/]
theorem coe_snd : (snd A B : A × B →* B) = MonoidHom.snd A B :=
  rfl

end Projections

section FirstFactor

variable {A B E : Type*} [Monoid A] [Monoid B] [Monoid E]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E]

/-- A map on a product comes from its restriction to the first factor precisely when
it kills the second factor. -/
@[to_additive /-- A continuous additive map factors through the first projection exactly
when it vanishes on the second factor. -/]
theorem comp_inl_comp_fst_eq_iff (f : A × B →ₜ* E) :
    (f.comp (inl A B)).comp (fst A B) = f ↔ ∀ b : B, f (1, b) = 1 := by
  constructor
  · intro h b
    rw [← h, coe_comp, Function.comp_apply, fst_toFun, map_one]
  · intro h
    ext x
    rw [coe_comp, Function.comp_apply, fst_toFun, coe_comp, Function.comp_apply, inl_toFun]
    -- The identity equivalence and its inverse reduce to the identity on pairs.
    -- The underlying monoid homomorphism acts by the same function as f.
    exact (f.toMonoidHom.apply_eq_apply_symm_fst_of_forall (MulEquiv.refl _) h x).symm

variable (A B E) in
/-- Extension by the first projection identifies maps on the first factor with maps
on the product trivial on the second factor. The inverse restricts along the inclusion. -/
@[to_additive /-- Continuous additive maps on the first factor correspond to continuous
additive maps on the product vanishing on the second factor. -/]
def compFstEquiv : (A →ₜ* E) ≃ {f : A × B →ₜ* E // ∀ b : B, f (1, b) = 1} where
  toFun g := ⟨g.comp (fst A B), fun b ↦ by
    rw [coe_comp, Function.comp_apply, fst_toFun, map_one]⟩
  invFun f := f.val.comp (inl A B)
  left_inv g := by
    ext x
    simp only [coe_comp, Function.comp_apply, inl_toFun, fst_toFun]
  right_inv f := Subtype.ext ((comp_inl_comp_fst_eq_iff f.val).mpr f.property)

@[to_additive (attr := simp)]
theorem coe_compFstEquiv_apply (g : A →ₜ* E) :
    (compFstEquiv A B E g).val = g.comp (fst A B) := (rfl)

@[to_additive (attr := simp)]
theorem compFstEquiv_symm_apply (f : {f : A × B →ₜ* E // ∀ b : B, f (1, b) = 1}) :
    (compFstEquiv A B E).symm f = f.val.comp (inl A B) := (rfl)

end FirstFactor

section Coprod

variable {A B E : Type*} [Monoid A] [Monoid B] [CommMonoid E]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E] [ContinuousMul E]

/-- Restricting the coproduct `f.coprod g` to the first factor recovers `f`. -/
@[to_additive (attr := simp)
/-- Restricting the coproduct `f.coprod g` to the first factor recovers `f`. -/]
theorem coprod_comp_inl (f : A →ₜ* E) (g : B →ₜ* E) :
    (f.coprod g).comp (inl A B) = f :=
  toMonoidHom_injective (MonoidHom.coprod_comp_inl f.toMonoidHom g.toMonoidHom)

/-- Restricting the coproduct `f.coprod g` to the second factor recovers `g`. -/
@[to_additive (attr := simp)
/-- Restricting the coproduct `f.coprod g` to the second factor recovers `g`. -/]
theorem coprod_comp_inr (f : A →ₜ* E) (g : B →ₜ* E) :
    (f.coprod g).comp (inr A B) = g :=
  toMonoidHom_injective (MonoidHom.coprod_comp_inr f.toMonoidHom g.toMonoidHom)

/-- A continuous homomorphism from a product is reconstructed from its restrictions to the two
factors. -/
@[to_additive (attr := simp)
/-- A continuous additive homomorphism from a product is reconstructed from its restrictions to
the two factors. -/]
theorem coprod_unique (h : A × B →ₜ* E) :
    (h.comp (inl A B)).coprod (h.comp (inr A B)) = h :=
  toMonoidHom_injective (MonoidHom.coprod_unique h.toMonoidHom)

/-- The coproduct of the two factor inclusions is the identity on `A × B`. -/
@[to_additive (attr := simp)
/-- The coproduct of the two factor inclusions is the identity on `A × B`. -/]
theorem coprod_inl_inr (A B : Type*) [CommMonoid A] [CommMonoid B]
    [TopologicalSpace A] [TopologicalSpace B] [ContinuousMul A] [ContinuousMul B] :
    (inl A B).coprod (inr A B) = id (A × B) :=
  coprod_unique (id (A × B))

/-- Postcomposition with a continuous homomorphism commutes with `coprod`. -/
@[to_additive
/-- Postcomposition with a continuous additive homomorphism commutes with `coprod`. -/]
theorem comp_coprod {F : Type*} [CommMonoid F] [TopologicalSpace F] [ContinuousMul F]
    (φ : E →ₜ* F) (f : A →ₜ* E) (g : B →ₜ* E) :
    φ.comp (f.coprod g) = (φ.comp f).coprod (φ.comp g) :=
  toMonoidHom_injective (MonoidHom.comp_coprod φ.toMonoidHom f.toMonoidHom g.toMonoidHom)

/-- The coproduct of trivial homomorphisms is trivial. -/
@[to_additive (attr := simp) /-- The coproduct of zero additive homomorphisms is zero. -/]
theorem coprod_one_one : (1 : A →ₜ* E).coprod (1 : B →ₜ* E) = 1 :=
  ext fun _ ↦ by simp

/-- Taking the first factor trivial turns `coprod` into pullback along `snd`. -/
@[to_additive /-- Taking the first factor zero turns `coprod` into pullback along `snd`. -/]
theorem coprod_one_left (g : B →ₜ* E) :
    (1 : A →ₜ* E).coprod g = g.comp (snd A B) :=
  ext fun _ ↦ by simp

/-- Taking the second factor trivial turns `coprod` into pullback along `fst`. -/
@[to_additive /-- Taking the second factor zero turns `coprod` into pullback along `fst`. -/]
theorem coprod_one_right (f : A →ₜ* E) :
    f.coprod (1 : B →ₜ* E) = f.comp (fst A B) :=
  ext fun _ ↦ by simp

/-- Pointwise multiplication commutes with `coprod`. -/
@[to_additive /-- Pointwise addition commutes with `coprod`. -/]
theorem coprod_mul (f₁ f₂ : A →ₜ* E) (g₁ g₂ : B →ₜ* E) :
    (f₁ * f₂).coprod (g₁ * g₂) = f₁.coprod g₁ * f₂.coprod g₂ :=
  ext fun p ↦ by simp [mul_mul_mul_comm]

/-- Pointwise inversion commutes with `coprod`. -/
@[to_additive /-- Pointwise negation commutes with `coprod`. -/]
theorem coprod_inv {E : Type*} [CommGroup E] [TopologicalSpace E] [IsTopologicalGroup E]
    (f : A →ₜ* E) (g : B →ₜ* E) :
    f⁻¹.coprod g⁻¹ = (f.coprod g)⁻¹ :=
  ext fun _ ↦ by simp [mul_comm]

variable (A B E) in
/-- Continuous homomorphisms out of `A × B` correspond multiplicatively to pairs of continuous
homomorphisms out of `A` and `B`. -/
@[to_additive /-- Continuous additive homomorphisms out of `A × B` correspond additively to pairs
of continuous additive homomorphisms out of `A` and `B`. -/]
def coprodEquiv : (A →ₜ* E) × (B →ₜ* E) ≃* (A × B →ₜ* E) where
  toFun p := p.1.coprod p.2
  invFun h := (h.comp (inl A B), h.comp (inr A B))
  left_inv p := Prod.ext (coprod_comp_inl p.1 p.2) (coprod_comp_inr p.1 p.2)
  right_inv := coprod_unique
  map_mul' p q := coprod_mul p.1 q.1 p.2 q.2

@[to_additive (attr := simp)]
theorem coprodEquiv_apply (p : (A →ₜ* E) × (B →ₜ* E)) :
    coprodEquiv A B E p = p.1.coprod p.2 :=
  (rfl)

@[to_additive (attr := simp)]
theorem coprodEquiv_symm_apply (h : A × B →ₜ* E) :
    (coprodEquiv A B E).symm h = (h.comp (inl A B), h.comp (inr A B)) :=
  (rfl)

end Coprod

end ContinuousMonoidHom

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] (K : Subgroup G)
  (J : Type*) [Group J] [TopologicalSpace J]

/-- The projection `K × J → J` on the subgroup `K × J` of `G × J`, for a subgroup `K` of `G`. -/
@[to_additive /-- The projection `K × J → J` on the additive subgroup `K × J` of `G × J`, for an
additive subgroup `K` of `G`. -/]
abbrev prodTopSnd : K.prod (⊤ : Subgroup J) →ₜ* J :=
  (ContinuousMonoidHom.snd G J).comp ⟨(K.prod ⊤).subtype, continuous_subtypeVal⟩

/-- The projection `K × J → J` is an open quotient map, for every subgroup `K` of `G`. -/
@[to_additive /-- The projection `K × J → J` is an open quotient map, for every additive subgroup
`K` of `G`. -/]
theorem isOpenQuotientMap_prodTopSnd : IsOpenQuotientMap (K.prodTopSnd J) where
  surjective j := ⟨⟨(1, j), ⟨K.one_mem, trivial⟩⟩, rfl⟩
  continuous := (K.prodTopSnd J).continuous
  isOpenMap := by
    rintro _ ⟨W, hW, rfl⟩
    have h : K.prodTopSnd J '' (Subtype.val ⁻¹' W) = ⋃ k : K, (fun j ↦ ((k : G), j)) ⁻¹' W := by
      ext j
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_iUnion]
      exact ⟨fun ⟨x, hx, hj⟩ ↦ ⟨⟨x.val.1, x.property.1⟩, hj ▸ hx⟩,
        fun ⟨k, hk⟩ ↦ ⟨⟨(k, j), ⟨k.property, trivial⟩⟩, hk, rfl⟩⟩
    rw [h]
    exact isOpen_iUnion fun k ↦ hW.preimage (by fun_prop)

/-- The kernel of the projection `K × J → J` is `K`. -/
@[to_additive /-- The kernel of the projection `K × J → J` is `K`. -/]
def kerProdTopSndEquiv : (K.prodTopSnd J : K.prod (⊤ : Subgroup J) →* J).ker ≃ₜ* K where
  toFun x := ⟨x.val.val.1, x.val.property.1⟩
  invFun k := ⟨⟨(k, 1), ⟨k.property, trivial⟩⟩, rfl⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.ext rfl x.property.symm))
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The isomorphism from the kernel of `K × J → J` to `K` is the first projection. -/
@[to_additive /-- The isomorphism from the kernel of `K × J → J` to `K` is the first
projection. -/]
theorem coe_kerProdTopSndEquiv_apply (x : (K.prodTopSnd J : K.prod (⊤ : Subgroup J) →* J).ker) :
    (K.kerProdTopSndEquiv J x : G) = x.val.val.1 :=
  (rfl)

/-- The isomorphism from `K` to the kernel of `K × J → J` sends `k` to `(k, 1)`. -/
@[to_additive /-- The isomorphism from `K` to the kernel of `K × J → J` sends `k` to
`(k, 0)`. -/]
theorem coe_kerProdTopSndEquiv_symm_apply (k : K) :
    (((K.kerProdTopSndEquiv J).symm k).val : G × J) = (↑k, 1) :=
  (rfl)

end Subgroup
