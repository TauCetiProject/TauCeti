/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Tensor.Coinvariants
import TauCeti.RepresentationTheory.OfMulAction

/-!
# Tensoring a representation with the permutation bimodule of a biset

Let `L` be a group, `X` a set with a right action of `L` (written as a left action of `Lᵐᵒᵖ`,
`x · l = op l • x`) and `ρ` a representation of `L` on a module `V` over a commutative ring `k`.
The free module `k[X]` is a right module over the group algebra `k[L]`, and this file constructs
the tensor product

`k[X] ⊗_{k[L]} V`.

As in Mathlib's induced representation `Representation.IndV`, it is formed as the module of
coinvariants of a representation of `L` on `k[X] ⊗[k] V`, here `Representation.bisetTprod`, in
which `l` sends `[x] ⊗ v` to `[x · l⁻¹] ⊗ ρ l v`: its coinvariants are the quotient of
`k[X] ⊗[k] V` by the balancing relations `(a · l) ⊗ v - a ⊗ ρ l v`
(`Representation.coinvariantsKer_bisetTprod_eq_span`).

When a monoid `G` acts on `X` on the left, commuting with `L`, so that `X` is a `(G, L)`-biset and
`k[X]` a `(k[G], k[L])`-bimodule, `G` acts on `k[X] ⊗_{k[L]} V` through the first factor
(`Representation.bisetTensor`), and the construction is a functor from representations of `L` to
representations of `G` (`TauCeti.bisetTensorFunctor`). Induction, inflation and their composites,
such as Harish-Chandra induction, are functors of this form. The construction is also functorial in
the biset: a map of right `L`-sets `X → X'` induces a map `k[X] ⊗_{k[L]} V → k[X'] ⊗_{k[L]} V`, and
isomorphic `(G, L)`-bisets give isomorphic functors.

## Main definitions

* `Representation.bisetTprod X ρ`: the representation of `L` on `k[X] ⊗[k] V` whose coinvariants
  are `k[X] ⊗_{k[L]} V`.
* `Representation.bisetTensor G X ρ`: the representation of `G` on `k[X] ⊗_{k[L]} V`.
* `Representation.IntertwiningMap.bisetTensor G X f`: the map `k[X] ⊗_{k[L]} V → k[X] ⊗_{k[L]} W`
  induced by an intertwining map `f : V → W`.
* `Representation.bisetTensorMapDomain ρ f hf`: the map `k[X] ⊗_{k[L]} V → k[X'] ⊗_{k[L]} V`
  induced by a map `f : X → X'` of right `L`-sets.
* `TauCeti.bisetTensorFunctor k G X`: the functor `k[X] ⊗_{k[L]} -` from `Rep k L` to `Rep k G`.
* `Representation.bisetTensorCongr`, `TauCeti.bisetTensorFunctorCongr`: the isomorphism
  `k[X] ⊗_{k[L]} V ≃ k[X'] ⊗_{k[L]} V` induced by an isomorphism `X ≃ X'` of `(G, L)`-bisets.

## References

* S. Bouc, *Biset functors for finite groups*, Lecture Notes in Math. **1990**, Springer, 2010,
  Chapters 1 and 2 (the functor `k[X] ⊗_{k[L]} -` attached to a biset `X`).
-/

public noncomputable section

open CategoryTheory MonoidAlgebra MulOpposite
open scoped TensorProduct

universe w u v v' x

namespace Representation

section Semiring

variable {k L V : Type*} [CommSemiring k] [Group L] [AddCommMonoid V] [Module k V]
  (X : Type*) [MulAction Lᵐᵒᵖ X]

/-- The representation of `L` on `k[X] ⊗[k] V`, for a right `L`-set `X` and a representation `ρ`
of `L` on `V`, in which `l` sends `[x] ⊗ v` to `[x · l⁻¹] ⊗ ρ l v`. Its coinvariants are the tensor
product `k[X] ⊗_{k[L]} V` of the right `k[L]`-module `k[X]` and the left `k[L]`-module `V`. -/
def bisetTprod (ρ : Representation k L V) : Representation k L (k[X] ⊗[k] V) :=
  tprod ((ofMulAction k Lᵐᵒᵖ X).comp (MulEquiv.inv' L).toMonoidHom) ρ

variable (ρ : Representation k L V)

/-- `Representation.bisetTprod` is the tensor product of the permutation representation of `Lᵐᵒᵖ`
on `k[X]`, turned into a representation of `L` by inversion, with `ρ`. -/
theorem bisetTprod_def :
    ρ.bisetTprod X = tprod ((ofMulAction k Lᵐᵒᵖ X).comp (MulEquiv.inv' L).toMonoidHom) ρ :=
  (rfl)

variable {X}

/-- The action of `l` under `Representation.bisetTprod` is right translation by `l⁻¹` on `k[X]`
tensored with the action of `l` on `V`. -/
theorem bisetTprod_apply (l : L) :
    ρ.bisetTprod X l = TensorProduct.map (ofMulAction k Lᵐᵒᵖ X (op l)⁻¹) (ρ l) := by
  simp [bisetTprod_def]

@[simp]
theorem bisetTprod_apply_tmul (l : L) (a : k[X]) (v : V) :
    ρ.bisetTprod X l (a ⊗ₜ v) = ofMulAction k Lᵐᵒᵖ X (op l)⁻¹ a ⊗ₜ ρ l v := by
  rw [bisetTprod_apply, TensorProduct.map_tmul]

end Semiring

variable {k L V W : Type*} [CommRing k] [Group L] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

section Tprod

variable {X : Type*} [MulAction Lᵐᵒᵖ X] (ρ : Representation k L V)

/-- The coinvariant kernel of `Representation.bisetTprod` is spanned by the balancing relations
`(a · l) ⊗ v - a ⊗ ρ l v` of the tensor product over `k[L]`: the coinvariants are
`k[X] ⊗_{k[L]} V`. -/
theorem coinvariantsKer_bisetTprod_eq_span :
    Coinvariants.ker (ρ.bisetTprod X) = Submodule.span k {z | ∃ (a : k[X]) (v : V) (l : L),
      z = ofMulAction k Lᵐᵒᵖ X (op l) a ⊗ₜ v - a ⊗ₜ ρ l v} := by
  rw [bisetTprod_def, coinvariantsKer_tprod_eq_span]
  simp

/-- **The balancing relation** in `k[X] ⊗_{k[L]} V`: `(a · l) ⊗ v = a ⊗ ρ l v`. -/
theorem coinvariants_mk_ofMulAction_op_tmul (l : L) (a : k[X]) (v : V) :
    Coinvariants.mk (ρ.bisetTprod X) (ofMulAction k Lᵐᵒᵖ X (op l) a ⊗ₜ v) =
      Coinvariants.mk (ρ.bisetTprod X) (a ⊗ₜ ρ l v) := by
  rw [← Coinvariants.mk_self_apply (ρ.bisetTprod X) l, bisetTprod_apply_tmul, inv_self_apply]

/-- The balancing relation on a basis vector of `k[X]`: `[x · l] ⊗ v = [x] ⊗ ρ l v`. -/
@[simp]
theorem coinvariants_mk_single_op_smul_tmul (l : L) (x : X) (r : k) (v : V) :
    Coinvariants.mk (ρ.bisetTprod X) (single (op l • x) r ⊗ₜ v) =
      Coinvariants.mk (ρ.bisetTprod X) (single x r ⊗ₜ ρ l v) := by
  rw [← coinvariants_mk_ofMulAction_op_tmul, ofMulAction_single]

end Tprod

section Left

variable (G : Type*) [Monoid G] (X : Type*) [MulAction Lᵐᵒᵖ X] [MulAction G X]
  [SMulCommClass G Lᵐᵒᵖ X]

/-- For a `(G, L)`-biset `X` and a representation `ρ` of `L` on `V`, the representation of `G` on
`k[X] ⊗_{k[L]} V` through the first factor: `g • (a ⊗ v) = (g • a) ⊗ v`. -/
def bisetTensor (ρ : Representation k L V) : Representation k G (ρ.bisetTprod X).Coinvariants where
  toFun g := Coinvariants.map _ _ ⟨(ofMulAction k G X g).rTensor V, fun l ↦ by
    -- The action of `g` on `k[X]` commutes with the right action of `L`, so it is an intertwining
    -- map, and so is its tensor product with the identity of `ρ`.
    rw [bisetTprod_def]
    exact (IntertwiningMap.rTensor ρ
      (σ := (ofMulAction k Lᵐᵒᵖ X).comp (MulEquiv.inv' L).toMonoidHom)
      (τ := (ofMulAction k Lᵐᵒᵖ X).comp (MulEquiv.inv' L).toMonoidHom)
      ⟨ofMulAction k G X g, fun l ↦
        (TauCeti.commute_ofMulAction g (MulEquiv.inv' L l)).eq⟩).isIntertwining' l⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

variable {G X} {ρ : Representation k L V} {σ : Representation k L W}

@[simp]
theorem bisetTensor_mk_tmul (g : G) (a : k[X]) (v : V) :
    ρ.bisetTensor G X g (Coinvariants.mk _ (a ⊗ₜ v)) =
      Coinvariants.mk _ (ofMulAction k G X g a ⊗ₜ v) := by
  simp [bisetTensor]

variable (G X) in
/-- An intertwining map `f : V → W` of representations of `L` induces an intertwining map
`k[X] ⊗_{k[L]} V → k[X] ⊗_{k[L]} W` of representations of `G`, by `a ⊗ v ↦ a ⊗ f v`. -/
def IntertwiningMap.bisetTensor (f : IntertwiningMap ρ σ) :
    IntertwiningMap (ρ.bisetTensor G X) (σ.bisetTensor G X) where
  toLinearMap := Coinvariants.map (ρ.bisetTprod X) (σ.bisetTprod X)
    ⟨f.toLinearMap.lTensor _, fun l ↦ by
      rw [bisetTprod_def, bisetTprod_def]
      exact (f.lTensor _).isIntertwining' l⟩
  isIntertwining' g := by
    ext x v
    simp

@[simp]
theorem IntertwiningMap.bisetTensor_mk_tmul (f : IntertwiningMap ρ σ) (a : k[X]) (v : V) :
    f.bisetTensor G X (Coinvariants.mk _ (a ⊗ₜ v)) = Coinvariants.mk _ (a ⊗ₜ f v) := by
  simp [IntertwiningMap.bisetTensor]

variable (G X ρ) in
@[simp]
theorem IntertwiningMap.bisetTensor_id :
    (IntertwiningMap.id ρ).bisetTensor G X = IntertwiningMap.id (ρ.bisetTensor G X) := by
  ext x v
  simp

@[simp]
theorem IntertwiningMap.bisetTensor_comp {U : Type*} [AddCommGroup U] [Module k U]
    {τ : Representation k L U} (f : IntertwiningMap σ τ) (g : IntertwiningMap ρ σ) :
    (f.comp g).bisetTensor G X = (f.bisetTensor G X).comp (g.bisetTensor G X) := by
  ext x v
  simp

end Left

/-! ### Maps of bisets -/

section Congr

variable {X X' : Type*} [MulAction Lᵐᵒᵖ X] [MulAction Lᵐᵒᵖ X'] (ρ : Representation k L V)

/-- A map `f : X → X'` of right `L`-sets induces the linear map
`k[X] ⊗_{k[L]} V → k[X'] ⊗_{k[L]} V`, `[x] ⊗ v ↦ [f x] ⊗ v`. -/
def bisetTensorMapDomain (f : X → X') (hf : ∀ (l : Lᵐᵒᵖ) x, f (l • x) = l • f x) :
    (ρ.bisetTprod X).Coinvariants →ₗ[k] (ρ.bisetTprod X').Coinvariants :=
  Coinvariants.map _ _ ⟨(mapDomainLinearMap k k f).rTensor V, fun l ↦ by ext; simp [hf]⟩

/-- The map induced by `f : X → X'` sends the generator `[x] ⊗ v` to `[f x] ⊗ v`. -/
@[simp]
theorem bisetTensorMapDomain_mk_single_tmul (f : X → X')
    (hf : ∀ (l : Lᵐᵒᵖ) x, f (l • x) = l • f x) (x : X) (r : k) (v : V) :
    bisetTensorMapDomain ρ f hf (Coinvariants.mk _ (single x r ⊗ₜ v)) =
      Coinvariants.mk _ (single (f x) r ⊗ₜ v) := by
  simp [bisetTensorMapDomain]

variable {G : Type*} [Monoid G] [MulAction G X] [SMulCommClass G Lᵐᵒᵖ X] [MulAction G X']
  [SMulCommClass G Lᵐᵒᵖ X']

/-- An isomorphism `e : X ≃ X'` of `(G, L)`-bisets induces an equivalence
`k[X] ⊗_{k[L]} V ≃ k[X'] ⊗_{k[L]} V`, `[x] ⊗ v ↦ [e x] ⊗ v`, of representations of `G`. -/
def bisetTensorCongr (e : X ≃ X') (hG : ∀ (g : G) x, e (g • x) = g • e x)
    (hL : ∀ (l : Lᵐᵒᵖ) x, e (l • x) = l • e x) :
    (ρ.bisetTensor G X).Equiv (ρ.bisetTensor G X') :=
  .mk (.ofLinearMap (bisetTensorMapDomain ρ e hL)
      (bisetTensorMapDomain ρ e.symm fun l ↦
        (Function.Semiconj.inverse_left (hL l) e.left_inv e.right_inv).eq)
      (by ext; simp)
      (by ext; simp)) fun g ↦ by
    ext
    simp [hG]

variable {ρ} {e : X ≃ X'} {hG : ∀ (g : G) x, e (g • x) = g • e x}
  {hL : ∀ (l : Lᵐᵒᵖ) x, e (l • x) = l • e x}

/-- `Representation.bisetTensorCongr` sends the generator `[x] ⊗ v` to `[e x] ⊗ v`. -/
@[simp]
theorem bisetTensorCongr_mk_single_tmul (x : X) (r : k) (v : V) :
    ρ.bisetTensorCongr e hG hL (Coinvariants.mk _ (single x r ⊗ₜ v)) =
      Coinvariants.mk _ (single (e x) r ⊗ₜ v) :=
  bisetTensorMapDomain_mk_single_tmul ρ e hL x r v

/-- The inverse of `Representation.bisetTensorCongr` sends the generator `[x'] ⊗ v` to
`[e⁻¹ x'] ⊗ v`. -/
@[simp]
theorem bisetTensorCongr_symm_mk_single_tmul (x : X') (r : k) (v : V) :
    (ρ.bisetTensorCongr e hG hL).symm (Coinvariants.mk _ (single x r ⊗ₜ v)) =
      Coinvariants.mk _ (single (e.symm x) r ⊗ₜ v) :=
  bisetTensorMapDomain_mk_single_tmul ρ e.symm
    (fun l ↦ (Function.Semiconj.inverse_left (hL l) e.left_inv e.right_inv).eq) x r v

/-- The equivalence `Representation.bisetTensorCongr` is natural in the representation of `L`. -/
theorem bisetTensorCongr_bisetTensor_apply {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k L W} (f : IntertwiningMap ρ σ) (z : (ρ.bisetTprod X).Coinvariants) :
    σ.bisetTensorCongr e hG hL (f.bisetTensor G X z) =
      f.bisetTensor G X' (ρ.bisetTensorCongr e hG hL z) := by
  suffices H : (σ.bisetTensorCongr e hG hL).toLinearMap ∘ₗ (f.bisetTensor G X).toLinearMap =
      (f.bisetTensor G X').toLinearMap ∘ₗ (ρ.bisetTensorCongr e hG hL).toLinearMap from
    LinearMap.congr_fun H z
  ext x v
  simp

end Congr

end Representation

namespace TauCeti

variable (k : Type u) [CommRing k] (G : Type v) [Monoid G] {L : Type v'} [Group L]

section Functor

variable (X : Type x) [MulAction Lᵐᵒᵖ X] [MulAction G X] [SMulCommClass G Lᵐᵒᵖ X]

/-- For a `(G, L)`-biset `X`, the functor `k[X] ⊗_{k[L]} -` from representations of `L` to
representations of `G`: tensoring with the permutation bimodule of `X`.

The body is exposed so that `(bisetTensorFunctor k G X).obj M` unfolds to
`Rep.of (M.ρ.bisetTensor G X)`, which lets isomorphisms out of it be built by `Rep.mkIso`. -/
@[expose]
def bisetTensorFunctor : Rep.{w} k L ⥤ Rep.{max w u x} k G where
  obj M := Rep.of (M.ρ.bisetTensor G X)
  map f := Rep.ofHom (f.hom.bisetTensor G X)
  map_id M := by
    ext : 1
    exact Representation.IntertwiningMap.bisetTensor_id G X M.ρ
  map_comp f g := by
    ext : 1
    exact Representation.IntertwiningMap.bisetTensor_comp g.hom f.hom

variable {k G X}

@[simp]
theorem _root_.Rep.bisetTensorFunctor_obj (M : Rep.{w} k L) :
    (bisetTensorFunctor k G X).obj M = Rep.of (M.ρ.bisetTensor G X) :=
  (rfl)

@[simp]
theorem _root_.Rep.Hom.bisetTensorFunctor_map {M M' : Rep.{w} k L} (f : M ⟶ M') :
    (bisetTensorFunctor k G X).map f = Rep.ofHom (f.hom.bisetTensor G X) :=
  (rfl)

end Functor

section Congr

variable {X X' : Type x} [MulAction Lᵐᵒᵖ X] [MulAction G X] [SMulCommClass G Lᵐᵒᵖ X]
  [MulAction Lᵐᵒᵖ X'] [MulAction G X'] [SMulCommClass G Lᵐᵒᵖ X']

/-- An isomorphism of `(G, L)`-bisets `X ≃ X'` induces a natural isomorphism between the functors
`k[X] ⊗_{k[L]} -` and `k[X'] ⊗_{k[L]} -`. -/
def bisetTensorFunctorCongr (e : X ≃ X') (hG : ∀ (g : G) x, e (g • x) = g • e x)
    (hL : ∀ (l : Lᵐᵒᵖ) x, e (l • x) = l • e x) :
    bisetTensorFunctor.{w} k G (L := L) X ≅ bisetTensorFunctor k G X' :=
  NatIso.ofComponents (fun M ↦ Rep.mkIso (M.ρ.bisetTensorCongr e hG hL)) fun f ↦ by
    ext z
    -- Evaluated at `z`, the naturality square unfolds to the elementwise statement: composition in
    -- `Rep` is composition of intertwining maps (`Rep.hom_comp`), the components are `Rep.mkIso`
    -- of the equivalences, and the functors act on `f` by `Rep.Hom.bisetTensorFunctor_map`.
    exact Representation.bisetTensorCongr_bisetTensor_apply (hG := hG) (hL := hL) f.hom z

variable {k G} {e : X ≃ X'} {hG : ∀ (g : G) x, e (g • x) = g • e x}
  {hL : ∀ (l : Lᵐᵒᵖ) x, e (l • x) = l • e x}

/-- The components of `TauCeti.bisetTensorFunctorCongr` are the equivalences
`Representation.bisetTensorCongr`. -/
@[simp]
theorem _root_.Rep.bisetTensorFunctorCongr_hom_app (M : Rep.{w} k L) :
    (bisetTensorFunctorCongr k G e hG hL).hom.app M =
      (Rep.mkIso (M.ρ.bisetTensorCongr e hG hL)).hom :=
  (rfl)

/-- The components of the inverse of `TauCeti.bisetTensorFunctorCongr` are the inverses of the
equivalences `Representation.bisetTensorCongr`. -/
@[simp]
theorem _root_.Rep.bisetTensorFunctorCongr_inv_app (M : Rep.{w} k L) :
    (bisetTensorFunctorCongr k G e hG hL).inv.app M =
      (Rep.mkIso (M.ρ.bisetTensorCongr e hG hL)).inv :=
  (rfl)

end Congr

end TauCeti
