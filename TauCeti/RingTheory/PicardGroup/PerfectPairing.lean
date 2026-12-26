/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
import TauCeti.LinearAlgebra.TensorProduct.Along
import TauCeti.RingTheory.PicardGroup.Contraction

/-!
# Perfect semilinear pairings of invertible modules

Let `σ : R → S` be a homomorphism of commutative semirings, `M` and `P` modules over `S` and `N` an
invertible module over `R`. A pairing `b : M → N → P`, linear in the first argument and
`σ`-semilinear in the second, is perfect when `x ↦ b x` is a bijection from `M` onto the
`σ`-semilinear maps `N → P`. Two other descriptions are given here.

* If `σ` is an isomorphism, the pairing is also a linear map `M ⊗ N' → P`, where `N'` is `N` with
  its scalars transported along `σ`, and `b` is perfect if and only if this map is an isomorphism
  (`LinearMap.bijective_iff_bijective_lift`). Here `N'` may be any `S`-module with a semilinear
  equivalence `N ≃ N'`.
* If `M` and `P` are invertible as well, then `b` is perfect if and only if its values span `P`
  (`LinearMap.bijective_iff_span_eq_top`).

If `M` is invertible and `b` is perfect, then `P` is invertible
(`LinearMap.invertible_of_bijective`).

For `σ` the involution of a ring with involution, these are the perfect sesquilinear forms on
invertible modules, with values in an invertible module.

## Main results

* `LinearMap.bijective_iff_bijective_lift`, `LinearMap.bijective_iff_span_eq_top`: the two
  descriptions of perfect pairings.
-/

public section

open TauCeti TensorProduct

namespace LinearMap

variable {R S : Type*} [CommSemiring R] [CommSemiring S] {σ : R →+* S}
  {M N P : Type*} [AddCommMonoid M] [Module S M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid P] [Module S P]

section Lift

variable {N' : Type*} [AddCommMonoid N'] [Module S N']

/-- A bilinear pairing `b : M → N' → P` with `N'` invertible is perfect if and only if the linear
map `M ⊗ N' → P`, `x ⊗ y ↦ b x y`, is an isomorphism. -/
theorem bijective_lift_iff [Module.Invertible S N'] (b : M →ₗ[S] N' →ₗ[S] P) :
    Function.Bijective (TensorProduct.lift b) ↔ Function.Bijective b := by
  -- For `b = id`: under `N'^* ⊗ P ≃ Hom(N', P)`, evaluation `Hom(N', P) ⊗ N' → P` is the
  -- cancellation of `N'` against its dual.
  have hid : Function.Bijective (TensorProduct.lift (.id : (N' →ₗ[S] P) →ₗ[S] N' →ₗ[S] P)) := by
    let d := TensorProduct.congr (dualTensorHomEquiv S N' P) (.refl S N')
    have hd : (TensorProduct.lift .id).comp d.toLinearMap =
        (TensorProduct.comm S _ N' ≪≫ₗ Module.Invertible.leftCancelDualEquiv S N' P).toLinearMap :=
      TensorProduct.ext_threefold fun ξ p y ↦ by simp [d]
    rw [← Function.Bijective.of_comp_iff _ d.bijective, ← LinearEquiv.coe_toLinearMap,
      ← LinearMap.coe_comp, hd]
    exact LinearEquiv.bijective _
  have h : TensorProduct.lift b = (TensorProduct.lift .id).comp (b.rTensor N') :=
    TensorProduct.ext' fun x y ↦ by simp
  rw [h, LinearMap.coe_comp, Function.Bijective.of_comp_iff' hid,
    Module.Invertible.rTensor_bijective_iff]

/-- A pairing `b : M → N → P` with `N` invertible, linear in the first argument and semilinear in
the second, is perfect if and only if the linear map `M ⊗ N' → P`, `x ⊗ c y ↦ b x y`, is an
isomorphism. Here `c : N ≃ N'` is a semilinear equivalence, so that `N'` is `N` with its scalars
transported. -/
theorem bijective_iff_bijective_lift {τ : S →+* R} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
    [Module.Invertible R N] (b : M →ₗ[S] N →ₛₗ[σ] P) (c : N ≃ₛₗ[σ] N') :
    Function.Bijective b ↔
      Function.Bijective (TensorProduct.lift (b.compl₂ (c.symm : N' →ₛₗ[τ] N))) := by
  -- `N'` is the extension of scalars of `N` along `σ`, so it is invertible.
  have : Module.Invertible S N' := .congr <| .ofLinearMap (TensorAlong.lift (c : N →ₛₗ[σ] N'))
    ((TensorAlong.includeRight σ N).comp (c.symm : N' →ₛₗ[τ] N)) (by ext; simp) (by ext; simp)
  -- Precomposition with `c` identifies semilinear maps out of `N` with linear maps out of `N'`.
  have hc : ⇑(b.compl₂ (c.symm : N' →ₛₗ[τ] N)) = c.arrowCongr (.refl S P) ∘ b := by
    ext x y
    simp
  rw [bijective_lift_iff, hc, Function.Bijective.of_comp_iff' (LinearEquiv.bijective _)]

end Lift

variable {b : M →ₗ[S] N →ₛₗ[σ] P}

/-- A pairing `b : M → N → P` with `N` invertible, linear in the first argument and semilinear in
the second, is perfect if and only if the linear map `M ⊗ N' → P` that it induces is an isomorphism,
where `N'` is `N` with its scalars extended along `σ`. -/
private theorem bijective_iff_bijective_lift_liftEquiv [Module.Invertible R N] :
    Function.Bijective b ↔ Function.Bijective
      (TensorProduct.lift (TensorAlong.liftEquiv.toLinearMap.comp b)) := by
  rw [bijective_lift_iff, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.Bijective.of_comp_iff' TensorAlong.liftEquiv.bijective]

/-- The values of a pairing `b : M → N → P` span the range of the linear map `M ⊗ N' → P` that it
induces, where `N'` is `N` with its scalars extended along `σ`. -/
private theorem range_lift_liftEquiv :
    LinearMap.range (TensorProduct.lift (TensorAlong.liftEquiv.toLinearMap.comp b)) =
      Submodule.span S {z | ∃ x y, b x y = z} := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [LinearMap.range_eq_map, ← TensorProduct.map₂_mk_top_top_eq_top,
      ← TensorAlong.span_range_includeRight, ← Submodule.span_univ, Submodule.map₂_span_span,
      Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, -, _, ⟨y, rfl⟩, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨x, y, by simp⟩
  · rintro _ ⟨x, y, rfl⟩
    exact ⟨x ⊗ₜ TensorAlong.includeRight σ N y, by simp⟩

/-- If two invertible modules `M` and `N` are perfectly paired with values in `P`, then `P` is
invertible. -/
theorem invertible_of_bijective [Module.Invertible S M] [Module.Invertible R N]
    (hb : Function.Bijective b) : Module.Invertible S P :=
  .congr (.ofBijective _ (bijective_iff_bijective_lift_liftEquiv.1 hb))

/-- The values of a perfect pairing `b : M → N → P` with `N` invertible span `P`. -/
theorem span_eq_top_of_bijective [Module.Invertible R N] (hb : Function.Bijective b) :
    Submodule.span S {z | ∃ x y, b x y = z} = ⊤ := by
  rw [← range_lift_liftEquiv, LinearMap.range_eq_top]
  exact (bijective_iff_bijective_lift_liftEquiv.1 hb).2

/-- **Perfect pairings of invertible modules.** A pairing `b : M → N → P` of invertible modules,
linear in the first argument and semilinear in the second, is perfect, in the sense that every
semilinear map `N → P` is `b x` for a unique `x`, if and only if its values span `P`. -/
theorem bijective_iff_span_eq_top [Module.Invertible S M] [Module.Invertible R N]
    [Module.Invertible S P] :
    Function.Bijective b ↔ Submodule.span S {z | ∃ x y, b x y = z} = ⊤ := by
  refine ⟨span_eq_top_of_bijective, fun hb ↦ ?_⟩
  rw [← range_lift_liftEquiv, LinearMap.range_eq_top] at hb
  exact bijective_iff_bijective_lift_liftEquiv.2 (Module.Invertible.bijective_of_surjective hb)

end LinearMap
