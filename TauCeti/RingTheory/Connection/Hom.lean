/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.TensorProduct
public import Mathlib.LinearAlgebra.Contraction

import TauCeti.LinearAlgebra.TensorProduct.Map

/-!
# Hom and dual connections

Let `d : A → Ω` be a derivation and let `∇` and `∇'` be connections on `A`-modules `M` and `N`,
with `M` finitely generated and projective. The module `Hom_A(M, N)` carries the connection

`(∇φ)(m) = ∇'(φ m) - (φ ⊗ 1)(∇m)`

(`TauCeti.ModuleConnection.hom`). The right-hand side is a priori a linear map `M → N ⊗ Ω`; it is
the image of a unique element of `Hom_A(M, N) ⊗ Ω` because the canonical map
`Hom_A(M, N) ⊗ Ω → Hom_A(M, N ⊗ Ω)` is an isomorphism for finitely generated projective `M`
(`TensorProduct.rTensorHomEquivHomRTensor`). Taking `N = A` with the connection `d` gives the
*dual connection* on `Module.Dual A M` (`TauCeti.ModuleConnection.dual`).

The value `∇φ` measures the failure of `φ` to be horizontal, so a linear map is horizontal exactly
when it is a horizontal section of `Hom_A(M, N)` (`TauCeti.ModuleConnection.hom_eq_zero_iff`). The
Hom connection is the unique connection on `Hom_A(M, N)` for which evaluation
`Hom_A(M, N) ⊗ M → N` is horizontal
(`TauCeti.ModuleConnection.eq_hom_iff_isHorizontal_lift_id`). Composition with horizontal maps
on either side is horizontal.

Given an exterior derivative `D` on `⋀Ω` extending `d`, the curvature of the Hom connection is
`K(φ) = K' ∘ φ - (φ ⊗ 1) ∘ K` (`TauCeti.ModuleConnection.rTensorHomToHomRTensor_curvature_hom`):
since evaluation is horizontal, it commutes with the curvatures
(`TauCeti.ModuleConnection.IsHorizontal.rTensor_curvature`), and the curvature of the tensor
product connection is `K ⊗ 1 + 1 ⊗ K` (`TauCeti.ModuleConnection.curvature_tensor_tmul`). So the
Hom connection of integrable connections is integrable
(`TauCeti.ModuleConnection.IsIntegrable.hom`), and so is the dual of an integrable connection.

## Main definitions

* `TauCeti.ModuleConnection.hom c c'`: the connection on `M →ₗ[A] N`.
* `TauCeti.ModuleConnection.dual c`: the dual connection on `Module.Dual A M`.

## Main results

* `TauCeti.ModuleConnection.rTensorHomToHomRTensor_hom`: `(∇φ)(m) = ∇'(φ m) - (φ ⊗ 1)(∇m)`.
* `TauCeti.ModuleConnection.hom_eq_zero_iff`: `∇φ = 0` if and only if `φ` is horizontal.
* `TauCeti.ModuleConnection.eq_hom_iff`: the Hom connection is characterized by its values
  `(∇φ)(m)`.
* `TauCeti.ModuleConnection.eq_hom_iff_isHorizontal_lift_id`: the Hom connection is the unique
  connection for which evaluation is horizontal; `TauCeti.ModuleConnection.isHorizontal_lift_id`
  and `TauCeti.ModuleConnection.isHorizontal_contractLeft` state that evaluation and the dual
  pairing are horizontal.
* `TauCeti.ModuleConnection.IsHorizontal.hom_llcomp`,
  `TauCeti.ModuleConnection.IsHorizontal.hom_lcomp`: functoriality of the Hom connection.
* `TauCeti.ModuleConnection.eq_dual_iff_isHorizontal_contractLeft`: the dual connection is the
  unique connection for which the dual pairing is horizontal.
* `TauCeti.ModuleConnection.IsHorizontal.dualMap`: the transpose of a horizontal map is horizontal
  for the dual connections.
* `TauCeti.ModuleConnection.rTensorHomToHomRTensor_curvature_hom`,
  `TauCeti.ModuleConnection.rTensorHomToHomRTensor_curvature_dual`: the curvatures of the Hom
  and dual connections.
* `TauCeti.ModuleConnection.IsIntegrable.hom`, `TauCeti.ModuleConnection.IsIntegrable.dual`: Hom
  and dual connections of integrable connections are integrable.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS 39 (1970),
  §1.1. <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
* The Stacks Project, [Remark 60.6.8](https://stacks.math.columbia.edu/tag/07I0).
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

section Semiring

variable {R A Ω : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] {d : Derivation R A Ω}
  {M N : Type*} [AddCommMonoid M] [Module A M] [AddCommGroup N] [Module A N]

/-- The linear map `m ↦ ∇'(φ m) - (φ ⊗ 1)(∇m)`, the value of the Hom connection on `φ` before it
is transported to `Hom_A(M, N) ⊗ Ω`. -/
private def homAux (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    (M →ₗ[A] N) →+ M →ₗ[A] N ⊗[A] Ω where
  toFun φ :=
    { toFun := fun m ↦ c' (φ m) - φ.rTensor Ω (c m)
      map_add' := fun m m' ↦ by
        simp only [map_add]
        abel
      map_smul' := fun a m ↦ by
        simp only [map_smul, leibniz, map_add, LinearMap.rTensor_tmul, RingHom.id_apply,
          smul_sub]
        abel }
  map_zero' := by ext; simp
  map_add' φ ψ := by
    ext m
    simp only [LinearMap.add_apply, map_add, LinearMap.rTensor_add, LinearMap.coe_mk,
      AddHom.coe_mk]
    abel

private theorem homAux_apply (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (φ : M →ₗ[A] N) (m : M) : homAux c c' φ m = c' (φ m) - φ.rTensor Ω (c m) :=
  (rfl)

variable [Module.Projective A M] [Module.Finite A M]

/-- The *Hom connection* on `M →ₗ[A] N` induced by connections `∇` on a finitely generated
projective module `M` and `∇'` on `N`: the value on `φ` is the one-form corresponding to the
linear map `m ↦ ∇'(φ m) - (φ ⊗ 1)(∇m)` under `Hom_A(M, N) ⊗ Ω ≃ Hom_A(M, N ⊗ Ω)`
(`TauCeti.ModuleConnection.rTensorHomToHomRTensor_hom`). -/
noncomputable def hom (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    ModuleConnection d (M →ₗ[A] N) where
  toAddMonoidHom :=
    (rTensorHomEquivHomRTensor A M N Ω).symm.toLinearMap.toAddMonoidHom.comp (homAux c c')
  leibniz' a φ := by
    refine (rTensorHomEquivHomRTensor A M N Ω).injective (LinearMap.ext fun m ↦ ?_)
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, map_add, map_smul,
      rTensorHomEquivHomRTensor_apply, LinearMap.add_apply, LinearMap.smul_apply,
      rTensorHomToHomRTensor_apply, homAux_apply, LinearMap.smul_apply, leibniz,
      LinearMap.rTensor_smul, smul_sub]
    abel

/-- **The Hom connection** evaluated at `m`: `(∇φ)(m) = ∇'(φ m) - (φ ⊗ 1)(∇m)`. -/
@[simp]
theorem rTensorHomToHomRTensor_hom (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (φ : M →ₗ[A] N) (m : M) :
    rTensorHomToHomRTensor (.id A) M N Ω (c.hom c' φ) m = c' (φ m) - φ.rTensor Ω (c m) := by
  rw [← rTensorHomEquivHomRTensor_apply]
  exact LinearMap.congr_fun ((rTensorHomEquivHomRTensor A M N Ω).apply_symm_apply _) m

/-- The characteristic property of the Hom connection: a connection on `M →ₗ[A] N` is the Hom
connection if and only if its value on every `φ`, evaluated at every `m`, is
`∇'(φ m) - (φ ⊗ 1)(∇m)`. -/
theorem eq_hom_iff (c : ModuleConnection d M)
    (c' : ModuleConnection d N) (c'' : ModuleConnection d (M →ₗ[A] N)) :
    c'' = c.hom c' ↔ ∀ φ m, rTensorHomToHomRTensor (.id A) M N Ω (c'' φ) m =
      c' (φ m) - φ.rTensor Ω (c m) := by
  refine ⟨fun h φ m ↦ h ▸ rTensorHomToHomRTensor_hom c c' φ m, fun h ↦ ext fun φ ↦ ?_⟩
  refine (rTensorHomEquivHomRTensor A M N Ω).injective (LinearMap.ext fun m ↦ ?_)
  rw [rTensorHomEquivHomRTensor_apply, rTensorHomEquivHomRTensor_apply, h,
    rTensorHomToHomRTensor_hom]

/-- **A linear map is horizontal exactly when it is a horizontal section of the Hom
connection**: `∇φ = 0` if and only if `∇' ∘ φ = (φ ⊗ 1) ∘ ∇`. -/
@[simp]
theorem hom_eq_zero_iff (c : ModuleConnection d M) (c' : ModuleConnection d N) (φ : M →ₗ[A] N) :
    c.hom c' φ = 0 ↔ c.IsHorizontal c' φ := by
  rw [← (rTensorHomEquivHomRTensor A M N Ω).map_eq_zero_iff, isHorizontal_iff, LinearMap.ext_iff]
  simp only [rTensorHomEquivHomRTensor_apply, rTensorHomToHomRTensor_hom, LinearMap.zero_apply,
    sub_eq_zero]

/-! ### Evaluation -/

/-- **Evaluation is horizontal**: `Hom_A(M, N) ⊗ M → N`, `φ ⊗ m ↦ φ m`, is horizontal for the
tensor product of the Hom connection with `∇` and for `∇'`. -/
theorem isHorizontal_lift_id (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    ((c.hom c').tensor c).IsHorizontal c' (TensorProduct.lift LinearMap.id) := by
  refine (isHorizontal_iff_tmul _ _ _).2 fun φ m ↦ ?_
  rw [tensor_tmul, map_add, rTensor_lift_id_rTensor_mk_flip, rTensor_lift_id_rTensor_mk,
    rTensorHomToHomRTensor_hom, sub_add_cancel, lift.tmul, LinearMap.id_apply]

/-- **The universal property of the Hom connection**: it is the unique connection on
`Hom_A(M, N)` for which evaluation `Hom_A(M, N) ⊗ M → N` is horizontal. -/
theorem eq_hom_iff_isHorizontal_lift_id (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (c'' : ModuleConnection d (M →ₗ[A] N)) :
    c'' = c.hom c' ↔ (c''.tensor c).IsHorizontal c' (TensorProduct.lift LinearMap.id) := by
  refine ⟨fun h ↦ h ▸ isHorizontal_lift_id c c', fun h ↦ ?_⟩
  refine (eq_hom_iff c c' c'').2 fun φ m ↦ ?_
  have := (isHorizontal_iff _ _ _).1 h (φ ⊗ₜ m)
  rw [tensor_tmul, map_add, rTensor_lift_id_rTensor_mk_flip, rTensor_lift_id_rTensor_mk,
    lift.tmul, LinearMap.id_apply] at this
  rw [this, add_sub_cancel_right]

/-! ### Functoriality -/

/-- Composition on the left with a horizontal map `g : N → N'` is horizontal for the Hom
connections. -/
theorem IsHorizontal.hom_llcomp {N' : Type*} [AddCommGroup N'] [Module A N']
    {c₁ : ModuleConnection d N} {c₂ : ModuleConnection d N'} {g : N →ₗ[A] N'}
    (hg : c₁.IsHorizontal c₂ g) (c : ModuleConnection d M) :
    (c.hom c₁).IsHorizontal (c.hom c₂) (LinearMap.llcomp A M N N' g) := by
  refine (isHorizontal_iff _ _ _).2 fun φ ↦ ?_
  refine (rTensorHomEquivHomRTensor A M N' Ω).injective (LinearMap.ext fun m ↦ ?_)
  rw [rTensorHomEquivHomRTensor_apply, rTensorHomEquivHomRTensor_apply,
    rTensorHomToHomRTensor_hom,
    rTensorHomToHomRTensor_rTensor_apply (g := g) (LinearMap.llcomp_apply g · m),
    rTensorHomToHomRTensor_hom]
  simp [(isHorizontal_iff _ _ _).1 hg, LinearMap.llcomp_apply', ← LinearMap.rTensor_comp_apply]

/-- Composition on the right with a horizontal map `f : M₁ → M₂` is horizontal for the Hom
connections. -/
theorem IsHorizontal.hom_lcomp {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module A M₁]
    [Module.Projective A M₁] [Module.Finite A M₁] [AddCommMonoid M₂] [Module A M₂]
    [Module.Projective A M₂] [Module.Finite A M₂] {c₁ : ModuleConnection d M₁}
    {c₂ : ModuleConnection d M₂} {f : M₁ →ₗ[A] M₂} (hf : c₁.IsHorizontal c₂ f)
    (c' : ModuleConnection d N) :
    (c₂.hom c').IsHorizontal (c₁.hom c') (LinearMap.lcomp A N f) := by
  refine (isHorizontal_iff _ _ _).2 fun φ ↦ ?_
  refine (rTensorHomEquivHomRTensor A M₁ N Ω).injective (LinearMap.ext fun m ↦ ?_)
  rw [rTensorHomEquivHomRTensor_apply, rTensorHomEquivHomRTensor_apply,
    rTensorHomToHomRTensor_hom,
    rTensorHomToHomRTensor_rTensor_apply (g := LinearMap.id) (m := f m)
      (fun φ ↦ by rw [LinearMap.lcomp_apply, LinearMap.id_apply]),
    LinearMap.rTensor_id_apply, rTensorHomToHomRTensor_hom]
  simp [(isHorizontal_iff _ _ _).1 hf, LinearMap.lcomp_apply', ← LinearMap.rTensor_comp_apply]

end Semiring

/-! ### The dual connection -/

section Dual

variable {R A Ω : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] {d : Derivation R A Ω}
  {M : Type*} [AddCommMonoid M] [Module A M] [Module.Projective A M] [Module.Finite A M]

/-- The *dual connection* on `Module.Dual A M` of a connection `∇` on a finitely generated
projective module `M`: the Hom connection into `A` with the connection `d`, so that
`(∇f)(m) = d(f m) - (f ⊗ 1)(∇m)`. -/
noncomputable def dual (c : ModuleConnection d M) : ModuleConnection d (Module.Dual A M) :=
  c.hom d.moduleConnection

/-- The dual connection is the Hom connection into `A` with the connection `d`. -/
theorem dual_def (c : ModuleConnection d M) : c.dual = c.hom d.moduleConnection :=
  (rfl)

/-- **The dual connection** evaluated at `m`: `(∇f)(m) = d(f m) - (f ⊗ 1)(∇m)`. -/
@[simp]
theorem rTensorHomToHomRTensor_dual (c : ModuleConnection d M) (f : Module.Dual A M) (m : M) :
    rTensorHomToHomRTensor (.id A) M A Ω (c.dual f) m = 1 ⊗ₜ d (f m) - f.rTensor Ω (c m) := by
  rw [dual_def, rTensorHomToHomRTensor_hom, Derivation.moduleConnection_apply]

/-- A linear functional is a horizontal section of the dual connection exactly when it is a
horizontal map to `A` with the connection `d`. -/
@[simp]
theorem dual_eq_zero_iff (c : ModuleConnection d M) (f : Module.Dual A M) :
    c.dual f = 0 ↔ c.IsHorizontal d.moduleConnection f :=
  hom_eq_zero_iff c d.moduleConnection f

/-- **The universal property of the dual connection**: it is the unique connection on
`Module.Dual A M` for which the pairing `Module.Dual A M ⊗ M → A` is horizontal. -/
theorem eq_dual_iff_isHorizontal_contractLeft (c : ModuleConnection d M)
    (c'' : ModuleConnection d (Module.Dual A M)) :
    c'' = c.dual ↔ (c''.tensor c).IsHorizontal d.moduleConnection (contractLeft A M) := by
  have h : contractLeft A M = TensorProduct.lift LinearMap.id := by
    ext; simp
  rw [h, dual_def]
  exact eq_hom_iff_isHorizontal_lift_id c d.moduleConnection c''

/-- The pairing `Module.Dual A M ⊗ M → A` is horizontal for the tensor product of the dual
connection with `∇` and for the connection `d` on `A`. -/
theorem isHorizontal_contractLeft (c : ModuleConnection d M) :
    (c.dual.tensor c).IsHorizontal d.moduleConnection (contractLeft A M) :=
  (eq_dual_iff_isHorizontal_contractLeft c c.dual).1 rfl

/-- The transpose `f^* : M₂^* → M₁^*` of a horizontal map `f : M₁ → M₂` is horizontal for the
dual connections. -/
theorem IsHorizontal.dualMap {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module A M₁]
    [Module.Projective A M₁] [Module.Finite A M₁] [AddCommMonoid M₂] [Module A M₂]
    [Module.Projective A M₂] [Module.Finite A M₂] {c₁ : ModuleConnection d M₁}
    {c₂ : ModuleConnection d M₂} {f : M₁ →ₗ[A] M₂} (hf : c₁.IsHorizontal c₂ f) :
    c₂.dual.IsHorizontal c₁.dual f.dualMap := by
  rw [dual_def, dual_def, LinearMap.dualMap_eq_lcomp]
  exact hf.hom_lcomp d.moduleConnection

end Dual

/-! ### Curvature -/

section Curvature

variable {R A Ω : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω] [IsScalarTower R A Ω] {d : Derivation R A Ω}
  {M N : Type*} [AddCommGroup M] [Module A M] [Module.Projective A M] [Module.Finite A M]
  [Module R M] [IsScalarTower R A M] [AddCommGroup N] [Module A N] [Module R N]
  [IsScalarTower R A N] {D : ExteriorAlgebra A Ω →ₗ[R] ExteriorAlgebra A Ω}

/-- **The curvature of the Hom connection**: `K(φ) = K' ∘ φ - (φ ⊗ 1) ∘ K`, evaluated at `m`. -/
@[simp]
theorem rTensorHomToHomRTensor_curvature_hom (c : ModuleConnection d M)
    (c' : ModuleConnection d N) (hD : d.IsExtDeriv D) (φ : M →ₗ[A] N) (m : M) :
    rTensorHomToHomRTensor (.id A) M N (ExteriorAlgebra A Ω) ((c.hom c').curvature hD φ) m =
      c'.curvature hD (φ m) - φ.rTensor (ExteriorAlgebra A Ω) (c.curvature hD m) := by
  -- Evaluation is horizontal, so it commutes with the curvatures.
  have h := (isHorizontal_lift_id c c').rTensor_curvature hD (φ ⊗ₜ m)
  rwa [curvature_tensor_tmul, map_add, rTensor_lift_id_rTensor_mk_flip,
    rTensor_lift_id_rTensor_mk, lift.tmul, LinearMap.id_apply, ← eq_sub_iff_add_eq] at h

/-- The Hom connection of integrable connections is integrable. -/
theorem IsIntegrable.hom {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {hD : d.IsExtDeriv D} (hc : c.IsIntegrable hD) (hc' : c'.IsIntegrable hD) :
    (c.hom c').IsIntegrable hD := by
  rw [isIntegrable_iff] at hc hc' ⊢
  intro φ
  refine (rTensorHomEquivHomRTensor A M N (ExteriorAlgebra A Ω)).injective
    (LinearMap.ext fun m ↦ ?_)
  simp [hc, hc']

/-- **The curvature of the dual connection**: `K(f) = -(f ⊗ 1) ∘ K`, evaluated at `m`. -/
@[simp]
theorem rTensorHomToHomRTensor_curvature_dual (c : ModuleConnection d M) (hD : d.IsExtDeriv D)
    (f : Module.Dual A M) (m : M) :
    rTensorHomToHomRTensor (.id A) M A (ExteriorAlgebra A Ω) (c.dual.curvature hD f) m =
      -f.rTensor (ExteriorAlgebra A Ω) (c.curvature hD m) := by
  rw [dual_def, rTensorHomToHomRTensor_curvature_hom,
    (isIntegrable_iff _ hD).1 (isIntegrable_moduleConnection hD), zero_sub]

/-- The dual of an integrable connection is integrable. -/
theorem IsIntegrable.dual {c : ModuleConnection d M} {hD : d.IsExtDeriv D}
    (hc : c.IsIntegrable hD) : c.dual.IsIntegrable hD :=
  hc.hom (isIntegrable_moduleConnection hD)

end Curvature

end TauCeti.ModuleConnection
