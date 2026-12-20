/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Flat
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Direct sums (`Prod`) of module connections

Given connections `c₁ : ModuleConnection d M` and `c₂ : ModuleConnection d N` over a derivation
`d : Derivation R A Ω`, this file constructs the direct-sum connection
`c₁.prod c₂ : ModuleConnection d (M × N)` via `TensorProduct.prodLeft A M N Ω`.

## Main definitions

* `TauCeti.ModuleConnection.prod`: direct-sum connection on `M × N`.

## Main results

* `TauCeti.ModuleConnection.prodLeft_prod`: characterizes `c₁.prod c₂` under `prodLeft A M N Ω`.
* `TauCeti.ModuleConnection.isHorizontal_fst`, `TauCeti.ModuleConnection.isHorizontal_snd`:
  the projections of `M × N` are horizontal.
* `TauCeti.ModuleConnection.contract_prod_apply`,
  `TauCeti.ModuleConnection.evalDerivation_prod_apply`: contraction and covariant derivative act
  componentwise.
* `TauCeti.ModuleConnection.IsFlat.prod`: the product of flat connections is flat.
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

section ProdDef

variable {R A Ω M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω]
  [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]

/-- The **direct-sum connection** `c₁.prod c₂` on `M × N`, characterized by
`prodLeft A M N Ω (c₁.prod c₂ (m, n)) = (c₁ m, c₂ n)`. -/
noncomputable def prod {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) : ModuleConnection d (M × N) where
  toAddMonoidHom :=
    (TensorProduct.prodLeft A A M N Ω).symm.toLinearMap.toAddMonoidHom.comp
      (c₁.toAddMonoidHom.prodMap c₂.toAddMonoidHom)
  leibniz' a p := by
    rcases p with ⟨m, n⟩
    apply (TensorProduct.prodLeft A A M N Ω).injective
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, map_add, map_smul, Prod.smul_mk]
    ext
    · simp [c₁.leibniz, TensorProduct.prodLeft_tmul]
    · simp [c₂.leibniz, TensorProduct.prodLeft_tmul]

/-- Characterization of `c₁.prod c₂` under `TensorProduct.prodLeft A A M N Ω`. -/
@[simp]
theorem prodLeft_prod {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) (p : M × N) :
    TensorProduct.prodLeft A A M N Ω (c₁.prod c₂ p) = (c₁ p.1, c₂ p.2) := by
  have hdef : c₁.prod c₂ p = (TensorProduct.prodLeft A A M N Ω).symm (c₁ p.1, c₂ p.2) := rfl
  rw [hdef, LinearEquiv.apply_symm_apply]

/-- The first projection `LinearMap.fst A M N` is horizontal for `c₁.prod c₂`. -/
theorem isHorizontal_fst {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) :
    (c₁.prod c₂).IsHorizontal c₁ (LinearMap.fst A M N) := by
  have hfst : ∀ t : (M × N) ⊗[A] Ω,
      (LinearMap.fst A M N).rTensor Ω t = (TensorProduct.prodLeft A A M N Ω t).1 := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul q ω => rcases q with ⟨m, n⟩; simp [TensorProduct.prodLeft_tmul]
    | add u v ihu ihv => simp [ihu, ihv]
  rw [isHorizontal_iff]
  intro p
  rw [hfst, prodLeft_prod]
  rfl

/-- The second projection `LinearMap.snd A M N` is horizontal for `c₁.prod c₂`. -/
theorem isHorizontal_snd {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) :
    (c₁.prod c₂).IsHorizontal c₂ (LinearMap.snd A M N) := by
  have hsnd : ∀ t : (M × N) ⊗[A] Ω,
      (LinearMap.snd A M N).rTensor Ω t = (TensorProduct.prodLeft A A M N Ω t).2 := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | tmul q ω => rcases q with ⟨m, n⟩; simp [TensorProduct.prodLeft_tmul]
    | add u v ihu ihv => simp [ihu, ihv]
  rw [isHorizontal_iff]
  intro p
  rw [hsnd, prodLeft_prod]
  rfl

/-- Contraction of `c₁.prod c₂` acts componentwise. -/
@[simp]
theorem contract_prod_apply [Module R M] [IsScalarTower R A M] [Module R N] [IsScalarTower R A N]
    {d : Derivation R A Ω} (c₁ : ModuleConnection d M) (c₂ : ModuleConnection d N)
    (φ : Ω →ₗ[A] A) (p : M × N) :
    (c₁.prod c₂).contract φ p = (c₁.contract φ p.1, c₂.contract φ p.2) := by
  ext
  · exact ((isHorizontal_fst c₁ c₂).contract φ p).symm
  · exact ((isHorizontal_snd c₁ c₂).contract φ p).symm

end ProdDef

section ProdEval

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Covariant derivative of `c₁.prod c₂` acts componentwise. -/
@[simp]
theorem evalDerivation_prod_apply (c₁ : ModuleConnection (KaehlerDifferential.D R A) M)
    (c₂ : ModuleConnection (KaehlerDifferential.D R A) N) (D : Derivation R A A) (p : M × N) :
    (c₁.prod c₂).evalDerivation D p = (c₁.evalDerivation D p.1, c₂.evalDerivation D p.2) := by
  simp [evalDerivation_eq_contract]

/-- The direct sum of two flat connections is flat. -/
theorem IsFlat.prod {M N : Type*} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
    {c₁ : ModuleConnection (KaehlerDifferential.D R A) M}
    {c₂ : ModuleConnection (KaehlerDifferential.D R A) N}
    (h₁ : c₁.IsFlat) (h₂ : c₂.IsFlat) : (c₁.prod c₂).IsFlat := by
  rw [isFlat_iff]
  intro D E
  refine LinearMap.ext fun p ↦ Prod.ext ?_ ?_
  · have hm := LinearMap.congr_fun (h₁.evalDerivation_lie D E) p.1
    simpa [Ring.lie_def, mul_apply_eq_comp] using hm
  · have hn := LinearMap.congr_fun (h₂.evalDerivation_lie D E) p.2
    simpa [Ring.lie_def, mul_apply_eq_comp] using hn

end ProdEval

end TauCeti.ModuleConnection
