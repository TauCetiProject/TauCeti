/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Prod
public import TauCeti.RingTheory.Connection.Flat

/-!
# Direct sums (`Prod`) of module connections

Given connections `c₁ : ModuleConnection d M` and `c₂ : ModuleConnection d N` over a derivation
`d : Derivation R A Ω`, this file constructs the direct-sum connection
`c₁.prod c₂ : ModuleConnection d (M × N)` via `TensorProduct.prodLeft A A M N Ω`.

## Main definitions

* `TauCeti.ModuleConnection.prod`: direct-sum connection on `M × N`.

## Main results

* `TauCeti.ModuleConnection.prodLeft_prod`: characterizes `c₁.prod c₂` under
  `TensorProduct.prodLeft A A M N Ω`.
* `TauCeti.ModuleConnection.isHorizontal_fst`, `TauCeti.ModuleConnection.isHorizontal_snd`:
  the projections of `M × N` are horizontal.
* `TauCeti.ModuleConnection.isHorizontal_inl`, `TauCeti.ModuleConnection.isHorizontal_inr`:
  the direct-sum inclusions into `M × N` are horizontal.
* `TauCeti.ModuleConnection.isHorizontal_prod_iff`, `TauCeti.ModuleConnection.IsHorizontal.prod`:
  universal property for horizontal maps into `c₁.prod c₂`.
* `TauCeti.ModuleConnection.isHorizontal_coprod_iff`,
  `TauCeti.ModuleConnection.IsHorizontal.coprod`: universal property for horizontal maps out of
  `c₁.prod c₂`.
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
`TensorProduct.prodLeft A A M N Ω (c₁.prod c₂ (m, n)) = (c₁ m, c₂ n)`. -/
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
  rw [isHorizontal_iff]
  intro p
  rw [← TensorProduct.fst_prodLeft, prodLeft_prod]
  rfl

/-- The second projection `LinearMap.snd A M N` is horizontal for `c₁.prod c₂`. -/
theorem isHorizontal_snd {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) :
    (c₁.prod c₂).IsHorizontal c₂ (LinearMap.snd A M N) := by
  rw [isHorizontal_iff]
  intro p
  rw [← TensorProduct.snd_prodLeft, prodLeft_prod]
  rfl

/-- A map `h : P →ₗ[A] M × N` is horizontal into `c₁.prod c₂` if and only if both projected maps
`(LinearMap.fst A M N).comp h` and `(LinearMap.snd A M N).comp h` are horizontal. -/
theorem isHorizontal_prod_iff {P : Type*} [AddCommMonoid P] [Module A P] {d : Derivation R A Ω}
    (c : ModuleConnection d P) (c₁ : ModuleConnection d M) (c₂ : ModuleConnection d N)
    (h : P →ₗ[A] M × N) :
    c.IsHorizontal (c₁.prod c₂) h ↔
      c.IsHorizontal c₁ ((LinearMap.fst A M N).comp h) ∧
        c.IsHorizontal c₂ ((LinearMap.snd A M N).comp h) := by
  simp only [isHorizontal_iff, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearMap.rTensor_comp_apply]
  refine ⟨fun hh ↦ ⟨fun p ↦ ?_, fun p ↦ ?_⟩, fun ⟨h₁, h₂⟩ p ↦ ?_⟩
  · rw [← hh p, ← TensorProduct.fst_prodLeft, prodLeft_prod]
  · rw [← hh p, ← TensorProduct.snd_prodLeft, prodLeft_prod]
  · apply (TensorProduct.prodLeft A A M N Ω).injective
    ext
    · rw [prodLeft_prod, TensorProduct.fst_prodLeft, h₁ p]
    · rw [prodLeft_prod, TensorProduct.snd_prodLeft, h₂ p]

/-- Pairing two horizontal maps `f : P →ₗ[A] M` and `g : P →ₗ[A] N` yields a horizontal map
`f.prod g : P →ₗ[A] M × N` into `c₁.prod c₂`. -/
theorem IsHorizontal.prod {P : Type*} [AddCommMonoid P] [Module A P] {d : Derivation R A Ω}
    {c : ModuleConnection d P} {c₁ : ModuleConnection d M} {c₂ : ModuleConnection d N}
    {f : P →ₗ[A] M} {g : P →ₗ[A] N}
    (hf : c.IsHorizontal c₁ f) (hg : c.IsHorizontal c₂ g) :
    c.IsHorizontal (c₁.prod c₂) (f.prod g) :=
  (isHorizontal_prod_iff c c₁ c₂ (f.prod g)).2 ⟨by simpa using hf, by simpa using hg⟩

/-- The first inclusion `LinearMap.inl A M N` is horizontal into `c₁.prod c₂`. -/
theorem isHorizontal_inl {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) :
    c₁.IsHorizontal (c₁.prod c₂) (LinearMap.inl A M N) :=
  (isHorizontal_prod_iff c₁ c₁ c₂ (LinearMap.inl A M N)).2
    ⟨by simp, by
      rw [isHorizontal_iff]
      intro m
      simp⟩

/-- The second inclusion `LinearMap.inr A M N` is horizontal into `c₁.prod c₂`. -/
theorem isHorizontal_inr {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) :
    c₂.IsHorizontal (c₁.prod c₂) (LinearMap.inr A M N) :=
  (isHorizontal_prod_iff c₂ c₁ c₂ (LinearMap.inr A M N)).2
    ⟨by
      rw [isHorizontal_iff]
      intro n
      simp, by simp⟩

/-- A map `h : M × N →ₗ[A] P` is horizontal out of `c₁.prod c₂` if and only if its restrictions
along `LinearMap.inl A M N` and `LinearMap.inr A M N` are horizontal. -/
theorem isHorizontal_coprod_iff {P : Type*} [AddCommMonoid P] [Module A P] {d : Derivation R A Ω}
    (c₁ : ModuleConnection d M) (c₂ : ModuleConnection d N) (c : ModuleConnection d P)
    (h : M × N →ₗ[A] P) :
    (c₁.prod c₂).IsHorizontal c h ↔
      c₁.IsHorizontal c (h.comp (LinearMap.inl A M N)) ∧
        c₂.IsHorizontal c (h.comp (LinearMap.inr A M N)) := by
  refine ⟨fun hh ↦ ⟨hh.comp (isHorizontal_inl c₁ c₂), hh.comp (isHorizontal_inr c₁ c₂)⟩,
    fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [isHorizontal_iff] at h₁ h₂ ⊢
  rintro ⟨m, n⟩
  have hsplit : (m, n) = LinearMap.inl A M N m + LinearMap.inr A M N n := by simp
  rw [hsplit, map_add, map_add, map_add, map_add]
  have hm := h₁ m
  have hn := h₂ n
  simp only [LinearMap.comp_apply, LinearMap.rTensor_comp_apply] at hm hn
  have hlin : (c₁.prod c₂) (LinearMap.inl A M N m) = (LinearMap.inl A M N).rTensor Ω (c₁ m) :=
    (isHorizontal_iff _ _ _).mp (isHorizontal_inl c₁ c₂) m
  have hrin : (c₁.prod c₂) (LinearMap.inr A M N n) = (LinearMap.inr A M N).rTensor Ω (c₂ n) :=
    (isHorizontal_iff _ _ _).mp (isHorizontal_inr c₁ c₂) n
  rw [hm, hn, hlin, hrin]

/-- Pairing two horizontal maps `f : M →ₗ[A] P` and `g : N →ₗ[A] P` yields a horizontal map
`f.coprod g : M × N →ₗ[A] P` out of `c₁.prod c₂`. -/
theorem IsHorizontal.coprod {P : Type*} [AddCommMonoid P] [Module A P] {d : Derivation R A Ω}
    {c₁ : ModuleConnection d M} {c₂ : ModuleConnection d N} {c : ModuleConnection d P}
    {f : M →ₗ[A] P} {g : N →ₗ[A] P}
    (hf : c₁.IsHorizontal c f) (hg : c₂.IsHorizontal c g) :
    (c₁.prod c₂).IsHorizontal c (f.coprod g) :=
  (isHorizontal_coprod_iff c₁ c₂ c (f.coprod g)).2 ⟨by simpa using hf, by simpa using hg⟩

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
