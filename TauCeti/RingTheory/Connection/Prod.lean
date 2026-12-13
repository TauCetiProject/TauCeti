/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import TauCeti.RingTheory.Connection.Flat

/-!
# Direct sums of module connections

Connections `∇` on `M` and `∇'` on `N`, relative to the same derivation `d : A → Ω`, induce the
connection `TauCeti.ModuleConnection.prod` on `M × N`, which differentiates each component
separately: `(∇ ⊕ ∇')(m, n) = (ι₁ ⊗ 1)(∇ m) + (ι₂ ⊗ 1)(∇' n)`. It is the unique connection for
which both inclusions are horizontal (`TauCeti.ModuleConnection.eq_prod_iff`), and with it
`M × N` is the biproduct for horizontal maps: a linear map into `M × N` is horizontal exactly
when both of its components are, and a linear map out of `M × N` exactly when both of its
restrictions are.

Contracting the direct sum against a functional, and in particular evaluating it on a
derivation, acts diagonally, `(∇ ⊕ ∇')_D = ∇_D × ∇'_D`. Hence the direct sum of flat
connections is flat.
-/

public section

open TensorProduct LinearMap

namespace TauCeti.ModuleConnection

section Semiring

variable {R A Ω L M N P : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] {d : Derivation R A Ω}
  [AddCommMonoid L] [Module A L] [AddCommMonoid M] [Module A M]
  [AddCommMonoid N] [Module A N] [AddCommMonoid P] [Module A P]

/-- The rank-two tensor `(m, n) ⊗ ω` splits along the two summands. -/
private theorem prod_tmul_eq (x : M × N) (ω : Ω) :
    x ⊗ₜ[A] ω = (inl A M N).rTensor Ω (x.1 ⊗ₜ ω) + (inr A M N).rTensor Ω (x.2 ⊗ₜ ω) := by
  rw [rTensor_tmul, rTensor_tmul, ← add_tmul, inl_apply, inr_apply, Prod.mk_add_mk, add_zero,
    zero_add]

/-- The direct sum of two connections, differentiating each component separately. -/
def prod (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    ModuleConnection d (M × N) where
  toAddMonoidHom :=
    ((inl A M N).rTensor Ω).toAddMonoidHom.comp (c.toAddMonoidHom.comp (AddMonoidHom.fst M N)) +
      ((inr A M N).rTensor Ω).toAddMonoidHom.comp (c'.toAddMonoidHom.comp (AddMonoidHom.snd M N))
  leibniz' a x := by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_fst,
      AddMonoidHom.coe_snd, Prod.smul_fst, Prod.smul_snd, toAddMonoidHom_apply, leibniz,
      LinearMap.toAddMonoidHom_coe, map_add, map_smul, prod_tmul_eq x (d a), smul_add]
    abel

/-- The direct sum connection applies `∇` to the first component and `∇'` to the second,
including the one-forms into `M × N` along the two inclusions. -/
@[simp]
theorem prod_apply (c : ModuleConnection d M) (c' : ModuleConnection d N) (x : M × N) :
    c.prod c' x = (inl A M N).rTensor Ω (c x.1) + (inr A M N).rTensor Ω (c' x.2) :=
  (rfl)

variable {c : ModuleConnection d M} {c' : ModuleConnection d N}

/-- The inclusion of the first summand is horizontal. -/
theorem isHorizontal_inl (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    c.IsHorizontal (c.prod c') (inl A M N) :=
  (isHorizontal_iff ..).2 fun m ↦ by simp

/-- The inclusion of the second summand is horizontal. -/
theorem isHorizontal_inr (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    c'.IsHorizontal (c.prod c') (inr A M N) :=
  (isHorizontal_iff ..).2 fun n ↦ by simp

/-- The projection onto the first summand is horizontal. -/
theorem isHorizontal_fst (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    (c.prod c').IsHorizontal c (fst A M N) := by
  refine (isHorizontal_iff ..).2 fun x ↦ ?_
  rw [prod_apply, map_add, ← rTensor_comp_apply, ← rTensor_comp_apply, fst_comp_inl,
    fst_comp_inr, rTensor_id_apply, LinearMap.rTensor_zero, LinearMap.zero_apply, add_zero,
    fst_apply]

/-- The projection onto the second summand is horizontal. -/
theorem isHorizontal_snd (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    (c.prod c').IsHorizontal c' (snd A M N) := by
  refine (isHorizontal_iff ..).2 fun x ↦ ?_
  rw [prod_apply, map_add, ← rTensor_comp_apply, ← rTensor_comp_apply, snd_comp_inl,
    snd_comp_inr, rTensor_id_apply, LinearMap.rTensor_zero, LinearMap.zero_apply, zero_add,
    snd_apply]

/-- The direct sum is the unique connection on `M × N` for which both inclusions are
horizontal. -/
theorem eq_prod_iff (c'' : ModuleConnection d (M × N)) :
    c'' = c.prod c' ↔ c.IsHorizontal c'' (inl A M N) ∧ c'.IsHorizontal c'' (inr A M N) := by
  refine ⟨fun h ↦ h ▸ ⟨isHorizontal_inl c c', isHorizontal_inr c c'⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  ext x
  rw [← Prod.fst_add_snd x, map_add, ← inl_apply (R := A) (M₂ := N),
    ← inr_apply (R := A) (M := M), (isHorizontal_iff ..).1 h₁,
    (isHorizontal_iff ..).1 h₂, prod_apply]
  simp

/-- A linear map into a direct sum is horizontal exactly when both of its components are. -/
theorem isHorizontal_prod_iff {c₀ : ModuleConnection d L} {f : L →ₗ[A] M} {g : L →ₗ[A] N} :
    c₀.IsHorizontal (c.prod c') (f.prod g) ↔ c₀.IsHorizontal c f ∧ c₀.IsHorizontal c' g := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hf, hg⟩ ↦ (isHorizontal_iff ..).2 fun l ↦ ?_⟩
  · simpa only [LinearMap.fst_comp_prod] using (isHorizontal_fst c c').comp h
  · simpa only [LinearMap.snd_comp_prod] using (isHorizontal_snd c c').comp h
  · have hfg : inl A M N ∘ₗ f + inr A M N ∘ₗ g = f.prod g := LinearMap.ext fun l ↦ by simp
    rw [prod_apply, LinearMap.prod_apply, Function.prod_apply, (isHorizontal_iff ..).1 hf,
      (isHorizontal_iff ..).1 hg, ← rTensor_comp_apply, ← rTensor_comp_apply,
      ← LinearMap.add_apply, ← rTensor_add, hfg]

/-- A linear map out of a direct sum is horizontal exactly when its restrictions to both summands
are. -/
theorem isHorizontal_coprod_iff {c₀ : ModuleConnection d P} {f : M →ₗ[A] P} {g : N →ₗ[A] P} :
    (c.prod c').IsHorizontal c₀ (f.coprod g) ↔ c.IsHorizontal c₀ f ∧ c'.IsHorizontal c₀ g := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hf, hg⟩ ↦ (isHorizontal_iff ..).2 fun x ↦ ?_⟩
  · simpa only [LinearMap.coprod_inl] using h.comp (isHorizontal_inl c c')
  · simpa only [LinearMap.coprod_inr] using h.comp (isHorizontal_inr c c')
  · rw [coprod_apply, map_add, (isHorizontal_iff ..).1 hf, (isHorizontal_iff ..).1 hg,
      prod_apply, map_add, ← rTensor_comp_apply, ← rTensor_comp_apply, coprod_inl, coprod_inr]

variable [Module R M] [IsScalarTower R A M] [Module R N] [IsScalarTower R A N]

/-- Contracting the direct sum against a functional acts diagonally. -/
@[simp]
theorem contract_prod (c : ModuleConnection d M) (c' : ModuleConnection d N) (φ : Ω →ₗ[A] A) :
    (c.prod c').contract φ = (c.contract φ).prodMap (c'.contract φ) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [prodMap_apply, ← Prod.fst_add_snd x, map_add, ← inl_apply (R := A) (M₂ := N),
    ← inr_apply (R := A) (M := M), (isHorizontal_inl c c').contract,
    (isHorizontal_inr c c').contract]
  simp

end Semiring

section Kaehler

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- The covariant derivative of the direct sum along a derivation acts diagonally,
`(∇ ⊕ ∇')_D = ∇_D × ∇'_D`. -/
@[simp]
theorem evalDerivation_prod (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (D : Derivation R A A) :
    (c.prod c').evalDerivation D = (c.evalDerivation D).prodMap (c'.evalDerivation D) := by
  simp only [evalDerivation_eq_contract, contract_prod]

end Kaehler

section Flat

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  {c : ModuleConnection (KaehlerDifferential.D R A) M}
  {c' : ModuleConnection (KaehlerDifferential.D R A) N}

/-- The direct sum of two flat connections is flat. -/
theorem IsFlat.prod (hc : c.IsFlat) (hc' : c'.IsFlat) : (c.prod c').IsFlat :=
  isFlat_iff.2 fun D E ↦ LinearMap.ext fun x ↦ by
    simp [Ring.lie_def, hc.evalDerivation_lie D E, hc'.evalDerivation_lie D E]

end Flat

end TauCeti.ModuleConnection
