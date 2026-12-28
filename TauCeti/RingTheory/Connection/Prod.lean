/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import TauCeti.RingTheory.Connection.Flat
import TauCeti.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.TensorProduct.Prod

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
derivation, acts diagonally, `(∇ ⊕ ∇')_D = ∇_D × ∇'_D`. Hence the direct sum is flat exactly
when both summands are.
-/

public section

open TensorProduct LinearMap

namespace TauCeti.ModuleConnection

section Semiring

variable {R A Ω L M N P : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] {d : Derivation R A Ω}
  [AddCommMonoid L] [Module A L] [AddCommMonoid M] [Module A M]
  [AddCommMonoid N] [Module A N] [AddCommMonoid P] [Module A P]

/-- The direct sum of two connections, differentiating each component separately. -/
def prod (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    ModuleConnection d (M × N) where
  toAddMonoidHom :=
    ((inl A M N).rTensor Ω).toAddMonoidHom.comp (c.toAddMonoidHom.comp (AddMonoidHom.fst M N)) +
      ((inr A M N).rTensor Ω).toAddMonoidHom.comp (c'.toAddMonoidHom.comp (AddMonoidHom.snd M N))
  leibniz' a x := by
    simp only [add_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_fst,
      AddMonoidHom.coe_snd, Prod.smul_fst, Prod.smul_snd, toAddMonoidHom_apply, leibniz,
      LinearMap.toAddMonoidHom_coe, map_add, map_smul, smul_add]
    rw [← TensorProduct.rTensor_inl_fst_add_inr_snd (x ⊗ₜ[A] d a)]
    simp only [rTensor_tmul, fst_apply, snd_apply]
    abel

/-- The direct sum connection applies `∇` to the first component and `∇'` to the second,
including the one-forms into `M × N` along the two inclusions. -/
@[simp]
theorem prod_apply (c : ModuleConnection d M) (c' : ModuleConnection d N) (x : M × N) :
    c.prod c' x = (inl A M N).rTensor Ω (c x.1) + (inr A M N).rTensor Ω (c' x.2) :=
  (rfl)

/-- The direct sum connection vanishes on `x` exactly when both summands vanish on the components
of `x`. -/
@[simp↓]
theorem prod_eq_zero_iff (c : ModuleConnection d M) (c' : ModuleConnection d N) {x : M × N} :
    c.prod c' x = 0 ↔ c x.1 = 0 ∧ c' x.2 = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by simp [h₁, h₂]⟩
  · simpa [← rTensor_comp_apply] using congrArg ((fst A M N).rTensor Ω) h
  · simpa [← rTensor_comp_apply] using congrArg ((snd A M N).rTensor Ω) h

/-- A direct sum of connections determines its summands. -/
@[simp]
theorem prod_inj {c₁ c₂ : ModuleConnection d M} {c₁' c₂' : ModuleConnection d N} :
    c₁.prod c₁' = c₂.prod c₂' ↔ c₁ = c₂ ∧ c₁' = c₂' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩
  · ext m
    simpa [← rTensor_comp_apply] using congr((fst A M N).rTensor Ω ($h (m, 0)))
  · ext n
    simpa [← rTensor_comp_apply] using congr((snd A M N).rTensor Ω ($h (0, n)))

variable {c : ModuleConnection d M} {c' : ModuleConnection d N}

/-- The inclusion of the first summand is horizontal. -/
@[simp]
theorem isHorizontal_inl (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    c.IsHorizontal (c.prod c') (inl A M N) :=
  (isHorizontal_iff ..).2 fun m ↦ by simp

/-- The inclusion of the second summand is horizontal. -/
@[simp]
theorem isHorizontal_inr (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    c'.IsHorizontal (c.prod c') (inr A M N) :=
  (isHorizontal_iff ..).2 fun n ↦ by simp

/-- The projection onto the first summand is horizontal. -/
@[simp]
theorem isHorizontal_fst (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    (c.prod c').IsHorizontal c (fst A M N) :=
  (isHorizontal_iff ..).2 fun x ↦ by simp [← rTensor_comp_apply]

/-- The projection onto the second summand is horizontal. -/
@[simp]
theorem isHorizontal_snd (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    (c.prod c').IsHorizontal c' (snd A M N) :=
  (isHorizontal_iff ..).2 fun x ↦ by simp [← rTensor_comp_apply]

/-- The direct sum is the unique connection on `M × N` for which both inclusions are
horizontal. -/
theorem eq_prod_iff (c'' : ModuleConnection d (M × N)) :
    c'' = c.prod c' ↔ c.IsHorizontal c'' (inl A M N) ∧ c'.IsHorizontal c'' (inr A M N) := by
  refine ⟨fun h ↦ h ▸ ⟨isHorizontal_inl c c', isHorizontal_inr c c'⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  ext x
  rw [LinearMap.eq_inl_add_inr A x, map_add,
    (isHorizontal_iff ..).1 h₁, (isHorizontal_iff ..).1 h₂]
  simp

/-- A linear map into a direct sum is horizontal exactly when both of its components are. -/
@[simp]
theorem isHorizontal_prod_iff {c₀ : ModuleConnection d L} {f : L →ₗ[A] M} {g : L →ₗ[A] N} :
    c₀.IsHorizontal (c.prod c') (f.prod g) ↔ c₀.IsHorizontal c f ∧ c₀.IsHorizontal c' g := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hf, hg⟩ ↦ (isHorizontal_iff ..).2 fun l ↦ ?_⟩
  · simpa only [LinearMap.fst_comp_prod] using (isHorizontal_fst c c').comp h
  · simpa only [LinearMap.snd_comp_prod] using (isHorizontal_snd c c').comp h
  · have hfg : inl A M N ∘ₗ f + inr A M N ∘ₗ g = f.prod g := by ext <;> simp
    rw [← hfg, rTensor_add, LinearMap.add_apply]
    simp [← rTensor_comp_apply, (isHorizontal_iff ..).1 hf,
      (isHorizontal_iff ..).1 hg]

/-- The direct sum is the unique connection on `M × N` for which both projections are
horizontal. -/
theorem eq_prod_iff_isHorizontal_fst_snd (c'' : ModuleConnection d (M × N)) :
    c'' = c.prod c' ↔ c''.IsHorizontal c (fst A M N) ∧ c''.IsHorizontal c' (snd A M N) := by
  refine ⟨fun h ↦ h ▸ ⟨isHorizontal_fst c c', isHorizontal_snd c c'⟩, fun h ↦ ?_⟩
  ext x
  simpa using ((isHorizontal_iff ..).1 (isHorizontal_prod_iff.2 h) x).symm

/-- A linear map out of a direct sum is horizontal exactly when its restrictions to both summands
are. -/
@[simp]
theorem isHorizontal_coprod_iff {c₀ : ModuleConnection d P} {f : M →ₗ[A] P} {g : N →ₗ[A] P} :
    (c.prod c').IsHorizontal c₀ (f.coprod g) ↔ c.IsHorizontal c₀ f ∧ c'.IsHorizontal c₀ g := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hf, hg⟩ ↦ (isHorizontal_iff ..).2 fun x ↦ ?_⟩
  · simpa only [LinearMap.coprod_inl] using h.comp (isHorizontal_inl c c')
  · simpa only [LinearMap.coprod_inr] using h.comp (isHorizontal_inr c c')
  · simp [← rTensor_comp_apply, (isHorizontal_iff ..).1 hf,
      (isHorizontal_iff ..).1 hg]

section ProdMap

variable {M' N' : Type*} [AddCommMonoid M'] [Module A M'] [AddCommMonoid N'] [Module A N']
  {e : ModuleConnection d M'} {e' : ModuleConnection d N'} {f : M →ₗ[A] M'} {g : N →ₗ[A] N'}

/-- The product of two linear maps is horizontal for the direct sums exactly when both maps are
horizontal. -/
@[simp]
theorem isHorizontal_prodMap_iff :
    (c.prod c').IsHorizontal (e.prod e') (f.prodMap g) ↔
      c.IsHorizontal e f ∧ c'.IsHorizontal e' g := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hf, hg⟩ ↦ isHorizontal_prod_iff.2
    ⟨hf.comp (isHorizontal_fst c c'), hg.comp (isHorizontal_snd c c')⟩⟩
  · have hf : fst A M' N' ∘ₗ f.prodMap g ∘ₗ inl A M N = f := by ext; simp
    exact hf ▸ (isHorizontal_fst e e').comp (h.comp (isHorizontal_inl c c'))
  · have hg : snd A M' N' ∘ₗ f.prodMap g ∘ₗ inr A M N = g := by ext; simp
    exact hg ▸ (isHorizontal_snd e e').comp (h.comp (isHorizontal_inr c c'))

/-- The product of two horizontal maps is horizontal for the direct sums. -/
theorem IsHorizontal.prodMap (hf : c.IsHorizontal e f) (hg : c'.IsHorizontal e' g) :
    (c.prod c').IsHorizontal (e.prod e') (f.prodMap g) :=
  isHorizontal_prodMap_iff.2 ⟨hf, hg⟩

end ProdMap

variable [Module R M] [IsScalarTower R A M] [Module R N] [IsScalarTower R A N]

/-- Contracting the direct sum against a functional acts diagonally. -/
@[simp]
theorem contract_prod (c : ModuleConnection d M) (c' : ModuleConnection d N) (φ : Ω →ₗ[A] A) :
    (c.prod c').contract φ = (c.contract φ).prodMap (c'.contract φ) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.eq_inl_add_inr A x, map_add, (isHorizontal_inl c c').contract,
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

/-- The direct sum of two connections is flat exactly when both summands are. -/
@[simp]
theorem isFlat_prod_iff : (c.prod c').IsFlat ↔ c.IsFlat ∧ c'.IsFlat := by
  simp only [isFlat_iff, evalDerivation_prod, Ring.lie_def, prodMap_mul, ← prodMap_sub, prodMap_inj,
    forall_and]

/-- The direct sum of two flat connections is flat. -/
theorem IsFlat.prod (hc : c.IsFlat) (hc' : c'.IsFlat) : (c.prod c').IsFlat :=
  isFlat_prod_iff.2 ⟨hc, hc'⟩

end Flat

end TauCeti.ModuleConnection
