/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Ideal.KrullIntersection

/-!
# Linear maps modulo powers of maximal ideals

Let `M` be a finitely generated module over a commutative Noetherian ring `R`. The submodules
`𝔪 ^ n • M`, for all maximal ideals `𝔪` and all `n > 0`, have zero intersection
(`Ideal.iInf_isMaximal_pow_smul_eq_bot`). So inclusions of submodules of `M`, and the vanishing of
linear maps to `M`, can be tested over the Artinian local rings `R ⧸ 𝔪 ^ n`.

## Main results

* `Submodule.le_iff_forall_isMaximal_le_sup_pow_smul_top`: `N ≤ P` exactly when
  `N ≤ P + 𝔪 ^ n • M` for all `𝔪` and all `n > 0`.
* `LinearMap.eq_zero_iff_forall_isMaximal_baseChange_quotient_pow`: a linear map to `M` is zero
  exactly when its base changes to all `R ⧸ 𝔪 ^ n` with `n > 0` are.
-/

public section

open scoped TensorProduct

variable {R M : Type*} [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
  [Module.Finite R M]

/-- Over a Noetherian ring, an inclusion of submodules of a finitely generated module `M` can be
tested modulo `𝔪 ^ n • M`, for all maximal ideals `𝔪` and all `n > 0`. -/
theorem Submodule.le_iff_forall_isMaximal_le_sup_pow_smul_top {N P : Submodule R M} :
    N ≤ P ↔ ∀ (m : Ideal R), m.IsMaximal → ∀ n : ℕ, 0 < n → N ≤ P ⊔ m ^ n • ⊤ := by
  refine ⟨fun h m _ n _ ↦ h.trans le_sup_left, fun h x hx ↦ ?_⟩
  -- The class of `x` in `M ⧸ P` lies in every `𝔪 ^ n • (M ⧸ P)`.
  rw [← Quotient.mk_eq_zero, ← mem_bot R, ← Ideal.iInf_isMaximal_pow_smul_eq_bot]
  simp only [mem_iInf]
  intro m hm n hn
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.1 (h m hm n hn hx)
  rw [Quotient.mk_add, (Quotient.mk_eq_zero P).2 hy, zero_add, ← P.mkQ_apply]
  exact smul_top_le_comap_smul_top (m ^ n) P.mkQ hz

/-- Over a Noetherian ring, a linear map to a finitely generated module is zero exactly when its
base changes to the quotients `R ⧸ 𝔪 ^ n`, for all maximal ideals `𝔪` and all `n > 0`, are zero. -/
theorem LinearMap.eq_zero_iff_forall_isMaximal_baseChange_quotient_pow {L : Type*}
    [AddCommGroup L] [Module R L] {f : L →ₗ[R] M} :
    f = 0 ↔ ∀ (m : Ideal R), m.IsMaximal → ∀ n : ℕ, 0 < n → f.baseChange (R ⧸ m ^ n) = 0 := by
  refine ⟨fun h m _ n _ ↦ by rw [h, baseChange_zero], fun h ↦ LinearMap.ext fun x ↦ ?_⟩
  rw [LinearMap.zero_apply, ← Submodule.mem_bot R, ← Ideal.iInf_isMaximal_pow_smul_eq_bot]
  simp only [Submodule.mem_iInf]
  intro m hm n hn
  -- `1 ⊗ f x` vanishes in `(R ⧸ 𝔪 ^ n) ⊗ M`, which is `M ⧸ 𝔪 ^ n • M`.
  have hx := congrArg (TensorProduct.quotTensorEquivQuotSMul M (m ^ n))
    (LinearMap.congr_fun (h m hm n hn) (1 ⊗ₜ x))
  simpa using hx
