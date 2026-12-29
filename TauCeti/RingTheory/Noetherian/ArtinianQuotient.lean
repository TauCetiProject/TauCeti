/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Defs
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Ideal.KrullIntersection

/-!
# Linear maps modulo powers of maximal ideals

Let `M` be a finitely generated module over a commutative Noetherian ring `R`. A submodule of `M`
that lies in `𝔪 ^ n • M` for all maximal ideals `𝔪` and all `n > 0` is zero
(`Submodule.le_iff_forall_isMaximal_le_sup_pow_smul_top`). So the vanishing of a linear map to `M`
can be tested over the Artinian local rings `R ⧸ 𝔪 ^ n`.

## Main results

* `LinearMap.eq_zero_iff_forall_isMaximal_baseChange_quotient_pow`: a linear map to `M` is zero
  exactly when its base changes to all `R ⧸ 𝔪 ^ n` with `n > 0` are.
-/

public section

/-- Over a Noetherian ring, a linear map to a finitely generated module is zero exactly when its
base changes to the quotients `R ⧸ 𝔪 ^ n`, for all maximal ideals `𝔪` and all `n > 0`, are zero. -/
theorem LinearMap.eq_zero_iff_forall_isMaximal_baseChange_quotient_pow {R L M : Type*} [CommRing R]
    [IsNoetherianRing R] [AddCommMonoid L] [Module R L] [AddCommGroup M] [Module R M]
    [Module.Finite R M] {f : L →ₗ[R] M} :
    f = 0 ↔ ∀ (m : Ideal R), m.IsMaximal → ∀ n : ℕ, 0 < n → f.baseChange (R ⧸ m ^ n) = 0 := by
  simpa only [range_le_bot_iff, bot_sup_eq, baseChange_quotient_eq_zero_iff] using
    Submodule.le_iff_forall_isMaximal_le_sup_pow_smul_top (N := range f) (P := ⊥)
