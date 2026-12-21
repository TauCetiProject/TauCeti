/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UpperTriangular.Quotient
public import TauCeti.RingTheory.Flat.Balanced.Closure

/-!
# A simple module over upper triangular matrices which is not flat

Let `T` be the ring of upper triangular `2 × 2` matrices over a nontrivial ring `A`, and
`J = T E₀₁` the ideal of matrices supported at the entry `(0, 1)` (the Jacobson radical of `T`
when `A` is a field). The quotient `T ⧸ J` is the product of `T ⧸ T E₁₁`, which is projective,
and `T ⧸ (T E₀₀ + T E₀₁)` (`TauCeti.UpperTriangularTwo.quotientSpanSingletonEquivProd`). This file
shows that the second factor is not flat
(`TauCeti.UpperTriangularTwo.not_balancedFlat_quotient_span_pair`). Its kernel
`K = T E₀₀ + T E₀₁` contains `E₀₁ ∈ J • T`, but `J • K = 0`, against the ideal-intersection
criterion `K ⊓ J • T = J • K` for flat quotients
(`LinearMap.ker_inf_smul_top_eq_smul_of_balancedFlat`).

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer,
  1999, Proposition (4.14), p. 126, for the ideal-intersection criterion.
-/

public section

open Matrix TauCeti.Module

universe u

namespace TauCeti.UpperTriangularTwo

variable {R : Type*} [CommRing R] {A : Type u} [Ring A] [Algebra R A]

local notation "T" => blockTriangularSubalgebra R A (id : Fin 2 → Fin 2)

local notation "M₂" => Matrix (Fin 2) (Fin 2) A

/-- **The non-flat summand of `T ⧸ J`.** Over a nontrivial ring `A`, the left module
`T ⧸ (T E₀₀ + T E₀₁)` is not flat: for `K = T E₀₀ + T E₀₁` and `J = T E₀₁`, the matrix unit
`E₀₁` lies in `K ⊓ J • T`, but `J • K = 0`. See Lam, *Lectures on modules and rings*, (4.14). -/
theorem not_balancedFlat_quotient_span_pair [Nontrivial A] {d e : T}
    (hd : (d : M₂) = single 0 0 1) (he : (e : M₂) = single 0 1 1) :
    ¬ BalancedFlat T (T ⧸ Ideal.span {d, e}) := by
  intro _
  have h := LinearMap.ker_inf_smul_top_eq_smul_of_balancedFlat (Ideal.span {e})
    (Ideal.span {d, e}).mkQ (Submodule.mkQ_surjective _)
  rw [Submodule.ker_mkQ] at h
  have hbot : Ideal.span {e} • Ideal.span {d, e} = ⊥ := by
    refine eq_bot_iff.2 (Submodule.smul_le.2 fun r hr x hx ↦ ?_)
    have hr := (mem_span_singleton_iff he r).1 hr
    have hx := (mem_span_pair_iff_apply_one_one hd he x).1 hx
    rw [Submodule.mem_bot, smul_eq_mul]
    refine ext ?_ ?_ ?_ <;> simp [Matrix.mul_apply, hr.1, hr.2, hx]
  have hmem : e ∈ Ideal.span {d, e} ⊓ Ideal.span {e} • (⊤ : Submodule T T) :=
    Submodule.mem_inf.2 ⟨Submodule.subset_span (by simp), by
      simpa only [smul_eq_mul, mul_one] using Submodule.smul_mem_smul (M := T)
        (Ideal.mem_span_singleton_self e) (Submodule.mem_top (x := (1 : T)))⟩
  rw [h, hbot, Submodule.mem_bot] at hmem
  simpa [he] using congrArg (fun x : T ↦ (x : M₂) 0 1) hmem

end TauCeti.UpperTriangularTwo
