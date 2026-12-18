/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.TensorProduct
public import TauCeti.RingTheory.Derivation.PCurvature.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum

/-!
# `p`-curvature of the tensor product of connections

For connections `c₁ : ModuleConnection (KaehlerDifferential.D R A) M` and
`c₂ : ModuleConnection (KaehlerDifferential.D R A) N` in exponential characteristic `p`, this file
proves the iterated Leibniz formula for `(c₁.tensor c₂).evalDerivation D ^ k` and Katz's
tensor-product `p`-curvature formula:
`(c₁.tensor c₂).pCurvature p D = (c₁.pCurvature p D).rTensor N + (c₂.pCurvature p D).lTensor M`.

## Main results

* `TauCeti.ModuleConnection.evalDerivation_tensor_pow_tmul`: iterated Leibniz rule for
  `(c₁.tensor c₂).evalDerivation D ^ k` on pure tensors.
* `TauCeti.ModuleConnection.pCurvature_tensor_tmul`, `TauCeti.ModuleConnection.pCurvature_tensor`:
  Katz's tensor-product `p`-curvature law ([Kat72, Remark 6.0.1]):
  `ψ_{p, M ⊗ N}(D) = ψ_{p, M}(D) ⊗ id_N + id_M ⊗ ψ_{p, N}(D)`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), Remark 6.0.1.
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Iterated Leibniz formula for `(c₁.tensor c₂).evalDerivation D ^ k` on a pure tensor. -/
theorem evalDerivation_tensor_pow_tmul (c₁ : ModuleConnection (KaehlerDifferential.D R A) M)
    (c₂ : ModuleConnection (KaehlerDifferential.D R A) N) (D : Derivation R A A) (k : ℕ)
    (m : M) (n : N) :
    ((c₁.tensor c₂).evalDerivation D ^ k) (m ⊗ₜ[A] n) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j) •
          (((c₁.evalDerivation D ^ j) m) ⊗ₜ[A] ((c₂.evalDerivation D ^ (k - j)) n)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    simp only [map_nsmul, evalDerivation_tensor_tmul, nsmul_add, Finset.sum_add_distrib]
    rw [Finset.sum_choose_succ_nsmul (fun i j ↦
      ((c₁.evalDerivation D ^ i) m) ⊗ₜ[A] ((c₂.evalDerivation D ^ j) n)) k, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.sub_add_comm hjle, pow_succ', mul_apply_eq_comp]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', mul_apply_eq_comp]

/-- **Katz's tensor-product `p`-curvature formula** ([Kat72, Remark 6.0.1]) on pure tensors:
`ψ_{p, M ⊗ N}(D)(m ⊗ n) = ψ_{p, M}(D)(m) ⊗ n + m ⊗ ψ_{p, N}(D)(n)`. -/
theorem pCurvature_tensor_tmul (c₁ : ModuleConnection (KaehlerDifferential.D R A) M)
    (c₂ : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) (m : M) (n : N) :
    (c₁.tensor c₂).pCurvature p D (m ⊗ₜ[A] n) =
      c₁.pCurvature p D m ⊗ₜ[A] n + m ⊗ₜ[A] c₂.pCurvature p D n := by
  obtain _ | ⟨hp⟩ := ‹ExpChar A p›
  · simp
  · have : CharP A p := (expChar_prime_iff A hp).mp ‹ExpChar A p›
    rw [pCurvature_apply, evalDerivation_tensor_pow_tmul, evalDerivation_tensor_tmul,
      pCurvature_apply, pCurvature_apply, sub_tmul, tmul_sub]
    -- In characteristic `p`, all intermediate binomial terms `0 < j < p` vanish.
    have hsum :
        ∑ j ∈ Finset.range (p + 1),
            p.choose j •
              ((c₁.evalDerivation D ^ j) m ⊗ₜ[A] (c₂.evalDerivation D ^ (p - j)) n) =
          (c₁.evalDerivation D ^ p) m ⊗ₜ[A] n + m ⊗ₜ[A] (c₂.evalDerivation D ^ p) n := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      rw [Finset.sum_range_succ, ← hp1, Finset.sum_range_succ']
      have hmid :
          ∑ j ∈ Finset.range (p - 1),
              (p - 1 + 1).choose (j + 1) •
                ((c₁.evalDerivation D ^ (j + 1)) m ⊗ₜ[A]
                  (c₂.evalDerivation D ^ (p - 1 + 1 - (j + 1))) n) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [hp1]
        have hlt : j + 1 < p := by have := Finset.mem_range.mp hj; omega
        rcases hp.dvd_choose_self (Nat.succ_ne_zero j) hlt with ⟨q, hq⟩
        rw [hq, mul_smul, ← Nat.cast_smul_eq_nsmul A p, CharP.cast_eq_zero A p, zero_smul]
      rw [hmid, zero_add, hp1]
      simp [add_comm]
    rw [hsum]
    abel

/-- **Katz's tensor-product `p`-curvature formula** ([Kat72, Remark 6.0.1]) as an `A`-linear
endomorphism identity: `ψ_{p, M ⊗ N}(D) = ψ_{p, M}(D) ⊗ id_N + id_M ⊗ ψ_{p, N}(D)`. -/
@[simp]
theorem pCurvature_tensor (c₁ : ModuleConnection (KaehlerDifferential.D R A) M)
    (c₂ : ModuleConnection (KaehlerDifferential.D R A) N) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) :
    (c₁.tensor c₂).pCurvature p D =
      (c₁.pCurvature p D).rTensor N + (c₂.pCurvature p D).lTensor M := by
  refine TensorProduct.ext' fun m n ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    pCurvature_tensor_tmul]

end TauCeti.ModuleConnection
