/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PCurvature.Basic
public import TauCeti.RingTheory.Connection.Flat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Tensor product of connections and its `p`-curvature

For a derivation `d : Derivation R A Ω` and connections `c₁ : ModuleConnection d M` and
`c₂ : ModuleConnection d N`, the **tensor product connection**
`c₁.tensor c₂ : ModuleConnection d (M ⊗[A] N)` is characterized on pure tensors by
`(c₁.tensor c₂) (m ⊗ₜ n) = τ₁ (c₁ m ⊗ₜ n) + τ₂ (m ⊗ₜ c₂ n)`,
where `τ₁ : (M ⊗[A] Ω) ⊗[A] N →ₗ[A] (M ⊗[A] N) ⊗[A] Ω` and
`τ₂ : M ⊗[A] (N ⊗[A] Ω) →ₗ[A] (M ⊗[A] N) ⊗[A] Ω` move the `Ω` factor to the right.

## Main definitions

* `TauCeti.ModuleConnection.tensor`: tensor product connection on `M ⊗[A] N`.

## Main results

* `TauCeti.ModuleConnection.tensor_tmul`: formula on pure tensors `m ⊗ₜ[A] n`.
* `TauCeti.ModuleConnection.evalDerivation_tensor_tmul`: directional covariant derivative on pure
  tensors: `∇_D(m ⊗ n) = ∇_D(m) ⊗ n + m ⊗ ∇_D(n)`.
* `TauCeti.ModuleConnection.IsFlat.tensor`: the tensor product of flat connections is flat.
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

section Tensor

variable {R A Ω M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω]
  [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- Move the `Ω` factor to the right in `(M ⊗[A] Ω) ⊗[A] N →ₗ[A] (M ⊗[A] N) ⊗[A] Ω`. -/
private def swapRight (A M N Ω : Type*) [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [AddCommGroup Ω] [Module A Ω] :
    (M ⊗[A] Ω) ⊗[A] N →ₗ[A] (M ⊗[A] N) ⊗[A] Ω :=
  (TensorProduct.assoc A M N Ω).symm.toLinearMap ∘ₗ
    (LinearMap.lTensor M (TensorProduct.comm A Ω N).toLinearMap) ∘ₗ
    (TensorProduct.assoc A M Ω N).toLinearMap

private theorem swapRight_tmul (m : M) (ω : Ω) (n : N) :
    swapRight A M N Ω ((m ⊗ₜ[A] ω) ⊗ₜ[A] n) = (m ⊗ₜ[A] n) ⊗ₜ[A] ω := rfl

/-- The **tensor product connection** `c₁.tensor c₂` on `M ⊗[A] N`. -/
noncomputable def tensor {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) : ModuleConnection d (M ⊗[A] N) := by
  let bil : M →+ (N →+ (M ⊗[A] N) ⊗[A] Ω) :=
    { toFun := fun m ↦
        { toFun := fun n ↦
            swapRight A M N Ω (c₁ m ⊗ₜ[A] n) +
              (TensorProduct.assoc A M N Ω).symm (m ⊗ₜ[A] c₂ n)
          map_zero' := by simp
          map_add' := fun n₁ n₂ ↦ by
            simp only [tmul_add, map_add]
            abel }
      map_zero' := by
        ext n
        simp
      map_add' := fun m₁ m₂ ↦ by
        ext n
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, map_add, add_tmul]
        abel }
  let toAdd : M ⊗[A] N →+ (M ⊗[A] N) ⊗[A] Ω :=
    TensorProduct.liftAddHom bil fun a m n ↦ by
      change swapRight A M N Ω (c₁ (a • m) ⊗ₜ[A] n) +
          (TensorProduct.assoc A M N Ω).symm ((a • m) ⊗ₜ[A] c₂ n) =
        swapRight A M N Ω (c₁ m ⊗ₜ[A] (a • n)) +
          (TensorProduct.assoc A M N Ω).symm (m ⊗ₜ[A] c₂ (a • n))
      rw [c₁.leibniz, c₂.leibniz, add_tmul, tmul_add, map_add, map_add, smul_tmul, smul_tmul,
        swapRight_tmul]
      change swapRight A M N Ω (c₁ m ⊗ₜ[A] (a • n)) + (m ⊗ₜ[A] n) ⊗ₜ[A] d a +
          (TensorProduct.assoc A M N Ω).symm (m ⊗ₜ[A] (a • c₂ n)) =
        swapRight A M N Ω (c₁ m ⊗ₜ[A] (a • n)) +
          ((TensorProduct.assoc A M N Ω).symm (m ⊗ₜ[A] (a • c₂ n)) + (m ⊗ₜ[A] n) ⊗ₜ[A] d a)
      abel
  refine ⟨toAdd, fun a x ↦ ?_⟩
  induction x using TensorProduct.inductionOn with
  | tmul m n =>
    change toAdd (a • (m ⊗ₜ[A] n)) = a • toAdd (m ⊗ₜ[A] n) + (m ⊗ₜ[A] n) ⊗ₜ[A] d a
    rw [smul_tmul']
    change swapRight A M N Ω (c₁ (a • m) ⊗ₜ[A] n) +
        (TensorProduct.assoc A M N Ω).symm ((a • m) ⊗ₜ[A] c₂ n) =
      a • (swapRight A M N Ω (c₁ m ⊗ₜ[A] n) +
        (TensorProduct.assoc A M N Ω).symm (m ⊗ₜ[A] c₂ n)) + (m ⊗ₜ[A] n) ⊗ₜ[A] d a
    rw [c₁.leibniz, add_tmul, map_add, ← smul_tmul', ← smul_tmul', map_smul, map_smul,
      swapRight_tmul, smul_add]
    abel
  | add x y ihx ihy =>
    rw [smul_add, map_add, ihx, ihy, map_add, smul_add, add_tmul]
    abel

/-- Evaluation of `c₁.tensor c₂` on a pure tensor `m ⊗ₜ[A] n`. -/
theorem tensor_tmul {d : Derivation R A Ω} (c₁ : ModuleConnection d M)
    (c₂ : ModuleConnection d N) (m : M) (n : N) :
    (c₁.tensor c₂) (m ⊗ₜ[A] n) =
      (TensorProduct.assoc A M N Ω).symm
          (LinearMap.lTensor M (TensorProduct.comm A Ω N).toLinearMap
            (TensorProduct.assoc A M Ω N (c₁ m ⊗ₜ[A] n))) +
        (TensorProduct.assoc A M N Ω).symm (m ⊗ₜ[A] c₂ n) :=
  (rfl)

end Tensor

section Eval

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Directional covariant derivative of `c₁.tensor c₂` on a pure tensor `m ⊗ₜ[A] n`:
`∇_D (m ⊗ n) = ∇_D(m) ⊗ n + m ⊗ ∇_D(n)`. -/
@[simp]
theorem evalDerivation_tensor_tmul (c₁ : ModuleConnection (KaehlerDifferential.D R A) M)
    (c₂ : ModuleConnection (KaehlerDifferential.D R A) N) (D : Derivation R A A) (m : M) (n : N) :
    (c₁.tensor c₂).evalDerivation D (m ⊗ₜ[A] n) =
      c₁.evalDerivation D m ⊗ₜ[A] n + m ⊗ₜ[A] c₂.evalDerivation D n := by
  rw [evalDerivation_apply, evalDerivation_apply, evalDerivation_apply, tensor_tmul, map_add,
    map_add]
  congr 1
  · induction c₁ m using TensorProduct.inductionOn with
    | tmul m' ω =>
      simp [smul_tmul']
    | add u v ihu ihv =>
      simp [add_tmul, map_add, ihu, ihv]
  · induction c₂ n using TensorProduct.inductionOn with
    | tmul n' ω =>
      simp [tmul_smul]
    | add u v ihu ihv =>
      simp [tmul_add, map_add, ihu, ihv]

/-- The tensor product of two flat connections is flat. -/
theorem IsFlat.tensor {c₁ : ModuleConnection (KaehlerDifferential.D R A) M}
    {c₂ : ModuleConnection (KaehlerDifferential.D R A) N}
    (h₁ : c₁.IsFlat) (h₂ : c₂.IsFlat) : (c₁.tensor c₂).IsFlat := by
  rw [isFlat_iff]
  intro D E
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul m n =>
    have hm := LinearMap.congr_fun (h₁.evalDerivation_lie D E) m
    have hn := LinearMap.congr_fun (h₂.evalDerivation_lie D E) n
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp] at hm hn ⊢
    simp only [evalDerivation_tensor_tmul, map_add, hm, hn, sub_tmul, tmul_sub]
    abel
  | add x y ihx ihy =>
    simp only [map_add, ihx, ihy]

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
    have h1 :
        ∑ j ∈ Finset.range (k + 1),
            k.choose j •
              (c₁.evalDerivation D ((c₁.evalDerivation D ^ j) m) ⊗ₜ[A]
                (c₂.evalDerivation D ^ (k - j)) n) =
          ∑ j ∈ Finset.range (k + 1),
            k.choose j •
              ((c₁.evalDerivation D ^ (j + 1)) m ⊗ₜ[A]
                (c₂.evalDerivation D ^ (k - j)) n) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', mul_apply_eq_comp]
    have h2 :
        ∑ j ∈ Finset.range (k + 1),
            k.choose j •
              ((c₁.evalDerivation D ^ j) m ⊗ₜ[A]
                c₂.evalDerivation D ((c₂.evalDerivation D ^ (k - j)) n)) =
          ∑ j ∈ Finset.range (k + 1),
            k.choose j •
              ((c₁.evalDerivation D ^ j) m ⊗ₜ[A]
                (c₂.evalDerivation D ^ (k + 1 - j)) n) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.sub_add_comm hjle, pow_succ', mul_apply_eq_comp]
    rw [h1, h2]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_self, one_smul, Nat.sub_self, Nat.sub_zero,
      pow_zero, one_apply_eq_self]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_self, one_smul, Nat.sub_self, Nat.sub_zero,
      pow_zero, one_apply_eq_self, Nat.succ_sub_succ_eq_sub]
    have hmid :
        (∑ x ∈ Finset.range k,
            k.choose x •
              ((c₁.evalDerivation D ^ (x + 1)) m ⊗ₜ[A] (c₂.evalDerivation D ^ (k - x)) n)) +
          ∑ x ∈ Finset.range k,
            k.choose (x + 1) •
              ((c₁.evalDerivation D ^ (x + 1)) m ⊗ₜ[A] (c₂.evalDerivation D ^ (k - x)) n) =
        ∑ x ∈ Finset.range k,
          (k + 1).choose (x + 1) •
            ((c₁.evalDerivation D ^ (x + 1)) m ⊗ₜ[A] (c₂.evalDerivation D ^ (k - x)) n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← add_nsmul, Nat.choose_succ_succ, add_comm]
    rw [← hmid]
    abel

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
    have hppos : 0 < p := hp.pos
    have hsum :
        ∑ j ∈ Finset.range (p + 1),
            p.choose j •
              ((c₁.evalDerivation D ^ j) m ⊗ₜ[A] (c₂.evalDerivation D ^ (p - j)) n) =
          (c₁.evalDerivation D ^ p) m ⊗ₜ[A] n + m ⊗ₜ[A] (c₂.evalDerivation D ^ p) n := by
      have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hppos
      rw [Finset.sum_range_succ]
      have hhead :
          ∑ j ∈ Finset.range p,
              p.choose j •
                ((c₁.evalDerivation D ^ j) m ⊗ₜ[A] (c₂.evalDerivation D ^ (p - j)) n) =
            m ⊗ₜ[A] (c₂.evalDerivation D ^ p) n := by
        rw [← hp1, Finset.sum_range_succ']
        have hmid :
            ∑ j ∈ Finset.range (p - 1),
                (p - 1 + 1).choose (j + 1) •
                  ((c₁.evalDerivation D ^ (j + 1)) m ⊗ₜ[A]
                    (c₂.evalDerivation D ^ (p - 1 + 1 - (j + 1))) n) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          rw [hp1]
          have hlt : j + 1 < p := by
            have := Finset.mem_range.mp hj
            omega
          have hdvd : p ∣ p.choose (j + 1) := hp.dvd_choose_self (Nat.succ_ne_zero j) hlt
          rcases hdvd with ⟨q, hq⟩
          rw [hq, mul_smul, ← Nat.cast_smul_eq_nsmul A p, CharP.cast_eq_zero A p, zero_smul]
        rw [hmid, zero_add, hp1]
        simp
      rw [hhead]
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

end Eval

end TauCeti.ModuleConnection
