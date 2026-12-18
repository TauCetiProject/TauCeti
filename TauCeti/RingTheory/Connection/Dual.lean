/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.PCurvature.Basic
public import TauCeti.RingTheory.Connection.Flat
import Mathlib.LinearAlgebra.Contraction
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Dual connection and Katz's dual `p`-curvature sign

For a derivation `d : Derivation R A Ω` and a connection `c : ModuleConnection d M` on a finite
free `A`-module `M`, the **dual connection** `c.dual : ModuleConnection d (Module.Dual A M)` is
constructed via `dualTensorHomEquiv A M Ω : Module.Dual A M ⊗[A] Ω ≃ₗ[A] (M →ₗ[A] Ω)` from the
`A`-linear map `f ↦ (m ↦ d (f m) - (lid A Ω) (rTensor Ω f (c m)))`.

For `d = KaehlerDifferential.D R A`, its directional covariant derivative satisfies Katz's duality
identity ([Kat72, (6.0.0.2)]):
`f (c.evalDerivation D m) + c.dual.evalDerivation D f m = D (f m)`.

In exponential characteristic `p`, this implies **Katz's dual `p`-curvature sign formula**
([Kat72, Remark 6.0.1]):
`f (c.pCurvature p D m) + c.dual.pCurvature p D f m = 0`.

## Main definitions

* `TauCeti.ModuleConnection.dual`: the dual connection on `Module.Dual A M` when `M` is finite
  free over `A`.

## Main results

* `TauCeti.ModuleConnection.dualTensorHomEquiv_dual`: characterizes `c.dual` under
  `dualTensorHomEquiv A M Ω`.
* `TauCeti.ModuleConnection.evalDerivation_dual_apply`,
  `TauCeti.ModuleConnection.add_evalDerivation_dual_apply`: Katz's dual covariant derivative law
  `f (∇_D m) + (∇^∨_D f) m = D (f m)` ([Kat72, (6.0.0.2)]).
* `TauCeti.ModuleConnection.IsFlat.dual`: the dual of a flat connection is flat.
* `TauCeti.ModuleConnection.add_pCurvature_dual_apply`,
  `TauCeti.ModuleConnection.pCurvature_dual_apply`: Katz's dual `p`-curvature sign
  `f (ψ_p(D) m) + (ψ^∨_p(D) f) m = 0` ([Kat72, Remark 6.0.1]).

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (6.0.0.2) and Remark 6.0.1.
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

section DualDef

variable {R A Ω M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω]
  [AddCommGroup M] [Module A M]

private def dualHom {d : Derivation R A Ω} (c : ModuleConnection d M) (f : Module.Dual A M) :
    M →ₗ[A] Ω where
  toFun m := d (f m) - TensorProduct.lid A Ω (LinearMap.rTensor Ω f (c m))
  map_add' m₁ m₂ := by
    simp only [map_add]
    abel
  map_smul' a m := by
    simp only [RingHom.id_apply, map_smul, smul_eq_mul, d.leibniz, c.leibniz, map_add,
      LinearMap.rTensor_tmul, TensorProduct.lid_tmul, smul_sub]
    abel

/-- The **dual connection** `c.dual` on `Module.Dual A M` for a finite free `A`-module `M`,
characterized by
`dualTensorHomEquiv A M Ω (c.dual f) m = d (f m) - (lid A Ω) (rTensor Ω f (c m))`. -/
noncomputable def dual [Module.Free A M] [Module.Finite A M] {d : Derivation R A Ω}
    (c : ModuleConnection d M) : ModuleConnection d (Module.Dual A M) where
  toFun f := (dualTensorHomEquiv A M Ω).symm (dualHom c f)
  map_zero' := by
    have h0 : dualHom c (0 : Module.Dual A M) = 0 := by
      ext m
      simp [dualHom]
    rw [h0, map_zero]
  map_add' f₁ f₂ := by
    rw [← map_add]
    congr 1
    ext m
    simp only [dualHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    have hr : LinearMap.rTensor Ω (f₁ + f₂) (c m) =
        LinearMap.rTensor Ω f₁ (c m) + LinearMap.rTensor Ω f₂ (c m) := by
      induction c m using TensorProduct.inductionOn with
      | tmul m' ω => simp
      | add u v ihu ihv => rw [map_add, map_add, map_add, ihu, ihv]; abel
    rw [hr, map_add]
    abel
  leibniz' a f := by
    apply (dualTensorHomEquiv A M Ω).injective
    change dualTensorHomEquiv A M Ω ((dualTensorHomEquiv A M Ω).symm (dualHom c (a • f))) =
      dualTensorHomEquiv A M Ω (a • (dualTensorHomEquiv A M Ω).symm (dualHom c f) + f ⊗ₜ[A] d a)
    rw [LinearEquiv.apply_symm_apply, map_add, map_smul, LinearEquiv.apply_symm_apply]
    ext m
    change dualHom c (a • f) m = a • dualHom c f m + f m • d a
    simp only [dualHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      d.leibniz]
    have hr : LinearMap.rTensor Ω (a • f) (c m) = a • LinearMap.rTensor Ω f (c m) := by
      induction c m using TensorProduct.inductionOn with
      | tmul m' ω => simp [smul_tmul']
      | add u v ihu ihv => rw [map_add, map_add, smul_add, ihu, ihv]
    rw [hr, map_smul, smul_sub]
    abel

/-- Characterization of `c.dual` under `dualTensorHomEquiv A M Ω`. -/
@[simp]
theorem dualTensorHomEquiv_dual [Module.Free A M] [Module.Finite A M] {d : Derivation R A Ω}
    (c : ModuleConnection d M) (f : Module.Dual A M) (m : M) :
    dualTensorHomEquiv A M Ω (c.dual f) m =
      d (f m) - TensorProduct.lid A Ω (LinearMap.rTensor Ω f (c m)) := by
  change dualTensorHomEquiv A M Ω ((dualTensorHomEquiv A M Ω).symm (dualHom c f)) m = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end DualDef

section DualEval

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Explicit evaluation of the dual covariant derivative:
`(c.dual.evalDerivation D f) m = D (f m) - f (c.evalDerivation D m)`. -/
@[simp]
theorem evalDerivation_dual_apply [Module.Free A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (D : Derivation R A A)
    (f : Module.Dual A M) (m : M) :
    c.dual.evalDerivation D f m = D (f m) - f (c.evalDerivation D m) := by
  have hlink : ∀ t : Module.Dual A M ⊗[A] Ω[A⁄R],
      (TensorProduct.rid A (Module.Dual A M)
          (LinearMap.lTensor (Module.Dual A M) D.liftKaehlerDifferential t)) m =
        D.liftKaehlerDifferential (dualTensorHomEquiv A M Ω[A⁄R] t m) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul g ω =>
      change (D.liftKaehlerDifferential ω • g) m = D.liftKaehlerDifferential (g m • ω)
      simp [smul_eq_mul, mul_comm]
    | add u v ihu ihv =>
      simp [map_add, ihu, ihv]
  have hright : ∀ u : M ⊗[A] Ω[A⁄R],
      D.liftKaehlerDifferential (TensorProduct.lid A Ω[A⁄R] (LinearMap.rTensor Ω[A⁄R] f u)) =
        f (TensorProduct.rid A M (LinearMap.lTensor M D.liftKaehlerDifferential u)) := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul m' ω =>
      simp [smul_eq_mul, mul_comm]
    | add u₁ u₂ ih₁ ih₂ =>
      simp [map_add, ih₁, ih₂]
  rw [evalDerivation_apply, evalDerivation_apply, hlink, dualTensorHomEquiv_dual, map_sub,
    Derivation.liftKaehlerDifferential_comp_D, hright]

/-- **Katz's dual covariant derivative law** ([Kat72, (6.0.0.2)]):
`f (∇_D m) + (∇^∨_D f) m = D (f m)`. -/
theorem add_evalDerivation_dual_apply [Module.Free A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (D : Derivation R A A)
    (f : Module.Dual A M) (m : M) :
    f (c.evalDerivation D m) + c.dual.evalDerivation D f m = D (f m) := by
  rw [evalDerivation_dual_apply, add_sub_cancel]

/-- The dual of a flat connection is flat. -/
theorem IsFlat.dual [Module.Free A M] [Module.Finite A M]
    {c : ModuleConnection (KaehlerDifferential.D R A) M} (hc : c.IsFlat) :
    c.dual.IsFlat := by
  rw [isFlat_iff]
  intro D E
  refine LinearMap.ext fun f ↦ LinearMap.ext fun m ↦ ?_
  have hm := LinearMap.congr_fun (hc.evalDerivation_lie D E) m
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp] at hm ⊢
  simp only [evalDerivation_dual_apply, Derivation.commutator_apply, hm, map_sub]
  abel

/-- Iterated Leibniz formula for `D^[k] (f m)` via `c` and `c.dual`. -/
theorem iterate_apply_dual [Module.Free A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (D : Derivation R A A) (k : ℕ)
    (f : Module.Dual A M) (m : M) :
    D^[k] (f m) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j) •
          ((c.dual.evalDerivation D ^ j) f ((c.evalDerivation D ^ (k - j)) m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp only [map_nsmul, ← add_evalDerivation_dual_apply c D, nsmul_add, Finset.sum_add_distrib]
    have h1 :
        ∑ j ∈ Finset.range (k + 1),
            k.choose j •
              ((c.dual.evalDerivation D ^ j) f
                (c.evalDerivation D ((c.evalDerivation D ^ (k - j)) m))) =
          ∑ j ∈ Finset.range (k + 1),
            k.choose j •
              ((c.dual.evalDerivation D ^ j) f ((c.evalDerivation D ^ (k + 1 - j)) m)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.sub_add_comm hjle, pow_succ', mul_apply_eq_comp]
    have h2 :
        ∑ j ∈ Finset.range (k + 1),
            k.choose j •
              (c.dual.evalDerivation D ((c.dual.evalDerivation D ^ j) f)
                ((c.evalDerivation D ^ (k - j)) m)) =
          ∑ j ∈ Finset.range (k + 1),
            k.choose j •
              ((c.dual.evalDerivation D ^ (j + 1)) f ((c.evalDerivation D ^ (k - j)) m)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', mul_apply_eq_comp]
    rw [h1, h2]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, one_smul, Nat.sub_self, Nat.sub_zero,
      pow_zero, one_apply_eq_self]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_self, one_smul, Nat.sub_self, Nat.sub_zero,
      pow_zero, one_apply_eq_self, Nat.succ_sub_succ_eq_sub]
    have hmid :
        (∑ x ∈ Finset.range k,
            k.choose (x + 1) •
              ((c.dual.evalDerivation D ^ (x + 1)) f ((c.evalDerivation D ^ (k - x)) m))) +
          ∑ x ∈ Finset.range k,
            k.choose x •
              ((c.dual.evalDerivation D ^ (x + 1)) f ((c.evalDerivation D ^ (k - x)) m)) =
        ∑ x ∈ Finset.range k,
          (k + 1).choose (x + 1) •
            ((c.dual.evalDerivation D ^ (x + 1)) f ((c.evalDerivation D ^ (k - x)) m)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← add_nsmul, Nat.choose_succ_succ, add_comm]
    rw [← hmid]
    abel

/-- **Katz's dual `p`-curvature sign formula** ([Kat72, Remark 6.0.1]):
`f (ψ_{p, M}(D) m) + (ψ_{p, M^∨}(D) f) m = 0`. -/
theorem add_pCurvature_dual_apply [Module.Free A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) (f : Module.Dual A M) (m : M) :
    f (c.pCurvature p D m) + c.dual.pCurvature p D f m = 0 := by
  obtain _ | ⟨hp⟩ := ‹ExpChar A p›
  · simp
  · have : CharP A p := (expChar_prime_iff A hp).mp ‹ExpChar A p›
    have hpow := iterate_apply_dual c D p f m
    have hppos : 0 < p := hp.pos
    have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hppos
    have hsum :
        ∑ j ∈ Finset.range (p + 1),
            p.choose j •
              ((c.dual.evalDerivation D ^ j) f ((c.evalDerivation D ^ (p - j)) m)) =
          (c.dual.evalDerivation D ^ p) f m + f ((c.evalDerivation D ^ p) m) := by
      rw [Finset.sum_range_succ]
      have hhead :
          ∑ j ∈ Finset.range p,
              p.choose j •
                ((c.dual.evalDerivation D ^ j) f ((c.evalDerivation D ^ (p - j)) m)) =
            f ((c.evalDerivation D ^ p) m) := by
        rw [← hp1, Finset.sum_range_succ']
        have hmid :
            ∑ j ∈ Finset.range (p - 1),
                (p - 1 + 1).choose (j + 1) •
                  ((c.dual.evalDerivation D ^ (j + 1)) f
                    ((c.evalDerivation D ^ (p - 1 + 1 - (j + 1))) m)) = 0 := by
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
    rw [hsum] at hpow
    have hDpow : (D.pPow p) (f m) =
        (c.dual.evalDerivation D ^ p) f m + f ((c.evalDerivation D ^ p) m) := by
      simpa only [Derivation.pPow_apply] using hpow
    have hsub := add_evalDerivation_dual_apply c (D.pPow p) f m
    have heq : (c.dual.evalDerivation D ^ p) f m + f ((c.evalDerivation D ^ p) m) =
        f (c.evalDerivation (D.pPow p) m) + c.dual.evalDerivation (D.pPow p) f m :=
      hDpow.symm.trans hsub.symm
    rw [pCurvature_apply, pCurvature_apply, map_sub, LinearMap.sub_apply]
    linear_combination heq

/-- The `p`-curvature of the dual connection is the negative transpose of the `p`-curvature:
`(c.dual.pCurvature p D f) m = - f (c.pCurvature p D m)`. -/
theorem pCurvature_dual_apply [Module.Free A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) (f : Module.Dual A M) (m : M) :
    c.dual.pCurvature p D f m = -f (c.pCurvature p D m) :=
  eq_neg_of_add_eq_zero_right (add_pCurvature_dual_apply c p D f m)

end DualEval

end TauCeti.ModuleConnection
