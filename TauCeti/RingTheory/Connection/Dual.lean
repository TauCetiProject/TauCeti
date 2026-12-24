/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Flat
public import TauCeti.RingTheory.Connection.Hom
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Covariant derivatives of the dual connection

Let `c` be a connection on a finite projective `A`-module `M`, with dual connection `c.dual` on
`Module.Dual A M` (`TauCeti.ModuleConnection.dual`). For any `φ : Ω →ₗ[A] A`, contraction satisfies
`c.dual.contract φ f m = φ (d (f m)) - f (c.contract φ m)`.
Specializing to `d = KaehlerDifferential.D R A` and `φ = D.liftKaehlerDifferential` yields Katz's
duality identity ([Kat72, (6.0.0.2)]):
`f (c.evalDerivation D m) + c.dual.evalDerivation D f m = D (f m)`,
its iterated Leibniz formula `iterate_apply_dual`, and flatness of the dual connection when `c` is
flat.

## Main results

* `TauCeti.ModuleConnection.contract_dual_apply`: contraction formula for `c.dual` with any
  `φ : Ω →ₗ[A] A`.
* `TauCeti.ModuleConnection.evalDerivation_dual_apply`,
  `TauCeti.ModuleConnection.add_evalDerivation_dual_apply`: Katz's dual covariant derivative law
  `f (∇_D m) + (∇^∨_D f) m = D (f m)` ([Kat72, (6.0.0.2)]).
* `TauCeti.ModuleConnection.IsFlat.dual`: the dual of a flat connection is flat.
* `TauCeti.ModuleConnection.iterate_apply_dual`: iterated Leibniz formula for `D^[k] (f m)`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (6.0.0.2).
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

section DualContract

variable {R A Ω M : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommGroup Ω] [Module A Ω] [Module R Ω]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Contraction of the dual connection with any `φ : Ω →ₗ[A] A`:
`c.dual.contract φ f m = φ (d (f m)) - f (c.contract φ m)`. -/
@[simp]
theorem contract_dual_apply [Module.Projective A M] [Module.Finite A M]
    {d : Derivation R A Ω} (c : ModuleConnection d M) (φ : Ω →ₗ[A] A) (f : Module.Dual A M)
    (m : M) :
    c.dual.contract φ f m = φ (d (f m)) - f (c.contract φ m) := by
  -- Contracting the `Ω`-factor commutes with evaluation of a `Dual A M`-valued one-form at `m`.
  have heval (t : Module.Dual A M ⊗[A] Ω) : LinearMap.tensorComponent φ t m =
      LinearMap.tensorComponent φ (rTensorHomToHomRTensor (.id A) M A Ω t m) := by
    induction t using TensorProduct.inductionOn with
    | tmul g ω => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [contract_apply, contract_apply, heval, rTensorHomToHomRTensor_dual, map_sub,
    LinearMap.tensorComponent_rTensor]
  simp

end DualContract

section DualEval

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Explicit evaluation of the dual covariant derivative:
`(c.dual.evalDerivation D f) m = D (f m) - f (c.evalDerivation D m)`. -/
@[simp]
theorem evalDerivation_dual_apply [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (D : Derivation R A A)
    (f : Module.Dual A M) (m : M) :
    c.dual.evalDerivation D f m = D (f m) - f (c.evalDerivation D m) := by
  simp [evalDerivation_eq_contract]

/-- **Katz's dual covariant derivative law** ([Kat72, (6.0.0.2)]):
`f (∇_D m) + (∇^∨_D f) m = D (f m)`. -/
theorem add_evalDerivation_dual_apply [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (D : Derivation R A A)
    (f : Module.Dual A M) (m : M) :
    f (c.evalDerivation D m) + c.dual.evalDerivation D f m = D (f m) := by
  rw [evalDerivation_dual_apply, add_sub_cancel]

/-- The dual of a flat connection is flat. -/
theorem IsFlat.dual {M : Type*} [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
    [Module.Projective A M] [Module.Finite A M]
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
theorem iterate_apply_dual [Module.Projective A M] [Module.Finite A M]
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
    rw [Finset.sum_choose_succ_nsmul (fun i j ↦
      (c.dual.evalDerivation D ^ i) f ((c.evalDerivation D ^ j) m)) k]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.sub_add_comm hjle, pow_succ', mul_apply_eq_comp]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', mul_apply_eq_comp]

end DualEval

end TauCeti.ModuleConnection
