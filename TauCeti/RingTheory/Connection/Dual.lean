/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Flat
public import TauCeti.RingTheory.Connection.Hom
import TauCeti.LinearAlgebra.TensorProduct.Map
import TauCeti.RingTheory.Derivation.Leibniz

/-!
# Covariant derivatives of Hom and dual connections

Let `c` be a connection on a finite projective `A`-module `M` and `c'` a connection on an
`A`-module `N`, with Hom connection `c.hom c'` on `M →ₗ[A] N` (`TauCeti.ModuleConnection.hom`). For
any `φ : Ω →ₗ[A] A`, contraction satisfies
`(c.hom c').contract φ f m = c'.contract φ (f m) - f (c.contract φ m)`.
Specializing to `d = KaehlerDifferential.D R A` and `φ = D.liftKaehlerDifferential` yields the
covariant derivative of the Hom connection, its iterated Leibniz formula, and its flatness when `c`
and `c'` are flat.

For `N = A` with the connection `d`, these are the corresponding results for the dual connection
`c.dual` on `Module.Dual A M`, among them Katz's duality identity ([Kat72, (6.0.0.2)]):
`f (c.evalDerivation D m) + c.dual.evalDerivation D f m = D (f m)`.

## Main results

* `TauCeti.ModuleConnection.contract_hom_apply`, `TauCeti.ModuleConnection.contract_dual_apply`:
  contraction formulas for `c.hom c'` and `c.dual` with any `φ : Ω →ₗ[A] A`.
* `TauCeti.ModuleConnection.evalDerivation_hom_apply`,
  `TauCeti.ModuleConnection.evalDerivation_dual_apply`: the covariant derivatives of the Hom and
  dual connections.
* `TauCeti.ModuleConnection.add_evalDerivation_dual_apply`: Katz's dual covariant derivative law
  `f (∇_D m) + (∇^∨_D f) m = D (f m)` ([Kat72, (6.0.0.2)]).
* `TauCeti.ModuleConnection.IsFlat.hom`, `TauCeti.ModuleConnection.IsFlat.dual`: the Hom and dual
  connections of flat connections are flat.
* `TauCeti.ModuleConnection.evalDerivation_pow_apply_hom`,
  `TauCeti.ModuleConnection.iterate_apply_dual`: iterated Leibniz formulas for `∇'_D ^ k (f m)` and
  `D^[k] (f m)`.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. **18** (1972), (6.0.0.2).
-/

public section

open TensorProduct
open scoped KaehlerDifferential

namespace TauCeti.ModuleConnection

section HomContract

variable {R A Ω M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- Contraction of the Hom connection with any `φ : Ω →ₗ[A] A`:
`(c.hom c').contract φ f m = c'.contract φ (f m) - f (c.contract φ m)`. -/
@[simp]
theorem contract_hom_apply [Module.Projective A M] [Module.Finite A M]
    {d : Derivation R A Ω} (c : ModuleConnection d M) (c' : ModuleConnection d N)
    (φ : Ω →ₗ[A] A) (f : M →ₗ[A] N) (m : M) :
    (c.hom c').contract φ f m = c'.contract φ (f m) - f (c.contract φ m) := by
  have h := congrArg (LinearMap.tensorComponent φ) (rTensorHomToHomRTensor_hom c c' f m)
  rw [rTensorHomToHomRTensor_apply_eq_rTensor, LinearMap.tensorComponent_rTensor, map_sub,
    LinearMap.tensorComponent_rTensor] at h
  simpa only [contract_apply, LinearMap.flip_apply, LinearMap.id_apply] using h

end HomContract

section DualContract

variable {R A Ω M : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]

/-- Contraction of the dual connection with any `φ : Ω →ₗ[A] A`:
`c.dual.contract φ f m = φ (d (f m)) - f (c.contract φ m)`. -/
@[simp]
theorem contract_dual_apply [Module.Projective A M] [Module.Finite A M]
    {d : Derivation R A Ω} (c : ModuleConnection d M) (φ : Ω →ₗ[A] A) (f : Module.Dual A M)
    (m : M) :
    c.dual.contract φ f m = φ (d (f m)) - f (c.contract φ m) := by
  rw [dual_def, contract_hom_apply, contract_apply d.moduleConnection]
  simp

end DualContract

section Eval

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]

/-- The covariant derivative of the Hom connection:
`(∇_D f) m = ∇'_D (f m) - f (∇_D m)`. -/
@[simp]
theorem evalDerivation_hom_apply [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (D : Derivation R A A)
    (f : M →ₗ[A] N) (m : M) :
    (c.hom c').evalDerivation D f m = c'.evalDerivation D (f m) - f (c.evalDerivation D m) := by
  simp only [evalDerivation_eq_contract, contract_hom_apply]

/-- Iterated Leibniz formula for the covariant derivative of `f m`, where `f` is a linear map:
`∇'_D ^ k (f m) = ∑ⱼ (k choose j) • (∇_D ^ j f) (∇_D ^ (k - j) m)`. -/
theorem evalDerivation_pow_apply_hom [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (c' : ModuleConnection (KaehlerDifferential.D R A) N) (D : Derivation R A A) (k : ℕ)
    (f : M →ₗ[A] N) (m : M) :
    (c'.evalDerivation D ^ k) (f m) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j) •
          (((c.hom c').evalDerivation D ^ j) f ((c.evalDerivation D ^ (k - j)) m)) := by
  rw [Module.End.pow_apply_of_leibniz (B := fun (f : M →ₗ[A] N) (m : M) ↦ f m)
      (g := (c.hom c').evalDerivation D) (h := c.evalDerivation D)
      (fun f m ↦ by rw [evalDerivation_hom_apply, sub_add_cancel]),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      k.choose i • (((c.hom c').evalDerivation D ^ i) f ((c.evalDerivation D ^ j) m)))]

/-- Explicit evaluation of the dual covariant derivative:
`(c.dual.evalDerivation D f) m = D (f m) - f (c.evalDerivation D m)`. -/
@[simp]
theorem evalDerivation_dual_apply [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (D : Derivation R A A)
    (f : Module.Dual A M) (m : M) :
    c.dual.evalDerivation D f m = D (f m) - f (c.evalDerivation D m) := by
  rw [dual_def, evalDerivation_hom_apply, evalDerivation_moduleConnection, Derivation.coeFn_coe]

/-- **Katz's dual covariant derivative law** ([Kat72, (6.0.0.2)]):
`f (∇_D m) + (∇^∨_D f) m = D (f m)`. -/
theorem add_evalDerivation_dual_apply [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (D : Derivation R A A)
    (f : Module.Dual A M) (m : M) :
    f (c.evalDerivation D m) + c.dual.evalDerivation D f m = D (f m) := by
  rw [evalDerivation_dual_apply, add_sub_cancel]

/-- Iterated Leibniz formula for `D^[k] (f m)` via `c` and `c.dual`. -/
theorem iterate_apply_dual [Module.Projective A M] [Module.Finite A M]
    (c : ModuleConnection (KaehlerDifferential.D R A) M) (D : Derivation R A A) (k : ℕ)
    (f : Module.Dual A M) (m : M) :
    D^[k] (f m) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j) •
          ((c.dual.evalDerivation D ^ j) f ((c.evalDerivation D ^ (k - j)) m)) := by
  rw [dual_def, ← evalDerivation_pow_apply_hom, evalDerivation_moduleConnection,
    pow_apply_eq_iterate, Derivation.coeFn_coe]

end Eval

section Flat

variable {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [Module.Projective A M] [Module.Finite A M]
  {c : ModuleConnection (KaehlerDifferential.D R A) M}

/-- The Hom connection of two flat connections is flat. -/
theorem IsFlat.hom {c' : ModuleConnection (KaehlerDifferential.D R A) N} (hc : c.IsFlat)
    (hc' : c'.IsFlat) : (c.hom c').IsFlat := by
  rw [isFlat_iff]
  intro D E
  refine LinearMap.ext fun f ↦ LinearMap.ext fun m ↦ ?_
  have hm := LinearMap.congr_fun (hc.evalDerivation_lie D E) m
  have hfm := LinearMap.congr_fun (hc'.evalDerivation_lie D E) (f m)
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp] at hm hfm ⊢
  simp only [evalDerivation_hom_apply, hm, hfm, map_sub]
  abel

/-- The dual of a flat connection is flat. -/
theorem IsFlat.dual (hc : c.IsFlat) : c.dual.IsFlat := by
  rw [dual_def]
  exact hc.hom isFlat_moduleConnection

end Flat

end TauCeti.ModuleConnection
