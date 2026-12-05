/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.RingTheory.Trace.Regular
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Basis.MulOpposite

/-!
# Regular traces on the opposite algebra

The nondegenerate regular trace pairing identifies right multiplication with the transpose of
left multiplication. Consequently the opposite algebra has the same regular trace form. This is
the discriminant comparison used in the last paragraph of §3 of Masser and Wüstholz,
*Factorization estimates for abelian varieties*. For the same reason right multiplication by an
element has its regular norm as determinant, which computes the index of a sublattice `O * a` in
a lattice.
-/

public section

open LinearMap MulOpposite

namespace Algebra

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]

/-- Left multiplication on the opposite algebra has the same trace as left multiplication on the
original algebra when the regular trace form is nondegenerate. -/
@[simp↓]
theorem trace_lmul_op (hB : (regularTraceForm K A).Nondegenerate) (a : A) :
    LinearMap.trace K Aᵐᵒᵖ (lmul K Aᵐᵒᵖ (op a)) = LinearMap.trace K A (lmul K A a) := by
  let e := (regularTraceForm K A).toDual hB
  let eop := (opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ).symm.trans e
  have heop (x : Aᵐᵒᵖ) : eop x = e (unop x) := by simp [eop]
  -- The regular trace pairs right multiplication with left multiplication by associativity.
  have hadj (x y : A) : e (x * a) y = e x (a * y) := by
    simp [e, BilinForm.toDual_def hB, mul_assoc]
  have hc : eop.conj (lmul K Aᵐᵒᵖ (op a)) = Module.Dual.transpose (lmul K A a) := by
    ext f y
    obtain ⟨x, rfl⟩ := eop.surjective f
    rw [LinearEquiv.conj_apply_apply, eop.symm_apply_apply]
    simpa [heop, Module.Dual.transpose_apply, Algebra.coe_lmul_eq_mul, mul_apply', unop_mul]
      using hadj (unop x) y
  rw [← trace_conj' _ eop, hc, trace_transpose']

/-- Passing to the opposite algebra preserves the regular trace form. -/
@[simp high]
theorem regularTraceForm_op (hB : (regularTraceForm K A).Nondegenerate) (x y : A) :
    regularTraceForm K Aᵐᵒᵖ (op x) (op y) = regularTraceForm K A x y := by
  rw [regularTraceForm_apply, ← op_mul, trace_lmul_op hB,
    ← regularTraceForm_apply]
  exact (regularTraceForm_isSymm K A).eq y x

/-- Right multiplication has the regular norm as determinant when the regular trace form is
nondegenerate. -/
theorem det_mulRight (hB : (regularTraceForm K A).Nondegenerate) (a : A) :
    LinearMap.det (LinearMap.mulRight K a) = Algebra.norm K a := by
  let e := (regularTraceForm K A).toDual hB
  -- The regular trace pairs right multiplication with left multiplication by associativity.
  have hc : e.conj (LinearMap.mulRight K a) = (lmul K A a).dualMap := by
    ext f y
    obtain ⟨x, rfl⟩ := e.surjective f
    simp [e, BilinForm.toDual_def hB, LinearEquiv.conj_apply, mul_assoc]
  -- `e.conj f` is `e ∘ₗ f ∘ₗ e.symm` by `LinearEquiv.conj_apply`, the form of `det_conj`.
  calc LinearMap.det (LinearMap.mulRight K a)
      = LinearMap.det (e.conj (LinearMap.mulRight K a)) := (LinearMap.det_conj _ e).symm
    _ = Algebra.norm K a := by rw [hc, LinearMap.det_dualMap, Algebra.norm_apply]

end Algebra
