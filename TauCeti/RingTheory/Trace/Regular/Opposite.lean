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
import TauCeti.LinearAlgebra.SesquilinearForm.AdjointPair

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

/-- The isomorphism of `A` with its dual given by a nondegenerate regular trace form conjugates
right multiplication by `a` to the transpose of left multiplication by `a`. -/
theorem regularTraceForm_toDual_conj_mulRight (hB : (regularTraceForm K A).Nondegenerate)
    (a : A) :
    ((regularTraceForm K A).toDual hB).conj (mulRight K a) =
      Module.Dual.transpose (lmul K A a) := by
  -- The regular trace pairs left multiplication with right multiplication by associativity.
  have h : IsAdjointPair (regularTraceForm K A).flip (regularTraceForm K A).flip (lmul K A a)
      (mulRight K a) := fun x y => by simp [mul_assoc]
  rw [← dualMap_def]
  -- `conj_toDual_flip` is stated for the double flip of `(regularTraceForm K A).flip`.
  convert h.conj_toDual_flip hB.flip using 4
  exact (flip_flip (regularTraceForm K A)).symm

/-- Left multiplication on the opposite algebra has the same trace as left multiplication on the
original algebra when the regular trace form is nondegenerate. -/
@[simp↓]
theorem trace_lmul_op (hB : (regularTraceForm K A).Nondegenerate) (a : A) :
    LinearMap.trace K Aᵐᵒᵖ (lmul K Aᵐᵒᵖ (op a)) = LinearMap.trace K A (lmul K A a) := by
  have h : (opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ).symm.conj (lmul K Aᵐᵒᵖ (op a)) = mulRight K a := by
    ext x
    simp [LinearEquiv.conj_apply]
  rw [← trace_conj' _ (opLinearEquiv K : A ≃ₗ[K] Aᵐᵒᵖ).symm, h,
    ← trace_conj' _ ((regularTraceForm K A).toDual hB), regularTraceForm_toDual_conj_mulRight,
    trace_transpose']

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
  -- `e.conj f` is `e ∘ₗ f ∘ₗ e.symm` by `LinearEquiv.conj_apply`, the form of `det_conj`.
  calc LinearMap.det (LinearMap.mulRight K a)
      = LinearMap.det (((regularTraceForm K A).toDual hB).conj (LinearMap.mulRight K a)) :=
        (LinearMap.det_conj (LinearMap.mulRight K a) ((regularTraceForm K A).toDual hB)).symm
    _ = Algebra.norm K a := by
      rw [regularTraceForm_toDual_conj_mulRight, ← LinearMap.dualMap_def, LinearMap.det_dualMap,
        Algebra.norm_apply]

end Algebra
