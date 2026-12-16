/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.FiniteConvolution
public import TauCeti.RepresentationTheory.HeckeAlgebra.Level

/-!
# Right convolution on the finite coset permutation representation

If the group order is nonzero in the coefficient field, the Hecke operator on the
coset permutation representation acts by normalized convolution.
-/

public section

open scoped MonoidAlgebra
open TauCeti

namespace Subgroup.HeckeFunctionAlgebra

variable {G : Type*} [Group G] {K : Subgroup G}

/-- When the group order is nonzero in `k`, the operator `toRightConvolutionAlgEquiv f`
acts by normalized convolution of the coset-constant lift of the input with
`f.toNormalizedFunction`. -/
theorem coeff_unop_toRightConvolutionAlgEquiv_apply_eq_normalizedConvolution {k : Type*}
    [Field k] [Fintype G]
    (hG : (Fintype.card G : k) ≠ 0) (f : K.HeckeFunctionAlgebra k) (v : k[G ⧸ K]) (x : G) :
    ((toRightConvolutionAlgEquiv f).unop v).coeff (x : G ⧸ K) =
      normalizedConvolution (fun y : G ↦ v.coeff (y : G ⧸ K)) f.toNormalizedFunction x := by
  have hK := K.natCast_card_ne_zero_of_natCast_fintypeCard_group_ne_zero hG
  rw [coeff_unop_toRightConvolutionAlgEquiv_apply,
    heckeConv_cosetCoeff_eq_ringInverse_card_mul_countingConvolution hK.isUnit,
    normalizedConvolution_toNormalizedFunction_apply hG, Ring.inverse_eq_inv]

end Subgroup.HeckeFunctionAlgebra
