/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
public import TauCeti.RepresentationTheory.HeckeAlgebra.FiniteConvolution
public import TauCeti.RingTheory.Idempotents.Hom

/-!
# The finite Hecke function algebra as a group-algebra corner

When the subgroup order is nonzero in the coefficient field, the Hecke function algebra
is isomorphic to the subgroup-average corner, with coefficients given by the Hecke
function divided by the subgroup order. If the group order is nonzero, this is also
the probability-normalized function divided by the group order. Right multiplication
by the corner element on the subgroup-average left ideal then gives probability convolution.

The group-algebra convention is that of I. G. Macdonald, *Symmetric Functions and Hall
Polynomials*, second edition, Chapter VII, §1.
-/

public section

open scoped MonoidAlgebra
open TauCeti

/-- The subgroup-average corner in the group algebra consists of elements with bi-invariant
coefficients, provided the subgroup order is nonzero. -/
theorem TauCeti.mem_corner_groupAlgebraSubgroupAverage_iff {A G : Type*} [Field A] [Group G]
    {K : Subgroup G} [Fintype K] {a : A[G]} (hK : (Nat.card K : A) ≠ 0) :
    a ∈ Subsemigroup.corner (groupAlgebraSubgroupAverage A K) ↔ K.IsHeckeFunction a.coeff := by
  classical
  let e := groupAlgebraSubgroupAverage A K
  rw [Subsemigroup.mem_corner_iff (isIdempotentElem_groupAlgebraSubgroupAverage A K)]
  constructor
  · rintro ⟨hl, hr⟩
    have hright := (mem_span_groupAlgebraSubgroupAverage_iff hK).mp
      ((mem_span_singleton_iff_mul_eq_self
        (isIdempotentElem_groupAlgebraSubgroupAverage A K)).mpr hr)
    refine Subgroup.isHeckeFunction_iff.mpr ⟨?_, fun x k hk ↦ ⟨?_, ?_⟩⟩
    · have hq (q : G ⧸ K) : a.coeff q.out ≠ 0 → q ∈ a.coeff.support.image QuotientGroup.mk :=
        fun h ↦ QuotientGroup.out_eq' q ▸
          Finset.mem_image_of_mem QuotientGroup.mk (Finsupp.mem_support_iff.2 h)
      exact (a.coeff.support.image QuotientGroup.mk).finite_toSet.subset fun q h ↦ hq q h
    · have h : MonoidAlgebra.single k 1 * a = a := by
        calc
          _ = MonoidAlgebra.single k 1 * (e * a) := congrArg _ hl.symm
          _ = a := by rw [← mul_assoc, single_mul_groupAlgebraSubgroupAverage A K ⟨k, hk⟩, hl]
      simpa using (congrArg (fun z : A[G] ↦ z.coeff (k * x)) h).symm
    · exact hright x k hk
  · intro ha
    have hleft (k : K) : MonoidAlgebra.single (k : G) 1 * a = a := by
      ext x
      simp [ha.mul_left x (K.inv_mem k.property)]
    constructor
    · exact groupAlgebraSubgroupAverage_mul_of_forall_single_mul hK hleft
    · exact (mem_span_singleton_iff_mul_eq_self
        (isIdempotentElem_groupAlgebraSubgroupAverage A K)).mp
        ((mem_span_groupAlgebraSubgroupAverage_iff hK).mpr fun x _ hk ↦ ha.mul_right x hk)

namespace Subgroup.HeckeFunctionAlgebra

variable {A G : Type*} [Field A] [Group G] {K : Subgroup G} [Fintype K]

section Finite

variable [Finite G]

private noncomputable def cornerOfHeckeFunction (hK : (Nat.card K : A) ≠ 0)
    (f : K.HeckeFunctionAlgebra A) :
    (isIdempotentElem_groupAlgebraSubgroupAverage A K).Corner :=
  ⟨MonoidAlgebra.ofCoeff
    ((Finsupp.linearEquivFunOnFinite A A G).symm ((Nat.card K : A)⁻¹ • ⇑f)),
    (mem_corner_groupAlgebraSubgroupAverage_iff hK).mpr <| by
      simpa only [MonoidAlgebra.coeff_ofCoeff, Finsupp.linearEquivFunOnFinite_symm_apply]
        using f.isHeckeFunction.smul (Nat.card K : A)⁻¹⟩

private theorem cornerOfHeckeFunction_coeff (hK : (Nat.card K : A) ≠ 0)
    (f : K.HeckeFunctionAlgebra A) :
    (cornerOfHeckeFunction hK f).val.coeff = (Nat.card K : A)⁻¹ • ⇑f := by
  simp only [cornerOfHeckeFunction, MonoidAlgebra.coeff_ofCoeff,
    Finsupp.linearEquivFunOnFinite_symm_apply]

/-- When the subgroup order is nonzero in `A`, the Hecke function algebra is
`A`-algebra isomorphic to the subgroup-average corner `e_K A[G] e_K`.
A Hecke function `f` maps to the corner element with coefficients `|K|⁻¹ f x`. -/
noncomputable def toGroupAlgebraCornerAlgEquiv (hK : (Nat.card K : A) ≠ 0) :
    K.HeckeFunctionAlgebra A ≃ₐ[A]
      (isIdempotentElem_groupAlgebraSubgroupAverage A K).Corner := by
  let d : A := (Nat.card K : A)
  have hd : d ≠ 0 := hK
  have hto (f : K.HeckeFunctionAlgebra A) (x : G) :
      (cornerOfHeckeFunction hK f).val.coeff x = d⁻¹ * f x :=
    congrFun (cornerOfHeckeFunction_coeff hK f) x
  refine AlgEquiv.ofLinearEquiv
    { toFun := cornerOfHeckeFunction hK
      invFun := fun a ↦ ⟨d • (a.val : A[G]).coeff,
        ((mem_corner_groupAlgebraSubgroupAverage_iff hK).mp a.property).smul d⟩
      left_inv := fun f ↦ ext fun x ↦ by
        simp only [coe_mk, Pi.smul_apply, smul_eq_mul, hto, mul_inv_cancel_left₀ hd]
      right_inv := fun a ↦ Subtype.ext <| by
        ext x
        simp only [hto, coe_mk, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hd]
      map_add' := fun f g ↦ Subtype.ext <| by
        rw [IsIdempotentElem.Corner.val_add]
        ext x
        simp [hto, mul_add]
      map_smul' := fun c f ↦ Subtype.ext <| by
        rw [IsIdempotentElem.Corner.val_smul]
        ext x
        simp [hto, mul_left_comm] } ?_
  intro f g
  -- The multiplication obligation uses the forward map supplied to `AlgEquiv.ofLinearEquiv`.
  change cornerOfHeckeFunction hK (f * g) =
    cornerOfHeckeFunction hK f * cornerOfHeckeFunction hK g
  let : Fintype G := Fintype.ofFinite G
  refine Subtype.ext (MonoidAlgebra.coeff_injective <| Finsupp.ext fun x ↦ ?_)
  rw [IsIdempotentElem.Corner.val_mul, hto, MonoidAlgebra.coeff_mul_eq_countingConvolution,
    cornerOfHeckeFunction_coeff, cornerOfHeckeFunction_coeff, countingConvolution_smul_left,
    countingConvolution_smul_right,
    f.isHeckeFunction.countingConvolution_eq_natCast_smul_heckeConv g.isHeckeFunction]
  simp only [Pi.smul_apply, smul_eq_mul, coe_mul]
  rw [inv_mul_cancel_left₀ hK]

/-- The coefficient in the corner is the value of the Hecke function divided by the
subgroup order. -/
@[simp] theorem toGroupAlgebraCornerAlgEquiv_coeff (hK : (Nat.card K : A) ≠ 0)
    (f : K.HeckeFunctionAlgebra A) (x : G) :
    (toGroupAlgebraCornerAlgEquiv hK f).val.coeff x = (Nat.card K : A)⁻¹ * f x := by
  rw [toGroupAlgebraCornerAlgEquiv, AlgEquiv.ofLinearEquiv_apply]
  exact congrFun (cornerOfHeckeFunction_coeff hK f) x

/-- Recover the value of the Hecke function by multiplying a corner coefficient by the
subgroup order. -/
@[simp] theorem toGroupAlgebraCornerAlgEquiv_symm_apply (hK : (Nat.card K : A) ≠ 0)
    (a : (isIdempotentElem_groupAlgebraSubgroupAverage A K).Corner) (x : G) :
    (toGroupAlgebraCornerAlgEquiv hK).symm a x = (Nat.card K : A) * a.val.coeff x := by
  obtain ⟨f, rfl⟩ := (toGroupAlgebraCornerAlgEquiv hK).surjective a
  rw [AlgEquiv.symm_apply_apply, toGroupAlgebraCornerAlgEquiv_coeff, mul_inv_cancel_left₀ hK]

end Finite

variable [Fintype G]

/-- When the group order is nonzero in the coefficient field, the corner coefficient
is the normalized function value divided by the group order. -/
theorem toGroupAlgebraCornerAlgEquiv_coeff_eq_inv_card_mul_toNormalizedFunction
    (hG : (Fintype.card G : A) ≠ 0)
    (f : K.HeckeFunctionAlgebra A) (x : G) :
    (toGroupAlgebraCornerAlgEquiv
        (K.natCast_card_ne_zero_of_natCast_card_ne_zero
          (by simpa only [Nat.card_eq_fintype_card] using hG)) f).val.coeff x =
      (Fintype.card G : A)⁻¹ * f.toNormalizedFunction x := by
  simp only [toGroupAlgebraCornerAlgEquiv_coeff, toNormalizedFunction_apply, div_eq_mul_inv,
    mul_assoc, inv_mul_cancel_left₀ hG]

/-- When the group order is nonzero in the coefficient field, right multiplication
by the corner element is probability convolution of the input ideal element's coefficients
with the normalized Hecke function. -/
theorem coeff_endSpanSingletonRingEquiv_symm_eq_probabilityConvolution
    (hG : (Fintype.card G : A) ≠ 0)
    (f : K.HeckeFunctionAlgebra A)
    (v : (Ideal.span {groupAlgebraSubgroupAverage A K} : Ideal A[G])) (x : G) :
    (((isIdempotentElem_groupAlgebraSubgroupAverage A K).endSpanSingletonRingEquiv.symm
        (toGroupAlgebraCornerAlgEquiv
        (K.natCast_card_ne_zero_of_natCast_card_ne_zero
          (by simpa only [Nat.card_eq_fintype_card] using hG)) f)).unop v : A[G]).coeff x =
      probabilityConvolution (v : A[G]).coeff f.toNormalizedFunction x := by
  rw [IsIdempotentElem.coe_unop_endSpanSingletonRingEquiv_symm_apply,
    MonoidAlgebra.coeff_mul_eq_countingConvolution,
    probabilityConvolution_eq_inv_card_smul_countingConvolution, ← countingConvolution_smul_right]
  exact congrArg (fun g ↦ countingConvolution (v : A[G]).coeff g x) <|
    funext fun y ↦ toGroupAlgebraCornerAlgEquiv_coeff_eq_inv_card_mul_toNormalizedFunction hG f y

end Subgroup.HeckeFunctionAlgebra
