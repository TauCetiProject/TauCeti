/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
public import TauCeti.RepresentationTheory.HeckeAlgebra.FiniteConvolution
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-!
# The finite Hecke function algebra as a group-algebra corner

When the subgroup order is a unit of the commutative coefficient semiring, the Hecke function
algebra is isomorphic to the subgroup-average corner, with coefficients given by the Hecke
function divided by the subgroup order. This covers a `p`-group `K` and every coefficient ring in
which `p` is invertible, such as `ℤ[1/p]`. Over a semifield in which the group order is nonzero,
the coefficients are also the normalized function divided by the group order.

The group-algebra convention is that of I. G. Macdonald, *Symmetric Functions and Hall
Polynomials*, second edition, Chapter VII, §1.
-/

public section

open scoped MonoidAlgebra
open TauCeti

/-- The subgroup-average corner in the group algebra consists of elements with bi-invariant
coefficients, provided the subgroup order is a unit. -/
theorem TauCeti.mem_corner_groupAlgebraSubgroupAverage_iff {A G : Type*} [CommSemiring A]
    [Group G] {K : Subgroup G} [Fintype K] {a : A[G]} (hK : IsUnit (Nat.card K : A)) :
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

section CommSemiring

variable {A G : Type*} [CommSemiring A] [Group G] {K : Subgroup G}

private theorem coeff_mul_eq_ringInverse_card_mul_countingConvolution [Fintype G]
    (a : A[G]) {b : A[G]} (f : K.HeckeFunctionAlgebra A)
    (hb : (b.coeff : G → A) = Ring.inverse (Nat.card K : A) • ⇑f) (x : G) :
    (a * b).coeff x =
      Ring.inverse (Nat.card K : A) * countingConvolution a.coeff f x := by
  rw [MonoidAlgebra.coeff_mul_eq_countingConvolution, hb,
    countingConvolution_smul_right, Pi.smul_apply, smul_eq_mul]

variable [Fintype K]

section Finite

variable [Finite G]

private noncomputable def cornerOfHeckeFunction (hK : IsUnit (Nat.card K : A))
    (f : K.HeckeFunctionAlgebra A) :
    (isIdempotentElem_groupAlgebraSubgroupAverage A K).Corner :=
  ⟨MonoidAlgebra.ofCoeff
    ((Finsupp.linearEquivFunOnFinite A A G).symm (Ring.inverse (Nat.card K : A) • ⇑f)),
    (mem_corner_groupAlgebraSubgroupAverage_iff hK).mpr <| by
      simpa only [MonoidAlgebra.coeff_ofCoeff, Finsupp.linearEquivFunOnFinite_symm_apply]
        using f.isHeckeFunction.smul (Ring.inverse (Nat.card K : A))⟩

private theorem cornerOfHeckeFunction_coeff (hK : IsUnit (Nat.card K : A))
    (f : K.HeckeFunctionAlgebra A) :
    (cornerOfHeckeFunction hK f).val.coeff = Ring.inverse (Nat.card K : A) • ⇑f := by
  simp only [cornerOfHeckeFunction, MonoidAlgebra.coeff_ofCoeff,
    Finsupp.linearEquivFunOnFinite_symm_apply]

/-- When the subgroup order is a unit of `A`, the Hecke function algebra is
`A`-algebra isomorphic to the subgroup-average corner `e_K A[G] e_K`.
A Hecke function `f` maps to the corner element with coefficients `|K|⁻¹ f x`. -/
noncomputable def toGroupAlgebraCornerAlgEquiv (hK : IsUnit (Nat.card K : A)) :
    K.HeckeFunctionAlgebra A ≃ₐ[A]
      (isIdempotentElem_groupAlgebraSubgroupAverage A K).Corner := by
  have hto (f : K.HeckeFunctionAlgebra A) (x : G) :
      (cornerOfHeckeFunction hK f).val.coeff x = Ring.inverse (Nat.card K : A) * f x :=
    congrFun (cornerOfHeckeFunction_coeff hK f) x
  refine
    { toFun := cornerOfHeckeFunction hK
      invFun := fun a ↦ ⟨(Nat.card K : A) • (a.val : A[G]).coeff,
        ((mem_corner_groupAlgebraSubgroupAverage_iff hK).mp a.property).smul _⟩
      left_inv := fun f ↦ ext fun x ↦ by
        simp only [coe_mk, Pi.smul_apply, smul_eq_mul, hto, Ring.mul_inverse_cancel_left _ _ hK]
      right_inv := fun a ↦ Subtype.ext <| by
        ext x
        simp only [hto, coe_mk, Pi.smul_apply, smul_eq_mul, Ring.inverse_mul_cancel_left _ _ hK]
      map_add' := fun f g ↦ Subtype.ext <| by
        rw [IsIdempotentElem.Corner.val_add]
        ext x
        simp [hto, mul_add]
      map_smul' := fun c f ↦ Subtype.ext <| by
        rw [IsIdempotentElem.Corner.val_smul]
        ext x
        simp [hto, mul_left_comm]
      map_mul' := ?_ }
  intro f g
  let : Fintype G := Fintype.ofFinite G
  refine Subtype.ext (MonoidAlgebra.coeff_injective <| Finsupp.ext fun x ↦ ?_)
  rw [IsIdempotentElem.Corner.val_mul, hto,
    coeff_mul_eq_ringInverse_card_mul_countingConvolution _ g (cornerOfHeckeFunction_coeff hK g),
    cornerOfHeckeFunction_coeff, countingConvolution_smul_left,
    f.isHeckeFunction.countingConvolution_eq_natCast_card_smul_heckeConv g.isHeckeFunction]
  simp only [Pi.smul_apply, smul_eq_mul, coe_mul, Ring.inverse_mul_cancel_left _ _ hK]

/-- The coefficient in the corner is the value of the Hecke function scaled by `Ring.inverse` of
the subgroup order. -/
@[simp] theorem coeff_toGroupAlgebraCornerAlgEquiv (hK : IsUnit (Nat.card K : A))
    (f : K.HeckeFunctionAlgebra A) (x : G) :
    (toGroupAlgebraCornerAlgEquiv hK f).val.coeff x = Ring.inverse (Nat.card K : A) * f x := by
  simp [toGroupAlgebraCornerAlgEquiv, cornerOfHeckeFunction_coeff]

/-- Recover the value of the Hecke function by multiplying a corner coefficient by the
subgroup order. -/
@[simp] theorem toGroupAlgebraCornerAlgEquiv_symm_apply (hK : IsUnit (Nat.card K : A))
    (a : (isIdempotentElem_groupAlgebraSubgroupAverage A K).Corner) (x : G) :
    (toGroupAlgebraCornerAlgEquiv hK).symm a x = (Nat.card K : A) * a.val.coeff x := by
  obtain ⟨f, rfl⟩ := (toGroupAlgebraCornerAlgEquiv hK).surjective a
  rw [AlgEquiv.symm_apply_apply, coeff_toGroupAlgebraCornerAlgEquiv,
    Ring.mul_inverse_cancel_left _ _ hK]

end Finite

/-- The coefficient of right multiplication by a Hecke corner element is counting
convolution scaled by `Ring.inverse` of the subgroup order. -/
theorem coeff_mul_toGroupAlgebraCornerAlgEquiv [Fintype G] (hK : IsUnit (Nat.card K : A))
    (a : A[G]) (f : K.HeckeFunctionAlgebra A) (x : G) :
    (a * (toGroupAlgebraCornerAlgEquiv hK f).val).coeff x =
      Ring.inverse (Nat.card K : A) * countingConvolution a.coeff f x := by
  exact coeff_mul_eq_ringInverse_card_mul_countingConvolution a f
    (funext (coeff_toGroupAlgebraCornerAlgEquiv hK f)) x

end CommSemiring

/-- When the group order is nonzero in the coefficient semifield, the corner coefficient
is the normalized function value divided by the group order. -/
theorem coeff_toGroupAlgebraCornerAlgEquiv_eq_inv_card_mul_toNormalizedFunction
    {A G : Type*} [Semifield A] [Group G] {K : Subgroup G} [Fintype K] [Fintype G]
    (hG : (Fintype.card G : A) ≠ 0)
    (f : K.HeckeFunctionAlgebra A) (x : G) :
    (toGroupAlgebraCornerAlgEquiv
        (K.natCast_card_ne_zero_of_natCast_fintypeCard_group_ne_zero hG).isUnit f).val.coeff x =
      (Fintype.card G : A)⁻¹ * f.toNormalizedFunction x := by
  simp only [coeff_toGroupAlgebraCornerAlgEquiv, Ring.inverse_eq_inv, toNormalizedFunction_apply,
    div_eq_mul_inv, mul_assoc, inv_mul_cancel_left₀ hG]

end Subgroup.HeckeFunctionAlgebra
