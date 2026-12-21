/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.TwoSidedIdeal.Quotient

/-!
# Successive quotients by two-sided ideals

For two-sided ideals `I ≤ J`, the third isomorphism theorem identifies the
quotient by the image of `J` in `A ⧸ I` with `A ⧸ J`. Under this equivalence the
two successive images of any two-sided ideal agree with its direct image.
This allows one to pass between the layers of an ideal chain and those of
the corresponding chain in a quotient. The ring need not have an identity.
-/

public section

namespace TwoSidedIdeal.Quotient

variable {A : Type*} [NonUnitalRing A] {I J : TwoSidedIdeal A}

/-- The kernel of the factor map is the image of the larger ideal. -/
@[simp]
theorem ker_factor (h : I ≤ J) :
    TwoSidedIdeal.ker (factor h) = J.map (mk I) := by
  ext x
  obtain ⟨a, rfl⟩ := mk_surjective I x
  rw [mem_ker, factor_mk, eq_zero_iff_mem, ← mem_comap, comap_map_mk, sup_eq_left.mpr h]

/-- The third isomorphism theorem for two-sided ideals. -/
noncomputable def quotientQuotientEquiv (h : I ≤ J) :
    ((A ⧸ I) ⧸ J.map (mk I)) ≃+* (A ⧸ J) := by
  have hz : ∀ a ∈ J.map (mk I), factor h a = 0 := by
    intro a ha
    rwa [← mem_ker, ker_factor]
  exact RingEquiv.ofBijective (lift _ (factor h) hz)
    ⟨lift_injective_of_ker_le hz (ker_factor h).le,
      lift_surjective_of_surjective hz (factor_surjective h)⟩

/-- On representatives, the comparison sends the double quotient map to the single one. -/
@[simp]
theorem quotientQuotientEquiv_mk_mk (h : I ≤ J) (a : A) :
    quotientQuotientEquiv h (mk (J.map (mk I)) (mk I a)) = mk J a := by
  unfold quotientQuotientEquiv
  exact (lift_mk _ _ _ _).trans (factor_mk h a)

/-- The inverse sends the class of a representative to its class in the iterated quotient. -/
@[simp]
theorem quotientQuotientEquiv_symm_mk (h : I ≤ J) (a : A) :
    (quotientQuotientEquiv h).symm (mk J a) = mk (J.map (mk I)) (mk I a) := by
  rw [RingEquiv.symm_apply_eq, quotientQuotientEquiv_mk_mk]

/-- The image of any ideal in the iterated quotient corresponds to its direct image. -/
@[simp]
theorem map_quotientQuotientEquiv (h : I ≤ J) (K : TwoSidedIdeal A) :
    ((K.map (mk I)).map (mk (J.map (mk I)))).map (quotientQuotientEquiv h) =
      K.map (mk J) := by
  apply SetLike.coe_injective
  rw [coe_map_of_surjective (quotientQuotientEquiv h).surjective,
    coe_map_of_surjective (mk_surjective _), coe_map_of_surjective (mk_surjective _),
    coe_map_of_surjective (mk_surjective _), Set.image_image, Set.image_image]
  exact Set.image_congr fun a _ ↦ quotientQuotientEquiv_mk_mk h a

/-- The quotient by the zero two-sided ideal recovers the ring. -/
noncomputable def quotientBotEquiv (A : Type*) [NonUnitalRing A] :
    (A ⧸ (⊥ : TwoSidedIdeal A)) ≃+* A :=
  (RingEquiv.ofBijective (mk (⊥ : TwoSidedIdeal A))
    ⟨(ker_eq_bot _).mp (ker_mk _), mk_surjective _⟩).symm

/-- The inverse of the identification with the zero-ideal quotient is the quotient map. -/
@[simp]
theorem quotientBotEquiv_symm_apply (a : A) :
    (quotientBotEquiv A).symm a = mk ⊥ a :=
  (rfl)

/-- The identification with the zero-ideal quotient recovers each representative. -/
@[simp]
theorem quotientBotEquiv_mk (a : A) : quotientBotEquiv A (mk ⊥ a) = a := by
  rw [← quotientBotEquiv_symm_apply, RingEquiv.apply_symm_apply]

/-- The image of an ideal in the quotient by zero corresponds to the original ideal. -/
@[simp]
theorem map_quotientBotEquiv (K : TwoSidedIdeal A) :
    (K.map (mk ⊥)).map (quotientBotEquiv A) = K := by
  apply SetLike.coe_injective
  rw [coe_map_of_surjective (quotientBotEquiv A).surjective,
    coe_map_of_surjective (mk_surjective _), Set.image_image]
  simp

/-- Under the canonical quotient isomorphism, the opposite of the image of an ideal
is the image of the opposite ideal. -/
theorem map_opEquiv_op_map_mk
    (I J : TwoSidedIdeal A) :
    (J.map (mk I)).op.map (opEquiv I) = J.op.map (mk I.op) := by
  ext x
  rw [mem_map_iff_of_surjective (opEquiv I).surjective,
    mem_map_iff_of_surjective (mk_surjective I.op)]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hba⟩ := (mem_map_iff_of_surjective (mk_surjective I)).mp
      (mem_op_iff.mp ha)
    exact ⟨MulOpposite.op b, mem_op_iff.mpr hb, by rw [← opEquiv_op_mk, hba, MulOpposite.op_unop]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨MulOpposite.op (mk I a.unop), mem_op_iff.mpr
      ((mem_map_iff_of_surjective (mk_surjective I)).mpr ⟨a.unop, mem_op_iff.mp ha, rfl⟩),
      by rw [opEquiv_op_mk, MulOpposite.op_unop]⟩

end TwoSidedIdeal.Quotient
