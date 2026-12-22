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

/-- The comparison composed with the second quotient map is the factor map. -/
@[simp]
theorem quotientQuotientEquiv_mk (h : I ≤ J) (x : A ⧸ I) :
    quotientQuotientEquiv h (mk (J.map (mk I)) x) = factor h x := by
  unfold quotientQuotientEquiv
  exact (RingEquiv.ofBijective_apply _ _ _).trans (lift_mk _ _ _ _)

/-- On representatives, the comparison sends the double quotient map to the single one. -/
theorem quotientQuotientEquiv_mk_mk (h : I ≤ J) (a : A) :
    quotientQuotientEquiv h (mk (J.map (mk I)) (mk I a)) = mk J a := by
  rw [quotientQuotientEquiv_mk, factor_mk]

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

end TwoSidedIdeal.Quotient
