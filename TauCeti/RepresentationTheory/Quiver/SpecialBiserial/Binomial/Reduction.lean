/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.Socle
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.StringQuotient

/-!
# Reduction to a string algebra

The map from the special biserial algebra to the string algebra on the same
quiver kills exactly the binomial socle ideal. The resulting algebra equivalence
respects the images of all paths. See Assem, Bustamante and Le Meur,
*Special biserial algebras with no outer derivations*, §1.
-/

public section

namespace TauCeti.PathAlgebra.IsSpecialBiserialPresentation

universe u v w

variable {k : Type w} [Field k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (h : IsSpecialBiserialPresentation I)

/-- The string relations pull back from the ideal spanned by the binomial path classes. -/
theorem comap_binomialSocleIdeal :
    h.binomialSocleIdeal.comap (Ideal.Quotient.mk I) = stringIdeal I := by
  apply le_antisymm
  · intro x hx
    have hl : h.binomialSocleIdeal ≤
        RingHom.ker (Ideal.Quotient.factor h.le_stringIdeal) := by
      rw [← Submodule.restrictScalars_le k, h.restrictScalars_binomialSocleIdeal,
        binomialSocle, Submodule.span_le]
      rintro _ ⟨u, v, huv, rfl⟩
      exact Ideal.Quotient.eq_zero_iff_mem.mpr huv.mem_stringIdeal
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hl (Ideal.mem_comap.mp hx))
  · let J := h.binomialSocleIdeal.comap (Ideal.Quotient.mk I)
    apply le_trans (TwoSidedIdeal.asIdeal.monotone (TwoSidedIdeal.span_le.mpr ?_))
      (Ideal.asIdeal_toTwoSided J).le
    rintro x (⟨hx, _⟩ | ⟨y, hp⟩)
    · apply Ideal.mem_toTwoSided.mpr
      exact Ideal.mem_comap.mpr ((Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸
        h.binomialSocleIdeal.zero_mem)
    · exact Ideal.mem_toTwoSided.mpr (Ideal.mem_comap.mpr
        (h.mem_binomialSocleIdeal.mpr hp.mk_mem_binomialSocle))

/-- The reduction is trivial precisely for string presentations. -/
theorem binomialSocleIdeal_eq_bot_iff :
    h.binomialSocleIdeal = ⊥ ↔ IsStringPresentation I := by
  have hb : (⊥ : Ideal (pathAlgebra k Q ⧸ I)).comap (Ideal.Quotient.mk I) = I :=
    Ideal.mk_ker
  rw [← (Ideal.comap_injective_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective).eq_iff, hb, h.comap_binomialSocleIdeal]
  constructor
  · intro he
    exact ⟨h, he ▸ isMonomialIdeal_stringIdeal I⟩
  · intro hs
    exact le_antisymm (hs.isMonomialIdeal.stringIdeal_le le_rfl) h.le_stringIdeal

/-- The kernel of the canonical map to the string algebra. -/
theorem ker_factor_stringIdeal :
    RingHom.ker (Ideal.Quotient.factor h.le_stringIdeal) = h.binomialSocleIdeal := by
  ext z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk (stringIdeal I) x = 0 ↔
    x ∈ h.binomialSocleIdeal.comap (Ideal.Quotient.mk I)
  rw [h.comap_binomialSocleIdeal, Ideal.Quotient.eq_zero_iff_mem]

/-- Quotienting by the binomial socle gives the string presentation on the same quiver. -/
noncomputable def stringQuotientEquiv :
    ((pathAlgebra k Q ⧸ I) ⧸ h.binomialSocleIdeal) ≃ₐ[k] pathAlgebra k Q ⧸ stringIdeal I :=
  (Ideal.quotientEquivAlgOfEq k h.ker_factor_stringIdeal.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Ideal.Quotient.factorₐ k h.le_stringIdeal)
      (by
        intro z
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
        exact ⟨Ideal.Quotient.mk I x, rfl⟩))

@[simp]
theorem stringQuotientEquiv_mk (x : pathAlgebra k Q) :
    h.stringQuotientEquiv (Ideal.Quotient.mk _ (Ideal.Quotient.mk I x)) =
      Ideal.Quotient.mk (stringIdeal I) x := by
  rfl

end TauCeti.PathAlgebra.IsSpecialBiserialPresentation
