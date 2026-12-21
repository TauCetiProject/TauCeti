/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.Socle
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.StringQuotient
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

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
    h.hasUniqueContinuation.binomialSocleIdeal.comap (Ideal.Quotient.mk I) = stringIdeal I := by
  apply le_antisymm
  · have hl : h.hasUniqueContinuation.binomialSocleIdeal ≤
        RingHom.ker (Ideal.Quotient.factor h.le_stringIdeal) := by
      rw [← Submodule.restrictScalars_le k,
        h.hasUniqueContinuation.restrictScalars_binomialSocleIdeal, binomialSocle_le_iff]
      intro x y hp
      rw [Submodule.restrictScalars_mem, RingHom.mem_ker, Ideal.Quotient.factor_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hp.mem_stringIdeal
    intro x hx
    have hx' := hl (Ideal.mem_comap.mp hx)
    rwa [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hx'
  · refine stringIdeal_le_iff.mpr ⟨?_, ?_⟩
    · intro x hx
      rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr
        (zeroPaths_subset I hx)]
      exact Ideal.zero_mem _
    · intro x y hp
      rw [Ideal.mem_comap, h.hasUniqueContinuation.mem_binomialSocleIdeal]
      exact hp.mk_mem_binomialSocle

/-- The reduction is trivial precisely for string presentations. -/
theorem binomialSocleIdeal_eq_bot_iff :
    h.hasUniqueContinuation.binomialSocleIdeal = ⊥ ↔ IsStringPresentation I := by
  have hb : (⊥ : Ideal (pathAlgebra k Q ⧸ I)).comap (Ideal.Quotient.mk I) = I :=
    Ideal.mk_ker
  rw [← (Ideal.comap_injective_of_surjective (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective).eq_iff, hb, h.comap_binomialSocleIdeal]
  constructor
  · intro he
    exact ⟨h, he ▸ isMonomialIdeal_stringIdeal I⟩
  · intro hs
    exact le_antisymm (hs.isMonomialIdeal.stringIdeal_le le_rfl) h.le_stringIdeal

/-- The kernel of the canonical map from `kQ/I` onto the string algebra
`kQ/stringIdeal I` is the binomial socle ideal. -/
theorem ker_factor_stringIdeal :
    RingHom.ker (Ideal.Quotient.factor h.le_stringIdeal) =
      h.hasUniqueContinuation.binomialSocleIdeal := by
  rw [Ideal.Quotient.factor_ker, ← h.comap_binomialSocleIdeal,
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]

/-- The algebra factor map to the string quotient has kernel the binomial socle ideal. -/
theorem ker_factorₐ_stringIdeal :
    RingHom.ker (Ideal.Quotient.factorₐ k h.le_stringIdeal :
      pathAlgebra k Q ⧸ I →+* pathAlgebra k Q ⧸ stringIdeal I) =
      h.hasUniqueContinuation.binomialSocleIdeal := by
  rw [Ideal.Quotient.coe_factorₐ, h.ker_factor_stringIdeal]

/-- Quotienting by the binomial socle gives the string presentation on the same quiver. -/
noncomputable def stringQuotientEquiv :
    ((pathAlgebra k Q ⧸ I) ⧸ h.hasUniqueContinuation.binomialSocleIdeal) ≃ₐ[k]
      pathAlgebra k Q ⧸ stringIdeal I :=
  (Ideal.quotientEquivAlgOfEq k h.ker_factorₐ_stringIdeal.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := Ideal.Quotient.factorₐ k h.le_stringIdeal)
      (show Function.Surjective (Ideal.Quotient.factorₐ k h.le_stringIdeal) from
        Ideal.Quotient.factor_surjective h.le_stringIdeal))

@[simp]
theorem stringQuotientEquiv_mk (x : pathAlgebra k Q) :
    h.stringQuotientEquiv (Ideal.Quotient.mk _ (Ideal.Quotient.mk I x)) =
      Ideal.Quotient.mk (stringIdeal I) x := by
  rw [stringQuotientEquiv, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk k h.ker_factorₐ_stringIdeal.symm,
    Ideal.quotientKerAlgEquivOfSurjective_mk (f := Ideal.Quotient.factorₐ k h.le_stringIdeal),
    Ideal.Quotient.factorₐ_apply_mk]

@[simp]
theorem stringQuotientEquiv_symm_mk (x : pathAlgebra k Q) :
    h.stringQuotientEquiv.symm (Ideal.Quotient.mk (stringIdeal I) x) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk I x) := by
  rw [AlgEquiv.symm_apply_eq, h.stringQuotientEquiv_mk]

end TauCeti.PathAlgebra.IsSpecialBiserialPresentation
