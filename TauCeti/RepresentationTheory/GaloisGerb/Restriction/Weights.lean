/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Restriction.Basic
public import TauCeti.RepresentationTheory.GaloisGerb.Weight.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Weights under restriction of gerb representations

For a morphism of extensions over the same Galois group that induces the dual of a
character map on bands, `GroupExtension.GerbRep.weights_restrict` computes the weights
of the pullback. Weights with the same image contribute their combined multiplicity.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §2.8, p. 9 and §7.3, p. 31.
-/

public section

open Module TauCeti

namespace GroupExtension.GerbRep

variable {F K X Y E D : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup X] [AddCommGroup Y] [Group E] [Group D] [DecidableEq X] [DecidableEq Y]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    {T : GroupExtension (Multiplicative Y →* Kˣ) D (K ≃ₐ[F] K)}
    {ρ : Representation ℤ (K ≃ₐ[F] K) X} {τ : Representation ℤ (K ≃ₐ[F] K) Y}

-- As for weights_tensorProduct, keep count_weights as the simp rule for multiplicities.
/-- If `φ` preserves the Galois quotient and induces the dual of `f` on bands,
restriction maps the weight multiset along `f`, even when `f` identifies weights. -/
theorem weights_restrict (V : GerbRep T τ) (f : Representation.IntertwiningMap τ ρ)
    (φ : E →* D) (hq : ∀ a, T.rightHom (φ a) = S.rightHom a)
    (hb : ∀ d, φ (S.inl d) = T.inl (d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative)) :
    (V.restrict f φ hq hb).weights = V.weights.map f := by
  apply Multiset.ext.mpr
  intro x
  rw [count_weights, restrict_piece, coarsenGrading_apply, iSup_subtype']
  -- Restriction preserves the carrier definitionally. After restrict_piece, rw cannot
  -- match the two equivariant module carriers at its default transparency.
  refine (finrank_iSup_eq_finsum_finrank_of_iSupIndep
    (V := fun y : {y // f y = x} ↦ V.grading.piece y)
    (V.grading.isInternal.submodule_iSupIndep.comp Subtype.val_injective)).trans ?_
  rw [Multiset.count_map, finsum_subtype_eq_finsum_cond
    (f := fun y ↦ finrank K (V.grading.piece y)) (fun y ↦ f y = x)]
  refine Eq.trans ?_ (Multiset.finsum_count_eq_card (R := ℕ) _)
  simp only [finsum_eq_if, Nat.cast_id, Multiset.count_filter, count_weights, eq_comm]

end GroupExtension.GerbRep
