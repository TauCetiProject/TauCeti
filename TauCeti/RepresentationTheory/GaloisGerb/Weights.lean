/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Basic
public import Mathlib.Data.Finsupp.Multiset
import TauCeti.LinearAlgebra.Basis.Semilinear
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Weights of a gerb representation

The multiplicity of a weight is the dimension of its homogeneous piece.
A lift of a field automorphism transports the pieces semilinearly.
-/

public section

open Module

namespace GroupExtension.GerbRep

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S rho)

/-- The weights of a gerb representation, repeated according to their dimensions. -/
noncomputable def weights : Multiset X :=
  (Finsupp.ofSupportFinite (fun x ↦ finrank K (V.grading.piece x)) (by
    apply V.grading.finite_piece_ne_bot.subset
    intro x hx h
    exact hx (Submodule.finrank_eq_zero.mpr h))).toMultiset

/-- The multiplicity of a weight is the dimension of its piece. -/
@[simp]
theorem count_weights (x : X) :
    V.weights.count x = finrank K (V.grading.piece x) := by
  rw [weights, Finsupp.count_toMultiset, Finsupp.ofSupportFinite_coe]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- An element of the extension acts by a semilinear equivalence on weight spaces. -/
noncomputable def pieceEquiv (a : E) (x : X) :
    V.grading.piece x ≃ₛₗ[(↑(S.rightHom a).toRingEquiv : K →+* K)]
      V.grading.piece (rho (S.rightHom a) x) where
  toFun v := ⟨a • v.val, V.smul_mem a x _ v.property⟩
  invFun v := ⟨a⁻¹ • v.val, (V.smul_mem_iff a x _).mp (by
    rw [smul_inv_smul]
    exact v.property)⟩
  left_inv v := Subtype.ext (inv_smul_smul a v.val)
  right_inv v := Subtype.ext (smul_inv_smul a v.val)
  map_add' v w := Subtype.ext (smul_add a v.val w.val)
  map_smul' c v := by
    let := MulSemiringAction.compHom K S.rightHom
    exact Subtype.ext (smul_distrib_smul a c v.val)

/-- On underlying vectors the transport is the original action. -/
@[simp]
theorem pieceEquiv_apply (a : E) (x : X) (v : V.grading.piece x) :
    (V.pieceEquiv a x v).val = a • v.val := (rfl)

/-- Field automorphisms preserve the multiset of weights, including multiplicities. -/
theorem map_weights (σ : K ≃ₐ[F] K) : V.weights.map (rho σ) = V.weights := by
  obtain ⟨a, rfl⟩ := S.rightHom_surjective σ
  apply Multiset.ext.mpr
  intro y
  obtain ⟨x, rfl⟩ := (rho.apply_bijective (S.rightHom a)).surjective y
  rw [Multiset.count_map_eq_count' _ _ (rho.apply_bijective _).injective,
    count_weights, count_weights]
  exact (V.pieceEquiv a x).finrank_eqₛₗ

/-- Counting weights with multiplicity recovers the dimension. -/
@[simp]
theorem card_weights : V.weights.card = finrank K V.toEquivariant := by
  let s := V.weights.toFinset
  let A : s → Submodule K V.toEquivariant := fun x ↦ V.grading.piece x.val
  have hA : DirectSum.IsInternal A := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (V.grading.isInternal.submodule_iSupIndep.comp Subtype.val_injective) ?_
    apply top_unique
    rw [← V.grading.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun x ↦ ?_
    by_cases hx : x ∈ s
    · exact le_iSup A ⟨x, hx⟩
    · have h : V.weights.count x = 0 := Multiset.count_eq_zero.mpr
        (fun h ↦ hx (Multiset.mem_toFinset.mpr h))
      rw [V.count_weights, Submodule.finrank_eq_zero] at h
      rw [h]
      exact bot_le
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap A) hA
  rw [← e.finrank_eq, finrank_directSum]
  simp only [A, ← V.count_weights]
  rw [Finset.sum_coe_sort s (fun x ↦ V.weights.count x)]
  exact (Multiset.toFinset_sum_count_eq V.weights).symm

end GroupExtension.GerbRep
