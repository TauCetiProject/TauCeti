/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Projectives
public import TauCeti.RingTheory.Idempotents.Hom

/-!
# Swapping disconnected colours in sequence projectives

If adjacent colours have Cartan entry zero, right multiplication by their crossing
identifies the two sequence projectives. The inverse is the reverse crossing divided
by the common leading unit. Both maps have degree zero, so no grading shift is needed.

The construction is given for images in any coefficient algebra, so it applies to
cyclotomic quotients as well as the presented quiver Hecke algebra. This is the
commuting-colours case of the projective Serre relation.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum
  groups I*, §2.1, for the commuting-colours relation.
-/

public section

noncomputable section

open TauCeti.BraidGroup

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) {n : ℕ}
  (r : Fin (n - 1)) (i : Fin n → I)
  (ha : A.cartan (i (strand r)) (i (strandSucc r)) = 0)

local notation "s" => Equiv.swap (strand r) (strandSucc r)
local notation "t" => P.t _ _ (A.ne_of_cartan_eq_zero ha)

include ha

/-- The crossing and its unit-normalized reverse are equivalence witnesses for the
idempotents of sequences differing by a swap of disconnected colours. -/
theorem psi_mul_e_mul_smul_psi_mul_e_of_cartan_eq_zero :
    (psi (P := P) r * e (i ∘ s)) * ((↑t⁻¹ : k) • (psi r * e i)) = e i := by
  have hs := e_mul_psi_mul_e (P := P) r i
  simp only [mk_eq_strand, mk_eq_strandSucc] at hs
  have hq := psi_mul_self_mul_e_of_cartan_eq_zero (P := P) r i
    (by simpa only [mk_eq_strand, mk_eq_strandSucc] using A.ne_of_cartan_eq_zero ha)
    (by simpa only [mk_eq_strand, mk_eq_strandSucc] using ha)
  simp only [mk_eq_strand, mk_eq_strandSucc] at hq
  rw [mul_smul_comm, mul_assoc, hs, ← mul_assoc, hq, ← Algebra.smul_def, smul_smul]
  simp

/-- The reverse composite of the disconnected-colour crossing witnesses is the
idempotent of the swapped sequence. -/
theorem smul_psi_mul_e_mul_psi_mul_e_of_cartan_eq_zero :
    ((↑t⁻¹ : k) • (psi (P := P) r * e i)) * (psi r * e (i ∘ s)) = e (i ∘ s) := by
  have hswap : (i ∘ s) (strand r) = i (strandSucc r) := by simp
  have hswap' : (i ∘ s) (strandSucc r) = i (strand r) := by simp
  have h := psi_mul_e_mul_smul_psi_mul_e_of_cartan_eq_zero P r (i ∘ s)
    (by simpa only [hswap, hswap'] using (A.isGeneralizedCartan.zero_comm _ _).mp ha)
  have hi : (i ∘ s) ∘ s = i := funext fun a => by simp
  simpa only [hi, hswap, hswap', ← P.t_symm _ _ (A.ne_of_cartan_eq_zero ha) ha,
    smul_mul_assoc, mul_smul_comm] using h

variable {S : Type*} [Ring S] [Algebra k S]

/-- Swapping two adjacent disconnected colours identifies their sequence projectives
in any algebra image of the quiver Hecke algebra. The forward map is right multiplication
by the crossing supported on the target sequence; the inverse is divided by `t`. -/
def disconnectedSequenceEquiv (f : QuiverHeckeAlgebra P n →ₐ[k] S) :
    (Ideal.span {f (e i)} : Ideal S) ≃ₗ[S] (Ideal.span {f (e (i ∘ s))} : Ideal S) :=
  ((isIdempotentElem_e P n i).map f).spanSingletonLinearEquivOfMulEq
    ((isIdempotentElem_e P n (i ∘ s)).map f)
    (a := f (psi r * e (i ∘ s))) (b := f ((↑t⁻¹ : k) • (psi r * e i)))
    (by rw [← map_mul, psi_mul_e_mul_smul_psi_mul_e_of_cartan_eq_zero P r i ha])
    (by rw [← map_mul, smul_psi_mul_e_mul_psi_mul_e_of_cartan_eq_zero P r i ha])

/-- The disconnected-colour equivalence multiplies by the target-supported crossing. -/
@[simp]
theorem coe_disconnectedSequenceEquiv_apply (f : QuiverHeckeAlgebra P n →ₐ[k] S)
    (x : (Ideal.span {f (e i)} : Ideal S)) :
    (disconnectedSequenceEquiv P r i ha f x : S) =
      (x : S) * f (psi r * e (i ∘ s)) := by
  rw [disconnectedSequenceEquiv, IsIdempotentElem.coe_spanSingletonLinearEquivOfMulEq_apply]

/-- The inverse multiplies by the unit-normalized source-supported crossing. -/
@[simp]
theorem coe_disconnectedSequenceEquiv_symm_apply (f : QuiverHeckeAlgebra P n →ₐ[k] S)
    (x : (Ideal.span {f (e (i ∘ s))} : Ideal S)) :
    ((disconnectedSequenceEquiv P r i ha f).symm x : S) =
      (x : S) * f ((↑t⁻¹ : k) • (psi r * e i)) := by
  rw [disconnectedSequenceEquiv, IsIdempotentElem.symm_spanSingletonLinearEquivOfMulEq,
    IsIdempotentElem.coe_spanSingletonLinearEquivOfMulEq_apply]

section Graded

variable [Fact P.IsHomogeneous] {ℬ : ℤ → Submodule k S} [GradedAlgebra ℬ]
  (f : gradedPiece P n →ₐᵍ[k] ℬ)

/-- Swapping adjacent disconnected colours preserves degrees in every graded algebra
image of the quiver Hecke algebra. In particular this applies to cyclotomic quotients. -/
theorem disconnectedSequenceEquiv_mem_iff (d : ℤ)
    (x : (Ideal.span {f (e i)} : Ideal S)) :
    (disconnectedSequenceEquiv P r i ha f.toAlgHom x : S) ∈ ℬ d ↔ (x : S) ∈ ℬ d := by
  have hi : A.crossingDegree (i (strand r)) (i (strandSucc r)) = 0 := by
    rw [SymmetrizableDatum.crossingDegree_eq_neg_symmetrizer_mul_cartan, ha, mul_zero, neg_zero]
  have hs : A.crossingDegree ((i ∘ s) (strand r)) ((i ∘ s) (strandSucc r)) = 0 := by
    simpa only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      A.crossingDegree_comm] using hi
  have hforward : f (psi r * e (i ∘ s)) ∈ ℬ 0 := by
    apply f.map_mem
    simpa only [mk_eq_strand, mk_eq_strandSucc, hs] using
      psi_mul_e_mem_gradedPiece P r (i ∘ s)
  have hback : f ((↑t⁻¹ : k) • (psi r * e i)) ∈ ℬ 0 := by
    apply f.map_mem
    apply (gradedPiece P n 0).smul_mem
    simpa only [mk_eq_strand, mk_eq_strandSucc, hi] using psi_mul_e_mem_gradedPiece P r i
  constructor
  · intro hx
    have hh := SetLike.mul_mem_graded hx hback
    have he := coe_disconnectedSequenceEquiv_symm_apply P r i ha f.toAlgHom
      (disconnectedSequenceEquiv P r i ha f.toAlgHom x)
    simp only [GradedAlgHom.coe_toAlgHom, LinearEquiv.symm_apply_apply] at he
    simpa only [add_zero, ← he] using hh
  · intro hx
    rw [coe_disconnectedSequenceEquiv_apply]
    simpa only [add_zero, GradedAlgHom.coe_toAlgHom] using SetLike.mul_mem_graded hx hforward

/-- The degree-zero Serre isomorphism for disconnected adjacent colours, in a graded
algebra image. Both ideals have their inherited gradings, with no shifts. -/
def disconnectedSequenceGradedIso :
    GradedModuleCat.ofIdeal ℬ (Ideal.span {f (e i)})
        (Ideal.isHomogeneous_span_singleton _ ⟨0, f.map_mem (e_mem_gradedPiece P i)⟩) ≅
      GradedModuleCat.ofIdeal ℬ (Ideal.span {f (e (i ∘ s))})
        (Ideal.isHomogeneous_span_singleton _ ⟨0, f.map_mem (e_mem_gradedPiece P (i ∘ s))⟩) :=
  GradedModuleCat.isoMk (disconnectedSequenceEquiv P r i ha f.toAlgHom) (by
    intro d x
    rw [GradedModuleCat.mem_ofIdeal_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff]
    exact (disconnectedSequenceEquiv_mem_iff P r i ha f d x).symm)

/-- The graded isomorphism has the same crossing formula as the ungraded equivalence. -/
@[simp]
theorem coe_disconnectedSequenceGradedIso_hom_apply
    (x : (Ideal.span {f (e i)} : Ideal S)) :
    ((disconnectedSequenceGradedIso P r i ha f).hom.hom x : S) =
      (x : S) * f (psi r * e (i ∘ s)) := by
  simpa only [disconnectedSequenceGradedIso, GradedModuleCat.isoMk_hom_hom,
    LinearEquiv.coe_toLinearMap, GradedAlgHom.coe_toAlgHom] using
    coe_disconnectedSequenceEquiv_apply P r i ha f.toAlgHom x

/-- The inverse graded isomorphism uses the normalized reverse crossing. -/
@[simp]
theorem coe_disconnectedSequenceGradedIso_inv_apply
    (x : (Ideal.span {f (e (i ∘ s))} : Ideal S)) :
    ((disconnectedSequenceGradedIso P r i ha f).inv.hom x : S) =
      (x : S) * f ((↑t⁻¹ : k) • (psi r * e i)) := by
  simpa only [disconnectedSequenceGradedIso, GradedModuleCat.isoMk_inv_hom,
    LinearEquiv.coe_toLinearMap, GradedAlgHom.coe_toAlgHom] using
    coe_disconnectedSequenceEquiv_symm_apply P r i ha f.toAlgHom x

end Graded

end TauCeti.KLR.QuiverHeckeAlgebra
