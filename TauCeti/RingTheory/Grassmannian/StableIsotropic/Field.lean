/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.StableIsotropic.Basic
import TauCeti.LinearAlgebra.BilinearForm.Isotropic
import TauCeti.LinearAlgebra.BilinearForm.SemisimpleRank

/-!
# Component ranks for isotropic submodules over an étale algebra

An `E`-submodule of a free `E`-module of even rank may have half the total dimension
over the ground field without having half rank on every component. For an isotropic
submodule, half the total dimension gives equality with the orthogonal for the trace
pairing. This is also the orthogonal for the original pairing. The submodule therefore
has half rank on every component and is free over `E`.
-/

public section

open LinearMap.BilinForm

namespace Module.Grassmannian

variable {K E M : Type*} [Field K] [CommRing E] [Algebra K E] [Algebra.Etale K E]
  [AddCommGroup M] [Module K M] [Module E M] [IsScalarTower K E M]
  {B : LinearMap.BilinForm E M} {d k : ℕ}

/-- An isotropic field point with the prescribed total codimension equals its orthogonal
and has a basis of size `d` over the étale algebra, even for a product of fields. -/
theorem eq_orthogonal_and_nonempty_linearEquiv_pi_of_restrictScalars_eq (hB : B.Nondegenerate)
    (e : M ≃ₗ[E] (Fin (2 * d) → E)) (hk : k = d * finrank K E) (N : G(k, M; K))
    {W : Submodule E M} (hN : W.restrictScalars K = N.toSubmodule) (hW : W ≤ B.orthogonal W) :
    W = B.orthogonal W ∧ Nonempty (W ≃ₗ[E] (Fin d → E)) := by
  have := Algebra.FormallyUnramified.finite_of_free K E
  have := Module.Finite.equiv (e.symm.restrictScalars K)
  have h := (TauCeti.Algebra.etale_iff_traceForm_nondegenerate K E).mp inferInstance
  have hT := (nondegenerate_trace_compBilinForm_iff_of_traceForm h B).mpr hB
  have hr : finrank K M = 2 * k := by
    rw [(e.restrictScalars K).finrank_eq, finrank_pi_fintype]
    simp [hk, mul_assoc]
  have horth : W = B.orthogonal W := by
    apply Submodule.restrictScalars_injective K E M
    have hle := (Submodule.restrictScalars_le K).mpr hW
    rw [← orthogonal_trace_compBilinForm h B W] at hle ⊢
    rw [eq_orthogonal_iff_two_mul_finrank_eq hT hle, hN, N.finrank_toSubmodule, hr]
    omega
  have := Algebra.FormallyUnramified.isReduced_of_field K E
  have : IsArtinianRing E := .of_finite K E
  have := IsArtinianRing.isSemisimpleRing_of_isReduced E
  exact ⟨horth, nonempty_linearEquiv_pi_of_eq_orthogonal hB.2 e horth⟩

omit [Algebra.Etale K E] in
private theorem finrank_quotient_restrictScalars [Module.Finite K E]
    (e : M ≃ₗ[E] (Fin (2 * d) → E))
    {W : Submodule E M} (h : Nonempty (W ≃ₗ[E] (Fin d → E))) :
    finrank K (M ⧸ W.restrictScalars K) = d * finrank K E := by
  have := Module.Finite.equiv (e.symm.restrictScalars K)
  obtain ⟨f⟩ := h
  have hq := (W.restrictScalars K).finrank_quotient_add_finrank
  rw [((W.restrictScalarsEquiv K).trans f).restrictScalars K |>.finrank_eq,
    (e.restrictScalars K).finrank_eq, finrank_pi_fintype, finrank_pi_fintype] at hq
  simp [mul_assoc] at hq
  omega

/-- Forgetting to the ground field identifies the free isotropic submodules of half rank
with the isotropic submodules of the prescribed total codimension. -/
noncomputable def restrictScalarsIsotropicEquiv (hB : B.Nondegenerate)
    (e : M ≃ₗ[E] (Fin (2 * d) → E)) (hk : k = d * finrank K E) :
    {W : Submodule E M // Nonempty (W ≃ₗ[E] (Fin d → E)) ∧ W ≤ B.orthogonal W} ≃
      {N : G(k, M; K) // ∃ W : Submodule E M, W.restrictScalars K = N.toSubmodule ∧
        W ≤ B.orthogonal W} := by
  have := Algebra.FormallyUnramified.finite_of_free K E
  have := Module.Finite.equiv (e.symm.restrictScalars K)
  refine Equiv.ofBijective (fun W ↦ ⟨⟨W.val.restrictScalars K, inferInstance, inferInstance,
    fun p ↦ ?_⟩, W.val, rfl, W.property.2⟩) ?_
  · simp only [rankAtStalk_eq_finrank_of_free, Pi.natCast_apply, Nat.cast_id,
      finrank_quotient_restrictScalars e W.property.1,
      hk]
  · constructor
    · intro U V h
      exact Subtype.ext (Submodule.restrictScalars_injective K E M
        (congrArg (fun N ↦ N.val.toSubmodule) h))
    · rintro ⟨N, W, hN, hW⟩
      have h := eq_orthogonal_and_nonempty_linearEquiv_pi_of_restrictScalars_eq hB e hk N hN hW
      exact ⟨⟨W, h.2, hW⟩, Subtype.ext (Grassmannian.ext hN)⟩

/-- The submodule of the resulting Grassmannian point is the restriction of scalars. -/
@[simp]
theorem toSubmodule_restrictScalarsIsotropicEquiv (hB : B.Nondegenerate)
    (e : M ≃ₗ[E] (Fin (2 * d) → E)) (hk : k = d * finrank K E)
    (W : {W : Submodule E M // Nonempty (W ≃ₗ[E] (Fin d → E)) ∧ W ≤ B.orthogonal W}) :
    (restrictScalarsIsotropicEquiv hB e hk W).val.toSubmodule = W.val.restrictScalars K :=
  (rfl)

end Module.Grassmannian
