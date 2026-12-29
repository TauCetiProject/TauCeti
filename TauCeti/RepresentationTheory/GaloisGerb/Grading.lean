/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Basic

/-!
# Recovering gerb weights from the band action

If points of the band distinguish weights, a vector has weight `x` exactly when
every band element acts on it by evaluation at `x`. Hence band-equivariant
linear maps preserve the grading.
-/

public section

open DirectSum

namespace GroupExtension.GerbRep

variable {F K X E : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup X] [Group E]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    [DecidableEq X] {rho : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S rho)

/-- The component of a band translate is the corresponding component scaled
by the evaluation character. -/
theorem decompose_inl_smul (d : Multiplicative X →* Kˣ) (v : V.toEquivariant) (x : X) :
    decompose V.grading.piece (S.inl d • v) x =
      (d (.ofAdd x) : K) • decompose V.grading.piece v x := by
  induction v using Decomposition.inductionOn V.grading.piece with
  | zero => simp
  | @homogeneous y w =>
    rw [V.inl_smul y d _ w.property, decompose_smul, DFinsupp.smul_apply]
    by_cases h : y = x
    · subst y
      rfl
    · rw [decompose_coe, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), smul_zero, smul_zero]
  | add v w hv hw =>
    rw [smul_add, decompose_add, DFinsupp.add_apply, hv, hw]
    rw [decompose_add, DFinsupp.add_apply, smul_add]

variable (hsep : Function.Injective
    (fun x : X ↦ fun d : Multiplicative X →* Kˣ ↦ (d (.ofAdd x) : K)))

include hsep in
/-- For a separating band, the weight space is the simultaneous eigenspace. -/
theorem mem_piece_iff_forall_inl_smul (x : X) (v : V.toEquivariant) :
    v ∈ V.grading.piece x ↔ ∀ d, S.inl d • v = (d (.ofAdd x) : K) • v := by
  refine ⟨fun hv d ↦ V.inl_smul x d v hv, fun hv ↦ ?_⟩
  have he : v = (decompose V.grading.piece v x : V.toEquivariant) := by
    apply (decompose V.grading.piece).injective
    rw [decompose_coe]
    apply DFinsupp.ext
    intro y
    by_cases h : x = y
    · subst y
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]
      by_contra hn
      apply h
      apply hsep
      funext d
      have hd := V.decompose_inl_smul d v y
      rw [hv, decompose_smul, DFinsupp.smul_apply] at hd
      exact smul_left_injective K hn hd
  rw [he]
  exact (decompose V.grading.piece v x).property

include hsep in
/-- Equivariance for the band alone suffices for a linear map to respect all weights. -/
theorem mapsTo_piece_of_inl_smul {E' : Type*} [Group E']
    {T : GroupExtension (Multiplicative X →* Kˣ) E' (K ≃ₐ[F] K)}
    {rho' : Representation ℤ (K ≃ₐ[F] K) X} {W : GerbRep T rho'}
    (f : V.toEquivariant →ₗ[K] W.toEquivariant)
    (hf : ∀ d v, f (S.inl d • v) = T.inl d • f v) (x : X) :
    Set.MapsTo f (V.grading.piece x) (W.grading.piece x) := by
  intro v hv
  apply (W.mem_piece_iff_forall_inl_smul hsep x (f v)).mpr
  intro d
  rw [← hf, V.inl_smul x d v hv, map_smul]

end GroupExtension.GerbRep
