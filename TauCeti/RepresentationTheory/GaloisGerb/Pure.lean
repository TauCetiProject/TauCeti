/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Basic

/-!
# Galois invariance of a pure weight

Every lift of a Galois automorphism transports a nonzero vector in the unique
weight space to another nonzero vector. The direct sum decomposition forces
the transported weight to equal the original one.

For an integer character group, fixing a nonzero weight forces the action to
be trivial. This applies in particular to pure odd weights at the real place.
See R. Kottwitz, *B(G) for all local and global fields*, §10.5.
-/

public section

namespace GroupExtension.GerbRep

variable {F K E : Type*} [Field F] [Field K] [Algebra F K] [Group E]

/-- Every Galois automorphism fixes the pure weight of a nonzero representation. -/
theorem rho_apply_eq_of_piece_eq_top {X : Type*} [AddCommGroup X] [DecidableEq X]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    {ρ : Representation ℤ (K ≃ₐ[F] K) X} (V : GerbRep S ρ) [Nontrivial V.toEquivariant]
    {x : X} (hpure : V.grading.piece x = ⊤) (σ : K ≃ₐ[F] K) : ρ σ x = x := by
  obtain ⟨e, rfl⟩ := S.rightHom_surjective σ
  obtain ⟨v, hv⟩ := exists_ne (0 : V.toEquivariant)
  have hall (w : V.toEquivariant) : w ∈ V.grading.piece x := by
    rw [hpure]
    exact Submodule.mem_top
  exact DirectSum.degree_eq_of_mem_mem V.grading.piece
    ((V.smul_mem_iff e x v).mpr (hall v)) (hall (e • v)) ((smul_ne_zero_iff_ne e).mpr hv)

/-- A nonzero pure integer weight on a nonzero representation forces the entire
Galois action on the character group to be trivial. -/
theorem rho_eq_one_of_piece_eq_top
    {S : GroupExtension (Multiplicative ℤ →* Kˣ) E (K ≃ₐ[F] K)}
    {ρ : Representation ℤ (K ≃ₐ[F] K) ℤ} (V : GerbRep S ρ) [Nontrivial V.toEquivariant]
    {n : ℤ} (hn : n ≠ 0) (hpure : V.grading.piece n = ⊤) (σ : K ≃ₐ[F] K) : ρ σ = 1 := by
  apply LinearMap.ext_ring
  rw [Module.End.one_eq_id, LinearMap.id_apply]
  apply mul_left_cancel₀ hn
  simpa only [smul_eq_mul, mul_one, V.rho_apply_eq_of_piece_eq_top hpure σ] using
    ((ρ σ).map_smul n (1 : ℤ)).symm

end GroupExtension.GerbRep
