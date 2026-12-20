/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.RankOneTwist
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Algebra.Module.LinearMap.UnitSMul

/-!
# Inverse rank-one twists and generator relations

For a rank-one representation `V` with character `κ`, imposing `g = 1` on the conjugation
representation `Hom(V, M)` amounts to imposing `g = κ(g)` on `M` before taking Hom.
`Representation.linHomQuotientEquiv` identifies the two modules by postcomposition with
the quotient map. A coordinate on `V` proves invertibility but does not enter this formula.

This is the algebraic comparison for the inverse Tate twist of local units in
Burungale, Kobayashi and Ota, *Rubin's conjecture on local units in the anticyclotomic
tower at inert primes*, §2, p. 948. Only the relation for one element is needed, even
when that element generates a subgroup only topologically.
-/

public section

noncomputable section

namespace Representation

section

variable {R G V M : Type*} [CommSemiring R] [Group G]
  [AddCommMonoid V] [Module R V] [AddCommGroup M] [Module R M]
  (ρ : Representation R G V) (σ : Representation R G M) (e : V ≃ₗ[R] R) (g : G)

/-- Evaluation at a basis vector takes the range of the conjugation difference onto
the range of the character-weighted difference. -/
theorem map_range_linHom_sub_one :
    (LinearMap.range (linHom ρ σ g - 1)).map e.rankOneHomEquiv.symm.toLinearMap =
      LinearMap.range (σ g - rankOneCharacter ρ e g • 1) := by
  let E : (V →ₗ[R] M) ≃ₗ[R] M := e.rankOneHomEquiv.symm
  have h : E.toLinearMap.comp (linHom ρ σ g - 1) =
      (rankOneCharacter ρ e g⁻¹ • (σ g - rankOneCharacter ρ e g • 1)).comp E.toLinearMap := by
    ext f
    simp only [E, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.rankOneHomEquiv_symm_apply, LinearMap.sub_apply, one_apply_eq_self,
      linHom_apply_apply_symm_one, LinearMap.smul_apply, smul_sub, smul_smul, ← map_mul,
      inv_mul_cancel, map_one, one_smul]
  rw [← LinearMap.range_comp, h, LinearEquiv.range_comp,
    LinearMap.range_smul_of_isUnit _ (isUnit_rankOneCharacter ρ e g⁻¹)]

end

variable {R G V M : Type*} [CommRing R] [Group G]
  [AddCommMonoid V] [Module R V] [AddCommGroup M] [Module R M]
  (ρ : Representation R G V) (σ : Representation R G M) (e : V ≃ₗ[R] R) (g : G)

/-- Inverse rank-one twisting commutes with the quotient by the generator relation,
turning the character-weighted relation into the ordinary one. -/
def linHomQuotientEquiv :
    ((V →ₗ[R] M) ⧸ LinearMap.range (linHom ρ σ g - 1)) ≃ₗ[R]
      (V →ₗ[R] M ⧸ LinearMap.range (σ g - rankOneCharacter ρ e g • 1)) :=
  (Submodule.Quotient.equiv _ _ e.rankOneHomEquiv.symm
    (map_range_linHom_sub_one ρ σ e g)).trans e.rankOneHomEquiv

/-- On representatives the comparison is postcomposition with the quotient map. -/
@[simp]
theorem linHomQuotientEquiv_apply_mk (f : V →ₗ[R] M) :
    linHomQuotientEquiv ρ σ e g (Submodule.Quotient.mk f) =
      (LinearMap.range (σ g - rankOneCharacter ρ e g • 1)).mkQ.comp f := by
  rw [e.linearMap_ext_iff]
  simp [linHomQuotientEquiv, Submodule.Quotient.equiv_apply]

/-- Any lift of a quotient-valued map gives the same inverse image. -/
@[simp]
theorem linHomQuotientEquiv_symm_apply_comp (f : V →ₗ[R] M) :
    (linHomQuotientEquiv ρ σ e g).symm
      ((LinearMap.range (σ g - rankOneCharacter ρ e g • 1)).mkQ.comp f) =
        Submodule.Quotient.mk f := by
  rw [← linHomQuotientEquiv_apply_mk, LinearEquiv.symm_apply_apply]

end Representation
