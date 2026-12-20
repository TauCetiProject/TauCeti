/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.RankOneTwist
public import Mathlib.LinearAlgebra.Quotient.Basic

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
  have h : (linHomEquivCharTwist ρ σ e).toLinearEquiv.toLinearMap =
      (e.rankOneHomEquiv.symm : (V →ₗ[R] M) ≃ₗ[R] M).toLinearMap := by
    ext f
    simp
  rw [← h]
  simpa only [range_charTwist_sub_one, MonoidHom.inv_apply, inv_inv,
    MonoidHom.coe_toHomUnits] using (linHomEquivCharTwist ρ σ e).map_range_sub_one g

end

variable {R G V M : Type*} [CommRing R] [Group G]
  [AddCommMonoid V] [Module R V] [AddCommGroup M] [Module R M]
  (ρ : Representation R G V) (σ : Representation R G M) (e : V ≃ₗ[R] R) (g : G)

/-- Inverse rank-one twisting commutes with the quotient by the generator relation,
turning the character-weighted relation into the ordinary one. -/
def linHomQuotientEquiv :
    ((V →ₗ[R] M) ⧸ LinearMap.range (linHom ρ σ g - 1)) ≃ₗ[R]
      (V →ₗ[R] M ⧸ LinearMap.range (σ g - rankOneCharacter ρ e g • 1)) :=
  ((linHomEquivCharTwist ρ σ e).quotientRangeSubOne g).trans
    (((charTwistQuotientEquiv (rankOneCharacter ρ e).toHomUnits⁻¹ σ g).trans
      (Submodule.quotEquivOfEq _ (LinearMap.range (σ g - rankOneCharacter ρ e g • 1))
        (by rw [MonoidHom.inv_apply, inv_inv]; rfl))).trans e.rankOneHomEquiv)

/-- On representatives the comparison is postcomposition with the quotient map. -/
@[simp]
theorem linHomQuotientEquiv_apply_mk (f : V →ₗ[R] M) :
    linHomQuotientEquiv ρ σ e g (Submodule.Quotient.mk f) =
      (LinearMap.range (σ g - rankOneCharacter ρ e g • 1)).mkQ.comp f := by
  rw [e.linearMap_ext_iff]
  simp only [linHomQuotientEquiv, LinearEquiv.trans_apply, Equiv.quotientRangeSubOne_apply_mk,
    charTwistQuotientEquiv_apply_mk, Submodule.quotEquivOfEq_mk]
  simp

/-- Any lift of a quotient-valued map gives the same inverse image. -/
@[simp]
theorem linHomQuotientEquiv_symm_apply_comp (f : V →ₗ[R] M) :
    (linHomQuotientEquiv ρ σ e g).symm
      ((LinearMap.range (σ g - rankOneCharacter ρ e g • 1)).mkQ.comp f) =
        Submodule.Quotient.mk f := by
  rw [← linHomQuotientEquiv_apply_mk, LinearEquiv.symm_apply_apply]

end Representation
