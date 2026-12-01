/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Transfer
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RepresentationTheory.Coinduced
public import TauCeti.GroupTheory.Index.Indicator
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic

import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Transfer.Basic
import TauCeti.LinearAlgebra.Determinant.Semilinear
import TauCeti.LinearAlgebra.Pi

/-!
# The determinant of an induced representation

Let `S` be a subgroup of finite index `m` of a group `G` and `ρ` a representation of `S` on a free
module `V` of rank `r` over a commutative ring `k`. The induced (coinduced) representation
`Ind_S^G V` is Mathlib's `Representation.coind S.subtype ρ`, on the functions `f : G → V` with
`f (s * x) = ρ s (f x)`, `G` acting by right translation. Its determinant character is

`det (Ind_S^G ρ) (g) = sgn_{G/S}(g) ^ r · det ρ (Ver g)`,

where `sgn_{G/S}(g)` (`Subgroup.quotientSign`) is the sign of the permutation of `G ⧸ S` by left
multiplication by `g` and `Ver = MonoidHom.transfer` is the transfer `G → S^ab`, applied here to the
determinant character of `ρ`. In particular the determinant of `Ind_S^G 1` is `sgn_{G/S}`.

The proof uses the right-coset model `TauCeti.Rep.coindSubtypeEquivPi`, which evaluates `f` at the
chosen representatives `t_q` of the right cosets, relabelled by the left cosets `q = t_q⁻¹ S`
(`Representation.coindVEquivPi`). In these coordinates `g` acts by permuting the coordinates along
`q ↦ g⁻¹ • q` and then applying the block-diagonal operator with blocks
`ρ (t_q g t_{g⁻¹ q}⁻¹)` (`Representation.coindVEquivPi_conj_coind`). The permutation contributes
the sign to the power `r` (`LinearMap.det_funLeft_perm`), and the product of the block
determinants is the transfer computed with the left transversal `t_q⁻¹`
(`MonoidHom.transfer_eq_prod_of_bijective`).

## Main definitions

* `Representation.detChar`: the determinant character `g ↦ det ρ(g)` of a representation, valued
  in the units of the coefficient ring.
* `Representation.coindVEquivPi`: the right-coset model of a coinduced vector, indexed by left
  cosets, a linear equivalence `coindV S.subtype ρ ≃ (G ⧸ S → V)`.

## Main results

* `Representation.det_coind_apply`: **the determinant of an induced representation**,
  `det (Ind_S^G ρ)(g) = sgn_{G/S}(g) ^ r · det ρ (Ver g)`, and `Representation.detChar_coind`, the
  same identity of characters `G →* kˣ`.
* `Representation.detChar_coind_trivial`: the determinant of `Ind_S^G 1` is `sgn_{G/S}`.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §1, Prop. 1.2, p. 508.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- The **determinant character** `g ↦ det ρ(g)` of a representation, valued in the units of the
coefficient ring. -/
noncomputable def detChar (ρ : Representation k G V) : G →* kˣ :=
  (LinearMap.det.comp ρ).toHomUnits

/-- The determinant character at `g` is the determinant of `ρ g`. -/
@[simp]
theorem coe_detChar_apply (ρ : Representation k G V) (g : G) :
    (ρ.detChar g : k) = LinearMap.det (ρ g) :=
  (rfl)

variable (S : Subgroup G) (ρ : Representation k S V)

open QuotientGroup TauCeti.Rep

/-- **The coset coordinates of a coinduced vector.** The right-coset model
`TauCeti.Rep.coindSubtypeEquivPi`, which evaluates `f` at the chosen representative of each right
coset `S t`, relabelled by the left coset `t⁻¹ S` through
`QuotientGroup.quotientRightRelEquivQuotientLeftRel`. -/
noncomputable def coindVEquivPi : coindV S.subtype ρ ≃ₗ[k] (G ⧸ S → V) :=
  (coindSubtypeEquivPi (Rep.of ρ)).trans
    (LinearEquiv.funCongrLeft k V (quotientRightRelEquivQuotientLeftRel S).symm)

/-- The coordinate of `f` at the left coset `q` is its coordinate at the matching right coset in
the right-coset model, by definition of `Representation.coindVEquivPi`. -/
private theorem coindVEquivPi_apply_eq (f : coindV S.subtype ρ) (q : G ⧸ S) :
    coindVEquivPi S ρ f q =
      coindSubtypeEquivPi (Rep.of ρ) f ((quotientRightRelEquivQuotientLeftRel S).symm q) :=
  (rfl)

/-- The coordinate of `f` at the left coset `q` is its value at the chosen representative of the
right coset `S t` with `t⁻¹ S = q`. -/
@[simp]
theorem coindVEquivPi_apply (f : coindV S.subtype ρ) (q : G ⧸ S) :
    coindVEquivPi S ρ f q = f.val ((quotientRightRelEquivQuotientLeftRel S).symm q).out :=
  (coindVEquivPi_apply_eq S ρ f q).trans (coindSubtypeEquivPi_apply (Rep.of ρ) f _)

/-- The coinduced vector with coordinates `u` takes at `x` the value at the left coset of `x⁻¹`,
moved by the right-coset factor of `x`. -/
@[simp]
theorem coindVEquivPi_symm_apply (u : G ⧸ S → V) (x : G) :
    ((coindVEquivPi S ρ).symm u).val x = ρ (rightCosetFactor x) (u ((x⁻¹ : G) : G ⧸ S)) :=
  coindSubtypeEquivPi_symm_apply (Rep.of ρ) _ x

/-- The inverse of the representative used for the left coset `q` lies in `q`. -/
private theorem mk_inv_out_symm (q : G ⧸ S) :
    ((((quotientRightRelEquivQuotientLeftRel S).symm q).out⁻¹ : G) : G ⧸ S) = q := by
  rw [← quotientRightRelEquivQuotientLeftRel_apply]
  exact (quotientRightRelEquivQuotientLeftRel S).apply_symm_apply q

/-- The right coset of `t * g`, for `t` the representative used for `q`, corresponds to the left
coset `g⁻¹ • q`. -/
private theorem quotientRightRelEquivQuotientLeftRel_symm_smul (g : G) (q : G ⧸ S) :
    (quotientRightRelEquivQuotientLeftRel S).symm (g⁻¹ • q) =
      Quotient.mk'' (((quotientRightRelEquivQuotientLeftRel S).symm q).out * g) := by
  rw [Equiv.symm_apply_eq, quotientRightRelEquivQuotientLeftRel_mk, mul_inv_rev, ← smul_eq_mul,
    ← MulAction.Quotient.smul_coe, mk_inv_out_symm]

/-- **Induction in coset coordinates.** In the coordinates `Representation.coindVEquivPi`, `g`
permutes the cosets by `q ↦ g⁻¹ • q` and then acts on the coordinate at `q` by the right-coset
factor of `t * g`, where `t` is the representative used for `q`. -/
theorem coindVEquivPi_conj_coind (g : G) :
    (coindVEquivPi S ρ).conj (coind S.subtype ρ g) =
      (LinearMap.pi fun q : G ⧸ S => (ρ (rightCosetFactor
        (((quotientRightRelEquivQuotientLeftRel S).symm q).out * g))).comp (LinearMap.proj q)) ∘ₗ
        LinearMap.funLeft k V (g⁻¹ • · : G ⧸ S → G ⧸ S) := by
  ext u q
  obtain ⟨f, rfl⟩ := (coindVEquivPi S ρ).surjective u
  simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.symm_apply_apply, LinearMap.funLeft_apply,
    LinearMap.pi_apply, LinearMap.proj_apply]
  rw [coindVEquivPi_apply_eq, coindVEquivPi_apply_eq,
    quotientRightRelEquivQuotientLeftRel_symm_smul]
  exact coindSubtypeEquivPi_ρ_apply (Rep.of ρ) g f _

variable [S.FiniteIndex]

/-- **The determinant of an induced representation.** For `S` of finite index in `G` and `ρ` a
representation of `S` on a finite free module of rank `r`,
`det (Ind_S^G ρ)(g) = sgn_{G/S}(g) ^ r · det ρ (Ver g)`, where `Ver` is the transfer. -/
theorem det_coind_apply [Module.Free k V] [Module.Finite k V] (g : G) :
    LinearMap.det (coind S.subtype ρ g) =
      ((S.quotientSign g : ℤ) : k) ^ finrank k V * (MonoidHom.transfer ρ.detChar g : k) := by
  classical
  let _ : Fintype (G ⧸ S) := S.fintypeQuotientOfFiniteIndex
  -- The representatives `t q` of the right cosets used for the coordinates.
  let t (q : G ⧸ S) : G := ((quotientRightRelEquivQuotientLeftRel S).symm q).out
  -- The permutation of the coordinates contributes the sign.
  have hsign : LinearMap.det (LinearMap.funLeft k V (g⁻¹ • · : G ⧸ S → G ⧸ S)) =
      ((S.quotientSign g : ℤ) : k) ^ finrank k V := by
    have hperm : (g⁻¹ • · : G ⧸ S → G ⧸ S) = ⇑(MulAction.toPerm g⁻¹ : Equiv.Perm (G ⧸ S)) :=
      funext fun q => (MulAction.toPerm_apply g⁻¹ q).symm
    rw [hperm, LinearMap.det_funLeft_perm, S.quotientSign_apply, ← MulAction.toPermHom_apply,
      map_inv, Equiv.Perm.sign_inv]
  -- The blocks contribute the transfer, computed with the left transversal `(t q)⁻¹`.
  have htransfer : (MonoidHom.transfer ρ.detChar g : k) =
      ∏ q, LinearMap.det (ρ (rightCosetFactor (t q * g))) := by
    have hπ (q : G ⧸ S) : (((t (g • q))⁻¹ : G) : G ⧸ S) = (g * (t q)⁻¹ : G) := by
      rw [mk_inv_out_symm, ← smul_eq_mul, ← MulAction.Quotient.smul_coe, mk_inv_out_symm]
    rw [MonoidHom.transfer_eq_prod_of_bijective ρ.detChar (fun q => (t q)⁻¹)
      (by simp only [t, mk_inv_out_symm]; exact Function.bijective_id) g (g • ·) hπ, Units.coe_prod]
    refine Fintype.prod_equiv (MulAction.toPerm g) _ _ fun q => ?_
    rw [coe_detChar_apply, MulAction.toPerm_apply]
    congr 2
    ext
    rw [eq_mul_inv_of_mul_eq (rightCosetFactor_mul_out _),
      ← quotientRightRelEquivQuotientLeftRel_symm_smul, inv_smul_smul]
    simp only [t, inv_inv, mul_assoc]
  rw [← LinearMap.det_linearEquiv_conj (coindVEquivPi S ρ), coindVEquivPi_conj_coind,
    LinearMap.det_comp, LinearMap.det_pi, hsign, htransfer, mul_comm]

/-- **The determinant character of an induced representation**,
`det (Ind_S^G ρ) = sgn_{G/S} ^ r · (det ρ ∘ Ver)`, as characters `G →* kˣ`. -/
theorem detChar_coind [Module.Free k V] [Module.Finite k V] :
    (coind S.subtype ρ).detChar =
      (Units.map (Int.castRingHom k).toMonoidHom).comp S.quotientSign ^ finrank k V *
        MonoidHom.transfer ρ.detChar := by
  ext g
  rw [coe_detChar_apply, det_coind_apply]
  simp

/-- **The determinant of `Ind_S^G 1` is the sign character of `G ⧸ S`.** -/
theorem detChar_coind_trivial :
    (coind S.subtype (trivial k S k)).detChar =
      (Units.map (Int.castRingHom k).toMonoidHom).comp S.quotientSign := by
  have h1 : (trivial k S k).detChar = 1 := by
    ext s
    simp
  ext g
  rw [coe_detChar_apply, det_coind_apply, h1, MonoidHom.transfer_one, CommSemiring.finrank_self]
  simp

end Representation
