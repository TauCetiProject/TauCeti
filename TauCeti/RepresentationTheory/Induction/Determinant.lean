/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Transfer
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RepresentationTheory.Coinduced

import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The determinant of an induced representation

Let `S` be a subgroup of finite index `m` of a group `G` and `ρ` a representation of `S` on a free
module `V` of rank `r` over a commutative ring `k`. The induced (coinduced) representation
`Ind_S^G V` is Mathlib's `Representation.coind S.subtype ρ`, on the functions `f : G → V` with
`f (s * x) = ρ s (f x)`, `G` acting by right translation. Its determinant character is

`det (Ind_S^G ρ) (g) = sgn_{G/S}(g) ^ r · det ρ (Ver g)`,

where `sgn_{G/S}(g)` is the sign of the permutation of `G ⧸ S` by left multiplication by `g` and
`Ver = MonoidHom.transfer` is the transfer `G → S^ab`, applied here to the determinant character of
`ρ`. In particular the determinant of `Ind_S^G 1` is `sgn_{G/S}`.

The proof evaluates `f` at the inverses `q.out⁻¹` of the chosen representatives of the cosets `q`
(`Representation.coindVEquivPi`): in these coordinates `g` acts by permuting the coordinates along
`q ↦ g⁻¹ • q` and then applying the block-diagonal operator with blocks `ρ (q.out⁻¹ g (g⁻¹ q).out)`
(`Representation.coindVEquivPi_conj_coind`). The permutation contributes the sign to the power `r`
(`LinearMap.det_funLeft_perm`), and the product of the block determinants is Mathlib's formula for
the transfer through the transversal of representatives.

## Main definitions

* `Subgroup.quotientSign`: the character `g ↦ sgn_{G/S}(g)` of the permutation action of `G` on
  `G ⧸ S`.
* `Representation.detChar`: the determinant character `g ↦ det ρ(g)` of a representation, valued
  in the units of the coefficient ring.
* `Representation.coindVEquivPi`: evaluation of a coinduced vector at the inverses of the chosen
  coset representatives, a linear equivalence `coindV S.subtype ρ ≃ (G ⧸ S → V)`.

## Main results

* `LinearMap.det_funLeft_perm`: permuting the coordinates of `ι → M` by `σ` has determinant
  `sign σ ^ rank M`.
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

namespace LinearMap

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- **Permuting coordinates.** The map `u ↦ u ∘ σ` on `ι → M`, for a permutation `σ` of `ι` and a
finite free module `M`, has determinant `sign σ ^ rank M`. -/
theorem det_funLeft_perm [Module.Free R M] [Module.Finite R M] (σ : Equiv.Perm ι) :
    LinearMap.det (LinearMap.funLeft R M σ) = (Equiv.Perm.sign σ : R) ^ finrank R M := by
  classical
  nontriviality R
  let b := Module.Free.chooseBasis R M
  let κ := Module.Free.ChooseBasisIndex R M
  -- Coordinates `(ι → M) ≃ (ι × κ → R)`, in which `funLeft σ` permutes the first coordinate.
  let E : (ι → M) ≃ₗ[R] (ι × κ → R) :=
    (LinearEquiv.piCongrRight fun _ : ι => b.equivFun).trans (LinearEquiv.curry R R ι κ).symm
  let τ : Equiv.Perm (ι × κ) := Equiv.prodCongrLeft fun _ : κ => σ
  have hconj : E.conj (LinearMap.funLeft R M σ) = LinearMap.funLeft R R τ := by
    refine LinearMap.ext fun u => funext fun ⟨i, j⟩ => ?_
    simp [E, τ, LinearEquiv.conj_apply, LinearMap.funLeft_apply, Finsupp.single_apply]
  have hτ : LinearMap.funLeft R R τ = Matrix.toLin' (τ.permMatrix R) := by
    have h1 : τ.permMatrix R = (1 : Matrix (ι × κ) (ι × κ) R).submatrix τ (Equiv.refl _) := by
      rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_eq]
      rfl
    rw [h1, Matrix.toLin'_submatrix, Matrix.toLin'_one]
    rfl
  rw [← LinearMap.det_conj _ E, ← LinearMap.comp_assoc, ← LinearEquiv.conj_apply, hconj, hτ,
    LinearMap.det_toLin', Matrix.det_permutation, Equiv.Perm.sign_prodCongrLeft,
    Finset.prod_const, Finset.card_univ, Module.finrank_eq_card_chooseBasisIndex]
  push_cast
  rfl

end LinearMap

namespace Subgroup

variable {G : Type*} [Group G] (S : Subgroup G) [S.FiniteIndex]

/-- The **sign character of `G ⧸ S`**: `g` goes to the sign of the permutation `q ↦ g • q` of the
finite set `G ⧸ S`. -/
noncomputable def quotientSign : G →* ℤˣ :=
  letI := S.fintypeQuotientOfFiniteIndex
  letI := Classical.decEq (G ⧸ S)
  Equiv.Perm.sign.comp (MulAction.toPermHom G (G ⧸ S))

/-- The sign character of `G ⧸ S` at `g`, for any choice of the finiteness and decidability
instances. -/
theorem quotientSign_apply [Fintype (G ⧸ S)] [DecidableEq (G ⧸ S)] (g : G) :
    S.quotientSign g = Equiv.Perm.sign (MulAction.toPerm g : Equiv.Perm (G ⧸ S)) := by
  simp only [quotientSign, MonoidHom.comp_apply, MulAction.toPermHom_apply]
  congr!

end Subgroup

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

open QuotientGroup

/-- For `x : G`, the element `x · out(x⁻¹ S)` of `S`. -/
private theorem mul_out_mem (x : G) : x * ((x⁻¹ : G) : G ⧸ S).out ∈ S := by
  simpa using QuotientGroup.eq.mp (QuotientGroup.out_eq' ((x⁻¹ : G) : G ⧸ S)).symm

/-- The element `x · out(x⁻¹ S)` of `S`, which moves `out(x⁻¹ S)⁻¹` to `x`. -/
private noncomputable def coindCoord (x : G) : S :=
  ⟨x * ((x⁻¹ : G) : G ⧸ S).out, mul_out_mem S x⟩

private theorem mk_inv_mul (s : S) (x : G) :
    (((s * x)⁻¹ : G) : G ⧸ S) = ((x⁻¹ : G) : G ⧸ S) := by
  rw [mul_inv_rev]
  exact QuotientGroup.mk_mul_of_mem _ (inv_mem s.property)

private theorem coindCoord_mul (s : S) (x : G) :
    coindCoord S (s * x) = s * coindCoord S x := by
  ext
  simp only [coindCoord, Subgroup.coe_mul, mk_inv_mul, mul_assoc]

private theorem coindCoord_out_inv (q : G ⧸ S) : coindCoord S (q.out⁻¹) = 1 := by
  ext
  simp [coindCoord]

/-- **The transversal coordinates of a coinduced vector.** Evaluation of `f` at the inverses
`q.out⁻¹` of the chosen representatives of the cosets `q ∈ G ⧸ S` is a linear equivalence between
the coinduced module and `G ⧸ S → V`. -/
noncomputable def coindVEquivPi : coindV S.subtype ρ ≃ₗ[k] (G ⧸ S → V) where
  toFun f q := f.val q.out⁻¹
  invFun u := ⟨fun x => ρ (coindCoord S x) (u ((x⁻¹ : G) : G ⧸ S)), fun s x => by
    simp only [Subgroup.subtype_apply]
    rw [coindCoord_mul, map_mul, mul_apply_eq_comp, mk_inv_mul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    ext x
    simp only
    have hx : x = S.subtype (coindCoord S x) * ((x⁻¹ : G) : G ⧸ S).out⁻¹ := by
      simp [coindCoord]
    conv_rhs => rw [hx, f.property]
  right_inv u := by
    ext q
    simp [coindCoord_out_inv]

@[simp]
theorem coindVEquivPi_apply (f : coindV S.subtype ρ) (q : G ⧸ S) :
    coindVEquivPi S ρ f q = f.val q.out⁻¹ :=
  (rfl)

/-- The **block of `g` at the coset `q`** in the transversal coordinates: the element
`out(q)⁻¹ · g · out(g⁻¹ • q)` of `S`. -/
noncomputable def coindBlock (g : G) (q : G ⧸ S) : S :=
  ⟨q.out⁻¹ * (g * (g⁻¹ • q).out), QuotientGroup.eq.mp <| by
    rw [QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_coe,
      QuotientGroup.out_eq', smul_inv_smul]⟩

@[simp]
theorem coe_coindBlock (g : G) (q : G ⧸ S) :
    (coindBlock S g q : G) = q.out⁻¹ * (g * (g⁻¹ • q).out) :=
  (rfl)

/-- **Induction in transversal coordinates.** In the coordinates `Representation.coindVEquivPi`,
`g` permutes the cosets by `q ↦ g⁻¹ • q` and then acts on the coordinate at `q` by its block
`ρ (out(q)⁻¹ · g · out(g⁻¹ • q))`. -/
theorem coindVEquivPi_conj_coind (g : G) :
    (coindVEquivPi S ρ).conj (coind S.subtype ρ g) =
      (LinearMap.pi fun q : G ⧸ S => (ρ (coindBlock S g q)).comp (LinearMap.proj q)) ∘ₗ
        LinearMap.funLeft k V (g⁻¹ • · : G ⧸ S → G ⧸ S) := by
  ext u q
  obtain ⟨f, rfl⟩ := (coindVEquivPi S ρ).surjective u
  simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearEquiv.symm_apply_apply, coindVEquivPi_apply, coind_apply,
    LinearMap.funLeft_apply, LinearMap.pi_apply, LinearMap.proj_apply]
  have h := f.property (coindBlock S g q) (g⁻¹ • q).out⁻¹
  simp only [Subgroup.subtype_apply, coe_coindBlock, mul_assoc, mul_inv_cancel, mul_one] at h
  exact h

variable [S.FiniteIndex]

/-- **The determinant of an induced representation.** For `S` of finite index in `G` and `ρ` a
representation of `S` on a finite free module of rank `r`,
`det (Ind_S^G ρ)(g) = sgn_{G/S}(g) ^ r · det ρ (Ver g)`, where `Ver` is the transfer. -/
theorem det_coind_apply [Module.Free k V] [Module.Finite k V] (g : G) :
    LinearMap.det (coind S.subtype ρ g) =
      ((S.quotientSign g : ℤ) : k) ^ finrank k V * (MonoidHom.transfer ρ.detChar g : k) := by
  classical
  let _ : Fintype (G ⧸ S) := S.fintypeQuotientOfFiniteIndex
  let T : S.LeftTransversal :=
    ⟨Set.range Quotient.out, Subgroup.isComplement_range_left Quotient.out_eq'⟩
  rw [← LinearMap.det_conj _ (coindVEquivPi S ρ), ← LinearMap.comp_assoc,
    ← LinearEquiv.conj_apply, coindVEquivPi_conj_coind, LinearMap.det_comp, LinearMap.det_pi]
  have hperm : (g⁻¹ • · : G ⧸ S → G ⧸ S) = ⇑(MulAction.toPerm g⁻¹ : Equiv.Perm (G ⧸ S)) := rfl
  rw [hperm, LinearMap.det_funLeft_perm, mul_comm, ← MulAction.toPermHom_apply, map_inv,
    Equiv.Perm.sign_inv, MulAction.toPermHom_apply, ← S.quotientSign_apply,
    MonoidHom.transfer_def _ T, Subgroup.leftTransversals.diff, Units.coe_prod]
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [coe_detChar_apply]
  congr 2
  ext
  have hT (q : G ⧸ S) : (T.property.leftQuotientEquiv q : G) = q.out :=
    Subgroup.IsComplement.leftQuotientEquiv_apply Quotient.out_eq' q
  have hgT : ((g • T).property.leftQuotientEquiv q : G) = g * (g⁻¹ • q).out := by
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, hT, smul_eq_mul]
  simp only [coe_coindBlock, hT, hgT]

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
  have h1 : MonoidHom.transfer (trivial k S k).detChar = 1 := by
    have : (trivial k S k).detChar = 1 := by
      ext s
      simp
    ext g
    simp [this, MonoidHom.transfer, Subgroup.leftTransversals.diff]
  ext g
  rw [coe_detChar_apply, det_coind_apply, h1, CommSemiring.finrank_self]
  simp

end Representation
