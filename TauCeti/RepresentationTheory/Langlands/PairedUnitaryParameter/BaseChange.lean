/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.GroupTheory.TwistedConjClasses
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.GraphAutomorphism
public import TauCeti.RepresentationTheory.Langlands.PairedUnitaryParameter.Basic
import TauCeti.Algebra.BigOperators.Fin.Rev
import TauCeti.Data.Fin.Rev
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse

/-!
# Unramified base change for unitary groups and paired parameters

Let `θ` be the pinned automorphism `TauCeti.typeAGraphAutomorphism r A` of `GL_{r+1}(A)`. In the
L-group of an unramified unitary group of rank `r + 1` a Frobenius element `w` acts on the dual
group `GL_{r+1}` by `θ`. So an unramified parameter is a `θ`-twisted conjugacy class of elements
`g`, and the square of `(g, w)` has the component `g * θ g` in `GL_{r+1}`. The class of `g * θ g` is
the parameter of the base change to `GL_{r+1}` over the quadratic extension. This element is the
twisted norm `MonoidHom.twistedNorm θ 2 g`.

The characteristic polynomial of `g * θ g` is reciprocal and depends only on the twisted conjugacy
class of `g`. For a diagonal matrix `g` the matrix `g * θ g` is diagonal too, and its entries form a
paired parameter. We show that over a domain this polynomial determines the twisted conjugacy class
of a diagonal matrix, up to a condition on determinants that is empty over an algebraically closed
field.

## Main results

* `TauCeti.reverse_charpoly_twistedNorm_typeAGraphAutomorphism`: the characteristic polynomial of
  `g * θ g` is reciprocal.
* `TauCeti.twistedNorm_typeAGraphAutomorphism_diagGL`: the base change of a diagonal matrix.
* `TauCeti.mk_diagGL_eq_mk_diagGL_iff`: two diagonal matrices over a domain are `θ`-twisted
  conjugate if and only if their base changes have the same characteristic polynomial and the
  quotient of their determinants is a square.
* `TauCeti.mk_diagGL_eq_mk_diagGL_iff_of_isAlgClosed`: over an algebraically closed field the
  condition on determinants can be omitted.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), 107–375, §3.1.
* A. Borel, *Automorphic L-functions*, §§6–8.
-/

public section

open Matrix MonoidHom

namespace TauCeti

universe u

variable {r : ℕ} {A : Type u}

section CommRing

variable [CommRing A]

/-- The twisted norm of length two for the graph automorphism `θ` is `g * θ g`. -/
theorem twistedNorm_typeAGraphAutomorphism_two (g : GL (Fin (r + 1)) A) :
    (typeAGraphAutomorphism r A).toMonoidHom.twistedNorm 2 g =
      g * typeAGraphAutomorphism r A g := by
  simp

/-- **The base change polynomial is reciprocal.** The characteristic polynomial `P` of `g * θ g`
satisfies `X ^ (r + 1) * P (X⁻¹) = (-1) ^ (r + 1) * P`. -/
theorem reverse_charpoly_twistedNorm_typeAGraphAutomorphism (g : GL (Fin (r + 1)) A) :
    ((typeAGraphAutomorphism r A).toMonoidHom.twistedNorm 2 g).val.charpoly.reverse =
      (-1) ^ (r + 1) *
        ((typeAGraphAutomorphism r A).toMonoidHom.twistedNorm 2 g).val.charpoly := by
  rw [twistedNorm_typeAGraphAutomorphism_two]
  have hdet : (g * typeAGraphAutomorphism r A g).det = 1 := by simp
  have h := reverse_charpoly_of_charpoly_inv_eq (A := (g * typeAGraphAutomorphism r A g).val)
    (congrArg Units.val hdet) (by
      rw [← GeneralLinearGroup.coe_inv, ← charpoly_typeAGraphAutomorphism, map_mul,
        typeAGraphAutomorphism_typeAGraphAutomorphism, Units.val_mul, Units.val_mul,
        charpoly_mul_comm])
  rwa [Fintype.card_fin] at h

/-- The base change polynomial depends only on the twisted conjugacy class. -/
theorem charpoly_twistedNorm_eq_of_mk_eq {g h : GL (Fin (r + 1)) A}
    (H : TwistedConjClasses.mk (typeAGraphAutomorphism r A).toMonoidHom g =
      TwistedConjClasses.mk (typeAGraphAutomorphism r A).toMonoidHom h) :
    ((typeAGraphAutomorphism r A).toMonoidHom.twistedNorm 2 g).val.charpoly =
      ((typeAGraphAutomorphism r A).toMonoidHom.twistedNorm 2 h).val.charpoly := by
  obtain ⟨x, rfl⟩ := TwistedConjClasses.mk_eq_mk_iff.1 H
  have hx : (⇑(typeAGraphAutomorphism r A).toMonoidHom)^[2] x = x :=
    typeAGraphAutomorphism_typeAGraphAutomorphism r x
  rw [twistedNorm_mul_mul_inv_apply, hx, Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_inv,
    charpoly_units_conj]

/-- The determinants of twisted conjugate matrices differ by a square. -/
theorem isSquare_det_div_det_of_mk_eq {g h : GL (Fin (r + 1)) A}
    (H : TwistedConjClasses.mk (typeAGraphAutomorphism r A).toMonoidHom g =
      TwistedConjClasses.mk (typeAGraphAutomorphism r A).toMonoidHom h) :
    IsSquare (g.det / h.det) := by
  obtain ⟨x, rfl⟩ := TwistedConjClasses.mk_eq_mk_iff.1 H
  refine ⟨x.det, ?_⟩
  rw [map_mul, map_mul, map_inv, MulEquiv.coe_toMonoidHom, det_typeAGraphAutomorphism, inv_inv,
    mul_right_comm, mul_div_cancel_right]

/-- **The base change of a diagonal matrix.** If `g` is diagonal with entries `dᵢ`, then `g * θ g`
is diagonal with entries `dᵢ / d_{rev i}`. By `TauCeti.range_unitaryBaseChange` these entries form
a paired parameter, and every paired parameter arises. -/
theorem twistedNorm_typeAGraphAutomorphism_diagGL (d : Fin (r + 1) → Aˣ) :
    (typeAGraphAutomorphism r A).toMonoidHom.twistedNorm 2 (GeneralLinearGroup.diagonal d) =
      GeneralLinearGroup.diagonal (unitaryBaseChange (r + 1) A d) := by
  rw [twistedNorm_typeAGraphAutomorphism_two, typeAGraphAutomorphism_diagGL, ← map_mul]
  congr 1
  funext i
  simp [div_eq_mul_inv]

/-- The base change polynomial of a diagonal matrix is the polynomial of its paired parameter. -/
theorem charpoly_twistedNorm_typeAGraphAutomorphism_diagGL (d : Fin (r + 1) → Aˣ) :
    ((typeAGraphAutomorphism r A).toMonoidHom.twistedNorm 2
        (GeneralLinearGroup.diagonal d)).val.charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (unitaryBaseChange (r + 1) A d i : A)) := by
  rw [twistedNorm_typeAGraphAutomorphism_diagGL, GeneralLinearGroup.coe_diagonal_apply,
    charpoly_diagonal]

/-- Multiplying the entries `dᵢ` of a diagonal matrix by `xᵢ x_{rev i}` does not change its twisted
conjugacy class. -/
theorem mk_diagGL_mul_mul_rev (d x : Fin (r + 1) → Aˣ) :
    TwistedConjClasses.mk (typeAGraphAutomorphism r A).toMonoidHom
        (GeneralLinearGroup.diagonal fun i ↦ d i * (x i * x i.rev)) =
      TwistedConjClasses.mk (typeAGraphAutomorphism r A).toMonoidHom
        (GeneralLinearGroup.diagonal d) := by
  refine TwistedConjClasses.mk_eq_mk_iff.2 ⟨GeneralLinearGroup.diagonal x, ?_⟩
  rw [MulEquiv.coe_toMonoidHom, typeAGraphAutomorphism_diagGL, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  funext i
  simp [mul_comm (x i), mul_assoc]

/-- Permuting the entries of a diagonal matrix by a permutation that commutes with the reversal
does not change its twisted conjugacy class, if the entries are corrected by the signs of the
automorphism. -/
theorem mk_diagGL_comp_perm (d : Fin (r + 1) → Aˣ) {σ : Equiv.Perm (Fin (r + 1))}
    (hσ : Commute σ Fin.revPerm) :
    TwistedConjClasses.mk (typeAGraphAutomorphism r A).toMonoidHom
        (GeneralLinearGroup.diagonal fun i ↦
          d (σ i) * ((-1) ^ (σ i : ℕ) / (-1) ^ (i : ℕ))) =
      TwistedConjClasses.mk (typeAGraphAutomorphism r A).toMonoidHom
        (GeneralLinearGroup.diagonal d) := by
  refine TwistedConjClasses.mk_eq_mk_iff.2 ⟨permutationGL σ⁻¹, ?_⟩
  rw [MulEquiv.coe_toMonoidHom, typeAGraphAutomorphism_permutationGL r hσ.inv_left]
  simp only [_root_.mul_inv_rev, inv_inv]
  rw [← mul_assoc, ← mul_assoc, mul_assoc (permutationGL _), ← map_mul,
    permutationGL_mul_diagGL_mul_inv, ← map_inv, ← map_mul]
  congr 1
  funext i
  simp [div_eq_mul_inv, mul_assoc]

/-- **The base change polynomial determines the twisted conjugacy class.** Two invertible diagonal
matrices over a domain are `θ`-twisted conjugate if and only if their base changes have the same
characteristic polynomial and the quotient of their determinants is a square. -/
theorem mk_diagGL_eq_mk_diagGL_iff [IsDomain A] {d e : Fin (r + 1) → Aˣ} :
    TwistedConjClasses.mk (typeAGraphAutomorphism r A).toMonoidHom
          (GeneralLinearGroup.diagonal d) =
        TwistedConjClasses.mk (typeAGraphAutomorphism r A).toMonoidHom
          (GeneralLinearGroup.diagonal e) ↔
      ((typeAGraphAutomorphism r A).toMonoidHom.twistedNorm 2
            (GeneralLinearGroup.diagonal d)).val.charpoly =
          ((typeAGraphAutomorphism r A).toMonoidHom.twistedNorm 2
            (GeneralLinearGroup.diagonal e)).val.charpoly ∧
        IsSquare ((GeneralLinearGroup.diagonal d).det / (GeneralLinearGroup.diagonal e).det) := by
  refine ⟨fun h ↦ ⟨charpoly_twistedNorm_eq_of_mk_eq h, isSquare_det_div_det_of_mk_eq h⟩, ?_⟩
  rintro ⟨hP, hsq⟩
  have hmem (d : Fin (r + 1) → Aˣ) :
      unitaryBaseChange (r + 1) A d ∈ pairedUnitaryParameters (r + 1) A :=
    range_unitaryBaseChange.le ⟨d, rfl⟩
  rw [charpoly_twistedNorm_typeAGraphAutomorphism_diagGL,
    charpoly_twistedNorm_typeAGraphAutomorphism_diagGL,
    prod_X_sub_C_eq_iff_exists_perm_of_mem_pairedUnitaryParameters (hmem d) (hmem e)] at hP
  obtain ⟨σ, hσ, hσe⟩ := hP
  have hσr := Fin.commute_revPerm_iff.1 hσ
  -- the sign at `i.rev` is the sign at `i` up to a factor that does not depend on `i`
  have hsign (i : Fin (r + 1)) : (-1 : Aˣ) ^ (i.rev : ℕ) = (-1) ^ r * (-1) ^ (i : ℕ) := by
    rw [← pow_add, Fin.val_rev, neg_one_pow_congr]
    grind
  -- after the permutation `σ`, the quotient of the two tuples is invariant under the reversal
  have hz (i : Fin (r + 1)) :
      e i.rev / (d (σ i.rev) * ((-1) ^ (σ i.rev : ℕ) / (-1) ^ (i.rev : ℕ))) =
        e i / (d (σ i) * ((-1) ^ (σ i : ℕ) / (-1) ^ (i : ℕ))) := by
    have h : d (σ i) / d (σ i).rev = e i / e i.rev := by simpa using congrFun hσe i
    rw [hσr, hsign, hsign, mul_div_mul_left_eq_div, ← div_div, ← div_div]
    congr 1
    rw [div_eq_div_iff_mul_eq_mul] at h ⊢
    rw [mul_comm, h, mul_comm]
  have hz' : IsSquare (∏ i, e i / (d (σ i) * ((-1) ^ (σ i : ℕ) / (-1) ^ (i : ℕ)))) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_div_distrib,
      Equiv.prod_comp σ d, Equiv.prod_comp σ fun i ↦ (-1 : Aˣ) ^ (i : ℕ), div_self', mul_one]
    simpa [det_diagGL] using hsq.inv
  obtain ⟨x, hx⟩ := Fin.exists_mul_rev_eq_iff.2 ⟨hz, hz'⟩
  rw [← mk_diagGL_comp_perm d hσ, ← mk_diagGL_mul_mul_rev _ x]
  simp only [hx, mul_div_cancel]

end CommRing

/-- Two invertible diagonal matrices over an algebraically closed field are `θ`-twisted conjugate
if and only if their base changes have the same characteristic polynomial. -/
theorem mk_diagGL_eq_mk_diagGL_iff_of_isAlgClosed [Field A] [IsAlgClosed A]
    {d e : Fin (r + 1) → Aˣ} :
    TwistedConjClasses.mk (typeAGraphAutomorphism r A).toMonoidHom
          (GeneralLinearGroup.diagonal d) =
        TwistedConjClasses.mk (typeAGraphAutomorphism r A).toMonoidHom
          (GeneralLinearGroup.diagonal e) ↔
      ((typeAGraphAutomorphism r A).toMonoidHom.twistedNorm 2
            (GeneralLinearGroup.diagonal d)).val.charpoly =
          ((typeAGraphAutomorphism r A).toMonoidHom.twistedNorm 2
            (GeneralLinearGroup.diagonal e)).val.charpoly := by
  refine mk_diagGL_eq_mk_diagGL_iff.trans (and_iff_left ?_)
  generalize (GeneralLinearGroup.diagonal d).det / (GeneralLinearGroup.diagonal e).det = u
  obtain ⟨z, hz⟩ := IsAlgClosed.isSquare (u : A)
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hz
  exact ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩

end TauCeti
