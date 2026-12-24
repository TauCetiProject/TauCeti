/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant.Quotient.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Jacobson.Semiprimary
import TauCeti.LinearAlgebra.Charpoly.Nilpotent
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Kernel of the determinant of a matrix representation

For an algebra homomorphism `ρ` to a matrix algebra, the kernel of the polynomial law
`det ∘ ρ` can exceed the kernel of `ρ`. For example, on upper triangular matrices it contains
the strictly upper triangular matrices. Its image under `ρ` lies in the Jacobson radical
of the image algebra. Thus a semisimple image algebra gives equality of the two kernels
(`TauCeti.Determinant.ker_algHomDet_of_isSemisimpleRing`).

This is the kernel assertion in the semisimple reconstruction theorem of
[Chenevier, Theorem 2.12](https://arxiv.org/abs/0809.0415). The kernel computation itself
does not require a field or invertibility of a factorial.

The determinant of a full matrix algebra `M_ι(A)` is faithful over every commutative ring `A`
(`TauCeti.Determinant.ker_algHomDet_id`). Hence the two kernels also agree when `ρ` is surjective,
although `M_ι(A)` need not be semisimple (`TauCeti.Determinant.ker_algHomDet_of_surjective`), and
the kernel of a pair `(ρ, ρ')` of surjections onto matrix algebras is the intersection of the
kernels of their determinants (`TauCeti.Determinant.ker_prod_eq_inf_ker_algHomDet`).
-/

public section

namespace TauCeti.Determinant

variable {A R ι : Type*} [CommRing A] [Ring R] [Algebra A R] [Fintype ι] [DecidableEq ι]
    (ρ : R →ₐ[A] Matrix ι ι A)

/-- Every element killed by the representation lies in the determinant kernel. -/
theorem ker_le_ker_algHomDet : TwoSidedIdeal.ker ρ ≤ (algHomDet ρ).ker := by
  have h := (algHomDet (AlgHom.id A (Matrix ι ι A))).ker_le_ker_comap ρ
  rwa [algHomDet_comap, AlgHom.id_comp] at h

/-- The image of the determinant kernel lies in the radical of the image algebra. -/
theorem rangeRestrict_mem_jacobson_of_mem_ker_algHomDet {x : R}
    (hx : x ∈ (algHomDet ρ).ker) : ρ.rangeRestrict x ∈ Ring.jacobson ρ.range := by
  apply TauCeti.Ring.mem_jacobson_of_forall_isNilpotent_mul
  intro y
  obtain ⟨z, rfl⟩ := ρ.rangeRestrict_surjective y
  rw [← _root_.map_mul ρ.rangeRestrict]
  refine (IsNilpotent.map_iff (f := ρ.range.val) Subtype.val_injective).mp ?_
  have hz : z * x - 0 ∈ (algHomDet ρ).ker := by
    rw [sub_zero]
    exact (algHomDet ρ).ker.mul_mem_left z x hx
  have h := (algHomDet ρ).charpoly_eq_of_sub_mem_ker hz
  rw [charpoly_algHomDet, charpoly_algHomDet, _root_.map_zero, Matrix.charpoly_zero] at h
  rw [Subalgebra.val_apply, AlgHom.coe_codRestrict]
  exact ⟨_, Matrix.pow_eq_zero_of_charpoly_eq_X_pow h⟩

/-- The determinant law detects the representation kernel if the radical of the image
algebra vanishes. -/
theorem ker_algHomDet_of_jacobson_eq_bot (h : Ring.jacobson ρ.range = ⊥) :
    (algHomDet ρ).ker = TwoSidedIdeal.ker ρ := by
  refine le_antisymm (fun x hx ↦ ?_) (ker_le_ker_algHomDet ρ)
  have he := rangeRestrict_mem_jacobson_of_mem_ker_algHomDet ρ hx
  rw [h, Ideal.mem_bot] at he
  apply (TwoSidedIdeal.mem_ker ρ).mpr
  simpa using congrArg Subtype.val he

/-- **Kernel of a semisimple matrix realization.** The polynomial law `det ∘ ρ` has exactly
the kernel of `ρ` when the image algebra is semisimple. -/
theorem ker_algHomDet_of_isSemisimpleRing [IsSemisimpleRing ρ.range] :
    (algHomDet ρ).ker = TwoSidedIdeal.ker ρ :=
  ker_algHomDet_of_jacobson_eq_bot ρ (IsSemisimpleRing.jacobson_eq_bot _)

omit [Ring R] [Algebra A R] in
/-- **The determinant of a matrix algebra is faithful**: over any commutative ring `A`, the kernel
of `det : M_ι(A) → A` is zero. -/
theorem ker_algHomDet_id : (algHomDet (AlgHom.id A (Matrix ι ι A))).ker = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ (TwoSidedIdeal.mem_bot _).mpr (Matrix.ext fun i j ↦ ?_)
  -- The kernel is an ideal, so it contains `E_ii x E_ji = x_ij E_ii`, and `det(1 + x_ij E_ii)` is
  -- `1 + x_ij`; this must equal `det 1 = 1`.
  have hmem : Matrix.single i i (x i j) ∈ (algHomDet (AlgHom.id A (Matrix ι ι A))).ker := by
    simpa using TwoSidedIdeal.mul_mem_right _ _ (Matrix.single j i 1)
      (TwoSidedIdeal.mul_mem_left _ (Matrix.single i i 1) _ hx)
  have h := (algHomDet (AlgHom.id A (Matrix ι ι A))).apply_eq_of_sub_mem_ker
    (x := 1 + Matrix.single i i (x i j)) (y := 1) (by simpa using hmem)
  rw [algHomDet_apply, algHomDet_apply, AlgHom.id_apply, AlgHom.id_apply, Matrix.det_one,
    ← Matrix.diagonal_single, ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal,
    Finset.prod_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp)] at h
  simpa using h

/-- For a surjective algebra map `ρ : R → M_ι(A)`, the kernel of `det ∘ ρ` is the kernel of `ρ`. -/
theorem ker_algHomDet_of_surjective (hρ : Function.Surjective ρ) :
    (algHomDet ρ).ker = TwoSidedIdeal.ker ρ := by
  have h := (algHomDet (AlgHom.id A (Matrix ι ι A))).ker_comap_of_surjective hρ
  rw [algHomDet_comap, AlgHom.id_comp, ker_algHomDet_id] at h
  rw [h]
  ext x
  simp [TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_ker]

/-- For surjective algebra maps `ρ : R → M_ι(A)` and `ρ' : R → M_κ(A)`, the kernel of
`(ρ, ρ') : R → M_ι(A) × M_κ(A)` is `Ker(det ∘ ρ) ∩ Ker(det ∘ ρ')`. -/
theorem ker_prod_eq_inf_ker_algHomDet {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ρ' : R →ₐ[A] Matrix κ κ A} (hρ : Function.Surjective ρ) (hρ' : Function.Surjective ρ') :
    TwoSidedIdeal.ker (ρ.prod ρ') = (algHomDet ρ).ker ⊓ (algHomDet ρ').ker := by
  rw [ker_algHomDet_of_surjective ρ hρ, ker_algHomDet_of_surjective ρ' hρ']
  ext x
  simp [TwoSidedIdeal.mem_ker, TwoSidedIdeal.mem_inf, Prod.ext_iff]

end TauCeti.Determinant
