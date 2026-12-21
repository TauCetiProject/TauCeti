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

end TauCeti.Determinant
