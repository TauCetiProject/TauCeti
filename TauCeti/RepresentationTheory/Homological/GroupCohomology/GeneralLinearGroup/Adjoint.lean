/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.OfGL
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Algebra.CharP.Invertible
import Mathlib.Algebra.Field.ZMod
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Evaluation
import TauCeti.RepresentationTheory.OfGL.UpperUnipotent

/-!
# Vanishing of adjoint first cohomology for GL₂ over a prime field

For primes `p ≥ 5`, the lower-left entry of a cocycle at the upper transvection detects
its class. The relation `U D = D U²` with `D = diag(1, 2)` forces this entry to vanish.
This explains why the exceptional class for `SL₂(𝔽₅)` cannot extend to `GL₂(𝔽₅)`.

## References

* Clozel, Harris and Taylor, *Automorphy for some l-adic lifts of automorphic mod l
  Galois representations* (2008), proof of Corollary 2.5.4.
-/

public section

open Matrix Matrix.GeneralLinearGroup groupCohomology
open scoped MatrixGroups

namespace TauCeti.GL2

variable {p : ℕ} [Fact p.Prime] (k : Type) [CommRing k] [Algebra (ZMod p) k]

private theorem lowerLeft_eq_zero (t : (ZMod p)ˣ) (ht : (t : ZMod p) = 2)
    (h3 : IsUnit (3 : k))
    (c : cocycles₁ (Rep.of (adZeroRepresentation
      (GeneralLinearGroup.map (n := Fin 2) (algebraMap (ZMod p) k))))) :
    (c (upperRightHom 1) : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
  let U := upperRightHom (1 : ZMod p)
  let D := GeneralLinearGroup.diagonal ![1, t]
  let ρ := GeneralLinearGroup.map (n := Fin 2) (algebraMap (ZMod p) k)
  have hu : ρ U = upperRightHom 1 := by rw [GeneralLinearGroup.map_upperRightHom, map_one]
  have he : U * D = D * (U * U) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, D, ht, Matrix.mul_apply, Fin.sum_univ_two, one_add_one_eq_two]
  have hd (X : Matrix (Fin 2) (Fin 2) k) : adRepresentation ρ D X 1 0 = 2 * X 1 0 := by
    rw [adRepresentation_apply, ← map_inv]
    unfold D
    rw [← map_inv]
    simp only [ρ, Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.map_apply,
      coe_diagonal_apply_apply]
    simp [ht, map_ofNat]
  have h := congrArg c he
  simp only [cocycles₁_map_mul, map_add] at h
  have hx := congrArg (fun X : LinearMap.ker (traceLinearMap (Fin 2) k k) ↦
    (X : Matrix (Fin 2) (Fin 2) k) 1 0) h
  dsimp only [ρ] at hd hu
  simp only [Submodule.coe_add, Matrix.add_apply, coe_adZeroRepresentation_apply,
    hd, adRepresentation_apply_of_upperRightHom _ hu] at hx
  -- The common contribution from D cancels, leaving x = 4x.
  apply h3.mul_right_inj.mp
  rw [mul_zero]
  simp [U] at hx ⊢
  grind

/-- For `p ≥ 5`, the trace-zero adjoint of the standard representation of `GL₂(𝔽ₚ)`
has trivial first cohomology over every commutative `𝔽ₚ`-algebra. -/
theorem subsingleton_H1_adZeroRepresentation (hp : 5 ≤ p) :
    Subsingleton (H1 (Rep.of (adZeroRepresentation
      (GeneralLinearGroup.map (n := Fin 2) (algebraMap (ZMod p) k))))) := by
  have h2 : IsUnit (2 : ZMod p) :=
    (CharP.isUnit_ofNat_iff Fact.out).2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3 : IsUnit (3 : ZMod p) :=
    (CharP.isUnit_ofNat_iff Fact.out).2 (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h2k := h2.map (algebraMap (ZMod p) k)
  have h3k := h3.map (algebraMap (ZMod p) k)
  rw [map_ofNat] at h2k h3k
  let U := upperRightHom (1 : ZMod p)
  let ρ := GeneralLinearGroup.map (n := Fin 2) (algebraMap (ZMod p) k)
  have hu : ρ U = upperRightHom 1 := by rw [GeneralLinearGroup.map_upperRightHom, map_one]
  have hgen : Subgroup.zpowers U = upperUnitriangularGroup (Fin 2) (ZMod p) := by
    refine le_antisymm (Subgroup.zpowers_le.mpr
      (UpperUnitriangularGroup.upperRightHom_mem_upperUnitriangularGroup _)) ?_
    intro g hg
    let b := (UpperUnitriangularGroup.finTwoCoord ⟨g, hg⟩).toAdd
    have hb : U ^ b.val = g := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      exact UpperUnitriangularGroup.upperRightHom_toAdd_finTwoCoord ⟨g, hg⟩
    exact hb ▸ (Subgroup.zpowers U).pow_mem (Subgroup.mem_zpowers U) b.val
  have hcop : (Subgroup.zpowers U).index.Coprime p := by
    rw [hgen, Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
    exact not_dvd_index_upperUnitriangularGroup _ _ _
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  refine H1_induction_on x fun c ↦ ?_
  apply groupCohomology.map_subtype_injective_of_coprime (Subgroup.zpowers U)
    (A := Rep.of (adZeroRepresentation ρ)) (m := p) ?_ hcop 1
  · rw [map_zero, ← resNatTrans_app, resNatTrans_app_H1π_zpowers_eq_zero_iff, Rep.of_ρ,
      mem_range_adZeroRepresentation_sub_one_iff_of_upperRightHom _ hu h2k]
    exact lowerLeft_eq_zero k h2.unit h2.unit_spec h3k c
  · intro v
    rw [← Nat.cast_smul_eq_nsmul k, ← map_natCast (algebraMap (ZMod p) k),
      ZMod.natCast_self, map_zero, zero_smul]

end TauCeti.GL2
