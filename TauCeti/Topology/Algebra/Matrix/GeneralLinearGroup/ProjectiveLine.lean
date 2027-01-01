/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Elementary

/-!
# The big cell of the projective line

Let `F` be a topological field, `B` the upper triangular subgroup of `GL₂(F)`, `N` the upper
unitriangular subgroup and `w` the Weyl element. By the Bruhat decomposition the flag variety
`GL₂(F) ⧸ B`, which is the projective line over `F`, is the disjoint union of the base point `o = B`
and of the orbit `N w B`, on which `N` acts simply transitively. This file shows that the orbit map
`n ↦ n w B` is an open embedding of `N` into `GL₂(F) ⧸ B`.

## Main results

* `TauCeti.GL2Borel.range_mk_mul_weyl`: the image of `n ↦ n w B` is the complement of the base
  point.
* `TauCeti.GL2Borel.isOpenEmbedding_mk_mul_weyl`: `n ↦ n w B` is an open embedding.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §5.2 and §9.
-/

public section

open Matrix Topology

namespace TauCeti.GL2Borel

variable {F : Type*} [Field F]

/-- The upper unitriangular matrix with upper-right entry `t`. -/
private def unipotent (t : F) : unitriangularSubgroup (id : Fin 2 → Fin 2) F :=
  ⟨transvectionUnit Fin.zero_ne_one t, by
    rw [mem_unitriangularSubgroup, blockUnitriangular_iff_forall_le]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [transvection]⟩

private theorem unipotent_apply_zero_one (n : unitriangularSubgroup (id : Fin 2 → Fin 2) F) :
    unipotent ((n : GL (Fin 2) F) 0 1) = n := by
  have h := blockUnitriangular_iff_forall_le.1 ((mem_unitriangularSubgroup _).1 n.property)
  refine Subtype.ext (Units.ext (Matrix.ext fun i j ↦ ?_))
  fin_cases i <;> fin_cases j <;> simp [unipotent, transvection, h]

/-- The class of `g` is the class of `n w` for the unitriangular `n` with upper-right entry
`g₀₀ / g₁₀`. -/
private theorem mk_eq_mk_unipotent_mul_weyl {g : GL (Fin 2) F} (hg : g 1 0 ≠ 0) :
    (g : GL (Fin 2) F ⧸ GL2Borel F) =
      (unipotent (g 0 0 / g 1 0) * GL2WeylElement F : GL (Fin 2) F) := by
  rw [quotientMk_eq_quotientMk_transvectionUnit_mul_weyl (u := .mk0 _ hg) rfl, div_eq_mul_inv]
  rfl

private theorem mul_weyl_apply_one_zero (n : unitriangularSubgroup (id : Fin 2 → Fin 2) F) :
    (n * GL2WeylElement F : GL (Fin 2) F) 1 0 = 1 := by
  rw [← unipotent_apply_zero_one n]
  simp [unipotent, transvection, Matrix.mul_apply]

private theorem mul_weyl_apply_zero_zero (n : unitriangularSubgroup (id : Fin 2 → Fin 2) F) :
    (n * GL2WeylElement F : GL (Fin 2) F) 0 0 = (n : GL (Fin 2) F) 0 1 := by
  simp [Matrix.mul_apply]

/-- If `g` has the class of `n w`, then `g₁₀ ≠ 0` and `n` is determined by `g`. -/
private theorem eq_unipotent_of_mk_eq {g : GL (Fin 2) F}
    {n : unitriangularSubgroup (id : Fin 2 → Fin 2) F}
    (h : ((n * GL2WeylElement F : GL (Fin 2) F) : GL (Fin 2) F ⧸ GL2Borel F) = g) :
    g 1 0 ≠ 0 ∧ n = unipotent (g 0 0 / g 1 0) := by
  obtain ⟨b, hb, rfl⟩ : ∃ b ∈ GL2Borel F, g = n * GL2WeylElement F * b :=
    ⟨_, QuotientGroup.eq.1 h, by group⟩
  rw [mem_iff] at hb
  have hb0 : b 0 0 ≠ 0 := fun h0 ↦
    (isUnit_apply_one_zero_of_apply_zero_zero_eq_zero h0).ne_zero hb
  have h1 : (n * GL2WeylElement F * b : GL (Fin 2) F) 1 0 = b 0 0 := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_weyl_apply_one_zero, hb]
    simp
  have h0 : (n * GL2WeylElement F * b : GL (Fin 2) F) 0 0 = (n : GL (Fin 2) F) 0 1 * b 0 0 := by
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_weyl_apply_zero_zero, hb]
    simp
  rw [h1, h0, mul_div_cancel_right₀ _ hb0, unipotent_apply_zero_one]
  exact ⟨hb0, rfl⟩

/-- **The big cell of the projective line** is the complement of the base point. -/
theorem range_mk_mul_weyl :
    Set.range (fun n : unitriangularSubgroup (id : Fin 2 → Fin 2) F ↦
        ((n * GL2WeylElement F : GL (Fin 2) F) : GL (Fin 2) F ⧸ GL2Borel F)) =
      {((1 : GL (Fin 2) F) : GL (Fin 2) F ⧸ GL2Borel F)}ᶜ := by
  ext x
  induction x using QuotientGroup.induction_on with
  | H g =>
    rw [Set.mem_compl_singleton_iff, ne_eq, eq_comm (a := (g : GL (Fin 2) F ⧸ GL2Borel F)),
      QuotientGroup.eq, inv_one, one_mul, mem_iff]
    exact ⟨fun ⟨_, hn⟩ ↦ (eq_unipotent_of_mk_eq hn).1,
      fun hg ↦ ⟨_, (mk_eq_mk_unipotent_mul_weyl hg).symm⟩⟩

/-- The upper unitriangular subgroup acts freely on the big cell. -/
theorem injective_mk_mul_weyl :
    Function.Injective fun n : unitriangularSubgroup (id : Fin 2 → Fin 2) F ↦
      ((n * GL2WeylElement F : GL (Fin 2) F) : GL (Fin 2) F ⧸ GL2Borel F) := fun _ _ h ↦
  (eq_unipotent_of_mk_eq h).2.trans (eq_unipotent_of_mk_eq rfl).2.symm

/-- **The big cell of the projective line is open**, and `n ↦ n w B` is a homeomorphism of the
upper unitriangular subgroup onto it. -/
theorem isOpenEmbedding_mk_mul_weyl [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [T1Space F] :
    IsOpenEmbedding fun n : unitriangularSubgroup (id : Fin 2 → Fin 2) F ↦
      ((n * GL2WeylElement F : GL (Fin 2) F) : GL (Fin 2) F ⧸ GL2Borel F) := by
  refine .of_continuous_injective_isOpenMap (by fun_prop) injective_mk_mul_weyl fun U hU ↦ ?_
  -- The preimage of the image of `U` in `GL₂(F)` consists of the `g` with `g₁₀ ≠ 0` for which the
  -- unitriangular matrix with entry `g₀₀ / g₁₀` lies in `U`.
  have hcont : Continuous (unipotent : F → _) :=
    (continuous_transvectionUnit Fin.zero_ne_one).subtype_mk _
  have hentry (i j : Fin 2) : Continuous fun g : GL (Fin 2) F ↦ g i j :=
    Units.continuous_val.matrix_elem i j
  have hopen : IsOpen {g : GL (Fin 2) F | g 1 0 ≠ 0} := isOpen_ne.preimage (hentry 1 0)
  refine QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage.1 ?_
  convert ContinuousOn.isOpen_inter_preimage (f := fun g : GL (Fin 2) F ↦ g 0 0 / g 1 0)
    ((hentry 0 0).continuousOn.div (hentry 1 0).continuousOn fun _ hg ↦ hg) hopen
    (hU.preimage hcont) using 1
  ext g
  refine ⟨fun ⟨n, hn, h⟩ ↦ ?_, fun ⟨hg, hU⟩ ↦ ⟨_, hU, (mk_eq_mk_unipotent_mul_weyl hg).symm⟩⟩
  obtain ⟨hg, rfl⟩ := eq_unipotent_of_mk_eq h
  exact ⟨hg, hn⟩

end TauCeti.GL2Borel
