/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TensorProduct.BaseChange
public import TauCeti.RingTheory.LocalRing.RamificationGroup.Basic
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Flat

/-!
# Lower ramification groups after flat scalar extension

Unlike passage to a completion, residue enlargement need not give a dense inclusion.
Serre's generator criterion tests the action on the generators `1 ⊗ b`, and faithful
flatness reflects membership in each power of the maximal ideal.
-/

public section

open TensorProduct IsLocalRing
open Algebra.TensorProduct

attribute [local instance] rightAlgebra rightMulSemiringAction

namespace TauCeti.IsLocalRing

variable (G : Type*) [Group G] {R A B : Type*} [CommSemiring R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] [MulSemiringAction G B] [SMulCommClass G R B]

section Flat

variable [Module.Flat B (A ⊗[R] B)] [IsLocalRing B] [IsLocalRing (A ⊗[R] B)]
  (hm : (maximalIdeal B).map (algebraMap B (A ⊗[R] B)) = maximalIdeal (A ⊗[R] B))
include hm

/-- Flat base change preserving the maximal ideal preserves all lower ramification groups. -/
theorem ramificationGroup_tensorProduct (i : ℤ) :
    ramificationGroup G (A ⊗[R] B) i = ramificationGroup G B i := by
  have : IsLocalHom (algebraMap B (A ⊗[R] B)) := ((local_hom_tfae _).out 1 3).mpr hm.le
  have : Module.FaithfullyFlat B (A ⊗[R] B) := .of_flat_of_isLocalHom
  ext σ
  rw [mem_ramificationGroup_iff_of_adjoin_eq_top
    (adjoin_one_tmul_image_eq_top (A := A) Set.univ (Algebra.adjoin_univ R B)),
    mem_ramificationGroup_iff, ← hm, ← Ideal.map_pow]
  simp only [Set.forall_mem_image, Set.mem_univ, forall_true_left,
    rightMulSemiringAction_smul_tmul]
  simp only [← right_algebraMap_apply, ← map_sub,
    ← Ideal.mem_comap, Ideal.comap_map_eq_self_of_faithfullyFlat]

end Flat

/-- The lower index of each element is unchanged, including infinite indices. -/
theorem lowerIndex_tensorProduct [IsDomain B] [IsDiscreteValuationRing B]
    [IsDomain (A ⊗[R] B)] [IsDiscreteValuationRing (A ⊗[R] B)]
    (hm : (maximalIdeal B).map (algebraMap B (A ⊗[R] B)) = maximalIdeal (A ⊗[R] B)) (σ : G) :
    lowerIndex (A ⊗[R] B) σ = lowerIndex B σ := by
  have := IsDiscreteValuationRing.faithfullyFlat_of_map_maximalIdeal_eq hm
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  simp only [natCast_le_lowerIndex_iff_mem_ramificationGroup, ramificationGroup_tensorProduct G hm]

end TauCeti.IsLocalRing
