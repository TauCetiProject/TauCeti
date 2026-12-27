/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.SplitAlgebra.Basic

/-!
# Splittings of projective faithfully flat algebras

The scalar inclusion of a projective faithfully flat algebra admits a linear retraction.
-/

public section

namespace TauCeti

/-- A faithfully flat algebra that is projective as a module is split. -/
theorem splitAlgebra_of_projective_of_faithfullyFlat {A B : Type*} [CommRing A] [Ring B]
    [Algebra A B] [Module.Projective A B] [Module.FaithfullyFlat A B] : SplitAlgebra A B := by
  classical
  apply (splitAlgebra_iff_range_eval_eq_top A B).mpr
  by_contra h
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (LinearMap.range (Module.Dual.eval A B 1)) h
  obtain ⟨s, hs⟩ := (inferInstance : Module.Projective A B).out
  have hOne : (1 : B) = ∑ b ∈ (s 1).support, (s 1) b • b := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, id_eq] using (hs 1).symm
  refine Module.FaithfullyFlat.submodule_ne_top (M := B) hm
    (Submodule.eq_top_iff'.mpr fun x ↦ ?_)
  rw [← mul_one x, hOne, Finset.mul_sum]
  refine Submodule.sum_mem _ fun b _ ↦ ?_
  have hb : (s 1) b ∈ m := hle ⟨(FunLike.evalLinearMap _ _ b).comp s, rfl⟩
  simpa only [Algebra.mul_smul_comm] using
    Submodule.smul_mem_smul hb (Submodule.mem_top : x * b ∈ (⊤ : Submodule A B))

end TauCeti
