/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Algebra.Module.Torsion.Free
public import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.DirectSum.Supported

/-!
# Invariants of a diagonal representation

If a group acts by scalars on the summands of an internal direct sum, the fixed submodule
of a torsion-free module over a domain is the sum of the summands with trivial scalar action.
This applies to restrictions of split torus representations to abstract subgroups of points,
even when distinct weights agree on the subgroup. No finiteness of the group or of the
decomposition is needed.
-/

public section

namespace Representation

variable {R G V ι : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
  [IsCancelMulZero R] [Module.IsTorsionFree R V] (ρ : Representation R G V)

/-- A nonzero vector on which the group acts by scalars is fixed exactly when all those
scalars are one. Torsion-freeness rules out a nontrivial scalar fixing a nonzero vector. -/
theorem mem_invariants_iff_of_apply_eq_smul {v : V} {χ : G → R}
    (h : ∀ g, ρ g v = χ g • v) :
    v ∈ ρ.invariants ↔ v = 0 ∨ ∀ g, χ g = 1 := by
  by_cases hv : v = 0
  · simp [hv]
  rw [mem_invariants, or_iff_right hv]
  exact forall_congr' fun g ↦ by rw [h, ← smul_left_inj hv (r₁ := χ g) (r₂ := 1), one_smul]

/-- **Invariants of a diagonal action.** For an internal direct sum on which the action
is scalar on each summand, the invariants are precisely the sum over trivial weights. -/
theorem invariants_eq_iSup_of_isInternal [DecidableEq ι] {W : ι → Submodule R V}
    (hW : DirectSum.IsInternal W) (χ : ι → G → R)
    (h : ∀ i g, ∀ v ∈ W i, ρ g v = χ i g • v) :
    ρ.invariants = ⨆ i : {i // ∀ g, χ i g = 1}, W i := by
  let := hW.chooseDecomposition
  refine le_antisymm (fun v hv ↦ ?_) (iSup_le fun i v hv ↦ ?_)
  · apply (TauCeti.DirectSum.mem_iSup_iff_decompose_eq_zero W {i | ∀ g, χ i g = 1}).mpr
    intro i hi
    have hcomp : (DirectSum.decompose W v i : V) ∈ ρ.invariants := by
      rw [mem_invariants]
      intro g
      have hstable (j : ι) (w : V) (hw : w ∈ W j) : ρ g w ∈ W j := by
        rw [h j g w hw]
        exact (W j).smul_mem _ hw
      simpa only [LinearMap.toAddMonoidHom_coe, id_eq, (ρ.mem_invariants v).mp hv g] using
        DirectSum.map_decompose_shift W W (ρ g).toAddMonoidHom id Function.injective_id hstable i v
    exact ((ρ.mem_invariants_iff_of_apply_eq_smul
      (fun g ↦ h i g _ (DirectSum.decompose W v i).property)).mp hcomp).resolve_right hi
  · exact (ρ.mem_invariants_iff_of_apply_eq_smul (fun g ↦ h i g v hv)).mpr (.inr i.property)

end Representation
