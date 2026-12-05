/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ProjectiveRepresentation.PGL.Basic
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.SchurMultiplier

/-!
# The Schur class of a projective representation depends only on its image in `PGL`

Two projective representations on a module with a finite nonempty basis `b` that have the same
image `toPGL b` in `PGL_ι(k)` have matrices differing by scalars, so they have the same class in
the Schur multiplier (`TauCeti.IsProjectiveRep.cohomologyClass_eq_of_toPGL_eq`).

## Main results

* `TauCeti.IsProjectiveRep.cohomologyClass_eq_of_toPGL_eq`: projective representations with the
  same image in `PGL_ι(k)` have the same class in the Schur multiplier.
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti

variable {k G : Type} [CommRing k] [Group G] {V : Type*} [AddCommGroup V] [Module k V]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Projective representations with the same image in `PGL_ι(k)` have the same class** in the
Schur multiplier: their matrices in the basis `b` differ by scalars. -/
theorem IsProjectiveRep.cohomologyClass_eq_of_toPGL_eq {ρ ρ' : G → V ≃ₗ[k] V}
    {α β : G → G → kˣ} (h : IsProjectiveRep ρ α) (h' : IsProjectiveRep ρ' β)
    (b : Module.Basis ι k V) (hb : h'.toPGL b = h.toPGL b) :
    h'.cohomologyClass = h.cohomologyClass := by
  let : FaithfulSMul k V := .of_injective _ b.equivFun.symm.injective
  have hc (g : G) : ∃ c : kˣ, ρ' g = (ρ g).trans (LinearEquiv.smulOfUnit c) := by
    have hg := DFunLike.congr_fun hb g
    rw [IsProjectiveRep.toPGL_apply, IsProjectiveRep.toPGL_apply] at hg
    obtain ⟨c, hc⟩ := ProjGenLinGroup.mk_eq_mk_iff.1 hg.symm
    refine ⟨c, b.toGL.injective ?_⟩
    have hz : GeneralLinearGroup.scalar ι c ∈ Subgroup.center (GL ι k) := by
      rw [GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨c, rfl⟩
    rw [← hc, ← LinearEquiv.mul_eq_trans, map_mul, Module.Basis.toGL_smulOfUnit]
    exact Subgroup.mem_center_iff.1 hz _
  choose c hc using hc
  exact h.cohomologyClass_eq_of_eq_smul h' c hc

end TauCeti
