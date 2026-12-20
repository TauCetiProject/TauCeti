/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.Algebra.Module.Rat

/-!
# Restriction to a finite-index subgroup in degree one

Restriction detects coboundaries by the restriction–corestriction identity in degree one.
The criterion requires bijective multiplication by the index. This holds for rational
coefficients when the index is finite.
-/

public section

namespace groupCohomology

universe u

variable {G M : Type u} [Group G] [AddCommGroup M] [DistribMulAction G M] {c : G → M}

/-- Restriction detects coboundaries when multiplication by the index is bijective. -/
theorem IsCocycle₁.isCoboundary₁_of_restrict_of_bijective (hc : IsCocycle₁ c)
    (H : Subgroup G) (h : IsCoboundary₁ (fun g : H => c g))
    (hn : Function.Bijective (fun m : M => H.index • m)) : IsCoboundary₁ c := by
  let A := Rep.ofDistribMulAction (ULift.{u} ℤ) G M
  let f := cocyclesOfIsCocycle₁ (k := ULift.{u} ℤ) hc
  have hz : (resNatTrans (ULift.{u} ℤ) H.subtype 1).app A (H1π A f) = 0 := by
    obtain ⟨m, hm⟩ := h
    exact (resNatTrans_app_H1π_eq_zero_iff A f).mpr
      ⟨m, fun g hg ↦ hm ⟨g, hg⟩⟩
  rw [resNatTrans_app] at hz
  have hinj := TauCeti.groupCohomology.map_subtype_injective_of_bijective_nsmul H (A := A) hn 1
  exact isCoboundary₁_of_mem_coboundaries₁ (k := ULift.{u} ℤ) c
    ((H1π_eq_zero_iff f).mp (hinj (hz.trans (map_zero _).symm)))

variable [Module ℚ M]

/-- Restriction to a finite-index subgroup detects rational coboundaries. -/
theorem IsCocycle₁.isCoboundary₁_of_restrict_of_finiteIndex (hc : IsCocycle₁ c)
    (H : Subgroup G) [H.FiniteIndex] (h : IsCoboundary₁ (fun g : H => c g)) :
    IsCoboundary₁ c :=
  hc.isCoboundary₁_of_restrict_of_bijective H h (by
    simpa only [natCast_zsmul] using TauCeti.bijective_zsmul_of_ne_zero ℚ (M := M)
      (Int.natCast_ne_zero.mpr H.index_ne_zero))

end groupCohomology
