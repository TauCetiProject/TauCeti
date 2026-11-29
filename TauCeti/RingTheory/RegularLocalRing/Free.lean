/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CohenMacaulay.Maximal.Basic
public import TauCeti.RingTheory.RegularLocalRing.AuslanderBuchsbaum.Basic
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Maximal Cohen–Macaulay modules over regular local rings

A finite module over a regular local ring is free if its depth is at least the dimension of the
ring (`TauCeti.IsRegularLocalRing.isMaximalCohenMacaulay_iff_free`). In particular, a Cohen–Macaulay
module whose support has the full dimension of the ring is free. The full-support-dimension
hypothesis is essential: a quotient by a parameter is Cohen–Macaulay but need not be free.

The proof uses `ModuleCat.projectiveDimension_add_depth_eq_ringKrullDim`.

## References

* [The Stacks Project, Lemma 10.106.6](https://stacks.math.columbia.edu/tag/00NT).
* [The Stacks Project, Proposition 10.110.1](https://stacks.math.columbia.edu/tag/00O7).
-/

public section

open CategoryTheory IsLocalRing

universe v u

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] [Small.{v} R]

namespace TauCeti.IsRegularLocalRing

variable (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- A finite module over a regular local ring is free if its depth is at least the dimension of
the ring. This formulation also allows the zero module, whose depth is infinite. -/
theorem free_of_ringKrullDim_le_depth
    (hdepth : ringKrullDim R ≤ (depth (ModuleCat.of R M) : WithBot ℕ∞)) : Module.Free R M := by
  cases subsingleton_or_nontrivial M
  · exact Module.Free.of_subsingleton R M
  have h := (ModuleCat.projectiveDimension_add_depth_eq_ringKrullDim (ModuleCat.of R M)).le
  have hd : (depth (ModuleCat.of R M) : WithBot ℕ∞) = ringKrullDim R :=
    le_antisymm
      (IsLocalRing.depth_le_supportDim.trans (Module.supportDim_le_ringKrullDim R M)) hdepth
  rw [hd, ← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)] at h
  have hp : projectiveDimension (ModuleCat.of R M) ≤ 0 :=
    ENat.WithBot.add_le_add_natCast_right_iff.mp (by simpa only [zero_add] using h)
  have : Projective (ModuleCat.of R M) :=
    projective_iff_hasProjectiveDimensionLT_one.mpr ((projectiveDimension_le_iff _ 0).mp hp)
  have : Module.Projective R M := (IsProjective.iff_projective M).mpr this
  exact Module.free_of_flat_of_isLocalRing

/-- **A maximal Cohen–Macaulay module over a regular local ring is free.** Here maximality means
that the dimension of the support equals the dimension of the ring; Cohen–Macaulayness alone
does not suffice. Stacks, Lemma 10.106.6 (00NT). -/
@[stacks 00NT]
theorem free_of_isCohenMacaulay (hM : Module.IsCohenMacaulay R M)
    (hdim : Module.supportDim R M = ringKrullDim R) : Module.Free R M := by
  cases subsingleton_or_nontrivial M
  · exact Module.Free.of_subsingleton R M
  exact free_of_ringKrullDim_le_depth M (hdim ▸ hM.depth_eq.ge)

/-- **Maximal Cohen–Macaulay modules over a regular local ring are free.** A finite module over a
regular local ring is maximal Cohen–Macaulay if and only if it is free. -/
theorem isMaximalCohenMacaulay_iff_free : Module.IsMaximalCohenMacaulay R M ↔ Module.Free R M :=
  ⟨fun h ↦ free_of_ringKrullDim_le_depth M h.ringKrullDim_le_depth,
    fun _ ↦ isCohenMacaulay.isMaximalCohenMacaulay_of_free M⟩

end TauCeti.IsRegularLocalRing
