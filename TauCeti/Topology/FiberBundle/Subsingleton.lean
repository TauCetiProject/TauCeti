/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Fibre bundles whose model fibre is a point

When the model fibre `F` is a point, so is every fibre, and the projection of a fibre bundle with
a chosen point `0` in each fibre is a homeomorphism onto the base whose inverse is the zero
section (`TauCeti.projHomeomorphOfSubsingleton`). Two such bundles over the same base are
therefore compared by the homeomorphism `TauCeti.rankZeroHomeomorph`, projection followed by the
zero section of the other bundle. It is the only map of total spaces over the identity of the
base (`TauCeti.eq_rankZeroHomeomorph`), and it commutes with pull-back
(`TauCeti.rankZeroHomeomorph_pullback`).

## References

* Husemoller, *Fibre Bundles*, third edition, Chapter 3, Section 2, pp. 26–27.
* May, *A Concise Course in Algebraic Topology*, Chapter 18, pp. 137–138.
-/

public section
noncomputable section

open Bundle

namespace TauCeti

section Subsingleton

variable {B : Type*} [TopologicalSpace B]
  (F : Type*) [TopologicalSpace F] [Subsingleton F]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ b, Zero (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle F E]

/-- The projection of a fibre bundle whose model fibre is a point is a homeomorphism onto the
base, with inverse the zero section. -/
def projHomeomorphOfSubsingleton : TotalSpace F E ≃ₜ B :=
  ((Equiv.ofBijective (π F E) (bijective_proj_of_subsingleton F E)).toHomeomorphOfContinuousOpen
    (FiberBundle.continuous_proj F E) (FiberBundle.isOpenMap_proj F E)).changeInv
    (zeroSection F E) fun _ ↦ rfl

@[simp]
theorem projHomeomorphOfSubsingleton_apply (v : TotalSpace F E) :
    projHomeomorphOfSubsingleton F E v = v.proj :=
  (rfl)

@[simp]
theorem projHomeomorphOfSubsingleton_symm_apply (b : B) :
    (projHomeomorphOfSubsingleton F E).symm b = zeroSection F E b :=
  (rfl)

variable (F' : Type*) [TopologicalSpace F'] [Subsingleton F']
  (E' : B → Type*) [TopologicalSpace (TotalSpace F' E')] [∀ b, Zero (E' b)]
  [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E']

/-- The comparison of two fibre bundles over the same base whose model fibres are points: the
projection of the first followed by the zero section of the second. -/
def rankZeroHomeomorph : TotalSpace F E ≃ₜ TotalSpace F' E' :=
  (projHomeomorphOfSubsingleton F E).trans (projHomeomorphOfSubsingleton F' E').symm

/-- The comparison sends a point to the zero of the target fibre over its projection. -/
@[simp]
theorem rankZeroHomeomorph_apply (v : TotalSpace F E) :
    rankZeroHomeomorph F E F' E' v = zeroSection F' E' v.proj :=
  (rfl)

/-- The inverse comparison sends a point to the zero of the source fibre over its projection. -/
@[simp]
theorem rankZeroHomeomorph_symm_apply (v : TotalSpace F' E') :
    (rankZeroHomeomorph F E F' E').symm v = zeroSection F E v.proj :=
  (rfl)

/-- Any map over the identity of the base is the comparison, since the target fibres are
points. -/
theorem eq_rankZeroHomeomorph (h : TotalSpace F E → TotalSpace F' E')
    (hh : ∀ v, (h v).proj = v.proj) : h = rankZeroHomeomorph F E F' E' :=
  funext fun v ↦ (bijective_proj_of_subsingleton F' E').injective <| by
    rw [hh, rankZeroHomeomorph_apply, zeroSection_proj]

section Pullback

variable {B' : Type*} [TopologicalSpace B'] (f : C(B', B))

/-- The zero of a fibre of a pull-back is the zero of the corresponding fibre. -/
local instance rankZeroPullbackFiberZero {G : B → Type*} [∀ b, Zero (G b)] (b' : B') :
    Zero (((⇑f) *ᵖ G) b') :=
  inferInstanceAs (Zero (G (f b')))

/-- The comparison commutes with the canonical maps of pull-backs. -/
theorem rankZeroHomeomorph_pullback (v : TotalSpace F ((⇑f) *ᵖ E)) :
    rankZeroHomeomorph F E F' E' (Pullback.lift f v) =
      Pullback.lift f (rankZeroHomeomorph F ((⇑f) *ᵖ E) F' ((⇑f) *ᵖ E') v) :=
  (rfl)

end Pullback

end Subsingleton

end TauCeti
