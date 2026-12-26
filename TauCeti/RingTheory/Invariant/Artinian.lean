/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import TauCeti.Algebra.Ring.Action.Invariant
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Semisimple.Regular

/-!
# Fixed rings of reduced Artinian rings

The fixed ring of a monoid acting on a reduced Artinian ring is again Artinian.
Indeed, every fixed element has a fixed inner inverse, so extension of ideals reflects
inclusions and the descending chain condition descends.
-/

public section

namespace TauCeti.FixedPoints

variable (A G : Type*) [CommRing A] [Monoid G] [MulSemiringAction G A]

/-- The fixed ring of a monoid acting on a reduced Artinian ring is Artinian. -/
instance isArtinianRing_subring [IsArtinianRing A] [IsReduced A] :
    IsArtinianRing (_root_.FixedPoints.subring A G) := by
  let F := _root_.FixedPoints.subring A G
  have : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_of_isReduced A
  -- Although an inner inverse b of x need not be fixed, b * x * b is independent of b.
  have regular (x : F) : ∃ b : F, x * b * x = x := by
    obtain ⟨b, hb⟩ := IsSemisimpleRing.exists_mul_mul_eq_self (x : A)
    refine ⟨⟨b * x * b, _root_.FixedPoints.mem_subring.mpr fun g ↦ ?_⟩, Subtype.ext ?_⟩
    · have hg := congrArg (fun a : A ↦ g • a) hb
      simp only [smul_mul', _root_.FixedPoints.mem_subring.mp x.property g] at hg ⊢
      linear_combination (b + g • b) * (b * hg - (g • b) * hb)
    · simp only [Subring.coe_mul]
      linear_combination ((x : A) * b + 1) * hb
  -- Every element of the extended ideal is fixed by multiplication by an element of I.
  have localUnit (I : Ideal F) (y : A) (hy : y ∈ I.map F.subtype) :
      ∃ e ∈ I, F.subtype e * y = y := by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨b, hb⟩ := regular x
      exact ⟨x * b, I.mul_mem_right _ hx, congrArg F.subtype hb⟩
    | zero => exact ⟨0, I.zero_mem, mul_zero _⟩
    | add y z _ _ ihy ihz =>
      obtain ⟨e, he, hey⟩ := ihy
      obtain ⟨f, hf, hfz⟩ := ihz
      refine ⟨e + f - e * f, I.sub_mem (I.add_mem he hf) (I.mul_mem_right _ he), ?_⟩
      simp only [map_sub, map_add, map_mul]
      linear_combination (1 - F.subtype f) * hey + (1 - F.subtype e) * hfz
    | smul a y _ ih =>
      obtain ⟨e, he, hey⟩ := ih
      exact ⟨e, he, by rw [smul_eq_mul, mul_left_comm, hey]⟩
  have h : StrictMono (Ideal.map F.subtype) := by
    intro I J hIJ
    refine ⟨Ideal.map_mono hIJ.le, fun hJI ↦ hIJ.not_ge fun x hx ↦ ?_⟩
    obtain ⟨e, he, hex⟩ := localUnit I x (hJI (Ideal.mem_map_of_mem _ hx))
    exact (show e * x = x from Subtype.ext hex) ▸ I.mul_mem_right x he
  exact h.wellFoundedLT

end TauCeti.FixedPoints
