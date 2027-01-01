/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import TauCeti.RingTheory.FormalGroup.TopNilpotentPoint.Hom
import TauCeti.Analysis.Normed.Ring.UnitBall
import TauCeti.RingTheory.FormalGroup.TopNilpotentPoint.Ideal

/-!
# Norms of the coordinates of formal-group points

Let `φ` be a ring homomorphism from a complete Hausdorff linearly topologized algebra `A` into the
closed unit ball of a seminormed ring. The coordinate of the image of a point `x` under a
homomorphism of formal groups is a multiple of the coordinate of `x`. So its image under `φ` has
norm at most `‖φ x‖` (`TauCeti.FormalGroupHom.norm_map_val_toTopNilpotentPointHom_le`). The
difference of two points `x` and `y` for the formal group law has the same norm under `φ` as the
difference of their coordinates
(`FormalGroup.TopNilpotentPoint.norm_map_val_sub`).
-/

public section

namespace TauCeti

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
  [IsTopologicalRing A] [IsLinearTopology A A] {F G : FormalGroup R}

/-- For a ring homomorphism `φ` into the closed unit ball of a seminormed ring, the coordinate of
the difference `x - y` of two points for the formal group law has the same norm under `φ` as the
difference of their coordinates: the two differ by a unit. -/
theorem _root_.FormalGroup.TopNilpotentPoint.norm_map_val_sub {B E : Type*} [SeminormedRing B]
    [FunLike E A B] [RingHomClass E A B] {φ : E} (hφ : ∀ a, ‖φ a‖ ≤ 1)
    (x y : F.TopNilpotentPoint A) : ‖φ (x - y).val‖ = ‖φ (x.val - y.val)‖ := by
  have h := FormalGroup.TopNilpotentPoint.associated_val_sub F x y
  exact le_antisymm
    (norm_map_le_norm_map_of_mem_span_singleton (φ := (φ : A →+* B)) hφ
      (Ideal.mem_span_singleton.2 h.symm.dvd))
    (norm_map_le_norm_map_of_mem_span_singleton (φ := (φ : A →+* B)) hφ
      (Ideal.mem_span_singleton.2 h.dvd))

/-- For a ring homomorphism `φ` into the closed unit ball of a seminormed ring, homomorphisms of
formal groups do not increase the norm of the image of the coordinate. -/
theorem FormalGroupHom.norm_map_val_toTopNilpotentPointHom_le {B E : Type*} [SeminormedRing B]
    [FunLike E A B] [RingHomClass E A B] {φ : E} (hφ : ∀ a, ‖φ a‖ ≤ 1)
    (f : FormalGroupHom F G) (x : F.TopNilpotentPoint A) :
    ‖φ (f.toTopNilpotentPointHom A x).val‖ ≤ ‖φ x.val‖ :=
  norm_map_le_norm_map_of_mem_span_singleton (φ := (φ : A →+* B)) hφ
    (f.val_toTopNilpotentPointHom_mem _ (Ideal.mem_span_singleton_self x.val))

end TauCeti
