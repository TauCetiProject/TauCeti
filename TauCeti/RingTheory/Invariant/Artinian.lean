/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import TauCeti.Algebra.Ring.Action.Invariant
public import TauCeti.RingTheory.VonNeumannRegular
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.GlobalDimension.Weak
import TauCeti.RingTheory.RingHom.Pure

/-!
# Fixed rings of reduced Artinian rings

The fixed ring of a monoid acting on a reduced Artinian ring is again Artinian.
More generally, the fixed ring of a commutative von Neumann regular ring is von Neumann
regular. Every module over the fixed ring is then flat, so the inclusion is pure and
extension of ideals reflects inclusions. This transfers the descending chain condition.
-/

public section

namespace TauCeti.FixedPoints

variable (A G : Type*) [CommRing A] [Monoid G] [MulSemiringAction G A]

/-- The fixed ring of a monoid acting on a commutative von Neumann regular ring
is von Neumann regular. -/
instance isVonNeumannRegularRing_subring [IsVonNeumannRegularRing A] :
    IsVonNeumannRegularRing (_root_.FixedPoints.subring A G) where
  exists_mul_mul_eq_self x := by
    -- Although an inner inverse b of x need not be fixed, b * x * b is independent of b.
    obtain ⟨b, hb⟩ := IsVonNeumannRegularRing.exists_mul_mul_eq_self (x : A)
    refine ⟨⟨b * x * b, _root_.FixedPoints.mem_subring.mpr fun g ↦ ?_⟩, Subtype.ext ?_⟩
    · have hg := congrArg (fun a : A ↦ g • a) hb
      simp only [smul_mul', _root_.FixedPoints.mem_subring.mp x.property g] at hg ⊢
      linear_combination (b + g • b) * (b * hg - (g • b) * hb)
    · simp only [Subring.coe_mul]
      linear_combination ((x : A) * b + 1) * hb

/-- The fixed ring of a monoid acting on a reduced Artinian ring is Artinian. -/
instance isArtinianRing_subring [IsArtinianRing A] [IsReduced A] :
    IsArtinianRing (_root_.FixedPoints.subring A G) := by
  let F := _root_.FixedPoints.subring A G
  have : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_of_isReduced A
  have : Module.Flat F (A ⧸ LinearMap.range (Algebra.linearMap F A)) :=
    Module.balancedFlat_iff_flat.mp inferInstance
  have hpure : (algebraMap F A).IsPure := RingHom.isPure_algebraMap_iff.mpr
    (LinearMap.isPure_of_exact_of_flat Subtype.val_injective
      (LinearMap.exact_map_mkQ_range _) (Submodule.mkQ_surjective _))
  have hmap : Monotone (Ideal.map (algebraMap F A)) := fun _ _ h ↦ Ideal.map_mono h
  have hleft : Function.LeftInverse (Ideal.comap (algebraMap F A)) (Ideal.map (algebraMap F A)) :=
    hpure.comap_map_eq_self
  exact (hmap.strictMono_of_injective hleft.injective).wellFoundedLT

end TauCeti.FixedPoints
