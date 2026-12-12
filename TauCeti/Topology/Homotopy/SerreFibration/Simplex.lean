/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.ConvexSpace.SimplexHorn
public import TauCeti.Topology.Homotopy.SerreFibration.Basic

/-!
# Lifting a simplex from a prescribed horn

A Serre fibration lifts homotopies on a simplex since the simplex is a retract
of a finite cube. Run the deformation from the horn back to the full simplex,
letting each point return after a time equal to its least non-apex weight.
Reading a homotopy lift at that time gives a lift over the simplex which agrees
on the entire horn with the prescribed map.
-/

public section

noncomputable section

open CategoryTheory Convexity unitInterval

universe u

namespace Convexity.StdSimplex

variable {ι : Type*} [Fintype ι]

/-- The barycentric coordinates, regarded as a point of the unit cube. -/
def cubeCoordinates : C(StdSimplex ℝ ι, ι → I) where
  toFun x i := ⟨x.weights i, x.weights_nonneg i, x.weights_apply_le_one i⟩
  continuous_toFun := continuous_pi fun i ↦ (continuous_weights_apply ℝ i).subtype_mk _

/-- Retract the unit cube onto the simplex. Normalize coordinates if their sum exceeds one,
and otherwise give the missing mass to a chosen vertex. -/
def cubeRetraction (a : ι) : C(ι → I, StdSimplex ℝ ι) := by
  classical
  let total (t : ι → I) : ℝ := ∑ i, (t i : ℝ)
  let w (t : ι → I) (i : ι) :=
    ((t i : ℝ) + if i = a then max 0 (1 - total t) else 0) / max 1 (total t)
  have pos (t : ι → I) : 0 < max 1 (total t) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨fun t ↦ ⟨Finsupp.equivFunOnFinite.symm (w t), ?_, ?_⟩, ?_⟩
  · intro i
    rw [Finsupp.equivFunOnFinite_symm_apply_apply]
    apply div_nonneg _ (pos t).le
    apply add_nonneg (t i).property.1
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, w]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    change (total t + max 0 (1 - total t)) / max 1 (total t) = 1
    rw [div_eq_iff (pos t).ne', one_mul, add_max, add_zero, add_sub_cancel, max_comm]
  · have c : Continuous total := continuous_finsetSum _ fun i _ ↦
      continuous_subtypeVal.comp (continuous_apply i)
    rw [(isEmbedding_toFun_comp_weights ℝ ι).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    simp only [Function.comp_apply, Finsupp.equivFunOnFinite_symm_apply_apply, w]
    apply Continuous.div _ (continuous_const.max c) (fun t ↦ (pos t).ne')
    apply (continuous_subtypeVal.comp (continuous_apply i)).add
    split_ifs
    · exact continuous_const.max (continuous_const.sub c)
    · exact continuous_const

/-- The retraction fixes the simplex pointwise. -/
@[simp]
lemma cubeRetraction_cubeCoordinates (a : ι) (x : StdSimplex ℝ ι) :
    cubeRetraction a (cubeCoordinates x) = x := by
  classical
  ext i
  simp [cubeRetraction, cubeCoordinates, x.total_of_fintype]

end Convexity.StdSimplex

namespace TauCeti

/-- The homotopy lifting property passes to retracts of the test space. -/
lemma HasHomotopyLiftingProperty.of_retract {E B X Y : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    {p : E → B} (hp : HasHomotopyLiftingProperty p Y)
    (i : C(X, Y)) (r : C(Y, X)) (hr : Function.LeftInverse r i) :
    HasHomotopyLiftingProperty p X := by
  intro f H h
  obtain ⟨G, hG, hG₀⟩ := hp (f.comp r)
    ⟨fun z ↦ H (z.1, r z.2), by fun_prop⟩ (fun y ↦ h (r y))
  refine ⟨⟨fun z ↦ G (z.1, i z.2), by fun_prop⟩, ?_, ?_⟩
  · funext z
    simpa [hr z.2] using congrFun hG (z.1, i z.2)
  · intro x
    simpa [hr x] using hG₀ (i x)

/-- A Serre fibration lifts homotopies parametrized by any finite simplex. -/
lemma TopCat.hasHomotopyLiftingProperty_stdSimplex {E B : _root_.TopCat.{u}} {p : E ⟶ B}
    (hp : TopCat.serreFibrations p) (n : ℕ) :
    HasHomotopyLiftingProperty p (StdSimplex ℝ (Fin (n + 1))) :=
  (TopCat.mem_serreFibrations_iff_cube.mp hp (n + 1)).of_retract
    StdSimplex.cubeCoordinates (StdSimplex.cubeRetraction 0)
    (StdSimplex.cubeRetraction_cubeCoordinates 0)

end TauCeti

namespace Convexity.StdSimplex

variable {ι : Type*} [Fintype ι] [Nontrivial ι]

/-- Return from the horn to a simplex point in time equal to its minimum non-apex weight. -/
def hornReturnTime (a : ι) : C(StdSimplex ℝ ι, I) where
  toFun x := ⟨hornDepth a x, hornDepth_nonneg a x, by
    obtain ⟨i, hi⟩ := exists_ne a
    exact (hornDepth_le a x hi).trans (x.weights_apply_le_one i)⟩
  continuous_toFun := (continuous_hornDepth a).subtype_mk _

/-- The return time is zero precisely on the horn. -/
@[simp]
lemma hornReturnTime_eq_zero_iff {a : ι} {x : StdSimplex ℝ ι} :
    hornReturnTime a x = 0 ↔ x ∈ horn a :=
  Subtype.ext_iff.trans hornDepth_eq_zero_iff

private def remainingFraction (t : I) (r : ℝ) (hr : 0 ≤ r) : I :=
  ⟨max (r - t) 0 / r, div_nonneg (le_max_right _ _) hr,
    div_le_one_of_le₀ (max_le (sub_le_self _ t.property.1) hr) hr⟩

private lemma remainingFraction_mul (t : I) (r : ℝ) (hr : 0 ≤ r) :
    (remainingFraction t r hr : ℝ) * r = max (r - t) 0 := by
  by_cases h : r = 0
  · subst r
    rw [mul_zero, max_eq_right (sub_nonpos.mpr t.property.1)]
  · exact div_mul_cancel₀ _ h

/-- The homotopy from the retraction onto the horn to the identity, with variable
return time. Its barycentric coordinates are continuous even where the time vanishes. -/
def hornReturn (a : ι) : C(I × StdSimplex ℝ ι, StdSimplex ℝ ι) where
  toFun z := hornDeformation a
    (remainingFraction z.1 (hornDepth a z.2) (hornDepth_nonneg a z.2)) z.2
  continuous_toFun := by
    classical
    rw [(isEmbedding_toFun_comp_weights ℝ ι).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    simp only [Function.comp_apply, hornDeformation_weights, remainingFraction_mul]
    have hm : Continuous fun z : I × StdSimplex ℝ ι ↦
        max (hornDepth a z.2 - (z.1 : ℝ)) 0 :=
      (((continuous_hornDepth a).comp continuous_snd).sub
        (continuous_subtypeVal.comp continuous_fst)).max continuous_const
    split_ifs
    · exact ((continuous_weights_apply ℝ i).comp continuous_snd).add (continuous_const.mul hm)
    · exact ((continuous_weights_apply ℝ i).comp continuous_snd).sub hm

/-- The homotopy starts at the retraction onto the horn. -/
@[simp]
lemma hornReturn_zero (a : ι) (x : StdSimplex ℝ ι) :
    hornReturn a (0, x) = (hornRetraction a x : StdSimplex ℝ ι) := by
  classical
  ext i
  simp [hornReturn, remainingFraction_mul]

/-- At the specified time the homotopy reaches the given simplex point. -/
@[simp]
lemma hornReturn_time (a : ι) (x : StdSimplex ℝ ι) :
    hornReturn a (hornReturnTime a x, x) = x := by
  classical
  ext i
  simp only [hornReturn, ContinuousMap.coe_mk, hornDeformation_weights, remainingFraction_mul,
    hornReturnTime, sub_self, max_self, mul_zero, add_zero, sub_zero, ite_self]

end Convexity.StdSimplex

namespace TauCeti.TopCat

open Convexity.StdSimplex

variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {n : ℕ}

/-- A Serre fibration admits lifts against the inclusion of any horn into a simplex. -/
theorem exists_lift_horn_of_mem_serreFibrations (hp : serreFibrations p) (a : Fin (n + 2))
    (f : C(horn a, E)) (g : C(StdSimplex ℝ (Fin (n + 2)), B))
    (h : ∀ x : horn a, p (f x) = g x) :
    ∃ F : C(StdSimplex ℝ (Fin (n + 2)), E), (∀ x, p (F x) = g x) ∧
      ∀ x : horn a, F x = f x := by
  obtain ⟨G, hG, hG₀⟩ := hasHomotopyLiftingProperty_stdSimplex hp (n + 1)
    (f.comp (hornRetraction a)) (g.comp (hornReturn a)) (fun x ↦ by
      simpa using (h (hornRetraction a x)).symm)
  refine ⟨⟨fun x ↦ G (hornReturnTime a x, x), by fun_prop⟩, ?_, ?_⟩
  · intro x
    simpa using congrFun hG (hornReturnTime a x, x)
  · intro x
    change G (hornReturnTime a x, x.val) = f x
    rw [hornReturnTime_eq_zero_iff.mpr x.property, hG₀]
    simp

end TauCeti.TopCat
