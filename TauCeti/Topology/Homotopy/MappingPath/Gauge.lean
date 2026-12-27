/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.MappingPath.Classifier
public import TauCeti.Topology.MappingSpace.Sphere.BasedLoopFamily
public import TauCeti.Topology.PathSpace.Loop

/-!
# The action of a loop of classifiers on lifts

Let `H` be a homotopy from `c : X → B` to itself. Identifying its ends gives a map on
`X × S¹`, the classifier on the mapping torus. Composing this map with `f : B → K` gives
the circle map of the difference **from the transported lift back to the starting lift**,
up to free homotopy. This direction comes from prepending the reversed image of `H` in
`TauCeti.MappingPathFiber.Lift.transportAlong`.

For a topological group target this determines the action completely. If the composite
on `X × S¹` represents the family of based loops `α`, transport acts by appending
`α.pathSymm`. Thus, with concatenation as addition on loop classes, the shift has a
minus sign. On a constant classifier the positive family is the image under the loop
map of `f`. These comparisons take place before identifying loop classes with cohomology.
-/

public noncomputable section

open ContinuousMap Topology.Homotopy unitInterval

namespace TauCeti.MappingPathFiber.Lift

variable {X B K : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace K]
  {f : C(B, K)} {k : K} {c : C(X, B)}

/-- A classifier loop fixes a lift class exactly when its image is homotopic to the
stationary homotopy relative to its ends. In particular this test is independent of the
choice of lift, even for targets without a group structure. -/
theorem transportAlong_homotopic_self_iff (l : Lift f k c) (H : c.Homotopy c) :
    (l.transportAlong H).Homotopic l ↔
      ((Homotopy.refl f).comp H).Homotopic (.refl (f.comp c)) := by
  rw [← Homotopy.refl_comp_refl, ← transportAlong_homotopic_transportAlong_iff l]
  exact ⟨fun ha ↦ ha.trans l.homotopic_transportAlong_refl.symm,
    fun ha ↦ ha.trans l.homotopic_transportAlong_refl⟩

/-- On the positively parametrized circle, the difference from the transported lift back
to `l` represents the image under `f` of the classifier on `X × S¹`. The basepoint can
move during this homotopy. -/
theorem homotopic_loopFamilyCircleMap_difference_transportAlong (l : Lift f k c)
    (H : c.Homotopy c) :
    (loopFamilyCircleMap (fun x ↦ (l.transportAlong H).difference l x)
      (Path.continuous_uncurry_iff.mpr (difference _ _).continuous)).Homotopic
      (f.comp (loopFamilyCircleMap H.evalAt H.continuous_uncurry_evalAt)) := by
  -- The difference travels back along the old nullhomotopy, around fH, then out again.
  let χ (x : X) := (l.path x).symm
  let γ (x : X) := (H.evalAt x).map f.continuous
  have hχ : Continuous ↿χ := by
    apply Path.symm_continuous_family
    simp only [Function.HasUncurry.uncurry, path_apply]
    fun_prop
  have hγ : Continuous ↿γ :=
    f.continuous.comp H.continuous_uncurry_evalAt
  convert homotopic_loopFamilyCircleMap_trans_symm χ hχ γ hγ using 1
  · apply ext_circleLoop
    intro x t
    simp [χ, γ, Path.trans_symm]
  · apply ext_circleLoop
    intro x t
    simp [γ]

section Group

variable [Group K] [IsTopologicalGroup K]

/-- **Gauge transport has negative sign.** Transport appends the reverse of `α` precisely
when the circle map of `α` is freely homotopic to the image of the classifier loop.
In particular, the same `α` works for every choice of initial lift. -/
@[to_additive transportAlong_homotopic_appendLoops_pathSymm_iff_of_addGroup
  /-- In an additive topological group, transport appends the reverse of `α` exactly when its
  circle map is freely homotopic to the image of the classifier loop. -/]
theorem transportAlong_homotopic_appendLoops_pathSymm_iff (l : Lift f k c) (H : c.Homotopy c)
    (α : C(X, Ω K k)) :
    (l.transportAlong H).Homotopic (l.appendLoops α.pathSymm) ↔
      (loopFamilyCircleMap (fun x ↦ α x) (Path.continuous_uncurry_iff.mpr α.continuous)).Homotopic
        (f.comp (loopFamilyCircleMap H.evalAt H.continuous_uncurry_evalAt)) := by
  rw [homotopic_appendLoops_pathSymm_iff, ← homotopic_loopFamilyCircleMap_iff]
  have h := l.homotopic_loopFamilyCircleMap_difference_transportAlong H
  exact ⟨fun ha ↦ ha.symm.trans h, fun ha ↦ h.trans ha.symm⟩

/-- On a constant classifier, the shift is the reverse of the family obtained by applying
the loop map of `f`. -/
@[to_additive transportAlong_homotopic_appendLoops_pathSymm_loopMap_of_addGroup
  /-- For a constant classifier and an additive topological group target, transport appends
  the reverse of the image under the loop map of `f`. -/]
theorem transportAlong_homotopic_appendLoops_pathSymm_loopMap {b : B}
    (l : Lift f k (const X b))
    (hf : f b = k) (H : (const X b).Homotopy (const X b)) :
    (l.transportAlong H).Homotopic
      (l.appendLoops ((f.loopMap hf).comp (Homotopy.evalAtEquiv H)).pathSymm) := by
  rw [transportAlong_homotopic_appendLoops_pathSymm_iff]
  convert ContinuousMap.Homotopic.refl
    (f.comp (loopFamilyCircleMap H.evalAt H.continuous_uncurry_evalAt)) using 1
  apply ext_circleLoop
  intro x t
  simp only [loopFamilyCircleMap_apply_circleLoop, comp_apply, Homotopy.evalAtEquiv_apply]
  exact f.loopMap_apply hf (H.evalAt x) (t 0)

end Group

end TauCeti.MappingPathFiber.Lift
