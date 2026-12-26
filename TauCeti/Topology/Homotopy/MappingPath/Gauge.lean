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

/-- Swapping two lifts reverses the difference loop. -/
@[simp]
theorem pathSymm_difference (l l' : Lift f k c) :
    (l.difference l').pathSymm = l'.difference l := by
  ext x
  simp [Path.trans_symm]

/-- The loop family that takes `l` to `l'` by appending its reverse represents the
difference from `l'` back to `l`. -/
theorem homotopic_appendLoops_pathSymm_iff (l l' : Lift f k c) (α : C(X, Ω K k)) :
    l'.Homotopic (l.appendLoops α.pathSymm) ↔ (l'.difference l).Homotopic α := by
  have rev {a b : C(X, Ω K k)} (h : a.Homotopic b) : a.pathSymm.Homotopic b.pathSymm := by
    let r : C(Ω K k, Ω K k) := ⟨Path.symm, Path.continuous_symm⟩
    convert (ContinuousMap.Homotopic.refl r).comp h using 1 <;> ext x <;> simp [r]
  constructor
  · intro h
    have ha := (l.appendLoops_homotopic_appendLoops_iff).mp
      ((l.homotopic_appendLoops_difference l').trans h)
    have e : α.pathSymm.pathSymm = α := by ext; simp
    simpa only [pathSymm_difference, e] using rev ha
  · intro h
    exact (l.homotopic_appendLoops_difference l').symm.trans
      ((Homotopic.refl l).appendLoops (by simpa only [pathSymm_difference] using rev h))

/-- A classifier loop fixes a lift class exactly when its image is homotopic to the
stationary homotopy relative to its ends. In particular this test is independent of the
choice of lift, even for targets without a group structure. -/
theorem transportAlong_homotopic_self_iff (l : Lift f k c) (H : c.Homotopy c) :
    (l.transportAlong H).Homotopic l ↔
      ((Homotopy.refl f).comp H).Homotopic (.refl (f.comp c)) := by
  rw [homotopic_iff, liftEquivHomotopy_transportAlong]
  let A := (Homotopy.refl f).comp H
  let L := liftEquivHomotopy f k c l
  constructor
  · intro h
    have h' : (A.trans L).Homotopic L :=
      (Homotopy.Homotopic.hcomp (.refl A) h.symm).trans (.trans_symm_trans A L)
    exact (Homotopy.Homotopic.trans_refl A).symm.trans <|
      (Homotopy.Homotopic.hcomp (.refl A) (Homotopy.Homotopic.trans_symm L).symm).trans <|
        (Homotopy.Homotopic.trans_assoc A L L.symm).symm.trans <|
          (Homotopy.Homotopic.hcomp h' (.refl _)).trans (.trans_symm L)
  · intro h
    have e : (Homotopy.refl (f.comp c)).symm = .refl (f.comp c) := by ext; simp
    exact (h.symm₂.hcomp (.refl L)).trans (by rw [e]; exact .refl_trans _)

/-- On the positively parametrized circle, the difference from the transported lift back
to `l` represents the image under `f` of the classifier on `X × S¹`. The basepoint can
move during this homotopy. -/
theorem homotopic_loopFamilyCircleMap_difference_transportAlong (l : Lift f k c)
    (H : c.Homotopy c) :
    (loopFamilyCircleMap (fun x ↦ (l.transportAlong H).difference l x)
      (Path.continuous_uncurry_iff.mpr (difference _ _).continuous)).Homotopic
      (f.comp (loopFamilyCircleMap H.evalAt (by
        simp only [Function.HasUncurry.uncurry, Homotopy.evalAt_apply]; fun_prop))) := by
  -- The difference travels back along the old nullhomotopy, around fH, then out again.
  let χ (x : X) := (l.path x).symm
  let γ (x : X) := (H.evalAt x).map f.continuous
  have hχ : Continuous ↿χ := by
    apply Path.symm_continuous_family
    simp only [Function.HasUncurry.uncurry, path_apply]
    fun_prop
  have hγ : Continuous ↿γ :=
    f.continuous.comp (H.continuous.comp continuous_swap)
  convert homotopic_loopFamilyCircleMap_trans_symm χ hχ γ hγ using 1
  · apply ext_circleLoop
    intro x t
    simp [χ, γ, Path.trans_symm]
  · apply ext_circleLoop
    intro x t
    simp [γ]

section Group

variable [AddGroup K] [IsTopologicalAddGroup K]

/-- **Gauge transport has negative sign.** Transport appends the reverse of `α` precisely
when the circle map of `α` is freely homotopic to the image of the classifier loop.
In particular, the same `α` works for every choice of initial lift. -/
theorem transportAlong_homotopic_appendLoops_pathSymm_iff (l : Lift f k c) (H : c.Homotopy c)
    (α : C(X, Ω K k)) :
    (l.transportAlong H).Homotopic (l.appendLoops α.pathSymm) ↔
      (loopFamilyCircleMap (fun x ↦ α x) (Path.continuous_uncurry_iff.mpr α.continuous)).Homotopic
        (f.comp (loopFamilyCircleMap H.evalAt (by
          simp only [Function.HasUncurry.uncurry, Homotopy.evalAt_apply]; fun_prop))) := by
  rw [homotopic_appendLoops_pathSymm_iff, ← homotopic_loopFamilyCircleMap_iff]
  have h := l.homotopic_loopFamilyCircleMap_difference_transportAlong H
  exact ⟨fun ha ↦ ha.symm.trans h, fun ha ↦ h.trans ha.symm⟩

/-- On a constant classifier, the shift is the reverse of the family obtained by applying
the loop map of `f`. -/
theorem homotopic_transportAlong_const {b : B} (l : Lift f k (const X b))
    (hf : f b = k) (H : (const X b).Homotopy (const X b)) :
    (l.transportAlong H).Homotopic
      (l.appendLoops ((f.loopMap hf).comp (Homotopy.evalAtEquiv H)).pathSymm) := by
  rw [transportAlong_homotopic_appendLoops_pathSymm_iff]
  convert ContinuousMap.Homotopic.refl
    (f.comp (loopFamilyCircleMap H.evalAt (by
      simp only [Function.HasUncurry.uncurry, Homotopy.evalAt_apply]; fun_prop))) using 1
  apply ext_circleLoop
  intro x t
  simp only [loopFamilyCircleMap_apply_circleLoop, comp_apply, Homotopy.evalAtEquiv_apply]
  exact f.loopMap_apply hf (H.evalAt x) (t 0)

end Group

end TauCeti.MappingPathFiber.Lift
