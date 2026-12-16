/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Sphere.Circle
public import TauCeti.Topology.MappingSpace.FreeLoop
import TauCeti.Topology.Homotopy.Homotopic.PathComponent

/-!
# Radial homotopies of free loop families

Shrinking a jointly continuous family of disks to their centres gives a homotopy of the
boundary loops in the space of contractible free loops.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Metric Set TauCeti
open scoped Topology

namespace ContinuousMap

variable {P M : Type*} [TopologicalSpace P] [TopologicalSpace M]

/-- A jointly continuous family of disks induces a homotopy from the constant loops at its
centres to its boundary loops. -/
theorem exists_radialHomotopy
    (F : C(P, contractibleLoops M)) (g : P → EuclideanSpace ℝ (Fin 2) → M)
    (hcont : ContinuousOn (Function.uncurry g) (univ ×ˢ closedBall 0 1))
    (hg : ∀ p (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      g p x = (F p).val (EuclideanSpace.sphereHomeomorphCircle x)) :
    ∃ c : C(P, M), (∀ p, c p = g p 0) ∧
      ∃ K : (constContractibleLoop.comp c).Homotopy F,
        ∀ t p (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
          (K (t, p)).val (EuclideanSpace.sphereHomeomorphCircle x) =
          g p ((t : ℝ) • (x : EuclideanSpace ℝ (Fin 2))) := by
  let c : C(P, M) := ⟨fun p ↦ g p 0,
    hcont.comp_continuous (continuous_id.prodMk continuous_const) fun p ↦
      ⟨mem_univ _, mem_closedBall_self zero_le_one⟩⟩
  let j := EuclideanSpace.sphereHomeomorphCircle
  let G : C((unitInterval × P) × Circle, M) :=
    ⟨fun z ↦ g z.1.2 ((z.1.1 : ℝ) • (j.symm z.2 : EuclideanSpace ℝ (Fin 2))), by
      exact hcont.comp_continuous (continuous_fst.snd.prodMk
        ((continuous_subtypeVal.comp continuous_fst.fst).smul
          (continuous_subtypeVal.comp (j.symm.continuous.comp continuous_snd)))) fun z ↦
        ⟨mem_univ _, (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).smul_mem_of_zero_mem
          (mem_closedBall_self zero_le_one) (sphere_subset_closedBall (j.symm z.2).property)
          z.1.1.property⟩⟩
  have heval (t : unitInterval) (p : P) (x : Circle) :
      G.curry (t, p) x = g p ((t : ℝ) • (j.symm x : EuclideanSpace ℝ (Fin 2))) := rfl
  have h0 (p : P) : G.curry (0, p) = ((constContractibleLoop.comp c) p).val := by
    ext x
    simp [heval, coe_constContractibleLoop]
    rfl
  have h1 (p : P) : G.curry (1, p) = (F p).val := by
    ext x
    simpa [heval, j] using hg p (j.symm x)
  let H : ((subtypeVal _).comp (constContractibleLoop.comp c)).Homotopy
      ((subtypeVal _).comp F) :=
    { toContinuousMap := G.curry
      map_zero_left := h0
      map_one_left := h1 }
  refine ⟨c, fun _ ↦ rfl, H.codRestrict (fun _ h ↦ pathComponent_subset_contractibleLoops h),
    fun t p x ↦ ?_⟩
  have hH (z : unitInterval × P) : H z = G.curry z := rfl
  rw [Homotopy.coe_codRestrict_apply, hH]
  simpa only [j.symm_apply_apply] using heval t p (j x)

end ContinuousMap
