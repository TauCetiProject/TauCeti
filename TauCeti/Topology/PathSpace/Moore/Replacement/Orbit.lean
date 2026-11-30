/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
public import TauCeti.Topology.Homotopy.MappingPath.PathFibration
public import TauCeti.Topology.Homotopy.SerreFibration.Connected
public import TauCeti.Topology.PathSpace.Moore.Replacement.MappingPathFiber

/-!
# Orbit maps of the Moore loops on the fibre of the Moore-path replacement

Let `p : E → B` be a continuous map and `F'` the fibre over `b` of its Moore-path replacement
(`TauCeti.MooreReplacement.Fiber`): the pairs of a point `e` of `E` and a Moore path in `B` from
`p e` to `b`, on which the Moore loops at `b` act on the right by concatenation. The **orbit map**
of a point `x = (e, γ)` of `F'` (`TauCeti.MooreReplacement.Fiber.orbitMap`) is

`Ω_b B → F'`,  `ω ↦ x · ω = (e, γ · ω)`.

Up to homotopy it is the inclusion of a fibre of a Hurewicz fibration. The comparison of `F'` with
the mapping-path fibre, a homotopy equivalence over `E`
(`TauCeti.MooreReplacement.Fiber.fiberHomotopyEquivMappingPathFiber`), intertwines the Moore action
with concatenation of loops up to homotopy
(`TauCeti.MooreReplacement.Fiber.toMappingPathFiberActHomotopy`). It therefore carries the orbit map
to the inclusion of the fibre over `e` of the source projection of the mapping-path fibre, a
Hurewicz fibration (`TauCeti.MappingPathFiber.isHurewiczFibration_proj`), precomposed with a
homotopy equivalence from the Moore loops onto that fibre: reparametrize a loop to the unit
interval and concatenate it after the path of `x`. So the orbit map is as connected as the total
space `E` (`TauCeti.MooreReplacement.Fiber.isNConnected_orbitMap`): if `π_k(E, e)` is trivial for
every `k ≤ n`, the orbit map is `n`-connected. This is the part `Ω_b B → F' → E` of the exact
homotopy sequence of the projection `F' → E`.

For the Hopf fibration `S³ → S²`, whose total space is `2`-connected, the orbit map
`Ω S² → F'` is therefore `2`-connected: it induces isomorphisms on `π₀` and `π₁` and on
homology in degrees `0` and `1`. It is this map through which the Moore loops of the base act on
the chains of `F'`, the DG local system of the fibration.

## Main definitions

* `TauCeti.MooreReplacement.Fiber.orbitMap x`: the orbit map `ω ↦ x · ω`.

## Main results

* `TauCeti.MooreReplacement.Fiber.orbitMap_mul`: the orbit map is equivariant for right
  multiplication of loops.
* `TauCeti.MooreReplacement.Fiber.isNConnected_orbitMap`: the orbit map of a point over `e` is
  `n`-connected when `E` is `n`-connected at `e`.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter IV.8 (the
  fibre sequence `ΩB → F → E`).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1.
-/

public section

noncomputable section

open ContinuousMap MulOpposite
open scoped Topology

universe u

namespace TauCeti.MooreReplacement.Fiber

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)} {b : B}

/-- The **orbit map** of a point `x` of the fibre `F'` of the Moore-path replacement: the Moore
loops at `b` act on `x`, `ω ↦ x · ω`. -/
def orbitMap (x : Fiber p b) : C(MooreLoopSpace B b, Fiber p b) :=
  ⟨x.act, continuous_act.comp (continuous_const.prodMk continuous_id)⟩

@[simp]
theorem orbitMap_apply (x : Fiber p b) (ω : MooreLoopSpace B b) : orbitMap x ω = x.act ω :=
  (rfl)

/-- The orbit map is equivariant: it sends the product `ω * ω'` to `(x · ω) · ω'`. -/
theorem orbitMap_mul (x : Fiber p b) (ω ω' : MooreLoopSpace B b) :
    orbitMap x (ω * ω') = op ω' • orbitMap x ω :=
  act_mul x ω ω'

/-- The homotopy equivalence from the Moore loops at `b` to the fibre over `x.val.point` of the
source projection of the mapping-path fibre: reparametrize a Moore loop to the unit interval and
concatenate the comparison of the path of `x` with it. -/
private def loopFiberHomotopyEquiv (x : Fiber p b) :
    MooreLoopSpace B b ≃ₕ {q : MappingPathFiber p b // MappingPathFiber.proj p b q = x.val.point} :=
  (MooreLoopSpace.homotopyEquivPath b).trans
    (MappingPathFiber.projFiberHomotopyEquivLoopSpace p b x.val.point
      ((MappingPathFiber.toPath p b (toMappingPathFiber p b x)).cast
        (by rw [toMappingPathFiber_val]) rfl)).symm

/-- The value of `loopFiberHomotopyEquiv x` at a Moore loop `ω`. -/
private theorem loopFiberHomotopyEquiv_apply (x : Fiber p b) (ω : MooreLoopSpace B b) :
    loopFiberHomotopyEquiv x ω = (MappingPathFiber.projFiberHomeomorphPath p b x.val.point).symm
      (((MappingPathFiber.toPath p b (toMappingPathFiber p b x)).cast
        (by rw [toMappingPathFiber_val]) rfl).trans ω.toPath) := by
  rw [loopFiberHomotopyEquiv, ContinuousMap.HomotopyEquiv.trans_apply,
    MooreLoopSpace.homotopyEquivPath_apply,
    MappingPathFiber.projFiberHomotopyEquivLoopSpace_symm_apply]

/-- The orbit map, followed by the comparison with the mapping-path fibre, is homotopic to the
inclusion of the fibre over `x.val.point` of the source projection, after
`loopFiberHomotopyEquiv x`. -/
private theorem homotopic_toMappingPathFiber_comp_orbitMap (x : Fiber p b) :
    ((⟨Subtype.val, continuous_subtypeVal⟩ :
        C({q : MappingPathFiber p b // MappingPathFiber.proj p b q = x.val.point},
          MappingPathFiber p b)).comp
        (loopFiberHomotopyEquiv x).toFun).Homotopic
      ((toMappingPathFiber p b).comp (orbitMap x)) :=
  ⟨((toMappingPathFiberActHomotopy p b).compContinuousMap
    ((ContinuousMap.const _ x).prodMk (ContinuousMap.id _))).cast
      (ContinuousMap.ext fun ω ↦ by
        rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, loopFiberHomotopyEquiv_apply]
        refine Subtype.ext (Prod.ext (by simp) ?_)
        ext t
        simp [Path.trans_apply])
      (ContinuousMap.ext fun ω ↦ by simp)⟩

/-- **The orbit map is as connected as the total space.** Let `x` be a point of the fibre `F'`
over `b` of the Moore-path replacement of `p : E → B`, lying over `e = x.val.point`. If `π_k(E, e)`
is trivial for every `k ≤ n`, then the orbit map `Ω_b B → F'`, `ω ↦ x · ω`, is `n`-connected: it
induces isomorphisms on `π_k` for `k < n` and a surjection on `π_n`. -/
theorem isNConnected_orbitMap (x : Fiber p b) {n : ℕ}
    (hE : ∀ k ≤ n, Subsingleton (π_ k E x.val.point)) : (orbitMap x).IsNConnected n := by
  have hφ : (fiberHomotopyEquivMappingPathFiber p b).toHomotopyEquiv.toFun =
      toMappingPathFiber p b :=
    ContinuousMap.ext fun y ↦ (FiberHomotopyEquiv.toHomotopyEquiv_apply _ y).trans
      (by rw [fiberHomotopyEquivMappingPathFiber_toFun])
  rw [← (fiberHomotopyEquivMappingPathFiber p b).toHomotopyEquiv.isWeakHomotopyEquivalence
    |>.isNConnected_comp_iff, hφ]
  refine IsNConnected.of_homotopic ?_ (homotopic_toMappingPathFiber_comp_orbitMap x)
  rw [(loopFiberHomotopyEquiv x).isWeakHomotopyEquivalence.isNConnected_comp_iff']
  -- The fibre of the source projection in `TopCat` is, by definition, this subtype.
  have hι : ((TopCat.ofHom (MappingPathFiber.proj p b)).fiberι x.val.point).hom =
      ⟨Subtype.val, continuous_subtypeVal⟩ :=
    ContinuousMap.ext fun y ↦ TopCat.Hom.fiberι_apply _ _ y
  exact hι ▸ TopCat.isNConnected_fiberι_of_mem_serreFibrations
    (MappingPathFiber.isHurewiczFibration_proj.{u} p b).mem_serreFibrations hE

end TauCeti.MooreReplacement.Fiber
