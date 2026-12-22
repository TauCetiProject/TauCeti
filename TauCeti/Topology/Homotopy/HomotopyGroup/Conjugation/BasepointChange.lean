/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
public import TauCeti.Topology.Homotopy.HomotopyGroup.Conjugation.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
import TauCeti.Topology.Homotopy.Path

/-!
# Loop conjugation and base-point change of the second homotopy group

A path `p` from `x` to `y` acts on loops of loops by conjugation. Under the isomorphism
`π₁(Ω X x, refl x) ≃* π₂(X, x)`, this action agrees with base-point change along `p`
(`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_loopSpaceTransport`).

For each initial segment of `p`, conjugate a double loop by that segment and use
`Path.conjLoopContraction` to return to the constant loop. The resulting squares form a homotopy
whose boundary at time `r` lies at `p r`. Its endpoints compare conjugation by the constant path,
which acts trivially, with conjugation by `p`. In the Floer cap construction this identifies the
change of base point of a sphere glued to the centre of a disc when the disc is transported.

## References

* A. Hatcher, *Algebraic Topology*, Section 4.1, on the action of paths on higher homotopy groups
  and the loop-space description `π_(n + 1)(X) ≅ π_n(Ω X)`.
-/

public section

noncomputable section

open CategoryTheory unitInterval
open scoped Topology Topology.Homotopy

namespace Path

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- The double loop `c⁻¹ ⬝ (conj_p α ⬝ c)` representing the conjugation transport of the class
of `α`, where `c` is the contraction `Path.conjLoopContraction p`. -/
private def conjDoubleLoop (p : Path x y) (α : Ω (Ω X x) (refl x)) :
    Ω (Ω X y) (refl y) :=
  p.conjLoopContraction.symm.trans ((α.map p.conjLoop.continuous).trans p.conjLoopContraction)

private theorem loopSpaceTransport_fromPath_mk (p : Path x y) (α : Ω (Ω X x) (refl x)) :
    p.loopSpaceTransport (FundamentalGroup.fromPath (.mk α)) =
      FundamentalGroup.fromPath (.mk (p.conjDoubleLoop α)) := by
  -- The groupoid map at the base point has underlying point (p.conjLoop (refl x)).
  simpa only [conjDoubleLoop, Homotopic.Quotient.mk_trans, Homotopic.Quotient.mk_symm,
    Homotopic.Quotient.mk_map, FundamentalGroupoid.map_map] using!
    p.loopSpaceTransport_apply (FundamentalGroup.fromPath (.mk α))

/-- The double loops `conjDoubleLoop q α` depend only on the values of `q`. -/
private theorem conjDoubleLoop_congr {b b' : X} (q : Path x b) (q' : Path x b')
    (h : ∀ u, q u = q' u) (α : Ω (Ω X x) (refl x)) (s t : I) :
    q.conjDoubleLoop α s t = q'.conjDoubleLoop α s t := by
  obtain rfl : b = b' := q.target.symm.trans ((h 1).trans q'.target)
  obtain rfl : q = q' := Path.ext (funext h)
  rfl

section Family

variable {ι : Type*} [TopologicalSpace ι] {b : ι → X} (q : ∀ i, Path x (b i))

private theorem continuous_conjDoubleLoop_family (hq : Continuous ↿q)
    (α : Ω (Ω X x) (refl x)) :
    Continuous fun w : ι × I × I => (q w.1).conjDoubleLoop α w.2.1 w.2.2 := by
  -- concatenate the families of double loops as families of paths in `C(I, X)`
  have hc : ∀ {a b : X}, Continuous fun ℓ : Path a b => ℓ.toContinuousMap :=
    continuous_induced_dom
  let P := fun i => ((q i).conjLoopContraction).map hc
  let A := fun i => (α.map (q i).conjLoop.continuous).map hc
  have hP : Continuous ↿P := ContinuousMap.continuous_of_continuous_uncurry _
    (conjLoopContraction_continuous_family q hq)
  have hA : Continuous ↿A := ContinuousMap.continuous_of_continuous_uncurry _
    (conjLoop_continuous_family (fun v : ι × I => q v.1)
      (hq.comp (continuous_fst.fst.prodMk continuous_snd)) (fun v => α v.2)
      ((continuous_uncurry_iff.2 α.continuous).comp (continuous_fst.snd.prodMk continuous_snd)))
  have hΦ : Continuous ↿fun i => ((q i).conjDoubleLoop α).map hc := by
    have h : (fun i => ((q i).conjDoubleLoop α).map hc) =
        fun i => (P i).symm.trans ((A i).trans (P i)) := by
      funext i
      simp only [conjDoubleLoop, map_trans, map_symm, P, A]
    rw [h]
    exact trans_continuous_family _ (symm_continuous_family _ hP) _
      (trans_continuous_family _ hA _ hP)
  exact continuous_eval.comp
    ((hΦ.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)

end Family

/-- The squares of the conjugation transports along the initial segments of `p` form a homotopy
of generalized loops along `p`. -/
private def conjDoubleLoopHomotopyAlong (p : Path x y) (α : Ω (Ω X x) (refl x)) :
    TauCeti.GenLoop.HomotopyAlong p (GenLoop.fromDoubleLoop ((refl x).conjDoubleLoop α))
      (GenLoop.fromDoubleLoop (p.conjDoubleLoop α)) where
  toFun w := (p.initialSegmentFamily w.1).conjDoubleLoop α (w.2 0) (w.2 1)
  continuous_toFun := by
    have hz : Continuous fun w : I × I^(Fin 2) => (w.1, w.2 0, w.2 1) := by fun_prop
    exact ((continuous_conjDoubleLoop_family p.initialSegmentFamily
      p.continuous_initialSegmentFamily_uncurry α).comp hz).congr fun _ => rfl
  map_zero_left z :=
    (conjDoubleLoop_congr (p.initialSegmentFamily 0) (refl x) (fun u => by simp) α (z 0)
      (z 1)).trans (GenLoop.fromDoubleLoop_apply _ z).symm
  map_one_left z :=
    (conjDoubleLoop_congr (p.initialSegmentFamily 1) p (fun u => by simp) α (z 0) (z 1)).trans
      (GenLoop.fromDoubleLoop_apply _ z).symm
  map_boundary r z hz :=
    (GenLoop.fromDoubleLoop_apply _ z).symm.trans
      ((GenLoop.fromDoubleLoop ((p.initialSegmentFamily r).conjDoubleLoop α)).property z hz)

end Path

namespace HomotopyGroup

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- **Conjugation transport is base-point change of `π₂`**: under the identification
`π₁(Ω X x, refl x) ≃* π₂(X, x)`, conjugating loops of loops by a path `p` is the transport
`TauCeti.homotopyGroupTransport p` of second homotopy groups along `p`. -/
@[simp]
theorem fundamentalGroupLoopSpaceMulEquiv_loopSpaceTransport (p : Path x y)
    (a : FundamentalGroup (Ω X x) (Path.refl x)) :
    fundamentalGroupLoopSpaceMulEquiv (p.loopSpaceTransport a) =
      TauCeti.homotopyGroupTransport p (fundamentalGroupLoopSpaceMulEquiv a) := by
  obtain ⟨q⟩ := a
  obtain ⟨α, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  have h₀ : FundamentalGroup.fromPath (.mk α) =
      FundamentalGroup.fromPath (.mk ((Path.refl x).conjDoubleLoop α)) := by
    rw [← Path.loopSpaceTransport_fromPath_mk, Path.loopSpaceTransport_refl, MonoidHom.id_apply]
  -- the case split produces `End.of`, of which `FundamentalGroup.fromPath` is an abbreviation
  rw [show (End.of (Path.Homotopic.Quotient.mk α) : FundamentalGroup (Ω X x) (Path.refl x)) =
      FundamentalGroup.fromPath (.mk α) from rfl, Path.loopSpaceTransport_fromPath_mk, h₀,
    fundamentalGroupLoopSpaceMulEquiv_fromPath_mk, fundamentalGroupLoopSpaceMulEquiv_fromPath_mk,
    TauCeti.homotopyGroupTransport_mk]
  exact Quotient.sound (p.conjDoubleLoopHomotopyAlong α).homotopic_transport

end HomotopyGroup
