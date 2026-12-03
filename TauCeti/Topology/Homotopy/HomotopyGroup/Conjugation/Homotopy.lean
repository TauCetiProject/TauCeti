/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.Conjugation.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import TauCeti.Topology.Homotopy.Path

/-!
# Conjugating loops along a homotopy of paths

Conjugation by a path `p` from `x` to `y` moves a loop `ℓ` at `x` to the loop
`p.conjLoop ℓ = p⁻¹ ⬝ (ℓ ⬝ p)` at `y` (`Path.conjLoop`). This file compares conjugation by two
homotopic paths. A homotopy `H` relative to the end points from `p` to `p'` conjugates by the path
`H.eval s` at time `s`, which is a homotopy `Path.Homotopy.conjLoop H` from `p.conjLoop` to
`p'.conjLoop` as maps `Ω X x → Ω X y`. Its trace at a loop `ℓ` is a path of loops at `y` from
`p.conjLoop ℓ` to `p'.conjLoop ℓ`.

At the constant loop, conjugation by `p` is contracted to the constant loop at `y` along
`Path.conjLoopContraction p`. The contractions for `p` and `p'` differ exactly by the trace of
`H.conjLoop` at the constant loop: in the fundamental groupoid of `Ω X y`, that trace followed by
the contraction for `p'` is the contraction for `p`
(`Path.Homotopy.mk_evalAt_conjLoop_comp_mk_conjLoopContraction`). Together with the naturality of
the traces of a homotopy, this computes how transport of discs along a path, conjugation followed
by the contraction, changes when the path moves within its homotopy class, which is how the cap
classes of orbits glued along the seams of a pair of pants are seen not to depend on the seams
within their homotopy classes.

## Main definitions

* `Path.Homotopy.conjLoop`: conjugation along a homotopy of paths, a homotopy between the two
  conjugation maps of loops.

## Main results

* `Path.Homotopy.mk_evalAt_conjLoop_comp_mk_conjLoopContraction`: the trace at the constant loop
  compares the contractions of the conjugated constant loops.

## References

* A. Hatcher, *Algebraic Topology*, Section 4.1, on the action of paths on higher homotopy groups,
  which only depends on the homotopy class of the path.
-/

public section

noncomputable section

open CategoryTheory unitInterval
open scoped Topology Topology.Homotopy

namespace Path

variable {X : Type*} [TopologicalSpace X] {x y : X} {p p' : Path x y}

namespace Homotopy

/-- **Conjugation along a homotopy of paths.** A homotopy `H` relative to the end points from `p`
to `p'` gives a homotopy from conjugation of loops by `p` to conjugation by `p'`, which at time
`s` conjugates by the path `H.eval s`. -/
def conjLoop (H : Path.Homotopy p p') : p.conjLoop.Homotopy p'.conjLoop where
  toFun z := (H.eval z.1).conjLoop z.2
  continuous_toFun := by
    have hH : Continuous fun s : I => H.eval s := continuous_uncurry_iff.1 H.continuous
    simp only [Path.conjLoop_apply]
    exact Path.continuous_trans.comp ((continuous_symm.comp (hH.comp continuous_fst)).prodMk
      (Path.continuous_trans.comp (continuous_snd.prodMk (hH.comp continuous_fst))))
  map_zero_left ℓ := by simp
  map_one_left ℓ := by simp

@[simp]
theorem conjLoop_apply (H : Path.Homotopy p p') (s : I) (ℓ : Ω X x) :
    H.conjLoop (s, ℓ) = (H.eval s).conjLoop ℓ :=
  (rfl)

/-- Conjugation along the constant homotopy of a path is the constant homotopy of conjugation by
that path. -/
@[simp]
theorem conjLoop_refl (p : Path x y) :
    (Path.Homotopy.refl p).conjLoop = ContinuousMap.Homotopy.refl p.conjLoop := by
  have h (s : I) : (Path.Homotopy.refl p).eval s = p := by
    ext t
    simp
  ext ⟨s, ℓ⟩ t
  simp [h]

/-- The contractions of the conjugated constant loops along a homotopy of paths form a continuous
family of paths of loops. -/
private theorem continuous_conjLoopContraction_eval (H : Path.Homotopy p p') :
    Continuous fun z : I × I => (H.eval z.1).conjLoopContraction z.2 := by
  have ht : Continuous ↿fun z : I × I =>
      ((H.eval z.1).subpath z.2 1).cast rfl (H.eval z.1).target.symm :=
    H.continuous.comp (continuous_fst.fst.prodMk (Set.Icc.continuous_convexComb_prod.comp
      (continuous_fst.snd.prodMk (continuous_const.prodMk continuous_snd))))
  have hc : Continuous ↿fun z : I × I => Path.refl ((H.eval z.1) z.2) :=
    H.continuous.comp continuous_fst
  simpa only [conjLoopContraction_apply] using continuous_uncurry_iff.1 <|
    trans_continuous_family _ (symm_continuous_family _ ht) _ (trans_continuous_family _ hc _ ht)

/-- **The contractions of homotopic conjugations.** For a homotopy `H` relative to the end points
from `p` to `p'`, the trace at the constant loop of conjugation along `H` followed by the
contraction `Path.conjLoopContraction p'` is the contraction `Path.conjLoopContraction p`, in the
fundamental groupoid of `Ω X y`. -/
theorem mk_evalAt_conjLoop_comp_mk_conjLoopContraction (H : Path.Homotopy p p') :
    FundamentalGroupoid.fromPath (Homotopic.Quotient.mk (H.conjLoop.evalAt (Path.refl x))) ≫
        FundamentalGroupoid.fromPath (Homotopic.Quotient.mk p'.conjLoopContraction) =
      FundamentalGroupoid.fromPath (Homotopic.Quotient.mk p.conjLoopContraction) := by
  -- The contractions along `H` form a homotopy `G` between the two contractions, as maps
  -- `I → Ω X y`. Its trace at `0` is the trace of `H.conjLoop` at the constant loop and its trace
  -- at `1` is constant, so the naturality square of `G` along `Path.id` is the claim.
  let G : ContinuousMap.Homotopy p.conjLoopContraction.toContinuousMap
      p'.conjLoopContraction.toContinuousMap :=
    { toFun := fun z => (H.eval z.1).conjLoopContraction z.2
      continuous_toFun := continuous_conjLoopContraction_eval H
      map_zero_left := fun a => by rw [eval_zero, Path.coe_toContinuousMap]
      map_one_left := fun a => by rw [eval_one, Path.coe_toContinuousMap] }
  have hG := Homotopic.map_trans_evalAt G Path.id
  have h₀ : ⇑(H.conjLoop.evalAt (Path.refl x)) = ⇑(G.evalAt 0) :=
    funext fun s => (H.eval s).conjLoopContraction.source.symm
  have h₁ : ⇑(Path.refl (Path.refl y)) = ⇑(G.evalAt 1) :=
    funext fun s => (H.eval s).conjLoopContraction.target.symm
  -- `Path.id` is the identity of `I`, so its image under a map has the values of that map.
  have hp : ⇑p.conjLoopContraction = ⇑(Path.id.map (map_continuous
      p.conjLoopContraction.toContinuousMap)) := (rfl)
  have hp' : ⇑p'.conjLoopContraction = ⇑(Path.id.map (map_continuous
      p'.conjLoopContraction.toContinuousMap)) := (rfl)
  rw [FundamentalGroupoid.comp_eq, ← Homotopic.Quotient.mk_trans]
  exact Quotient.sound <| (Homotopic.of_coe_eq
    (funext fun t => by simp only [Path.trans_apply, h₀, hp'])
    (funext fun t => by simp only [Path.trans_apply, hp, h₁]) hG.symm).trans
      (Homotopic.trans_refl _)

end Homotopy

end Path
