/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.PreimageSingleton
public import TauCeti.Topology.Homotopy.HurewiczFibration.Transport
public import TauCeti.Topology.PathSpace.Moore.Comparison.Basic
public import TauCeti.Topology.PathSpace.Moore.Replacement.Basic

/-!
# Transport along a loop and the loop action on the Moore fibre

Let `p : E → B` be a map with a lifting function `Λ` on paths of the unit interval, `b ∈ B`, and
`F' = TauCeti.MooreReplacement.Fiber p b` the fibre over `b` of the Moore-path replacement of `p`,
the pairs `(e, γ)` of a point `e ∈ E` and a Moore path `γ` from `p e` to `b`. The Moore loops at
`b` act strictly on `F'` from the right, `(e, γ) · ω = (e, γ · ω)`
(`TauCeti.MooreReplacement.Fiber.act`), and the fibre `p⁻¹(b)` sits in `F'` through
`f ↦ (f, const)` (`TauCeti.MooreLiftingFunction.fiberIncl`).

For a loop `γ` at `b` on the unit interval, transport along `γ`
(`TauCeti.LiftingFunction.transport`) is a self-map of `p⁻¹(b)`. Including the fibre and then
acting by the Moore loop of `γ` is homotopic to transporting along `γ` and then including the fibre
(`TauCeti.LiftingFunction.fiberActHomotopy`): at time `s` the point `f` goes to the pair of the
lift of `γ` from `f` at time `s` with the rest `γ|[s, 1]` of the loop, which runs from
`(f, γ) = (f, const) · γ` to `(Λ(f, γ)(1), const)`.

So on any homotopy-invariant functor of `F'`, such as its chains, the action of the Moore loop of
`γ` on the image of the fibre is the transport along `γ`. This is what identifies the action of
`π₁(B, b)` on the homology of the DG local system `C_*(F')` of a Hurewicz fibration with the
monodromy of the local system of fibre homology
(`TauCeti.fiberLocalSystemCohomologyRepresentationEquiv`).

The fibre `p⁻¹(b)` appears in two forms: as the preimage `p ⁻¹' {b}`, the domain of transport,
and as the subtype `{e // p e = b}`, the domain of `fiberIncl`. They are identified by the identity
on points (`ContinuousMap.preimageSingletonHomeomorphSubtype`).

## Main definitions

* `TauCeti.MooreReplacement.Fiber.actLoop ω`: the action of a Moore loop `ω` on `F'`, as a
  continuous self-map.
* `TauCeti.LiftingFunction.fiberActHomotopy Λ γ`: the homotopy from `(·) · γ` on the fibre to the
  transport along `γ`, both followed or preceded by the inclusion of the fibre into `F'`.

## Main results

* `TauCeti.LiftingFunction.actLoop_comp_fiberIncl_homotopic`: acting by the Moore loop of `γ` on
  the fibre is homotopic to transport along `γ`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1.
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter I.7.
-/

public noncomputable section

open scoped NNReal
open unitInterval

universe u v

namespace TauCeti

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  {b : B}

namespace MooreReplacement.Fiber

/-- The right action of a fixed Moore loop `ω` at `b` on the fibre `F'`, `x ↦ x · ω`, as a
continuous self-map. -/
def actLoop (ω : MooreLoopSpace B b) : C(Fiber p b, Fiber p b) :=
  ⟨fun x ↦ x.act ω, continuous_act.comp (continuous_id.prodMk continuous_const)⟩

@[simp]
theorem actLoop_apply (ω : MooreLoopSpace B b) (x : Fiber p b) : actLoop ω x = x.act ω :=
  (rfl)

end MooreReplacement.Fiber

namespace LiftingFunction

open MooreReplacement MooreLiftingFunction

variable (Λ : LiftingFunction p)

private theorem source_drop_toMoorePath (γ : Path b b) (f : p ⁻¹' {b}) (s : I) :
    (γ.toMoorePath.drop (toNNReal s)).source =
      p (Λ.lift f γ.toContinuousMap (γ.source.trans (f.property : p f = b).symm) s) := by
  rw [MoorePath.source_drop, Path.toMoorePath_apply, apply_lift, Path.coe_toContinuousMap]
  exact (γ.extend_apply s.property).trans (congrArg γ (Subtype.ext (coe_toNNReal s)))

/-- The **homotopy from the loop action to transport**: for a loop `γ` at `b`, the map
`f ↦ (f, const) · γ` from the fibre `p⁻¹(b)` to `F'` is homotopic to `f ↦ (Λ(f, γ)(1), const)`.
At time `s` it sends `f` to the pair of the lift `Λ(f, γ)(s)` of `γ` from `f` with the rest
`γ|[s, 1]` of the loop, a Moore path of length `1 - s` from `γ s` to `b`. The fibre `p⁻¹(b)` is
read in `F'` through `ContinuousMap.preimageSingletonHomeomorphSubtype` and `fiberIncl`. -/
def fiberActHomotopy (γ : Path b b) :
    ContinuousMap.Homotopy
      ((Fiber.actLoop γ.toMooreLoop).comp ((fiberIncl p b).comp
        (p.preimageSingletonHomeomorphSubtype b : C(p ⁻¹' {b}, {e // p e = b}))))
      (((fiberIncl p b).comp
        (p.preimageSingletonHomeomorphSubtype b : C(p ⁻¹' {b}, {e // p e = b}))).comp
        (Λ.transport γ)) where
  toFun y := Fiber.mk' (MooreReplacement.mk
      (Λ.lift y.2 γ.toContinuousMap (γ.source.trans (y.2.property : p y.2 = b).symm) y.1)
      (γ.toMoorePath.drop (toNNReal y.1)) (source_drop_toMoorePath Λ γ y.2 y.1))
    (by rw [path_mk, MoorePath.target_drop, Path.target_toMoorePath])
  continuous_toFun := by
    have hf : Continuous fun y : I × p ⁻¹' {b} ↦
        Λ.lift y.2 γ.toContinuousMap (γ.source.trans (y.2.property : p y.2 = b).symm) y.1 :=
      continuous_eval.comp ((Λ.continuous_lift
        (continuous_subtypeVal.comp continuous_snd) continuous_const _).prodMk continuous_fst)
    have hg : Continuous fun y : I × p ⁻¹' {b} ↦ γ.toMoorePath.drop (toNNReal y.1) :=
      continuous_const.moorePath_drop (toNNReal_continuous.comp continuous_fst)
    exact Fiber.continuous_mk' (continuous_mk hf hg _) _
  map_zero_left f := by
    refine Fiber.ext (MooreReplacement.ext ?_ ?_)
    · simp
    · simp only [Fiber.val_mk', path_mk, toNNReal_zero, MoorePath.drop_zero,
        ContinuousMap.comp_apply, Fiber.actLoop_apply, Fiber.path_act, val_fiberIncl, path_incl,
        Path.toMoorePath_toMooreLoop, MoorePath.refl_trans]
  map_one_left f := by
    refine Fiber.ext (MooreReplacement.ext ?_ ?_)
    · simp [transport_apply_coe]
    · simp only [Fiber.val_mk', path_mk, toNNReal_one, ContinuousMap.comp_apply, val_fiberIncl,
        path_incl]
      rw [MoorePath.drop_of_length_le _ (by rw [Path.length_toMoorePath]),
        Path.target_toMoorePath, ContinuousMap.coe_ofClass,
        ContinuousMap.coe_preimageSingletonHomeomorphSubtype_apply,
        (Λ.transport γ f).property]

@[simp]
theorem point_val_fiberActHomotopy (γ : Path b b) (y : I × p ⁻¹' {b}) :
    (Λ.fiberActHomotopy γ y).val.point =
      Λ.lift y.2 γ.toContinuousMap (γ.source.trans (y.2.property : p y.2 = b).symm) y.1 := by
  -- The homotopy is `Fiber.mk'` of its pair by definition, and `Fiber.mk'` has no simp lemma
  -- through the coercion of a homotopy to a function.
  change (Fiber.mk' _ _).val.point = _
  rw [Fiber.val_mk', point_mk]

@[simp]
theorem path_val_fiberActHomotopy (γ : Path b b) (y : I × p ⁻¹' {b}) :
    (Λ.fiberActHomotopy γ y).val.path = γ.toMoorePath.drop (toNNReal y.1) := by
  -- As in `point_val_fiberActHomotopy`: the homotopy is `Fiber.mk'` of its pair by definition.
  change (Fiber.mk' _ _).val.path = _
  rw [Fiber.val_mk', path_mk]

/-- **Acting by a loop on the fibre is transport along it**, up to homotopy in `F'`: including the
fibre `p⁻¹(b)` into the fibre `F'` of the Moore-path replacement and acting by the Moore loop of a
loop `γ` at `b` is homotopic to transporting along `γ` and then including the fibre. -/
theorem actLoop_comp_fiberIncl_homotopic (γ : Path b b) :
    ((Fiber.actLoop γ.toMooreLoop).comp ((fiberIncl p b).comp
        (p.preimageSingletonHomeomorphSubtype b : C(p ⁻¹' {b}, {e // p e = b})))).Homotopic
      (((fiberIncl p b).comp
        (p.preimageSingletonHomeomorphSubtype b : C(p ⁻¹' {b}, {e // p e = b}))).comp
        (Λ.transport γ)) :=
  ⟨Λ.fiberActHomotopy γ⟩

end LiftingFunction

end TauCeti
