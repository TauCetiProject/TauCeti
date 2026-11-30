/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Topology.Subpath
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.Topology.Homotopy.GenLoop.Contractible
import TauCeti.Topology.Homotopy.GenLoop.Homeomorph
import TauCeti.Topology.Homotopy.LoopSpaceFibration
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.PathSpace.Prepend

/-!
# Conjugating loops by a path, and base-point change of `π₂`

A path `p` from `x` to `y` conjugates loops at `x` into loops at `y`:
`Path.conjLoop p ℓ = p⁻¹ ⬝ ℓ ⬝ p`. This is a continuous map `Ω X x → Ω X y`, but it is not
based: it sends the constant loop at `x` to the loop `p⁻¹ ⬝ p` (with a constant middle piece),
which is only contractible. `Path.conjLoopContraction p` is a canonical contraction, the path
of loops `a ↦ q_a⁻¹ ⬝ q_a` along the tails `q_a` of `p` from time `a`. The map on fundamental
groups of loop spaces induced by `Path.conjLoop p`, followed by base-point change along this
contraction, is the **conjugation transport**
`Path.loopSpaceTransport p : π₁(Ω X x, refl x) →* π₁(Ω X y, refl y)`.

Through the identification `π₁(Ω X x, refl x) ≃* π₂(X, x)`
(`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv`), conjugation transport is base-point change
of `π₂` along `p`, the transport `TauCeti.homotopyGroupTransport p` of
`TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange`
(`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_loopSpaceTransport`). The proof deforms the
path: the initial segments `p_r` of `p`, from `x` to `p r`, give squares
`(s, t) ↦ (c_r⁻¹ ⬝ conj_{p_r}(α) ⬝ c_r)(s)(t)` whose boundary is the point `p r`, so they form a
homotopy of generalized loops along `p` in the sense of `TauCeti.GenLoop.HomotopyAlong`. At
`r = 0` the segment is constant, and conjugating by a constant path acts trivially
(`Path.loopSpaceTransport_refl`), because it only reparametrizes loops.

In the loop-space model of `π₂`, a sphere at `x` is a loop of loops at the constant loop, and
gluing it at the centre of a disc bounding a loop `γ` is postcomposition in the fundamental
groupoid of `Ω X x`. Conjugating discs by `p` therefore moves discs bounding `γ` to discs
bounding `p⁻¹ ⬝ γ ⬝ p`, and the result here says that the spheres glued to them move by
base-point change of `π₂`. In particular they keep their Hurewicz classes
(`HomotopyGroup.hurewicz_homotopyGroupTransport`).

Conjugation also turns a *free* homotopy of loops into a based one. A homotopy `F` through loops,
from a loop `γ₀` at `x` to a loop `γ₁` at `y`, is a `ContinuousMap.HomotopyWith` of maps `I → X`
for the property `g 0 = g 1`; it is a cylinder whose seam, the path `F.basepointPath` traced by
the base points of its loops, runs from `x` to `y`. Conjugating the loop of `F` at time `a` by the
tail of the seam from time `a` gives a path of loops at `y` from
`F.basepointPath.conjLoop γ₀` to `(Path.refl y).conjLoop γ₁`, and the reverse of the
reparametrization `Path.conjLoopReflPath γ₁` ends it at `γ₁`. Its class is the morphism
`F.conjLoopHom` of the fundamental groupoid of `Ω X y`. When the seam stays at `x`, `F` is
already a homotopy of loops at `x`, `F.loopPath`, and `F.conjLoopHom` is its class up to these
identifications (`ContinuousMap.HomotopyWith.conjLoopHom_of_forall_eq`).

Conjugating by `p` from `x` to `y` and then by `q` from `y` to `z` is conjugating by `p.trans q`
up to reparametrization: both send `ℓ` to the loop `q⁻¹ ⬝ p⁻¹ ⬝ ℓ ⬝ p ⬝ q`, with the five pieces
placed differently, and one fixed reparametrization of `I` carries one placement to the other. Its
straight-line homotopy gives a path `Path.conjLoopTransPath p q ℓ` from `q.conjLoop (p.conjLoop ℓ)`
to `(p.trans q).conjLoop ℓ`, natural in `ℓ` in the fundamental groupoid of `Ω X z`
(`Path.mk_conjLoopTransPath_comp_map`). It is compatible with the contractions of the conjugated
constant loops: the contraction of `p` conjugated by `q`, followed by the contraction of `q`, is
homotopic to `Path.conjLoopTransPath p q (refl x)` followed by the contraction of `p.trans q`
(`Path.homotopic_conjLoopContraction_trans`). Every loop in these paths of loops lies on
`p.trans q`: all of them are natural for continuous maps (`Path.conjLoop_map`,
`Path.conjLoopContraction_map_apply`, `Path.conjLoopTransPath_map_apply`), and `p` and `q` are the
images under the extension of `p.trans q` to `ℝ` of the segments from `0` to `1 / 2` and from
`1 / 2` to `1`. Along these segments the two paths of loops are homotopic, because the loop space
of `ℝ` is contractible, and the homotopy maps to one in `X`. For a free homotopy of loops `F` and
a path `p` from the base point of its last loop, `F.conjLoopHomTrans p` is the based homotopy
class of `F` conjugated along `F.basepointPath.trans p`.

## Main definitions

* `Path.conjLoop p : C(Ω X x, Ω X y)`: conjugation of loops by `p`.
* `Path.conjLoopContraction p`: the contraction of `p⁻¹ ⬝ refl ⬝ p` to the constant loop at `y`.
* `Path.loopSpaceTransport p`: the conjugation transport on fundamental groups of loop spaces.
* `Path.conjLoopReflPath ℓ`: the reparametrization of a loop `ℓ` into its conjugate by the
  constant path.
* `Path.conjLoopTransPath p q ℓ`: the reparametrization of the loop `ℓ` conjugated by `p` and
  then by `q` into `ℓ` conjugated by `p.trans q`.
* `ContinuousMap.HomotopyWith.basepointPath F`, `ContinuousMap.HomotopyWith.conjLoopPath F`,
  `ContinuousMap.HomotopyWith.conjLoopHom F`: the seam of a free homotopy of loops `F`, the path
  of loops obtained by conjugating `F` along its seam, and the class of the based homotopy of
  loops it gives.
* `ContinuousMap.HomotopyWith.conjLoopHomTrans F p`: the based homotopy class of `F` conjugated
  along a further path `p`.

## Main results

* `Path.map_comp_conjLoopContraction`: conjugation intertwines the action of loops of loops
  with conjugation transport, in the fundamental groupoid of `Ω X y`.
* `Path.loopSpaceTransport_refl`: conjugation by a constant path acts trivially.
* `HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_loopSpaceTransport`: conjugation transport is
  base-point change of `π₂` along `p`.
* `Path.mk_conjLoopReflPath_comp_map`: the reparametrization by the constant path is natural.
* `Path.mk_conjLoopTransPath_comp_map`: the reparametrization of iterated conjugation is natural.
* `Path.homotopic_conjLoopContraction_trans`,
  `Path.map_mk_conjLoopContraction_comp_mk_conjLoopContraction`: iterated conjugation is
  compatible with the contractions of the conjugated constant loops.
* `ContinuousMap.HomotopyWith.conjLoopHom_of_forall_eq`: for a free homotopy of loops whose
  seam is constant, the conjugated homotopy is the homotopy of loops itself, up to the
  identification of the seam with `Path.refl x` and the reparametrization
  `Path.conjLoopReflPath γ₀`.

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

/-- **Conjugation of loops by a path** `p` from `x` to `y`: the loop `p⁻¹ ⬝ (ℓ ⬝ p)` at `y`. -/
def conjLoop (p : Path x y) : C(Ω X x, Ω X y) where
  toFun ℓ := p.symm.trans (ℓ.trans p)
  continuous_toFun := continuous_trans.comp
    (continuous_const.prodMk (continuous_trans.comp (continuous_id.prodMk continuous_const)))

@[simp]
theorem conjLoop_apply (p : Path x y) (ℓ : Ω X x) : p.conjLoop ℓ = p.symm.trans (ℓ.trans p) :=
  (rfl)

/-- The tail `p.subpath a 1` of `p` from time `a`, as a path ending at `y`. -/
private def tail (p : Path x y) (a : I) : Path (p a) y :=
  (p.subpath a 1).cast rfl p.target.symm

private theorem tail_apply (p : Path x y) (a u : I) : p.tail a u = p.subpath a 1 u :=
  (rfl)

/-- The family of loops at `y` whose value at `a` is `q_a⁻¹ ⬝ (ℓ a ⬝ q_a)`, for a continuous
family `ℓ` of loops along `p` and the tail `q_a` of `p` from time `a`. -/
private def conjLoopFamily (p : Path x y) (ℓ : ∀ a, Ω X (p a)) (hℓ : Continuous ↿ℓ) :
    C(I, Ω X y) where
  toFun a := (p.tail a).symm.trans ((ℓ a).trans (p.tail a))
  continuous_toFun := by
    have ht : Continuous ↿p.tail := p.subpath_continuous_family.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    exact continuous_uncurry_iff.1 <| trans_continuous_family _
      (symm_continuous_family _ ht) _ (trans_continuous_family _ hℓ _ ht)

/-- **The contraction of the conjugated constant loop**: the path of loops at `y` whose value at
`a` is `q_a⁻¹ ⬝ (refl ⬝ q_a)` for the tail `q_a` of `p` from time `a`. It starts at
`p.conjLoop (Path.refl x)` and ends at the constant loop. -/
def conjLoopContraction (p : Path x y) : Path (p.conjLoop (refl x)) (refl y) where
  toContinuousMap := p.conjLoopFamily (fun a => refl (p a)) (p.continuous.comp continuous_fst)
  source' := by
    ext t
    simp [conjLoopFamily, tail, trans_apply]
  target' := by
    ext t
    simp [conjLoopFamily, tail_apply, trans_apply]

theorem conjLoopContraction_apply (p : Path x y) (a : I) :
    p.conjLoopContraction a =
      ((p.subpath a 1).cast rfl p.target.symm).symm.trans
        ((refl (p a)).trans ((p.subpath a 1).cast rfl p.target.symm)) :=
  (rfl)

/-- **Conjugation transport** on fundamental groups of loop spaces along a path `p` from `x` to
`y`: the map induced by conjugation of loops by `p`, followed by base-point change along the
contraction `Path.conjLoopContraction p`. It is base-point change of `π₂` along `p`
(`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_loopSpaceTransport`). -/
def loopSpaceTransport (p : Path x y) :
    FundamentalGroup (Ω X x) (refl x) →* FundamentalGroup (Ω X y) (refl y) :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath p.conjLoopContraction).toMonoidHom.comp
    (FundamentalGroup.map p.conjLoop (refl x))

theorem loopSpaceTransport_apply (p : Path x y) (a : FundamentalGroup (Ω X x) (refl x)) :
    p.loopSpaceTransport a =
      .of ((Homotopic.Quotient.mk p.conjLoopContraction).symm.trans
        (((FundamentalGroupoid.map p.conjLoop).map a.asHom).trans
          (Homotopic.Quotient.mk p.conjLoopContraction))) := by
  rw [loopSpaceTransport, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  -- `FundamentalGroup.map` acts on the underlying arrow by `FundamentalGroupoid.map`
  rfl

/-- **Conjugation intertwines loops of loops with conjugation transport**: in the fundamental
groupoid of `Ω X y`, the image under `Path.conjLoop p` of a loop of loops at the constant loop,
followed by the contraction `Path.conjLoopContraction p`, is the contraction followed by the
conjugation transport of the loop of loops. -/
theorem map_comp_conjLoopContraction (p : Path x y)
    (a : FundamentalGroup (Ω X x) (refl x)) :
    (FundamentalGroupoid.map p.conjLoop).map a.asHom ≫
        Homotopic.Quotient.mk p.conjLoopContraction =
      Homotopic.Quotient.mk p.conjLoopContraction ≫ (p.loopSpaceTransport a).asHom := by
  rw [loopSpaceTransport_apply]
  -- the inverse in the fundamental groupoid is the reversed path class
  have h := congrArg (· ≫ (FundamentalGroupoid.map p.conjLoop).map a.asHom ≫
    Homotopic.Quotient.mk p.conjLoopContraction)
      (Groupoid.comp_inv (Homotopic.Quotient.mk p.conjLoopContraction))
  rw [Category.id_comp] at h
  exact h.symm.trans (Category.assoc _ _ _)

/-! ### Conjugation by a constant path -/

/-- The reparametrization of `I` by which conjugation with a constant path rescales a loop. -/
private def conjReparam : Path (0 : I) 1 :=
  (refl 0).symm.trans ((⟨ContinuousMap.id I, rfl, rfl⟩ : Path (0 : I) 1).trans (refl 1))

private theorem conjLoop_refl (ℓ : Ω X x) :
    (refl x).conjLoop ℓ =
      ℓ.reparam conjReparam conjReparam.continuous conjReparam.source conjReparam.target := by
  ext t
  rw [coe_reparam, Function.comp_apply, conjLoop_apply, conjReparam]
  simp only [trans_apply, refl_symm, refl_apply]
  split_ifs
  exacts [ℓ.source.symm, rfl, ℓ.target.symm]

/-- The homotopy from the identity of `Ω X x` to conjugation by the constant path, which
reparametrizes every loop in the same way (`Path.reparamHomotopy`). It fixes the constant
loop. -/
private def conjLoopReflHomotopy (x : X) :
    (ContinuousMap.id (Ω X x)).Homotopy (refl x).conjLoop :=
  (reparamHomotopy conjReparam conjReparam.continuous conjReparam.source
    conjReparam.target).cast rfl (ContinuousMap.ext fun ℓ => (conjLoop_refl ℓ).symm)

private theorem conjLoopContraction_refl_apply (a : I) :
    (refl x).conjLoopContraction a = refl x := by
  ext t
  simp [conjLoopContraction_apply, trans_apply, subpath]

/-- The path in `Ω X x` from a loop `ℓ` to its conjugate `(Path.refl x).conjLoop ℓ` by the
constant path, which reparametrizes `ℓ`. It is the trace at `ℓ` of a homotopy from the identity
of `Ω X x` to conjugation by the constant path. -/
def conjLoopReflPath (ℓ : Ω X x) : Path ℓ ((Path.refl x).conjLoop ℓ) :=
  (conjLoopReflHomotopy x).evalAt ℓ

/-- At the constant loop, the reparametrization `Path.conjLoopReflPath` is the reverse of the
contraction `Path.conjLoopContraction` of the conjugated constant loop. -/
theorem conjLoopReflPath_refl (x : X) :
    conjLoopReflPath (Path.refl x) = (Path.refl x).conjLoopContraction.symm := by
  -- every point of both paths is the constant loop
  refine Path.ext (funext fun u => ?_)
  have h : (conjLoopReflHomotopy x).evalAt (refl x) u = refl x := by
    rw [ContinuousMap.Homotopy.evalAt_apply, conjLoopReflHomotopy,
      ContinuousMap.Homotopy.cast_apply, reparamHomotopy_apply, Homotopy.reparam_refl_eval]
  exact h.trans (conjLoopContraction_refl_apply (σ u)).symm

/-- **Naturality of the reparametrization**: in the fundamental groupoid of `Ω X x`, following
`Path.conjLoopReflPath ℓ` and then the image of a path class `D` under conjugation by the constant
path is `D` followed by `Path.conjLoopReflPath ℓ'`. -/
@[reassoc]
theorem mk_conjLoopReflPath_comp_map {ℓ ℓ' : Ω X x}
    (D : (⟨ℓ⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨ℓ'⟩) :
    FundamentalGroupoid.fromPath (Homotopic.Quotient.mk (conjLoopReflPath ℓ)) ≫
        (FundamentalGroupoid.map (Path.refl x).conjLoop).map D =
      D ≫ FundamentalGroupoid.fromPath (Homotopic.Quotient.mk (conjLoopReflPath ℓ')) := by
  have h := (FundamentalGroupoidFunctor.homotopicMapsNatIso (conjLoopReflHomotopy x)).naturality D
  simp only [FundamentalGroupoidFunctor.homotopicMapsNatIso_app] at h
  -- `h` states the same with `D` replaced by its image under the identity, which is `D` once a
  -- representative is chosen
  induction D using Homotopic.Quotient.ind with
  | mk D => exact h.symm

/-- Reparametrizing the constant loop into its conjugate by the constant path and then following
the contraction `Path.conjLoopContraction` of the conjugated constant loop is trivial. -/
@[reassoc (attr := simp)]
theorem mk_conjLoopReflPath_comp_mk_conjLoopContraction (x : X) :
    FundamentalGroupoid.fromPath (Homotopic.Quotient.mk (conjLoopReflPath (Path.refl x))) ≫
        FundamentalGroupoid.fromPath (Homotopic.Quotient.mk (Path.refl x).conjLoopContraction) =
      𝟙 (⟨Path.refl x⟩ : FundamentalGroupoid (Ω X x)) := by
  simp [conjLoopReflPath_refl, FundamentalGroupoid.comp_eq, FundamentalGroupoid.id_eq_path_refl]

/-- The double loop `c⁻¹ ⬝ (conj_p α ⬝ c)` representing the conjugation transport of the class
of `α`, where `c` is the contraction `Path.conjLoopContraction p`. -/
private def conjDoubleLoop (p : Path x y) (α : Ω (Ω X x) (refl x)) :
    Ω (Ω X y) (refl y) :=
  p.conjLoopContraction.symm.trans ((α.map p.conjLoop.continuous).trans p.conjLoopContraction)

private theorem loopSpaceTransport_fromPath_mk (p : Path x y) (α : Ω (Ω X x) (refl x)) :
    p.loopSpaceTransport (FundamentalGroup.fromPath (.mk α)) =
      FundamentalGroup.fromPath (.mk (p.conjDoubleLoop α)) := by
  simp [loopSpaceTransport, conjDoubleLoop, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
    Homotopic.Quotient.mk_map]

/-- **Conjugation by a constant path acts trivially** on the fundamental group of the loop
space. -/
@[simp]
theorem loopSpaceTransport_refl (x : X) :
    (refl x).loopSpaceTransport = MonoidHom.id _ := by
  refine MonoidHom.ext fun g => ?_
  have hid : FundamentalGroup.map (ContinuousMap.id (Ω X x)) (refl x) g = g :=
    DFunLike.congr_fun (FundamentalGroup.map_id _) g
  -- freely homotopic maps agree on `π₁` up to base-point change along the trace
  have h : (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (refl x).conjLoopContraction).symm g =
        FundamentalGroup.map (refl x).conjLoop (refl x) g := by
    have h := (conjLoopReflHomotopy x).fundamentalGroupMulEquivOfPath_evalAt_map (refl x) g
    rw [hid, ← conjLoopReflPath, conjLoopReflPath_refl] at h
    rwa [← FundamentalGroup.fundamentalGroupMulEquivOfPath_symm]
  rw [loopSpaceTransport, MonoidHom.comp_apply, ← h, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, MonoidHom.id_apply]

/-! ### Conjugation by a concatenation of paths -/

section Trans

variable {z : X}

/-- The piecewise linear function on `ℝ` reparametrizing the loop `q⁻¹ ⬝ ((p⁻¹ ⬝ (ℓ ⬝ p)) ⬝ q)`
into `(q⁻¹ ⬝ p⁻¹) ⬝ (ℓ ⬝ (p ⬝ q))`. -/
private def conjTransReparamAux (t : ℝ) : ℝ :=
  2 * min t (1 / 4) + (max (min t (1 / 2)) (1 / 4) - 1 / 4) / 2 +
    (max (min t (3 / 4)) (1 / 2) - 1 / 2) / 4 + (max (min t (7 / 8)) (3 / 4) - 3 / 4) / 2 +
      2 * (max t (7 / 8) - 7 / 8)

private theorem continuous_conjTransReparamAux : Continuous conjTransReparamAux := by
  unfold conjTransReparamAux; fun_prop

private theorem conjTransReparamAux_cases (t : ℝ) :
    (t ≤ 1 / 4 ∧ conjTransReparamAux t = 2 * t) ∨
      (1 / 4 ≤ t ∧ t ≤ 1 / 2 ∧ conjTransReparamAux t = t / 2 + 3 / 8) ∨
        (1 / 2 ≤ t ∧ t ≤ 3 / 4 ∧ conjTransReparamAux t = t / 4 + 1 / 2) ∨
          (3 / 4 ≤ t ∧ t ≤ 7 / 8 ∧ conjTransReparamAux t = t / 2 + 5 / 16) ∨
            (7 / 8 ≤ t ∧ conjTransReparamAux t = 2 * t - 1) := by
  rcases le_total t (1 / 4) with ha | ha
  · refine .inl ⟨ha, ?_⟩
    rw [conjTransReparamAux, min_eq_left ha, min_eq_left (by linarith), max_eq_right ha,
      min_eq_left (by linarith), max_eq_right (by linarith), min_eq_left (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  rcases le_total t (1 / 2) with hb | hb
  · refine .inr (.inl ⟨ha, hb, ?_⟩)
    rw [conjTransReparamAux, min_eq_right ha, min_eq_left hb, max_eq_left ha,
      min_eq_left (by linarith), max_eq_right hb, min_eq_left (by linarith),
      max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  rcases le_total t (3 / 4) with hc | hc
  · refine .inr (.inr (.inl ⟨hb, hc, ?_⟩))
    rw [conjTransReparamAux, min_eq_right (by linarith), min_eq_right hb,
      max_eq_left (by linarith), min_eq_left hc, max_eq_left hb, min_eq_left (by linarith),
      max_eq_right hc, max_eq_right (by linarith)]
    ring
  rcases le_total t (7 / 8) with hd | hd
  · refine .inr (.inr (.inr (.inl ⟨hc, hd, ?_⟩)))
    rw [conjTransReparamAux, min_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_left (by linarith), min_eq_right hc, max_eq_left (by linarith), min_eq_left hd,
      max_eq_left hc, max_eq_right hd]
    ring
  · refine .inr (.inr (.inr (.inr ⟨hd, ?_⟩)))
    rw [conjTransReparamAux, min_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_left (by linarith), min_eq_right (by linarith), max_eq_left (by linarith),
      min_eq_right hd, max_eq_left (by linarith), max_eq_left hd]
    ring

private theorem conjTransReparamAux_mem (t : I) : conjTransReparamAux t ∈ I := by
  obtain ⟨t, h0, h1⟩ := t
  rcases conjTransReparamAux_cases t with ⟨_, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ |
    ⟨_, he⟩ <;> exact he ▸ ⟨by linarith, by linarith⟩

/-- The reparametrization of `I` carrying `q⁻¹ ⬝ ((p⁻¹ ⬝ (ℓ ⬝ p)) ⬝ q)` to
`(q⁻¹ ⬝ p⁻¹) ⬝ (ℓ ⬝ (p ⬝ q))`. -/
private def conjTransReparam (t : I) : I := ⟨conjTransReparamAux t, conjTransReparamAux_mem t⟩

private theorem continuous_conjTransReparam : Continuous conjTransReparam :=
  (continuous_conjTransReparamAux.comp continuous_subtypeVal).subtype_mk _

private theorem conjTransReparam_zero : conjTransReparam 0 = 0 := by
  ext; norm_num [conjTransReparam, conjTransReparamAux]

private theorem conjTransReparam_one : conjTransReparam 1 = 1 := by
  ext; norm_num [conjTransReparam, conjTransReparamAux]

private theorem conjLoop_trans_eq_reparam (p : Path x y) (q : Path y z) (ℓ : Ω X x) :
    (p.trans q).conjLoop ℓ = (q.conjLoop (p.conjLoop ℓ)).reparam conjTransReparam
      continuous_conjTransReparam conjTransReparam_zero conjTransReparam_one := by
  ext t
  simp only [coe_reparam, Function.comp_apply, conjLoop_apply, trans_symm]
  obtain ⟨t, h0, h1⟩ := t
  have hv : (conjTransReparam ⟨t, h0, h1⟩ : ℝ) = conjTransReparamAux t := rfl
  rcases conjTransReparamAux_cases t with ⟨ha, he⟩ | ⟨ha, hb, he⟩ | ⟨ha, hb, he⟩ |
    ⟨ha, hb, he⟩ | ⟨ha, he⟩
  · rw [trans_apply_of_eq_two_mul _ _ ⟨2 * t, by linarith, by linarith⟩ rfl,
      trans_apply_of_eq_two_mul _ _ ⟨4 * t, by linarith, by linarith⟩ (by simp; ring),
      trans_apply_of_eq_two_mul _ _ ⟨4 * t, by linarith, by linarith⟩ (by rw [hv, he]; simp; ring)]
  · rw [trans_apply_of_eq_two_mul _ _ ⟨2 * t, by linarith, by linarith⟩ rfl,
      trans_apply_of_eq_two_mul_sub_one _ _ ⟨4 * t - 1, by linarith, by linarith⟩ (by simp; ring),
      trans_apply_of_eq_two_mul_sub_one _ _ ⟨t - 1 / 4, by linarith, by linarith⟩
        (by rw [hv, he]; simp; ring),
      trans_apply_of_eq_two_mul _ _ ⟨2 * t - 1 / 2, by linarith, by linarith⟩ (by simp; ring),
      trans_apply_of_eq_two_mul _ _ ⟨4 * t - 1, by linarith, by linarith⟩ (by simp; ring)]
  · rw [trans_apply_of_eq_two_mul_sub_one _ _ ⟨2 * t - 1, by linarith, by linarith⟩ rfl,
      trans_apply_of_eq_two_mul _ _ ⟨4 * t - 2, by linarith, by linarith⟩ (by simp; ring),
      trans_apply_of_eq_two_mul_sub_one _ _ ⟨t / 2, by linarith, by linarith⟩
        (by rw [hv, he]; simp; ring),
      trans_apply_of_eq_two_mul _ _ ⟨t, h0, h1⟩ (by simp; ring),
      trans_apply_of_eq_two_mul_sub_one _ _ ⟨2 * t - 1, by linarith, by linarith⟩ (by simp),
      trans_apply_of_eq_two_mul _ _ ⟨4 * t - 2, by linarith, by linarith⟩ (by simp; ring)]
  · rw [trans_apply_of_eq_two_mul_sub_one _ _ ⟨2 * t - 1, by linarith, by linarith⟩ rfl,
      trans_apply_of_eq_two_mul_sub_one _ _ ⟨4 * t - 3, by linarith, by linarith⟩ (by simp; ring),
      trans_apply_of_eq_two_mul _ _ ⟨8 * t - 6, by linarith, by linarith⟩ (by simp; ring),
      trans_apply_of_eq_two_mul_sub_one _ _ ⟨t - 3 / 8, by linarith, by linarith⟩
        (by rw [hv, he]; simp; ring),
      trans_apply_of_eq_two_mul _ _ ⟨2 * t - 3 / 4, by linarith, by linarith⟩ (by simp; ring),
      trans_apply_of_eq_two_mul_sub_one _ _ ⟨4 * t - 5 / 2, by linarith, by linarith⟩
        (by simp; ring),
      trans_apply_of_eq_two_mul_sub_one _ _ ⟨8 * t - 6, by linarith, by linarith⟩ (by simp; ring)]
  · rw [trans_apply_of_eq_two_mul_sub_one _ _ ⟨2 * t - 1, by linarith, by linarith⟩ rfl,
      trans_apply_of_eq_two_mul_sub_one _ _ ⟨4 * t - 3, by linarith, by linarith⟩ (by simp; ring),
      trans_apply_of_eq_two_mul_sub_one _ _ ⟨8 * t - 7, by linarith, by linarith⟩ (by simp; ring),
      trans_apply_of_eq_two_mul_sub_one _ _ ⟨4 * t - 3, by linarith, by linarith⟩
        (by rw [hv, he]; simp; ring),
      trans_apply_of_eq_two_mul_sub_one _ _ ⟨8 * t - 7, by linarith, by linarith⟩ (by simp; ring)]

/-- The homotopy from conjugating loops by `p` and then by `q` to conjugating them by
`p.trans q`, which reparametrizes every loop in the same way. -/
private def conjLoopTransHomotopy (p : Path x y) (q : Path y z) :
    (q.conjLoop.comp p.conjLoop).Homotopy (p.trans q).conjLoop :=
  ((reparamHomotopy conjTransReparam continuous_conjTransReparam conjTransReparam_zero
    conjTransReparam_one).compContinuousMap (q.conjLoop.comp p.conjLoop)).cast
      (ContinuousMap.id_comp _) (ContinuousMap.ext fun ℓ => (conjLoop_trans_eq_reparam p q ℓ).symm)

/-- The path in `Ω X z` from the loop `ℓ` conjugated by `p` and then by `q` to `ℓ` conjugated by
`p.trans q`, which reparametrizes the loop. -/
def conjLoopTransPath (p : Path x y) (q : Path y z) (ℓ : Ω X x) :
    Path (q.conjLoop (p.conjLoop ℓ)) ((p.trans q).conjLoop ℓ) :=
  (conjLoopTransHomotopy p q).evalAt ℓ

/-- **Naturality of the reparametrization of iterated conjugation.** -/
@[reassoc]
theorem mk_conjLoopTransPath_comp_map (p : Path x y) (q : Path y z) {ℓ ℓ' : Ω X x}
    (D : (⟨ℓ⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨ℓ'⟩) :
    FundamentalGroupoid.fromPath (Homotopic.Quotient.mk (conjLoopTransPath p q ℓ)) ≫
        (FundamentalGroupoid.map (p.trans q).conjLoop).map D =
      (FundamentalGroupoid.map q.conjLoop).map ((FundamentalGroupoid.map p.conjLoop).map D) ≫
        FundamentalGroupoid.fromPath (Homotopic.Quotient.mk (conjLoopTransPath p q ℓ')) := by
  have h :=
    (FundamentalGroupoidFunctor.homotopicMapsNatIso (conjLoopTransHomotopy p q)).naturality D
  simp only [FundamentalGroupoidFunctor.homotopicMapsNatIso_app] at h
  -- the image of `D` under the composite is its image under the two maps once a representative
  -- is chosen
  induction D using Homotopic.Quotient.ind with
  | mk D => exact h.symm

section Map

variable {Y : Type*} [TopologicalSpace Y] {f : X → Y} (hf : Continuous f)

/-- Conjugation of loops is natural for continuous maps. -/
theorem conjLoop_map (p : Path x y) (ℓ : Ω X x) :
    (p.map hf).conjLoop (ℓ.map hf) = (p.conjLoop ℓ).map hf := by
  simp [map_trans, map_symm]

/-- The contraction of the conjugated constant loop is natural for continuous maps. -/
theorem conjLoopContraction_map_apply (p : Path x y) (a : I) :
    (p.map hf).conjLoopContraction a = (p.conjLoopContraction a).map hf := by
  ext t
  simp only [conjLoopContraction_apply, map_trans]
  rfl

/-- The reparametrization of iterated conjugation is natural for continuous maps. -/
theorem conjLoopTransPath_map_apply (p : Path x y) (q : Path y z) (ℓ : Ω X x) (s : I) :
    conjLoopTransPath (p.map hf) (q.map hf) (ℓ.map hf) s =
      (conjLoopTransPath p q ℓ s).map hf := by
  ext t
  simp only [conjLoopTransPath, conjLoopTransHomotopy, ContinuousMap.Homotopy.evalAt_apply,
    ContinuousMap.Homotopy.cast_apply, ContinuousMap.Homotopy.compContinuousMap_apply,
    ContinuousMap.comp_apply, reparamHomotopy_apply, conjLoop_map, Homotopy.eval_apply,
    ContinuousMap.Homotopy.curry_apply, map_coe, Function.comp_apply]
  -- both sides evaluate the extended loop at the same convex combination, and the extension of
  -- the image of a path is the image of its extension
  exact (Homotopy.reparam_apply _ _ _ _ (s, t)).trans
    (congrArg f (Homotopy.reparam_apply (q.conjLoop (p.conjLoop ℓ)) _ _ _ (s, t))).symm

/-- The contraction of the twice conjugated constant loop, through the contractions of `p` and
`q`, is natural for continuous maps. -/
private theorem map_conjLoopContraction_trans_map_apply (p : Path x y) (q : Path y z) (s : I) :
    (((p.map hf).conjLoopContraction.map (q.map hf).conjLoop.continuous).trans
        (q.map hf).conjLoopContraction) s =
      (((p.conjLoopContraction.map q.conjLoop.continuous).trans q.conjLoopContraction) s).map
        hf := by
  rw [trans_apply, trans_apply]
  split_ifs
  · simp only [map_coe, Function.comp_apply, conjLoopContraction_map_apply, conjLoop_map]
  · exact conjLoopContraction_map_apply hf q _

/-- The reparametrization followed by the contraction along `p.trans q` is natural for continuous
maps. -/
private theorem conjLoopTransPath_trans_map_apply (p : Path x y) (q : Path y z) (s : I) :
    ((conjLoopTransPath (p.map hf) (q.map hf) (refl (f x))).trans
        ((p.map hf).trans (q.map hf)).conjLoopContraction) s =
      (((conjLoopTransPath p q (refl x)).trans (p.trans q).conjLoopContraction) s).map hf := by
  rw [trans_apply, trans_apply]
  split_ifs
  · exact conjLoopTransPath_map_apply hf p q (refl x) _
  · rw [← conjLoopContraction_map_apply hf (p.trans q), map_trans]

/-- The two contractions of the twice conjugated constant loop are homotopic along the images of
paths `p` and `q` under a continuous map once they are homotopic along `p` and `q`. -/
private theorem homotopic_conjLoopContraction_map (p : Path x y) (q : Path y z)
    (h : ((p.conjLoopContraction.map q.conjLoop.continuous).trans q.conjLoopContraction).Homotopic
      ((conjLoopTransPath p q (refl x)).trans (p.trans q).conjLoopContraction)) :
    (((p.map hf).conjLoopContraction.map (q.map hf).conjLoop.continuous).trans
        (q.map hf).conjLoopContraction).Homotopic
      ((conjLoopTransPath (p.map hf) (q.map hf) (refl (f x))).trans
        ((p.map hf).trans (q.map hf)).conjLoopContraction) := by
  obtain ⟨G⟩ := h
  refine homotopic_of_continuous_square (fun w => (G w).map hf)
    ((TauCeti.continuous_loopMap hf z).comp G.continuous) (fun s => ?_) (fun s => ?_)
    (fun r => ?_) (fun r => ?_)
  · rw [G.apply_zero, coe_toContinuousMap, map_conjLoopContraction_trans_map_apply]
  · rw [G.apply_one, coe_toContinuousMap, conjLoopTransPath_trans_map_apply]
  · rw [G.source, ← conjLoop_map, ← conjLoop_map, map_refl]
  · rw [G.target, map_refl]

end Map

/-- The homotopy of the two contractions only depends on the values of the paths. -/
private theorem homotopic_conjLoopContraction_trans_of_coe_eq {x' y' z' : X} (p' : Path x' y')
    (q' : Path y' z') (p : Path x y) (q : Path y z) (hp : ⇑p' = ⇑p) (hq : ⇑q' = ⇑q)
    (h : ((p'.conjLoopContraction.map q'.conjLoop.continuous).trans
      q'.conjLoopContraction).Homotopic
      ((conjLoopTransPath p' q' (refl x')).trans (p'.trans q').conjLoopContraction)) :
    ((p.conjLoopContraction.map q.conjLoop.continuous).trans q.conjLoopContraction).Homotopic
      ((conjLoopTransPath p q (refl x)).trans (p.trans q).conjLoopContraction) := by
  obtain rfl : x' = x := by rw [← p'.source, ← p.source, hp]
  obtain rfl : y' = y := by rw [← p'.target, ← p.target, hp]
  obtain rfl : z' = z := by rw [← q'.target, ← q.target, hq]
  obtain rfl : p' = p := Path.ext hp
  obtain rfl : q' = q := Path.ext hq
  exact h

/-- **Conjugation by `p` and then by `q` is conjugation by `p.trans q`, compatibly with the
contractions of the conjugated constant loops.** The two paths of loops at `z` from
`q.conjLoop (p.conjLoop (refl x))` to the constant loop, the contraction `p.conjLoopContraction`
conjugated by `q` followed by `q.conjLoopContraction`, and the reparametrization
`Path.conjLoopTransPath p q (refl x)` followed by `(p.trans q).conjLoopContraction`, are
homotopic. -/
theorem homotopic_conjLoopContraction_trans (p : Path x y) (q : Path y z) :
    ((p.conjLoopContraction.map q.conjLoop.continuous).trans q.conjLoopContraction).Homotopic
      ((conjLoopTransPath p q (refl x)).trans (p.trans q).conjLoopContraction) := by
  -- `p` and `q` are the images under the extension of `p.trans q` of the paths `p₀` from `0` to
  -- `1 / 2` and `q₀` from `1 / 2` to `1` in `ℝ`, along whose loops every two paths with the same
  -- endpoints are homotopic
  let p₀ : Path (0 : ℝ) (1 / 2) := ⟨⟨fun t => (t : ℝ) / 2, by fun_prop⟩, by simp, by simp⟩
  let q₀ : Path (1 / 2 : ℝ) 1 :=
    ⟨⟨fun t => (1 + (t : ℝ)) / 2, by fun_prop⟩, by norm_num, by norm_num⟩
  have : ContractibleSpace (Ω ℝ (1 : ℝ)) :=
    (GenLoop.homeomorphOfUnique (Fin 1)).symm.contractibleSpace
  refine homotopic_conjLoopContraction_trans_of_coe_eq _ _ p q (funext fun t => ?_)
    (funext fun t => ?_) (homotopic_conjLoopContraction_map (p.trans q).continuous_extend p₀ q₀
      (SimplyConnectedSpace.paths_homotopic _ _))
  · have ht : (t : ℝ) / 2 ∈ I := ⟨by linarith [unitInterval.nonneg t], by
      linarith [unitInterval.le_one t]⟩
    simp only [map_coe, Function.comp_apply, p₀, coe_mk_mk]
    rw [extend_apply _ ht, trans_apply_of_eq_two_mul _ _ t (by simp; ring)]
  · have ht : (1 + (t : ℝ)) / 2 ∈ I := ⟨by linarith [unitInterval.nonneg t], by
      linarith [unitInterval.le_one t]⟩
    simp only [map_coe, Function.comp_apply, q₀, coe_mk_mk]
    rw [extend_apply _ ht, trans_apply_of_eq_two_mul_sub_one _ _ t (by simp; ring)]

/-- **Iterated conjugation transport of the contractions**: in the fundamental groupoid of
`Ω X z`, the image under conjugation by `q` of the contraction `p.conjLoopContraction`, followed by
the contraction `q.conjLoopContraction`, is the reparametrization `Path.conjLoopTransPath p q` of
the conjugated constant loop followed by the contraction `(p.trans q).conjLoopContraction`. -/
@[reassoc]
theorem map_mk_conjLoopContraction_comp_mk_conjLoopContraction (p : Path x y) (q : Path y z) :
    (FundamentalGroupoid.map q.conjLoop).map
        (FundamentalGroupoid.fromPath (Homotopic.Quotient.mk p.conjLoopContraction)) ≫
      FundamentalGroupoid.fromPath (Homotopic.Quotient.mk q.conjLoopContraction) =
    FundamentalGroupoid.fromPath (Homotopic.Quotient.mk (conjLoopTransPath p q (refl x))) ≫
      FundamentalGroupoid.fromPath (Homotopic.Quotient.mk (p.trans q).conjLoopContraction) := by
  -- both sides are the classes of the concatenated paths
  exact Quotient.sound (homotopic_conjLoopContraction_trans p q)

end Trans

/-! ### Conjugation along a continuous family of paths -/

/-- The double loops `conjDoubleLoop q α` depend only on the values of `q`. -/
private theorem conjDoubleLoop_congr {b b' : X} (q : Path x b) (q' : Path x b')
    (h : ∀ u, q u = q' u) (α : Ω (Ω X x) (refl x)) (s t : I) :
    q.conjDoubleLoop α s t = q'.conjDoubleLoop α s t := by
  obtain rfl : b = b' := q.target.symm.trans ((h 1).trans q'.target)
  obtain rfl : q = q' := Path.ext (funext h)
  rfl

section Family

variable {ι : Type*} [TopologicalSpace ι] {b : ι → X} (q : ∀ i, Path x (b i))

private theorem continuous_conjLoopContraction_family (hq : Continuous ↿q) :
    Continuous fun w : (ι × I) × I => (q w.1.1).conjLoopContraction w.1.2 w.2 := by
  have ht : Continuous ↿fun v : ι × I => (q v.1).tail v.2 :=
    hq.comp (continuous_fst.fst.prodMk (Set.Icc.continuous_convexComb_prod.comp
      (continuous_fst.snd.prodMk (continuous_const.prodMk continuous_snd))))
  exact trans_continuous_family _ (symm_continuous_family _ ht) _
    (trans_continuous_family (fun v : ι × I => refl (q v.1 v.2))
      (hq.comp continuous_fst) _ ht)

private theorem continuous_conjLoop_family (hq : Continuous ↿q) (α : Ω (Ω X x) (refl x)) :
    Continuous fun w : (ι × I) × I => (q w.1.1).conjLoop (α w.1.2) w.2 := by
  have hα : Continuous fun w : (ι × I) × I => α w.1.2 w.2 :=
    (continuous_uncurry_iff.2 α.continuous).comp (continuous_fst.snd.prodMk continuous_snd)
  have hq' : Continuous ↿fun v : ι × I => q v.1 :=
    hq.comp (continuous_fst.fst.prodMk continuous_snd)
  exact trans_continuous_family _ (symm_continuous_family _ hq') _
    (trans_continuous_family (fun v : ι × I => α v.2) hα _ hq')

private theorem continuous_conjDoubleLoop_family (hq : Continuous ↿q)
    (α : Ω (Ω X x) (refl x)) :
    Continuous fun w : ι × I × I => (q w.1).conjDoubleLoop α w.2.1 w.2.2 := by
  -- concatenate the families of double loops as families of paths in `C(I, X)`
  have hc : ∀ {a b : X}, Continuous fun ℓ : Path a b => (ℓ : C(I, X)) :=
    continuous_induced_dom
  let P := fun i => ((q i).conjLoopContraction).map hc
  let A := fun i => (α.map (q i).conjLoop.continuous).map hc
  have hP : Continuous ↿P := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_conjLoopContraction_family q hq)
  have hA : Continuous ↿A := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_conjLoop_family q hq α)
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

/-- The initial segment of `p` up to time `r`, from `x` to `p r`. -/
private def initSeg (p : Path x y) (r : I) : Path x (p r) :=
  (p.subpath 0 r).cast p.source.symm rfl

/-- The squares of the conjugation transports of `α` along the initial segments of `p`. -/
private def conjDoubleLoopFamily (p : Path x y) (α : Ω (Ω X x) (refl x)) :
    C(I × I^(Fin 2), X) where
  toFun w := (p.initSeg w.1).conjDoubleLoop α (w.2 0) (w.2 1)
  continuous_toFun := by
    have hp : Continuous ↿p.initSeg := p.subpath_continuous_family.comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
    have hz : Continuous fun w : I × I^(Fin 2) => (w.1, w.2 0, w.2 1) := by fun_prop
    exact ((continuous_conjDoubleLoop_family p.initSeg hp α).comp hz).congr fun w => rfl

private theorem conjDoubleLoopFamily_apply (p : Path x y) (α : Ω (Ω X x) (refl x)) (r : I)
    (z : I^(Fin 2)) :
    p.conjDoubleLoopFamily α (r, z) = (p.initSeg r).conjDoubleLoop α (z 0) (z 1) :=
  (rfl)

/-- The squares of the conjugation transports along the initial segments of `p` form a homotopy
of generalized loops along `p`. -/
private def conjDoubleLoopHomotopyAlong (p : Path x y) (α : Ω (Ω X x) (refl x)) :
    TauCeti.GenLoop.HomotopyAlong p (GenLoop.fromDoubleLoop ((refl x).conjDoubleLoop α))
      (GenLoop.fromDoubleLoop (p.conjDoubleLoop α)) where
  toContinuousMap := p.conjDoubleLoopFamily α
  map_zero_left z :=
    (conjDoubleLoop_congr (p.initSeg 0) (refl x) (fun u => by simp [initSeg]) α (z 0)
      (z 1)).trans (GenLoop.fromDoubleLoop_apply _ z).symm
  map_one_left z :=
    (conjDoubleLoop_congr (p.initSeg 1) p (fun u => by simp [initSeg]) α (z 0) (z 1)).trans
      (GenLoop.fromDoubleLoop_apply _ z).symm
  map_boundary r z hz := by
    have h : p.conjDoubleLoopFamily α (r, z) = p r := by
      rw [conjDoubleLoopFamily_apply]
      obtain ⟨i, hi | hi⟩ := hz <;> fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one] at hi <;>
        simp only [hi, Path.source, Path.target, refl_apply]
    exact h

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

/-! ### Free homotopies of loops

A homotopy `F` of loops whose base point moves, from a loop `γ₀` at `x` to a loop `γ₁` at `y`, is a
homotopy of maps `I → X` through loops (`ContinuousMap.HomotopyWith` for the property
`g 0 = g 1`). Its base points trace the path `F.basepointPath` from `x` to `y`. Conjugating each
intermediate loop by the tail of this path from its base point gives a path of loops at `y`,
`F.conjLoopPath`, from `F.basepointPath.conjLoop γ₀` to `(Path.refl y).conjLoop γ₁`. Followed by
the reverse of the reparametrization `Path.conjLoopReflPath γ₁`, its class is `F.conjLoopHom`. -/

namespace ContinuousMap.HomotopyWith

variable {X : Type*} [TopologicalSpace X] {x y : X} {γ₀ : Ω X x} {γ₁ : Ω X y}
  (F : HomotopyWith (γ₀ : C(I, X)) γ₁ fun g => g 0 = g 1)

/-- The **base-point path** of a free homotopy of loops: the path `s ↦ F (s, 0)` traced by the
base points of its loops, from the base point `x` of `γ₀` to the base point `y` of `γ₁`. -/
def basepointPath : Path x y :=
  (F.toHomotopy.evalAt 0).cast γ₀.source.symm γ₁.source.symm

@[simp]
theorem basepointPath_apply (s : I) : F.basepointPath s = F (s, 0) :=
  (rfl)

/-- The loop `t ↦ F (s, t)` of a free homotopy of loops at time `s`, based at `F (s, 0)`. -/
def loopAt (s : I) : Ω X (F.basepointPath s) where
  toFun t := F (s, t)
  continuous_toFun := by fun_prop
  source' := rfl
  target' := (F.prop s).symm

@[simp]
theorem loopAt_apply (s t : I) : F.loopAt s t = F (s, t) :=
  (rfl)

/-- The path of loops at `y` obtained from a free homotopy of loops by conjugating its loop at
time `a` by the tail of the base-point path from time `a`. -/
def conjLoopPath : Path (F.basepointPath.conjLoop γ₀) ((Path.refl y).conjLoop γ₁) where
  toContinuousMap := F.basepointPath.conjLoopFamily F.loopAt F.continuous
  source' := by
    ext t
    simp [Path.conjLoopFamily, Path.tail, Path.trans_apply]
  target' := by
    ext t
    simp [Path.conjLoopFamily, Path.tail_apply, Path.trans_apply]

theorem conjLoopPath_apply (a : I) :
    F.conjLoopPath a =
      ((F.basepointPath.subpath a 1).cast rfl F.basepointPath.target.symm).symm.trans
        ((F.loopAt a).trans ((F.basepointPath.subpath a 1).cast rfl F.basepointPath.target.symm)) :=
  (rfl)

/-- The **based homotopy class of a free homotopy of loops**: the morphism, in the fundamental
groupoid of the loop space `Ω X y`, from `F.basepointPath.conjLoop γ₀` to `γ₁` given by the path
of loops `F.conjLoopPath` to `(Path.refl y).conjLoop γ₁`, which conjugates every loop of `F` by
the tail of its base-point path, followed by the reverse of the reparametrization
`Path.conjLoopReflPath γ₁`. -/
def conjLoopHom :
    (⟨F.basepointPath.conjLoop γ₀⟩ : FundamentalGroupoid (Ω X y)) ⟶ ⟨γ₁⟩ :=
  FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk F.conjLoopPath) ≫
    inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Path.conjLoopReflPath γ₁)))

theorem conjLoopHom_def :
    F.conjLoopHom =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk F.conjLoopPath) ≫
        inv (FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (Path.conjLoopReflPath γ₁))) :=
  (rfl)

/-- **The based homotopy class of a free homotopy of loops, conjugated along a further path.**
For a path `p` from the base point `y` of `γ₁` to a point `z`, the morphism, in the fundamental
groupoid of `Ω X z`, from `γ₀` conjugated along the seam `F.basepointPath` followed by `p` to `γ₁`
conjugated along `p`: the reparametrization `Path.conjLoopTransPath` backwards, followed by the
image of `F.conjLoopHom` under conjugation by `p`. -/
def conjLoopHomTrans {z : X} (p : Path y z) :
    (⟨(F.basepointPath.trans p).conjLoop γ₀⟩ : FundamentalGroupoid (Ω X z)) ⟶ ⟨p.conjLoop γ₁⟩ :=
  inv (FundamentalGroupoid.fromPath
      (Path.Homotopic.Quotient.mk (F.basepointPath.conjLoopTransPath p γ₀))) ≫
    FundamentalGroupoid.fromPath (F.conjLoopHom.map p.conjLoop)

theorem conjLoopHomTrans_def {z : X} (p : Path y z) :
    F.conjLoopHomTrans p =
      inv (FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (F.basepointPath.conjLoopTransPath p γ₀))) ≫
        FundamentalGroupoid.fromPath (F.conjLoopHom.map p.conjLoop) :=
  (rfl)

/-- The inverse of `F.conjLoopHomTrans p` is the image of the inverse of `F.conjLoopHom` under
conjugation by `p`, followed by the reparametrization `Path.conjLoopTransPath`. -/
theorem inv_conjLoopHomTrans {z : X} (p : Path y z) :
    inv (F.conjLoopHomTrans p) =
      FundamentalGroupoid.fromPath ((inv F.conjLoopHom).map p.conjLoop) ≫
        FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (F.basepointPath.conjLoopTransPath p γ₀)) := by
  refine IsIso.inv_eq_of_hom_inv_id ?_
  -- conjugation by `p` carries the inverse of `F.conjLoopHom` to the inverse of its image
  have h : FundamentalGroupoid.fromPath (F.conjLoopHom.map p.conjLoop) ≫
      FundamentalGroupoid.fromPath ((inv F.conjLoopHom).map p.conjLoop) = 𝟙 _ := by
    have h := (FundamentalGroupoid.map p.conjLoop).map_comp F.conjLoopHom (inv F.conjLoopHom)
    rw [IsIso.hom_inv_id, CategoryTheory.Functor.map_id] at h
    exact h.symm
  rw [conjLoopHomTrans_def, Category.assoc, reassoc_of% h, IsIso.inv_hom_id]

section Based

variable {γ₀ γ₁ : Ω X x} (F : HomotopyWith (γ₀ : C(I, X)) γ₁ fun g => g 0 = g 1)

/-- The homotopy of loops at `x` given by a free homotopy of loops whose base point stays at
`x`: the path `s ↦ F (s, ·)` in `Ω X x`. -/
def loopPath (h : ∀ s, F (s, 0) = x) : Path γ₀ γ₁ :=
  Path.ofContinuousFamily (fun s t => F (s, t)) F.continuous h
    (fun s => (F.prop s).symm.trans (h s)) F.apply_zero F.apply_one

@[simp]
theorem loopPath_apply (h : ∀ s, F (s, 0) = x) (s t : I) : F.loopPath h s t = F (s, t) :=
  Path.ofContinuousFamily_apply _ _ _ _ _ _ s t

/-- If the base point of every loop of `F` is `x`, the base-point path of `F` is constant. -/
theorem basepointPath_eq_refl (h : ∀ s, F (s, 0) = x) : F.basepointPath = Path.refl x :=
  Path.ext (funext fun s => (F.basepointPath_apply s).trans (h s))

/-- **A free homotopy of loops with a fixed base point** is, after conjugation, its own homotopy
of loops: if the base point of every loop of `F` is `x`, then `F.conjLoopHom` is the homotopy
class of `F.loopPath`, preceded by the identification of `F.basepointPath.conjLoop γ₀` with
`(Path.refl x).conjLoop γ₀` and the reparametrization `Path.conjLoopReflPath γ₀` backwards. -/
theorem conjLoopHom_of_forall_eq (h : ∀ s, F (s, 0) = x) :
    F.conjLoopHom = eqToHom (congrArg (fun q : Path x x =>
        (⟨q.conjLoop γ₀⟩ : FundamentalGroupoid (Ω X x))) (F.basepointPath_eq_refl h)) ≫
      inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Path.conjLoopReflPath γ₀))) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.loopPath h)) := by
  have hb : F.basepointPath.conjLoop γ₀ = (Path.refl x).conjLoop γ₀ :=
    congrArg (fun q : Path x x => q.conjLoop γ₀) (F.basepointPath_eq_refl h)
  set Q := (F.loopPath h).map (Path.refl x).conjLoop.continuous
  -- conjugating by the tails of a constant base-point path is conjugating by the constant path
  have hA : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk F.conjLoopPath) =
      eqToHom (congrArg FundamentalGroupoid.mk hb) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk Q) := by
    have hc := FundamentalGroupoid.conj_eqToHom (p := Path.Homotopic.Quotient.mk Q) hb rfl
    rw [eqToHom_refl, Category.comp_id] at hc
    rw [hc, ← Path.Homotopic.Quotient.mk_cast]
    refine congrArg (fun q => FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk q))
      (Path.ext (funext fun a => Path.ext (funext fun t => ?_)))
    simp [conjLoopPath, Path.conjLoopFamily, Q, Path.tail_apply, Path.trans_apply, h]
  have hR := Path.mk_conjLoopReflPath_comp_map (Path.Homotopic.Quotient.mk (F.loopPath h))
  rw [FundamentalGroupoid.map_map, ← Path.Homotopic.Quotient.mk_map] at hR
  rw [conjLoopHom, hA, Category.assoc]
  congr 1
  rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
  exact hR

end Based

end ContinuousMap.HomotopyWith
