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
import TauCeti.AlgebraicTopology.FundamentalGroup.Basic
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import TauCeti.Topology.Homotopy.GenLoop.Contractible
import TauCeti.Topology.Homotopy.GenLoop.Homeomorph
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.Path.Extend.Basic
import TauCeti.Topology.Path.Map
import TauCeti.Topology.PathSpace.Loop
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

Conjugating by a concatenated path `p.trans q` and conjugating by `p` and then by `q` differ by a
fixed reparametrization of `I`, so the two conjugations are homotopic, and the trace of the
homotopy at a loop `ℓ` is a path of loops `Path.conjLoopTransPath p q ℓ`, natural in `ℓ`
(`Path.mk_conjLoopTransPath_comp_map`). At the constant loop it carries the contraction of the
conjugate by `p.trans q` to the contraction of the conjugate by `p` conjugated by `q`, followed by
the contraction of the conjugate by `q`
(`Path.mk_conjLoopTransPath_comp_map_conjLoopContraction`). This is an equality of classes of paths
of loops, and it is proved in a universal case: every loop involved runs along `p.trans q`,
so it is the image, under the extension `ℝ → X` of `p.trans q`, of the same construction for the
two halves of the segment `[0, 1]` of `ℝ`, whose loop space is contractible.
For a free homotopy of loops `F` followed by a path `p` from the end of its seam, the reverse of
`F.conjLoopHom` conjugated by `p` and the reverse of `Path.conjLoopTransPath` give the based
homotopy `F.conjLoopTransHom p` from `p.conjLoop γ₁` to the conjugate of `γ₀` along the
concatenated path `F.basepointPath.trans p`.

## Main definitions

* `Path.conjLoop p : C(Ω X x, Ω X y)`: conjugation of loops by `p`.
* `Path.conjLoopContraction p`: the contraction of `p⁻¹ ⬝ refl ⬝ p` to the constant loop at `y`.
* `Path.loopSpaceTransport p`: the conjugation transport on fundamental groups of loop spaces.
* `Path.conjLoopReflPath ℓ`: the reparametrization of a loop `ℓ` into its conjugate by the
  constant path.
* `ContinuousMap.HomotopyWith.basepointPath F`, `ContinuousMap.HomotopyWith.conjLoopPath F`,
  `ContinuousMap.HomotopyWith.conjLoopHom F`: the seam of a free homotopy of loops `F`, the path
  of loops obtained by conjugating `F` along its seam, and the class of the based homotopy of
  loops it gives.
* `Path.conjLoopTransPath p q ℓ`: the reparametrization from the conjugate of `ℓ` by `p.trans q`
  to its conjugate by `p` and then `q`.
* `ContinuousMap.HomotopyWith.conjLoopTransHom F p`: the based homotopy class of a free homotopy
  of loops followed by a path.

## Main results

* `Path.map_comp_conjLoopContraction`: conjugation intertwines the action of loops of loops
  with conjugation transport, in the fundamental groupoid of `Ω X y`.
* `Path.loopSpaceTransport_refl`: conjugation by a constant path acts trivially.
* `Path.conjLoop_continuous_family`, `Path.conjLoopContraction_continuous_family`,
  `Path.map_conjLoop_continuous_family`,
  `ContinuousMap.HomotopyWith.basepointPath_continuous_family`,
  `ContinuousMap.HomotopyWith.conjLoopPath_continuous_family`: the conjugation constructions are
  continuous along continuous families of paths and of free homotopies of loops.
* `HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_loopSpaceTransport`: conjugation transport is
  base-point change of `π₂` along `p`.
* `Path.mk_conjLoopReflPath_comp_map`: the reparametrization by the constant path is natural.
* `Path.mk_conjLoopTransPath_comp_map`: the reparametrization `Path.conjLoopTransPath` is natural.
* `Path.mk_conjLoopTransPath_comp_map_conjLoopContraction`: at the constant loop, it compares the
  contraction for `p.trans q` with those for `p` and `q`.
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

/-- **Conjugation of loops in families.** For continuous families of paths `p i` from `a i` to
`b i` and of loops `ℓ i` at `a i`, the conjugated loops `(p i).conjLoop (ℓ i)` form a continuous
family of loops. -/
theorem conjLoop_continuous_family {ι : Type*} [TopologicalSpace ι] {a b : ι → X}
    (p : ∀ i, Path (a i) (b i)) (hp : Continuous ↿p) (ℓ : ∀ i, Ω X (a i)) (hℓ : Continuous ↿ℓ) :
    Continuous ↿fun i => (p i).conjLoop (ℓ i) :=
  trans_continuous_family _ (symm_continuous_family _ hp) _ (trans_continuous_family _ hℓ _ hp)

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
    exact continuous_uncurry_iff.1 (conjLoop_continuous_family p.tail ht ℓ hℓ)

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

/-! ### Conjugation along a continuous family of paths -/

/-- The double loops `conjDoubleLoop q α` depend only on the values of `q`. -/
private theorem conjDoubleLoop_congr {b b' : X} (q : Path x b) (q' : Path x b')
    (h : ∀ u, q u = q' u) (α : Ω (Ω X x) (refl x)) (s t : I) :
    q.conjDoubleLoop α s t = q'.conjDoubleLoop α s t := by
  obtain rfl : b = b' := q.target.symm.trans ((h 1).trans q'.target)
  obtain rfl : q = q' := Path.ext (funext h)
  rfl

section Family

variable {ι : Type*} [TopologicalSpace ι]

/-- The tails of a continuous family of paths, from a moving time to the end, form a continuous
family of paths. -/
private theorem tail_continuous_family {a b : ι → X} (q : ∀ i, Path (a i) (b i))
    (hq : Continuous ↿q) : Continuous ↿fun v : ι × I => (q v.1).tail v.2 :=
  hq.comp (continuous_fst.fst.prodMk (Set.Icc.continuous_convexComb_prod.comp
    (continuous_fst.snd.prodMk (continuous_const.prodMk continuous_snd))))

/-- **The contractions of the conjugated constant loops in families.** For a continuous family of
paths `q i`, the contractions `(q i).conjLoopContraction` depend continuously on the member and
both of their variables. -/
theorem conjLoopContraction_continuous_family {a b : ι → X} (q : ∀ i, Path (a i) (b i))
    (hq : Continuous ↿q) :
    Continuous fun w : (ι × I) × I => (q w.1.1).conjLoopContraction w.1.2 w.2 :=
  conjLoop_continuous_family _ (tail_continuous_family q hq) (fun v => refl (q v.1 v.2))
    (hq.comp continuous_fst)

/-- **Conjugation of paths of loops in families.** For continuous families of paths `p i` from
`a i` to `y` and of paths of loops `d i` at `a i`, the paths of loops `d i` conjugated by `p i`
form a continuous family of paths of loops at `y`. -/
theorem map_conjLoop_continuous_family {a : ι → X} {γ δ : ∀ i, Ω X (a i)}
    (p : ∀ i, Path (a i) y) (hp : Continuous ↿p) (d : ∀ i, Path (γ i) (δ i))
    (hd : Continuous fun w : ι × I × I => d w.1 w.2.1 w.2.2) :
    Continuous ↿fun i => (d i).map (p i).conjLoop.continuous :=
  continuous_uncurry_iff.1 (conjLoop_continuous_family (fun v : ι × I => p v.1)
    (hp.comp (continuous_fst.fst.prodMk continuous_snd)) (fun v => d v.1 v.2)
    (hd.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))))

variable {b : ι → X} (q : ∀ i, Path x (b i))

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
  (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)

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

section Family

variable {ι : Type*} [TopologicalSpace ι]

/-- **The seams of a continuous family of free homotopies of loops** form a continuous family of
paths. -/
theorem basepointPath_continuous_family {a b : ι → X} {γ₀ : ∀ i, Ω X (a i)} {γ₁ : ∀ i, Ω X (b i)}
    (F : ∀ i, HomotopyWith (γ₀ i).toContinuousMap (γ₁ i).toContinuousMap fun g => g 0 = g 1)
    (hF : Continuous fun w : ι × I × I => F w.1 w.2) :
    Continuous ↿fun i => (F i).basepointPath :=
  hF.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

/-- **The conjugated paths of loops of a continuous family of free homotopies of loops**, ending
at one loop `γ₁`, form a continuous family of paths in the loop space of the end. -/
theorem conjLoopPath_continuous_family {a : ι → X} {γ₀ : ∀ i, Ω X (a i)}
    (F : ∀ i, HomotopyWith (γ₀ i).toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)
    (hF : Continuous fun w : ι × I × I => F w.1 w.2) :
    Continuous ↿fun i => (F i).conjLoopPath :=
  Path.continuous_uncurry_iff.1 (Path.conjLoop_continuous_family _
    (Path.tail_continuous_family _ (basepointPath_continuous_family F hF))
    (fun v : ι × I => (F v.1).loopAt v.2)
    (hF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))))

end Family

section Based

variable {γ₀ γ₁ : Ω X x} (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)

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

/-! ### Conjugation by a concatenated path -/

namespace Path

variable {X : Type*} [TopologicalSpace X] {x y z : X}

/-- The segment of `I` from `a` to `b`. -/
private def segI (a b : I) : Path a b where
  toFun := Set.Icc.convexComb a b
  continuous_toFun := by fun_prop
  source' := Set.Icc.convexComb_zero a b
  target' := Set.Icc.convexComb_one a b

private theorem coe_segI_apply (a b u : I) : ((segI a b u : I) : ℝ) = (1 - u) * a + u * b := by
  rw [segI, Path.coe_mk_mk, Set.Icc.coe_convexComb]

/-- The reparametrization of `I` carrying `(p ⬝ q)⁻¹ ⬝ (ℓ ⬝ (p ⬝ q))` to
`q⁻¹ ⬝ ((p⁻¹ ⬝ (ℓ ⬝ p)) ⬝ q)`: it is piecewise linear, and sends the five pieces of the second loop,
of lengths `1/2, 1/8, 1/16, 1/16, 1/4`, onto the five pieces of the first, of lengths
`1/4, 1/4, 1/4, 1/8, 1/8`. -/
private def conjTransReparam : Path (0 : I) 1 :=
  (segI 0 ⟨1 / 4, by norm_num, by norm_num⟩).trans
    (((segI _ ⟨1 / 2, by norm_num, by norm_num⟩).trans
      ((segI _ ⟨3 / 4, by norm_num, by norm_num⟩).trans
        (segI _ ⟨7 / 8, by norm_num, by norm_num⟩))).trans (segI _ 1))

/-- Conjugating by `p` and then by `q` reparametrizes conjugation by `p.trans q`. -/
private theorem conjLoop_conjLoop_eq_reparam (p : Path x y) (q : Path y z) (ℓ : Ω X x) :
    q.conjLoop (p.conjLoop ℓ) = ((p.trans q).conjLoop ℓ).reparam conjTransReparam
      conjTransReparam.continuous conjTransReparam.source conjTransReparam.target := by
  set Ψ := (p.trans q).conjLoop ℓ with hΨ
  have hΨt : ∀ t, Ψ t = ((q.symm.trans p.symm).trans (ℓ.trans (p.trans q))) t := by
    intro t
    rw [hΨ, conjLoop_apply, trans_symm]
  -- each piece of the conjugate by `p` and then `q` is `Ψ` along one segment of `I`
  have key : ∀ (a b : I) {w w' : X} (γ : Path w w'),
      (∀ u v : I, ((v : ℝ) = (1 - u) * a + u * b) → Ψ v = γ u) → ⇑Ψ ∘ ⇑(segI a b) = ⇑γ :=
    fun a b _ _ γ h => funext fun u => h u _ (coe_segI_apply a b u)
  ext t
  refine congrFun (comp_trans_eq_trans_iff.2 ⟨key _ _ _ fun u v hv => ?_,
    comp_trans_eq_trans_iff.2 ⟨comp_trans_eq_trans_iff.2 ⟨key _ _ _ fun u v hv => ?_,
      comp_trans_eq_trans_iff.2 ⟨key _ _ _ fun u v hv => ?_, key _ _ _ fun u v hv => ?_⟩⟩,
      key _ _ _ fun u v hv => ?_⟩⟩).symm t
  -- on each segment, evaluate `Ψ`; at the breakpoints both sides are an end point of `p` or `q`
  all_goals
    have hu₀ := unitInterval.nonneg u
    have hu₁ := unitInterval.le_one u
    rw [hΨt]
    simp only [trans_apply, symm_apply, Function.comp_apply, Set.Icc.coe_zero, Set.Icc.coe_one]
      at hv ⊢
    split_ifs <;> (try (exfalso; nlinarith)) <;>
      (try (congr 1; ext; simp only [coe_symm_eq]; nlinarith))
  all_goals
    simp only [← extend_extends', coe_symm_eq]
    first
    | rw [extend_of_le_zero _ (by nlinarith), extend_of_le_zero _ (by nlinarith)]
    | rw [extend_of_le_zero _ (by nlinarith), extend_of_one_le _ (by nlinarith)]
    | rw [extend_of_one_le _ (by nlinarith), extend_of_le_zero _ (by nlinarith)]

/-- The homotopy from conjugation by `p.trans q` to conjugation by `p` followed by conjugation by
`q`, which reparametrizes every loop in the same way. -/
private def conjLoopTransHomotopy (p : Path x y) (q : Path y z) :
    ContinuousMap.Homotopy (p.trans q).conjLoop (q.conjLoop.comp p.conjLoop) :=
  ((reparamHomotopy conjTransReparam conjTransReparam.continuous conjTransReparam.source
    conjTransReparam.target).compContinuousMap (p.trans q).conjLoop).cast
    (ContinuousMap.id_comp _) (ContinuousMap.ext fun ℓ => (conjLoop_conjLoop_eq_reparam p q ℓ).symm)

/-- The path in `Ω X z` from the conjugate `(p.trans q).conjLoop ℓ` of a loop `ℓ` by a
concatenated path to its conjugate `q.conjLoop (p.conjLoop ℓ)` by `p` and then by `q`. It is the
trace at `ℓ` of a homotopy between the two conjugations, which reparametrizes every loop in the
same way. -/
def conjLoopTransPath (p : Path x y) (q : Path y z) (ℓ : Ω X x) :
    Path ((p.trans q).conjLoop ℓ) (q.conjLoop (p.conjLoop ℓ)) :=
  (conjLoopTransHomotopy p q).evalAt ℓ

private theorem conjLoopTransPath_apply (p : Path x y) (q : Path y z) (ℓ : Ω X x) (s t : I) :
    conjLoopTransPath p q ℓ s t =
      ((p.trans q).conjLoop ℓ).extend (σ s * t + s * conjTransReparam t) := by
  rw [conjLoopTransPath, ContinuousMap.Homotopy.evalAt_apply, conjLoopTransHomotopy,
    ContinuousMap.Homotopy.cast_apply, ContinuousMap.Homotopy.compContinuousMap_apply]
  simp [Homotopy.reparam_apply]

/-- **Naturality of the comparison of conjugations**: in the fundamental groupoid of `Ω X z`,
following `Path.conjLoopTransPath p q ℓ` and then the image of a path class `D` under conjugation
by `p` and then `q` is the image of `D` under conjugation by `p.trans q` followed by
`Path.conjLoopTransPath p q ℓ'`. -/
@[reassoc]
theorem mk_conjLoopTransPath_comp_map (p : Path x y) (q : Path y z) {ℓ ℓ' : Ω X x}
    (D : (⟨ℓ⟩ : FundamentalGroupoid (Ω X x)) ⟶ ⟨ℓ'⟩) :
    FundamentalGroupoid.fromPath (Homotopic.Quotient.mk (conjLoopTransPath p q ℓ)) ≫
        (FundamentalGroupoid.map q.conjLoop).map ((FundamentalGroupoid.map p.conjLoop).map D) =
      (FundamentalGroupoid.map (p.trans q).conjLoop).map D ≫
        FundamentalGroupoid.fromPath (Homotopic.Quotient.mk (conjLoopTransPath p q ℓ')) := by
  have h :=
    (FundamentalGroupoidFunctor.homotopicMapsNatIso (conjLoopTransHomotopy p q)).naturality D
  rw [FundamentalGroupoid.map_comp_map] at h
  exact h.symm

section Universal

/-! The comparison of the contractions is proved in a universal case. Every loop involved runs
along `p.trans q`, so it is the image under `f = (p.trans q).extend : ℝ → X` of the same
construction for the two halves of the segment `[0, 1]` of `ℝ`, whose loop space is
simply connected. -/

variable {Y : Type*} [TopologicalSpace Y] {g : Y → X}

private theorem comp_conjLoop_eq {a b : Y} {p' : Path a b} {ℓ' : Ω Y a} {p : Path x y}
    {ℓ : Ω X x} (hp : g ∘ p' = p) (hℓ : g ∘ ℓ' = ℓ) : g ∘ p'.conjLoop ℓ' = p.conjLoop ℓ := by
  rw [conjLoop_apply, conjLoop_apply]
  exact comp_trans_eq_trans_iff.2
    ⟨funext fun t => congrFun hp (σ t), comp_trans_eq_trans_iff.2 ⟨hℓ, hp⟩⟩

private theorem comp_conjLoopContraction_eq {a b : Y} {p' : Path a b} {p : Path x y}
    (hp : g ∘ p' = p) (s : I) : g ∘ p'.conjLoopContraction s = p.conjLoopContraction s := by
  rw [conjLoopContraction_apply, conjLoopContraction_apply]
  have h : g ∘ (p'.subpath s 1).cast rfl p'.target.symm = (p.subpath s 1).cast rfl p.target.symm :=
    funext fun u => congrFun hp _
  exact comp_trans_eq_trans_iff.2 ⟨funext fun t => congrFun h (σ t),
    comp_trans_eq_trans_iff.2 ⟨funext fun _ => congrFun hp s, h⟩⟩

/-- The first half of the segment `[0, 1]` of `ℝ`. -/
private def halfPathL : Path (0 : ℝ) (1 / 2) where
  toFun t := (t : ℝ) / 2
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The second half of the segment `[0, 1]` of `ℝ`. -/
private def halfPathR : Path (1 / 2 : ℝ) 1 where
  toFun t := (1 + t) / 2
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by norm_num

private theorem halfPathL_apply (t : I) : halfPathL t = (t : ℝ) / 2 := rfl

private theorem halfPathR_apply (t : I) : halfPathR t = (1 + t : ℝ) / 2 := rfl

private theorem extend_trans_comp_halfPathL (p : Path x y) (q : Path y z) :
    (p.trans q).extend ∘ halfPathL = p :=
  funext fun t => by rw [Function.comp_apply, halfPathL_apply, extend_trans_div_two]

private theorem extend_trans_comp_halfPathR (p : Path x y) (q : Path y z) :
    (p.trans q).extend ∘ halfPathR = q :=
  funext fun t => by rw [Function.comp_apply, halfPathR_apply, extend_trans_one_add_div_two]

/-- The comparison of the contractions for paths `p`, `q` that run along the two halves of the
segment `[0, 1]` under a map `f : ℝ → X`. -/
private theorem mk_conjLoopTransPath_comp_map_conjLoopContraction_aux (f : C(ℝ, X))
    (p : Path x y) (q : Path y z) (hp : f ∘ halfPathL = p) (hq : f ∘ halfPathR = q) :
    FundamentalGroupoid.fromPath (Homotopic.Quotient.mk (conjLoopTransPath p q (refl x))) ≫
        (FundamentalGroupoid.map q.conjLoop).map
          (Homotopic.Quotient.mk p.conjLoopContraction) ≫
          Homotopic.Quotient.mk q.conjLoopContraction =
      Homotopic.Quotient.mk (p.trans q).conjLoopContraction := by
  obtain rfl : x = f 0 := by simpa using (congrFun hp 0).symm
  obtain rfl : y = f (1 / 2) := by simpa using (congrFun hp 1).symm
  obtain rfl : z = f 1 := by simpa using (congrFun hq 1).symm
  have : ContractibleSpace (Ω ℝ (1 : ℝ)) :=
    (GenLoop.homeomorphOfUnique (Fin 1)).symm.contractibleSpace
  have hpq : f ∘ halfPathL.trans halfPathR = p.trans q := comp_trans_eq_trans_iff.2 ⟨hp, hq⟩
  have hr : ∀ a : ℝ, f ∘ refl a = refl (f a) := fun _ => rfl
  set L := f.loopMap (rfl : f 1 = f 1)
  have hL : ∀ ℓ' : Ω ℝ (1 : ℝ), ⇑(L ℓ') = f ∘ ℓ' :=
    fun ℓ' => funext (ContinuousMap.loopMap_apply _ _ ℓ')
  -- each of the four paths of loops is the image of the same path for the halves of `[0, 1]`
  have hpath : ∀ {ℓ₀ ℓ₁ : Ω X (f 1)} {ℓ₀' ℓ₁' : Ω ℝ (1 : ℝ)} (γ' : Path ℓ₀' ℓ₁')
      (γ : Path ℓ₀ ℓ₁), (∀ s, f ∘ γ' s = γ s) →
      FundamentalGroupoid.fromPath (Homotopic.Quotient.mk γ) ≍ L.pathClass ℓ₀' ℓ₁' :=
    fun γ' γ h => L.fromPath_heq_pathClass γ' γ fun s => (Path.ext ((hL _).trans (h s))).symm
  have h₁ := hpath (conjLoopTransPath halfPathL halfPathR (refl 0))
    (conjLoopTransPath p q (refl (f 0))) fun s => funext fun t => by
      have hmem : ((σ s : ℝ) * t + s * conjTransReparam t) ∈ Set.Icc (0 : ℝ) 1 := by
        rw [unitInterval.coe_symm_eq]
        constructor <;> nlinarith [unitInterval.nonneg s, unitInterval.le_one s,
          unitInterval.nonneg t, unitInterval.le_one t, unitInterval.nonneg (conjTransReparam t),
          unitInterval.le_one (conjTransReparam t)]
      rw [Function.comp_apply, conjLoopTransPath_apply, conjLoopTransPath_apply,
        extend_apply _ hmem, extend_apply _ hmem]
      exact congrFun (comp_conjLoop_eq hpq (hr 0)) _
  have h₂ := hpath (halfPathL.conjLoopContraction.map halfPathR.conjLoop.continuous)
    (p.conjLoopContraction.map q.conjLoop.continuous) fun s =>
      comp_conjLoop_eq hq (comp_conjLoopContraction_eq hp s)
  have h₃ := hpath halfPathR.conjLoopContraction q.conjLoopContraction
    (comp_conjLoopContraction_eq hq)
  have h₄ := hpath (halfPathL.trans halfPathR).conjLoopContraction
    (p.trans q).conjLoopContraction (comp_conjLoopContraction_eq hpq)
  have hobj : ∀ {ℓ : Ω X (f 1)} {ℓ' : Ω ℝ (1 : ℝ)}, f ∘ ℓ' = ℓ →
      FundamentalGroupoid.mk ℓ = FundamentalGroupoid.mk (L ℓ') :=
    fun h => congrArg _ (Path.ext (h.symm.trans (hL _).symm))
  have e : (FundamentalGroupoid.map q.conjLoop).map
      (Homotopic.Quotient.mk p.conjLoopContraction) = FundamentalGroupoid.fromPath
        (Homotopic.Quotient.mk (p.conjLoopContraction.map q.conjLoop.continuous)) :=
    (Homotopic.Quotient.mk_map _ _).symm
  rw [e]
  refine eq_of_heq ((L.comp_heq_pathClass ?_ ?_ ?_ h₁
    (L.comp_heq_pathClass ?_ ?_ ?_ h₂ h₃)).trans h₄.symm)
  exacts [hobj (comp_conjLoop_eq hpq (hr 0)),
    hobj (comp_conjLoop_eq hq (comp_conjLoop_eq hp (hr 0))), hobj (hr 1),
    hobj (comp_conjLoop_eq hq (comp_conjLoop_eq hp (hr 0))), hobj (comp_conjLoop_eq hq (hr _)),
    hobj (hr 1)]

end Universal

/-- **Conjugation by a concatenated path and the contractions**: in the fundamental groupoid of
`Ω X z`, the comparison `Path.conjLoopTransPath p q` at the constant loop, followed by the image
under conjugation by `q` of the contraction `Path.conjLoopContraction p` and by the contraction
`Path.conjLoopContraction q`, is the contraction `Path.conjLoopContraction (p.trans q)`. -/
@[reassoc]
theorem mk_conjLoopTransPath_comp_map_conjLoopContraction (p : Path x y) (q : Path y z) :
    FundamentalGroupoid.fromPath (Homotopic.Quotient.mk (conjLoopTransPath p q (refl x))) ≫
        (FundamentalGroupoid.map q.conjLoop).map
          (Homotopic.Quotient.mk p.conjLoopContraction) ≫
          Homotopic.Quotient.mk q.conjLoopContraction =
      Homotopic.Quotient.mk (p.trans q).conjLoopContraction :=
  mk_conjLoopTransPath_comp_map_conjLoopContraction_aux (p.trans q).extend p q
    (extend_trans_comp_halfPathL p q) (extend_trans_comp_halfPathR p q)

end Path

namespace ContinuousMap.HomotopyWith

variable {X : Type*} [TopologicalSpace X] {x y z : X} {γ₀ : Ω X x} {γ₁ : Ω X y}
  (F : HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g => g 0 = g 1)

/-- The **based homotopy class of a free homotopy of loops followed by a path**: for a free
homotopy of loops `F` from `γ₀` to `γ₁` and a path `p` from the base point of `γ₁` to `z`, the
morphism, in the fundamental groupoid of `Ω X z`, from `p.conjLoop γ₁` to the conjugate of `γ₀`
along the concatenated path `F.basepointPath.trans p`. It is the reverse of `F.conjLoopHom`
conjugated by `p`, followed by the reverse of the reparametrization
`Path.conjLoopTransPath F.basepointPath p γ₀`. -/
def conjLoopTransHom (p : Path y z) :
    (⟨p.conjLoop γ₁⟩ : FundamentalGroupoid (Ω X z)) ⟶ ⟨(F.basepointPath.trans p).conjLoop γ₀⟩ :=
  ((inv F.conjLoopHom).map p.conjLoop :
      (⟨p.conjLoop γ₁⟩ : FundamentalGroupoid (Ω X z)) ⟶
        ⟨p.conjLoop (F.basepointPath.conjLoop γ₀)⟩) ≫
    Groupoid.inv (FundamentalGroupoid.fromPath
      (Path.Homotopic.Quotient.mk (Path.conjLoopTransPath F.basepointPath p γ₀)))

theorem conjLoopTransHom_def (p : Path y z) :
    F.conjLoopTransHom p =
      ((inv F.conjLoopHom).map p.conjLoop :
          (⟨p.conjLoop γ₁⟩ : FundamentalGroupoid (Ω X z)) ⟶
            ⟨p.conjLoop (F.basepointPath.conjLoop γ₀)⟩) ≫
        Groupoid.inv (FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (Path.conjLoopTransPath F.basepointPath p γ₀))) :=
  (rfl)

end ContinuousMap.HomotopyWith
