/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Loop
public import TauCeti.Topology.PathSpace.Moore
public import TauCeti.Topology.UnitInterval.NNReal
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Moore paths and paths on the unit interval

Moore paths compare with the fixed-interval model `C(I, X)` of paths parametrized by the unit
interval `I = [0, 1]`.  A path `f : C(I, X)` becomes the Moore path `MoorePath.ofUnitPath f` of
length one, stopped at time one; a Moore path `γ` of length `L` becomes the path
`MoorePath.toUnitPath γ : s ↦ γ (L s)` on the unit interval.  Going from `C(I, X)` to the Moore
paths and back is the identity (`toUnitPath_ofUnitPath`); going from the Moore paths to `C(I, X)`
and back changes the length to one and reparametrizes, and the result is homotopic to the original
path through Moore paths with the same end points (`MoorePath.unitHomotopy`).  So the two path
spaces are homotopy equivalent over `X × X` (`MoorePath.homotopyEquivUnitPath`), and the based
version follows: the Moore loops `MooreLoopSpace X x` are homotopy equivalent to Mathlib's loops
`Path x x` (`MooreLoopSpace.homotopyEquivPath`). Away from length zero there is no need to pass
through length one: the Moore loops of positive length are homeomorphic to `(0, ∞) × Path x x`
(`MooreLoopSpace.posLengthHomeomorph`). The Moore loop of length zero is the unit alone, while
there are as many loops of each positive length as there are fixed-interval loops.

The homotopy is assembled from three pieces, each one a homotopy through maps that preserve the
two end points, so that their composite is one as well (`MoorePath.PreservesEndpoints`,
`ContinuousMap.HomotopyWith`):
* appending a constant path of length `s ∈ [0, 1]` at the target, which only changes the length;
* rescaling (`MoorePath.rescale`) the path of length `L + 1` down to length one, which divides by
  lengths at least one;
* the image of the first homotopy under `ofUnitPath ∘ toUnitPath`.

The detour through length `L + 1` avoids dividing by a length that could be zero.

## Main definitions

* `TauCeti.MoorePath.ofUnitPath`, `TauCeti.MoorePath.toUnitPath`: the comparison maps between
  `C(I, X)` and `MoorePath X`.
* `Path.toMoorePath`, `TauCeti.MoorePath.toPath`, `Path.toMooreLoop`,
  `TauCeti.MooreLoopSpace.toPath`: the based comparison maps.
* `TauCeti.MoorePath.PreservesEndpoints`: the predicate that a map of Moore paths preserves
  the source and the target.
* `TauCeti.MoorePath.toLengthOne`, `TauCeti.MooreLoopSpace.toLengthOne`: normalization to length
  one, as `ofUnitPath ∘ toUnitPath`.
* `TauCeti.MoorePath.unitHomotopy`: the homotopy from `ofUnitPath ∘ toUnitPath` to the identity
  through end-point preserving maps.
* `TauCeti.MooreLoopSpace.unitHomotopy`: its restriction to the Moore loops at `x`.
* `TauCeti.MoorePath.homotopyEquivUnitPath`: the homotopy equivalence `MoorePath X ≃ₕ C(I, X)`.
* `TauCeti.MooreLoopSpace.homotopyEquivPath`: the homotopy equivalence
  `MooreLoopSpace X x ≃ₕ Path x x` with Mathlib's loop space.
* `TauCeti.MooreLoopSpace.posLengthHomeomorph`: the Moore loops of positive length are homeomorphic
  to `(0, ∞) × Path x x`, by the length and `toPath`.
* `TauCeti.MooreLoopSpace.lengthLevelHomeomorph`: for `L > 0`, the Moore loops of length `L` are
  homeomorphic to `Path x x`, the restriction of `posLengthHomeomorph` to the length `L`.
* `TauCeti.MooreLoopSpace.posLengthMap`: the Moore loop map of a continuous map, restricted to the
  Moore loops of positive length.

## Main results

* `TauCeti.MoorePath.toUnitPath_ofUnitPath`, `Path.toPath_toMoorePath`, `Path.toPath_toMooreLoop`:
  one composite is the identity on the nose.
* `TauCeti.MoorePath.ofUnitPath_toUnitPath`: going to the unit interval and back is
  `MoorePath.rescale γ 1`, the reparametrization to length one.
* `TauCeti.MoorePath.unitHomotopy_source`, `TauCeti.MoorePath.unitHomotopy_target`: the homotopy
  for the other composite preserves the end points.
* `TauCeti.MooreLoopSpace.homotopyEquivPath_comp_map`: normalization to the unit interval
  intertwines the Moore loop map `MooreLoopSpace.map` with `ContinuousMap.loopMap`.
* `TauCeti.MooreLoopSpace.posLengthHomeomorph_posLengthMap`: `posLengthHomeomorph` is natural:
  it intertwines `posLengthMap f hf` with the identity of `(0, ∞)` times the loop map of `f`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4 (Moore paths and loops).
* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter III.
-/

public noncomputable section

open scoped NNReal ContinuousMap
open Set unitInterval

namespace TauCeti

namespace MoorePath

variable {X : Type*} [TopologicalSpace X]

/-! ### The comparison maps -/

/-- A path on the unit interval, as a Moore path of length one, stopped at time one. -/
def ofUnitPath (f : C(I, X)) : MoorePath X where
  toFun t := f (projIcc 0 1 zero_le_one t)
  continuous_toFun := f.continuous.comp (continuous_projIcc.comp NNReal.continuous_coe)
  length := 1
  apply_of_length_le' t ht := by
    rw [projIcc_of_right_le zero_le_one (by exact_mod_cast ht), NNReal.coe_one, projIcc_right]

/-- The value of `ofUnitPath f` at time `t` is `f` at the projection of `t` to `I`. -/
@[simp]
theorem ofUnitPath_apply (f : C(I, X)) (t : ℝ≥0) :
    ofUnitPath f t = f (projIcc 0 1 zero_le_one t) :=
  (rfl)

/-- The Moore path `ofUnitPath f` has length one. -/
@[simp]
theorem length_ofUnitPath (f : C(I, X)) : (ofUnitPath f).length = 1 :=
  (rfl)

/-- The source of `ofUnitPath f` is `f 0`. -/
@[simp]
theorem source_ofUnitPath (f : C(I, X)) : (ofUnitPath f).source = f 0 := by
  rw [source_def, ofUnitPath_apply, NNReal.coe_zero, projIcc_left]
  rfl

/-- The target of `ofUnitPath f` is `f 1`. -/
@[simp]
theorem target_ofUnitPath (f : C(I, X)) : (ofUnitPath f).target = f 1 := by
  rw [target_def, ofUnitPath_apply, length_ofUnitPath, NNReal.coe_one, projIcc_right]
  rfl

/-- `ofUnitPath` is continuous. -/
@[fun_prop]
theorem continuous_ofUnitPath : Continuous (ofUnitPath : C(I, X) → MoorePath X) :=
  continuous_iff.2 ⟨continuous_const, ContinuousEval.continuous_eval.comp
    (continuous_fst.prodMk ((continuous_projIcc (h := zero_le_one)).comp
      (NNReal.continuous_coe.comp continuous_snd)))⟩

/-- A Moore path of length `L`, reparametrized to the unit interval: `s ↦ γ (L s)`. -/
def toUnitPath (γ : MoorePath X) : C(I, X) where
  toFun s := γ (γ.length * toNNReal s)
  continuous_toFun := γ.continuous.comp (continuous_const.mul toNNReal_continuous)

/-- The value of `toUnitPath γ` at `s` is `γ (γ.length * s)`. -/
@[simp]
theorem toUnitPath_apply (γ : MoorePath X) (s : I) : γ.toUnitPath s = γ (γ.length * toNNReal s) :=
  (rfl)

/-- `toUnitPath γ` starts at the source of `γ`. -/
theorem toUnitPath_zero (γ : MoorePath X) : γ.toUnitPath 0 = γ.source := by
  rw [toUnitPath_apply, toNNReal_zero, mul_zero, source_def]

/-- `toUnitPath γ` ends at the target of `γ`. -/
theorem toUnitPath_one (γ : MoorePath X) : γ.toUnitPath 1 = γ.target := by
  rw [toUnitPath_apply, toNNReal_one, mul_one, target_def]

/-- `toUnitPath` is continuous. -/
@[fun_prop]
theorem continuous_toUnitPath : Continuous (toUnitPath : MoorePath X → C(I, X)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ <| continuous_eval.comp <| continuous_fst.prodMk
    ((continuous_length.comp continuous_fst).mul (toNNReal_continuous.comp continuous_snd))

/-- A path on the unit interval, sent to the Moore paths and back, is unchanged. -/
@[simp]
theorem toUnitPath_ofUnitPath (f : C(I, X)) : (ofUnitPath f).toUnitPath = f := by
  ext s
  rw [toUnitPath_apply, ofUnitPath_apply, length_ofUnitPath, one_mul]
  exact congr_arg f (projIcc_val zero_le_one s)

/-- The image of `ofUnitPath f` under a continuous map is `ofUnitPath` of the image of `f`. -/
@[simp]
theorem map_ofUnitPath {Y : Type*} [TopologicalSpace Y] (F : C(X, Y)) (f : C(I, X)) :
    (ofUnitPath f).map F = ofUnitPath (F.comp f) :=
  ext (by rw [length_map, length_ofUnitPath, length_ofUnitPath]) fun t ↦ by
    rw [map_apply, ofUnitPath_apply, ofUnitPath_apply, ContinuousMap.comp_apply]

/-- Reparametrizing the image of a Moore path to the unit interval is taking the image of its
reparametrization. -/
@[simp]
theorem toUnitPath_map {Y : Type*} [TopologicalSpace Y] (F : C(X, Y)) (γ : MoorePath X) :
    (γ.map F).toUnitPath = F.comp γ.toUnitPath :=
  ContinuousMap.ext fun s ↦ by
    rw [toUnitPath_apply, map_apply, length_map, ContinuousMap.comp_apply, toUnitPath_apply]

/-- The constant Moore path of length zero becomes the constant path. -/
@[simp]
theorem toUnitPath_refl (x : X) : (refl x).toUnitPath = .const I x :=
  ContinuousMap.ext fun _ ↦ by rw [toUnitPath_apply, refl_apply, ContinuousMap.const_apply]

/-- A constant Moore path of any length becomes the constant path. -/
@[simp]
theorem toUnitPath_constOfLength (x : X) (L : ℝ≥0) :
    (constOfLength x L).toUnitPath = .const I x :=
  ContinuousMap.ext fun _ ↦ by rw [toUnitPath_apply, constOfLength_apply, ContinuousMap.const_apply]

/-- The constant path becomes the constant Moore path of length one. -/
@[simp]
theorem ofUnitPath_const (x : X) : ofUnitPath (.const I x) = constOfLength x 1 :=
  ext (by rw [length_ofUnitPath, length_constOfLength]) fun _ ↦ by
    rw [ofUnitPath_apply, ContinuousMap.const_apply, constOfLength_apply]

/-- A Moore path sent to the unit interval and back: the path `t ↦ γ (L · min t 1)` of length
one. -/
theorem ofUnitPath_toUnitPath_apply (γ : MoorePath X) (t : ℝ≥0) :
    ofUnitPath γ.toUnitPath t = γ (γ.length * min t 1) := by
  rw [ofUnitPath_apply, toUnitPath_apply, toNNReal_projIcc, Real.toNNReal_coe]

/-- Reparametrizing a Moore path to a nonzero length does not change its path on the unit
interval. -/
@[simp]
theorem toUnitPath_rescale (γ : MoorePath X) {ℓ : ℝ≥0} (hℓ : ℓ ≠ 0) :
    (γ.rescale ℓ).toUnitPath = γ.toUnitPath :=
  ContinuousMap.ext fun s ↦ by
    simp only [toUnitPath_apply, rescale_apply, length_rescale]
    congr 1
    field_simp

/-- Sending a Moore path to the unit interval and back reparametrizes it to length one. -/
theorem ofUnitPath_toUnitPath (γ : MoorePath X) : ofUnitPath γ.toUnitPath = γ.rescale 1 := by
  refine ext (by rw [length_ofUnitPath, length_rescale]) fun t ↦ ?_
  rw [ofUnitPath_toUnitPath_apply, rescale_apply, div_one]
  rcases le_total t 1 with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht, mul_one, γ.apply_of_length_le le_rfl,
      γ.apply_of_length_le (le_mul_of_one_le_right zero_le ht)]

/-- Every Moore path is its reparametrization to the unit interval, run in its own length. -/
@[simp]
theorem ofUnitPath_toUnitPath_rescale_length (γ : MoorePath X) :
    (ofUnitPath γ.toUnitPath).rescale γ.length = γ := by
  rw [ofUnitPath_toUnitPath, rescale_rescale _ one_ne_zero, rescale_length]

/-! ### The homotopy from `ofUnitPath ∘ toUnitPath` to the identity -/

/-- A self-map of the Moore paths preserves the end points.  The homotopies below are through such
maps, so they are homotopies over `X × X`. -/
def PreservesEndpoints (f : C(MoorePath X, MoorePath X)) : Prop :=
  ∀ γ, (f γ).source = γ.source ∧ (f γ).target = γ.target

/-- A self-map of the Moore paths preserves the end points if and only if it fixes the source and
the target of every Moore path. -/
theorem preservesEndpoints_iff {f : C(MoorePath X, MoorePath X)} :
    PreservesEndpoints f ↔ ∀ γ, (f γ).source = γ.source ∧ (f γ).target = γ.target :=
  Iff.rfl

/-- Appending the constant path of length one at the target, as a continuous self-map of the
Moore paths. -/
private def appendOne : C(MoorePath X, MoorePath X) :=
  ⟨fun γ ↦ γ.trans (constOfLength γ.target 1) (source_constOfLength _ _).symm,
    continuous_id.moorePath_trans (continuous_target.moorePath_constOfLength continuous_const)
      fun _ ↦ (source_constOfLength _ _).symm⟩

private theorem appendOne_apply (γ : MoorePath X) :
    appendOne γ = γ.trans (constOfLength γ.target 1) (source_constOfLength _ _).symm :=
  (rfl)

/-- The composite `ofUnitPath ∘ toUnitPath`, bundled: a Moore path, reparametrized to length one
(`ofUnitPath_toUnitPath_apply`). -/
def toLengthOne : C(MoorePath X, MoorePath X) :=
  (⟨ofUnitPath, continuous_ofUnitPath⟩ : C(C(I, X), MoorePath X)).comp
    ⟨toUnitPath, continuous_toUnitPath⟩

/-- `toLengthOne γ` is the Moore path `ofUnitPath γ.toUnitPath`. -/
@[simp]
theorem toLengthOne_apply (γ : MoorePath X) : toLengthOne γ = ofUnitPath γ.toUnitPath :=
  (rfl)

/-- Normalizing `γ` to length one is the reparametrization `γ.rescale 1`. -/
theorem toLengthOne_eq_rescale_one (γ : MoorePath X) : toLengthOne γ = γ.rescale 1 :=
  ofUnitPath_toUnitPath γ

/-- Appending constant paths of growing length at the target: a homotopy from the identity to
`appendOne` through maps preserving the end points. -/
private def appendHomotopy :
    ContinuousMap.HomotopyWith (ContinuousMap.id (MoorePath X)) appendOne PreservesEndpoints where
  toFun p := p.2.trans (constOfLength p.2.target (toNNReal p.1)) (source_constOfLength _ _).symm
  continuous_toFun := continuous_snd.moorePath_trans
    ((continuous_target.comp continuous_snd).moorePath_constOfLength
      (toNNReal_continuous.comp continuous_fst)) fun _ ↦ (source_constOfLength _ _).symm
  map_zero_left γ := by simp
  map_one_left γ := by simp [appendOne_apply]
  prop' _ _ := ⟨source_trans _ _ _, (target_trans _ _ _).trans (target_constOfLength _ _)⟩

/-- The length `L + 1 - s L` of the rescaled path is at least one. -/
private theorem one_le_rescaleLength (s : I) (L : ℝ≥0) : 1 ≤ L + 1 - toNNReal s * L :=
  le_tsub_of_add_le_left (add_le_add_left (mul_le_of_le_one_left (zero_le : (0 : ℝ≥0) ≤ L)
    (toNNReal_le_one s)) 1)

/-- Rescaling `appendOne γ`, of length `L + 1`, to the length `L + 1 - s L`, which runs from
`L + 1` down to `1` as `s` goes from `0` to `1` and stays at least `1`: a homotopy from `appendOne`
to `toLengthOne ∘ appendOne` through maps preserving the end points. -/
private def rescaleHomotopy :
    ContinuousMap.HomotopyWith appendOne ((toLengthOne (X := X)).comp appendOne)
      PreservesEndpoints where
  toFun p := (appendOne p.2).rescale (p.2.length + 1 - toNNReal p.1 * p.2.length)
  continuous_toFun := by
    have hL : Continuous fun p : I × MoorePath X ↦ p.2.length :=
      continuous_length.comp continuous_snd
    exact (appendOne.continuous.comp continuous_snd).moorePath_rescale
      ((hL.add continuous_const).sub ((toNNReal_continuous.comp continuous_fst).mul hL))
      fun p ↦ (zero_lt_one.trans_le (one_le_rescaleLength _ _)).ne'
  map_zero_left γ := by
    rw [toNNReal_zero, zero_mul, tsub_zero, ← length_constOfLength γ.target 1,
      ← length_trans γ _ (source_constOfLength _ _).symm, ← appendOne_apply, rescale_length]
  map_one_left γ := by
    rw [toNNReal_one, one_mul, add_tsub_cancel_left, ContinuousMap.comp_apply,
      toLengthOne_eq_rescale_one]
  prop' s γ := by
    have hℓ : γ.length + 1 - toNNReal s * γ.length ≠ 0 :=
      (zero_lt_one.trans_le (one_le_rescaleLength _ _)).ne'
    refine ⟨?_, ?_⟩
    · rw [ContinuousMap.coe_mk, source_rescale, appendOne_apply, source_trans]
    · rw [ContinuousMap.coe_mk, target_rescale _ hℓ, appendOne_apply, target_trans,
      target_constOfLength]

/-- The image of `appendHomotopy` under `toLengthOne`: a homotopy from `toLengthOne` to
`toLengthOne ∘ appendOne` through maps preserving the end points. -/
private def roundAppendHomotopy :
    ContinuousMap.HomotopyWith toLengthOne ((toLengthOne (X := X)).comp appendOne)
      PreservesEndpoints where
  toFun p := toLengthOne (appendHomotopy p)
  continuous_toFun := (toLengthOne (X := X)).continuous.comp (appendHomotopy (X := X)).continuous
  map_zero_left γ := by rw [appendHomotopy.apply_zero, ContinuousMap.id_apply]
  map_one_left γ := by rw [appendHomotopy.apply_one, ContinuousMap.comp_apply]
  prop' s γ := by
    have h := appendHomotopy.prop s γ
    refine ⟨?_, ?_⟩
    · rw [ContinuousMap.coe_mk, toLengthOne_apply, source_ofUnitPath, toUnitPath_zero]
      exact h.1
    · rw [ContinuousMap.coe_mk, toLengthOne_apply, target_ofUnitPath, toUnitPath_one]
      exact h.2

/-- **The homotopy from `ofUnitPath ∘ toUnitPath` to the identity** of the Moore paths, through
maps preserving the end points: a Moore path is homotopic, through Moore paths with the same end
points, to its reparametrization to length one. -/
def unitHomotopy :
    ContinuousMap.HomotopyWith toLengthOne (ContinuousMap.id (MoorePath X)) PreservesEndpoints :=
  (roundAppendHomotopy (X := X)).trans ((rescaleHomotopy (X := X)).symm.trans
    (appendHomotopy (X := X)).symm)

/-- At time `0`, `unitHomotopy` is the normalization `ofUnitPath γ.toUnitPath`. -/
theorem unitHomotopy_apply_zero (γ : MoorePath X) :
    unitHomotopy (0, γ) = ofUnitPath γ.toUnitPath :=
  (unitHomotopy (X := X)).apply_zero γ

/-- At time `1`, `unitHomotopy` is the identity. -/
theorem unitHomotopy_apply_one (γ : MoorePath X) : unitHomotopy (1, γ) = γ :=
  (unitHomotopy (X := X)).apply_one γ

/-- Every stage of `unitHomotopy` has the source of `γ`. -/
theorem unitHomotopy_source (s : I) (γ : MoorePath X) : (unitHomotopy (s, γ)).source = γ.source :=
  ((unitHomotopy (X := X)).prop s γ).1

/-- Every stage of `unitHomotopy` has the target of `γ`. -/
theorem unitHomotopy_target (s : I) (γ : MoorePath X) : (unitHomotopy (s, γ)).target = γ.target :=
  ((unitHomotopy (X := X)).prop s γ).2

/-- **Moore paths and paths on the unit interval are homotopy equivalent**, by `toUnitPath` and
`ofUnitPath`; the homotopy `unitHomotopy` preserves the end points, so this is a homotopy
equivalence over `X × X`. -/
def homotopyEquivUnitPath : MoorePath X ≃ₕ C(I, X) where
  toFun := ⟨toUnitPath, continuous_toUnitPath⟩
  invFun := ⟨ofUnitPath, continuous_ofUnitPath⟩
  left_inv := ⟨(unitHomotopy (X := X)).toHomotopy⟩
  right_inv := ⟨(ContinuousMap.Homotopy.refl _).cast rfl (ContinuousMap.ext toUnitPath_ofUnitPath)⟩

/-- `homotopyEquivUnitPath` is `toUnitPath`. -/
@[simp]
theorem homotopyEquivUnitPath_apply (γ : MoorePath X) : homotopyEquivUnitPath γ = γ.toUnitPath :=
  (rfl)

/-- The inverse of `homotopyEquivUnitPath` is `ofUnitPath`. -/
@[simp]
theorem homotopyEquivUnitPath_symm_apply (f : C(I, X)) :
    homotopyEquivUnitPath.symm f = ofUnitPath f :=
  (rfl)

end MoorePath

/-! ### The based comparison -/

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- A path on the unit interval from `x` to `y`, as a Moore path of length one. -/
def _root_.Path.toMoorePath (p : Path x y) : MoorePath X :=
  MoorePath.ofUnitPath p.toContinuousMap

/-- The Moore path of a path `p` is the Moore path of length one of its underlying map. -/
theorem _root_.Path.toMoorePath_eq_ofUnitPath (p : Path x y) :
    p.toMoorePath = MoorePath.ofUnitPath p.toContinuousMap :=
  (rfl)

/-- The Moore path of a path `p` is `p.extend`. -/
@[simp]
theorem _root_.Path.toMoorePath_apply (p : Path x y) (t : ℝ≥0) : p.toMoorePath t = p.extend t :=
  (rfl)

/-- The Moore path of a path `p`, at a time of the unit interval, is the value of `p`. -/
@[simp high]
theorem _root_.Path.toMoorePath_apply_toNNReal (p : Path x y) (t : I) :
    p.toMoorePath (toNNReal t) = p t := by
  simp

/-- The Moore path of a path has length one. -/
@[simp]
theorem _root_.Path.length_toMoorePath (p : Path x y) : p.toMoorePath.length = 1 :=
  (rfl)

/-- The Moore path of a path `p : Path x y` has source `x`. -/
@[simp]
theorem _root_.Path.source_toMoorePath (p : Path x y) : p.toMoorePath.source = x :=
  (MoorePath.source_ofUnitPath _).trans p.source

/-- The Moore path of a path `p : Path x y` has target `y`. -/
@[simp]
theorem _root_.Path.target_toMoorePath (p : Path x y) : p.toMoorePath.target = y :=
  (MoorePath.target_ofUnitPath _).trans p.target

/-- `Path.toMoorePath` is continuous. -/
@[fun_prop]
theorem _root_.Path.continuous_toMoorePath :
    Continuous (Path.toMoorePath : Path x y → MoorePath X) :=
  MoorePath.continuous_ofUnitPath.comp continuous_induced_dom

/-- Casting the end points of a path does not change its Moore path. -/
@[simp]
theorem _root_.Path.toMoorePath_cast (p : Path x y) {x' y' : X} (hx : x' = x) (hy : y' = y) :
    (p.cast hx hy).toMoorePath = p.toMoorePath :=
  (rfl)

/-- A path on the unit interval, sent to the Moore paths and back to the unit interval, is
unchanged. -/
@[simp]
theorem _root_.Path.toUnitPath_toMoorePath (p : Path x y) :
    p.toMoorePath.toUnitPath = p.toContinuousMap := by
  rw [Path.toMoorePath_eq_ofUnitPath, MoorePath.toUnitPath_ofUnitPath]

namespace MoorePath

/-- A Moore path, as a path on the unit interval between its end points. -/
def toPath (γ : MoorePath X) : Path γ.source γ.target where
  toContinuousMap := γ.toUnitPath
  source' := γ.toUnitPath_zero
  target' := γ.toUnitPath_one

/-- The value of `toPath γ` at `s` is `γ (γ.length * s)`. -/
@[simp]
theorem toPath_apply (γ : MoorePath X) (s : I) : γ.toPath s = γ (γ.length * toNNReal s) :=
  (rfl)

/-- A path on the unit interval, sent to the Moore paths and back, is unchanged, up to the
identification of its end points. -/
@[simp]
theorem _root_.Path.toPath_toMoorePath (p : Path x y) :
    p.toMoorePath.toPath = p.cast (Path.source_toMoorePath p) (Path.target_toMoorePath p) := by
  ext s
  rw [toPath_apply, Path.cast_coe, Path.length_toMoorePath, one_mul, Path.toMoorePath_apply]
  exact p.extend_extends' s

end MoorePath

namespace MooreLoopSpace

/-- A Moore loop at `x`, as a loop on the unit interval. -/
def toPath (γ : MooreLoopSpace X x) : Path x x :=
  γ.toMoorePath.toPath.cast γ.source_eq.symm γ.target_eq.symm

/-- The value of `toPath γ` at `s` is `γ (γ.length * s)`. -/
@[simp]
theorem toPath_apply (γ : MooreLoopSpace X x) (s : I) :
    γ.toPath s = γ.toMoorePath (γ.toMoorePath.length * toNNReal s) :=
  (rfl)

/-- `MooreLoopSpace.toPath` is continuous. -/
@[fun_prop]
theorem continuous_toPath : Continuous (toPath : MooreLoopSpace X x → Path x x) :=
  continuous_induced_rng.2 (MoorePath.continuous_toUnitPath.comp continuous_toMoorePath)

/-- Normalizing the Moore unit gives the constant fixed-interval loop. -/
@[simp]
theorem toPath_one : (1 : MooreLoopSpace X x).toPath = Path.refl x := by
  ext t
  simp [toPath_apply]

/-- Normalizing the reversal of a Moore loop gives the reversal of its normalization. -/
@[simp]
theorem toPath_symm (γ : MooreLoopSpace X x) : γ.symm.toPath = γ.toPath.symm := by
  ext s
  simp [unitInterval.toNNReal_symm, mul_tsub]

/-- A loop on the unit interval at `x`, as a Moore loop of length one. -/
def _root_.Path.toMooreLoop (p : Path x x) : MooreLoopSpace X x :=
  ⟨p.toMoorePath, Path.source_toMoorePath p, Path.target_toMoorePath p⟩

/-- The Moore path underlying the Moore loop of a loop `p` is `p.toMoorePath`. -/
@[simp]
theorem _root_.Path.toMoorePath_toMooreLoop (p : Path x x) :
    p.toMooreLoop.toMoorePath = p.toMoorePath :=
  (rfl)

/-- `Path.toMooreLoop` is continuous. -/
@[fun_prop]
theorem _root_.Path.continuous_toMooreLoop :
    Continuous (Path.toMooreLoop : Path x x → MooreLoopSpace X x) :=
  isEmbedding_toMoorePath.continuous_iff.2 Path.continuous_toMoorePath

/-- A loop on the unit interval, sent to the Moore loops and back, is unchanged. -/
@[simp]
theorem _root_.Path.toPath_toMooreLoop (p : Path x x) : p.toMooreLoop.toPath = p := by
  ext s
  rw [toPath_apply, Path.toMoorePath_toMooreLoop, Path.length_toMoorePath, one_mul,
    Path.toMoorePath_apply]
  exact p.extend_extends' s

/-- The composite `Path.toMooreLoop ∘ toPath`, bundled: a Moore loop reparametrized to length
one. -/
def toLengthOne : C(MooreLoopSpace X x, MooreLoopSpace X x) :=
  (⟨Path.toMooreLoop, Path.continuous_toMooreLoop⟩ : C(Path x x, MooreLoopSpace X x)).comp
    ⟨toPath, continuous_toPath⟩

/-- `toLengthOne γ` is the Moore loop of the loop `γ.toPath`. -/
@[simp]
theorem toLengthOne_apply (γ : MooreLoopSpace X x) : toLengthOne γ = γ.toPath.toMooreLoop :=
  (rfl)

/-- The Moore path underlying `toLengthOne γ` is `MoorePath.toLengthOne` of that of `γ`. -/
theorem toMoorePath_toLengthOne (γ : MooreLoopSpace X x) :
    (toLengthOne γ).toMoorePath = MoorePath.toLengthOne γ.toMoorePath :=
  (rfl)

/-- A Moore loop reparametrized to the unit interval, as a Moore path, is its rescaling to length
one. -/
theorem toMoorePath_toPath (γ : MooreLoopSpace X x) :
    γ.toPath.toMoorePath = γ.toMoorePath.rescale 1 :=
  MoorePath.toLengthOne_eq_rescale_one γ.toMoorePath

/-- The homotopy from `toLengthOne` to the identity of the Moore loops at `x`: the restriction of
`MoorePath.unitHomotopy`, which preserves the end points, to the loops. -/
def unitHomotopy :
    ContinuousMap.Homotopy toLengthOne (ContinuousMap.id (MooreLoopSpace X x)) where
  toFun p := ⟨MoorePath.unitHomotopy (p.1, p.2.toMoorePath),
    (MoorePath.unitHomotopy_source _ _).trans p.2.source_eq,
    (MoorePath.unitHomotopy_target _ _).trans p.2.target_eq⟩
  continuous_toFun := isEmbedding_toMoorePath.continuous_iff.2
    ((MoorePath.unitHomotopy (X := X)).continuous.comp
      (continuous_fst.prodMk (continuous_toMoorePath.comp continuous_snd)))
  map_zero_left _ := ext (MoorePath.unitHomotopy_apply_zero _)
  map_one_left _ := ext (MoorePath.unitHomotopy_apply_one _)

/-- The Moore path underlying a stage of `MooreLoopSpace.unitHomotopy` is the corresponding stage of
  `MoorePath.unitHomotopy`. -/
@[simp]
theorem toMoorePath_unitHomotopy (s : I) (γ : MooreLoopSpace X x) :
    (unitHomotopy (s, γ)).toMoorePath = MoorePath.unitHomotopy (s, γ.toMoorePath) :=
  (rfl)

/-- At time `0`, `MooreLoopSpace.unitHomotopy` is the normalization `γ.toPath.toMooreLoop`. -/
theorem unitHomotopy_apply_zero (γ : MooreLoopSpace X x) :
    unitHomotopy (0, γ) = γ.toPath.toMooreLoop :=
  (unitHomotopy (X := X) (x := x)).apply_zero γ

/-- At time `1`, `MooreLoopSpace.unitHomotopy` is the identity. -/
theorem unitHomotopy_apply_one (γ : MooreLoopSpace X x) : unitHomotopy (1, γ) = γ :=
  (unitHomotopy (X := X) (x := x)).apply_one γ

/-- **The Moore loop space is homotopy equivalent to Mathlib's loop space** `Path x x` of loops
parametrized by the unit interval, by `toPath` and `Path.toMooreLoop`. -/
def homotopyEquivPath (x : X) : MooreLoopSpace X x ≃ₕ Path x x where
  toFun := ⟨toPath, continuous_toPath⟩
  invFun := ⟨Path.toMooreLoop, Path.continuous_toMooreLoop⟩
  left_inv := ⟨unitHomotopy⟩
  right_inv :=
    ⟨(ContinuousMap.Homotopy.refl _).cast rfl (ContinuousMap.ext Path.toPath_toMooreLoop)⟩

/-- `homotopyEquivPath` is `toPath`. -/
@[simp]
theorem homotopyEquivPath_apply (γ : MooreLoopSpace X x) : homotopyEquivPath x γ = γ.toPath :=
  (rfl)

/-- The inverse of `homotopyEquivPath` is `Path.toMooreLoop`. -/
@[simp]
theorem homotopyEquivPath_symm_apply (p : Path x x) :
    (homotopyEquivPath x).symm p = p.toMooreLoop :=
  (rfl)

/-- Normalizing Moore loops to the unit interval intertwines the Moore loop map with the
fixed-interval loop map. -/
theorem homotopyEquivPath_comp_map {Y : Type*} [TopologicalSpace Y] {y : Y} (f : C(X, Y))
    (hf : f x = y) :
    (homotopyEquivPath y).toFun.comp (map f hf).toContinuousMap =
      (f.loopMap hf).comp (homotopyEquivPath x).toFun :=
  ContinuousMap.ext fun γ ↦ Path.ext (funext fun s ↦ by
    simp [homotopyEquivPath_apply, toPath_apply])

/-! ### Moore loops of positive length -/

variable (x) in
/-- **Moore loops of positive length are pairs of a positive length and a loop on the unit
interval**: a Moore loop is sent to its length and to its reparametrization to the unit interval,
and a pair `(L, c)` to the loop `c` run in time `L`. In particular, over positive lengths, the
length of Moore loops is a product projection, with fibre the loop space `Path x x`. -/
def posLengthHomeomorph :
    (length ⁻¹' Set.Ioi 0 : Set (MooreLoopSpace X x)) ≃ₜ Set.Ioi (0 : ℝ≥0) × Path x x where
  toFun γ := (⟨γ.val.length, γ.property⟩, γ.val.toPath)
  invFun q := ⟨⟨q.2.toMoorePath.rescale q.1, by simp, by
    rw [MoorePath.target_rescale _ (ne_of_gt q.1.property), Path.target_toMoorePath]⟩, by
    simpa only [Set.mem_preimage, ← length_toMoorePath, MoorePath.length_rescale] using
        q.1.property⟩
  left_inv γ := Subtype.ext <| ext <| by
    simp only
    rw [toMoorePath_toPath, MoorePath.rescale_rescale _ one_ne_zero, ← length_toMoorePath,
      MoorePath.rescale_length]
  right_inv q := by
    refine Prod.ext (Subtype.ext ?_) (Path.ext (funext fun s ↦ ?_))
    · simp only [← length_toMoorePath, MoorePath.length_rescale]
    simp only [toPath_apply, MoorePath.length_rescale, MoorePath.rescale_apply,
      Path.length_toMoorePath, one_mul, Path.toMoorePath_apply]
    rw [mul_div_cancel_left₀ (toNNReal s) (ne_of_gt q.1.property : (q.1 : ℝ≥0) ≠ 0)]
    exact q.2.extend_extends' s
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (isEmbedding_toMoorePath.continuous_iff.2 ?_) _
    exact (Path.continuous_toMoorePath.comp continuous_snd).moorePath_rescale
      (continuous_subtypeVal.comp continuous_fst) fun q ↦ ne_of_gt q.1.property

/-- The first component of `posLengthHomeomorph` is the length. -/
@[simp]
theorem posLengthHomeomorph_apply_fst (γ : (length ⁻¹' Set.Ioi 0 : Set (MooreLoopSpace X x))) :
    ((posLengthHomeomorph x γ).1 : ℝ≥0) = γ.val.length :=
  (rfl)

/-- The second component of `posLengthHomeomorph` is the path `toPath`. -/
@[simp]
theorem posLengthHomeomorph_apply_snd (γ : (length ⁻¹' Set.Ioi 0 : Set (MooreLoopSpace X x))) :
    (posLengthHomeomorph x γ).2 = γ.val.toPath :=
  (rfl)

/-- The Moore path of the inverse of `posLengthHomeomorph` at `(L, p)` is `p.toMoorePath` rescaled
  to length `L`. -/
@[simp]
theorem toMoorePath_posLengthHomeomorph_symm_apply (q : Set.Ioi (0 : ℝ≥0) × Path x x) :
    ((posLengthHomeomorph x).symm q).val.toMoorePath = q.2.toMoorePath.rescale q.1 :=
  (rfl)

/-- The inverse of `posLengthHomeomorph` at `(L, p)` has length `L`. -/
@[simp]
theorem length_posLengthHomeomorph_symm_apply (q : Set.Ioi (0 : ℝ≥0) × Path x x) :
    ((posLengthHomeomorph x).symm q).val.length = q.1 :=
  congrArg (fun q ↦ (q.1 : ℝ≥0)) ((posLengthHomeomorph x).apply_symm_apply q)

/-- The inverse of `posLengthHomeomorph` at `(L, p)` has underlying path `p`. -/
@[simp]
theorem toPath_posLengthHomeomorph_symm_apply (q : Set.Ioi (0 : ℝ≥0) × Path x x) :
    ((posLengthHomeomorph x).symm q).val.toPath = q.2 :=
  congrArg Prod.snd ((posLengthHomeomorph x).apply_symm_apply q)

/-- A Moore loop of positive length `L` is recovered from `L` and its reparametrization to the unit
interval by the inverse of `posLengthHomeomorph`. -/
theorem coe_posLengthHomeomorph_symm_mk_toPath (γ : MooreLoopSpace X x) {L : ℝ≥0} (hL : 0 < L)
    (hγ : γ.length = L) :
    ((posLengthHomeomorph x).symm (⟨L, hL⟩, γ.toPath)).val = γ := by
  subst hγ
  exact congrArg Subtype.val ((posLengthHomeomorph x).symm_apply_apply ⟨γ, hL⟩)

variable (x) in
/-- **Moore loops of a fixed positive length are loops on the unit interval**: for `L > 0`, a Moore
loop of length `L` is sent to its reparametrization to the unit interval, and a loop on the unit
interval to the same loop run in time `L`. This is the restriction of
`TauCeti.MooreLoopSpace.posLengthHomeomorph` to the length `L`. -/
def lengthLevelHomeomorph {L : ℝ≥0} (hL : 0 < L) :
    (length ⁻¹' {L} : Set (MooreLoopSpace X x)) ≃ₜ Path x x where
  toFun γ := γ.val.toPath
  invFun c := ⟨((posLengthHomeomorph x).symm (⟨L, hL⟩, c)).val,
    length_posLengthHomeomorph_symm_apply _⟩
  left_inv γ := Subtype.ext <| coe_posLengthHomeomorph_symm_mk_toPath γ.val hL γ.property
  right_inv _ := toPath_posLengthHomeomorph_symm_apply _
  continuous_toFun := continuous_toPath.comp continuous_subtypeVal
  continuous_invFun := (continuous_subtypeVal.comp ((posLengthHomeomorph x).symm.continuous.comp
    (continuous_const.prodMk continuous_id))).subtype_mk _

@[simp]
theorem lengthLevelHomeomorph_apply {L : ℝ≥0} (hL : 0 < L)
    (γ : (length ⁻¹' {L} : Set (MooreLoopSpace X x))) :
    lengthLevelHomeomorph x hL γ = γ.val.toPath :=
  (rfl)

@[simp]
theorem toMoorePath_lengthLevelHomeomorph_symm_apply {L : ℝ≥0} (hL : 0 < L) (c : Path x x) :
    ((lengthLevelHomeomorph x hL).symm c).val.toMoorePath = c.toMoorePath.rescale L :=
  toMoorePath_posLengthHomeomorph_symm_apply (⟨L, hL⟩, c)

/-- The inverse of `lengthLevelHomeomorph` at `c` has underlying path `c`. -/
@[simp]
theorem toPath_lengthLevelHomeomorph_symm_apply {L : ℝ≥0} (hL : 0 < L) (c : Path x x) :
    ((lengthLevelHomeomorph x hL).symm c).val.toPath = c :=
  toPath_posLengthHomeomorph_symm_apply _

/-- Reparametrizing to the unit interval commutes with the Moore loop map of a continuous map. -/
@[simp]
theorem toPath_map {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) (γ : MooreLoopSpace X x) :
    (map f rfl γ).toPath = γ.toPath.map f.continuous :=
  Path.ext (funext fun _ ↦ by simp [toPath_apply])

/-- The Moore loop map of a continuous map preserves the Moore loops of positive length, since it
preserves lengths. -/
theorem mapsTo_map_preimage_length_Ioi {Y : Type*} [TopologicalSpace Y] {y : Y} (f : C(X, Y))
    (hf : f x = y) :
    MapsTo (map f hf) (length ⁻¹' Ioi 0) (length ⁻¹' Ioi 0) := fun γ hγ ↦ by
  simpa only [mem_preimage, length_map] using hγ

/-- **The Moore loop map on the Moore loops of positive length**: the restriction of
`MooreLoopSpace.map f hf` to the Moore loops of positive length at `x` and at `y`. -/
def posLengthMap {Y : Type*} [TopologicalSpace Y] {y : Y} (f : C(X, Y)) (hf : f x = y) :
    C((length ⁻¹' Ioi 0 : Set (MooreLoopSpace X x)),
      (length ⁻¹' Ioi 0 : Set (MooreLoopSpace Y y))) :=
  ⟨(mapsTo_map_preimage_length_Ioi f hf).restrict _ _ _,
    (map f hf).continuous.restrict (mapsTo_map_preimage_length_Ioi f hf)⟩

/-- The Moore loop underlying `posLengthMap f hf γ` is the image of `γ` under the Moore loop
map. -/
@[simp]
theorem coe_posLengthMap_apply {Y : Type*} [TopologicalSpace Y] {y : Y} (f : C(X, Y))
    (hf : f x = y) (γ : (length ⁻¹' Ioi 0 : Set (MooreLoopSpace X x))) :
    (posLengthMap f hf γ : MooreLoopSpace Y y) = map f hf γ :=
  (rfl)

/-- `posLengthMap` sends the identity to the identity. -/
@[simp]
theorem posLengthMap_id :
    posLengthMap (ContinuousMap.id X) rfl (x := x) = ContinuousMap.id _ :=
  ContinuousMap.ext fun γ ↦ Subtype.ext (DFunLike.congr_fun map_id γ.val)

/-- `posLengthMap` sends a composite to the composite. -/
theorem posLengthMap_comp {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {y : Y} {z : Z}
    (g : C(Y, Z)) (hg : g y = z) (f : C(X, Y)) (hf : f x = y) :
    posLengthMap (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) =
      (posLengthMap g hg).comp (posLengthMap f hf) :=
  ContinuousMap.ext fun γ ↦ Subtype.ext <| ext <| by simp

/-- **`posLengthHomeomorph` is natural in based maps**: under the identifications of the Moore
loops of positive length with `(0, ∞) × Path x x`, the Moore loop map of `f` is the identity on
lengths times the fixed-interval loop map `ContinuousMap.loopMap f hf`. -/
theorem posLengthHomeomorph_posLengthMap {Y : Type*} [TopologicalSpace Y] {y : Y} (f : C(X, Y))
    (hf : f x = y) (γ : (length ⁻¹' Ioi 0 : Set (MooreLoopSpace X x))) :
    posLengthHomeomorph y (posLengthMap f hf γ) =
      Prod.map id (f.loopMap hf) (posLengthHomeomorph x γ) :=
  Prod.ext (Subtype.ext (length_map f hf γ.val))
    (Path.ext (funext fun s ↦ by simp [toPath_apply]))

end MooreLoopSpace

end TauCeti
