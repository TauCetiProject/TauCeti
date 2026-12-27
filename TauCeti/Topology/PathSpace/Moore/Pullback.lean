/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Between.Equiv
public import TauCeti.Topology.PathSpace.Moore.From
public import TauCeti.Topology.Homotopy.HomotopyEquiv.Basic
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import TauCeti.Topology.PathSpace.Moore.Comparison.Basic
public import TauCeti.Topology.Homotopy.HurewiczFibration.Basic
import TauCeti.Topology.PathSpace.Moore.Replacement.Equiv

/-!
# Equivariant trivialization of a pulled-back Moore path fibration

`MoorePathPullback f b` is the pullback along `f : D → X` of the endpoint map on
Moore paths starting at `b`. A continuous family of paths `τ d` from `b` to `f d`
gives an explicit fibre homotopy equivalence with `D × Ω_b X`. The forward map
appends `τ d` to a loop; the inverse appends its reversal. Both maps and both
inverse homotopies commute strictly with left concatenation by loops at `b`.
All topologies are the raw compact-open Moore topologies, with duration retained.
As a space, `MoorePathPullback f b` is the subspace of `D × P_b X` on which `f` agrees
with the endpoint map (`homeomorphPullback`). Since the endpoint map is a Hurewicz fibration, so
is the projection of the pullback to `D`, for any map `f` (`isHurewiczFibration_proj`).

For a map on a star-convex set, `radialPaths` supplies this family by following
a chosen path to the centre and then the image of a radial segment. In particular
this applies to characteristic disks. The equivariant comparison is the local
path-fibration input for constructing a cellular free resolution over loop chains.
It is a homotopy trivialization, not a homeomorphism or a strict inverse assertion.

A map `g : D' → D` of parameter spaces induces a loop-equivariant map `paramMap g` from the
pullback along `f ∘ g` to the pullback along `f`, an open embedding when `g` is one. For a
disjoint union of disks, it includes the pullback over a single disk into the pullback over all
of them. The pullback along `f ∘ g` is also the pullback along `g` of the projection of the pullback
along `f` (`homeomorphPullbackProj`), so a lift `s` of `g` to the pullback along `f` trivializes
the latter over `g` up to homotopy, by `(d, ω) ↦ (d, ω • s d)` (`liftFiberHomotopyEquiv`).

The part of the pullback over a subset `S` of the parameter space is the pullback along the
restriction of `f` to `S` (`restrictHomeomorph`). Over a contractible parameter space the
trivialization identifies the pullback with the loop space (`loopHomotopyEquiv`). Together these
trivialize the part of the pullback over any subset carrying a family of paths
(`preimageHomotopyEquiv`, `preimageLoopHomotopyEquiv`).

The construction uses the retracing loops of `MoorePathBetween.retrace`,
with endpoints varying continuously with the parameter.

## References

* E. H. Brown, *Twisted tensor products, I*, Ann. of Math. (2) 69 (1959), 223–246.
* G. W. Whitehead, *Elements of Homotopy Theory*, Chapter III.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential
  graded coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, §7.1.
-/

public noncomputable section

open scoped NNReal
open unitInterval ContinuousMap

universe w

namespace TauCeti

/-- The pullback of the endpoint map on Moore paths starting at `b` along `f`. -/
abbrev MoorePathPullback {D X : Type*} [TopologicalSpace D] [TopologicalSpace X]
    (f : C(D, X)) (b : X) :=
  {z : D × MoorePathFrom X b // z.2.toMoorePath.target = f z.1}

namespace MoorePathPullback

variable {D X : Type*} [TopologicalSpace D] [TopologicalSpace X]
  {f : C(D, X)} {b : X}

/-- The parameter in the base of the pullback. -/
def point (x : MoorePathPullback f b) : D := x.val.1

/-- The path from `b` to the image of the parameter. -/
def path (x : MoorePathPullback f b) : MoorePath X := x.val.2.toMoorePath

/-- Projection to the based path space underlying the pullback. -/
def toMoorePathFrom : C(MoorePathPullback f b, MoorePathFrom X b) :=
  ⟨fun x ↦ x.val.2, continuous_snd.comp continuous_subtypeVal⟩

/-- The path underlying a point of the pullback is its second coordinate. -/
theorem toMoorePathFrom_apply (x : MoorePathPullback f b) : toMoorePathFrom x = x.val.2 := (rfl)

@[simp]
theorem point_mk (d : D) (γ : MoorePathFrom X b) (h : γ.toMoorePath.target = f d) :
    point (f := f) (b := b) ⟨(d, γ), h⟩ = d := (rfl)

/-- The parameter of a point of the pullback is its first coordinate. -/
theorem point_def (x : MoorePathPullback f b) : x.point = x.val.1 := (rfl)

@[simp]
theorem path_mk (d : D) (γ : MoorePathFrom X b) (h : γ.toMoorePath.target = f d) :
    path (f := f) (b := b) ⟨(d, γ), h⟩ = γ.toMoorePath := (rfl)

@[simp]
theorem source_path (x : MoorePathPullback f b) : x.path.source = b := MoorePathFrom.source x.val.2

@[simp]
theorem target_path (x : MoorePathPullback f b) : x.path.target = f x.point := x.property

@[simp]
theorem toMoorePathFrom_toMoorePath (x : MoorePathPullback f b) :
    (toMoorePathFrom x).toMoorePath = x.path := (rfl)

@[ext]
theorem ext {x y : MoorePathPullback f b} (h : x.point = y.point) (h' : x.path = y.path) :
    x = y := Subtype.ext (Prod.ext h (MoorePathFrom.ext h'))

@[fun_prop]
theorem continuous_point : Continuous (point : MoorePathPullback f b → D) :=
  continuous_fst.comp continuous_subtypeVal

@[fun_prop]
theorem continuous_path : Continuous (path : MoorePathPullback f b → MoorePath X) :=
  MoorePathFrom.continuous_toMoorePath.comp toMoorePathFrom.continuous

/-- The end point of the underlying path from `b` is the image of the parameter. -/
@[simp]
theorem endpoint_toMoorePathFrom (x : MoorePathPullback f b) :
    MoorePathFrom.endpoint X b (toMoorePathFrom x) = f x.point := by
  rw [MoorePathFrom.endpoint_apply, toMoorePathFrom_toMoorePath, target_path]

/-- Projection of the pulled-back path space to its parameter. -/
def proj (f : C(D, X)) (b : X) : C(MoorePathPullback f b, D) :=
  ⟨point, continuous_point⟩

@[simp]
theorem proj_apply (x : MoorePathPullback f b) : proj f b x = x.point := (rfl)

/-- The pullback along `f`, as the subspace of `D × P_b X` where `f` agrees with the end point map:
the two are cut out by the same equation, read in opposite directions. -/
def homeomorphPullback (f : C(D, X)) (b : X) :
    MoorePathPullback f b ≃ₜ
      {z : D × MoorePathFrom X b // f z.1 = MoorePathFrom.endpoint X b z.2} :=
  Homeomorph.subtype (Homeomorph.refl _) fun _ ↦ by
    simp [MoorePathFrom.endpoint_apply, eq_comm]

/-- `TauCeti.MoorePathPullback.homeomorphPullback` is the identity on the underlying pairs. -/
@[simp]
theorem coe_homeomorphPullback (x : MoorePathPullback f b) :
    (homeomorphPullback f b x : D × MoorePathFrom X b) = (x.point, toMoorePathFrom x) := (rfl)

/-- The inverse of `TauCeti.MoorePathPullback.homeomorphPullback` keeps the parameter. -/
@[simp]
theorem point_homeomorphPullback_symm
    (z : {z : D × MoorePathFrom X b // f z.1 = MoorePathFrom.endpoint X b z.2}) :
    ((homeomorphPullback f b).symm z).point = z.val.1 := (rfl)

/-- The inverse of `TauCeti.MoorePathPullback.homeomorphPullback` keeps the path from `b`. -/
@[simp]
theorem toMoorePathFrom_homeomorphPullback_symm
    (z : {z : D × MoorePathFrom X b // f z.1 = MoorePathFrom.endpoint X b z.2}) :
    toMoorePathFrom ((homeomorphPullback f b).symm z) = z.val.2 := (rfl)

/-- **The pullback of the based path fibration `P_b X → X` along any map `f : D → X` is a Hurewicz
fibration** over `D`, for test spaces in every universe. -/
theorem isHurewiczFibration_proj (f : C(D, X)) (b : X) : IsHurewiczFibration.{w} (proj f b) := by
  convert ((MoorePathFrom.isHurewiczFibration_endpoint.{w} b).pullback f).comp_homeomorph
    (homeomorphPullback f b) using 1
  ext x : 1
  simp

/-- Concatenate a loop in front using the action on the based path space. -/
def leftAct (ω : MooreLoopSpace X b) (x : MoorePathPullback f b) :
    MoorePathPullback f b :=
  ⟨(x.val.1, ω • x.val.2), by simpa using x.property⟩

@[simp]
theorem leftAct_one (x : MoorePathPullback f b) : leftAct 1 x = x :=
  Subtype.ext (Prod.ext rfl (one_smul _ _))

@[simp]
theorem leftAct_mul (ω η : MooreLoopSpace X b) (x : MoorePathPullback f b) :
    leftAct (ω * η) x = leftAct ω (leftAct η x) :=
  Subtype.ext (Prod.ext rfl (mul_smul ω η _))

/-- Loops act through the existing action on the based path space. -/
instance : MulAction (MooreLoopSpace X b) (MoorePathPullback f b) where
  smul := leftAct
  one_smul := leftAct_one
  mul_smul := leftAct_mul

@[simp]
theorem smul_eq_leftAct (ω : MooreLoopSpace X b) (x : MoorePathPullback f b) :
    ω • x = leftAct ω x := rfl

@[simp]
theorem toMoorePathFrom_leftAct (ω : MooreLoopSpace X b) (x : MoorePathPullback f b) :
    toMoorePathFrom (leftAct ω x) = ω • toMoorePathFrom x := (rfl)

@[simp]
theorem point_leftAct (ω : MooreLoopSpace X b) (x : MoorePathPullback f b) :
    (leftAct ω x).point = x.point := (rfl)

@[simp]
theorem path_leftAct (ω : MooreLoopSpace X b) (x : MoorePathPullback f b) :
    (leftAct ω x).path = ω.toMoorePath.trans x.path (by simp) :=
  MoorePathFrom.toMoorePath_leftAct ω x.val.2

instance : ContinuousSMul (MooreLoopSpace X b) (MoorePathPullback f b) where
  continuous_smul :=
    ((continuous_point.comp continuous_snd).prodMk
      (continuous_fst.smul (toMoorePathFrom.continuous.comp continuous_snd))).subtype_mk _

variable (τ : C(D, MoorePath X)) (h₀ : ∀ d, (τ d).source = b)
  (h₁ : ∀ d, (τ d).target = f d)

/-- Append the chosen path to a loop, giving a path over the parameter. -/
def trivializationMap (τ : C(D, MoorePath X)) (h₀ : ∀ d, (τ d).source = b)
    (h₁ : ∀ d, (τ d).target = f d) : C(D × MooreLoopSpace X b, MoorePathPullback f b) where
  toFun z := ⟨(z.1, ⟨z.2.toMoorePath.trans (τ z.1) (by simp [h₀]), by simp⟩),
    by simp [h₁]⟩
  continuous_toFun :=
    (continuous_fst.prodMk
      (((MooreLoopSpace.continuous_toMoorePath.comp continuous_snd).moorePath_trans
        (τ.continuous.comp continuous_fst) (fun z ↦ by simp [h₀])).subtype_mk
          (fun z ↦ by simp))).subtype_mk
          (fun z ↦ by simp [h₁])

@[simp]
theorem point_trivializationMap (z : D × MooreLoopSpace X b) :
    (trivializationMap τ h₀ h₁ z).point = z.1 := (rfl)

@[simp]
theorem path_trivializationMap (z : D × MooreLoopSpace X b) :
    (trivializationMap τ h₀ h₁ z).path = z.2.toMoorePath.trans (τ z.1) (by simp [h₀]) :=
  MoorePathFrom.toMoorePath_mk _ _

section ParamMap

variable {D' : Type*} [TopologicalSpace D'] (g : C(D', D))

/-- The map of pulled-back path spaces induced by a map `g : D' → D` of parameter spaces: a path
from `b` to `f (g d')` lies over `d'` in the pullback along `f ∘ g`, and over `g d'` in the
pullback along `f`. -/
def paramMap : C(MoorePathPullback (f.comp g) b, MoorePathPullback f b) :=
  ⟨fun x ↦ ⟨(g x.point, x.val.2), x.property⟩,
    ((g.continuous.comp continuous_point).prodMk toMoorePathFrom.continuous).subtype_mk _⟩

@[simp]
theorem point_paramMap (x : MoorePathPullback (f.comp g) b) :
    (paramMap g x).point = g x.point := (rfl)

@[simp]
theorem path_paramMap (x : MoorePathPullback (f.comp g) b) : (paramMap g x).path = x.path :=
  (rfl)

@[simp]
theorem toMoorePathFrom_paramMap (x : MoorePathPullback (f.comp g) b) :
    toMoorePathFrom (paramMap g x) = toMoorePathFrom x := (rfl)

/-- The map induced by a map of parameter spaces commutes with the action of loops. -/
@[simp]
theorem paramMap_leftAct (ω : MooreLoopSpace X b) (x : MoorePathPullback (f.comp g) b) :
    paramMap g (leftAct ω x) = leftAct ω (paramMap g x) := (rfl)

/-- The paths over the image of `g` are exactly the image of the map induced by `g`. -/
theorem range_paramMap : Set.range (paramMap (b := b) (f := f) g) = point ⁻¹' Set.range g := by
  refine Set.Subset.antisymm ?_ fun x ⟨d', hd'⟩ ↦
    ⟨⟨(d', x.val.2), x.property.trans (congrArg f hd'.symm)⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x.point, rfl⟩
  · exact ext hd' rfl

/-- The map induced by an embedding of parameter spaces is an embedding. -/
theorem isEmbedding_paramMap (hg : Topology.IsEmbedding g) :
    Topology.IsEmbedding (paramMap (b := b) (f := f) g) :=
  -- followed by the inclusion into `D × P_b X`, the map is by definition `g × id` on the pullback
  Topology.IsEmbedding.subtypeVal.of_comp_iff.1
    ((hg.prodMap Topology.IsEmbedding.id).comp Topology.IsEmbedding.subtypeVal)

/-- The map induced by an open embedding of parameter spaces is an open embedding. -/
theorem isOpenEmbedding_paramMap (hg : Topology.IsOpenEmbedding g) :
    Topology.IsOpenEmbedding (paramMap (b := b) (f := f) g) := by
  refine ⟨isEmbedding_paramMap g hg.isEmbedding, ?_⟩
  rw [range_paramMap]
  exact hg.isOpen_range.preimage continuous_point

/-- **Pasting pullbacks of the path fibration.** The pullback along `f ∘ g` is the pullback along
`g` of the pullback along `f`: a path from `b` to `f (g d')` over `d'` is the pair of `d'` and the
same path over `g d'`. -/
def homeomorphPullbackProj :
    MoorePathPullback (f.comp g) b ≃ₜ {p : D' × MoorePathPullback f b // g p.1 = proj f b p.2} where
  toFun x := ⟨(x.point, paramMap g x), rfl⟩
  invFun y := ⟨(y.val.1, toMoorePathFrom y.val.2), by
    have h := y.property
    simp only [proj_apply] at h
    simp [h]⟩
  left_inv x := ext (by simp) (by simp)
  right_inv y := Subtype.ext (Prod.ext (by simp) (ext (by simpa using y.property) (by simp)))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- `TauCeti.MoorePathPullback.homeomorphPullbackProj` keeps the parameter. -/
@[simp]
theorem fst_homeomorphPullbackProj (x : MoorePathPullback (f.comp g) b) :
    (homeomorphPullbackProj g x).val.1 = x.point :=
  (rfl)

/-- `TauCeti.MoorePathPullback.homeomorphPullbackProj` sends a path over `d'` to the same path over
`g d'`. -/
@[simp]
theorem snd_homeomorphPullbackProj (x : MoorePathPullback (f.comp g) b) :
    (homeomorphPullbackProj g x).val.2 = paramMap g x :=
  (rfl)

/-- The inverse of `TauCeti.MoorePathPullback.homeomorphPullbackProj` keeps the parameter. -/
@[simp]
theorem point_homeomorphPullbackProj_symm
    (z : {z : D' × MoorePathPullback f b // g z.1 = proj f b z.2}) :
    ((homeomorphPullbackProj (f := f) (b := b) g).symm z).point = z.val.1 := (rfl)

/-- The inverse of `TauCeti.MoorePathPullback.homeomorphPullbackProj` keeps the path. -/
@[simp]
theorem path_homeomorphPullbackProj_symm
    (z : {z : D' × MoorePathPullback f b // g z.1 = proj f b z.2}) :
    ((homeomorphPullbackProj (f := f) (b := b) g).symm z).path = z.val.2.path := (rfl)

end ParamMap

/-- The parameter of a point of the pullback lying over `S` belongs to `S`. -/
theorem point_mem_of_preimage_proj {S : Set D} (x : ↥(proj f b ⁻¹' S)) : x.val.point ∈ S :=
  x.property

/-- The part of the pullback along `f` lying over a subset `S` of the parameter space is the
pullback along the restriction of `f` to `S`: the map induced by the inclusion of `S` is an
embedding whose image is this part. -/
def restrictHomeomorph (f : C(D, X)) (b : X) (S : Set D) :
    MoorePathPullback (f.restrict S) b ≃ₜ ↥(proj f b ⁻¹' S) :=
  -- `f.restrict S` is by definition `f` composed with the inclusion of `S`
  (isEmbedding_paramMap (f := f) (b := b) (⟨Subtype.val, continuous_subtypeVal⟩ : C(S, D))
    Topology.IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by
        rw [range_paramMap, ContinuousMap.coe_mk, Subtype.range_coe]
        exact Set.preimage_congr fun x ↦ (proj_apply x).symm))

/-- The inclusion of the part of the pullback over `S` is the map induced by the inclusion of
`S`. -/
theorem coe_restrictHomeomorph (S : Set D) (x : MoorePathPullback (f.restrict S) b) :
    (restrictHomeomorph f b S x : MoorePathPullback f b) =
      paramMap (f := f) (⟨Subtype.val, continuous_subtypeVal⟩ : C(S, D)) x := (rfl)

@[simp]
theorem point_restrictHomeomorph (S : Set D) (x : MoorePathPullback (f.restrict S) b) :
    (restrictHomeomorph f b S x).val.point = x.point := by
  rw [coe_restrictHomeomorph]
  exact point_paramMap (f := f) (⟨Subtype.val, continuous_subtypeVal⟩ : C(S, D)) x

@[simp]
theorem path_restrictHomeomorph (S : Set D) (x : MoorePathPullback (f.restrict S) b) :
    (restrictHomeomorph f b S x).val.path = x.path := by
  rw [coe_restrictHomeomorph]
  exact path_paramMap (f := f) (⟨Subtype.val, continuous_subtypeVal⟩ : C(S, D)) x

@[simp]
theorem point_restrictHomeomorph_symm (S : Set D) (x : ↥(proj f b ⁻¹' S)) :
    (((restrictHomeomorph f b S).symm x).point : D) = x.val.point := by
  rw [← point_restrictHomeomorph, Homeomorph.apply_symm_apply]

@[simp]
theorem path_restrictHomeomorph_symm (S : Set D) (x : ↥(proj f b ⁻¹' S)) :
    ((restrictHomeomorph f b S).symm x).path = x.val.path := by
  rw [← path_restrictHomeomorph, Homeomorph.apply_symm_apply]

/-- Append the reversed chosen path to recover a loop, retaining the parameter. -/
def trivializationInverse (τ : C(D, MoorePath X)) (h₀ : ∀ d, (τ d).source = b)
    (h₁ : ∀ d, (τ d).target = f d) : C(MoorePathPullback f b, D × MooreLoopSpace X b) where
  toFun x := (x.point, ⟨x.path.trans (τ x.point).symm (by simp [h₁]), by simp,
    by simp [h₀]⟩)
  continuous_toFun := continuous_point.prodMk
    (MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2
      (continuous_path.moorePath_trans (τ.continuous.comp continuous_point).moorePath_symm
        (fun x ↦ by simp [h₁])))

@[simp]
theorem trivializationInverse_fst (x : MoorePathPullback f b) :
    (trivializationInverse τ h₀ h₁ x).1 = x.point := (rfl)

@[simp]
theorem toMoorePath_trivializationInverse_snd (x : MoorePathPullback f b) :
    (trivializationInverse τ h₀ h₁ x).2.toMoorePath =
      x.path.trans (τ x.point).symm (by simp [h₁]) := (rfl)

/-- The forward map is strictly left-loop-equivariant. -/
theorem trivializationMap_mul (d : D) (ω η : MooreLoopSpace X b) :
    trivializationMap τ h₀ h₁ (d, ω * η) = ω • trivializationMap τ h₀ h₁ (d, η) := by
  refine ext (by simp) ?_
  simp only [path_trivializationMap, smul_eq_leftAct, path_leftAct,
    MooreLoopSpace.toMoorePath_mul]
  exact MoorePath.trans_assoc ..

/-- The inverse map is strictly left-loop-equivariant. -/
theorem trivializationInverse_smul (ω : MooreLoopSpace X b) (x : MoorePathPullback f b) :
    trivializationInverse τ h₀ h₁ (ω • x) =
      (x.point, ω * (trivializationInverse τ h₀ h₁ x).2) := by
  apply Prod.ext (by simp)
  apply MooreLoopSpace.ext
  simp only [toMoorePath_trivializationInverse_snd, smul_eq_leftAct, point_leftAct,
    path_leftAct, MooreLoopSpace.toMoorePath_mul]
  exact MoorePath.trans_assoc ..

/-- The inverse homotopy on the trivial product grows the retracing suffix `τ d ⋆ (τ d)⁻¹`. -/
def trivializationLeftHomotopy :
    HomotopyWith (.id (D × MooreLoopSpace X b))
      ((trivializationInverse τ h₀ h₁).comp (trivializationMap τ h₀ h₁))
      (fun g ↦ ContinuousMap.fst.comp g = ContinuousMap.fst) where
  toFun z := (z.2.1, z.2.2 *
    (MoorePathBetween.retrace ⟨τ z.2.1, h₀ _, h₁ _⟩
      (toNNReal z.1 * (τ z.2.1).length)))
  continuous_toFun := by
    refine continuous_snd.fst.prodMk (continuous_snd.snd.mul
      (MooreLoopSpace.isEmbedding_toMoorePath.continuous_iff.2 ?_))
    simp only [Function.comp_def, MoorePathBetween.toMoorePath_retrace,
      MoorePathBetween.toMoorePath_mk]
    exact (τ.continuous.comp continuous_snd.fst).moorePath_retrace
      ((toNNReal_continuous.comp continuous_fst).mul
        (MoorePath.continuous_length.comp (τ.continuous.comp continuous_snd.fst)))
  map_zero_left z := by
    apply Prod.ext (by simp)
    apply MooreLoopSpace.ext
    simp
  map_one_left z := by
    apply Prod.ext (by simp)
    apply MooreLoopSpace.ext
    simp [MoorePath.trans_assoc]
  prop' _ := ContinuousMap.ext fun _ ↦ rfl

@[simp]
theorem trivializationLeftHomotopy_apply (s : I) (d : D) (ω : MooreLoopSpace X b) :
    trivializationLeftHomotopy τ h₀ h₁ (s, (d, ω)) =
      (d, ω * MoorePathBetween.retrace ⟨τ d, h₀ d, h₁ d⟩
        (toNNReal s * (τ d).length)) := (rfl)

/-- The inverse homotopy on the pullback grows the suffix `(τ d)⁻¹ ⋆ τ d`. -/
def trivializationRightHomotopy :
    HomotopyWith (.id (MoorePathPullback f b))
      ((trivializationMap τ h₀ h₁).comp (trivializationInverse τ h₀ h₁))
      (fun g ↦ (proj f b).comp g = proj f b) where
  toFun z := ⟨(z.2.point, ⟨z.2.path.trans
    ((MoorePathBetween.symm ⟨τ z.2.point, h₀ _, h₁ _⟩).retrace
      (toNNReal z.1 * (τ z.2.point).length)).toMoorePath (by simp [h₁]), by simp⟩),
    by simp [h₁]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (continuous_point.comp continuous_snd).prodMk
      (((continuous_path.comp continuous_snd).moorePath_trans ?_
        (fun z ↦ by simp [h₁])).subtype_mk _)
    simp only [MoorePathBetween.toMoorePath_retrace, MoorePathBetween.toMoorePath_symm,
      MoorePathBetween.toMoorePath_mk]
    exact (τ.continuous.comp (continuous_point.comp continuous_snd)).moorePath_symm
      |>.moorePath_retrace ((toNNReal_continuous.comp continuous_fst).mul
        (MoorePath.continuous_length.comp
          (τ.continuous.comp (continuous_point.comp continuous_snd))))
  map_zero_left x := ext rfl (by simp)
  map_one_left x := by
    apply ext (by simp)
    simp [MoorePath.trans_assoc, MoorePath.truncate_of_length_le]
  prop' _ := ContinuousMap.ext fun _ ↦ rfl

@[simp]
theorem point_trivializationRightHomotopy (s : I) (x : MoorePathPullback f b) :
    (trivializationRightHomotopy τ h₀ h₁ (s, x)).point = x.point := (rfl)

@[simp]
theorem path_trivializationRightHomotopy (s : I) (x : MoorePathPullback f b) :
    (trivializationRightHomotopy τ h₀ h₁ (s, x)).path =
      x.path.trans ((MoorePathBetween.symm ⟨τ x.point, h₀ _, h₁ _⟩).retrace
        (toNNReal s * (τ x.point).length)).toMoorePath (by simp [h₁]) :=
  MoorePathFrom.toMoorePath_mk _ _

/-- The left inverse homotopy is equivariant at every time. -/
theorem trivializationLeftHomotopy_mul (s : I) (d : D) (ω η : MooreLoopSpace X b) :
    trivializationLeftHomotopy τ h₀ h₁ (s, (d, ω * η)) =
      (d, ω * (trivializationLeftHomotopy τ h₀ h₁ (s, (d, η))).2) := by
  simp only [trivializationLeftHomotopy_apply]
  exact Prod.ext rfl (mul_assoc _ _ _)

/-- The right inverse homotopy is equivariant at every time. -/
theorem trivializationRightHomotopy_smul (s : I) (ω : MooreLoopSpace X b)
    (x : MoorePathPullback f b) :
    trivializationRightHomotopy τ h₀ h₁ (s, ω • x) =
      ω • trivializationRightHomotopy τ h₀ h₁ (s, x) := by
  refine ext (by simp) ?_
  simp only [path_trivializationRightHomotopy, smul_eq_leftAct, point_leftAct, path_leftAct]
  exact MoorePath.trans_assoc ..

/-- A continuous choice of paths gives a fibre homotopy trivialization of the pulled-back
based path fibration, assembled from `trivializationMap`, `trivializationInverse`,
`trivializationLeftHomotopy` and `trivializationRightHomotopy`. Their equivariance is proved in
`trivializationMap_mul`, `trivializationInverse_smul`, `trivializationLeftHomotopy_mul` and
`trivializationRightHomotopy_smul`; the returned structure records only existence of homotopies. -/
def fiberHomotopyEquiv :
    FiberHomotopyEquiv (ContinuousMap.fst : C(D × MooreLoopSpace X b, D)) (proj f b) where
  toFun := trivializationMap τ h₀ h₁
  invFun := trivializationInverse τ h₀ h₁
  comp_toFun := ContinuousMap.ext fun _ ↦ rfl
  comp_invFun := ContinuousMap.ext fun _ ↦ rfl
  left_inv := ⟨(trivializationLeftHomotopy τ h₀ h₁).symm⟩
  right_inv := ⟨(trivializationRightHomotopy τ h₀ h₁).symm⟩

@[simp]
theorem fiberHomotopyEquiv_toFun :
    (fiberHomotopyEquiv τ h₀ h₁).toFun = trivializationMap τ h₀ h₁ := (rfl)

@[simp]
theorem fiberHomotopyEquiv_invFun :
    (fiberHomotopyEquiv τ h₀ h₁).invFun = trivializationInverse τ h₀ h₁ := (rfl)

/-- Over a contractible parameter space the pulled-back path space is homotopy equivalent to the
loop space: a path `γ` over `d` goes to the loop `γ ⋆ (τ d)⁻¹`. -/
def loopHomotopyEquiv [ContractibleSpace D] (τ : C(D, MoorePath X)) (h₀ : ∀ d, (τ d).source = b)
    (h₁ : ∀ d, (τ d).target = f d) : MoorePathPullback f b ≃ₕ MooreLoopSpace X b :=
  (fiberHomotopyEquiv τ h₀ h₁).toHomotopyEquiv.symm.trans
    ((Homeomorph.prodComm _ _).toHomotopyEquiv.trans (HomotopyEquiv.prodContractible _ D))

@[simp]
theorem loopHomotopyEquiv_apply [ContractibleSpace D] (x : MoorePathPullback f b) :
    loopHomotopyEquiv τ h₀ h₁ x = (trivializationInverse τ h₀ h₁ x).2 := by
  simp [loopHomotopyEquiv, HomotopyEquiv.trans_apply]

section Lift

variable {D' : Type*} [TopologicalSpace D'] (g : C(D', D))
  (s : C(D', MoorePathPullback f b)) (hs : ∀ d, (s d).point = g d)

/-- **A lift trivializes the pulled-back path fibration.** Let `s` lift `g : D' → D` to the
pullback of the based path fibration along `f : D → X`. Then the pullback along `g` of this
fibration over `D` is fibre homotopy equivalent over `D'` to the product with the loops at `b`, by
`(d, ω) ↦ (d, ω • s d)`. -/
def liftFiberHomotopyEquiv :
    FiberHomotopyEquiv (ContinuousMap.fst : C(D' × MooreLoopSpace X b, D'))
      (⟨fun z ↦ z.val.1, by fun_prop⟩ :
        C({z : D' × MoorePathPullback f b // g z.1 = proj f b z.2}, D')) :=
  (fiberHomotopyEquiv (f := f.comp g) ⟨fun d ↦ (s d).path, by fun_prop⟩ (fun d ↦ source_path _)
    fun d ↦ by simp [hs]).trans
      (FiberHomotopyEquiv.ofHomeomorph (homeomorphPullbackProj g)
        (ContinuousMap.ext fun _ ↦ rfl))

/-- The trivialization by a lift `s` sends `(d, ω)` to `(d, ω • s d)`. -/
@[simp]
theorem coe_liftFiberHomotopyEquiv_toFun_apply (z : D' × MooreLoopSpace X b) :
    ((liftFiberHomotopyEquiv g s hs).toFun z : D' × MoorePathPullback f b) =
      (z.1, z.2 • s z.1) := by
  rw [liftFiberHomotopyEquiv, FiberHomotopyEquiv.trans_toFun, FiberHomotopyEquiv.ofHomeomorph_toFun,
    fiberHomotopyEquiv_toFun, ContinuousMap.comp_apply]
  refine Prod.ext ((fst_homeomorphPullbackProj g _).trans (point_trivializationMap ..))
    ((snd_homeomorphPullbackProj g _).trans (ext ?_ ?_))
  · simpa [smul_eq_leftAct] using (hs z.1).symm
  · simp [smul_eq_leftAct]

/-- The inverse of the trivialization by a lift `s` keeps the parameter. -/
@[simp]
theorem liftFiberHomotopyEquiv_invFun_apply_fst
    (z : {z : D' × MoorePathPullback f b // g z.1 = proj f b z.2}) :
    ((liftFiberHomotopyEquiv g s hs).invFun z).1 = z.val.1 := by
  rw [liftFiberHomotopyEquiv, FiberHomotopyEquiv.trans_invFun,
    FiberHomotopyEquiv.ofHomeomorph_invFun, fiberHomotopyEquiv_invFun, ContinuousMap.comp_apply,
    trivializationInverse_fst, Homeomorph.coe_toContinuousMap, point_homeomorphPullbackProj_symm]

/-- The inverse of the trivialization by a lift `s` sends a path `γ` over `d` to the loop
`γ ⋆ (s d)⁻¹`. -/
@[simp]
theorem toMoorePath_liftFiberHomotopyEquiv_invFun_apply_snd
    (z : {z : D' × MoorePathPullback f b // g z.1 = proj f b z.2}) :
    ((liftFiberHomotopyEquiv g s hs).invFun z).2.toMoorePath =
      z.val.2.path.trans (s z.val.1).path.symm (by simp [hs, z.property]) := by
  rw [liftFiberHomotopyEquiv, FiberHomotopyEquiv.trans_invFun,
    FiberHomotopyEquiv.ofHomeomorph_invFun, fiberHomotopyEquiv_invFun, ContinuousMap.comp_apply,
    toMoorePath_trivializationInverse_snd]
  simp only [Homeomorph.coe_toContinuousMap, point_homeomorphPullbackProj_symm,
    path_homeomorphPullbackProj_symm, ContinuousMap.coe_mk]

end Lift

section Preimage

variable {S : Set D} (τ : C(S, MoorePath X)) (h₀ : ∀ d, (τ d).source = b)
  (h₁ : ∀ d, (τ d).target = f.restrict S d)

/-- A family of paths over a subset `S` of the parameter space trivializes the part of the pullback
over `S` up to homotopy: `(d, ω)` goes to the path `ω ⋆ τ d` over `d`, and the homotopy inverse
sends a path `γ` over `d` to `(d, γ ⋆ (τ d)⁻¹)`. -/
def preimageHomotopyEquiv : S × MooreLoopSpace X b ≃ₕ ↥(proj f b ⁻¹' S) :=
  (fiberHomotopyEquiv τ h₀ h₁).toHomotopyEquiv.trans
    (restrictHomeomorph f b S).toHomotopyEquiv

theorem preimageHomotopyEquiv_apply (z : S × MooreLoopSpace X b) :
    preimageHomotopyEquiv τ h₀ h₁ z =
      restrictHomeomorph f b S (trivializationMap τ h₀ h₁ z) := by
  rw [preimageHomotopyEquiv, HomotopyEquiv.trans_apply, Homeomorph.coe_toHomotopyEquiv,
    FiberHomotopyEquiv.toHomotopyEquiv_apply, fiberHomotopyEquiv_toFun]

@[simp]
theorem point_preimageHomotopyEquiv (z : S × MooreLoopSpace X b) :
    (preimageHomotopyEquiv τ h₀ h₁ z).val.point = z.1 := by
  rw [preimageHomotopyEquiv_apply, point_restrictHomeomorph, point_trivializationMap]

@[simp]
theorem path_preimageHomotopyEquiv (z : S × MooreLoopSpace X b) :
    (preimageHomotopyEquiv τ h₀ h₁ z).val.path =
      z.2.toMoorePath.trans (τ z.1) (by simp [h₀]) := by
  rw [preimageHomotopyEquiv_apply, path_restrictHomeomorph, path_trivializationMap]

theorem preimageHomotopyEquiv_symm_apply (x : ↥(proj f b ⁻¹' S)) :
    (preimageHomotopyEquiv τ h₀ h₁).symm x =
      trivializationInverse τ h₀ h₁ ((restrictHomeomorph f b S).symm x) := by
  rw [preimageHomotopyEquiv, HomotopyEquiv.symm_trans, HomotopyEquiv.trans_apply,
    ← Homeomorph.symm_toHomotopyEquiv, Homeomorph.coe_toHomotopyEquiv,
    FiberHomotopyEquiv.toHomotopyEquiv_symm_apply, fiberHomotopyEquiv_invFun]

@[simp]
theorem preimageHomotopyEquiv_symm_apply_fst (x : ↥(proj f b ⁻¹' S)) :
    ((preimageHomotopyEquiv τ h₀ h₁).symm x).1 =
      ⟨x.val.point, point_mem_of_preimage_proj x⟩ := by
  rw [preimageHomotopyEquiv_symm_apply, trivializationInverse_fst]
  exact Subtype.ext (point_restrictHomeomorph_symm S x)

@[simp]
theorem toMoorePath_preimageHomotopyEquiv_symm_apply_snd (x : ↥(proj f b ⁻¹' S)) :
    ((preimageHomotopyEquiv τ h₀ h₁).symm x).2.toMoorePath =
      x.val.path.trans (τ ⟨x.val.point, point_mem_of_preimage_proj x⟩).symm (by simp [h₁]) := by
  have hx : ((restrictHomeomorph f b S).symm x).point =
      ⟨x.val.point, point_mem_of_preimage_proj x⟩ :=
    Subtype.ext (point_restrictHomeomorph_symm S x)
  simp only [preimageHomotopyEquiv_symm_apply, toMoorePath_trivializationInverse_snd,
    path_restrictHomeomorph_symm, hx]

/-- Over a contractible subset `S` of the parameter space, the pulled-back path space is homotopy
equivalent to the loop space: a path `γ` over `d ∈ S` goes to the loop `γ ⋆ (τ d)⁻¹`. -/
def preimageLoopHomotopyEquiv [ContractibleSpace S] :
    ↥(proj f b ⁻¹' S) ≃ₕ MooreLoopSpace X b :=
  (restrictHomeomorph f b S).symm.toHomotopyEquiv.trans
    (loopHomotopyEquiv τ h₀ h₁)

@[simp]
theorem toMoorePath_preimageLoopHomotopyEquiv [ContractibleSpace S] (x : ↥(proj f b ⁻¹' S)) :
    (preimageLoopHomotopyEquiv τ h₀ h₁ x).toMoorePath =
      x.val.path.trans (τ ⟨x.val.point, point_mem_of_preimage_proj x⟩).symm (by simp [h₁]) := by
  rw [← toMoorePath_preimageHomotopyEquiv_symm_apply_snd τ h₀ h₁, preimageHomotopyEquiv_symm_apply,
    preimageLoopHomotopyEquiv, HomotopyEquiv.trans_apply, Homeomorph.coe_toHomotopyEquiv,
    loopHomotopyEquiv_apply]

end Preimage

section Radial

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [ContinuousAdd V] [ContinuousSMul ℝ V] {S : Set V} {c : V}
  (hS : StarConvex ℝ c S) (hc : c ∈ S) (χ : C(S, X))
  (γ : MoorePathBetween X b (χ ⟨c, hc⟩))

/-- Follow a chosen path to the centre, then the image of a radial segment in a star-convex
set. This is a continuous family of Moore paths, including at the centre. -/
def radialPaths (hS : StarConvex ℝ c S) (hc : c ∈ S) (χ : C(S, X))
    (γ : MoorePathBetween X b (χ ⟨c, hc⟩)) : C(S, MoorePath X) :=
  let H : C(I × S, X) := χ.comp
    ⟨fun z ↦ ⟨AffineMap.lineMap c z.2.val (z.1 : ℝ),
      hS.segment_subset z.2.property (lineMap_mem_segment ℝ c z.2.val z.1.property)⟩,
      by simp only [AffineMap.lineMap_apply_module]; fun_prop⟩
  let r : C(S, C(I, X)) := (H.comp ContinuousMap.prodSwap).curry
  ⟨fun v ↦ γ.toMoorePath.trans (.ofUnitPath (r v)) (by simp [r, H]),
    continuous_const.moorePath_trans (MoorePath.continuous_ofUnitPath.comp r.continuous)
      (fun v ↦ by simp [r, H])⟩

@[simp]
theorem source_radialPaths (v : S) : (radialPaths hS hc χ γ v).source = b := by
  simp [radialPaths]

@[simp]
theorem target_radialPaths (v : S) : (radialPaths hS hc χ γ v).target = χ v := by
  simp [radialPaths]

@[simp]
theorem length_radialPaths (v : S) :
    (radialPaths hS hc χ γ v).length = γ.toMoorePath.length + 1 := by
  simp [radialPaths]

/-- After the initial path to the centre, the family follows the image of the radial segment
in one unit of Moore time. -/
theorem radialPaths_apply_length_add (v : S) (t : I) :
    radialPaths hS hc χ γ v (γ.toMoorePath.length + toNNReal t) =
      χ ⟨AffineMap.lineMap c v.val (t : ℝ),
        hS.segment_subset v.property (lineMap_mem_segment ℝ c v.val t.property)⟩ := by
  simp [radialPaths, MoorePath.trans_apply_length_add, MoorePath.ofUnitPath_apply]

/-- The fibre homotopy trivialization `fiberHomotopyEquiv` applied to `radialPaths`.
In particular this constructs the comparison over every characteristic disk. Equivariance of
the underlying maps and homotopies is given by `trivializationMap_mul`,
`trivializationInverse_smul`, `trivializationLeftHomotopy_mul` and
`trivializationRightHomotopy_smul`, rather than stored in the returned structure. -/
def radialFiberHomotopyEquiv :
    FiberHomotopyEquiv (ContinuousMap.fst : C(S × MooreLoopSpace X b, S)) (proj χ b) :=
  fiberHomotopyEquiv (radialPaths hS hc χ γ) (source_radialPaths hS hc χ γ)
    (target_radialPaths hS hc χ γ)

@[simp]
theorem radialFiberHomotopyEquiv_toFun :
    (radialFiberHomotopyEquiv hS hc χ γ).toFun =
      trivializationMap (radialPaths hS hc χ γ) (source_radialPaths hS hc χ γ)
        (target_radialPaths hS hc χ γ) := (rfl)

@[simp]
theorem radialFiberHomotopyEquiv_invFun :
    (radialFiberHomotopyEquiv hS hc χ γ).invFun =
      trivializationInverse (radialPaths hS hc χ γ) (source_radialPaths hS hc χ γ)
        (target_radialPaths hS hc χ γ) := (rfl)

end Radial

end MoorePathPullback
end TauCeti
