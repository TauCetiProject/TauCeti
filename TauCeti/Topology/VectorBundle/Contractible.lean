/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.VectorBundle.HomotopyInvariance
public import TauCeti.Topology.VectorBundle.OrthonormalTrivialization
public import TauCeti.Topology.VectorBundle.SphereBundle.Basic
import TauCeti.Topology.FiberBundle.Pullback
import TauCeti.Topology.VectorBundle.FiberCast
import TauCeti.Topology.VectorBundle.Hom
import TauCeti.Topology.VectorBundle.OrthonormalFrame.Pullback
import TauCeti.Topology.VectorBundle.PointwiseContinuity
import TauCeti.Topology.VectorBundle.Pullback.Hom
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Vector bundles over contractible bases are trivial

Let `B` be a contractible paracompact R₁ space, for instance a closed disc or a convex subset of a
real normed space. Every vector bundle `E` over `B` is trivial: it has a linear trivialization
whose base set is all of `B` (`TauCeti.exists_trivialization_baseSet_eq_univ_of_contractibleSpace`).
Here the scalars `𝕜` form a normed `ℝ`-algebra, such as `ℝ` or `ℂ`, and the model fibre `F` may be
any Banach space.

The proof is homotopy invariance of bundles
(`ContinuousMap.Homotopic.exists_continuousLinearEquiv_pullback`): the identity of `B` is
homotopic to a constant map at some point `y`, so the pullbacks of `E` along the two maps are
isomorphic. The first pullback is `E` itself and the second is the product bundle with fibre
`E y`, which a trivialization of `E` near `y` identifies with `F`.

Pulling back along a continuous map `f : B → X` gives a **frame of `E` along `f`**, a family of
linear isomorphisms `φ y : F ≃ E (f y)` for which `(y, v) ↦ φ y v` is continuous into the total
space of `E` (`TauCeti.exists_continuous_frame`). Read in a linear trivialization `e`, such a
frame is a family `e ∘ φ y` of endomorphisms of `F`, continuous where `e` is defined when `F` is
finite-dimensional (`TauCeti.continuousOn_continuousLinearMapAt_comp`). Over a contractible
paracompact R₁ space the frame read off a global trivialization of the pullback has continuous
coordinates for any model fibre, so every continuous map from such a space to the total space is a
frame applied to a continuous coordinate (`TauCeti.exists_continuous_frame_coordinate`).

For a finite-rank real bundle with a continuous fibre metric, Gram–Schmidt applied to such a
global trivialization (`Bundle.Trivialization.orthonormal`) makes it isometric on every fibre
(`TauCeti.exists_orthonormal_trivialization_baseSet_eq_univ_of_contractibleSpace`). So `E` is
homeomorphic to `B × F` by a map covering the identity of `B` that is a linear isometry
`E b ≃ₗᵢ[ℝ] F` on each fibre (`TauCeti.exists_homeomorph_prod_of_contractibleSpace`). In
particular the unit disc bundle `D(E)` is homeomorphic to `B × D(F)`, the product of `B` with the
closed unit ball of `F`, by a homeomorphism carrying the unit sphere bundle `S(E)` onto
`B × S(F)` (`TauCeti.exists_homeomorph_discBundle_prod_closedBall_of_contractibleSpace`).

These are the product structures used to build cells of disc bundles over a CW complex: pulled
back along the characteristic map of a cell `Dᵠ → X`, a rank `r` bundle becomes
`Dᵠ × (Dʳ, Sʳ⁻¹)`. In the form used there, a map `g : Y → B` from a contractible paracompact R₁
space lifts continuously to the orthonormal frame bundle of a bundle with fibre inner products of
continuous norm, over `ℝ` or `ℂ`
(`TauCeti.exists_orthonormalFrameBundle_lift_of_contractibleSpace`): Gram–Schmidt applied to a
global trivialization of the pullback `g *ᵖ E` gives a continuous orthonormal frame of `E` along
`g`. No fibre metric on the model fibre and no continuity of the metric beyond that of the norm is
needed.

## Main results

* `TauCeti.exists_trivialization_baseSet_eq_univ_of_contractibleSpace`: a vector bundle over a
  contractible paracompact R₁ base has a linear trivialization over the whole base.
* `TauCeti.exists_continuous_frame`: a vector bundle has a frame along every continuous map from
  a contractible paracompact R₁ space.
* `TauCeti.exists_continuous_frame_coordinate`: a continuous map from a contractible paracompact
  R₁ space to the total space of a vector bundle is a frame applied to a continuous coordinate.
* `TauCeti.exists_continuous_ne_zero_along`: a vector bundle with nontrivial model fibre has a
  continuous nowhere-zero section along every continuous map from a contractible paracompact R₁
  space.
* `TauCeti.continuous_trans_symm_of_continuous_frame`: two continuous frames of a finite-rank
  bundle along the same map differ by a continuous family of automorphisms of their common
  source, for instance the model fibre.
* `TauCeti.continuousOn_trans_symm_of_continuousOn_frame`: the same for frames continuous over a
  subset of the domain of the map.
* `TauCeti.exists_continuous_frame_apply_eq_of_comp_eq_const`: a continuous frame, read through a
  self-map along which the map is constant, differs from a fixed frame at that point by a
  continuous family of automorphisms.
* `TauCeti.continuous_symm_apply_of_continuous_frame`: the coordinates of a continuous family of
  vectors in a continuous frame of a finite-rank bundle are continuous.
* `TauCeti.isClosedMap_of_continuous_frame`: a continuous frame of a finite-rank bundle along a
  map from a compact space to a Hausdorff base is a closed map into the total space.
* `TauCeti.continuous_comp_symm_of_continuous_frame`: a continuous frame `φ` of `E` and a
  continuous family of linear maps `ψ` to `E'` along the same map give a continuous family
  `ψ ∘ φ⁻¹` in the Hom bundle.
* `TauCeti.exists_continuous_transition_of_continuous_frame`: continuous frames along two
  pointwise equal maps differ by a continuous family of automorphisms of the model fibre.
* `TauCeti.continuous_transition_of_totalSpaceMk'_eq`: every family of automorphisms of the model
  fibre by which two continuous frames differ is continuous.
* `TauCeti.frame_trans_symm_eq_of_totalSpaceMk'_eq`,
  `TauCeti.eq_of_frame_comp_totalSpaceMk'_eq`: frames that agree as maps to the total space have
  the same transitions, and determine the automorphisms they are composed with.
* `TauCeti.totalSpaceMk'_comp_symm_eq_of_totalSpaceMk'_eq`: families of maps `ψ` and frames `φ` with
  the same transition between two points give the same homomorphism `ψ ∘ φ⁻¹`.
* `TauCeti.exists_orthonormal_trivialization_baseSet_eq_univ_of_contractibleSpace`: for a
  finite-rank real bundle with continuous fibre metric, the trivialization can be chosen
  isometric on every fibre.
* `TauCeti.exists_homeomorph_prod_of_contractibleSpace`: such a bundle is homeomorphic to `B × F`
  by fibrewise linear isometries.
* `TauCeti.exists_homeomorph_discBundle_prod_closedBall_of_contractibleSpace`: its disc and sphere
  bundles form the product pair `B × (D(F), S(F))`.
* `TauCeti.exists_orthonormalFrameBundle_lift_of_contractibleSpace`: a continuous orthonormal frame
  along a map out of a contractible paracompact R₁ space.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, Corollary 1.8 (bundles over contractible paracompact
  bases are trivial).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §2 (Euclidean metrics and orthonormal frames).
-/

public section

noncomputable section

open Bundle Metric Set

universe u

namespace TauCeti

section Linear

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  {B : Type*} [TopologicalSpace B] [R1Space B] [ParacompactSpace B] [ContractibleSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)]
  [∀ b, TopologicalSpace (E b)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]
  [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousSMul 𝕜 (E b)]

variable (𝕜 F E) in
/-- **Vector bundles over contractible bases are trivial.** Over a contractible paracompact R₁
space `B`, for instance a paracompact Hausdorff one, every vector bundle has a linear
trivialization whose base set is the whole of `B`. The scalars `𝕜` form a normed `ℝ`-algebra, such
as `ℝ` or `ℂ`, and the model fibre `F` may be any Banach space. -/
theorem exists_trivialization_baseSet_eq_univ_of_contractibleSpace :
    ∃ e : Trivialization F (π F E), e.IsLinear 𝕜 ∧ e.baseSet = univ := by
  -- The identity of `B` is homotopic to a constant map at `y`, so `E x ≃ E y` continuously in `x`.
  obtain ⟨y, hy⟩ := id_nullhomotopic B
  obtain ⟨Φ, hΦ, hΦ'⟩ := hy.exists_continuousLinearEquiv_pullback (𝕜 := 𝕜) (F := F) (E := E)
  -- A trivialization of `E` near `y` identifies `E y` with `F`.
  let e₀ := trivializationAt F E y
  have hy₀ : y ∈ e₀.baseSet := mem_baseSet_trivializationAt F E y
  let Ψ : ∀ x, E x ≃L[𝕜] F := fun x ↦ (Φ x).trans (e₀.continuousLinearEquivAt 𝕜 y hy₀)
  -- The fibre coordinate `Ψ` is continuous on the total space.
  have hpt : Continuous fun p : TotalSpace F E ↦ (TotalSpace.mk' F y (Φ p.proj p.snd)) := by
    have hι : Continuous fun p : TotalSpace F E ↦
        (TotalSpace.mk' F (E := (ContinuousMap.id B : B → B) *ᵖ E) p.proj p.snd) :=
      Pullback.continuous_iff.2 ⟨FiberBundle.continuous_proj F E, continuous_id⟩
    exact (Pullback.continuous_lift F E _).comp (hΦ.comp hι)
  have hfwd : Continuous fun p : TotalSpace F E ↦ Ψ p.proj p.snd :=
    (e₀.continuousOn.comp_continuous hpt fun _ ↦ e₀.mem_source.2 hy₀).snd
  -- Its inverse is continuous on `B × F`.
  have hinv : Continuous fun q : B × F ↦ TotalSpace.mk' F q.1 ((Ψ q.1).symm q.2) := by
    have hι : Continuous fun q : B × F ↦ (TotalSpace.mk' F
        (E := (ContinuousMap.const B y : B → B) *ᵖ E) q.1
        ((e₀.continuousLinearEquivAt 𝕜 y hy₀).symm q.2)) :=
      Pullback.continuous_iff.2 ⟨continuous_fst, (FiberBundle.continuous_totalSpaceMk F E y).comp
        ((e₀.continuousLinearEquivAt 𝕜 y hy₀).symm.continuous.comp continuous_snd)⟩
    exact (Pullback.continuous_lift F E _).comp (hΦ'.comp hι)
  refine ⟨{
    toFun p := (p.proj, Ψ p.proj p.snd)
    invFun q := ⟨q.1, (Ψ q.1).symm q.2⟩
    source := univ
    target := univ
    map_source' _ _ := mem_univ _
    map_target' _ _ := mem_univ _
    left_inv' p _ := by simp
    right_inv' q _ := by simp
    open_source := isOpen_univ
    open_target := isOpen_univ
    continuousOn_toFun := ((FiberBundle.continuous_proj F E).prodMk hfwd).continuousOn
    continuousOn_invFun := hinv.continuousOn
    baseSet := univ
    open_baseSet := isOpen_univ
    source_eq := by simp
    target_eq := by simp
    proj_toFun _ _ := rfl }, ⟨fun b _ ↦ (Ψ b).toLinearEquiv.toLinearMap.isLinear⟩, rfl⟩

end Linear

section FrameValues

variable {𝕜 : Type*} [Semiring 𝕜] {X : Type*}
  {F : Type*} [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
  {E : X → Type*} [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]

/-- Two pairs of frames at the points `b` and `b'` that agree in the total space have the same
transitions. -/
theorem frame_trans_symm_eq_of_totalSpaceMk'_eq {b b' : X} {σ₁ σ₂ : F ≃L[𝕜] E b}
    {ρ₁ ρ₂ : F ≃L[𝕜] E b'}
    (h₁ : ∀ v, TotalSpace.mk' F b (σ₁ v) = TotalSpace.mk' F b' (ρ₁ v))
    (h₂ : ∀ v, TotalSpace.mk' F b (σ₂ v) = TotalSpace.mk' F b' (ρ₂ v)) :
    σ₁.trans σ₂.symm = ρ₁.trans ρ₂.symm := by
  obtain rfl : b = b' := congrArg TotalSpace.proj (h₁ 0)
  obtain rfl : σ₁ = ρ₁ := ContinuousLinearEquiv.ext (funext fun v ↦ TotalSpace.mk_inj.1 (h₁ v))
  obtain rfl : σ₂ = ρ₂ := ContinuousLinearEquiv.ext (funext fun v ↦ TotalSpace.mk_inj.1 (h₂ v))
  rfl

/-- Let `φ`, `φ'` be frames of `E` at the points `b` and `b'`, and `ψ`, `ψ'` linear maps from the
model fibre to the fibres of `E'` at these points. If both pairs have the same transition `k` in the
total space, then the homomorphisms `ψ ∘ φ⁻¹` and `ψ' ∘ φ'⁻¹` from `E` to `E'` agree in the total
space. -/
theorem totalSpaceMk'_comp_symm_eq_of_totalSpaceMk'_eq {F' : Type*} [AddCommMonoid F']
    [Module 𝕜 F'] [TopologicalSpace F'] {E' : X → Type*} [∀ x, AddCommMonoid (E' x)]
    [∀ x, Module 𝕜 (E' x)] [∀ x, TopologicalSpace (E' x)] {b b' : X} {φ : F ≃L[𝕜] E b}
    {φ' : F ≃L[𝕜] E b'} {ψ : F →L[𝕜] E' b} {ψ' : F →L[𝕜] E' b'} {k : F → F}
    (hφ : ∀ v, TotalSpace.mk' F b (φ v) = TotalSpace.mk' F b' (φ' (k v)))
    (hψ : ∀ v, TotalSpace.mk' F' b (ψ v) = TotalSpace.mk' F' b' (ψ' (k v))) :
    TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ E x →L[𝕜] E' x) b
        (ψ.comp (φ.symm : E b →L[𝕜] F)) =
      TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ E x →L[𝕜] E' x) b'
        (ψ'.comp (φ'.symm : E b' →L[𝕜] F)) := by
  obtain rfl : b = b' := congrArg TotalSpace.proj (hφ 0)
  refine congrArg (TotalSpace.mk' _ b) (ContinuousLinearMap.ext fun e ↦ ?_)
  have h := TotalSpace.mk_inj.1 (hφ (φ.symm e))
  rw [ContinuousLinearEquiv.apply_symm_apply, ← φ'.symm_apply_eq] at h
  simpa [h] using TotalSpace.mk_inj.1 (hψ (φ.symm e))

/-- A frame at `b`, read at a point `b'` equal to `b`. -/
private def frameCast {b b' : X} (h : b = b') (φ : F ≃L[𝕜] E b) : F ≃L[𝕜] E b' :=
  h ▸ φ

/-- A frame read at an equal point by `frameCast` has the same values in the total space. -/
@[simp]
private theorem mk'_frameCast {b b' : X} (h : b = b') (φ : F ≃L[𝕜] E b) (v : F) :
    TotalSpace.mk' F b' (frameCast h φ v) = TotalSpace.mk' F b (φ v) := by
  subst h
  rfl

/-- An automorphism of `F` is determined by what a frame at `b` makes of it in the total space. -/
theorem eq_of_frame_comp_totalSpaceMk'_eq {b b' : X} {φ : F ≃L[𝕜] E b}
    {φ' : F ≃L[𝕜] E b'}
    {S T : F ≃L[𝕜] F} (hS : ∀ v, TotalSpace.mk' F b (φ (S v)) = TotalSpace.mk' F b' (φ' v))
    (hT : ∀ v, TotalSpace.mk' F b (φ (T v)) = TotalSpace.mk' F b' (φ' v)) : S = T :=
  ContinuousLinearEquiv.ext <| funext fun v ↦
    φ.injective (TotalSpace.mk_inj.1 ((hS v).trans (hT v).symm))

end FrameValues

section Frame

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] {f : B → X}

/-- A continuous frame `φ` along `f` determines `f`, which is therefore continuous. -/
theorem continuous_of_continuous_frame {φ : ∀ y, F ≃L[𝕜] E (f y)}
    (hφ : Continuous fun q : B × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2)) : Continuous f :=
  (FiberBundle.continuous_proj F E).comp (hφ.comp (Continuous.prodMk_left 0))

/-- **A frame in a trivialization.** Read in a linear trivialization `e`, a continuous frame `φ`
along `f` with finite-dimensional model fibre is a family of endomorphisms `e ∘ φ y` of `F` that is
continuous wherever `e` is defined. -/
theorem continuousOn_continuousLinearMapAt_comp [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    {φ : ∀ y, F ≃L[𝕜] E (f y)}
    (hφ : Continuous fun q : B × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2))
    (e : Trivialization F (π F E)) [e.IsLinear 𝕜] :
    ContinuousOn (fun y ↦ (e.continuousLinearMapAt 𝕜 (f y)).comp (φ y : F →L[𝕜] E (f y)))
      (f ⁻¹' e.baseSet) :=
  continuousOn_continuousLinearMapAt_comp_of_forall
    (φ := fun y ↦ (φ y : F →L[𝕜] E (f y))) (fun v ↦ hφ.comp (Continuous.prodMk_left v)) e

/-- **Coordinates in a continuous frame.** If `φ` is a continuous frame of a finite-rank vector
bundle along `f` and `s y ∈ E (f y)` is a family of vectors, continuous as a map to the total
space, then the coordinates `y ↦ (φ y)⁻¹ (s y)` of `s` in the frame are continuous. -/
theorem continuous_symm_apply_of_continuous_frame [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    [VectorBundle 𝕜 F E] {φ : ∀ y, F ≃L[𝕜] E (f y)}
    (hφ : Continuous fun q : B × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2)) {s : ∀ y, E (f y)}
    (hs : Continuous fun y ↦ TotalSpace.mk' F (f y) (s y)) :
    Continuous fun y ↦ (φ y).symm (s y) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  -- Read the frame and the vectors in the trivialization `e` at `f y₀`.
  let e := trivializationAt F E (f y₀)
  have hy₀ : f y₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f y₀)
  have hU : f ⁻¹' e.baseSet ∈ nhds y₀ :=
    (continuous_of_continuous_frame hφ).continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hy₀)
  have hcoord {y : B} (hy : f y ∈ e.baseSet) :
      (e.continuousLinearMapAt 𝕜 (f y)).comp (φ y : F →L[𝕜] E (f y)) =
        ((φ y).trans (e.continuousLinearEquivAt 𝕜 (f y) hy) : F →L[𝕜] F) := by
    rw [← ContinuousLinearEquiv.comp_coe, e.coe_continuousLinearEquivAt_eq' (R := 𝕜) hy]
  -- The coordinate of the frame is invertible at `y₀`, so its inverse is continuous there.
  have hinv : ContinuousAt (fun y ↦ Ring.inverse
      ((e.continuousLinearMapAt 𝕜 (f y)).comp (φ y : F →L[𝕜] E (f y)))) y₀ := by
    refine (NormedRing.inverse_continuousAt ((φ y₀).trans
      (e.continuousLinearEquivAt 𝕜 (f y₀) hy₀)).toUnit).comp_of_eq ?_ (hcoord hy₀)
    exact (continuousOn_continuousLinearMapAt_comp hφ e).continuousAt hU
  have hs₀ : ContinuousAt (fun y ↦ (e (TotalSpace.mk' F (f y) (s y))).2) y₀ :=
    continuous_snd.continuousAt.comp ((e.continuousOn.continuousAt
      (e.open_source.mem_nhds (e.mem_source.2 hy₀))).comp hs.continuousAt)
  refine (hinv.clm_apply hs₀).congr_of_eventuallyEq ?_
  filter_upwards [hU] with y (hy : f y ∈ e.baseSet)
  rw [hcoord hy, ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_trans_apply]
  -- The coordinate `(e (s y)).2` is `s y` read through `e` on the fibre over `f y`.
  rw [← e.continuousLinearEquivAt_apply' (R := 𝕜) _ (e.mem_source.2 hy),
    ContinuousLinearEquiv.symm_apply_apply]

/-- **A frame along a map of compact spaces is a closed map.** If `φ` is a continuous frame of a
finite-rank vector bundle along a map `f` from a compact space to a Hausdorff base, then
`(y, v) ↦ φ y v` is a closed map into the total space. -/
theorem isClosedMap_of_continuous_frame [CompactSpace B] [T2Space X] [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 F] [VectorBundle 𝕜 F E] {φ : ∀ y, F ≃L[𝕜] E (f y)}
    (hφ : Continuous fun q : B × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2)) :
    IsClosedMap fun q : B × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2) := by
  -- The points `(y, e)` with `e` in the fibre over `f y` form a closed set `K`, on which the
  -- coordinates of `e` in the frame `φ y` are continuous.
  let K : Set (B × TotalSpace F E) := {p | f p.1 = p.2.proj}
  have hf : Continuous f := continuous_of_continuous_frame hφ
  have hK : IsClosed K := isClosed_eq (hf.comp continuous_fst)
    ((FiberBundle.continuous_proj F E).comp continuous_snd)
  have hs (p : K) : ∃ e : E (f p.val.1), TotalSpace.mk' F (f p.val.1) e = p.val.2 := by
    obtain ⟨⟨y, ⟨x, e⟩⟩, h⟩ := p
    obtain rfl : f y = x := h
    exact ⟨e, rfl⟩
  choose s hs using hs
  have hcoord : Continuous fun p : K ↦ (p.val.1, (φ p.val.1).symm (s p)) :=
    (continuous_fst.comp continuous_subtypeVal).prodMk <|
      continuous_symm_apply_of_continuous_frame (f := fun p : K ↦ f p.val.1)
        (φ := fun p ↦ φ p.val.1)
        (hφ.comp (((continuous_fst.comp continuous_subtypeVal).comp continuous_fst).prodMk
          continuous_snd))
        ((continuous_snd.comp continuous_subtypeVal).congr fun p ↦ (hs p).symm)
  intro C hC
  convert isClosedMap_snd_of_compactSpace _
    (hK.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage hcoord)) using 1
  ext e
  constructor
  · rintro ⟨⟨y, v⟩, hv, rfl⟩
    refine ⟨(y, TotalSpace.mk' F (f y) (φ y v)), ⟨⟨_, rfl⟩, ?_, rfl⟩, rfl⟩
    have := TotalSpace.mk_inj.1 (hs ⟨(y, TotalSpace.mk' F (f y) (φ y v)), rfl⟩)
    simpa [this] using hv
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨_, hp, by simp [hs]⟩

/-- **The change of frame as a section of the Hom bundle.** If `φ` is a continuous frame of a
finite-rank vector bundle `E` along a continuous map `f`, and `ψ y : F → E' (f y)` is a continuous
family of linear maps to a second bundle, then `y ↦ ψ y ∘ (φ y)⁻¹` is a continuous family of linear
maps `E (f y) → E' (f y)`. -/
theorem continuous_comp_symm_of_continuous_frame [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    [VectorBundle 𝕜 F E] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {E' : X → Type*} [∀ x, AddCommGroup (E' x)] [∀ x, Module 𝕜 (E' x)]
    [∀ x, TopologicalSpace (E' x)] [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E']
    [VectorBundle 𝕜 F' E'] [∀ x, IsTopologicalAddGroup (E' x)] [∀ x, ContinuousSMul 𝕜 (E' x)]
    {φ : ∀ y, F ≃L[𝕜] E (f y)}
    (hφ : Continuous fun q : B × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2))
    {ψ : ∀ y, F →L[𝕜] E' (f y)}
    (hψ : Continuous fun q : B × F ↦ TotalSpace.mk' F' (f q.1) (ψ q.1 q.2)) :
    Continuous fun y ↦ TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ E x →L[𝕜] E' x) (f y)
      ((ψ y).comp ((φ y).symm : E (f y) →L[𝕜] F)) := by
  let g : C(B, X) := ⟨f, continuous_of_continuous_frame hφ⟩
  -- Pulled back to `B`, the family is a map of total spaces, computed by coordinates in `φ`.
  refine (Bundle.Pullback.continuous_hom_section_iff g _).1
    ((continuous_hom_bundle_iff (E₁ := (g : B → X) *ᵖ E) (E₂ := (g : B → X) *ᵖ E') _).2 ?_)
  have hproj := FiberBundle.continuous_proj F ((g : B → X) *ᵖ E)
  have hcoord : Continuous fun p : TotalSpace F ((g : B → X) *ᵖ E) ↦ (φ p.proj).symm p.snd :=
    continuous_symm_apply_of_continuous_frame
      (f := fun p : TotalSpace F ((g : B → X) *ᵖ E) ↦ f p.proj) (φ := fun p ↦ φ p.proj)
      (hφ.comp ((hproj.comp continuous_fst).prodMk continuous_snd))
      (Pullback.continuous_lift F E g)
  exact (inducing_pullbackTotalSpaceEmbedding F' E' (g : B → X)).continuous_iff.2
    (hproj.prodMk (hψ.comp (hproj.prodMk hcoord)))

/-- Two continuous frames with the model fibre `F` as their source differ by a continuous family
of automorphisms of `F`; `TauCeti.continuous_trans_symm_of_continuous_frame` allows any source. -/
private theorem continuous_trans_symm_of_continuous_frame_aux [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 F]
    [VectorBundle 𝕜 F E] {φ ψ : ∀ y, F ≃L[𝕜] E (f y)}
    (hφ : Continuous fun q : B × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2))
    (hψ : Continuous fun q : B × F ↦ TotalSpace.mk' F (f q.1) (ψ q.1 q.2)) :
    Continuous fun y ↦ (((φ y).trans (ψ y).symm : F ≃L[𝕜] F) : F →L[𝕜] F) :=
  continuous_clm_apply.2 fun v ↦
    continuous_symm_apply_of_continuous_frame hψ (hφ.comp (Continuous.prodMk_left v))

/-- **Two frames differ by a continuous family of automorphisms.** If `φ` and `ψ` are continuous
frames of a finite-rank vector bundle `E` along the same map `f`, with source a normed space `W`,
for instance the model fibre `F`, the transition `y ↦ (ψ y)⁻¹ ∘ φ y` is a continuous map into the
automorphisms of `W`. -/
theorem continuous_trans_symm_of_continuous_frame [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    [VectorBundle 𝕜 F E] {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    {φ ψ : ∀ y, W ≃L[𝕜] E (f y)}
    (hφ : Continuous fun q : B × W ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2))
    (hψ : Continuous fun q : B × W ↦ TotalSpace.mk' F (f q.1) (ψ q.1 q.2)) :
    Continuous fun y ↦ (((φ y).trans (ψ y).symm : W ≃L[𝕜] W) : W →L[𝕜] W) := by
  rcases isEmpty_or_nonempty B with hB | ⟨⟨y₀⟩⟩
  · exact continuous_of_discreteTopology
  -- Identify `W` with `F` through the fibre at `f y₀`, and transport both frames to source `F`.
  let ι : W ≃L[𝕜] F := (φ y₀).trans ((trivializationAt F E (f y₀)).continuousLinearEquivAt 𝕜
    (f y₀) (FiberBundle.mem_baseSet_trivializationAt' (f y₀)))
  have hι {χ : ∀ y, W ≃L[𝕜] E (f y)}
      (hχ : Continuous fun q : B × W ↦ TotalSpace.mk' F (f q.1) (χ q.1 q.2)) :
      Continuous fun q : B × F ↦ TotalSpace.mk' F (f q.1) ((ι.symm.trans (χ q.1)) q.2) :=
    hχ.comp (continuous_fst.prodMk (ι.symm.continuous.comp continuous_snd))
  refine (((continuous_const (y := (ι.symm : F →L[𝕜] W))).clm_comp
    (continuous_trans_symm_of_continuous_frame_aux (f := f) (φ := fun y ↦ ι.symm.trans (φ y))
      (ψ := fun y ↦ ι.symm.trans (ψ y)) (hι hφ) (hι hψ))).clm_comp
      (continuous_const (y := (ι : W →L[𝕜] F)))).congr fun y ↦ ?_
  ext v
  simp

/-- **Comparing a frame with a fixed one.** Let `φ` be a continuous frame of a finite-rank vector
bundle along `f`, with source a normed space `W`, and `ρ` a continuous self-map of the domain of
`f` along which `f` is constant at `x`. For every linear isomorphism `p : W ≃ E x`, the changes of
frame `A y = φ (ρ y)⁻¹ ∘ p` form a continuous family of automorphisms of `W`, with
`φ (ρ y) (A y v) = p v` in the total space. -/
theorem exists_continuous_frame_apply_eq_of_comp_eq_const [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 F] [VectorBundle 𝕜 F E] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace 𝕜 W] {φ : ∀ y, W ≃L[𝕜] E (f y)}
    (hφ : Continuous fun q : B × W ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2)) {ρ : B → B}
    (hρ : Continuous ρ) {x : X} (hx : ∀ y, f (ρ y) = x) (p : W ≃L[𝕜] E x) :
    ∃ A : B → W ≃L[𝕜] W, Continuous (fun y ↦ (A y : W →L[𝕜] W)) ∧
      ∀ y v, TotalSpace.mk' F (f (ρ y)) (φ (ρ y) (A y v)) = TotalSpace.mk' F x (p v) := by
  -- `p`, read as a frame along `f ∘ ρ`.
  let p' (y : B) : W ≃L[𝕜] E (f (ρ y)) := p.trans (fiberCast (hx y).symm)
  have hp' : Continuous fun q : B × W ↦ TotalSpace.mk' F (f (ρ q.1)) (p' q.1 q.2) := by
    simp only [p', ContinuousLinearEquiv.trans_apply, mk_fiberCast]
    exact (FiberBundle.continuous_totalSpaceMk F E x).comp (p.continuous.comp continuous_snd)
  refine ⟨fun y ↦ (p' y).trans (φ (ρ y)).symm,
    continuous_trans_symm_of_continuous_frame (f := f ∘ ρ) hp'
      (hφ.comp ((hρ.comp continuous_fst).prodMk continuous_snd)), fun y v ↦ ?_⟩
  simp [p']

/-- **Two frames continuous over a set differ there by a continuous family of automorphisms.**
The relative form of `TauCeti.continuous_trans_symm_of_continuous_frame`: if `φ` and `ψ` are
frames of a finite-rank vector bundle `E` along `f`, with source a normed space `W`, continuous on
the points of `U ×ˢ univ` for a set `U` of the domain of `f`, the transition
`y ↦ (ψ y)⁻¹ ∘ φ y` is continuous on `U`. -/
theorem continuousOn_trans_symm_of_continuousOn_frame [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    [VectorBundle 𝕜 F E] {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {U : Set B}
    {φ ψ : ∀ y, W ≃L[𝕜] E (f y)}
    (hφ : ContinuousOn (fun q : B × W ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2)) (U ×ˢ univ))
    (hψ : ContinuousOn (fun q : B × W ↦ TotalSpace.mk' F (f q.1) (ψ q.1 q.2)) (U ×ˢ univ)) :
    ContinuousOn (fun y ↦ (((φ y).trans (ψ y).symm : W ≃L[𝕜] W) : W →L[𝕜] W)) U := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_trans_symm_of_continuous_frame (f := fun y : U ↦ f y) (φ := fun y ↦ φ y)
    (ψ := fun y ↦ ψ y)
    (hφ.comp_continuous (continuous_subtypeVal.prodMap continuous_id) fun q ↦
      mk_mem_prod q.1.property (mem_univ _))
    (hψ.comp_continuous (continuous_subtypeVal.prodMap continuous_id) fun q ↦
      mk_mem_prod q.1.property (mem_univ _))

/-- **Transitions between frames along equal maps.** Let `φ` and `ψ` be continuous frames of a
finite-rank vector bundle along maps `f` and `g` that agree pointwise. Then `ψ y ∘ A y` is `φ y`,
as maps to the total space, for automorphisms `A y` of `F` that depend continuously on `y`. -/
theorem exists_continuous_transition_of_continuous_frame [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 F] [VectorBundle 𝕜 F E] {g : B → X} (hfg : ∀ y, f y = g y)
    {φ : ∀ y, F ≃L[𝕜] E (f y)} {ψ : ∀ y, F ≃L[𝕜] E (g y)}
    (hφ : Continuous fun q : B × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2))
    (hψ : Continuous fun q : B × F ↦ TotalSpace.mk' F (g q.1) (ψ q.1 q.2)) :
    ∃ A : B → F ≃L[𝕜] F, Continuous (fun y ↦ (A y : F →L[𝕜] F)) ∧
      ∀ y v, TotalSpace.mk' F (g y) (ψ y (A y v)) = TotalSpace.mk' F (f y) (φ y v) := by
  refine ⟨fun y ↦ (frameCast (hfg y) (φ y)).trans (ψ y).symm,
    continuous_trans_symm_of_continuous_frame
      (hφ.congr fun q ↦ (mk'_frameCast (hfg q.1) (φ q.1) q.2).symm) hψ, fun y v ↦ ?_⟩
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact mk'_frameCast _ _ v

/-- **Changes of frame are continuous.** Let `φ` and `ψ` be continuous frames of a finite-rank
vector bundle along maps `f` and `g`, and `k y` automorphisms of `F` with `φ y = ψ y ∘ k y` as maps
to the total space. Then `k` is continuous. -/
theorem continuous_transition_of_totalSpaceMk'_eq [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    [VectorBundle 𝕜 F E]
    {g : B → X} {φ : ∀ y, F ≃L[𝕜] E (f y)} {ψ : ∀ y, F ≃L[𝕜] E (g y)}
    (hφ : Continuous fun q : B × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2))
    (hψ : Continuous fun q : B × F ↦ TotalSpace.mk' F (g q.1) (ψ q.1 q.2)) {k : B → F ≃L[𝕜] F}
    (hk : ∀ y v, TotalSpace.mk' F (f y) (φ y v) = TotalSpace.mk' F (g y) (ψ y (k y v))) :
    Continuous fun y ↦ (k y : F →L[𝕜] F) := by
  obtain ⟨A, hA, hAφ⟩ := exists_continuous_transition_of_continuous_frame
    (fun y ↦ congrArg TotalSpace.proj (hk y 0)) hφ hψ
  -- The transition `A` is `k`, since `ψ y ∘ A y` and `ψ y ∘ k y` are both `φ y`.
  refine hA.congr fun y ↦ ?_
  rw [eq_of_frame_comp_totalSpaceMk'_eq (hAφ y) fun v ↦ (hk y v).symm]

/-- Along a continuous map `f` from a contractible paracompact R₁ space, a vector bundle `E` has a
frame `φ` in which the coordinates of every continuous lift of `f` to the total space are
continuous. The frame comes from a global linear trivialization of the pullback `f *ᵖ E`. -/
private theorem exists_continuous_frame_aux [NormedAlgebra ℝ 𝕜] [CompleteSpace F]
    [VectorBundle 𝕜 F E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul 𝕜 (E x)]
    [R1Space B] [ParacompactSpace B] [ContractibleSpace B] (hf : Continuous f) :
    ∃ φ : ∀ y, F ≃L[𝕜] E (f y),
      (Continuous fun q : B × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2)) ∧
        ∀ s : ∀ y, E (f y), (Continuous fun y ↦ TotalSpace.mk' F (f y) (s y)) →
          Continuous fun y ↦ (φ y).symm (s y) := by
  let g : C(B, X) := ⟨f, hf⟩
  have : ∀ y, IsTopologicalAddGroup ((g *ᵖ E) y) := fun y ↦
    inferInstanceAs (IsTopologicalAddGroup (E (f y)))
  have : ∀ y, ContinuousSMul 𝕜 ((g *ᵖ E) y) := fun y ↦
    inferInstanceAs (ContinuousSMul 𝕜 (E (f y)))
  obtain ⟨e, he, hbase⟩ :=
    exists_trivialization_baseSet_eq_univ_of_contractibleSpace 𝕜 F (g *ᵖ E)
  have hb (y : B) : y ∈ e.baseSet := hbase ▸ mem_univ y
  refine ⟨fun y ↦ (e.continuousLinearEquivAt 𝕜 y (hb y)).symm, ?_, fun s hs ↦ ?_⟩
  · have hsymm : Continuous fun q : B × F ↦ TotalSpace.mk' F q.1 (e.symm q.1 q.2) :=
      e.continuousOn_symm.comp_continuous continuous_id fun q ↦ ⟨hb q.1, mem_univ _⟩
    -- `Pullback.lift` and the inverse of `continuousLinearEquivAt` are the identity on fibres.
    exact (Pullback.continuous_lift F E g).comp hsymm
  -- The lift `s`, read in the pullback, is continuous, so its coordinate in `e` is continuous.
  have hlift : Continuous fun y ↦ (TotalSpace.mk' F y (s y) : TotalSpace F (g *ᵖ E)) :=
    (inducing_pullbackTotalSpaceEmbedding F E g).continuous_iff.2 (continuous_id.prodMk hs)
  refine (continuous_snd.comp_continuousOn e.continuousOn).comp_continuous hlift
    (fun y ↦ e.mem_source.2 (hb y)) |>.congr fun y ↦ ?_
  -- `(φ y).symm` is `continuousLinearEquivAt`, which reads a point of the source in `e`.
  exact (e.continuousLinearEquivAt_apply' (R := 𝕜) _ (e.mem_source.2 (hb y))).symm

/-- **Frames over contractible spaces.** Along every continuous map `f` from a contractible
paracompact R₁ space, for instance a cube, a vector bundle `E` has a frame: linear isomorphisms
`φ y : F ≃ E (f y)` depending continuously on `y`. This is the triviality of the pullback bundle
`f *ᵖ E`. -/
theorem exists_continuous_frame [NormedAlgebra ℝ 𝕜] [CompleteSpace F] [VectorBundle 𝕜 F E]
    [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul 𝕜 (E x)]
    [R1Space B] [ParacompactSpace B] [ContractibleSpace B] (hf : Continuous f) :
    ∃ φ : ∀ y, F ≃L[𝕜] E (f y),
      Continuous fun q : B × F ↦ TotalSpace.mk' F (f q.1) (φ q.1 q.2) :=
  let ⟨φ, hφ, _⟩ := exists_continuous_frame_aux (𝕜 := 𝕜) (F := F) (E := E) hf
  ⟨φ, hφ⟩

/-- **Coordinates of a map to the total space.** A continuous map `s` from a contractible
paracompact R₁ space to the total space of a vector bundle has a continuous coordinate `c` in a
continuous frame `φ` along its projection: `s y = φ y (c y)`. -/
theorem exists_continuous_frame_coordinate [NormedAlgebra ℝ 𝕜] [CompleteSpace F]
    [VectorBundle 𝕜 F E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul 𝕜 (E x)]
    [R1Space B] [ParacompactSpace B] [ContractibleSpace B] (s : C(B, TotalSpace F E)) :
    ∃ (φ : ∀ y, F ≃L[𝕜] E (s y).proj) (c : C(B, F)),
      (Continuous fun q : B × F ↦ TotalSpace.mk' F (s q.1).proj (φ q.1 q.2)) ∧
        ∀ y, TotalSpace.mk' F (s y).proj (φ y (c y)) = s y := by
  obtain ⟨φ, hφ, hc⟩ := exists_continuous_frame_aux (𝕜 := 𝕜) (F := F) (E := E)
    ((FiberBundle.continuous_proj F E).comp s.continuous)
  exact ⟨φ, ⟨fun y ↦ (φ y).symm (s y).snd, hc _ s.continuous⟩, hφ, fun y ↦ by simp⟩

/-- **A nowhere-zero section along a map.** A vector bundle with nontrivial model fibre has a
continuous nowhere-zero section along every continuous map from a contractible paracompact R₁
space: the image of a fixed nonzero vector of the model fibre under a continuous frame. -/
theorem exists_continuous_ne_zero_along [NormedAlgebra ℝ 𝕜] [CompleteSpace F] [Nontrivial F]
    [VectorBundle 𝕜 F E] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul 𝕜 (E x)]
    [R1Space B] [ParacompactSpace B] [ContractibleSpace B] (hf : Continuous f) :
    ∃ w : ∀ y, E (f y), (Continuous fun y ↦ TotalSpace.mk' F (f y) (w y)) ∧ ∀ y, w y ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_continuous_frame (𝕜 := 𝕜) (F := F) (E := E) hf
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  exact ⟨fun y ↦ φ y v₀, hφ.comp (continuous_id.prodMk continuous_const),
    fun y h ↦ hv₀ ((φ y).map_eq_zero_iff.1 h)⟩

end Frame

section Riemannian

variable {B : Type*} [TopologicalSpace B] [R1Space B] [ParacompactSpace B] [ContractibleSpace B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

variable (F E) in
/-- **Orthonormal trivializations over contractible bases.** A finite-rank real vector bundle with
a continuous fibre metric over a contractible paracompact R₁ space has a linear trivialization
over the whole base which is isometric on every fibre. -/
theorem exists_orthonormal_trivialization_baseSet_eq_univ_of_contractibleSpace :
    ∃ e : Trivialization F (π F E), e.IsLinear ℝ ∧ e.baseSet = univ ∧
      ∀ (b : B) (v : E b), ‖(e ⟨b, v⟩).2‖ = ‖v‖ := by
  obtain ⟨e, _, he⟩ := exists_trivialization_baseSet_eq_univ_of_contractibleSpace ℝ F E
  refine ⟨e.orthonormal (stdOrthonormalBasis ℝ F), inferInstance, by simp [he], fun b v ↦ ?_⟩
  have hb : b ∈ e.baseSet := he ▸ mem_univ b
  simp [hb]

variable (F E) in
/-- **A bundle over a contractible base is a product.** A finite-rank real vector bundle with a
continuous fibre metric over a contractible paracompact R₁ space `B` is homeomorphic to `B × F` by
a map covering the identity of `B` which is a linear isometry `E b ≃ₗᵢ[ℝ] F` on each fibre. -/
theorem exists_homeomorph_prod_of_contractibleSpace :
    ∃ (h : TotalSpace F E ≃ₜ B × F) (L : ∀ b, E b ≃ₗᵢ[ℝ] F),
      ∀ (b : B) (v : E b), h ⟨b, v⟩ = (b, L b v) := by
  obtain ⟨e, _, he, hiso⟩ :=
    exists_orthonormal_trivialization_baseSet_eq_univ_of_contractibleSpace F E
  let L : ∀ b, E b ≃ₗᵢ[ℝ] F := fun b ↦
    { toLinearEquiv := e.linearEquivAt ℝ b (he ▸ mem_univ b)
      norm_map' := hiso b }
  refine ⟨e.toHomeomorphOfBaseSetEqUniv he, L, fun b v ↦ ?_⟩
  rw [Trivialization.coe_toHomeomorphOfBaseSetEqUniv]
  exact e.apply_eq_prod_continuousLinearEquivAt ℝ b (he ▸ mem_univ b) v

end Riemannian

section Disc

variable {B : Type u} [TopologicalSpace B] [R1Space B] [ParacompactSpace B] [ContractibleSpace B]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type u} [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

variable (F E) in
/-- **Disc bundles over contractible bases are products.** For a finite-rank real vector bundle
with a continuous fibre metric over a contractible paracompact R₁ space `B`, the unit disc bundle
`D(E)` is homeomorphic to `B × D(F)`, the product with the closed unit ball of `F`, by a map
covering the identity of `B` which is a linear isometry `L b : E b ≃ₗᵢ[ℝ] F` on each fibre. It
carries the unit sphere bundle `S(E)` onto `B × S(F)`. -/
theorem exists_homeomorph_discBundle_prod_closedBall_of_contractibleSpace :
    ∃ (h : discBundle F E ≃ₜ B × closedBall (0 : F) 1) (L : ∀ b, E b ≃ₗᵢ[ℝ] F),
      (∀ v : discBundle F E,
        (h v).1 = (v : TotalSpace F E).proj ∧ ((h v).2 : F) = L _ (v : TotalSpace F E).snd) ∧
      ∀ v : discBundle F E,
        (v : TotalSpace F E) ∈ sphereBundle F E ↔ ((h v).2 : F) ∈ sphere (0 : F) 1 := by
  obtain ⟨h, L, hL⟩ := exists_homeomorph_prod_of_contractibleSpace F E
  have hdisc : discBundle F E = h ⁻¹' (univ ×ˢ closedBall 0 1) := by
    ext ⟨b, v⟩
    simp [hL]
  let k : discBundle F E ≃ₜ B × closedBall (0 : F) 1 :=
    ((h.sets hdisc).trans (Homeomorph.Set.prod _ _)).trans
      ((Homeomorph.Set.univ B).prodCongr (Homeomorph.refl _))
  have hk (v : discBundle F E) :
      (k v).1 = (v : TotalSpace F E).proj ∧ ((k v).2 : F) = L _ (v : TotalSpace F E).snd := by
    obtain ⟨⟨b, w⟩, hw⟩ := v
    simp [k, Homeomorph.Set.prod_apply _ _ (h.sets hdisc ⟨⟨b, w⟩, hw⟩), hL]
  refine ⟨k, L, hk, fun v ↦ ?_⟩
  rw [mem_sphereBundle, (hk v).2, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]

end Disc

section Frame

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {E : B → Type*} [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace 𝕜 (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContinuousFiberNorm F E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  {Y : Type*} [TopologicalSpace Y] [R1Space Y] [ParacompactSpace Y] [ContractibleSpace Y]

variable (F E) in
/-- **Orthonormal frames along a map out of a contractible space.** Let `E` be a vector bundle over
`𝕜 = ℝ` or `ℂ` with finite-dimensional model fibre `F` and fibre inner products whose norm is
continuous on the total space, and let `V` be an inner product space of the dimension of `F`. Every
continuous map `g` from a contractible paracompact R₁ space `Y` to the base lifts to a continuous
map into the orthonormal frame bundle: a continuous family of orthonormal frames
`V ≃ₗᵢ[𝕜] E (g y)`. -/
theorem exists_orthonormalFrameBundle_lift_of_contractibleSpace
    (h : Module.finrank 𝕜 V = Module.finrank 𝕜 F) (g : C(Y, B)) :
    ∃ s : C(Y, OrthonormalFrameBundle 𝕜 F E V), ∀ y, (s y).proj = g y := by
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  -- The pullback of `E` to the contractible space `Y` has a trivialization over all of `Y`.
  obtain ⟨e, he, hbase⟩ :=
    exists_trivialization_baseSet_eq_univ_of_contractibleSpace 𝕜 F ((g : Y → B) *ᵖ E)
  have hY (y : Y) : y ∈ e.baseSet := hbase ▸ mem_univ y
  -- Its Gram–Schmidt orthonormal frame, read as a frame of `E` along `g`.
  let c := Module.finBasisOfFinrankEq 𝕜 F h.symm
  let o := stdOrthonormalBasis 𝕜 V
  exact ⟨⟨fun y ↦ OrthonormalFrameBundle.pullbackLift g ⟨y, e.orthonormalFrame c o ⟨y, hY y⟩⟩,
    (OrthonormalFrameBundle.continuous_pullbackLift g).comp
      ((e.continuous_orthonormalFrame c o).comp (continuous_id.subtype_mk hY))⟩,
    fun _ ↦ OrthonormalFrameBundle.proj_pullbackLift _ _⟩

end Frame

end TauCeti
