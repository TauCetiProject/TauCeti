/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.TwoDim
public import TauCeti.Topology.VectorBundle.Complex.EulerClass
public import TauCeti.Topology.VectorBundle.Complex.Pullback
public import TauCeti.Topology.VectorBundle.Orientation.OrientedFrame
public import TauCeti.Topology.VectorBundle.Riemannian.Existence
public import TauCeti.Topology.VectorBundle.Riemannian.WithFiberMetric

/-!
# Complex structures on oriented Euclidean plane bundles

The positive quarter turn of each fibre is continuous in local positive orthonormal
frames. It defines a complex line on the original real plane bundle. Its complex
orientation is the given orientation of the plane bundle.

## References

* D. Husemoller, *Fibre Bundles*, third edition, Chapter 5, §7.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, §14.
-/

public section

noncomputable section

open Bundle Filter Module Set
open scoped Bundle Topology

namespace TauCeti.Bundle.ContinuousComplexStructure

variable {B F : Type*} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*}

section Euclidean

variable [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

variable (hF : finrank ℝ F = 2) (o : VectorBundleOrientation F E (Fin 2))

/-- The positive quarter turn of a fibre of an oriented Euclidean plane bundle. -/
def fibreQuarterTurn (b : B) : E b ≃ₗᵢ[ℝ] E b :=
  let : Fact (finrank ℝ (E b) = 2) := ⟨(VectorBundle.finrank_eq ℝ F E b).trans hF⟩
  (o b).rightAngleRotation

private theorem totalSpaceMk_quarterTurn_in_frame
    (p : OrthonormalFrameBundle ℝ F E ℂ) (hp : p ∈ OrthonormalFrameBundle.orientedFrames o
      Complex.orientation) (v : TotalSpace F E) (h : p.proj = v.proj) :
    (⟨p.proj, p.frame (Complex.I * p.frame.symm (h.symm ▸ v.snd))⟩ : TotalSpace F E) =
      ⟨v.proj, fibreQuarterTurn hF o v.proj v.snd⟩ := by
  obtain ⟨b, x⟩ := v
  change p.proj = b at h
  subst b
  let : Fact (finrank ℝ (E p.proj) = 2) := ⟨(VectorBundle.finrank_eq ℝ F E p.proj).trans hF⟩
  let : Fact (finrank ℝ ℂ = 2) := Complex.finrank_real_complex_fact
  have hor := OrthonormalFrameBundle.mem_orientedFrames_iff.mp hp
  congr 1
  exact ((hor ▸ Complex.orientation.rightAngleRotation_map p.frame x).trans
    (by rw [Complex.rightAngleRotation])).symm

/-- The fibrewise quarter turn is continuous on the original total space. -/
theorem continuous_fibreQuarterTurn [ContinuousFiberNorm F E] :
    Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F v.proj
      (fibreQuarterTurn hF o v.proj v.snd) := by
  refine continuous_iff_continuousAt.2 fun v₀ ↦ ?_
  let : Fact (Fintype.card (Fin 2) = finrank ℝ ℂ) := ⟨by simp [Complex.finrank_real_complex]⟩
  obtain ⟨t, hv₀, _⟩ := OrthonormalFrameBundle.exists_trivialization_orientedFrames
    o Complex.orientation (by simpa using hF.symm) v₀.proj
  let U : Set (TotalSpace F E) := TotalSpace.proj ⁻¹' t.baseSet
  have hU : U ∈ 𝓝 v₀ := (t.open_baseSet.preimage (FiberBundle.continuous_proj F E)).mem_nhds hv₀
  refine ContinuousOn.continuousAt ?_ hU
  rw [continuousOn_iff_continuous_domRestrict]
  let p : U → OrthonormalFrameBundle.orientedFrames o Complex.orientation :=
    fun v ↦ t.toOpenPartialHomeomorph.symm (v.val.proj, 1)
  have hp : Continuous p := t.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
    (((FiberBundle.continuous_proj F E).comp continuous_subtypeVal).prodMk continuous_const)
    (fun v ↦ t.mem_target.2 v.property)
  let q : U → OrthonormalFrameBundle ℝ F E ℂ := fun v ↦ (p v).val
  have hq : Continuous q := continuous_subtypeVal.comp hp
  have hproj (v : U) : (q v).proj = v.val.proj := t.proj_symm_apply' v.property
  let w (v : U) : E (q v).proj := (hproj v).symm ▸ v.val.snd
  have hw : Continuous fun v : U ↦ (⟨(q v).proj, w v⟩ : TotalSpace F E) :=
    continuous_subtypeVal.congr fun v ↦ by
      have hcast (b : B) (h : b = v.val.proj) :
          v.val = (⟨b, h.symm ▸ v.val.snd⟩ : TotalSpace F E) := by
        subst b
        rfl
      exact hcast _ (hproj v)
  have hcoords : Continuous fun v : U ↦ (q v).frame.symm (w v) :=
    continuousOn_univ.1 (OrthonormalFrameBundle.continuousOn_frame_symm_apply
      hq.continuousOn hw.continuousOn)
  refine (OrthonormalFrameBundle.continuous_totalSpaceMk_frame_apply.comp
    (hq.prodMk (continuous_const (y := Complex.I).mul hcoords))).congr fun v ↦ ?_
  exact totalSpaceMk_quarterTurn_in_frame hF o (q v) (p v).property v.val (hproj v)

/-- The complex structure of a continuously metrized oriented real plane bundle. -/
def ofOrientedEuclideanPlane [ContinuousFiberNorm F E] : ContinuousComplexStructure F E :=
  let : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by rw [hF]; decide)
  ofContinuous (fun b ↦ (fibreQuarterTurn hF o b).toContinuousLinearEquiv.toContinuousLinearMap)
    (continuous_fibreQuarterTurn hF o) fun b v ↦ by
      let : Fact (finrank ℝ (E b) = 2) := ⟨(VectorBundle.finrank_eq ℝ F E b).trans hF⟩
      exact (o b).rightAngleRotation_rightAngleRotation v

@[simp]
theorem ofOrientedEuclideanPlane_apply [ContinuousFiberNorm F E] (b : B) (v : E b) :
    ofOrientedEuclideanPlane hF o b v = fibreQuarterTurn hF o b v := by
  let : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by rw [hF]; decide)
  unfold ofOrientedEuclideanPlane
  exact ofContinuous_apply _ _ _ b v

/-- In any positive orthonormal basis, the quarter turn sends the first vector to the second. -/
theorem fibreQuarterTurn_basis_zero {b : B} {e : OrthonormalBasis (Fin 2) ℝ (E b)}
    (he : e.toBasis.orientation = o b) : fibreQuarterTurn hF o b (e 0) = e 1 :=
  let : Fact (finrank ℝ (E b) = 2) := ⟨(VectorBundle.finrank_eq ℝ F E b).trans hF⟩
  (o b).rightAngleRotation_basis_zero he

/-- In any positive orthonormal basis, the quarter turn sends the second vector to the negative of
the first. -/
theorem fibreQuarterTurn_basis_one {b : B} {e : OrthonormalBasis (Fin 2) ℝ (E b)}
    (he : e.toBasis.orientation = o b) : fibreQuarterTurn hF o b (e 1) = -e 0 :=
  let : Fact (finrank ℝ (E b) = 2) := ⟨(VectorBundle.finrank_eq ℝ F E b).trans hF⟩
  (o b).rightAngleRotation_basis_one he

/-- The fibre rotations are intertwined by an orientation-preserving isometry. -/
theorem fibreQuarterTurn_intertwines {B' F' : Type*} [TopologicalSpace B']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : B' → Type*}
    [∀ b, NormedAddCommGroup (E' b)] [∀ b, InnerProductSpace ℝ (E' b)]
    [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E']
    (hF' : finrank ℝ F' = 2) (o' : VectorBundleOrientation F' E' (Fin 2))
    {b : B} {b' : B'} (e : E b ≃ₗᵢ[ℝ] E' b')
    (he : Orientation.map (Fin 2) e.toLinearEquiv (o b) = o' b') (v : E b) :
    e (fibreQuarterTurn hF o b v) = fibreQuarterTurn hF' o' b' (e v) := by
  let : Fact (finrank ℝ (E b) = 2) := ⟨(VectorBundle.finrank_eq ℝ F E b).trans hF⟩
  let : Fact (finrank ℝ (E' b') = 2) := ⟨(VectorBundle.finrank_eq ℝ F' E' b').trans hF'⟩
  change e ((o b).rightAngleRotation v) = (o' b').rightAngleRotation (e v)
  rw [← he, Orientation.rightAngleRotation_map, e.symm_apply_apply]

/-- Reversing the given orientation negates the complex structure. -/
@[simp]
theorem ofOrientedEuclideanPlane_neg [ContinuousFiberNorm F E] :
    ofOrientedEuclideanPlane hF (-o) = -ofOrientedEuclideanPlane hF o := by
  apply ContinuousComplexStructure.ext
  intro b v
  rw [neg_apply, ofOrientedEuclideanPlane_apply, ofOrientedEuclideanPlane_apply]
  let : Fact (finrank ℝ (E b) = 2) := ⟨(VectorBundle.finrank_eq ℝ F E b).trans hF⟩
  exact (o b).rightAngleRotation_neg_orientation v

/-- Pulling back the orientation and the fibre inner products pulls back the complex structure. -/
theorem ofOrientedEuclideanPlane_pullback [ContinuousFiberNorm F E]
    {X : Type*} [TopologicalSpace X] (f : C(X, B)) :
    ofOrientedEuclideanPlane hF (o.pullback f) = (ofOrientedEuclideanPlane hF o).pullback f := by
  apply ContinuousComplexStructure.ext
  intro x v
  rw [pullback_apply, ofOrientedEuclideanPlane_apply]
  change fibreQuarterTurn hF (o.pullback f) x v = ofOrientedEuclideanPlane hF o (f x) v
  simp only [fibreQuarterTurn, VectorBundleOrientation.pullback_apply]
  exact (ofOrientedEuclideanPlane_apply hF o (f x) (show E (f x) from v)).symm

/-- The complex orientation of the positive quarter turn is the original bundle orientation. -/
theorem ofOrientedEuclideanPlane_orientation
    [ContinuousFiberNorm F E] [FiniteDimensional ℝ F] :
    (ofOrientedEuclideanPlane hF o).orientation hF = o := by
  apply VectorBundleOrientation.ext
  intro b
  have hd := (VectorBundle.finrank_eq ℝ F E b).trans hF
  let e := (o b).finOrthonormalBasis (by decide) hd
  have he : e.toBasis.orientation = o b := Orientation.finOrthonormalBasis_orientation _ _ _
  rw [orientation_apply]
  let : FiniteDimensional ℝ (E b) := VectorBundle.finiteDimensional ℝ F E b
  have h (i : Fin 1) :
      e.toBasis ⟨2 * i.val + 1, by omega⟩ =
        (ofOrientedEuclideanPlane hF o).almostComplexStructureAt b
          (e.toBasis ⟨2 * i.val, by omega⟩) := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [almostComplexStructureAt_apply, ofOrientedEuclideanPlane_apply]
    exact (fibreQuarterTurn_basis_zero hF o he).symm
  let J := (ofOrientedEuclideanPlane hF o).almostComplexStructureAt b
  exact (J.orientation_eq_basis_orientation h hd).trans he

/-- For every nonzero vector, the ordered basis consisting of it and its quarter turn is
positive. -/
theorem basis_quarterTurn_orientation {b : B} (v : E b) (hv : v ≠ 0) :
    let : Fact (finrank ℝ (E b) = 2) := ⟨(VectorBundle.finrank_eq ℝ F E b).trans hF⟩
    ((o b).basisRightAngleRotation v hv).orientation = o b := by
  have hd := (VectorBundle.finrank_eq ℝ F E b).trans hF
  let : Fact (finrank ℝ (E b) = 2) := ⟨hd⟩
  let e := (o b).finOrthonormalBasis (by decide) hd
  have he : e.toBasis.orientation = o b := Orientation.finOrthonormalBasis_orientation _ _ _
  let a := (o b).basisRightAngleRotation v hv
  change a.orientation = o b
  symm
  rw [← he, Basis.orientation_eq_iff_det_pos, ← (o b).volumeForm_robust e he]
  change 0 < (o b).volumeForm ⇑((o b).basisRightAngleRotation v hv)
  rw [Orientation.coe_basisRightAngleRotation, ← Orientation.areaForm_to_volumeForm,
    Orientation.areaForm_rightAngleRotation_right]
  exact real_inner_self_pos.2 hv

end Euclidean

/-- The usual orientation and real inner product on the trivial complex line give multiplication
by `Complex.I`. -/
theorem ofOrientedEuclideanPlane_trivial_complex (b : B) (v : ℂ) :
    ofOrientedEuclideanPlane Complex.finrank_real_complex
      (VectorBundleOrientation.trivial B Complex.orientation) b v = Complex.I * v := by
  rw [ofOrientedEuclideanPlane_apply]
  simp only [fibreQuarterTurn, VectorBundleOrientation.trivial_apply, Complex.rightAngleRotation]

section Metric

variable [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousSMul ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

variable (hF : finrank ℝ F = 2) (o : VectorBundleOrientation F E (Fin 2))
  (g : ContinuousRiemannianMetric F E)

/-- Build the complex structure on an ordinary real bundle from a chosen continuous metric.
The metric is used through `WithFiberMetric` on the same fibres and total space. -/
def ofOrientedPlane : ContinuousComplexStructure F E := by
  letI : FiberBundle F (WithFiberMetric g) := WithFiberMetric.instFiberBundle g
  letI : VectorBundle ℝ F (WithFiberMetric g) := WithFiberMetric.instVectorBundleReal g
  let J : ContinuousComplexStructure F (WithFiberMetric g) :=
    ofOrientedEuclideanPlane (E := WithFiberMetric g) hF o
  exact J

/-- The original-fibre formula is the quarter turn for the chosen metric, transported
by the real-linear identity. -/
theorem ofOrientedPlane_apply (b : B) (v : E b) :
    ofOrientedPlane hF o g b v =
      @fibreQuarterTurn B F _ _ _ (WithFiberMetric g) _ _
        (WithFiberMetric.instTopologicalSpaceTotalSpace g) (WithFiberMetric.instFiberBundle g)
        (WithFiberMetric.instVectorBundleReal g) hF o b v :=
  @ofOrientedEuclideanPlane_apply B F _ _ _ (WithFiberMetric g) _ _
    (WithFiberMetric.instTopologicalSpaceTotalSpace g) (WithFiberMetric.instFiberBundle g)
    (WithFiberMetric.instVectorBundleReal g) hF o _ b v

/-- Pull back a chosen metric on an ordinary real bundle by evaluating it at the image point. -/
def _root_.Bundle.ContinuousRiemannianMetric.pullback
    {X : Type*} [TopologicalSpace X] (f : C(X, B)) :
    ContinuousRiemannianMetric F ((⇑f) *ᵖ E) where
  inner x := g.inner (f x)
  symm x := g.symm (f x)
  pos x := g.pos (f x)
  isVonNBounded x := g.isVonNBounded (f x)
  continuous := by
    refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
    have hc := (g.continuous.continuousAt (x := f x₀)).comp f.continuous.continuousAt
    rw [continuousAt_hom_bundle] at hc ⊢
    refine ⟨continuousAt_id, hc.2.congr ?_⟩
    have hmem := (trivializationAt F E (f x₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' (f x₀))
    filter_upwards [f.continuous.continuousAt.preimage_mem_nhds hmem] with x hx
    exact (ContinuousLinearMap.inCoordinates_pullback_of_mem₂ f x₀ x (g.inner (f x)) hx hx).symm

private def pullbackMetricIsometry {X : Type*} [TopologicalSpace X] (f : C(X, B)) (x : X) :
    WithFiberMetric (g.pullback f) x ≃ₗᵢ[ℝ] WithFiberMetric g (f x) where
  toLinearEquiv := LinearEquiv.refl ℝ (E (f x))
  norm_map' v := by
    let w : WithFiberMetric g (f x) := v
    have h := WithFiberMetric.inner_eq g (f x) w w
    have h' := WithFiberMetric.inner_eq (g.pullback f) x v v
    exact (norm_eq_sqrt_real_inner w).trans
      ((congrArg Real.sqrt (h.trans h'.symm)).trans (norm_eq_sqrt_real_inner v).symm)

/-- The complex structure built from a chosen metric commutes with pullback of the
orientation and the metric. -/
theorem ofOrientedPlane_pullback {X : Type*} [TopologicalSpace X] (f : C(X, B)) :
    ofOrientedPlane hF (o.pullback f) (g.pullback f) = (ofOrientedPlane hF o g).pullback f := by
  apply ContinuousComplexStructure.ext
  intro x v
  rw [pullback_apply]
  change ofOrientedPlane hF (o.pullback f) (g.pullback f) x v =
    ofOrientedPlane hF o g (f x) v
  let v' : E (f x) := v
  have h := ofOrientedPlane_apply hF o g (f x) v'
  rw [ofOrientedPlane_apply]
  refine Eq.trans ?_ h.symm
  simp only [fibreQuarterTurn]
  let e := pullbackMetricIsometry g f x
  let oX : Orientation ℝ (WithFiberMetric (g.pullback f) x) (Fin 2) := (o.pullback f) x
  let oB : Orientation ℝ (WithFiberMetric g (f x)) (Fin 2) := o (f x)
  have ho : Orientation.map (Fin 2) e.toLinearEquiv oX = oB := by
    change Orientation.map (Fin 2) (LinearEquiv.refl ℝ (E (f x))) ((o.pullback f) x) = o (f x)
    rw [Orientation.map_refl]
    exact VectorBundleOrientation.pullback_apply f o x
  let : Fact (finrank ℝ (WithFiberMetric g (f x)) = 2) :=
    ⟨(VectorBundle.finrank_eq ℝ F E (f x)).trans hF⟩
  let : Fact (finrank ℝ (WithFiberMetric (g.pullback f) x) = 2) :=
    ⟨(VectorBundle.finrank_eq ℝ F E (f x)).trans hF⟩
  let u : WithFiberMetric (g.pullback f) x := v
  have hrot := oX.rightAngleRotation_map e (e u)
  rw [ho, e.symm_apply_apply] at hrot
  exact hrot.symm

include hF o in
/-- The native construction of metrics gives a complex structure on an oriented plane bundle
over a normal paracompact base. -/
theorem nonempty_of_orientedPlane [NormalSpace B] [ParacompactSpace B] :
    Nonempty (ContinuousComplexStructure F E) := by
  let : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by rw [hF]; decide)
  obtain ⟨g⟩ := nonempty_continuousRiemannianMetric (F := F) (E := E)
  exact ⟨ofOrientedPlane hF o g⟩

/-- Reversing the orientation negates the complex structure on the original real bundle. -/
@[simp]
theorem ofOrientedPlane_neg : ofOrientedPlane hF (-o) g = -ofOrientedPlane hF o g :=
  @ofOrientedEuclideanPlane_neg B F _ _ _ (WithFiberMetric g) _ _
    (WithFiberMetric.instTopologicalSpaceTotalSpace g) (WithFiberMetric.instFiberBundle g)
    (WithFiberMetric.instVectorBundleReal g) hF o _

/-- The complex orientation on the original real bundle is the supplied orientation. -/
@[simp]
theorem ofOrientedPlane_orientation [FiniteDimensional ℝ F] :
    (ofOrientedPlane hF o g).orientation hF = o :=
  @ofOrientedEuclideanPlane_orientation B F _ _ _ (WithFiberMetric g) _ _
    (WithFiberMetric.instTopologicalSpaceTotalSpace g) (WithFiberMetric.instFiberBundle g)
    (WithFiberMetric.instVectorBundleReal g) hF o _ _

variable [FiniteDimensional ℝ F]

/-- The identity on the underlying real fibres induces the comparison homeomorphism
from the complex line's total space to the original real total space. -/
def orientedPlaneTotalSpaceHomeomorph :
    let : Fact (finrank ℝ F = 2 * finrank ℂ ℂ) := ⟨by simp [hF]⟩
    TotalSpace ℂ (ofOrientedPlane hF o g).Fiber ≃ₜ TotalSpace F E := by
  let : Fact (finrank ℝ F = 2 * finrank ℂ ℂ) := ⟨by simp [hF]⟩
  exact (ofOrientedPlane hF o g).totalSpaceHomeomorph ℂ

@[simp]
theorem orientedPlaneTotalSpaceHomeomorph_apply :
    let : Fact (finrank ℝ F = 2 * finrank ℂ ℂ) := ⟨by simp [hF]⟩
    ∀ p : TotalSpace ℂ (ofOrientedPlane hF o g).Fiber,
      orientedPlaneTotalSpaceHomeomorph hF o g p =
        ⟨p.proj, (ofOrientedPlane hF o g).fiberEquiv p.proj p.snd⟩ := by
  let : Fact (finrank ℝ F = 2 * finrank ℂ ℂ) := ⟨by simp [hF]⟩
  exact (ofOrientedPlane hF o g).totalSpaceHomeomorph_apply ℂ

@[simp]
theorem orientedPlaneTotalSpaceHomeomorph_symm_apply :
    let : Fact (finrank ℝ F = 2 * finrank ℂ ℂ) := ⟨by simp [hF]⟩
    ∀ p : TotalSpace F E,
      (orientedPlaneTotalSpaceHomeomorph hF o g).symm p =
        ⟨p.proj, ((ofOrientedPlane hF o g).fiberEquiv p.proj).symm p.snd⟩ := by
  let : Fact (finrank ℝ F = 2 * finrank ℂ ℂ) := ⟨by simp [hF]⟩
  exact (ofOrientedPlane hF o g).totalSpaceHomeomorph_symm_apply ℂ

end Metric

section IntegralClasses

variable {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type}
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousSMul ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  (hF : finrank ℝ F = 2) (o : VectorBundleOrientation F E (Fin 2))
  (g : ContinuousRiemannianMetric F E)

/-- The first Chern class of the complex line is the integral Euler class of the original
oriented real plane bundle. -/
theorem firstChernClass_ofOrientedPlane :
    let : Fact (finrank ℝ F = 2 * finrank ℂ ℂ) := ⟨by simp [hF]⟩
    firstChernClass ℂ (ofOrientedPlane hF o g).Fiber = o.eulerClass hF := by
  let : Fact (finrank ℝ F = 2 * finrank ℂ ℂ) := ⟨by simp [hF]⟩
  dsimp only
  rw [(ofOrientedPlane hF o g).firstChernClass_fiber_eq_eulerClass ℂ hF,
    ofOrientedPlane_orientation]

end IntegralClasses

end TauCeti.Bundle.ContinuousComplexStructure
