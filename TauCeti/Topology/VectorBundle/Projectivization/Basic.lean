/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic
public import TauCeti.Analysis.Normed.Operator.BoundedLinearMaps
public import TauCeti.LinearAlgebra.Projectivization.Action
public import TauCeti.Topology.Algebra.Projectivization.Action
public import TauCeti.Topology.FiberBundle.Associated.Section
public import TauCeti.Topology.FiberBundle.Proper
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Principal
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian

/-!
# The projectivization of a Hermitian vector bundle

Let `E → B` be a vector bundle over `𝕜 = ℝ` or `ℂ` with finite-dimensional model fibre `F` and
fibre inner products with continuous norm, and let `V` be an inner product space of the dimension
of `F`. The *projectivization* `TauCeti.ProjectiveBundle 𝕜 F E V` of `E` is the bundle associated
with the orthonormal frame bundle `TauCeti.OrthonormalFrameBundle.Fiber 𝕜 F E V` and the action of
the unitary group `unitary (V →L[𝕜] V)` on the projective space `ℙ 𝕜 V` by moving lines. Its points
over `b` are the classes `[φ, ℓ]` of an orthonormal frame `φ : V ≃ₗᵢ[𝕜] E b` and a line `ℓ` of
`V`, and `[φ, ℓ]` is identified with the line `φ ℓ` of `E b`
(`TauCeti.ProjectiveBundle.fiberHomeomorph`), independently of the frame
(`TauCeti.ProjectiveBundle.fiberHomeomorph_mk`). So the fibre over `b` is the projective space
`ℙ 𝕜 (E b)`. As an associated bundle it is a fibre bundle with model fibre `ℙ 𝕜 V`. For `𝕜 = ℂ`
this is the complex projective bundle `P(E)` of lines of a Hermitian bundle, a `ℂℙⁿ⁻¹`-bundle;
for `𝕜 = ℝ` it is the real projective bundle of a Riemannian bundle.

Each point `y` of `P(E)` carries its *tautological line*
`TauCeti.ProjectiveBundle.tautologicalLine y`, the line of `E` over the base point of `y` that `y`
represents. The pairs of a point `y` and a vector of its tautological line form the subset
`TauCeti.ProjectiveBundle.tautologicalLineSet` of `P(E) × E`, closed when the base is Hausdorff
(`TauCeti.ProjectiveBundle.isClosed_tautologicalLineSet`). In a chart of `P(E)` the tautological
line is read off the coordinate in `ℙ 𝕜 V` through the Gram–Schmidt frame of the chart
(`TauCeti.ProjectiveBundle.fiberHomeomorph_eq_mapProjectivization_trivializationAt_snd`,
`TauCeti.ProjectiveBundle.tautologicalLine_eq_map_trivializationAt_snd`).

The fibre `ℙ 𝕜 V` is compact, so the projection of `P(E)` is proper and `P(E)` is compact over a
compact base (`FiberBundle.compactSpace_totalSpace`). In rank one each fibre is a single point and
the projection is a homeomorphism (`TauCeti.ProjectiveBundle.projHomeomorphOfFinrankEqOne`). The
projectivization of the trivial bundle `B × V` is the product `B × ℙ 𝕜 V`
(`TauCeti.ProjectiveBundle.trivialHomeomorph`).

## Main definitions

* `TauCeti.ProjectiveBundle 𝕜 F E V`: the projectivization `P(E)`, with model fibre `ℙ 𝕜 V`.
* `TauCeti.ProjectiveBundle.fiberHomeomorph b`: the fibre of `P(E)` over `b` is `ℙ 𝕜 (E b)`.
* `TauCeti.ProjectiveBundle.tautologicalLine y`: the line of `E` represented by `y`.
* `TauCeti.ProjectiveBundle.tautologicalLineSet 𝕜 F E V`: the tautological line as a subset of
  `P(E) × E`.
* `TauCeti.ProjectiveBundle.trivialHomeomorph`: `P(B × V) ≃ₜ B × ℙ 𝕜 V`.

## Main results

* `TauCeti.ProjectiveBundle.fiberHomeomorph_mk`: `[φ, ℓ]` is the line `φ ℓ`.
* `TauCeti.ProjectiveBundle.finrank_tautologicalLine`: the tautological lines are lines.
* `TauCeti.ProjectiveBundle.isClosed_tautologicalLineSet`: the tautological line is closed in
  `P(E) × E` over a Hausdorff base.
* `TauCeti.ProjectiveBundle.isProperMap_proj`: `P(E)` is proper over `B`.
* `TauCeti.ProjectiveBundle.isEmpty_totalSpace_of_finrank_eq_zero`: in rank zero `P(E)` is empty.
* `TauCeti.ProjectiveBundle.projHomeomorphOfFinrankEqOne`: in rank one `P(E)` is the base.
* `TauCeti.ProjectiveBundle.projHom`: the projection `P(E) → B` as a morphism of `TopCat`.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer (1982), §20 (the projectivization of a complex vector bundle and its tautological
  sub-bundle).
* D. Husemoller, *Fibre Bundles*, third edition, Graduate Texts in Mathematics 20, Springer
  (1994), Chapter 17, §2 (the projective bundle associated with a vector bundle).
-/

public section

noncomputable section

open Bundle Set MulOpposite Topology Module
open scoped LinearAlgebra.Projectivization

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [TopologicalSpace B] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [FiniteDimensional 𝕜 V] [hV : Fact (finrank 𝕜 V = finrank 𝕜 F)]

variable (𝕜 F E V) in
/-- The **projectivization** `P(E)` of a vector bundle `E` with fibre inner products: the bundle
associated with the orthonormal frame bundle of `E` modelled on `V` and the action of the unitary
group of `V` on the lines of `V`. Its fibre over `b` is identified with the projective space
`ℙ 𝕜 (E b)` of lines of `E b` (`TauCeti.ProjectiveBundle.fiberHomeomorph`). For `𝕜 = ℂ` this is the
complex projective bundle of a Hermitian vector bundle. -/
abbrev ProjectiveBundle : B → Type _ :=
  AssociatedBundle (unitary (V →L[𝕜] V)) (OrthonormalFrameBundle.Fiber 𝕜 F E V) (ℙ 𝕜 V)

namespace ProjectiveBundle

/-- The fibre of `P(E)` over `b` is homeomorphic to the projective space of lines of `E b`:
the class `[φ, ℓ]` of a frame and a line of `V` is the line `φ ℓ`
(`TauCeti.ProjectiveBundle.fiberHomeomorph_mk`). -/
def fiberHomeomorph (b : B) : ProjectiveBundle 𝕜 F E V b ≃ₜ ℙ 𝕜 (E b) :=
  let p : OrthonormalFrameBundle.Fiber 𝕜 F E V b :=
    (FiberBundle.homeomorphAt (unitary (V →L[𝕜] V))
      (OrthonormalFrameBundle.Fiber 𝕜 F E V) b).symm 1
  let e := Equiv.ofBijective
    (AssociatedBundle.mk (unitary (V →L[𝕜] V)) p : ℙ 𝕜 V → ProjectiveBundle 𝕜 F E V b)
    (AssociatedBundle.mk_bijective p)
  haveI : T2Space (ProjectiveBundle 𝕜 F E V b) :=
    FiberBundle.t2Space (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) b
  ((FiberBundle.totalSpaceMk_isInducing (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) b).continuous_iff.2
    (continuous_const.totalSpaceMk_associatedBundleMk continuous_id) : Continuous e
      ).homeoOfEquivCompactToT2.symm.trans p.frame.toContinuousLinearEquiv.mapProjectivization

/-- The fibre identification reads a class in the preferred frame, then maps its line into `E b`. -/
theorem fiberHomeomorph_apply (b : B) (y : ProjectiveBundle 𝕜 F E V b) :
    fiberHomeomorph b y =
      let p : OrthonormalFrameBundle.Fiber 𝕜 F E V b :=
        (FiberBundle.homeomorphAt (unitary (V →L[𝕜] V))
          (OrthonormalFrameBundle.Fiber 𝕜 F E V) b).symm 1
      p.frame.toContinuousLinearEquiv.mapProjectivization ((Equiv.ofBijective
        (AssociatedBundle.mk (unitary (V →L[𝕜] V)) p : ℙ 𝕜 V → ProjectiveBundle 𝕜 F E V b)
        (AssociatedBundle.mk_bijective p)).symm y) :=
  (rfl)

/-- **The fibre of `P(E)` is `ℙ(E_b)`.** The class `[φ, ℓ]` of a frame `φ` of `E b` and a line `ℓ`
of `V` is the line `φ ℓ` of `E b`. -/
@[simp]
theorem fiberHomeomorph_mk {b : B} (φ : OrthonormalFrameBundle.Fiber 𝕜 F E V b) (ℓ : ℙ 𝕜 V) :
    fiberHomeomorph b (AssociatedBundle.mk (unitary (V →L[𝕜] V)) φ ℓ) =
      LinearEquiv.mapProjectivization φ.frame.toLinearEquiv ℓ := by
  set p : OrthonormalFrameBundle.Fiber 𝕜 F E V b :=
    (FiberBundle.homeomorphAt (unitary (V →L[𝕜] V)) (OrthonormalFrameBundle.Fiber 𝕜 F E V) b).symm 1
  have h : AssociatedBundle.mk (unitary (V →L[𝕜] V)) φ ℓ =
      AssociatedBundle.mk (unitary (V →L[𝕜] V)) p
        (PrincipalBundle.division (unitary (V →L[𝕜] V)) p φ • ℓ) :=
    (AssociatedBundle.mk_eq_mk_iff.2 rfl).symm
  rw [fiberHomeomorph_apply]
  dsimp only
  rw [h, Equiv.ofBijective_symm_apply_apply, ContinuousLinearEquiv.coe_mapProjectivization,
    ← LinearEquiv.mapProjectivization_apply, OrthonormalFrameBundle.division_eq,
    LinearEquiv.mapProjectivization_smul]
  -- Acting by the unitary transformation `p⁻¹ ∘ φ` and then by the frame `p` is the frame `φ`.
  refine congrArg (LinearEquiv.mapProjectivization · ℓ) (LinearEquiv.ext fun v ↦ ?_)
  simp [p, Submonoid.smul_def]

/-- The class of a frame `φ` and the line `φ⁻¹ L` is the line `L`. -/
theorem fiberHomeomorph_symm_apply {b : B} (φ : OrthonormalFrameBundle.Fiber 𝕜 F E V b)
    (L : ℙ 𝕜 (E b)) :
    (fiberHomeomorph b).symm L = AssociatedBundle.mk (unitary (V →L[𝕜] V)) φ
      (LinearEquiv.mapProjectivization φ.frame.toLinearEquiv.symm L) := by
  rw [Homeomorph.symm_apply_eq, fiberHomeomorph_mk, ← LinearEquiv.mapProjectivization_symm,
    Equiv.apply_symm_apply]

/-- The line `φ ℓ` of `E b` is the class `[φ, ℓ]` of the frame `φ` and the line `ℓ`. -/
@[simp]
theorem fiberHomeomorph_symm_mapProjectivization {b : B}
    (φ : OrthonormalFrameBundle.Fiber 𝕜 F E V b)
    (ℓ : ℙ 𝕜 V) :
    (fiberHomeomorph b).symm (LinearEquiv.mapProjectivization φ.frame.toLinearEquiv ℓ) =
      AssociatedBundle.mk (unitary (V →L[𝕜] V)) φ ℓ := by
  rw [Homeomorph.symm_apply_eq, fiberHomeomorph_mk]

/-- The chart of `P(E)` at `b` has the base set of the preferred trivialization of `E` at `b`. -/
theorem baseSet_trivializationAt (b : B) :
    (trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) b).baseSet =
      (trivializationAt F E b).baseSet := by
  rw [AssociatedBundle.baseSet_trivializationAt,
    OrthonormalFrameBundle.baseSet_trivializationAt_fiber]

/-- **The charts of `P(E)`.** Over the base set of the preferred trivialization of `E` at `b`, the
line of `E` represented by a point of `P(E)` is the image, under the Gram–Schmidt frame
`TauCeti.OrthonormalFrameBundle.chartFrame F b`, of its coordinate in the preferred chart of `P(E)`
at `b`. -/
theorem fiberHomeomorph_eq_mapProjectivization_trivializationAt_snd {b : B}
    (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V))
    (hy : y.proj ∈ (trivializationAt F E b).baseSet) :
    fiberHomeomorph y.proj y.snd =
      LinearEquiv.mapProjectivization
        (OrthonormalFrameBundle.chartFrame F (E := E) (V := V) b y.proj).toLinearEquiv
        (trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) b y).2 := by
  obtain ⟨y, w⟩ := y
  obtain ⟨φ, ℓ, rfl⟩ := AssociatedBundle.exists_mk w
  have hy' : y ∈ (trivializationAt (unitary (V →L[𝕜] V))
      (OrthonormalFrameBundle.Fiber 𝕜 F E V) b).baseSet := by
    rwa [OrthonormalFrameBundle.baseSet_trivializationAt_fiber]
  have h := (trivializationAt F E b).orthonormalFrameBundle_apply_mk
    (Module.finBasisOfFinrankEq 𝕜 F hV.out.symm) (stdOrthonormalBasis 𝕜 V) ⟨y, hy⟩ φ.frame
  rw [AssociatedBundle.trivializationAt_mk_snd hy', fiberHomeomorph_mk,
    OrthonormalFrameBundle.trivializationAt_fiber,
    OrthonormalFrameBundle.trivializationAtFiber_apply,
    OrthonormalFrameBundle.totalSpaceEquiv_apply]
  -- Only beta/zeta and projection reduction align the displayed frame identity with the native
  -- chart coordinates; no chart or fibre constructor is unfolded here.
  dsimp only at h ⊢
  rw [h, OrthonormalFrameBundle.chartFrame, Trivialization.orthonormalFrameAt_of_mem _ _ _ hy,
    LinearEquiv.mapProjectivization_smul]
  -- Acting by the unitary coordinate of `φ` in the chart and then by the chart frame is `φ`.
  refine congrArg (LinearEquiv.mapProjectivization · ℓ) (LinearEquiv.ext fun v ↦ ?_)
  simp [Submonoid.smul_def]

/-! ### The tautological line -/

/-- The **tautological line** of a point `y` of `P(E)`: the line of `E` over the base point of
`y` that `y` represents. -/
def tautologicalLine (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    Submodule 𝕜 (E y.proj) :=
  (fiberHomeomorph y.proj y.snd).submodule

/-- Each tautological line is finite-dimensional, as the line of a projective point. -/
instance instFiniteDimensionalTautologicalLine (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    FiniteDimensional 𝕜 (tautologicalLine y) :=
  inferInstanceAs (FiniteDimensional 𝕜 (fiberHomeomorph y.proj y.snd).submodule)

/-- The tautological line of `y` is the line `fiberHomeomorph y.proj y.snd`. -/
theorem tautologicalLine_def (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    tautologicalLine y = (fiberHomeomorph y.proj y.snd).submodule :=
  (rfl)

/-- The tautological line of `[φ, ℓ]` is the image of `ℓ` under the frame `φ`. -/
@[simp]
theorem tautologicalLine_mk {b : B} (φ : OrthonormalFrameBundle.Fiber 𝕜 F E V b) (ℓ : ℙ 𝕜 V) :
    tautologicalLine (⟨b, AssociatedBundle.mk _ φ ℓ⟩ :
        TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) =
      ℓ.submodule.map (φ.frame.toLinearEquiv : V →ₗ[𝕜] E b) := by
  rw [tautologicalLine_def, fiberHomeomorph_mk, LinearEquiv.submodule_mapProjectivization]

/-- **The tautological line in a chart.** Over the base set of the preferred trivialization of `E`
at `b`, the tautological line of `y` is the image of its coordinate in the chart of `P(E)` at `b`
under the Gram–Schmidt frame of that chart. -/
theorem tautologicalLine_eq_map_trivializationAt_snd {b : B}
    {y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)}
    (hy : y.proj ∈ (trivializationAt F E b).baseSet) :
    tautologicalLine y = (trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) b y).2.submodule.map
      ((OrthonormalFrameBundle.chartFrame F (𝕜 := 𝕜) (E := E) (V := V) b y.proj).toLinearEquiv :
        V →ₗ[𝕜] E y.proj) := by
  rw [tautologicalLine_def, fiberHomeomorph_eq_mapProjectivization_trivializationAt_snd y hy,
    LinearEquiv.submodule_mapProjectivization]

/-- The tautological line of the point of `P(E)` corresponding to a line `L` of `E b` is `L`. -/
@[simp]
theorem tautologicalLine_fiberHomeomorph_symm {b : B} (L : ℙ 𝕜 (E b)) :
    tautologicalLine (⟨b, (fiberHomeomorph b).symm L⟩ :
        TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) = L.submodule := by
  rw [tautologicalLine_def, Homeomorph.apply_symm_apply]

/-- The tautological lines are lines. -/
@[simp]
theorem finrank_tautologicalLine (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    finrank 𝕜 (tautologicalLine y) = 1 :=
  Projectivization.finrank_submodule _

variable (𝕜 F E V) in
/-- The **tautological line** of `P(E)` as a subset of `P(E) × E`: the pairs of a point `y` of
`P(E)` and a vector of `E` on the tautological line of `y`. -/
def tautologicalLineSet : Set (TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) × TotalSpace F E) :=
  {z | ∃ w ∈ tautologicalLine z.1, z.2 = ⟨z.1.proj, w⟩}

/-- A pair `(y, v)` lies on the tautological line when `v` is a vector of the tautological line of
`y`, over the base point of `y`. -/
theorem mem_tautologicalLineSet_iff
    {z : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) × TotalSpace F E} :
    z ∈ tautologicalLineSet 𝕜 F E V ↔ ∃ w ∈ tautologicalLine z.1, z.2 = ⟨z.1.proj, w⟩ :=
  Iff.rfl

/-- The fibre of the tautological line over a point `y` of `P(E)` is the tautological line of
`y`. -/
@[simp]
theorem mk_mem_tautologicalLineSet_iff {y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)}
    {w : E y.proj} : (y, ⟨y.proj, w⟩) ∈ tautologicalLineSet 𝕜 F E V ↔ w ∈ tautologicalLine y :=
  ⟨fun ⟨_, hw', h⟩ ↦ TotalSpace.mk_inj.1 h ▸ hw', fun hw ↦ ⟨w, hw, rfl⟩⟩

/-- A point of the tautological line lies over a point of `E` with the same base point. -/
theorem proj_eq_of_mem_tautologicalLineSet {z} (hz : z ∈ tautologicalLineSet 𝕜 F E V) :
    z.2.proj = z.1.proj := by
  obtain ⟨w, -, h⟩ := hz
  rw [h]

/-- **The tautological line is closed.** Over a Hausdorff base, the pairs of a point of `P(E)`
and a vector on its tautological line form a closed subset of `P(E) × E`. -/
theorem isClosed_tautologicalLineSet [T2Space B] : IsClosed (tautologicalLineSet 𝕜 F E V) := by
  have hπP := FiberBundle.continuous_proj (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)
  have hπE := FiberBundle.continuous_proj F E
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz ↦ ?_)
  obtain ⟨⟨b, y⟩, ⟨b', v⟩⟩ := z
  by_cases hbb : b' = b
  swap
  · -- Pairs over different base points do not meet the tautological line.
    filter_upwards [(isOpen_ne_fun (hπE.comp continuous_snd) (hπP.comp continuous_fst)).mem_nhds
      hbb] with z hz hzS
    exact hz (proj_eq_of_mem_tautologicalLineSet hzS)
  subst hbb
  -- Near `(y, v)`, read the point of `P(E)` in its chart at `b` and the vector of `E` in the
  -- Gram–Schmidt frame of that chart: the tautological line becomes the incidence relation.
  set e := trivializationAt F E b'
  set eP := trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) b'
  set f : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) × TotalSpace F E → ℙ 𝕜 V × V :=
    fun z ↦ ((eP z.1).2,
      (OrthonormalFrameBundle.chartFrame F (𝕜 := 𝕜) (E := E) (V := V) b' z.2.proj).symm z.2.snd)
  have hb : b' ∈ e.baseSet := mem_baseSet_trivializationAt F E b'
  have hbP : b' ∈ eP.baseSet := by
    rwa [baseSet_trivializationAt]
  have hf : ContinuousAt f (⟨b', y⟩, ⟨b', v⟩) := by
    refine ContinuousAt.prodMk ?_ ?_
    · exact continuous_snd.continuousAt.comp
        ((eP.continuousAt (eP.mem_source.2 hbP)).comp continuous_fst.continuousAt)
    · exact ((e.continuousOn_orthonormalFrameAt_symm _ _).continuousAt
        ((e.open_baseSet.preimage hπE).mem_nhds hb)).comp continuous_snd.continuousAt
  have hiff : ∀ {y'} (w : E y'.proj), y'.proj ∈ e.baseSet →
      ((y', ⟨y'.proj, w⟩) ∈ tautologicalLineSet 𝕜 F E V ↔
        f (y', ⟨y'.proj, w⟩) ∈ {p : ℙ 𝕜 V × V | p.2 ∈ p.1.submodule}) := by
    intro y' w hy'
    rw [mk_mem_tautologicalLineSet_iff, tautologicalLine_eq_map_trivializationAt_snd hy',
      Submodule.mem_map_equiv]
    -- Unfold the local incidence map and subtype membership; the frame inverse is the
    -- underlying linear equivalence of the inverse linear isometry.
    rfl
  have hz' : f (⟨b', y⟩, ⟨b', v⟩) ∉ {p : ℙ 𝕜 V × V | p.2 ∈ p.1.submodule} :=
    fun h ↦ hz ((hiff (y' := ⟨b', y⟩) v hb).2 h)
  filter_upwards [hf.preimage_mem_nhds
      (Projectivization.isClosed_setOfPred_mem_submodule.isOpen_compl.mem_nhds hz'),
    (hπP.comp continuous_fst).continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hb)]
    with z hzf hze hzS
  obtain ⟨w, hw', hw⟩ := hzS
  have hz2 : z = (z.1, ⟨z.1.proj, w⟩) := Prod.ext rfl hw
  rw [hz2] at hzf
  exact hzf ((hiff w hze).1 (mk_mem_tautologicalLineSet_iff.2 hw'))

/-! ### Compactness and rank one -/

/-- The projection of `P(E)` is proper: its fibres are the compact projective spaces `ℙ 𝕜 V`. Over
a compact base `P(E)` is therefore compact (`FiberBundle.compactSpace_totalSpace`). -/
theorem isProperMap_proj :
    IsProperMap (TotalSpace.proj : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) → B) :=
  FiberBundle.isProperMap_proj (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)

/-- In rank at most one, each fibre of `P(E)` has at most one point. -/
theorem subsingleton_of_finrank_le_one (h : finrank 𝕜 F ≤ 1) (b : B) :
    Subsingleton (ProjectiveBundle 𝕜 F E V b) :=
  have : Subsingleton (ℙ 𝕜 V) := TauCeti.projectivization_subsingleton_iff_rank_le_one.2 <| by
    simpa using (FiniteDimensional.finrank_le_iff_rank_le (n := 1)).1 (hV.out.trans_le h)
  TauCeti.subsingleton_fiber_of_subsingleton (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) b

/-- The projectivization of a bundle of rank zero is empty: a zero vector space has no lines. -/
theorem isEmpty_totalSpace_of_finrank_eq_zero (hF : finrank 𝕜 F = 0) :
    IsEmpty (TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) := by
  have : Subsingleton V := Module.finrank_zero_iff.1 (hV.out.trans hF)
  exact ⟨fun y ↦ ((trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)
    y.proj).preimageSingletonHomeomorph (FiberBundle.mem_baseSet_trivializationAt' y.proj)
      ⟨y, rfl⟩).rep_ne_zero (Subsingleton.elim _ _)⟩

/-- In rank one, the projection of `P(E)` is bijective: each fibre is a single point. -/
theorem bijective_proj_of_finrank_eq_one (h : finrank 𝕜 F = 1) :
    Function.Bijective (TotalSpace.proj : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) → B) := by
  have hV1 : finrank 𝕜 V = 1 := hV.out.trans h
  have : Nontrivial V := Module.finrank_pos_iff.1 (by rw [hV1]; exact one_pos)
  refine ⟨fun y y' hy ↦ ?_, FiberBundle.surjective_proj (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)⟩
  obtain ⟨b, ℓ⟩ := y
  obtain ⟨b', ℓ'⟩ := y'
  obtain rfl : b = b' := hy
  have := subsingleton_of_finrank_le_one (E := E) (V := V) h.le b
  exact congrArg (TotalSpace.mk b) (Subsingleton.elim ℓ ℓ')

/-- **The projectivization of a line bundle is its base.** When `E` has rank one, each fibre of
`P(E)` is a single point, and the projection is a homeomorphism onto the base. -/
def projHomeomorphOfFinrankEqOne (h : finrank 𝕜 F = 1) :
    TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V) ≃ₜ B :=
  (Equiv.ofBijective _ (bijective_proj_of_finrank_eq_one h)).toHomeomorphOfContinuousOpen
    (FiberBundle.continuous_proj _ _) (FiberBundle.isOpenMap_proj _ _)

/-- In rank one, the identification of `P(E)` with the base is the projection. -/
@[simp]
theorem projHomeomorphOfFinrankEqOne_apply (h : finrank 𝕜 F = 1)
    (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    projHomeomorphOfFinrankEqOne h y = y.proj :=
  (rfl)

/-- In rank one, the point of `P(E)` corresponding to `b` lies over `b`. -/
@[simp]
theorem proj_projHomeomorphOfFinrankEqOne_symm (h : finrank 𝕜 F = 1) (b : B) :
    ((projHomeomorphOfFinrankEqOne (E := E) (V := V) h).symm b).proj = b :=
  (projHomeomorphOfFinrankEqOne h).apply_symm_apply b

/-- In rank one, a point of `P(E)` is the point corresponding to its base point. -/
@[simp]
theorem projHomeomorphOfFinrankEqOne_symm_proj (h : finrank 𝕜 F = 1)
    (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) :
    (projHomeomorphOfFinrankEqOne h).symm y.proj = y :=
  (projHomeomorphOfFinrankEqOne h).symm_apply_apply y

/-- In rank one, the tautological line of every point is the whole fibre. -/
theorem tautologicalLine_eq_top_of_finrank_eq_one (h : finrank 𝕜 F = 1)
    (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) : tautologicalLine y = ⊤ := by
  obtain ⟨b, w⟩ := y
  obtain ⟨φ, -, -⟩ := AssociatedBundle.exists_mk w
  have := φ.frame.toLinearEquiv.finiteDimensional
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_tautologicalLine, ← φ.frame.toLinearEquiv.finrank_eq, hV.out, h]

/-! ### The trivial bundle -/

variable (𝕜 B V) in
/-- **The projectivization of a trivial bundle is a product**: `P(B × V)` is homeomorphic to
`B × ℙ 𝕜 V`, by the global identity frame. Its second component is the line represented by a point
(`TauCeti.ProjectiveBundle.snd_trivialHomeomorph`). -/
def trivialHomeomorph :
    TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 V (Trivial B V) V) ≃ₜ B × ℙ 𝕜 V :=
  (AssociatedBundle.prodHomeomorphOfSection _ OrthonormalFrameBundle.continuous_trivialFrame).symm

/-- The identification `P(B × V) ≃ₜ B × ℙ 𝕜 V` preserves the base point. -/
@[simp]
theorem fst_trivialHomeomorph (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 V (Trivial B V) V)) :
    (trivialHomeomorph 𝕜 B V y).1 = y.proj :=
  AssociatedBundle.fst_prodHomeomorphOfSection_symm _ _ y

/-- The identification `P(B × V) ≃ₜ B × ℙ 𝕜 V` sends the class of the identity frame and a line
`ℓ` over `b` to `(b, ℓ)`. -/
@[simp]
theorem trivialHomeomorph_mk (b : B) (ℓ : ℙ 𝕜 V) :
    trivialHomeomorph 𝕜 B V
        ⟨b, AssociatedBundle.mk _ (OrthonormalFrameBundle.trivialFrame B b) ℓ⟩ = (b, ℓ) :=
  AssociatedBundle.prodHomeomorphOfSection_symm_mk _ _ b ℓ

/-- The identification `P(B × V) ≃ₜ B × ℙ 𝕜 V` sends a point to the line of `V` it represents. -/
@[simp]
theorem snd_trivialHomeomorph (y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 V (Trivial B V) V)) :
    ((trivialHomeomorph 𝕜 B V y).2 : ℙ 𝕜 V) = fiberHomeomorph y.proj y.snd := by
  obtain ⟨b, w⟩ := y
  obtain ⟨ℓ, rfl⟩ := (AssociatedBundle.mk_bijective (F := ℙ 𝕜 V)
    (OrthonormalFrameBundle.trivialFrame (𝕜 := 𝕜) B b)).2 w
  rw [trivialHomeomorph_mk, fiberHomeomorph_mk, OrthonormalFrameBundle.frame_trivialFrame,
    LinearIsometryEquiv.toLinearEquiv_refl, LinearEquiv.mapProjectivization_refl, Equiv.refl_apply]

/-- The inverse of `P(B × V) ≃ₜ B × ℙ 𝕜 V` sends `(b, ℓ)` to the class of the identity frame and
`ℓ`. -/
theorem trivialHomeomorph_symm_apply (x : B × ℙ 𝕜 V) :
    (trivialHomeomorph 𝕜 B V).symm x =
      ⟨x.1, AssociatedBundle.mk _ (OrthonormalFrameBundle.trivialFrame B x.1) x.2⟩ := by
  rw [trivialHomeomorph, Homeomorph.symm_symm, AssociatedBundle.prodHomeomorphOfSection_apply]

/-- The inverse of `P(B × V) ≃ₜ B × ℙ 𝕜 V` sends `(b, ℓ)` to a point over `b`. -/
@[simp]
theorem proj_trivialHomeomorph_symm (x : B × ℙ 𝕜 V) :
    ((trivialHomeomorph 𝕜 B V).symm x).proj = x.1 := by
  rw [trivialHomeomorph_symm_apply]

/-- The tautological line of the point of `P(B × V)` corresponding to `(b, ℓ)` is the line `ℓ` of
`V`. -/
@[simp]
theorem tautologicalLine_trivialHomeomorph_symm (x : B × ℙ 𝕜 V) :
    tautologicalLine ((trivialHomeomorph 𝕜 B V).symm x) = x.2.submodule := by
  rw [trivialHomeomorph_symm_apply, tautologicalLine_mk, OrthonormalFrameBundle.frame_trivialFrame,
    LinearIsometryEquiv.toLinearEquiv_refl, LinearEquiv.refl_toLinearMap, Submodule.map_id]

end ProjectiveBundle

end TauCeti

namespace TauCeti.ProjectiveBundle

universe u

variable (𝕜 : Type*) [RCLike 𝕜] {B : Type u} [TopologicalSpace B] (F : Type*)
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] (E : B → Type u) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 F]
  (V : Type u) [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [FiniteDimensional 𝕜 V] [Fact (finrank 𝕜 V = finrank 𝕜 F)]

/-- The projection `P(E) → B` of the projectivization of a vector bundle, as a morphism of
`TopCat`. -/
abbrev projHom :
    TopCat.of (TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)) ⟶ TopCat.of B :=
  TopCat.ofHom ⟨TotalSpace.proj, FiberBundle.continuous_proj (ℙ 𝕜 V) (ProjectiveBundle 𝕜 F E V)⟩

end TauCeti.ProjectiveBundle
