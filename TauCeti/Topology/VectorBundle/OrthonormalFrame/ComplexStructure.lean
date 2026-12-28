/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Reduction.Lift
public import TauCeti.Geometry.Symplectic.Complex.OrthonormalBasis
import TauCeti.Geometry.Symplectic.AlmostComplex.ContinuousLinearMap

/-!
# Unitary frames of a fibrewise orthogonal complex structure

Let `E → B` be a continuous Riemannian vector bundle with model fibre `F`, and let `J` be a
fibrewise orthogonal complex structure on `E`: a linear isometry `J b` of each fibre with
`J b (J b v) = -v`. Let `V` be a real inner product space with an orthogonal complex structure
`J₀`, an element of the orthogonal group `unitary (V →L[ℝ] V)`. An orthonormal frame
`φ : V ≃ₗᵢ[ℝ] E b` is *unitary* when it carries `J₀` to `J b`, `φ (J₀ v) = J b (φ v)`. The unitary
frames form the subset `TauCeti.OrthonormalFrameBundle.unitaryFrames F J J₀` of the orthonormal
frame bundle. For an almost Hermitian four-manifold, with `E` its tangent bundle and `J` its
almost complex structure, these are the unitary frames whose bundle is the reduction of the
structure group of the orthonormal frame bundle from `O(4)` to `U(2)`.

Acting by an orthogonal transformation `g` of `V` keeps a unitary frame unitary exactly when `g`
commutes with `J₀` (`TauCeti.OrthonormalFrameBundle.smul_mem_unitaryFrames_iff`). So the
centralizer of `J₀` in the orthogonal group, the unitary group `U(V, J₀)`, acts on the unitary
frames on the right, continuously, freely and transitively on each fibre, by the action shared by
such reductions (`TauCeti.OrthonormalFrameBundle.SMulMemIff`).

In rank four, when `J` is continuous on the total space, the unitary frames are locally trivial
with fibre `U(V, J₀)`, by trivializations equivariant for the action
(`TauCeti.OrthonormalFrameBundle.exists_trivialization_unitaryFrames`). Over the base set of a
linear trivialization of `E`, read `J` in the local Gram–Schmidt orthonormal frame `σ`: this gives
a continuous family `K y = σ_y⁻¹ ∘ J y ∘ σ_y` of orthogonal complex structures on `V`. For a unit
vector `a` and a vector `c` outside the complex line of `a`, the vectors
`(a, K a, u, K u)`, with `u` the normalized component of `c` orthogonal to `a` and `K a`, form an
orthonormal basis adapted to `K` (`ContinuousLinearMap.adaptedFourBasis`), depending continuously
on `K` while `c` stays outside that complex line. Matching it with an adapted orthonormal basis of
`(V, J₀)` (`OrthonormalBasis.unitaryToAdaptedFourBasis`) corrects `σ` to a continuous local unitary
frame.
As for the positively oriented frames
(`TauCeti.OrthonormalFrameBundle.exists_trivialization_orientedFrames`), dividing by the corrected
frame trivializes the unitary frames, through the criterion by local sections shared by such
reductions (`TauCeti.OrthonormalFrameBundle.isLocallyTrivialReduction_of_forall_exists_section`).

For `V = ℝ⁴` the unitary frames are then a lift of the orthonormal frame bundle along
`U(2) = U(ℝ⁴, J₀) ⊆ SO(4)` (`TauCeti.OrthonormalFrameBundle.unitaryFrameLift`), the reduction to
`U(2)` given by `J`. With the canonical lift `U(2) → Spinᶜ(4)` this is the input of the canonical
`Spinᶜ` structure of an almost Hermitian four-manifold
(`TauCeti.OrthonormalFrameLift.extendSpinC`). Its atlas consists of the trivializations given by the
corrected Gram–Schmidt frames themselves (`TauCeti.OrthonormalFrameBundle.unitarySectionAtlas`). So
when `E`, its metric and `J` are smooth the bundle is smooth, which is proved in
`TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame.ComplexStructure`.

## Main definitions

* `TauCeti.OrthonormalFrameBundle.unitaryFrames F J J₀`: the orthonormal frames carrying `J₀` to
  `J`.
* The instance `TauCeti.OrthonormalFrameBundle.SMulMemIff (Subgroup.centralizer {J₀})
  (unitaryFrames F J J₀)`, giving the right action of the centralizer on the unitary frames.
* `TauCeti.OrthonormalFrameBundle.localComplexStructure`,
  `TauCeti.OrthonormalFrameBundle.localUnitaryFrame`: the complex structure `J` read in the local
  Gram–Schmidt frame of a trivialization of `E`, and that frame corrected to a unitary frame over
  the open set `TauCeti.OrthonormalFrameBundle.unitaryFrameBaseSet`.
* `TauCeti.OrthonormalFrameBundle.unitarySectionAtlas`: the local sections of the unitary frames
  given by the frames `localUnitaryFrame`.
* `TauCeti.OrthonormalFrameBundle.unitaryFrameLift`: the unitary frames of a rank-four bundle with
  a continuous fibrewise orthogonal complex structure, as a lift along `U(2) ⊆ SO(4)`.
* `TauCeti.OrthonormalFrameBundle.unitaryFrameChange`: for unitary frames `e` of a model complex
  structure `J₀` and `e'` of another model `J₀'`, and the orthogonal transformation `g` with
  `g eᵢ = e'ᵢ`, the unitary frame `p ∘ g⁻¹` for `J₀'` attached to a unitary frame `p` for `J₀`.

## Main results

* `TauCeti.OrthonormalFrameBundle.smul_mem_unitaryFrames_iff`: an orthogonal transformation keeps
  a unitary frame unitary exactly when it commutes with `J₀`.
* `TauCeti.OrthonormalFrameBundle.exists_trivialization_unitaryFrames`: in rank four the unitary
  frames are locally trivial with fibre the centralizer of `J₀`, equivariantly for the action.
* `TauCeti.OrthonormalFrameBundle.isInducing_unitaryFrameLift_toFrame`: the unitary frame bundle
  carries the topology induced from the orthonormal frame bundle.
* `TauCeti.OrthonormalFrameBundle.continuous_unitaryFrameChange`,
  `TauCeti.OrthonormalFrameBundle.unitaryFrameChange_smul`: the change of model complex structure
  is continuous and intertwines the action of `h` with that of `g h g⁻¹`.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969,
  Chapter IX, §4 (the bundle of unitary frames of an almost Hermitian manifold).
* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Appendix D
  (the reduction of the structure group to `U(n)` given by an almost complex structure).
-/

public section

noncomputable section

open Bundle Set Module MulOpposite
open scoped Topology RealInnerProductSpace

universe w

namespace TauCeti.OrthonormalFrameBundle

section Unitary

variable {B : Type*} {F : Type*} {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] (J : ∀ b, E b ≃ₗᵢ[ℝ] E b) (J₀ : unitary (V →L[ℝ] V))

variable (F) in
/-- The unitary frames of a fibrewise complex structure `J` on `E`, modelled on `(V, J₀)`: the
orthonormal frames `φ : V ≃ₗᵢ[ℝ] E b` carrying `J₀` to `J b`, `φ (J₀ v) = J b (φ v)`. -/
def unitaryFrames : Set (OrthonormalFrameBundle ℝ F E V) :=
  {p | ∀ v, p.frame ((J₀ : V →L[ℝ] V) v) = J p.proj (p.frame v)}

variable {J J₀}

/-- A frame is unitary when it carries `J₀` to `J`. -/
@[simp]
theorem mem_unitaryFrames_iff {p : OrthonormalFrameBundle ℝ F E V} :
    p ∈ unitaryFrames F J J₀ ↔ ∀ v, p.frame ((J₀ : V →L[ℝ] V) v) = J p.proj (p.frame v) :=
  Iff.rfl

/-- The frame `φ` over `y` is unitary when it carries `J₀` to `J y`. -/
theorem mk_mem_unitaryFrames_iff {y : B} {φ : V ≃ₗᵢ[ℝ] E y} :
    (⟨y, φ⟩ : OrthonormalFrameBundle ℝ F E V) ∈ unitaryFrames F J J₀ ↔
      ∀ v, φ ((J₀ : V →L[ℝ] V) v) = J y (φ v) :=
  Iff.rfl

/-- An orthogonal transformation `g` of `V` keeps a unitary frame unitary exactly when `g`
commutes with `J₀`. -/
theorem smul_mem_unitaryFrames_iff {p : OrthonormalFrameBundle ℝ F E V}
    (hp : p ∈ unitaryFrames F J J₀) {g : unitary (V →L[ℝ] V)} :
    op g • p ∈ unitaryFrames F J J₀ ↔ g ∈ Subgroup.centralizer {J₀} := by
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, ← Subtype.coe_inj,
    Submonoid.coe_mul, Submonoid.coe_mul, ContinuousLinearMap.ext_iff]
  simp only [mem_unitaryFrames_iff, frame_smul_apply, unop_op, proj_smul,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  -- Both conditions compare `p.frame (g (J₀ v))` with `p.frame (J₀ (g v)) = J (p.frame (g v))`.
  refine forall_congr' fun v ↦ ?_
  rw [← hp, p.frame.injective.eq_iff]

/-- The orthogonal transformations carrying a unitary frame to a unitary frame are those of the
centralizer of `J₀`, which therefore acts on the unitary frames on the right, freely and
transitively on fibres. -/
instance : SMulMemIff (Subgroup.centralizer {J₀}) (unitaryFrames F J J₀) :=
  ⟨smul_mem_unitaryFrames_iff⟩

end Unitary

/-! ### The complex structure in a local frame -/

section LocalComplexStructure

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (J : ∀ b, E b ≃ₗᵢ[ℝ] E b) (e : Trivialization F (π F E)) [e.IsLinear ℝ]
  {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  (cF : Module.Basis ι ℝ F) (β : OrthonormalBasis ι ℝ V)

/-- The complex structure `J` read in the local Gram–Schmidt frame `σ` of `e`:
`σ_y⁻¹ ∘ J y ∘ σ_y`. -/
def localComplexStructure (y : B) : unitary (V →L[ℝ] V) :=
  Unitary.linearIsometryEquiv.symm
    (((e.orthonormalFrameAt cF β y).trans (J y)).trans (e.orthonormalFrameAt cF β y).symm)

/-- `localComplexStructure` is `σ_y⁻¹ ∘ J y ∘ σ_y`, for the local Gram–Schmidt frame `σ` of `e`. -/
@[simp]
theorem localComplexStructure_apply (y : B) (v : V) :
    (localComplexStructure J e cF β y : V →L[ℝ] V) v =
      (e.orthonormalFrameAt cF β y).symm (J y (e.orthonormalFrameAt cF β y v)) := by
  simp [localComplexStructure]

variable {J} in
/-- `localComplexStructure` is a complex structure on `V` when `J` is one on `E`. -/
theorem localComplexStructure_apply_apply (hJ₂ : ∀ b v, J b (J b v) = -v) (y : B) (v : V) :
    (localComplexStructure J e cF β y : V →L[ℝ] V)
      ((localComplexStructure J e cF β y : V →L[ℝ] V) v) = -v := by
  simp [hJ₂]

variable {J} in
/-- If `J` is continuous on the total space, `localComplexStructure` is continuous over the base set
of `e`. -/
private theorem continuousOn_localComplexStructure [ContinuousFiberNorm F E]
    [FiniteDimensional ℝ V]
    (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E)) :
    ContinuousOn (localComplexStructure J e cF β) e.baseSet := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_clm_apply.2 fun v ↦ ?_)
  refine ((e.continuousOn_orthonormalFrameAt_symm cF β).comp
    (hJ.comp_continuousOn (e.continuousOn_totalSpaceMk_orthonormalFrameAt cF β v))
      fun y hy ↦ hy).congr fun y _ ↦ ?_
  simp

end LocalComplexStructure

/-! ### Local triviality in rank four -/

section Trivialization

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V] [Fact (finrank ℝ V = 4)]
  (J : ∀ b, E b ≃ₗᵢ[ℝ] E b) {J₀ : unitary (V →L[ℝ] V)}
  (e : Trivialization F (π F E)) [e.IsLinear ℝ] (cF : Module.Basis (Fin 4) ℝ F)
  (β : OrthonormalBasis (Fin 4) ℝ V) (c : V)

/-- The points of the base set of `e` over which `c` lies outside the complex line of `β 0` for
`localComplexStructure`: there the local frame of `e` can be corrected to a unitary frame
(`localUnitaryFrame`). -/
def unitaryFrameBaseSet : Set B :=
  {y | y ∈ e.baseSet ∧
    (localComplexStructure J e cF β y : V →L[ℝ] V).complexLineResidual (β 0) c ≠ 0}

omit [ContinuousFiberNorm F E] [FiniteDimensional ℝ V] [Fact (finrank ℝ V = 4)] in
variable {J e cF β c} in
/-- A point of the base set of `e` lies in `unitaryFrameBaseSet` when `c` lies outside the complex
line of `β 0` for `localComplexStructure`. -/
@[simp]
theorem mem_unitaryFrameBaseSet_iff {y : B} :
    y ∈ unitaryFrameBaseSet J e cF β c ↔ y ∈ e.baseSet ∧
      (localComplexStructure J e cF β y : V →L[ℝ] V).complexLineResidual (β 0) c ≠ 0 :=
  Iff.rfl

omit [Fact (finrank ℝ V = 4)] in
variable {J} in
private theorem isOpen_unitaryFrameBaseSet
    (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E)) :
    IsOpen (unitaryFrameBaseSet J e cF β c) :=
  ((ContinuousLinearMap.continuous_complexLineResidual (β 0) c).comp_continuousOn
    (continuous_subtypeVal.comp_continuousOn
      (continuousOn_localComplexStructure e cF β hJ))).isOpen_inter_preimage
    e.open_baseSet isOpen_ne

omit [ContinuousFiberNorm F E] in
/-- Some vector of `β` lies outside the complex line of `β 0` for `J` read at `x`, so the sets
`unitaryFrameBaseSet` for the vectors of `β` cover the base. -/
private theorem exists_mem_unitaryFrameBaseSet (x : B) :
    ∃ j, x ∈ unitaryFrameBaseSet J (trivializationAt F E x) cF β (β j) := by
  obtain ⟨j, hj⟩ := ContinuousLinearMap.exists_complexLineResidual_ne_zero
    (by have : finrank ℝ V = 4 := Fact.out
        omega)
    (localComplexStructure J (trivializationAt F E x) cF β x : V →L[ℝ] V) (β 0) β.toBasis
  exact ⟨j, mem_baseSet_trivializationAt F E x, by simpa only [β.coe_toBasis] using hj⟩

/-- The local Gram–Schmidt frame of `e` corrected by `unitaryToAdaptedFourBasis`, as a frame of `E`
over every point. Over `unitaryFrameBaseSet` it is a unitary frame when `β` is adapted to `J₀`
(`mk_frame_localUnitaryFrame_mem_unitaryFrames`). -/
def localUnitaryFrame (y : B) : Fiber ℝ F E V y :=
  op (β.unitaryToAdaptedFourBasis c (localComplexStructure J e cF β y)) •
    .ofFrame (e.orthonormalFrameAt cF β y)

omit [ContinuousFiberNorm F E] [FiniteDimensional ℝ V] in
/-- The definition of `localUnitaryFrame`, whose body is not visible in other files. -/
theorem localUnitaryFrame_def (y : B) :
    localUnitaryFrame J e cF β c y =
      op (β.unitaryToAdaptedFourBasis c (localComplexStructure J e cF β y)) •
        .ofFrame (e.orthonormalFrameAt cF β y) :=
  (rfl)

variable {J e cF β c}

omit [ContinuousFiberNorm F E] [FiniteDimensional ℝ V] in
/-- Over `unitaryFrameBaseSet`, the corrected frame is unitary, when `β` is adapted to `J₀`. -/
theorem mk_frame_localUnitaryFrame_mem_unitaryFrames (hJ₂ : ∀ b v, J b (J b v) = -v)
    (hJ₀ : ∀ v, (J₀ : V →L[ℝ] V) ((J₀ : V →L[ℝ] V) v) = -v) (hβ₁ : β 1 = (J₀ : V →L[ℝ] V) (β 0))
    (hβ₃ : β 3 = (J₀ : V →L[ℝ] V) (β 2)) {y : B} (hy : y ∈ unitaryFrameBaseSet J e cF β c) :
    (⟨y, (localUnitaryFrame J e cF β c y).frame⟩ : OrthonormalFrameBundle ℝ F E V) ∈
      unitaryFrames F J J₀ := by
  rw [mk_mem_unitaryFrames_iff]
  intro v
  simp only [localUnitaryFrame, Fiber.frame_smul_apply, unop_op]
  rw [← OrthonormalBasis.apply_unitaryToAdaptedFourBasis_apply hJ₀ hβ₁ hβ₃
    (localComplexStructure_apply_apply e cF β hJ₂ y) hy.2 v]
  simp

/-- The correction `unitaryToAdaptedFourBasis` of `localComplexStructure` is continuous over
`unitaryFrameBaseSet`. -/
private theorem continuousOn_unitaryToAdaptedFourBasis_localComplexStructure
    (hJ₂ : ∀ b v, J b (J b v) = -v)
    (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E)) :
    ContinuousOn (fun y ↦ β.unitaryToAdaptedFourBasis c (localComplexStructure J e cF β y))
      (unitaryFrameBaseSet J e cF β c) :=
  (OrthonormalBasis.continuousOn_unitaryToAdaptedFourBasis β c).comp
    ((continuousOn_localComplexStructure e cF β hJ).mono fun _ hy ↦ hy.1)
    fun y hy ↦ ⟨localComplexStructure_apply_apply e cF β hJ₂ y, hy.2⟩

/-- The corrected frame is continuous over `unitaryFrameBaseSet`. -/
private theorem continuousOn_mk_frame_localUnitaryFrame
    (hJ₂ : ∀ b v, J b (J b v) = -v)
    (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E)) :
    ContinuousOn (fun y ↦ (⟨y, (localUnitaryFrame J e cF β c y).frame⟩ :
      OrthonormalFrameBundle ℝ F E V)) (unitaryFrameBaseSet J e cF β c) := by
  refine ((e.orthonormalFrameBundle cF β).toOpenPartialHomeomorph.continuousOn_symm.comp
    (continuousOn_id.prodMk (continuousOn_unitaryToAdaptedFourBasis_localComplexStructure hJ₂ hJ))
    fun y hy ↦ (Trivialization.mem_target _).2 (by simpa using hy.1)).congr fun y _ ↦ ?_
  rw [Function.comp_apply, e.orthonormalFrameBundle_symm_apply' cF β]
  rfl

end Trivialization

/-- An inner product space of dimension four has an orthonormal basis adapted to a given orthogonal
complex structure `J₀`: `β 1 = J₀ (β 0)` and `β 3 = J₀ (β 2)`. -/
private theorem exists_adapted_orthonormalBasis_four {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {J₀ : unitary (V →L[ℝ] V)}
    (hJ₀ : ∀ v, (J₀ : V →L[ℝ] V) ((J₀ : V →L[ℝ] V) v) = -v) (hV : finrank ℝ V = 4) :
    ∃ β : OrthonormalBasis (Fin 4) ℝ V,
      β 1 = (J₀ : V →L[ℝ] V) (β 0) ∧ β 3 = (J₀ : V →L[ℝ] V) (β 2) := by
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  let J₀' : AlmostComplexStructure V := .ofContinuousLinearMap (J₀ : V →L[ℝ] V) hJ₀
  -- `ofContinuousLinearMap_apply` rewrites `J₀' v` to `J₀ v`: this lets `Unitary.norm_map J₀` say
  -- that `J₀'` preserves norms, and gives the frame relations for `(J₀ : V →L[ℝ] V)`.
  obtain ⟨β₀, hβ₀⟩ := J₀'.exists_adapted_orthonormalBasis
    (fun v ↦ by simpa [J₀'] using Unitary.norm_map J₀ v) 2
    (hV.trans (by norm_num))
  exact ⟨β₀.reindex (finCongr (by norm_num)), by simpa [J₀'] using hβ₀ 0,
    by simpa [J₀'] using hβ₀ 1⟩

/-- In rank four, the unitary frames of a continuous fibrewise orthogonal complex structure are a
locally trivial reduction of the orthonormal frame bundle to the centralizer of `J₀`. -/
theorem isLocallyTrivialReduction_unitaryFrames {B : Type*} [TopologicalSpace B] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] [ContinuousFiberNorm F E] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {J : ∀ b, E b ≃ₗᵢ[ℝ] E b}
    {J₀ : unitary (V →L[ℝ] V)}
    (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
    (hJ₂ : ∀ b v, J b (J b v) = -v) (hJ₀ : ∀ v, (J₀ : V →L[ℝ] V) ((J₀ : V →L[ℝ] V) v) = -v)
    (hV : finrank ℝ V = 4) (hF : finrank ℝ F = 4) :
    IsLocallyTrivialReduction (proj : OrthonormalFrameBundle ℝ F E V → B)
      (Subgroup.centralizer {J₀}) (unitaryFrames F J J₀) := by
  have : Fact (finrank ℝ V = 4) := ⟨hV⟩
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  obtain ⟨β, hβ₁, hβ₃⟩ := exists_adapted_orthonormalBasis_four hJ₀ hV
  let cF := Module.finBasisOfFinrankEq ℝ F hF
  -- The local frame of the trivialization at `x`, corrected by `unitaryToAdaptedFourBasis`, is a
  -- continuous local unitary frame over `unitaryFrameBaseSet`.
  refine isLocallyTrivialReduction_of_forall_exists_section fun x ↦ ?_
  obtain ⟨j, hx⟩ := exists_mem_unitaryFrameBaseSet J cF β x
  exact ⟨_, isOpen_unitaryFrameBaseSet _ cF β (β j) hJ, hx, _,
    fun y hy ↦ ⟨mk_frame_localUnitaryFrame_mem_unitaryFrames hJ₂ hJ₀ hβ₁ hβ₃ hy, rfl⟩,
    continuousOn_mk_frame_localUnitaryFrame hJ₂ hJ⟩

/-- In rank four, the unitary frames of a continuous fibrewise orthogonal complex structure `J` are
locally trivial with fibre the centralizer of `J₀` in the orthogonal group, the unitary group
`U(V, J₀) ≅ U(2)`, by trivializations equivariant for its right action. This is the local
triviality of the reduction of the orthonormal frame bundle of `E` from `O(4)` to `U(2)` given
by `J`. -/
theorem exists_trivialization_unitaryFrames {B : Type*} [TopologicalSpace B] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {E : B → Type*} [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] [ContinuousFiberNorm F E] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {J : ∀ b, E b ≃ₗᵢ[ℝ] E b}
    {J₀ : unitary (V →L[ℝ] V)}
    (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
    (hJ₂ : ∀ b v, J b (J b v) = -v) (hJ₀ : ∀ v, (J₀ : V →L[ℝ] V) ((J₀ : V →L[ℝ] V) v) = -v)
    (hV : finrank ℝ V = 4) (hF : finrank ℝ F = 4) (x : B) :
    ∃ t : Trivialization (Subgroup.centralizer {J₀})
        (fun p : unitaryFrames F J J₀ ↦ (p : OrthonormalFrameBundle ℝ F E V).proj),
      x ∈ t.baseSet ∧ ∀ (g : Subgroup.centralizer {J₀}) (p : unitaryFrames F J J₀)
        (hgp : op (g : unitary (V →L[ℝ] V)) • (p : OrthonormalFrameBundle ℝ F E V) ∈
          unitaryFrames F J J₀),
        (p : OrthonormalFrameBundle ℝ F E V).proj ∈ t.baseSet →
          t ⟨_, hgp⟩ = ((t p).1, (t p).2 * g) :=
  isLocallyTrivialReduction_iff.1 (isLocallyTrivialReduction_unitaryFrames hJ hJ₂ hJ₀ hV hF) x

section Lift

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type w} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4) :=
  ⟨finrank_euclideanSpace_fin⟩

-- Instance search does not find `NormedStarGroup.to_continuousStar` for operators on
-- `EuclideanSpace`; with it the orthogonal group and its subgroups are topological groups.
local instance : ContinuousStar (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
  NormedStarGroup.to_continuousStar (E := EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))

open scoped Classical in
omit [ContinuousFiberNorm F E] in
variable (J J₀) in
/-- The corrected frame `localUnitaryFrame` where it is unitary, and an arbitrary unitary frame
elsewhere. -/
private def localUnitarySection [∀ x, Nonempty (ReductionFiber (unitaryFrames F J J₀) x)]
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] (cF : Module.Basis (Fin 4) ℝ F)
    (β : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))) (c : EuclideanSpace ℝ (Fin 4))
    (y : X) : ReductionFiber (unitaryFrames F J J₀) y :=
  if h : (⟨y, (localUnitaryFrame J e cF β c y).frame⟩ :
      OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin 4))) ∈ unitaryFrames F J J₀ then
    ⟨localUnitaryFrame J e cF β c y, h⟩
  else Classical.arbitrary _

omit [ContinuousFiberNorm F E] in
private theorem val_localUnitarySection [∀ x, Nonempty (ReductionFiber (unitaryFrames F J J₀) x)]
    {e : Trivialization F (π F E)} [e.IsLinear ℝ] {cF : Module.Basis (Fin 4) ℝ F}
    {β : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))} {c : EuclideanSpace ℝ (Fin 4)}
    (hJ₂ : ∀ b v, J b (J b v) = -v)
    (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
    (hβ : β 1 = (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (β 0) ∧
      β 3 = (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (β 2)) {y : X}
    (hy : y ∈ unitaryFrameBaseSet J e cF β c) :
    (localUnitarySection J J₀ e cF β c y).val = localUnitaryFrame J e cF β c y := by
  rw [localUnitarySection,
    dite_eq_left (mk_frame_localUnitaryFrame_mem_unitaryFrames hJ₂ hJ₀ hβ.1 hβ.2 hy)]

/-- The local sections of the unitary frames given by the corrected Gram–Schmidt frames
`localUnitaryFrame`: near `x`, that of the preferred trivialization of `E` at `x`, for a basis of
`F` and an orthonormal basis `β` of `ℝ⁴` adapted to `J₀` which do not depend on `x`, and a vector
`c` of `β` (`exists_sectionAt_unitarySectionAtlas_eq`). -/
def unitarySectionAtlas
    (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
    (hJ₂ : ∀ x v, J x (J x v) = -v)
    (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
    (hF : finrank ℝ F = 4) :
    PrincipalBundle.SectionAtlas (Subgroup.centralizer {J₀})
      (reductionLift (isLocallyTrivialReduction_unitaryFrames hJ hJ₂ hJ₀
        finrank_euclideanSpace_fin hF)).P :=
  let s := reductionLift (isLocallyTrivialReduction_unitaryFrames hJ hJ₂ hJ₀
        finrank_euclideanSpace_fin hF)
  have hs (x : X) : Nonempty (ReductionFiber (unitaryFrames F J J₀) x) := s.nonempty_P x
  let hβ := exists_adapted_orthonormalBasis_four hJ₀ finrank_euclideanSpace_fin
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  let cF := Module.finBasisOfFinrankEq ℝ F hF
  let hc := exists_mem_unitaryFrameBaseSet J cF hβ.choose
  { baseSet x := unitaryFrameBaseSet J (trivializationAt F E x) cF hβ.choose
      (hβ.choose (hc x).choose)
    isOpen_baseSet x := isOpen_unitaryFrameBaseSet _ cF _ _ hJ
    mem_baseSet x := (hc x).choose_spec
    sectionAt x := localUnitarySection J J₀ (trivializationAt F E x) cF hβ.choose
      (hβ.choose (hc x).choose)
    continuousOn_sectionAt x :=
      (isInducing_reductionLift_toFrame _).continuousOn_iff.2 <|
        (continuousOn_mk_frame_localUnitaryFrame hJ₂ hJ).congr fun y hy ↦
          congrArg (fun φ : Fiber ℝ F E (EuclideanSpace ℝ (Fin 4)) y ↦
            (⟨y, φ.frame⟩ : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin 4))))
            (val_localUnitarySection hJ₂ hJ₀ hβ.choose_spec hy) }

/-- **The unitary frame bundle** of a rank-four bundle with a continuous fibrewise orthogonal
complex structure `J`, as a lift of the orthonormal frame bundle along
`U(2) = U(ℝ⁴, J₀) ⊆ SO(4)`: the reduction of the structure group to `U(2)` given by `J`. Its atlas
consists of the trivializations of the corrected Gram–Schmidt frames `unitarySectionAtlas`, so that
the bundle is smooth when `E`, its metric and `J` are. -/
@[expose] def unitaryFrameLift
    (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
    (hJ₂ : ∀ x v, J x (J x v) = -v)
    (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
    (hF : finrank ℝ F = 4) :
    OrthonormalFrameLift F E 4 (Subgroup.centralizer {J₀})
      ((euclideanLinearEquivHom ℝ (Fin 4)).comp (Subgroup.centralizer {J₀}).subtype) :=
  (reductionLift (isLocallyTrivialReduction_unitaryFrames hJ hJ₂ hJ₀
        finrank_euclideanSpace_fin hF)).withSectionAtlas
    (unitarySectionAtlas hJ hJ₂ hJ₀ hF)

variable (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
  (hJ₂ : ∀ x v, J x (J x v) = -v)
  (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (hF : finrank ℝ F = 4)

@[simp]
theorem unitaryFrameLift_P :
    (unitaryFrameLift hJ hJ₂ hJ₀ hF).P = ReductionFiber (unitaryFrames F J J₀) :=
  (rfl)

/-- The frame of a point of the unitary frame bundle is that unitary frame itself. -/
@[simp]
theorem unitaryFrameLift_toFrame
    (p : TotalSpace (Subgroup.centralizer {J₀}) (ReductionFiber (unitaryFrames F J J₀))) :
    (unitaryFrameLift hJ hJ₂ hJ₀ hF).toFrame p = ⟨p.proj, p.snd.val.frame⟩ :=
  (rfl)

/-- The frame of a point over `x` of the unitary frame bundle is that unitary frame itself. -/
@[simp]
theorem frameAt_unitaryFrameLift {x : X} (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) :
    (unitaryFrameLift hJ hJ₂ hJ₀ hF).frameAt p = p.val.frame :=
  OrthonormalFrameBundle.mk_eq_mk_iff.1 ((OrthonormalFrameLift.toFrame_mk _ p).symm.trans
    (unitaryFrameLift_toFrame hJ hJ₂ hJ₀ hF ⟨x, p⟩))

/-- The total space of the unitary frame bundle carries the topology induced from the orthonormal
frame bundle, so that continuity of a map into it can be tested on the underlying frames. -/
theorem isInducing_unitaryFrameLift_toFrame :
    Topology.IsInducing (unitaryFrameLift hJ hJ₂ hJ₀ hF).toFrame :=
  isInducing_reductionLift_toFrame (isLocallyTrivialReduction_unitaryFrames hJ hJ₂ hJ₀
        finrank_euclideanSpace_fin hF)

/-- Near `x`, the atlas of the unitary frame bundle is given by the corrected Gram–Schmidt frame
`localUnitaryFrame` of the preferred trivialization of `E` at `x`, for some constant data
`cF`, `β` and `c`. -/
theorem exists_sectionAt_unitarySectionAtlas_eq (x : X) :
    ∃ (cF : Module.Basis (Fin 4) ℝ F) (β : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
      (c : EuclideanSpace ℝ (Fin 4)),
      (unitarySectionAtlas hJ hJ₂ hJ₀ hF).baseSet x =
        unitaryFrameBaseSet J (trivializationAt F E x) cF β c ∧
      ∀ y ∈ unitaryFrameBaseSet J (trivializationAt F E x) cF β c,
        ((unitarySectionAtlas hJ hJ₂ hJ₀ hF).sectionAt x y).val =
          localUnitaryFrame J (trivializationAt F E x) cF β c y :=
  have (x : X) : Nonempty (ReductionFiber (unitaryFrames F J J₀) x) :=
    (unitaryFrameLift hJ hJ₂ hJ₀ hF).nonempty_P x
  ⟨_, _, _, rfl, fun _ hy ↦ val_localUnitarySection hJ₂ hJ₀
    (exists_adapted_orthonormalBasis_four hJ₀ finrank_euclideanSpace_fin).choose_spec hy⟩

/-! ### Changing the model complex structure -/

section ChangeComplexStructure

variable (e : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 0) = e 1)
  (h₂ : (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e 2) = e 3)
  {J₀' : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hJ₀' : ∀ v, (J₀' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
    ((J₀' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
  (e' : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)))
  (h₀' : (J₀' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e' 0) = e' 1)
  (h₂' : (J₀' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e' 2) = e' 3)
  {g : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}
  (hg : ∀ i, (g : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) (e i) = e' i)

/-- **Changing the model complex structure of a unitary frame.** For unitary frames `e` of the
model complex structure `J₀` and `e'` of `J₀'`, and the orthogonal transformation `g` with
`g eᵢ = e'ᵢ`, the unitary frame `p ∘ g⁻¹` for `J₀'` attached to a unitary frame `p` for `J₀`. -/
noncomputable def unitaryFrameChange {x : X} (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) :
    (unitaryFrameLift hJ hJ₂ hJ₀' hF).P x :=
  ⟨op g⁻¹ • p.val, mk_mem_unitaryFrames_iff.2 fun v ↦ by
    simp only [Fiber.frame_smul_apply, unop_op]
    rw [e.inv_apply_apply_eq_apply_inv_apply hJ₀ h₀ h₂ e' hJ₀' h₀' h₂' hg]
    exact mk_mem_unitaryFrames_iff.1 p.property _⟩

/-- The unitary frame `unitaryFrameChange` attached to `p` is the orthonormal frame `p ∘ g⁻¹`. -/
@[simp]
theorem val_unitaryFrameChange {x : X} (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x) :
    (unitaryFrameChange hJ hJ₂ hJ₀ hF e h₀ h₂ hJ₀' e' h₀' h₂' hg p).val = op g⁻¹ • p.val :=
  (rfl)

/-- The unitary frames for `J₀` and for `J₀'` correspond continuously under
`unitaryFrameChange`. -/
theorem continuous_unitaryFrameChange :
    Continuous fun p : TotalSpace (Subgroup.centralizer {J₀})
        (unitaryFrameLift hJ hJ₂ hJ₀ hF).P ↦
      TotalSpace.mk' (Subgroup.centralizer {J₀'}) p.proj
        (unitaryFrameChange hJ hJ₂ hJ₀ hF e h₀ h₂ hJ₀' e' h₀' h₂' hg p.snd) := by
  have : FiniteDimensional ℝ F := .of_finrank_pos (by omega)
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = finrank ℝ F) :=
    ⟨by rw [finrank_euclideanSpace_fin, hF]⟩
  -- The topology of a reduction is induced from the orthonormal frames, on which `g⁻¹` acts
  -- continuously.
  have h : Continuous fun p : TotalSpace (Subgroup.centralizer {J₀})
      (unitaryFrameLift hJ hJ₂ hJ₀ hF).P ↦
        TotalSpace.mk' (unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)))
          p.proj p.snd.val :=
    continuous_induced_dom
  exact continuous_induced_rng.2 (h.totalSpaceMk_smul continuous_const)

/-- `unitaryFrameChange` intertwines the action of `h` on the unitary frames for `J₀` with the
action of `g h g⁻¹` on those for `J₀'`. -/
theorem unitaryFrameChange_smul {x : X} (p : (unitaryFrameLift hJ hJ₂ hJ₀ hF).P x)
    (h : Subgroup.centralizer {J₀}) :
    unitaryFrameChange hJ hJ₂ hJ₀ hF e h₀ h₂ hJ₀' e' h₀' h₂' hg (op h • p) =
      op (⟨_, e.mul_mul_inv_mem_centralizer hJ₀ h₀ h₂ e' hJ₀' h₀' h₂' hg h⟩ :
        Subgroup.centralizer {J₀'}) •
          unitaryFrameChange hJ hJ₂ hJ₀ hF e h₀ h₂ hJ₀' e' h₀' h₂' hg p :=
  Subtype.ext <| by
    -- The fibre `P x` is the reduction fibre only up to unfolding `unitaryFrameLift`
    -- (`unitaryFrameLift_P`), so `rw` cannot see the subgroup action: it is the action on frames
    -- (`ReductionFiber.val_smul`).
    rw [val_unitaryFrameChange]
    refine (congrArg (op g⁻¹ • ·) (ReductionFiber.val_smul (op h) p)).trans
      (Eq.trans ?_ (ReductionFiber.val_smul _ _).symm)
    rw [val_unitaryFrameChange, unop_op, unop_op, smul_smul, smul_smul, ← op_mul, ← op_mul]
    congr 1
    group

end ChangeComplexStructure

end Lift

end TauCeti.OrthonormalFrameBundle
