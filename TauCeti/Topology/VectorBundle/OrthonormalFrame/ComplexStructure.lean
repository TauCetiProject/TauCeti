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
frame trivializes the unitary frames, through the construction shared by such reductions
(`TauCeti.OrthonormalFrameBundle.exists_trivialization_of_continuousOn_smul_mem`).

For `V = ℝ⁴` the unitary frames are then a lift of the orthonormal frame bundle along
`U(2) = U(ℝ⁴, J₀) ⊆ SO(4)` (`TauCeti.OrthonormalFrameBundle.unitaryFrameLift`), the reduction to
`U(2)` given by `J`. With the canonical lift `U(2) → Spinᶜ(4)` this is the input of the canonical
`Spinᶜ` structure of an almost Hermitian four-manifold
(`TauCeti.OrthonormalFrameLift.extendSpinC`).

## Main definitions

* `TauCeti.OrthonormalFrameBundle.unitaryFrames F J J₀`: the orthonormal frames carrying `J₀` to
  `J`.
* The instance `TauCeti.OrthonormalFrameBundle.SMulMemIff (Subgroup.centralizer {J₀})
  (unitaryFrames F J J₀)`, giving the right action of the centralizer on the unitary frames.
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

/-- The complex structure `J` read in the local Gram–Schmidt frame `σ` of `e`:
`σ_y⁻¹ ∘ J y ∘ σ_y`. -/
private def localStructure (y : B) : unitary (V →L[ℝ] V) :=
  Unitary.linearIsometryEquiv.symm
    (((e.orthonormalFrameAt cF β y).trans (J y)).trans (e.orthonormalFrameAt cF β y).symm)

omit [ContinuousFiberNorm F E] [FiniteDimensional ℝ V] [Fact (finrank ℝ V = 4)] in
/-- The local frame carries `localStructure` to `J`. -/
private theorem orthonormalFrameAt_localStructure (y : B) (v : V) :
    e.orthonormalFrameAt cF β y ((localStructure J e cF β y : V →L[ℝ] V) v) =
      J y (e.orthonormalFrameAt cF β y v) := by
  simp [localStructure]

omit [ContinuousFiberNorm F E] [FiniteDimensional ℝ V] [Fact (finrank ℝ V = 4)] in
variable {J} in
private theorem localStructure_localStructure (hJ₂ : ∀ b v, J b (J b v) = -v) (y : B) (v : V) :
    (localStructure J e cF β y : V →L[ℝ] V) ((localStructure J e cF β y : V →L[ℝ] V) v) = -v :=
  (e.orthonormalFrameAt cF β y).injective (by
    rw [orthonormalFrameAt_localStructure, orthonormalFrameAt_localStructure, hJ₂, map_neg])

omit [Fact (finrank ℝ V = 4)] in
variable {J} in
/-- If `J` is continuous on the total space, `localStructure` is continuous over the base set
of `e`. -/
private theorem continuousOn_localStructure
    (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E)) :
    ContinuousOn (localStructure J e cF β) e.baseSet := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_clm_apply.2 fun v ↦ ?_)
  refine ((e.continuousOn_orthonormalFrameAt_symm cF β).comp
    (hJ.comp_continuousOn (e.continuousOn_totalSpaceMk_orthonormalFrameAt cF β v))
      fun y hy ↦ hy).congr fun y _ ↦ ?_
  simp [localStructure]

/-- The points of the base set of `e` over which `c` lies outside the complex line of `β 0` for
`localStructure`: there the local frame can be corrected to a unitary frame. -/
private def goodSet : Set B :=
  {y | y ∈ e.baseSet ∧
    (localStructure J e cF β y : V →L[ℝ] V).complexLineResidual (β 0) c ≠ 0}

omit [Fact (finrank ℝ V = 4)] in
variable {J} in
private theorem isOpen_goodSet
    (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E)) :
    IsOpen (goodSet J e cF β c) :=
  ((ContinuousLinearMap.continuous_complexLineResidual (β 0) c).comp_continuousOn
    (continuous_subtypeVal.comp_continuousOn
      (continuousOn_localStructure e cF β hJ))).isOpen_inter_preimage e.open_baseSet isOpen_ne

variable {J e cF β c}

/-- Over the good set, the local frame of `e`, corrected by `unitaryToAdaptedFourBasis`, is unitary,
when `β` is adapted to `J₀`. -/
private theorem smul_symm_apply_one_mem_unitaryFrames (hJ₂ : ∀ b v, J b (J b v) = -v)
    (hJ₀ : ∀ v, (J₀ : V →L[ℝ] V) ((J₀ : V →L[ℝ] V) v) = -v) (hβ₁ : β 1 = (J₀ : V →L[ℝ] V) (β 0))
    (hβ₃ : β 3 = (J₀ : V →L[ℝ] V) (β 2)) {y : B} (hy : y ∈ goodSet J e cF β c) :
    op (β.unitaryToAdaptedFourBasis c (localStructure J e cF β y)) •
      (e.orthonormalFrameBundle cF β).toOpenPartialHomeomorph.symm (y, 1) ∈
        unitaryFrames F J J₀ := by
  simp only [e.orthonormalFrameBundle_symm_apply' cF β, op_one, one_smul, mem_unitaryFrames_iff,
    frame_smul_apply, proj_smul, unop_op]
  intro v
  rw [← OrthonormalBasis.apply_unitaryToAdaptedFourBasis_apply hJ₀ hβ₁ hβ₃
    (localStructure_localStructure e cF β hJ₂ y) hy.2 v]
  exact orthonormalFrameAt_localStructure J e cF β y _

/-- The correction `unitaryToAdaptedFourBasis` of `localStructure` is continuous over the good
set. -/
private theorem continuousOn_unitaryToAdaptedFourBasis_localStructure
    (hJ₂ : ∀ b v, J b (J b v) = -v)
    (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E)) :
    ContinuousOn (fun y ↦ β.unitaryToAdaptedFourBasis c (localStructure J e cF β y))
      (goodSet J e cF β c) :=
  (OrthonormalBasis.continuousOn_unitaryToAdaptedFourBasis β c).comp
    ((continuousOn_localStructure e cF β hJ).mono fun _ hy ↦ hy.1)
    fun y hy ↦ ⟨localStructure_localStructure e cF β hJ₂ y, hy.2⟩

end Trivialization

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
          t ⟨_, hgp⟩ = ((t p).1, (t p).2 * g) := by
  have : Fact (finrank ℝ V = 4) := ⟨hV⟩
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  -- An orthonormal basis `β` of `V` adapted to `J₀`, `β 1 = J₀ (β 0)` and `β 3 = J₀ (β 2)`.
  let J₀' : AlmostComplexStructure V := .ofContinuousLinearMap (J₀ : V →L[ℝ] V) hJ₀
  -- `ofContinuousLinearMap_apply` rewrites `J₀' v` to `J₀ v`: this lets `Unitary.norm_map J₀` say
  -- that `J₀'` preserves norms, and lets `hβ₁`, `hβ₃` state the frame relations directly for
  -- `(J₀ : V →L[ℝ] V)`.
  obtain ⟨β₀, hβ₀⟩ := J₀'.exists_adapted_orthonormalBasis
    (fun v ↦ by simpa [J₀'] using Unitary.norm_map J₀ v) 2
    (hV.trans (by norm_num))
  let β : OrthonormalBasis (Fin 4) ℝ V := β₀.reindex (finCongr (by norm_num))
  have hβ₁ : β 1 = (J₀ : V →L[ℝ] V) (β 0) := by simpa [β, J₀'] using hβ₀ 0
  have hβ₃ : β 3 = (J₀ : V →L[ℝ] V) (β 2) := by simpa [β, J₀'] using hβ₀ 1
  let e := trivializationAt F E x
  let cF := Module.finBasisOfFinrankEq ℝ F hF
  -- Some vector of `β` lies outside the complex line of `β 0` for `J` read at `x`.
  obtain ⟨j, hj⟩ := ContinuousLinearMap.exists_complexLineResidual_ne_zero (by omega)
    (localStructure J e cF β x : V →L[ℝ] V) (β 0) β.toBasis
  rw [OrthonormalBasis.coe_toBasis] at hj
  have hx : x ∈ goodSet J e cF β (β j) := ⟨mem_baseSet_trivializationAt F E x, hj⟩
  -- The local frame of `e`, corrected by `unitaryToAdaptedFourBasis`, is a continuous local unitary
  -- frame over the good set.
  obtain ⟨t, ht, hteq⟩ := exists_trivialization_of_continuousOn_smul_mem
    (H := Subgroup.centralizer {J₀}) (U := goodSet J e cF β (β j))
    (fun _ hy ↦ (e.baseSet_orthonormalFrameBundle cF β).symm ▸ hy.1)
    (fun _ hy ↦ smul_symm_apply_one_mem_unitaryFrames hJ₂ hJ₀ hβ₁ hβ₃ hy)
    (isOpen_goodSet e cF β (β j) hJ)
    (continuousOn_unitaryToAdaptedFourBasis_localStructure hJ₂ hJ)
    hx
  exact ⟨t, ht ▸ hx, fun g p hgp hp ↦ hteq g p hgp (ht ▸ hp)⟩

section Lift

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type w} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] {J : ∀ x, E x ≃ₗᵢ[ℝ] E x}
  {J₀ : unitary (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))}

/-- **The unitary frame bundle** of a rank-four bundle with a continuous fibrewise orthogonal
complex structure `J`, as a lift of the orthonormal frame bundle along
`U(2) = U(ℝ⁴, J₀) ⊆ SO(4)`: the reduction of the structure group to `U(2)` given by `J`. -/
@[expose] def unitaryFrameLift
    (hJ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, J v.proj v.snd⟩ : TotalSpace F E))
    (hJ₂ : ∀ x v, J x (J x v) = -v)
    (hJ₀ : ∀ v, (J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
      ((J₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) v) = -v)
    (hF : finrank ℝ F = 4) :
    OrthonormalFrameLift F E 4 (Subgroup.centralizer {J₀})
      ((euclideanLinearEquivHom ℝ (Fin 4)).comp (Subgroup.centralizer {J₀}).subtype) :=
  reductionLift <| isLocallyTrivialReduction_iff.2 <|
    exists_trivialization_unitaryFrames hJ hJ₂ hJ₀ finrank_euclideanSpace_fin hF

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
