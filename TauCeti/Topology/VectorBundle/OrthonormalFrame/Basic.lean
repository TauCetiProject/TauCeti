/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import TauCeti.Topology.FiberBundle.Proper
public import TauCeti.Topology.VectorBundle.GramSchmidt
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Topology.Maps.IsEmpty
import TauCeti.Topology.Maps.Proper.Basic

/-!
# The orthonormal frame bundle of a Riemannian or Hermitian vector bundle

Let `𝕜` be `ℝ` or `ℂ` (an `RCLike` field), let `E → B` be a vector bundle over `𝕜` with model fibre
`F` whose fibres carry inner products with continuous norm (`TauCeti.ContinuousFiberNorm`; for
`𝕜 = ℝ` this holds for continuous Riemannian bundles), and let `V` be an inner product space over
`𝕜`. An orthonormal frame of the fibre `E b` modelled on `V` is a linear isometric equivalence
`V ≃ₗᵢ[𝕜] E b`; when `V` is `EuclideanSpace 𝕜 (Fin n)` this is an ordered orthonormal basis of
`E b`. The orthonormal frame bundle `TauCeti.OrthonormalFrameBundle 𝕜 F E V` is the set of pairs
of a base point and an orthonormal frame of the fibre over it. It carries the topology of
pointwise convergence of frames in the total space of `E`: a map into it is continuous exactly
when, for every `v : V`, the image of `v` under the frame is a continuous map into the total space
(`TauCeti.OrthonormalFrameBundle.continuous_iff`). For `𝕜 = ℝ` this is the orthonormal frame
bundle of a Riemannian vector bundle, with structure group the orthogonal group `O(n)`; for
`𝕜 = ℂ` it is the unitary frame bundle of a Hermitian vector bundle, with structure group the
unitary group `U(n)`.

The unitary group of `V`, as the group `unitary (V →L[𝕜] V)` of unitary elements of the operator
algebra with its operator-norm topology, acts on the right by precomposition. When `V` is
finite-dimensional the action is continuous, and on each fibre it is free
(`TauCeti.OrthonormalFrameBundle.smul_eq_self_iff`) and transitive
(`TauCeti.OrthonormalFrameBundle.exists_smul_eq_iff`).

A linear trivialization `e` of `E`, a model basis `c` of `F` and an orthonormal basis `b` of `V`
with a common finite index type give a local orthonormal frame over `e.baseSet`
(`Bundle.Trivialization.orthonormalFrame`): Gram–Schmidt applied to the inverse images of `c`,
matched with `b`. It is a continuous local section of the frame bundle
(`Bundle.Trivialization.continuous_orthonormalFrame`). Dividing by it trivializes the frame bundle
over `e.baseSet` with fibre the unitary group (`Bundle.Trivialization.orthonormalFrameBundle`),
and this trivialization is equivariant for the right action
(`Bundle.Trivialization.orthonormalFrameBundle_smul`). So when `V` has the dimension of `F`, the
orthonormal frame bundle is locally trivial with structure group the unitary group of `V`, by
trivializations equivariant for the action
(`TauCeti.OrthonormalFrameBundle.exists_trivialization`).

The frame bundle recovers `E` as its associated bundle with fibre the standard representation of
the unitary group on `V`. Two pairs of a frame and a vector give the same point `p v` of the
total space exactly when they have the form `(p, g w)` and `(p • g, w)`
(`TauCeti.OrthonormalFrameBundle.totalSpaceMk_frame_apply_eq_iff`), and applying frames to vectors
is an open map (`TauCeti.OrthonormalFrameBundle.isOpenMap_totalSpaceMk_frame_apply`): local frames
through a given frame provide continuous local sections. So when `V` has the dimension of `F`, the
quotient of `OrthonormalFrameBundle 𝕜 F E V × V` by this relation is homeomorphic to the total
space of `E` (`TauCeti.OrthonormalFrameBundle.associatedHomeomorph`).

## Main definitions

* `TauCeti.OrthonormalFrameBundle 𝕜 F E V`: the orthonormal frames of the fibres of `E` modelled
  on `V`, with the right action of `unitary (V →L[𝕜] V)`.
* `TauCeti.OrthonormalFrameBundle.coord`: a frame read in a linear trivialization, as a linear map
  `V →L[𝕜] F`; over the base set of the trivialization these form a continuous family
  (`TauCeti.OrthonormalFrameBundle.continuousOn_coord`).
* `Bundle.Trivialization.orthonormalFrame`: the Gram–Schmidt orthonormal frame over the base set
  of a linear trivialization.
* `Bundle.Trivialization.orthonormalFrameAt`: that frame extended to every point of the base;
  reading vectors in it is continuous over the base set
  (`Bundle.Trivialization.continuousOn_orthonormalFrameAt_symm`), and so is applying it to a fixed
  vector (`Bundle.Trivialization.continuousOn_totalSpaceMk_orthonormalFrameAt`).
* `Bundle.Trivialization.orthonormalFrameBundle`: the induced trivialization of the frame bundle.
* `TauCeti.OrthonormalFrameBundle.frameDivision`: the unitary transformation `φ⁻¹ ∘ ψ` carrying a
  frame `φ` to a frame `ψ` of the same fibre; it depends continuously on continuous families of
  frames (`TauCeti.OrthonormalFrameBundle.continuousOn_frameDivision`).
* `TauCeti.OrthonormalFrameBundle.associatedRel`: the relation `(p, g w) ∼ (p • g, w)` on pairs of
  a frame and a vector, whose quotient is the associated bundle with fibre `V`.
* `TauCeti.OrthonormalFrameBundle.associatedHomeomorph`: the homeomorphism from that associated
  bundle onto the total space of `E`.

## Main results

* `TauCeti.OrthonormalFrameBundle.continuous_totalSpaceMk_frame_apply`: applying frames to vectors
  is jointly continuous.
* `TauCeti.OrthonormalFrameBundle.continuousOn_frame_symm_apply`,
  `TauCeti.OrthonormalFrameBundle.continuous_frame_symm_apply`: vectors read in frames,
  `y ↦ (f y).frame.symm (w y)`, depend continuously on the frames and the vectors; in particular a
  continuous section read in the frames, `p ↦ p.frame.symm (σ p.proj)`, is continuous.
* `Bundle.Trivialization.continuous_orthonormalFrame`,
  `Bundle.Trivialization.continuous_orthonormalFrame_symm_apply`: the local orthonormal frame is a
  continuous local section, and reading vectors in it is continuous.
* `TauCeti.continuous_totalSpaceMk_apply_of_orthonormalFrame`: a family of operators on the fibres
  acts continuously on the total space when it is continuous read in the local orthonormal frames.
* `TauCeti.OrthonormalFrameBundle.smul_eq_self_iff`,
  `TauCeti.OrthonormalFrameBundle.exists_smul_eq_iff`: the action is free and transitive on fibres.
* `TauCeti.OrthonormalFrameBundle.exists_trivialization`: the frame bundle is locally trivial,
  equivariantly for the action.
* `TauCeti.OrthonormalFrameBundle.isProperMap_proj`: for a finite-dimensional frame domain,
  the projection of the frame bundle is proper,
  so the frames over a compact set of the base form a compact set.
* `TauCeti.OrthonormalFrameBundle.exists_subseq_tendsto`: over a first-countable base with
  finite-dimensional model fibre, frames over converging base points have a convergent subsequence
  over the limiting point.
* `TauCeti.OrthonormalFrameBundle.isOpenQuotientMap_totalSpaceMk_frame_apply`: applying frames to
  vectors is an open quotient map onto the total space of `E`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §2 (Euclidean vector bundles and orthonormal frames by Gram–Schmidt).
* D. Husemoller, *Fibre Bundles*, third edition, Graduate Texts in Mathematics 20, Springer
  (1994), Chapter 4 (principal bundles and their associated fibre bundles) and Chapter 5, §§4–5
  (the principal bundle of orthonormal frames).
* Properness of the projection without a model-fibre dimension hypothesis
  (`TauCeti.OrthonormalFrameBundle.isProperMap_proj`) draws on
  [lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions) and
  [PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).
-/

public section

noncomputable section

open Bundle Set InnerProductSpace MulOpposite
open scoped Topology

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} {F : Type*} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace 𝕜 (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

namespace TauCeti

/-- The orthonormal frame bundle of the vector bundle `E` with model fibre `F` and fibre inner
products over `𝕜`,
modelled on the inner product space `V`: the pairs of a point of the base and a linear isometric
equivalence from `V` to the fibre over it. The model fibre `F` enters only through the topology,
which is read in the total space of `E`. -/
structure OrthonormalFrameBundle (𝕜 : Type*) [RCLike 𝕜] (F : Type*) (E : B → Type*)
    [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace 𝕜 (E x)] (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] where
  /-- The base point. -/
  proj : B
  /-- The orthonormal frame of the fibre over the base point. -/
  frame : V ≃ₗᵢ[𝕜] E proj

namespace OrthonormalFrameBundle

/-- Two frames over the same base point are equal exactly when they are equal as linear isometric
equivalences. -/
theorem mk_eq_mk_iff {b : B} {φ ψ : V ≃ₗᵢ[𝕜] E b} :
    (⟨b, φ⟩ : OrthonormalFrameBundle 𝕜 F E V) = ⟨b, ψ⟩ ↔ φ = ψ := by
  constructor
  · exact fun h ↦ eq_of_heq (OrthonormalFrameBundle.mk.inj h).2
  · rintro rfl
    rfl

/-- A frame equals the frame over any base point equal to its own, transported to that point. -/
theorem eq_mk_of_proj_eq {b : B} (p : OrthonormalFrameBundle 𝕜 F E V) (h : p.proj = b) :
    p = ⟨b, (h ▸ p.frame : V ≃ₗᵢ[𝕜] E b)⟩ := by
  cases p
  cases h
  rfl

/-- Two orthonormal frames of a bundle modelled on `EuclideanSpace 𝕜 (Fin n)` are equal when they
send every coordinate vector to the same point of the total space. -/
theorem ext_totalSpaceMk {n : ℕ} {q q' : OrthonormalFrameBundle 𝕜 F E (EuclideanSpace 𝕜 (Fin n))}
    (h : ∀ v : Fin n → 𝕜, TotalSpace.mk' F q.proj (q.frame (WithLp.toLp 2 v)) =
      TotalSpace.mk' F q'.proj (q'.frame (WithLp.toLp 2 v))) : q = q' := by
  obtain ⟨b, φ⟩ := q
  obtain ⟨b', ψ⟩ := q'
  obtain rfl : b = b' := congrArg TotalSpace.proj (h 0)
  refine mk_eq_mk_iff.2 (LinearIsometryEquiv.ext fun w ↦ ?_)
  simpa using TotalSpace.mk_inj.1 (h (WithLp.ofLp w))

section Action

variable [CompleteSpace V]

/-- The right action of the unitary group `unitary (V →L[𝕜] V)` on orthonormal frames by
precomposition: `op g` carries the frame `φ` to `φ ∘ g`. -/
instance : MulAction (unitary (V →L[𝕜] V))ᵐᵒᵖ (OrthonormalFrameBundle 𝕜 F E V) where
  smul g p := ⟨p.proj, (Unitary.linearIsometryEquiv g.unop).trans p.frame⟩
  -- By the definition of `smul`, both sides of each action law are frames over `p.proj`, so
  -- `mk_eq_mk_iff` reduces the law to an identity of linear isometric equivalences. In
  -- `mul_smul`, the frame of `h • p` is by definition the composite that `trans_assoc` expects.
  one_smul p := mk_eq_mk_iff.2 <| by
    rw [unop_one, map_one, LinearIsometryEquiv.one_def, LinearIsometryEquiv.refl_trans]
  mul_smul g h p := mk_eq_mk_iff.2 <| by
    rw [unop_mul, map_mul, LinearIsometryEquiv.mul_def]
    exact LinearIsometryEquiv.trans_assoc _ _ _

/-- The action preserves the base point. -/
@[simp]
theorem proj_smul (g : (unitary (V →L[𝕜] V))ᵐᵒᵖ) (p : OrthonormalFrameBundle 𝕜 F E V) :
    (g • p).proj = p.proj :=
  rfl

/-- The action precomposes the frame with the unitary transformation. -/
@[simp]
theorem frame_smul_apply (g : (unitary (V →L[𝕜] V))ᵐᵒᵖ) (p : OrthonormalFrameBundle 𝕜 F E V)
    (v : V) : (g • p).frame v = p.frame ((g.unop : V →L[𝕜] V) v) :=
  rfl

/-- The action is free: only the identity fixes a frame. -/
@[simp]
theorem smul_eq_self_iff {g : unitary (V →L[𝕜] V)} {p : OrthonormalFrameBundle 𝕜 F E V} :
    op g • p = p ↔ g = 1 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact one_smul _ p⟩
  obtain ⟨b, φ⟩ := p
  have hφ : (Unitary.linearIsometryEquiv g).trans φ = φ := mk_eq_mk_iff.1 h
  refine Unitary.linearIsometryEquiv.injective ?_
  rw [map_one, LinearIsometryEquiv.one_def]
  ext v
  simpa using congrArg (fun ψ : V ≃ₗᵢ[𝕜] E b ↦ φ.symm (ψ v)) hφ

/-- The **division of two frames** `φ, ψ` of the same fibre: the unitary transformation `φ⁻¹ ∘ ψ`
of `V`, which carries `φ` to `ψ` (`TauCeti.OrthonormalFrameBundle.op_frameDivision_smul`). -/
def frameDivision {b : B} (φ ψ : V ≃ₗᵢ[𝕜] E b) : unitary (V →L[𝕜] V) :=
  Unitary.linearIsometryEquiv.symm (ψ.trans φ.symm)

@[simp]
theorem linearIsometryEquiv_frameDivision {b : B} (φ ψ : V ≃ₗᵢ[𝕜] E b) :
    Unitary.linearIsometryEquiv (frameDivision φ ψ) = ψ.trans φ.symm := by
  simp [frameDivision]

@[simp]
theorem coe_frameDivision_apply {b : B} (φ ψ : V ≃ₗᵢ[𝕜] E b) (v : V) :
    (frameDivision φ ψ : V →L[𝕜] V) v = φ.symm (ψ v) := by
  simp [frameDivision]

/-- The frame `φ` moved by the division `φ⁻¹ ∘ ψ` is `ψ`. -/
theorem op_frameDivision_smul {b : B} (φ ψ : V ≃ₗᵢ[𝕜] E b) :
    op (frameDivision φ ψ) • (⟨b, φ⟩ : OrthonormalFrameBundle 𝕜 F E V) = ⟨b, ψ⟩ :=
  mk_eq_mk_iff.2 <| LinearIsometryEquiv.ext fun v ↦ by simp [frameDivision]

/-- The action is transitive on fibres: two frames differ by a unitary transformation exactly
when they lie over the same base point. -/
theorem exists_smul_eq_iff {p q : OrthonormalFrameBundle 𝕜 F E V} :
    (∃ g : unitary (V →L[𝕜] V), op g • p = q) ↔ p.proj = q.proj := by
  refine ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun h ↦ ?_⟩
  obtain ⟨b, φ⟩ := p
  obtain ⟨b', ψ⟩ := q
  obtain rfl : b = b' := h
  exact ⟨frameDivision φ ψ, op_frameDivision_smul φ ψ⟩

/-- Two frames applied to two vectors give the same point of the total space exactly when the
pairs differ by a unitary transformation, as `(p, g w)` and `(p • g, w)` do. -/
theorem totalSpaceMk_frame_apply_eq_iff {p q : OrthonormalFrameBundle 𝕜 F E V}
    {v w : V} :
    (⟨p.proj, p.frame v⟩ : TotalSpace F E) = ⟨q.proj, q.frame w⟩ ↔
      ∃ g : unitary (V →L[𝕜] V), q = op g • p ∧ v = (g : V →L[𝕜] V) w := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨g, rfl⟩ := exists_smul_eq_iff.2 (congrArg TotalSpace.proj h)
    exact ⟨g, rfl, p.frame.injective ((TotalSpace.mk_inj.1 h).trans (frame_smul_apply _ _ _))⟩
  · rintro ⟨g, rfl, rfl⟩
    rfl

variable (𝕜 F E V) in
/-- The relation on pairs of an orthonormal frame and a vector of `V` whose quotient is the vector
bundle associated to the orthonormal frame bundle and the standard representation of the
unitary group on `V`: the pair `(p, g w)` is related to `(p • g, w)`. -/
def associatedRel : Setoid (OrthonormalFrameBundle 𝕜 F E V × V) where
  r x y := ∃ g : unitary (V →L[𝕜] V), y.1 = op g • x.1 ∧ x.2 = (g : V →L[𝕜] V) y.2
  -- By `totalSpaceMk_frame_apply_eq_iff`, the relation says that the two pairs give the same
  -- point of the total space.
  iseqv.refl _ := totalSpaceMk_frame_apply_eq_iff.1 rfl
  iseqv.symm h := totalSpaceMk_frame_apply_eq_iff.1 (totalSpaceMk_frame_apply_eq_iff.2 h).symm
  iseqv.trans h h' := totalSpaceMk_frame_apply_eq_iff.1
    ((totalSpaceMk_frame_apply_eq_iff.2 h).trans (totalSpaceMk_frame_apply_eq_iff.2 h'))

/-- Unfolds `associatedRel`: two pairs are related when they differ by a unitary
transformation. -/
theorem associatedRel_iff {x y : OrthonormalFrameBundle 𝕜 F E V × V} :
    associatedRel 𝕜 F E V x y ↔
      ∃ g : unitary (V →L[𝕜] V), y.1 = op g • x.1 ∧ x.2 = (g : V →L[𝕜] V) y.2 :=
  Iff.rfl

/-- The relation `associatedRel` is the kernel of applying frames to vectors. -/
theorem associatedRel_eq_ker :
    associatedRel 𝕜 F E V =
      Setoid.ker fun x : OrthonormalFrameBundle 𝕜 F E V × V ↦
        (⟨x.1.proj, x.1.frame x.2⟩ : TotalSpace F E) :=
  Setoid.ext fun _ _ ↦ totalSpaceMk_frame_apply_eq_iff.symm

end Action

variable [TopologicalSpace (TotalSpace F E)]

/-- The topology of pointwise convergence of frames: the coarsest topology for which applying
the frames to each vector of `V` is continuous into the total space of `E`. -/
instance : TopologicalSpace (OrthonormalFrameBundle 𝕜 F E V) :=
  .induced (fun p v ↦ (⟨p.proj, p.frame v⟩ : TotalSpace F E)) Pi.topologicalSpace

/-- A map into the orthonormal frame bundle is continuous exactly when its frames, applied to each
vector of `V`, give continuous maps into the total space of `E`. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → OrthonormalFrameBundle 𝕜 F E V} :
    Continuous f ↔ ∀ v, Continuous fun x ↦ (⟨(f x).proj, (f x).frame v⟩ : TotalSpace F E) :=
  continuous_induced_rng.trans continuous_pi_iff

/-- Applying the frames to a fixed vector of `V` is continuous into the total space of `E`. -/
theorem continuous_totalSpaceMk_frame (v : V) :
    Continuous fun p : OrthonormalFrameBundle 𝕜 F E V ↦ (⟨p.proj, p.frame v⟩ : TotalSpace F E) :=
  continuous_iff.1 continuous_id v

variable [NormedAddCommGroup F] [TopologicalSpace B] [FiberBundle F E]

/-- The projection of the orthonormal frame bundle to the base is continuous. -/
theorem continuous_proj : Continuous (proj : OrthonormalFrameBundle 𝕜 F E V → B) :=
  (FiberBundle.continuous_proj F E).comp (continuous_totalSpaceMk_frame 0)

open Filter Topology in
/-- Frames converging to a frame over a trivialization's base set eventually lie over that set. -/
theorem eventually_proj_mem_baseSet {ι : Type*} {l : Filter ι}
    {c : ι → OrthonormalFrameBundle 𝕜 F E V} {c₀ : OrthonormalFrameBundle 𝕜 F E V}
    {τ : Trivialization F (π F E)} (hc : Tendsto c l (𝓝 c₀)) (h : c₀.proj ∈ τ.baseSet) :
    ∀ᶠ i in l, (c i).proj ∈ τ.baseSet :=
  ((continuous_proj.tendsto c₀).comp hc).eventually (τ.open_baseSet.mem_nhds h)

variable [NormedSpace 𝕜 F] [VectorBundle 𝕜 F E]

/-- The frame at `p`, read as a linear map `V →L[𝕜] F` in the linear trivialization `e`. Over
`e.baseSet` this is the composite of the frame with the linear equivalence `E p.proj ≃ F` given
by `e`. -/
def coord (e : Trivialization F (π F E)) [e.IsLinear 𝕜]
    (p : OrthonormalFrameBundle 𝕜 F E V) : V →L[𝕜] F :=
  (e.continuousLinearMapAt 𝕜 p.proj).comp (p.frame.toContinuousLinearEquiv : V →L[𝕜] E p.proj)

omit [VectorBundle 𝕜 F E] in
/-- Over the base set of `e`, the frame read in `e` sends `v` to the coordinates in `e` of the
frame applied to `v`. -/
theorem coord_apply {e : Trivialization F (π F E)} [e.IsLinear 𝕜]
    {p : OrthonormalFrameBundle 𝕜 F E V} (hp : p.proj ∈ e.baseSet) (v : V) :
    coord e p v = (e ⟨p.proj, p.frame v⟩).2 := by
  simp only [coord, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  exact e.continuousLinearMapAt_apply_of_mem (R := 𝕜) hp _

omit [VectorBundle 𝕜 F E] in
/-- Reading a frame in a linear trivialization and applying the inverse fibre map gives
the original frame. -/
theorem symmL_coord (τ : Trivialization F (π F E)) [τ.IsLinear 𝕜]
    (e : OrthonormalFrameBundle 𝕜 F E V) (he : e.proj ∈ τ.baseSet) (v : V) :
    τ.symmL 𝕜 e.proj (OrthonormalFrameBundle.coord τ e v) = e.frame v := by
  rw [OrthonormalFrameBundle.coord_apply he, τ.symmL_apply he, τ.symm_apply_apply_mk he]

omit [VectorBundle 𝕜 F E] in
/-- The coordinate map of a frame over a linear trivialization is invertible. -/
theorem isInvertible_coord (τ : Trivialization F (π F E)) [τ.IsLinear 𝕜]
    (e : OrthonormalFrameBundle 𝕜 F E V) (he : e.proj ∈ τ.baseSet) :
    (OrthonormalFrameBundle.coord τ e).IsInvertible := by
  refine ⟨e.frame.toContinuousLinearEquiv.trans (τ.continuousLinearEquivAt 𝕜 _ he), ?_⟩
  ext v
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, OrthonormalFrameBundle.coord_apply he,
    τ.coe_continuousLinearEquivAt_eq he]
  exact τ.continuousLinearMapAt_apply_of_mem (R := 𝕜) he _

omit [VectorBundle 𝕜 F E] in
/-- The inverse of a frame coordinate map reads a fibre vector in the frame. -/
theorem inverse_coord_apply (τ : Trivialization F (π F E)) [τ.IsLinear 𝕜]
    (e : OrthonormalFrameBundle 𝕜 F E V) (he : e.proj ∈ τ.baseSet) (w : E e.proj) :
    (OrthonormalFrameBundle.coord τ e).inverse (τ ⟨e.proj, w⟩).2 = e.frame.symm w := by
  have h := isInvertible_coord τ e he
  apply h.injective
  rw [h.self_apply_inverse, OrthonormalFrameBundle.coord_apply he, e.frame.apply_symm_apply]

omit [VectorBundle 𝕜 F E] in
/-- The frames read in a linear trivialization `e` form a continuous family of linear maps over
the base set of `e`. -/
theorem continuousOn_coord [FiniteDimensional 𝕜 V] (e : Trivialization F (π F E))
    [e.IsLinear 𝕜] :
    ContinuousOn (coord e) (proj ⁻¹' e.baseSet : Set (OrthonormalFrameBundle 𝕜 F E V)) := by
  refine continuousOn_clm_apply.2 fun v ↦ ?_
  have h : ContinuousOn (fun p : OrthonormalFrameBundle 𝕜 F E V ↦ (e ⟨p.proj, p.frame v⟩).2)
      (proj ⁻¹' e.baseSet) :=
    continuous_snd.comp_continuousOn (e.continuousOn.comp
      (continuous_totalSpaceMk_frame v).continuousOn fun p hp ↦ e.mem_source.2 hp)
  exact h.congr fun p hp ↦ coord_apply hp v

/-- Applying frames to vectors is jointly continuous. -/
theorem continuous_totalSpaceMk_frame_apply [FiniteDimensional 𝕜 V] :
    Continuous fun q : OrthonormalFrameBundle 𝕜 F E V × V ↦
      (⟨q.1.proj, q.1.frame q.2⟩ : TotalSpace F E) := by
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  let e := trivializationAt F E q₀.1.proj
  have hU : proj ⁻¹' e.baseSet ∈ 𝓝 q₀.1 :=
    (e.open_baseSet.preimage continuous_proj).mem_nhds (mem_baseSet_trivializationAt F E _)
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(continuous_proj.comp continuous_fst).continuousAt, ?_⟩
  -- Near `q₀`, the coordinates in `e` are the application of the continuous family `coord e`.
  have hc : ContinuousAt (fun q : OrthonormalFrameBundle 𝕜 F E V × V ↦ coord e q.1 q.2) q₀ :=
    (((continuousOn_coord e).continuousAt hU).comp continuous_fst.continuousAt).clm_apply
      continuous_snd.continuousAt
  refine hc.congr ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hU] with q hq
  exact coord_apply hq q.2

/-- **Vectors read in orthonormal frames depend continuously on both.** For a bundle with
continuous fibre norms, a family of frames `f y` and of vectors `w y` over the same base points,
both continuous on `s`, the vector `(f y).frame.symm (w y)` of `V` representing `w y` in the frame
`f y` is continuous on `s`: its coefficient on each vector `b i` of an orthonormal basis of `V` is
the inner product of the frame applied to `b i` with `w y`. -/
theorem continuousOn_frame_symm_apply [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 V]
    {Y : Type*} [TopologicalSpace Y] {s : Set Y} {f : Y → OrthonormalFrameBundle 𝕜 F E V}
    (hf : ContinuousOn f s) {w : ∀ y, E (f y).proj}
    (hw : ContinuousOn (fun y ↦ (⟨(f y).proj, w y⟩ : TotalSpace F E)) s) :
    ContinuousOn (fun y ↦ (f y).frame.symm (w y)) s := by
  let b := stdOrthonormalBasis 𝕜 V
  have h (i) : ContinuousOn (fun y ↦ inner 𝕜 ((f y).frame (b i)) (w y) • b i) s :=
    (((continuous_totalSpaceMk_frame (b i)).comp_continuousOn
      hf).inner_bundle_of_continuousFiberNorm hw).smul continuousOn_const
  exact (continuousOn_finsetSum Finset.univ fun i _ ↦ h i).congr fun y _ ↦
    (f y).frame.symm_apply_eq_sum_inner b (w y)

/-- **The division of continuous families of frames is continuous.** For a bundle with continuous
fibre norms and two families of frames `φ y`, `ψ y` of `E y`, both continuous on `U`, the unitary
transformation `φ y⁻¹ ∘ ψ y` depends continuously on `y ∈ U`. -/
theorem continuousOn_frameDivision [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 V]
    [CompleteSpace V] {U : Set B} {φ ψ : ∀ y, V ≃ₗᵢ[𝕜] E y}
    (hφ : ContinuousOn (fun y ↦ (⟨y, φ y⟩ : OrthonormalFrameBundle 𝕜 F E V)) U)
    (hψ : ContinuousOn (fun y ↦ (⟨y, ψ y⟩ : OrthonormalFrameBundle 𝕜 F E V)) U) :
    ContinuousOn (fun y ↦ frameDivision (φ y) (ψ y)) U := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_clm_apply.2 fun v ↦ ?_)
  have hw : ContinuousOn (fun y ↦ (⟨y, ψ y v⟩ : TotalSpace F E)) U :=
    continuous_totalSpaceMk_frame_apply.comp_continuousOn (hψ.prodMk continuousOn_const) (s := U)
  simpa using continuousOn_frame_symm_apply hφ hw

/-- **A continuous section read in orthonormal frames is continuous.** For a bundle with continuous
fibre norms and a continuous section `σ`, the vector `p.frame.symm (σ p.proj)` of `V` representing
`σ` in the frame `p` depends continuously on `p`. -/
theorem continuous_frame_symm_apply [ContinuousFiberNorm F E] [FiniteDimensional 𝕜 V]
    {σ : ∀ b, E b} (hσ : Continuous fun y ↦ (⟨y, σ y⟩ : TotalSpace F E)) :
    Continuous fun p : OrthonormalFrameBundle 𝕜 F E V ↦ p.frame.symm (σ p.proj) :=
  continuousOn_univ.1 (continuousOn_frame_symm_apply continuousOn_id
    (hσ.comp continuous_proj).continuousOn)

-- Here and below, `CompleteSpace V` follows from `FiniteDimensional 𝕜 V`, but instance search does
-- not find it for a variable field `𝕜`; it is needed for the star structure on `V →L[𝕜] V`.
/-- The right action of the unitary group on orthonormal frames is continuous. -/
instance [CompleteSpace V] [FiniteDimensional 𝕜 V] :
    ContinuousSMul (unitary (V →L[𝕜] V))ᵐᵒᵖ (OrthonormalFrameBundle 𝕜 F E V) where
  continuous_smul := continuous_iff.2 fun _ ↦ continuous_totalSpaceMk_frame_apply.comp
    (continuous_snd.prodMk (((continuous_subtypeVal.comp continuous_unop).comp
      continuous_fst).clm_apply continuous_const))

end OrthonormalFrameBundle

end TauCeti

open TauCeti OrthonormalFrameBundle

namespace Bundle.Trivialization

section OrthonormalFrame

variable [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [TopologicalSpace B]
  (e : Trivialization F (π F E)) [e.IsLinear 𝕜]
  {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  (c : Module.Basis ι 𝕜 F) (b : OrthonormalBasis ι 𝕜 V)

/-- The local orthonormal frame over the base set of a linear trivialization `e`: the
Gram–Schmidt orthonormal basis `e.orthonormalBasis c` of each fibre, matched with the orthonormal
basis `b` of `V`. -/
def orthonormalFrame (y : e.baseSet) : V ≃ₗᵢ[𝕜] E y :=
  b.equiv (e.orthonormalBasis c y) (Equiv.refl ι)

/-- The local orthonormal frame sends `v` to the combination of the Gram–Schmidt basis vectors
with the coordinates of `v` in `b`. -/
theorem orthonormalFrame_apply (y : e.baseSet) (v : V) :
    e.orthonormalFrame c b y v = ∑ i, ⟪b i, v⟫_𝕜 • e.orthonormalBasis c y i := by
  simp [orthonormalFrame, OrthonormalBasis.equiv_apply, OrthonormalBasis.repr_apply_apply]

/-- The inverse of the local orthonormal frame reads a vector of the fibre through its coordinates
in the Gram–Schmidt basis. -/
theorem orthonormalFrame_symm_apply (y : e.baseSet) (x : E y) :
    (e.orthonormalFrame c b y).symm x = ∑ i, ⟪e.orthonormalBasis c y i, x⟫_𝕜 • b i := by
  simp [orthonormalFrame, OrthonormalBasis.equiv_apply, OrthonormalBasis.repr_apply_apply]

/-- The local orthonormal frame sends the basis `b` to the Gram–Schmidt basis. -/
@[simp]
theorem orthonormalFrame_apply_basis (y : e.baseSet) (i : ι) :
    e.orthonormalFrame c b y (b i) = e.orthonormalBasis c y i := by
  simp [orthonormalFrame]

/-- The local orthonormal frame is a continuous local section of the orthonormal frame bundle. -/
theorem continuous_orthonormalFrame [ContinuousAdd F] [ContinuousSMul 𝕜 F]
    [ContinuousFiberNorm F E] :
    Continuous fun y : e.baseSet ↦
      (⟨y, e.orthonormalFrame c b y⟩ : OrthonormalFrameBundle 𝕜 F E V) := by
  refine OrthonormalFrameBundle.continuous_iff.2 fun v ↦ ?_
  have hT (i : ι) : Continuous fun y : e.baseSet ↦ (e ⟨y, e.orthonormalBasis c y i⟩).2 :=
    continuous_snd.comp (e.continuousOn.comp_continuous (e.continuous_orthonormalBasis c i)
      fun y ↦ e.mem_source.2 y.property)
  have hc : Continuous fun y : e.baseSet ↦
      ∑ i, ⟪b i, v⟫_𝕜 • (e ⟨y, e.orthonormalBasis c y i⟩).2 :=
    continuous_finsetSum Finset.univ fun i _ ↦ (hT i).const_smul _
  refine (e.continuousOn_symm.comp_continuous (continuous_subtypeVal.prodMk hc)
    fun y ↦ ⟨y.property, mem_univ _⟩).congr fun y ↦ ?_
  -- In the coordinates of `e`, the frame applied to `v` is the matching combination of the
  -- coordinates of the Gram–Schmidt basis vectors.
  have hsum : ∑ i, ⟪b i, v⟫_𝕜 • (e ⟨y, e.orthonormalBasis c y i⟩).2 =
      (e ⟨y, e.orthonormalFrame c b y v⟩).2 := by
    simp only [← e.linearEquivAt_apply (R := 𝕜) y y.property, orthonormalFrame_apply,
      map_sum, map_smul]
  simp [hsum, e.symm_apply_apply_mk y.property]

end OrthonormalFrame

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [TopologicalSpace B] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  (e : Trivialization F (π F E)) [e.IsLinear 𝕜]
  {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]
  (c : Module.Basis ι 𝕜 F) (b : OrthonormalBasis ι 𝕜 V)

/-- Reading a vector of the total space over the base set of `e` in the local orthonormal frame is
continuous. -/
theorem continuous_orthonormalFrame_symm_apply :
    Continuous fun x : (TotalSpace.proj ⁻¹' e.baseSet : Set (TotalSpace F E)) ↦
      (e.orthonormalFrame c b ⟨x.val.proj, x.property⟩).symm x.val.snd := by
  have hσ (i : ι) : Continuous fun x : (TotalSpace.proj ⁻¹' e.baseSet : Set (TotalSpace F E)) ↦
      (⟨x.val.proj, e.orthonormalBasis c ⟨x.val.proj, x.property⟩ i⟩ : TotalSpace F E) :=
    (e.continuous_orthonormalBasis c i).comp
      (((FiberBundle.continuous_proj F E).comp continuous_subtypeVal).subtype_mk _)
  -- The coordinates of `x` in the orthonormal basis `b` are its inner products with the
  -- Gram–Schmidt basis vectors.
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    ((hσ i).inner_bundle_of_continuousFiberNorm (𝕜 := 𝕜) continuous_subtypeVal).smul
      (continuous_const (y := b i))).congr fun x ↦ ?_
  simp [orthonormalFrame_symm_apply]

open scoped Classical in
/-- The chosen orthonormal frame over each point of the base: the Gram–Schmidt frame
`e.orthonormalFrame c b` over the base set of `e`, and the Gram–Schmidt frame of the preferred
trivialization elsewhere. Only its values over `e.baseSet` matter. -/
def orthonormalFrameAt (y : B) : V ≃ₗᵢ[𝕜] E y :=
  if h : y ∈ e.baseSet then e.orthonormalFrame c b ⟨y, h⟩
  else (trivializationAt F E y).orthonormalFrame c b ⟨y, mem_baseSet_trivializationAt F E y⟩

omit [ContinuousFiberNorm F E] in
/-- Over the base set of `e`, the chosen frame is the Gram–Schmidt frame of `e`. -/
@[simp]
theorem orthonormalFrameAt_of_mem {y : B} (h : y ∈ e.baseSet) :
    orthonormalFrameAt e c b y = e.orthonormalFrame c b ⟨y, h⟩ := by
  simp [orthonormalFrameAt, h]

omit [ContinuousFiberNorm F E] in
/-- Outside the base set of `e`, the chosen frame is the Gram–Schmidt frame of the preferred
trivialization at the point. -/
theorem orthonormalFrameAt_of_notMem {y : B} (h : y ∉ e.baseSet) :
    orthonormalFrameAt e c b y = (trivializationAt F E y).orthonormalFrame c b
      ⟨y, mem_baseSet_trivializationAt F E y⟩ := by
  simp [orthonormalFrameAt, h]

/-- Over the base set of `e`, the chosen frame applied to a fixed vector is a continuous local
section. -/
theorem continuousOn_totalSpaceMk_orthonormalFrameAt (v : V) :
    ContinuousOn (fun y ↦ TotalSpace.mk' F y (orthonormalFrameAt e c b y v)) e.baseSet := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (OrthonormalFrameBundle.continuous_iff.1 (e.continuous_orthonormalFrame c b) v).congr
    fun y ↦ by simp

/-- Over the base set of `e`, reading a vector of the total space in the chosen frame is
continuous. -/
theorem continuousOn_orthonormalFrameAt_symm :
    ContinuousOn (fun x : TotalSpace F E ↦ (orthonormalFrameAt e c b x.proj).symm x.snd)
      (TotalSpace.proj ⁻¹' e.baseSet) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (e.continuous_orthonormalFrame_symm_apply c b).congr fun x ↦ by
    simp [orthonormalFrameAt_of_mem e c b x.property]

variable [CompleteSpace V] [FiniteDimensional 𝕜 V]

/-- The trivialization of the orthonormal frame bundle over the base set of a linear
trivialization `e`, with fibre the unitary group of `V`: a frame `φ` over `y` goes to
`(y, σ_y⁻¹ ∘ φ)`, where `σ = e.orthonormalFrame c b` is the local orthonormal frame. -/
def orthonormalFrameBundle :
    Trivialization (unitary (V →L[𝕜] V)) (proj : OrthonormalFrameBundle 𝕜 F E V → B) where
  toFun p := (p.proj,
    Unitary.linearIsometryEquiv.symm (p.frame.trans (orthonormalFrameAt e c b p.proj).symm))
  invFun q := op q.2 • (⟨q.1, orthonormalFrameAt e c b q.1⟩ : OrthonormalFrameBundle 𝕜 F E V)
  source := proj ⁻¹' e.baseSet
  target := e.baseSet ×ˢ univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' _ hq := hq.1
  left_inv' p _ := by
    obtain ⟨y, φ⟩ := p
    refine mk_eq_mk_iff.2 ?_
    ext v
    simp
  right_inv' q _ := by
    refine Prod.ext rfl (Unitary.linearIsometryEquiv.injective ?_)
    ext v
    simp [← Unitary.coe_linearIsometryEquiv_apply]
  open_source := e.open_baseSet.preimage continuous_proj
  open_target := e.open_baseSet.prod isOpen_univ
  continuousOn_toFun := by
    refine continuous_proj.continuousOn.prodMk ?_
    refine Topology.IsInducing.subtypeVal.continuousOn_iff.2
      (continuousOn_clm_apply.2 fun v ↦ ?_)
    exact (continuousOn_orthonormalFrameAt_symm e c b).comp
      (continuous_totalSpaceMk_frame v).continuousOn fun p hp ↦ hp
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hσ : Continuous fun q : (e.baseSet ×ˢ univ : Set (B × unitary (V →L[𝕜] V))) ↦
        (⟨q.val.1, orthonormalFrameAt e c b q.val.1⟩ : OrthonormalFrameBundle 𝕜 F E V) :=
      ((e.continuous_orthonormalFrame c b).comp
        ((continuous_fst.comp continuous_subtypeVal).subtype_mk fun q ↦ q.property.1)).congr fun q ↦
          mk_eq_mk_iff.2 (orthonormalFrameAt_of_mem e c b q.property.1).symm
    exact (continuous_op.comp (continuous_snd.comp continuous_subtypeVal)).smul hσ
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The induced trivialization of the frame bundle has the base set of `e`. -/
@[simp]
theorem baseSet_orthonormalFrameBundle :
    (e.orthonormalFrameBundle c b :
      Trivialization _ (proj : OrthonormalFrameBundle 𝕜 F E V → B)).baseSet = e.baseSet :=
  (rfl)

/-- The inverse of the trivialization carries `(y, g)` to the frame `orthonormalFrameAt` at `y`
acted on by `g`, for every `y`. -/
theorem orthonormalFrameBundle_symm_apply' (q : B × unitary (V →L[𝕜] V)) :
    (e.orthonormalFrameBundle c b).toOpenPartialHomeomorph.symm q =
      op q.2 • (⟨q.1, orthonormalFrameAt e c b q.1⟩ : OrthonormalFrameBundle 𝕜 F E V) :=
  (rfl)

private theorem orthonormalFrameBundle_apply (p : OrthonormalFrameBundle 𝕜 F E V) :
    e.orthonormalFrameBundle c b p =
      (p.proj,
        Unitary.linearIsometryEquiv.symm (p.frame.trans (orthonormalFrameAt e c b p.proj).symm)) :=
  rfl

/-- The trivialization reads a frame over the base set of `e` as its quotient by the local
orthonormal frame. -/
theorem orthonormalFrameBundle_apply_mk (y : e.baseSet) (φ : V ≃ₗᵢ[𝕜] E y) :
    e.orthonormalFrameBundle c b (⟨y, φ⟩ : OrthonormalFrameBundle 𝕜 F E V) =
      ((y : B), Unitary.linearIsometryEquiv.symm (φ.trans (e.orthonormalFrame c b y).symm)) := by
  rw [orthonormalFrameBundle_apply, orthonormalFrameAt_of_mem e c b y.property]

/-- The inverse of the trivialization carries `(y, g)` to the local orthonormal frame at `y`
acted on by `g`. -/
theorem orthonormalFrameBundle_symm_apply (y : e.baseSet) (g : unitary (V →L[𝕜] V)) :
    (e.orthonormalFrameBundle c b).toOpenPartialHomeomorph.symm ((y : B), g) =
      op g • (⟨y, e.orthonormalFrame c b y⟩ : OrthonormalFrameBundle 𝕜 F E V) := by
  rw [orthonormalFrameBundle_symm_apply', orthonormalFrameAt_of_mem e c b y.property]

/-- The local orthonormal frame corresponds to the identity of the unitary group. -/
@[simp]
theorem orthonormalFrameBundle_apply_orthonormalFrame (y : e.baseSet) :
    e.orthonormalFrameBundle c b (⟨y, e.orthonormalFrame c b y⟩ : OrthonormalFrameBundle 𝕜 F E V) =
      ((y : B), 1) := by
  rw [orthonormalFrameBundle_apply_mk, LinearIsometryEquiv.self_trans_symm,
    ← LinearIsometryEquiv.one_def, map_one]

/-- The trivialization is equivariant: it intertwines the right action on frames with right
multiplication in the unitary group. -/
theorem orthonormalFrameBundle_smul (g : unitary (V →L[𝕜] V)) (p : OrthonormalFrameBundle 𝕜 F E V) :
    e.orthonormalFrameBundle c b (op g • p) =
      ((e.orthonormalFrameBundle c b p).1, (e.orthonormalFrameBundle c b p).2 * g) := by
  refine Prod.ext rfl (Unitary.linearIsometryEquiv.injective ?_)
  ext v
  simp [orthonormalFrameBundle_apply, ← Unitary.coe_linearIsometryEquiv_apply]

end Bundle.Trivialization

namespace TauCeti

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [TopologicalSpace B] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  [∀ b, FiniteDimensional 𝕜 (E b)]

/-- A parameterized family of operators on the fibres acts jointly continuously on the total
space as soon as, read in the local Gram–Schmidt orthonormal frames of the linear
trivializations, it is a continuous family of operators of the model. -/
theorem continuous_totalSpaceMk_apply_of_orthonormalFrame
    {X : Type*} [TopologicalSpace X] {A : X → ∀ b, E b →L[𝕜] E b}
    (hA : ∀ (e : Trivialization F (π F E)) [e.IsLinear 𝕜] (n : ℕ) (c : Module.Basis (Fin n) 𝕜 F),
      Continuous fun p : X × e.baseSet ↦
        ((e.orthonormalFrame c (EuclideanSpace.basisFun (Fin n) 𝕜) p.2).symm :
          E p.2 →L[𝕜] EuclideanSpace 𝕜 (Fin n)) ∘L A p.1 p.2 ∘L
          (e.orthonormalFrame c (EuclideanSpace.basisFun (Fin n) 𝕜) p.2 :
            EuclideanSpace 𝕜 (Fin n) →L[𝕜] E p.2)) :
    Continuous fun p : X × TotalSpace F E ↦
      (⟨p.2.proj, A p.1 p.2.proj p.2.snd⟩ : TotalSpace F E) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  let e := trivializationAt F E p₀.2.proj
  have hp₀ : p₀.2.proj ∈ e.baseSet := mem_baseSet_trivializationAt F E p₀.2.proj
  have : FiniteDimensional 𝕜 F :=
    (e.continuousLinearEquivAt 𝕜 p₀.2.proj hp₀).toLinearEquiv.finiteDimensional
  let n := Module.finrank 𝕜 F
  let c := Module.finBasis 𝕜 F
  let U : Set (X × TotalSpace F E) := {p | p.2.proj ∈ e.baseSet}
  have hU : U ∈ 𝓝 p₀ :=
    (e.open_baseSet.preimage ((FiberBundle.continuous_proj F E).comp continuous_snd)).mem_nhds hp₀
  refine ContinuousOn.continuousAt ?_ hU
  rw [continuousOn_iff_continuous_domRestrict]
  let y : U → e.baseSet := fun x ↦ ⟨x.val.2.proj, x.property⟩
  have hy : Continuous y :=
    ((FiberBundle.continuous_proj F E).comp
      (continuous_snd.comp continuous_subtypeVal)).subtype_mk _
  let q : U → (TotalSpace.proj ⁻¹' e.baseSet : Set (TotalSpace F E)) :=
    fun x ↦ ⟨x.val.2, x.property⟩
  have hq : Continuous q := (continuous_snd.comp continuous_subtypeVal).subtype_mk _
  have hv :=
    (e.continuous_orthonormalFrame_symm_apply c (EuclideanSpace.basisFun (Fin n) 𝕜)).comp hq
  -- Read the operator and vector in the frame, apply the operator, then apply the frame.
  have hoperator := (hA e n c).comp
    ((continuous_fst.comp continuous_subtypeVal).prodMk hy)
  have hframe :=
    ((e.continuous_orthonormalFrame c (EuclideanSpace.basisFun (Fin n) 𝕜)).comp hy).prodMk
      (hoperator.clm_apply hv)
  refine (OrthonormalFrameBundle.continuous_totalSpaceMk_frame_apply.comp hframe).congr
    fun x ↦ ?_
  simp [q, y]

end TauCeti

namespace TauCeti.OrthonormalFrameBundle

variable [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [TopologicalSpace B] [FiberBundle F E] [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]
  [CompleteSpace V]

omit [ContinuousFiberNorm F E] [CompleteSpace V] in
/-- An orthonormal frame of a fibre identifies `V` linearly with the model fibre `F`: the frame
followed by a linear trivialization of `E` at its base point. -/
theorem nonempty_linearEquiv (p : OrthonormalFrameBundle 𝕜 F E V) : Nonempty (V ≃ₗ[𝕜] F) :=
  ⟨p.frame.toLinearEquiv.trans ((trivializationAt F E p.proj).continuousLinearEquivAt 𝕜 p.proj
    (mem_baseSet_trivializationAt F E p.proj)).toLinearEquiv⟩

omit [ContinuousFiberNorm F E] [CompleteSpace V] in
/-- A frame in a bundle with finite-dimensional model fibre has finite-dimensional domain. -/
theorem finiteDimensional [FiniteDimensional 𝕜 F] (p : OrthonormalFrameBundle 𝕜 F E V) :
    FiniteDimensional 𝕜 V := by
  obtain ⟨L⟩ := p.nonempty_linearEquiv
  exact L.symm.finiteDimensional

/-- When `V` has the dimension of the model fibre, the orthonormal frame bundle is locally trivial
with fibre the unitary group of `V`, by trivializations equivariant for the right action. -/
theorem exists_trivialization [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 V]
    (h : Module.finrank 𝕜 V = Module.finrank 𝕜 F) (x : B) :
    ∃ t : Trivialization (unitary (V →L[𝕜] V)) (proj : OrthonormalFrameBundle 𝕜 F E V → B),
      x ∈ t.baseSet ∧ ∀ (g : unitary (V →L[𝕜] V)) (p : OrthonormalFrameBundle 𝕜 F E V),
        t (op g • p) = ((t p).1, (t p).2 * g) :=
  ⟨(trivializationAt F E x).orthonormalFrameBundle (Module.finBasisOfFinrankEq 𝕜 F h.symm)
      (stdOrthonormalBasis 𝕜 V),
    mem_baseSet_trivializationAt F E x, Trivialization.orthonormalFrameBundle_smul _ _ _⟩

omit [CompleteSpace V] in
/-- The orthonormal frame bundle of a finite-dimensional vector bundle over a first-countable
base is first-countable. -/
instance instFirstCountableTopology [FiniteDimensional 𝕜 F] [FirstCountableTopology B] :
    FirstCountableTopology (OrthonormalFrameBundle 𝕜 F E V) where
  nhds_generated_countable p := by
    have : FiniteDimensional 𝕜 V := p.finiteDimensional
    have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
    obtain ⟨L⟩ := p.nonempty_linearEquiv
    obtain ⟨t, ht, -⟩ := exists_trivialization (E := E) L.finrank_eq p.proj
    have hpt : p ∈ t.source := by rwa [t.source_eq]
    rw [← t.toOpenPartialHomeomorph.symm_map_nhds_eq hpt]
    infer_instance

omit [CompleteSpace V] in
/-- For a finite-dimensional frame domain, the orthonormal-frame projection is proper.
A frame identifies its domain with the model fibre, so no separate dimension hypothesis is
needed. If no frame exists, the domain of the projection is empty. -/
theorem isProperMap_proj [FiniteDimensional 𝕜 V] :
    IsProperMap (proj : OrthonormalFrameBundle 𝕜 F E V → B) := by
  cases isEmpty_or_nonempty (OrthonormalFrameBundle 𝕜 F E V) with
  | inl h =>
    exact Topology.IsClosedEmbedding.isProperMap (.of_isEmpty _)
  | inr h =>
    obtain ⟨⟨x, φ⟩⟩ := h
    let e := trivializationAt F E x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt F E x
    let L : V ≃ₗ[𝕜] F := φ.toLinearEquiv.trans (e.continuousLinearEquivAt 𝕜 x hx).toLinearEquiv
    have : FiniteDimensional 𝕜 F := L.finiteDimensional
    have : ProperSpace V := FiniteDimensional.proper_rclike 𝕜 V
    have := FiniteDimensional.proper_rclike 𝕜 (V →L[𝕜] V)
    exact isProperMap_of_forall_exists_trivialization fun y ↦
      (exists_trivialization (E := E) L.finrank_eq y).imp fun _ ht ↦ ht.1

omit [CompleteSpace V] in
/-- A sequence of orthonormal frames over convergent base points admits a convergent subsequence
whose limit lies over the limiting base point. -/
theorem exists_subseq_tendsto [FiniteDimensional 𝕜 F] [FirstCountableTopology B]
    {e : ℕ → OrthonormalFrameBundle 𝕜 F E V} {q : B}
    (hq : Filter.Tendsto (fun i ↦ (e i).proj) Filter.atTop (𝓝 q)) :
    ∃ (φ : ℕ → ℕ) (e₀ : OrthonormalFrameBundle 𝕜 F E V),
      StrictMono φ ∧ e₀.proj = q ∧ Filter.Tendsto (e ∘ φ) Filter.atTop (𝓝 e₀) := by
  have : FiniteDimensional 𝕜 V := (e 0).finiteDimensional
  exact (isProperMap_proj (𝕜 := 𝕜) (F := F) (E := E) (V := V)).exists_subseq_tendsto hq

/-- Applying frames to vectors is an open map from pairs of an orthonormal frame and a vector of
`V` to the total space of `E`. -/
theorem isOpenMap_totalSpaceMk_frame_apply [FiniteDimensional 𝕜 V] :
    IsOpenMap fun q : OrthonormalFrameBundle 𝕜 F E V × V ↦
      (⟨q.1.proj, q.1.frame q.2⟩ : TotalSpace F E) := by
  refine IsOpenMap.of_sections fun q₀ ↦ ?_
  obtain ⟨⟨y₀, φ₀⟩, v₀⟩ := q₀
  -- The frame `φ₀` identifies `V` with `E y₀`, which a trivialization identifies with `F`.
  let e := trivializationAt F E y₀
  have hy₀ : y₀ ∈ e.baseSet := mem_baseSet_trivializationAt F E y₀
  let L : V ≃ₗ[𝕜] F := φ₀.toLinearEquiv.trans (e.continuousLinearEquivAt 𝕜 y₀ hy₀).toLinearEquiv
  have : FiniteDimensional 𝕜 F := L.finiteDimensional
  let c := Module.finBasisOfFinrankEq 𝕜 F L.finrank_eq.symm
  let σ := Trivialization.orthonormalFrameAt e c (stdOrthonormalBasis 𝕜 V)
  -- The local section through `(φ₀, v₀)`: the chosen frame `σ`, corrected at every point by the
  -- unitary transformation `h₀` that carries `σ y₀` to `φ₀`.
  let h₀ : V ≃ₗᵢ[𝕜] V := φ₀.trans (σ y₀).symm
  refine ⟨fun x ↦ (⟨x.proj, h₀.trans (σ x.proj)⟩, h₀.symm ((σ x.proj).symm x.snd)), ?_, ?_,
    fun x ↦ by simp⟩
  · have hU : TotalSpace.proj ⁻¹' e.baseSet ∈ 𝓝 (⟨y₀, φ₀ v₀⟩ : TotalSpace F E) :=
      (e.open_baseSet.preimage (FiberBundle.continuous_proj F E)).mem_nhds hy₀
    refine ContinuousAt.prodMk ?_ (h₀.symm.continuous.continuousAt.comp
      ((Trivialization.continuousOn_orthonormalFrameAt_symm e c _).continuousAt hU))
    -- The corrected frame is the inverse of the frame bundle trivialization at `(x.proj, h₀)`.
    let T := e.orthonormalFrameBundle c (stdOrthonormalBasis 𝕜 V)
    have hT : ContinuousAt T.toOpenPartialHomeomorph.symm
        (y₀, Unitary.linearIsometryEquiv.symm h₀) :=
      T.toOpenPartialHomeomorph.continuousOn_symm.continuousAt
        (T.open_target.mem_nhds ⟨hy₀, mem_univ _⟩)
    refine (hT.comp_of_eq ((FiberBundle.continuous_proj F E).prodMk
      (continuous_const (y := Unitary.linearIsometryEquiv.symm h₀))).continuousAt rfl).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    exact mk_eq_mk_iff.2 (by ext; simp [σ])
  · simp only [h₀, Prod.mk.injEq, mk_eq_mk_iff]
    exact ⟨by ext; simp, by simp⟩

/-- When `V` has the dimension of the model fibre, applying frames to vectors is an open quotient
map from pairs of an orthonormal frame and a vector of `V` onto the total space of `E`. -/
theorem isOpenQuotientMap_totalSpaceMk_frame_apply [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 V]
    (h : Module.finrank 𝕜 V = Module.finrank 𝕜 F) :
    IsOpenQuotientMap fun q : OrthonormalFrameBundle 𝕜 F E V × V ↦
      (⟨q.1.proj, q.1.frame q.2⟩ : TotalSpace F E) where
  surjective x := by
    let φ := (trivializationAt F E x.proj).orthonormalFrame
      (Module.finBasisOfFinrankEq 𝕜 F h.symm) (stdOrthonormalBasis 𝕜 V)
      ⟨x.proj, mem_baseSet_trivializationAt F E x.proj⟩
    exact ⟨(⟨x.proj, φ⟩, φ.symm x.snd), by simp⟩
  continuous := continuous_totalSpaceMk_frame_apply
  isOpenMap := isOpenMap_totalSpaceMk_frame_apply

/-- The orthonormal frame bundle reconstructs `E` as its associated bundle with fibre the
standard representation of the unitary group on `V`: when `V` has the dimension of the model
fibre, applying frames to vectors descends to a homeomorphism from the quotient of
`OrthonormalFrameBundle 𝕜 F E V × V` by `(p, g w) ∼ (p • g, w)` onto the total space of `E`. It
sends the class of `(p, v)` to `p v` in the fibre over `p.proj`
(`TauCeti.OrthonormalFrameBundle.associatedHomeomorph_mk`). -/
def associatedHomeomorph [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 V]
    (h : Module.finrank 𝕜 V = Module.finrank 𝕜 F) :
    Quotient (associatedRel 𝕜 F E V) ≃ₜ TotalSpace F E :=
  (Homeomorph.Quotient.congrRight (Setoid.ext_iff.1 associatedRel_eq_ker)).trans
    (Topology.IsQuotientMap.homeomorph (f := ⟨_, continuous_totalSpaceMk_frame_apply⟩)
      (isOpenQuotientMap_totalSpaceMk_frame_apply h).isQuotientMap)

/-- The homeomorphism `associatedHomeomorph` sends the class of `(p, v)` to the vector `p v` of the
fibre over `p.proj`. -/
@[simp]
theorem associatedHomeomorph_mk [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 V]
    (h : Module.finrank 𝕜 V = Module.finrank 𝕜 F) (p : OrthonormalFrameBundle 𝕜 F E V) (v : V) :
    associatedHomeomorph h (Quotient.mk _ (p, v)) = ⟨p.proj, p.frame v⟩ :=
  (rfl)

/-- The inverse of `associatedHomeomorph` reads a vector of the fibre over `p.proj` in the frame
`p`. -/
theorem associatedHomeomorph_symm_apply [FiniteDimensional 𝕜 F] [FiniteDimensional 𝕜 V]
    (h : Module.finrank 𝕜 V = Module.finrank 𝕜 F) (p : OrthonormalFrameBundle 𝕜 F E V)
    (x : E p.proj) :
    (associatedHomeomorph h).symm ⟨p.proj, x⟩ = Quotient.mk _ (p, p.frame.symm x) := by
  rw [Homeomorph.symm_apply_eq, associatedHomeomorph_mk, LinearIsometryEquiv.apply_symm_apply]

end TauCeti.OrthonormalFrameBundle
