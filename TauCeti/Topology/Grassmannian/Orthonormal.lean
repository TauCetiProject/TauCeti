/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
public import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Topology.Grassmannian.Basic
import TauCeti.LinearAlgebra.Matrix.Module

/-!
# Orthonormal frames and compactness of finite Grassmannians

For `𝕜 = ℝ` or `ℂ` (more generally `RCLike 𝕜`), a frame `f : Fin r → Fin N → 𝕜` is orthonormal
when its vectors are orthonormal for the standard inner product, read through the native
coordinate transport `WithLp.toLp 2 : (Fin N → 𝕜) → EuclideanSpace 𝕜 (Fin N)`. Orthonormal
frames form the subspace `TauCeti.finiteOrthonormalFrame 𝕜 r N` of `Fin r → Fin N → 𝕜`; it is
closed and bounded, hence compact.

Every orthonormal frame is a frame (`TauCeti.finiteOrthonormalFrame.toFullRankFrame`), so its
vectors are nonzero, the two vectors of an orthonormal two-frame are linearly independent
(`TauCeti.finiteOrthonormalFrame.linearIndependent_val_pair`), and those of an orthonormal two-frame
of `𝕜³` have nonzero cross product (`TauCeti.finiteOrthonormalFrame.crossProduct_ne_zero`). In the
other direction, Mathlib's normalized Gram-Schmidt process `InnerProductSpace.gramSchmidtNormed`
turns a frame into an orthonormal frame with the same span
(`TauCeti.finiteFullRankFrame.orthonormalize`). It is continuous and fixes orthonormal frames,
so the orthonormal frames are a retract of all frames. Consequently the span map restricted to
orthonormal frames is again a quotient map onto the finite Grassmannian
(`TauCeti.finiteGrassmannian.isQuotientMap_frameSpan_toFullRankFrame`), and the finite
Grassmannian is compact.

The unitary group `Matrix.unitaryGroup (Fin r) 𝕜` acts on orthonormal frames by left
multiplication of the matrix of row vectors, restricting the action of `GL (Fin r) 𝕜` on frames.
Two orthonormal frames span the same subspace exactly when they lie in the same unitary orbit,
because a change of basis between orthonormal families is unitary
(`Orthonormal.orthonormal_sum_smul_iff`). Hence the finite Grassmannian is homeomorphic to the
orbit space of orthonormal frames under the unitary group
(`TauCeti.finiteGrassmannian.unitaryOrbitHomeomorph`); for `𝕜 = ℝ` this is the orthogonal group.
The special unitary group, the special orthogonal group when `𝕜 = ℝ`, acts through its inclusion
into the unitary group.

The unitary group `Matrix.unitaryGroup (Fin N) 𝕜` of the ambient space also acts on orthonormal
frames, by applying a matrix to each vector of the frame
(`TauCeti.finiteOrthonormalFrame.unitaryMap`); this action commutes with the change of frame. It
is the definition `TauCeti.finiteOrthonormalFrame.unitaryMulAction` rather than an instance, since
for `r = N` the two actions would be actions of the same group; it restricts to the special
unitary group (`TauCeti.finiteOrthonormalFrame.specialUnitaryMulAction`) and, over `ℝ`, to the
special orthogonal group (`TauCeti.finiteOrthonormalFrame.specialOrthogonalMulAction`). The
standard orthonormal frame `(e₀, …, e_{r-1})` is `TauCeti.finiteOrthonormalFrame.standard`, so
orthonormal `r`-frames exist exactly when `r ≤ N`
(`TauCeti.finiteOrthonormalFrame.nonempty_iff_le`).
An orthonormal one-frame is the same as a unit vector
(`TauCeti.finiteOrthonormalFrame.sphereHomeomorph`).

The comparison of the frame-quotient description of Grassmannians with orthonormal frames follows
J. Milnor and J. Stasheff, *Characteristic Classes*, §5.
-/

public section

open Set Topology InnerProductSpace

namespace TauCeti

variable (𝕜 : Type*) [RCLike 𝕜] (r N : ℕ)

/-- The orthonormal `r`-frames in the coordinate space `Fin N → 𝕜`, orthonormal for the standard
inner product of `EuclideanSpace 𝕜 (Fin N)`, with the topology inherited from
`Fin r → Fin N → 𝕜`. -/
abbrev finiteOrthonormalFrame : Type _ :=
  {f : Fin r → Fin N → 𝕜 //
    Orthonormal 𝕜 fun i ↦ (WithLp.toLp 2 (f i) : EuclideanSpace 𝕜 (Fin N))}

namespace finiteOrthonormalFrame

variable {𝕜 r N}

/-- An orthonormal frame, regarded as a frame of linearly independent vectors. -/
def toFullRankFrame (f : finiteOrthonormalFrame 𝕜 r N) : finiteFullRankFrame 𝕜 r N :=
  ⟨f.val, f.property.linearIndependent.map' (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).toLinearMap
    (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).ker⟩

@[simp] theorem coe_toFullRankFrame (f : finiteOrthonormalFrame 𝕜 r N) :
    (f.toFullRankFrame : Fin r → Fin N → 𝕜) = f := (rfl)

@[fun_prop]
theorem continuous_toFullRankFrame :
    Continuous (toFullRankFrame : finiteOrthonormalFrame 𝕜 r N → _) :=
  continuous_subtypeVal.subtype_mk _

/-- The orthonormal frames carry the subspace topology of the frames. -/
theorem isEmbedding_toFullRankFrame :
    IsEmbedding (toFullRankFrame : finiteOrthonormalFrame 𝕜 r N → _) :=
  .of_comp continuous_toFullRankFrame continuous_subtypeVal IsEmbedding.subtypeVal

/-- The vectors of an orthonormal frame are nonzero. -/
theorem val_ne_zero (f : finiteOrthonormalFrame 𝕜 r N) (i : Fin r) : f.val i ≠ 0 :=
  f.toFullRankFrame.property.ne_zero i

/-- The two vectors of an orthonormal two-frame are linearly independent. -/
theorem linearIndependent_val_pair (f : finiteOrthonormalFrame 𝕜 2 N) :
    LinearIndependent 𝕜 ![f.val 0, f.val 1] := by
  have h : ![f.val 0, f.val 1] = f.toFullRankFrame := by
    ext i : 1
    fin_cases i <;> simp
  exact h ▸ f.toFullRankFrame.property

open Matrix in
/-- **The two vectors of an orthonormal two-frame of `𝕜³` have a nonzero cross product**, since
they are linearly independent. -/
theorem crossProduct_ne_zero (f : finiteOrthonormalFrame 𝕜 2 3) : f.val 0 ⨯₃ f.val 1 ≠ 0 :=
  crossProduct_ne_zero_iff_linearIndependent.2 f.linearIndependent_val_pair

/-- The orthonormal frames form a compact subset of `Fin r → Fin N → 𝕜`: they are cut out by the
continuous equations `⟪f i, f j⟫ = if i = j then 1 else 0`, and every coordinate of a unit vector
has norm at most one. -/
theorem isCompact_setOf_orthonormal :
    IsCompact {f : Fin r → Fin N → 𝕜 |
      Orthonormal 𝕜 fun i ↦ (WithLp.toLp 2 (f i) : EuclideanSpace 𝕜 (Fin N))} := by
  classical
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · simp only [orthonormal_iff_ite, ofPred_forall]
    refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq ?_ continuous_const
    exact Continuous.inner (by fun_prop) (by fun_prop)
  · refine (Metric.isBounded_closedBall (x := 0) (r := 1)).subset fun f hf ↦ ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    refine fun i ↦ (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ ?_
    simpa [hf.1 i] using PiLp.norm_apply_le (WithLp.toLp 2 (f i) : EuclideanSpace 𝕜 (Fin N)) k

instance : CompactSpace (finiteOrthonormalFrame 𝕜 r N) :=
  isCompact_iff_compactSpace.1 isCompact_setOf_orthonormal

/-- The `i`th vector of an orthonormal frame, as a unit vector of `EuclideanSpace 𝕜 (Fin N)`. -/
def toSphere (f : finiteOrthonormalFrame 𝕜 r N) (i : Fin r) :
    Metric.sphere (0 : EuclideanSpace 𝕜 (Fin N)) 1 :=
  ⟨WithLp.toLp 2 (f.val i), mem_sphere_zero_iff_norm.2 (f.property.1 i)⟩

@[simp]
theorem coe_toSphere (f : finiteOrthonormalFrame 𝕜 r N) (i : Fin r) :
    (f.toSphere i : EuclideanSpace 𝕜 (Fin N)) = WithLp.toLp 2 (f.val i) :=
  (rfl)

@[fun_prop]
theorem continuous_toSphere (i : Fin r) :
    Continuous fun f : finiteOrthonormalFrame 𝕜 r N ↦ f.toSphere i :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    ((continuous_apply i).comp continuous_subtypeVal)) _

/-- The unitary group acts on orthonormal frames by left multiplication of the matrix of row
vectors: `A • f` has `j`th vector `∑ i, A j i • f i`. -/
instance : SMul (Matrix.unitaryGroup (Fin r) 𝕜) (finiteOrthonormalFrame 𝕜 r N) where
  smul A f := ⟨fun j ↦ ∑ i, (A : Matrix (Fin r) (Fin r) 𝕜) j i • f.val i, by
    simpa only [WithLp.toLp_sum, WithLp.toLp_smul] using
      (f.property.orthonormal_sum_smul_iff_mem_unitaryGroup _).2 A.property⟩

@[simp] theorem coe_smul (A : Matrix.unitaryGroup (Fin r) 𝕜) (f : finiteOrthonormalFrame 𝕜 r N) :
    ((A • f : finiteOrthonormalFrame 𝕜 r N) : Fin r → Fin N → 𝕜) =
      fun j ↦ ∑ i, (A : Matrix (Fin r) (Fin r) 𝕜) j i • f.val i := (rfl)

/-- The action of the unitary group on orthonormal frames is the restriction of the action of the
general linear group on frames. -/
theorem toFullRankFrame_smul (A : Matrix.unitaryGroup (Fin r) 𝕜)
    (f : finiteOrthonormalFrame 𝕜 r N) :
    (A • f).toFullRankFrame = Unitary.toUnits A • f.toFullRankFrame := (rfl)

/-- Left multiplication of row vectors is an action of the unitary group on orthonormal
frames. -/
instance : MulAction (Matrix.unitaryGroup (Fin r) 𝕜) (finiteOrthonormalFrame 𝕜 r N) where
  one_smul f := by
    ext j : 2
    simp [Matrix.one_apply]
  mul_smul A B f := by
    ext : 1
    simp only [coe_smul, Submonoid.coe_mul, Matrix.sum_mul_apply_smul]

/-- Each unitary matrix acts continuously on orthonormal frames. -/
instance : ContinuousConstSMul (Matrix.unitaryGroup (Fin r) 𝕜) (finiteOrthonormalFrame 𝕜 r N) where
  continuous_const_smul A :=
    isEmbedding_toFullRankFrame.continuous_iff.2 <| by
      simpa only [Function.comp_def, toFullRankFrame_smul] using
        (continuous_const_smul (Unitary.toUnits A)).comp continuous_toFullRankFrame

/-- The special unitary group acts on orthonormal frames through its inclusion into the unitary
group. For `𝕜 = ℝ` this is the action of the special orthogonal group. -/
instance : MulAction (Matrix.specialUnitaryGroup (Fin r) 𝕜) (finiteOrthonormalFrame 𝕜 r N) :=
  .compHom _ (Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup)

/-- A special unitary matrix acts on orthonormal frames as the same matrix in the unitary
group. -/
theorem specialUnitaryGroup_smul_def (A : Matrix.specialUnitaryGroup (Fin r) 𝕜)
    (f : finiteOrthonormalFrame 𝕜 r N) :
    A • f = Submonoid.inclusion Matrix.specialUnitaryGroup_le_unitaryGroup A • f :=
  (rfl)


/-! ### Unitary matrices acting on the vectors of a frame -/

section UnitaryMap

open Matrix

/-- A unitary matrix `A` carries an orthonormal frame to the orthonormal frame obtained by
applying `A` to each of its vectors. -/
def unitaryMap (A : unitaryGroup (Fin N) 𝕜) (f : finiteOrthonormalFrame 𝕜 r N) :
    finiteOrthonormalFrame 𝕜 r N :=
  ⟨fun i ↦ A.val *ᵥ f.val i, by
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    have h := mem_unitaryGroup_iff_inner_toEuclideanCLM.1 A.property (WithLp.toLp 2 (f.val i))
      (WithLp.toLp 2 (f.val j))
    simp only [toEuclideanCLM_apply, toLpLin_toLp] at h
    rw [h, orthonormal_iff_ite.1 f.property i j]⟩

@[simp]
theorem coe_unitaryMap (A : unitaryGroup (Fin N) 𝕜) (f : finiteOrthonormalFrame 𝕜 r N) :
    ((unitaryMap A f : finiteOrthonormalFrame 𝕜 r N) : Fin r → Fin N → 𝕜) =
      fun i ↦ A.val *ᵥ f.val i :=
  (rfl)

@[simp]
theorem unitaryMap_one (f : finiteOrthonormalFrame 𝕜 r N) : unitaryMap 1 f = f :=
  Subtype.ext <| funext fun i ↦ by simp

theorem unitaryMap_mul (A B : unitaryGroup (Fin N) 𝕜) (f : finiteOrthonormalFrame 𝕜 r N) :
    unitaryMap (A * B) f = unitaryMap A (unitaryMap B f) :=
  Subtype.ext <| funext fun i ↦ by simp [mulVec_mulVec]

/-- Applying a unitary matrix to the vectors of a frame commutes with the change of frame by a
unitary matrix of size `r`. -/
theorem unitaryMap_smul (A : unitaryGroup (Fin N) 𝕜) (B : unitaryGroup (Fin r) 𝕜)
    (f : finiteOrthonormalFrame 𝕜 r N) : unitaryMap A (B • f) = B • unitaryMap A f :=
  Subtype.ext <| funext fun j ↦ by simp [mulVec_sum, mulVec_smul]

/-- The action of the unitary group on orthonormal frames is jointly continuous. -/
@[fun_prop]
theorem continuous_unitaryMap :
    Continuous fun p : unitaryGroup (Fin N) 𝕜 × finiteOrthonormalFrame 𝕜 r N ↦
      unitaryMap p.1 p.2 :=
  continuous_induced_rng.2 <| continuous_pi fun i ↦ by
    simp only [Function.comp_def, coe_unitaryMap]
    exact Continuous.matrix_mulVec (continuous_subtypeVal.comp continuous_fst)
      ((continuous_apply i).comp (continuous_subtypeVal.comp continuous_snd))

variable (𝕜) in
/-- The **standard orthonormal frame** `(e₀, …, e_{r-1})` of `𝕜^N`, for `r ≤ N`. -/
def standard (h : r ≤ N) : finiteOrthonormalFrame 𝕜 r N :=
  ⟨fun i ↦ Pi.single (Fin.castLE h i) 1, by
    simpa only [Function.comp_def, PiLp.toLp_single] using
      (EuclideanSpace.orthonormal_single (𝕜 := 𝕜) (ι := Fin N)).comp _ (Fin.castLE_injective h)⟩

@[simp]
theorem coe_standard (h : r ≤ N) :
    ((standard 𝕜 h : finiteOrthonormalFrame 𝕜 r N) : Fin r → Fin N → 𝕜) =
      fun i ↦ Pi.single (Fin.castLE h i) 1 :=
  (rfl)

variable (𝕜 r N) in
/-- The action of the unitary group `U(N)` on orthonormal `r`-frames by `unitaryMap`. It is a
definition rather than an instance: `U(r)` already acts on the frames by change of frame, and the
two groups coincide when `r = N`. -/
abbrev unitaryMulAction : MulAction (unitaryGroup (Fin N) 𝕜) (finiteOrthonormalFrame 𝕜 r N) where
  smul := unitaryMap
  one_smul := unitaryMap_one
  mul_smul := unitaryMap_mul

variable (𝕜 r N) in
/-- The action of `SU(N)` on orthonormal `r`-frames, through the unitary group. Like
`unitaryMulAction`, it is a definition rather than an instance. -/
noncomputable abbrev specialUnitaryMulAction :
    MulAction (specialUnitaryGroup (Fin N) 𝕜) (finiteOrthonormalFrame 𝕜 r N) :=
  letI := unitaryMulAction 𝕜 r N
  MulAction.compHom _ (Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup)

/-- Under `specialUnitaryMulAction`, a special unitary matrix acts on frames by `unitaryMap`. It is
not a `simp` lemma: over `ℝ` it would subsume `specialOrthogonal_smul_def`. -/
theorem specialUnitary_smul_def (A : specialUnitaryGroup (Fin N) 𝕜)
    (f : finiteOrthonormalFrame 𝕜 r N) :
    letI := specialUnitaryMulAction 𝕜 r N
    A • f = unitaryMap ⟨A.val, A.property.1⟩ f :=
  (rfl)

variable (𝕜 r N) in
/-- The action `specialUnitaryMulAction` of `SU(N)` on orthonormal frames is jointly continuous. -/
theorem continuousSMul_specialUnitaryMulAction :
    letI := specialUnitaryMulAction 𝕜 r N
    ContinuousSMul (specialUnitaryGroup (Fin N) 𝕜) (finiteOrthonormalFrame 𝕜 r N) :=
  letI := specialUnitaryMulAction 𝕜 r N
  ⟨continuous_unitaryMap.comp
    (((continuous_subtypeVal.subtype_mk _).comp continuous_fst).prodMk continuous_snd)⟩

variable (r N) in
/-- The action of `SO(N)` on orthonormal real `r`-frames: the action `specialUnitaryMulAction` of
`SU(N)` over `ℝ`, since `Matrix.specialOrthogonalGroup` is `Matrix.specialUnitaryGroup` for the
trivial star. -/
noncomputable abbrev specialOrthogonalMulAction :
    MulAction (specialOrthogonalGroup (Fin N) ℝ) (finiteOrthonormalFrame ℝ r N) :=
  specialUnitaryMulAction ℝ r N

/-- Under `specialOrthogonalMulAction`, a special orthogonal matrix acts on frames by
`unitaryMap`. -/
@[simp]
theorem specialOrthogonal_smul_def (A : specialOrthogonalGroup (Fin N) ℝ)
    (f : finiteOrthonormalFrame ℝ r N) :
    letI := specialOrthogonalMulAction r N
    A • f = unitaryMap ⟨A.val, A.property.1⟩ f :=
  specialUnitary_smul_def A f

/-- The action `specialOrthogonalMulAction` of `SO(N)` on orthonormal real frames is jointly
continuous. -/
theorem continuousSMul_specialOrthogonalMulAction :
    letI := specialOrthogonalMulAction r N
    ContinuousSMul (specialOrthogonalGroup (Fin N) ℝ) (finiteOrthonormalFrame ℝ r N) :=
  continuousSMul_specialUnitaryMulAction ℝ r N

end UnitaryMap

end finiteOrthonormalFrame

namespace finiteFullRankFrame

variable {𝕜 r N}

/-- The vectors of a frame, transported to `EuclideanSpace 𝕜 (Fin N)`, are linearly
independent. -/
theorem linearIndependent_toLp (f : finiteFullRankFrame 𝕜 r N) :
    LinearIndependent 𝕜 fun i ↦ (WithLp.toLp 2 (f.val i) : EuclideanSpace 𝕜 (Fin N)) :=
  f.property.map' (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.toLinearMap
    (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).symm.ker

/-- The orthonormal frame obtained from a frame by the normalized Gram-Schmidt process for the
standard inner product of `EuclideanSpace 𝕜 (Fin N)`. -/
noncomputable def orthonormalize (f : finiteFullRankFrame 𝕜 r N) : finiteOrthonormalFrame 𝕜 r N :=
  ⟨fun i ↦ WithLp.ofLp (gramSchmidtNormed 𝕜
      (fun j ↦ (WithLp.toLp 2 (f.val j) : EuclideanSpace 𝕜 (Fin N))) i), by
    simpa only [WithLp.toLp_ofLp] using gramSchmidtNormed_orthonormal f.linearIndependent_toLp⟩

theorem coe_orthonormalize (f : finiteFullRankFrame 𝕜 r N) :
    (orthonormalize f : Fin r → Fin N → 𝕜) = fun i ↦ WithLp.ofLp (gramSchmidtNormed 𝕜
      (fun j ↦ (WithLp.toLp 2 (f.val j) : EuclideanSpace 𝕜 (Fin N))) i) := (rfl)

/-- Gram-Schmidt orthonormalization depends continuously on the frame. -/
@[fun_prop]
theorem continuous_orthonormalize :
    Continuous (orthonormalize : finiteFullRankFrame 𝕜 r N → _) :=
  .subtype_mk (continuous_pi fun i ↦ (PiLp.continuous_ofLp 2 _).comp <|
    Continuous.gramSchmidtNormed
      (v := fun j (f : finiteFullRankFrame 𝕜 r N) ↦
        (WithLp.toLp 2 (f.val j) : EuclideanSpace 𝕜 (Fin N))) i
      (fun j _ ↦ (PiLp.continuous_toLp 2 _).comp <|
        (continuous_apply j).comp continuous_subtypeVal)
      fun f ↦ f.linearIndependent_toLp.linearIndepOn _) _

/-- Gram-Schmidt orthonormalization does not change the span of a frame. -/
@[simp] theorem span_range_orthonormalize (f : finiteFullRankFrame 𝕜 r N) :
    Submodule.span 𝕜 (range (orthonormalize f).val) = Submodule.span 𝕜 (range f.val) := by
  have h := congrArg (Submodule.map (WithLp.linearEquiv 2 𝕜 (Fin N → 𝕜)).toLinearMap)
    ((span_gramSchmidtNormed_range (𝕜 := 𝕜)
      (fun j ↦ (WithLp.toLp 2 (f.val j) : EuclideanSpace 𝕜 (Fin N)))).trans (span_gramSchmidt 𝕜 _))
  simpa only [Submodule.map_span, ← range_comp, LinearEquiv.coe_toLinearMap, WithLp.coe_linearEquiv,
    Function.comp_def, WithLp.ofLp_toLp, coe_orthonormalize] using h

end finiteFullRankFrame

namespace finiteOrthonormalFrame

variable {𝕜 r N}

/-- Gram-Schmidt orthonormalization fixes orthonormal frames, so orthonormal frames are a retract
of all frames. -/
@[simp] theorem orthonormalize_toFullRankFrame (f : finiteOrthonormalFrame 𝕜 r N) :
    f.toFullRankFrame.orthonormalize = f := by
  refine Subtype.ext <| funext fun i ↦ ?_
  apply WithLp.toLp_injective 2
  have hgs : gramSchmidt 𝕜 (fun j ↦ (WithLp.toLp 2 (f.val j) : EuclideanSpace 𝕜 (Fin N))) =
      fun j ↦ WithLp.toLp 2 (f.val j) :=
    gramSchmidt_of_orthogonal 𝕜 fun _ _ hij ↦ f.property.2 hij
  simp [finiteFullRankFrame.coe_orthonormalize, gramSchmidtNormed, hgs, f.property.1 i]

variable (𝕜) in
/-- An orthonormal one-frame of `𝕜^N` is the same as a unit vector of `EuclideanSpace 𝕜 (Fin N)`.
For `𝕜 = ℂ` this identifies `V₁(ℂ^N)` with the sphere `S^(2N-1)`. -/
def sphereHomeomorph (N : ℕ) :
    finiteOrthonormalFrame 𝕜 1 N ≃ₜ Metric.sphere (0 : EuclideanSpace 𝕜 (Fin N)) 1 where
  toFun f := ⟨WithLp.toLp 2 (f.val 0), mem_sphere_zero_iff_norm.2 (f.property.1 0)⟩
  invFun y := ⟨fun _ ↦ WithLp.ofLp (y : EuclideanSpace 𝕜 (Fin N)),
    orthonormal_subsingleton_iff.2 fun _ ↦ norm_eq_of_mem_sphere y⟩
  left_inv f := Subtype.ext <| funext fun i ↦ by rw [Subsingleton.elim i 0]
  right_inv y := rfl
  continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    ((continuous_apply 0).comp continuous_subtypeVal)) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun _ ↦
    (PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal) _

@[simp]
theorem coe_sphereHomeomorph_apply (f : finiteOrthonormalFrame 𝕜 1 N) :
    (sphereHomeomorph 𝕜 N f : EuclideanSpace 𝕜 (Fin N)) = WithLp.toLp 2 (f.val 0) :=
  (rfl)

@[simp]
theorem coe_sphereHomeomorph_symm_apply (y : Metric.sphere (0 : EuclideanSpace 𝕜 (Fin N)) 1)
    (i : Fin 1) :
    ((sphereHomeomorph 𝕜 N).symm y).val i = WithLp.ofLp (y : EuclideanSpace 𝕜 (Fin N)) :=
  (rfl)

/-- There is an orthonormal `r`-frame of `𝕜^N` exactly when `r ≤ N`: the span of such a frame is
an `r`-dimensional subspace, and the standard frame `(e₀, …, e_{r-1})` exists for `r ≤ N`. -/
theorem nonempty_iff_le : Nonempty (finiteOrthonormalFrame 𝕜 r N) ↔ r ≤ N :=
  ⟨fun ⟨f⟩ ↦ finiteGrassmannian.nonempty_iff_le.1 ⟨finiteGrassmannian.frameSpan f.toFullRankFrame⟩,
    fun h ↦ ⟨standard 𝕜 h⟩⟩

/-- For `N < r`, there is no orthonormal `r`-frame of `𝕜^N`. -/
theorem isEmpty_of_lt (h : N < r) : IsEmpty (finiteOrthonormalFrame 𝕜 r N) :=
  not_nonempty_iff.1 fun hf ↦ (nonempty_iff_le.1 hf).not_gt h

end finiteOrthonormalFrame

namespace finiteGrassmannian

variable {𝕜 r N}

/-- The standard plane is the span of the standard orthonormal frame. -/
theorem standardPlane_eq_frameSpan (h : r ≤ N) :
    standardPlane 𝕜 h = frameSpan (finiteOrthonormalFrame.standard 𝕜 h).toFullRankFrame := by
  classical
  apply Subtype.ext
  rw [coe_standardPlane, ← Fin.range_castLE h, coe_frameSpan,
    finiteOrthonormalFrame.coe_toFullRankFrame, finiteOrthonormalFrame.coe_standard]
  simp [Pi.spanSubset, ← Set.range_comp, Function.comp_def, Pi.basisFun_apply]

/-- Gram-Schmidt orthonormalization does not change the span of a frame. -/
@[simp] theorem frameSpan_toFullRankFrame_orthonormalize (f : finiteFullRankFrame 𝕜 r N) :
    frameSpan f.orthonormalize.toFullRankFrame = frameSpan f := by
  rw [Subtype.ext_iff, coe_frameSpan, coe_frameSpan, finiteOrthonormalFrame.coe_toFullRankFrame]
  exact f.span_range_orthonormalize

/-- Every `r`-dimensional subspace of `Fin N → 𝕜` is spanned by an orthonormal frame. -/
theorem frameSpan_toFullRankFrame_surjective :
    Function.Surjective fun f : finiteOrthonormalFrame 𝕜 r N ↦ frameSpan f.toFullRankFrame :=
  fun V ↦
    let ⟨f, hf⟩ := frameSpan_surjective V
    ⟨f.orthonormalize, (frameSpan_toFullRankFrame_orthonormalize f).trans hf⟩

/-- The finite Grassmannian also carries the quotient topology of the span map on orthonormal
frames. -/
theorem isQuotientMap_frameSpan_toFullRankFrame :
    IsQuotientMap fun f : finiteOrthonormalFrame 𝕜 r N ↦ frameSpan f.toFullRankFrame :=
  IsQuotientMap.of_comp finiteFullRankFrame.continuous_orthonormalize (by fun_prop) <| by
    convert (isQuotientMap_frameSpan : IsQuotientMap (frameSpan : finiteFullRankFrame 𝕜 r N → _))
    exact funext frameSpan_toFullRankFrame_orthonormalize

/-- The finite real and complex Grassmannians are compact. -/
instance : CompactSpace (finiteGrassmannian 𝕜 r N) :=
  frameSpan_toFullRankFrame_surjective.compactSpace (by fun_prop)

@[simp] theorem frameSpan_toFullRankFrame_smul (A : Matrix.unitaryGroup (Fin r) 𝕜)
    (f : finiteOrthonormalFrame 𝕜 r N) :
    frameSpan (A • f).toFullRankFrame = frameSpan f.toFullRankFrame := by
  rw [finiteOrthonormalFrame.toFullRankFrame_smul, frameSpan_smul]

/-- Two orthonormal frames span the same subspace exactly when they lie in the same orbit of the
unitary group. -/
theorem frameSpan_toFullRankFrame_eq_iff {f g : finiteOrthonormalFrame 𝕜 r N} :
    frameSpan f.toFullRankFrame = frameSpan g.toFullRankFrame ↔
      g ∈ MulAction.orbit (Matrix.unitaryGroup (Fin r) 𝕜) f := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- The change of frame is invertible; it is unitary because both frames are orthonormal.
    obtain ⟨A, hA : A • f.toFullRankFrame = g.toFullRankFrame⟩ := frameSpan_eq_frameSpan_iff.1 h
    have hcoe : g.val = fun j ↦ ∑ i, (A : Matrix (Fin r) (Fin r) 𝕜) j i • f.val i :=
      (congrArg Subtype.val hA).symm.trans (finiteFullRankFrame.coe_smul A _)
    have hmem : (A : Matrix (Fin r) (Fin r) 𝕜) ∈ Matrix.unitaryGroup (Fin r) 𝕜 :=
      (f.property.orthonormal_sum_smul_iff_mem_unitaryGroup _).1 <| by
        simpa only [hcoe, WithLp.toLp_sum, WithLp.toLp_smul] using g.property
    exact ⟨⟨A, hmem⟩, Subtype.ext hcoe.symm⟩
  · rintro ⟨A, rfl⟩
    exact (frameSpan_toFullRankFrame_smul A f).symm

variable (𝕜 r N) in
/-- The finite Grassmannian is homeomorphic to the space of orbits of orthonormal frames under the
unitary group, by taking the span of a representative frame. -/
noncomputable def unitaryOrbitHomeomorph :
    MulAction.orbitRel.Quotient (Matrix.unitaryGroup (Fin r) 𝕜) (finiteOrthonormalFrame 𝕜 r N) ≃ₜ
      finiteGrassmannian 𝕜 r N :=
  (Homeomorph.Quotient.congrRight
    (r' := Setoid.ker fun f : finiteOrthonormalFrame 𝕜 r N ↦ frameSpan f.toFullRankFrame)
    fun _ _ ↦ MulAction.orbitRel_apply.trans
      (frameSpan_toFullRankFrame_eq_iff.symm.trans eq_comm)).trans
    (IsQuotientMap.homeomorph (f := ⟨_, by fun_prop⟩) isQuotientMap_frameSpan_toFullRankFrame)

@[simp] theorem unitaryOrbitHomeomorph_mk (f : finiteOrthonormalFrame 𝕜 r N) :
    unitaryOrbitHomeomorph 𝕜 r N (Quotient.mk _ f) = frameSpan f.toFullRankFrame := (rfl)

@[simp] theorem unitaryOrbitHomeomorph_symm_frameSpan (f : finiteOrthonormalFrame 𝕜 r N) :
    (unitaryOrbitHomeomorph 𝕜 r N).symm (frameSpan f.toFullRankFrame) = Quotient.mk _ f :=
  (unitaryOrbitHomeomorph 𝕜 r N).symm_apply_eq.2 (unitaryOrbitHomeomorph_mk f).symm

end finiteGrassmannian

end TauCeti
