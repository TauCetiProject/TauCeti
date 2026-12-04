/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Euclidean
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Orientation
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Twist.Transitive
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Basic

/-!
# Twisting acts transitively on `Spinᶜ` structures with a given orientation

Let `E → X` be a real vector bundle of rank `n ≥ 1` with continuous fibre norms. Principal
`U(1)`-bundles `L` act on `Spinᶜ` structures on `E` by twisting (`TauCeti.SpinCStructure.twist`),
freely on equivalence classes (`TauCeti.SpinCStructure.nonempty_twist_equiv_self_iff`), and they
preserve the induced orientation of the fibres
(`TauCeti.OrthonormalFrameLift.fiberOrientation_twist`). This file shows that, conversely, two
`Spinᶜ` structures inducing the same orientation differ by a twist: some twist `s.twist L` is
equivalent to `t` exactly when `s` and `t` induce the same orientation
(`TauCeti.SpinCStructure.exists_twist_equiv_iff_fiberOrientation_eq`). So the action of principal
`U(1)`-bundles on the classes of `Spinᶜ` structures inducing a fixed orientation is free and
transitive.

**Local equivalence.** Near a point, take local sections `p` of `s` and `q` of `t`. Their frames
differ by an orthogonal transformation `u y`, depending continuously on `y` since the fibre norms
are continuous, and of positive determinant since both frames induce the same orientation. The
rotation homomorphism `Spin(n) → SO(n)` is a covering map
(`TauCeti.CliffordAlgebra.isCoveringMap_realCliffordSpinToEuclideanSpecialOrthogonal`), so `u`
lifts near the point to a continuous family `σ (u y)` in `Spin(n)`, and the corrected section
`q • [σ (u y), 1]⁻¹` of `t` has the frames of `p`
(`TauCeti.SpinCStructure.toFrame_op_ofSpin_smul`). Locally equivalent lifts differ by a twist
(`TauCeti.OrthonormalFrameLift.exists_twist_equiv_of_forall_exists_continuousOn`).

## Main results

* `TauCeti.SpinCStructure.toFrame_op_ofSpin_smul`: the frame map of a `Spinᶜ` structure is
  equivariant for `Spin(n) ⊆ Spinᶜ(n)` and its rotations of orthonormal frames.
* `TauCeti.SpinCStructure.exists_twist_equiv_iff_fiberOrientation_eq`: a twist of `s` is
  equivalent to `t` exactly when `s` and `t` induce the same orientation.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
* D. A. Salamon, *Spin Geometry and Seiberg–Witten Invariants*, 1999, §5.2.
-/

public section

noncomputable section

open Bundle MulOpposite Set Topology CliffordAlgebra TauCeti.PrincipalBundle

namespace TauCeti

namespace SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {V : X → Type}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V]
  [VectorBundle ℝ F V] {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V] [VectorBundle ℝ F V] in
/-- The frame map of a `Spinᶜ` structure is equivariant for the right action of `Spin(n)`, through
`s ↦ [s, 1]`, on `P` and the right action of `SO(n)` on orthonormal frames, via
`TauCeti.CliffordAlgebra.realCliffordSpinToEuclideanSpecialOrthogonal`. -/
theorem toFrame_op_ofSpin_smul (s : SpinCStructure F V n) (g : realCliffordSpinGroupZero n)
    (p : TotalSpace (spinCGroup (realCliffordForm n 0) hQ) s.P) :
    s.toFrame (op (spinCGroup.ofSpin _ hQ g) • p) =
      op ((CliffordAlgebra.realCliffordSpinToEuclideanSpecialOrthogonal n g :
          specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))) :
        unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) • s.toFrame p := by
  obtain ⟨x, p⟩ := p
  refine OrthonormalFrameBundle.ext_totalSpaceMk fun v ↦ ?_
  rw [TotalSpace.smul_mk, spinCGroup.ofSpin_apply, s.toFrame_smul_mk,
    OrthonormalFrameBundle.frame_smul_apply, unop_op,
    CliffordAlgebra.realCliffordSpinToEuclideanSpecialOrthogonal_apply_apply, WithLp.ofLp_toLp]
  -- The two sides differ only in the base point, and acting on a frame keeps its base point.
  rfl

/-- `Spinᶜ(n)` acts on frames by transformations of determinant `1`. -/
private theorem det_pos (g : spinCGroup (realCliffordForm n 0) hQ) :
    0 < (LinearEquiv.det ((QuadraticMap.specialOrthogonalGroup (realCliffordForm n 0)).subtype.comp
      (spinCGroup.toSpecialOrthogonal (realCliffordForm n 0) hQ) g) : ℝ) := by
  simp [QuadraticMap.det_coe_specialOrthogonalGroup]

/-- The orthogonal transformation `f⁻¹ ∘ f'` of `ℝⁿ` carrying a frame `f` to a frame `f'` of the
same fibre, as an element of the unitary group of `ℝⁿ →L[ℝ] ℝⁿ`: the division map of the
orthonormal frames (`TauCeti.OrthonormalFrameBundle.division_eq`), here without the principal
bundle structure on the frames, which needs the rank of `F` as an instance. -/
private def frameDivision {x : X} (f f' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] V x) :
    unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  Unitary.linearIsometryEquiv.symm (f'.trans f.symm)

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiberBundle F V] [VectorBundle ℝ F V] [NeZero n] in
/-- The frame `f` moved by `f⁻¹ ∘ f'` is `f'`. -/
private theorem op_frameDivision_smul {x : X} (f f' : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] V x) :
    op (frameDivision f f') • (⟨x, f⟩ : OrthonormalFrameBundle ℝ F V (EuclideanSpace ℝ (Fin n))) =
      ⟨x, f'⟩ :=
  OrthonormalFrameBundle.mk_eq_mk_iff.2 <| LinearIsometryEquiv.ext fun v ↦ by
    simp [frameDivision]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V] [VectorBundle ℝ F V] in
/-- Frames of two `Spinᶜ` structures inducing the same orientation differ by a special orthogonal
transformation. -/
private theorem frameDivision_mem_specialOrthogonalGroup {s t : SpinCStructure F V n}
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)}
    (h : ∀ x, s.fiberOrientation o x = t.fiberOrientation o x) {x : X} (p : s.P x) (p' : t.P x) :
    frameDivision (s.frameAt p) (t.frameAt p') ∈
      specialOrthogonalGroup (EuclideanSpace ℝ (Fin n)) := by
  have hst := h x
  rw [s.fiberOrientation_eq_map_frameAt det_pos o p,
    t.fiberOrientation_eq_map_frameAt det_pos o p'] at hst
  have hA : (t.frameAt p').toLinearEquiv =
      ((t.frameAt p').trans (s.frameAt p).symm).toLinearEquiv.trans
        (s.frameAt p).toLinearEquiv := by
    ext v
    simp
  rw [hA, Orientation.map_trans] at hst
  have hmap := ((Orientation.map (Fin n) (s.frameAt p).toLinearEquiv).injective hst).symm
  rw [Orientation.map_eq_iff_det_pos _ _ (by simp)] at hmap
  rw [mem_specialOrthogonalGroup_iff_det_pos]
  exact hmap

variable [ContinuousFiberNorm F V]

omit [NeZero n] in
/-- For continuous families of frames, `f⁻¹ ∘ f'` depends continuously on the base point. -/
private theorem continuousOn_frameDivision {U : Set X}
    {f f' : ∀ y, EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] V y}
    (hf : ContinuousOn (fun y ↦
      (⟨y, f y⟩ : OrthonormalFrameBundle ℝ F V (EuclideanSpace ℝ (Fin n)))) U)
    (hf' : ContinuousOn (fun y ↦
      (⟨y, f' y⟩ : OrthonormalFrameBundle ℝ F V (EuclideanSpace ℝ (Fin n)))) U) :
    ContinuousOn (fun y ↦ frameDivision (f y) (f' y)) U := by
  refine IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_clm_apply.2 fun v ↦ ?_)
  have hw : ContinuousOn (fun y ↦ (⟨y, f' y v⟩ : TotalSpace F V)) U :=
    OrthonormalFrameBundle.continuous_totalSpaceMk_frame_apply.comp_continuousOn
      (hf'.prodMk continuousOn_const) (s := U)
  simpa [frameDivision] using OrthonormalFrameBundle.continuousOn_frame_symm_apply hf hw

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContinuousFiberNorm F V] in
/-- Moving a point `q` of `t` by `[g, 1]⁻¹`, where the rotation of `g` carries the frame of a point
`p` of `s` to that of `q`, gives a point with the frame of `p`. -/
private theorem toFrame_op_inv_ofSpin_smul {s t : SpinCStructure F V n} {y : X} (p : s.P y)
    (q : t.P y) {g : realCliffordSpinGroupZero n}
    (hg : (CliffordAlgebra.realCliffordSpinToEuclideanSpecialOrthogonal n g :
      unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) =
        frameDivision (s.frameAt p) (t.frameAt q)) :
    t.toFrame ⟨y, op (spinCGroup.ofSpin _ hQ g)⁻¹ • q⟩ = s.toFrame ⟨y, p⟩ := by
  rw [← map_inv, ← TotalSpace.smul_mk, toFrame_op_ofSpin_smul, map_inv,
    OrthonormalFrameLift.toFrame_mk, OrthonormalFrameLift.toFrame_mk,
    ← op_frameDivision_smul (s.frameAt p) (t.frameAt q), smul_smul, ← op_mul, Subgroup.coe_inv,
    hg, mul_inv_cancel, op_one, one_smul]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContinuousFiberNorm F V] in
/-- A continuous local section of a `Spinᶜ` structure has continuous frames. -/
private theorem continuousOn_mk_frameAt {s : SpinCStructure F V n} {U : Set X} {r : ∀ y, s.P y}
    (hr : ContinuousOn (fun y ↦ TotalSpace.mk' (spinCGroup (realCliffordForm n 0) hQ) y (r y)) U) :
    ContinuousOn (fun y ↦
      (⟨y, s.frameAt (r y)⟩ : OrthonormalFrameBundle ℝ F V (EuclideanSpace ℝ (Fin n)))) U :=
  (s.continuous_toFrame.comp_continuousOn hr).congr fun y _ ↦ (s.toFrame_mk (r y)).symm

/-- **`Spinᶜ` structures inducing the same orientation are locally equivalent**: near every point
they have continuous local sections with the same frames. -/
private theorem exists_continuousOn_toFrame_eq {s t : SpinCStructure F V n}
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)}
    (h : ∀ x, s.fiberOrientation o x = t.fiberOrientation o x) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ (p : ∀ y, s.P y) (p' : ∀ y, t.P y),
      ContinuousOn (fun y ↦ TotalSpace.mk' (spinCGroup (realCliffordForm n 0) hQ) y (p y)) U ∧
      ContinuousOn (fun y ↦ TotalSpace.mk' (spinCGroup (realCliffordForm n 0) hQ) y (p' y)) U ∧
      ∀ y ∈ U, t.toFrame ⟨y, p' y⟩ = s.toFrame ⟨y, p y⟩ := by
  -- Local sections `p` of `s` and `q` of `t`, and the rotations `u` between their frames.
  let e := trivializationAt (spinCGroup (realCliffordForm n 0) hQ) s.P x₀
  let e' := trivializationAt (spinCGroup (realCliffordForm n 0) hQ) t.P x₀
  let p : ∀ y, s.P y := fun y ↦ e.symm y 1
  let q : ∀ y, t.P y := fun y ↦ e'.symm y 1
  let U₀ := e.baseSet ∩ e'.baseSet
  have hp : ContinuousOn (fun y ↦ TotalSpace.mk' (spinCGroup (realCliffordForm n 0) hQ) y (p y))
      U₀ :=
    (e.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hy ↦ ⟨hy, mem_univ _⟩).mono inter_subset_left
  have hq : ContinuousOn (fun y ↦ TotalSpace.mk' (spinCGroup (realCliffordForm n 0) hQ) y (q y))
      U₀ :=
    (e'.continuousOn_symm.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hy ↦ ⟨hy, mem_univ _⟩).mono inter_subset_right
  let u : X → specialOrthogonalGroup (EuclideanSpace ℝ (Fin n)) := fun y ↦
    ⟨frameDivision (s.frameAt (p y)) (t.frameAt (q y)),
      frameDivision_mem_specialOrthogonalGroup h (p y) (q y)⟩
  have hu : ContinuousOn u U₀ := IsInducing.subtypeVal.continuousOn_iff.2
    (continuousOn_frameDivision (continuousOn_mk_frameAt hp) (continuousOn_mk_frameAt hq))
  -- A continuous local inverse `σ` of the covering `Spin(n) → SO(n)` near `u x₀`.
  have hπ :=
    (CliffordAlgebra.isCoveringMap_realCliffordSpinToEuclideanSpecialOrthogonal n).isLocalHomeomorph
  obtain ⟨g₀, hg₀⟩ :=
    CliffordAlgebra.realCliffordSpinToEuclideanSpecialOrthogonal_surjective n (u x₀)
  let σ := hπ.localInverseAt g₀
  have hux₀ : u x₀ ∈ σ.source := hg₀ ▸ hπ.apply_self_mem_localInverseAt_source
  have hx₀ : x₀ ∈ U₀ :=
    ⟨mem_baseSet_trivializationAt _ _ x₀, mem_baseSet_trivializationAt _ _ x₀⟩
  -- The corrected section `q • [σ (u y), 1]⁻¹` of `t` has the frames of `p`.
  refine ⟨U₀ ∩ u ⁻¹' σ.source,
    hu.isOpen_inter_preimage (e.open_baseSet.inter e'.open_baseSet) σ.open_source, ⟨hx₀, hux₀⟩,
    p, fun y ↦ op (spinCGroup.ofSpin _ hQ (σ (u y)))⁻¹ • q y, hp.mono inter_subset_left, ?_,
    fun y hy ↦ toFrame_op_inv_ofSpin_smul (p y) (q y)
      (congrArg Subtype.val (hπ.apply_localInverseAt_of_mem hy.2))⟩
  exact (hq.mono inter_subset_left).totalSpaceMk_smul (f := id)
    ((spinCGroup.continuous_ofSpin _ hQ).comp_continuousOn
      (σ.continuousOn.comp (hu.mono inter_subset_left) fun _ hy ↦ hy.2)).inv

/-- **Principal `U(1)`-bundles act transitively on the `Spinᶜ` structures inducing a given
orientation.** For `Spinᶜ` structures `s` and `t` on a vector bundle with continuous fibre norms,
some twist `s.twist L` of `s` by a principal `U(1)`-bundle `L` is equivalent to `t` exactly when `s`
and `t` induce the same orientation of every fibre. Twisting preserves the orientation
(`TauCeti.OrthonormalFrameLift.fiberOrientation_twist`); conversely, structures with the same
orientation have local sections with the same frames, because the rotation homomorphism
`Spinᶜ(n) → SO(n)` has continuous local sections, and so they differ by a twist
(`TauCeti.OrthonormalFrameLift.exists_twist_equiv_of_forall_exists_continuousOn`). -/
theorem exists_twist_equiv_iff_fiberOrientation_eq (s t : SpinCStructure F V n)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) :
    (∃ (L : X → Type) (_ : TopologicalSpace (TotalSpace Circle L))
        (_ : ∀ x, TopologicalSpace (L x)) (_ : FiberBundle Circle L)
        (_ : ∀ x, MulAction Circleᵐᵒᵖ (L x)) (_ : PrincipalBundle Circle L),
        Nonempty ((s.twist L).Equiv t)) ↔
      ∀ x, s.fiberOrientation o x = t.fiberOrientation o x := by
  refine ⟨fun ⟨L, _, _, _, _, _, ⟨φ⟩⟩ x ↦ ?_, fun h ↦ ?_⟩
  · rw [φ.fiberOrientation_eq_of_det_pos det_pos]
    exact (OrthonormalFrameLift.fiberOrientation_twist det_pos s L _ _ _ _ _ o x).symm
  have hι : (fun w : Circle ↦ spinCGroup.mulCircle _ hQ (1, w)) = spinCGroup.ofCircle _ hQ :=
    funext fun w ↦ by rw [spinCGroup.mulCircle_apply, one_mul]
  refine OrthonormalFrameLift.exists_twist_equiv_of_forall_exists_continuousOn s t
    (spinCGroup.mulCircle _ hQ) (spinCGroup.continuous_mulCircle _ _)
    (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_mulCircle _ _)
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply
    (spinCGroup.mulCircle_comp_inl _ _) (fun g hg ↦ ?_) ?_ (exists_continuousOn_toFrame_eq h)
  · obtain ⟨w, rfl⟩ := (spinCGroup.mem_ker_toSpecialOrthogonal_iff _ hQ
      (nondegenerate_realCliffordForm n 0) g).1 (OneMemClass.coe_eq_one.1 hg)
    exact ⟨w, congrFun hι w⟩
  · rw [hι]
    exact ((spinCGroup.continuous_ofCircle _ hQ).isClosedEmbedding
      (spinCGroup.ofCircle_injective _ hQ)).isEmbedding

end SpinCStructure

end TauCeti
