/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Euclidean
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Twist.Transitive
public import TauCeti.Topology.VectorBundle.Riemannian.Hermitian
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Basic
public import TauCeti.Topology.VectorBundle.SpinStructure.Twist.Sign
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Twisting acts transitively on Spin and `Spinᶜ` structures with a given orientation

Let `E → X` be a real vector bundle of rank `n ≥ 1` with continuous fibre norms. Principal
`ℤ/2`-bundles `L` act on Spin structures on `E` by twisting (`TauCeti.SpinStructure.twist`), and
principal `U(1)`-bundles act on `Spinᶜ` structures (`TauCeti.SpinCStructure.twist`). Both actions
are free on equivalence classes (`TauCeti.SpinStructure.nonempty_twist_equiv_self_iff`,
`TauCeti.SpinCStructure.nonempty_twist_equiv_self_iff`) and preserve the induced orientation of the
fibres (`TauCeti.SpinStructure.fiberOrientation_twist`,
`TauCeti.SpinCStructure.fiberOrientation_twist`). This file shows that, conversely, two structures
inducing the same orientation differ by a twist: some twist `s.twist L` is equivalent to `t` exactly
when `s` and `t` induce the same orientation
(`TauCeti.SpinStructure.exists_twist_equiv_iff_fiberOrientation_eq`,
`TauCeti.SpinCStructure.exists_twist_equiv_iff_fiberOrientation_eq`). So the action of the double
covers of the base on the classes of Spin structures inducing a fixed orientation is free and
transitive, and so is the action of the principal `U(1)`-bundles on the classes of `Spinᶜ`
structures inducing a fixed orientation. On paracompact Hausdorff bases the double covers are
classified by `H¹(X; ℤ/2)`; that classification is not formalized here.

**Local equivalence.** Let `s` and `t` be lifts of the orthonormal frame bundle along
`ρ : G →* GL(ℝⁿ)`, where `G` acts by transformations of positive determinant and receives a
continuous homomorphism `ι : Spin(n) →* G` through which `Spin(n)` moves the frames of `t` by
its rotations. Near a point, take local sections `p` of `s` and `q` of `t`. Their frames differ
by an orthogonal transformation `u y`, depending continuously on `y` since the fibre norms are
continuous, and of positive determinant when `s` and `t` induce the same orientation. The
rotation homomorphism `Spin(n) → SO(n)` is a covering map
(`TauCeti.CliffordAlgebra.isCoveringMap_realCliffordSpinToEuclideanSpecialOrthogonal`), so `u`
lifts near the point to a continuous family `σ (u y)` in `Spin(n)`, and the corrected section
`q • ι (σ (u y))⁻¹` of `t` has the frames of `p`
(`TauCeti.OrthonormalFrameLift.exists_continuousOn_toFrame_eq_of_fiberOrientation_eq`). Locally
equivalent lifts differ by a twist
(`TauCeti.OrthonormalFrameLift.exists_twist_equiv_of_forall_exists_continuousOn`). For Spin
structures `ι` is the identity, and for `Spinᶜ` structures it is the inclusion `g ↦ [g, 1]`.

## Main results

* `TauCeti.OrthonormalFrameLift.exists_continuousOn_toFrame_eq_of_fiberOrientation_eq`: lifts
  inducing the same orientation, whose structure group receives `Spin(n)` compatibly with its
  rotations of frames, are locally equivalent.
* `TauCeti.SpinStructure.exists_twist_equiv_iff_fiberOrientation_eq`: a twist of a Spin structure
  `s` by a double cover is equivalent to `t` exactly when `s` and `t` induce the same orientation.
* `TauCeti.SpinCStructure.exists_twist_equiv_iff_fiberOrientation_eq`: a twist of a `Spinᶜ`
  structure `s` by a principal `U(1)`-bundle is equivalent to `t` exactly when `s` and `t` induce
  the same orientation.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  Theorem 1.7, and Appendix D.
* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., World Scientific, 2020,
  Remark 12.2.28.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
* D. A. Salamon, *Spin Geometry and Seiberg–Witten Invariants*, 1999, §5.2.
-/

public section

noncomputable section

open Bundle MulOpposite Set Topology CliffordAlgebra TauCeti.PrincipalBundle

namespace TauCeti

/-! ### Lifts inducing the same orientation are locally equivalent -/

namespace OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {n : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}

/-- Frames of two lifts inducing the same orientation of a fibre differ by a special orthogonal
transformation, when the structure group acts by transformations of positive determinant. -/
private theorem frameDivision_mem_specialOrthogonalGroup
    (hρ : ∀ g, 0 < (LinearEquiv.det (ρ g) : ℝ)) {s t : OrthonormalFrameLift F E n G ρ}
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)} {x : X}
    (h : s.fiberOrientation o x = t.fiberOrientation o x) (p : s.P x) (p' : t.P x) :
    OrthonormalFrameBundle.frameDivision (s.frameAt p) (t.frameAt p') ∈
      specialOrthogonalGroup (EuclideanSpace ℝ (Fin n)) := by
  rw [s.fiberOrientation_eq_map_frameAt hρ o p, t.fiberOrientation_eq_map_frameAt hρ o p'] at h
  have hdet := (Orientation.map_eq_map_iff_det_pos o (t.frameAt p').toLinearEquiv
    (s.frameAt p).toLinearEquiv (by simp)).1 h.symm
  rw [mem_specialOrthogonalGroup_iff_det_pos]
  convert hdet using 3
  ext v
  simp

/-- Moving a point `q` of `t` by `ι g⁻¹`, where the rotation of `g` carries the frame of a point
`p` of `s` to that of `q`, gives a point with the frame of `p`. -/
private theorem toFrame_op_inv_smul_of_toFrame_op_smul {s t : OrthonormalFrameLift F E n G ρ}
    {ι : realCliffordSpinGroupZero n →* G}
    (hι : ∀ g (q : TotalSpace G t.P), t.toFrame (op (ι g) • q) =
      op ((CliffordAlgebra.realCliffordSpinToEuclideanSpecialOrthogonal n g :
          specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))) :
        unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) • t.toFrame q)
    {y : X} (p : s.P y) (q : t.P y) {g : realCliffordSpinGroupZero n}
    (hg : (CliffordAlgebra.realCliffordSpinToEuclideanSpecialOrthogonal n g :
      unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) =
        OrthonormalFrameBundle.frameDivision (s.frameAt p) (t.frameAt q)) :
    t.toFrame ⟨y, op (ι g⁻¹) • q⟩ = s.toFrame ⟨y, p⟩ := by
  rw [← TotalSpace.smul_mk, hι, map_inv,
    OrthonormalFrameLift.toFrame_mk, OrthonormalFrameLift.toFrame_mk,
    ← OrthonormalFrameBundle.op_frameDivision_smul (s.frameAt p) (t.frameAt q), smul_smul,
    ← op_mul, Subgroup.coe_inv, hg, mul_inv_cancel, op_one, one_smul]

variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] [ContinuousMul G]

/-- **Lifts inducing the same orientation are locally equivalent.** Let `G` act by transformations
of positive determinant, and let `ι : Spin(n) →* G` be a continuous homomorphism through which
`Spin(n)` moves the frames of `t` by its rotations. If two lifts `s` and `t` along `ρ` induce the
same orientation of every fibre, then near every point they have continuous local sections with the
same frames. This is the hypothesis of
`TauCeti.OrthonormalFrameLift.exists_twist_equiv_of_forall_exists_continuousOn`. -/
theorem exists_continuousOn_toFrame_eq_of_fiberOrientation_eq
    (hρ : ∀ g, 0 < (LinearEquiv.det (ρ g) : ℝ)) {s t : OrthonormalFrameLift F E n G ρ}
    (ι : realCliffordSpinGroupZero n →* G) (hιc : Continuous ι)
    (hι : ∀ g (q : TotalSpace G t.P), t.toFrame (op (ι g) • q) =
      op ((CliffordAlgebra.realCliffordSpinToEuclideanSpecialOrthogonal n g :
          specialOrthogonalGroup (EuclideanSpace ℝ (Fin n))) :
        unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) • t.toFrame q)
    {o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)}
    (h : ∀ x, s.fiberOrientation o x = t.fiberOrientation o x) (x₀ : X) :
    ∃ U : Set X, IsOpen U ∧ x₀ ∈ U ∧ ∃ (p : ∀ y, s.P y) (p' : ∀ y, t.P y),
      ContinuousOn (fun y ↦ TotalSpace.mk' G y (p y)) U ∧
      ContinuousOn (fun y ↦ TotalSpace.mk' G y (p' y)) U ∧
      ∀ y ∈ U, t.toFrame ⟨y, p' y⟩ = s.toFrame ⟨y, p y⟩ := by
  -- Local sections `p` of `s` and `q` of `t`, and the rotations `u` between their frames.
  let e := trivializationAt G s.P x₀
  let e' := trivializationAt G t.P x₀
  let p : ∀ y, s.P y := fun y ↦ e.symm y 1
  let q : ∀ y, t.P y := fun y ↦ e'.symm y 1
  let U₀ := e.baseSet ∩ e'.baseSet
  have hp : ContinuousOn (fun y ↦ TotalSpace.mk' G y (p y)) U₀ :=
    fun _ hy ↦ (e.continuousAt_totalSpaceMk_symm hy.1 1).continuousWithinAt
  have hq : ContinuousOn (fun y ↦ TotalSpace.mk' G y (q y)) U₀ :=
    fun _ hy ↦ (e'.continuousAt_totalSpaceMk_symm hy.2 1).continuousWithinAt
  let u : X → specialOrthogonalGroup (EuclideanSpace ℝ (Fin n)) := fun y ↦
    ⟨OrthonormalFrameBundle.frameDivision (s.frameAt (p y)) (t.frameAt (q y)),
      frameDivision_mem_specialOrthogonalGroup hρ (h y) (p y) (q y)⟩
  have hu : ContinuousOn u U₀ := IsInducing.subtypeVal.continuousOn_iff.2
    (OrthonormalFrameBundle.continuousOn_frameDivision (s.continuousOn_mk_frameAt hp)
      (t.continuousOn_mk_frameAt hq))
  -- A continuous local inverse `σ` of the covering `Spin(n) → SO(n)` near `u x₀`.
  have hπ :=
    (CliffordAlgebra.isCoveringMap_realCliffordSpinToEuclideanSpecialOrthogonal n).isLocalHomeomorph
  obtain ⟨g₀, hg₀⟩ :=
    CliffordAlgebra.realCliffordSpinToEuclideanSpecialOrthogonal_surjective n (u x₀)
  let σ := hπ.localInverseAt g₀
  have hux₀ : u x₀ ∈ σ.source := hg₀ ▸ hπ.apply_self_mem_localInverseAt_source
  have hx₀ : x₀ ∈ U₀ :=
    ⟨mem_baseSet_trivializationAt _ _ x₀, mem_baseSet_trivializationAt _ _ x₀⟩
  -- The corrected section `q • ι (σ (u y))⁻¹` of `t` has the frames of `p`.
  refine ⟨U₀ ∩ u ⁻¹' σ.source,
    hu.isOpen_inter_preimage (e.open_baseSet.inter e'.open_baseSet) σ.open_source, ⟨hx₀, hux₀⟩,
    p, fun y ↦ op (ι (σ (u y))⁻¹) • q y, hp.mono inter_subset_left, ?_,
    fun y hy ↦ toFrame_op_inv_smul_of_toFrame_op_smul hι (p y) (q y)
      (congrArg Subtype.val (hπ.apply_localInverseAt_of_mem hy.2))⟩
  exact (hq.mono inter_subset_left).totalSpaceMk_smul (f := id)
    (hιc.comp_continuousOn
      (σ.continuousOn.comp (hu.mono inter_subset_left) fun _ hy ↦ hy.2).inv)

end OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} {V : X → Type}
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiberBundle F V]
  [VectorBundle ℝ F V] {n : ℕ} [NeZero n] [ContinuousFiberNorm F V]

/-! ### Spin structures -/

namespace SpinStructure

/-- The cyclic group of order two, the kernel `{1, -1}` of `Spin(n) → SO(n)`. -/
local notation "C₂" => Multiplicative (ZMod 2)

/-- **Principal `ℤ/2`-bundles act transitively on the Spin structures inducing a given
orientation.** For Spin structures `s` and `t` on a vector bundle with continuous fibre norms,
some twist `s.twist L` of `s` by a principal `ℤ/2`-bundle (a double cover) `L` is equivalent to `t`
exactly when `s` and `t` induce the same orientation of every fibre. With
`TauCeti.SpinStructure.nonempty_twist_equiv_self_iff`, this says that the action of the double
covers of the base on the classes of Spin structures inducing a given orientation is free and
transitive. -/
theorem exists_twist_equiv_iff_fiberOrientation_eq (s t : SpinStructure F V n)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) :
    (∃ (L : X → Type) (_ : TopologicalSpace (TotalSpace C₂ L))
        (_ : ∀ x, TopologicalSpace (L x)) (_ : FiberBundle C₂ L)
        (_ : ∀ x, MulAction C₂ᵐᵒᵖ (L x)) (_ : PrincipalBundle C₂ L),
        Nonempty ((s.twist L).Equiv t)) ↔
      ∀ x, s.fiberOrientation o x = t.fiberOrientation o x := by
  refine ⟨fun ⟨L, _, _, _, _, _, ⟨φ⟩⟩ x ↦ ?_, fun h ↦ ?_⟩
  · rw [φ.fiberOrientation_eq det_spinToSpecialOrthogonal_pos, fiberOrientation_twist]
  have hι : (fun ε : C₂ ↦ realCliffordSpinMulSign n (1, ε)) =
      (realCliffordSpinDoubleCoverZero n).inl :=
    funext fun ε ↦ by rw [realCliffordSpinMulSign_apply, one_mul]
  refine OrthonormalFrameLift.exists_twist_equiv_of_forall_exists_continuousOn s t
    (realCliffordSpinMulSign n) (continuous_realCliffordSpinMulSign n)
    (subtype_comp_spinToSpecialOrthogonal_comp_realCliffordSpinMulSign n)
    (fun g v ↦ CliffordAlgebra.norm_toLp_specialOrthogonalGroup_realCliffordForm_apply n
      (spinToSpecialOrthogonal (realCliffordForm n 0) g) v)
    (fun v ↦ (CliffordAlgebra.continuous_specialOrthogonalGroup_realCliffordForm_apply n v).comp
      (continuous_spinToSpecialOrthogonal_pi (realCliffordForm n 0)))
    (realCliffordSpinMulSign_comp_inl n) (fun g hg ↦ ?_) ?_
    (OrthonormalFrameLift.exists_continuousOn_toFrame_eq_of_fiberOrientation_eq
      det_spinToSpecialOrthogonal_pos (MonoidHom.id _) continuous_id t.toFrame_op_smul h)
  · have hg' : g ∈ (realCliffordSpinDoubleCoverZero n).inl.range := by
      rw [(realCliffordSpinDoubleCoverZero n).range_inl_eq_ker_rightHom,
        realCliffordSpinDoubleCoverZero_rightHom]
      exact OneMemClass.coe_eq_one.1 hg
    obtain ⟨ε, rfl⟩ := hg'
    exact ⟨ε, congrFun hι ε⟩
  · rw [hι]
    exact (continuous_of_discreteTopology.isClosedEmbedding
      (realCliffordSpinDoubleCoverZero n).inl_injective).isEmbedding

end SpinStructure

/-! ### `Spinᶜ` structures -/

namespace SpinCStructure

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQ" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

/-- **Principal `U(1)`-bundles act transitively on the `Spinᶜ` structures inducing a given
orientation.** For `Spinᶜ` structures `s` and `t` on a vector bundle with continuous fibre norms,
some twist `s.twist L` of `s` by a principal `U(1)`-bundle `L` is equivalent to `t` exactly when `s`
and `t` induce the same orientation of every fibre. With
`TauCeti.SpinCStructure.nonempty_twist_equiv_self_iff`, this says that the action of principal
`U(1)`-bundles on the classes of `Spinᶜ` structures inducing a given orientation is free and
transitive. -/
theorem exists_twist_equiv_iff_fiberOrientation_eq (s t : SpinCStructure F V n)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) :
    (∃ (L : X → Type) (_ : TopologicalSpace (TotalSpace Circle L))
        (_ : ∀ x, TopologicalSpace (L x)) (_ : FiberBundle Circle L)
        (_ : ∀ x, MulAction Circleᵐᵒᵖ (L x)) (_ : PrincipalBundle Circle L),
        Nonempty ((s.twist L).Equiv t)) ↔
      ∀ x, s.fiberOrientation o x = t.fiberOrientation o x := by
  refine ⟨fun ⟨L, _, _, _, _, _, ⟨φ⟩⟩ x ↦ ?_, fun h ↦ ?_⟩
  · rw [φ.fiberOrientation_eq det_toSpecialOrthogonal_pos, fiberOrientation_twist]
  have hι : (fun w : Circle ↦ spinCGroup.mulCircle _ hQ (1, w)) = spinCGroup.ofCircle _ hQ :=
    funext fun w ↦ by rw [spinCGroup.mulCircle_apply, one_mul]
  refine OrthonormalFrameLift.exists_twist_equiv_of_forall_exists_continuousOn s t
    (spinCGroup.mulCircle _ hQ) (spinCGroup.continuous_mulCircle _ _)
    (spinCGroup.subtype_comp_toSpecialOrthogonal_comp_mulCircle _ _)
    spinCGroup.norm_toLp_toSpecialOrthogonal_apply spinCGroup.continuous_toSpecialOrthogonal_apply
    (spinCGroup.mulCircle_comp_inl _ _) (fun g hg ↦ ?_) ?_
    (OrthonormalFrameLift.exists_continuousOn_toFrame_eq_of_fiberOrientation_eq
      det_toSpecialOrthogonal_pos (spinCGroup.ofSpin _ hQ) (spinCGroup.continuous_ofSpin _ hQ)
      t.toFrame_op_ofSpin_smul h)
  · obtain ⟨w, rfl⟩ := (spinCGroup.mem_ker_toSpecialOrthogonal_iff _ hQ
      (nondegenerate_realCliffordForm n 0) g).1 (OneMemClass.coe_eq_one.1 hg)
    exact ⟨w, congrFun hι w⟩
  · rw [hι]
    exact ((spinCGroup.continuous_ofCircle _ hQ).isClosedEmbedding
      (spinCGroup.ofCircle_injective _ hQ)).isEmbedding

end SpinCStructure

end TauCeti
