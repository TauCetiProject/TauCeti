/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiberCast
public import TauCeti.Topology.VectorBundle.Orientation.Cover.Character.Basic
import TauCeti.Analysis.Normed.Operator.PositiveDeterminant
import TauCeti.Topology.VectorBundle.Frame.Transport
import TauCeti.Topology.Order.Interval.Contractible

/-!
# Periodic and twisted frames along loops

Let `E` be a real vector bundle with finite-dimensional model fibre `F` over a space `B`, and let
`γ : I → B` be a loop, `γ 0 = γ 1`. A **periodic frame** of `E` along `γ` is a continuous frame
`φ t : F ≃ E (γ t)` that closes up: `φ 0` and `φ 1` agree as maps to the total space. It is a
trivialization of the pullback of `E` to the circle traced by `γ`. This file shows that `E` has a
periodic frame along `γ` exactly when transport of orientations around `γ` is trivial, that is,
when the orientation character of the loop is `1`
(`TauCeti.exists_periodic_frame_iff_orientationCharacter_eq_one`). Read on the loop `γ`, this is the
statement that a vector bundle over the circle is trivial exactly when it is orientable.

Frames exist along every path (`TauCeti.exists_continuous_frame`), but they need not close up. A
continuous frame `φ` along the loop comes back to `φ 0` up to an automorphism of the model fibre,
its **monodromy** `M = (φ 0)⁻¹ ∘ φ 1` (`TauCeti.frameMonodromy`), read through the identification
of the fibres over the equal points `γ 1` and `γ 0`. Frame transport induces orientation transport
(`TauCeti.orientationTransport_eq_map_frameTransport`), so transport of orientations around the
loop is the action of `φ 0 ∘ M ∘ (φ 0)⁻¹` on orientations of the fibre over `γ 0`
(`TauCeti.orientationTransport_loop_eq_map_frameMonodromy`), which is trivial exactly when
`det M > 0` (`TauCeti.orientationCharacter_eq_one_iff_det_frameMonodromy_pos`). A periodic frame
has trivial monodromy.

More generally, every automorphism `R` of `F` whose determinant has the sign of the orientation
character is the monodromy of some continuous frame, and no other is
(`TauCeti.exists_frameMonodromy_eq_iff`). Changing a frame `φ` to `t ↦ φ t ∘ A t` changes its
monodromy `M` to `(A 0)⁻¹ ∘ M ∘ A 1` (`TauCeti.frameMonodromy_eq_of_forall_eq_trans`). If `det R`
has the sign of `det M`, then `M⁻¹ ∘ R` has positive determinant, so it is joined to the identity
by a path `A` of endomorphisms of `F` of positive determinant
(`ContinuousLinearMap.exists_contDiff_det_pos`), and the corrected frame has monodromy `R`. For
`R` the identity these are the periodic frames, which exist exactly along the loops of orientation
character `1` (`TauCeti.exists_periodic_frame_iff_orientationCharacter_eq_one`). For `R` of
negative determinant, such as a reflection, they are the **twisted frames**, `φ 1 = φ 0 ∘ R`,
which exist exactly along the loops reversing orientations
(`TauCeti.exists_frameMonodromy_eq_iff_orientationCharacter_ne_one`). Read on the loop, the
pullback of `E` to the circle is a trivial bundle over the interval whose ends are glued either by
the identity or by a fixed reflection, according to the orientation character.

In the Viterbo isomorphism of Barraud–Damian–Humilière–Oancea, the canonical grading of the
Hamiltonian orbits of a cotangent bundle `T*Q` is read in vertical frames along the orbits, built
from frames of `TQ` along their projections: periodic frames along an orbit `γ` when `TQ` pulled
back along `π ∘ γ` is orientable, and twisted frames when it is not.

## Main definitions

* `TauCeti.frameMonodromy`: the monodromy `(φ 0)⁻¹ ∘ φ 1` of a frame along a loop.

## Main results

* `TauCeti.orientationTransport_loop_eq_map_frameMonodromy`: transport of orientations around a
  loop is the action of the monodromy of a continuous frame.
* `TauCeti.orientationCharacter_eq_one_iff_det_frameMonodromy_pos`: the orientation character of
  the loop is `1` exactly when the monodromy of a continuous frame has positive determinant.
* `TauCeti.exists_frameMonodromy_eq_iff`: a vector bundle has a frame along a loop with monodromy
  `R` exactly when the sign of `det R` is the orientation character of the loop.
* `TauCeti.exists_periodic_frame_iff_orientationCharacter_eq_one`: a vector bundle has a periodic
  frame along a loop exactly when the orientation character of the loop is `1`.
* `TauCeti.exists_frameMonodromy_eq_iff_orientationCharacter_ne_one`: for `det R < 0`, a vector
  bundle has a twisted frame along a loop, with monodromy `R`, exactly when the orientation
  character of the loop is not `1`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton, 1974, §12 (orientations and the first Stiefel–Whitney class).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.2 (the canonical grading).
-/

public section

noncomputable section

open Bundle Module
open scoped unitInterval

namespace TauCeti

variable {B : Type*} [TopologicalSpace B] {γ : C(I, B)}

section Monodromy

variable {𝕜 : Type*} [Semiring 𝕜]
  {F : Type*} [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]
  {E : B → Type*} [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)]
  (hγ : γ 0 = γ 1) (φ : ∀ t : I, F ≃L[𝕜] E (γ t))

/-- The **monodromy of a frame along a loop**: the automorphism `(φ 0)⁻¹ ∘ φ 1` of the model
fibre by which the frame `φ` along the loop `γ` comes back to itself, reading the fibre over `γ 1`
as the fibre over the equal point `γ 0`. -/
def frameMonodromy : F ≃L[𝕜] F :=
  ((φ 1).trans (fiberCast hγ.symm)).trans (φ 0).symm

/-- The monodromy applied to `v` is `(φ 0)⁻¹ (φ 1 v)`, with `φ 1 v` recast from the fibre over
`γ 1` to the fibre over `γ 0`. -/
theorem frameMonodromy_apply (v : F) :
    frameMonodromy hγ φ v = (φ 0).symm (fiberCast (R := 𝕜) hγ.symm (φ 1 v)) :=
  (rfl)

/-- The frame at the start, applied to the monodromy, is the frame at the end, as maps to the total
space. -/
@[simp]
theorem mk'_frameMonodromy (v : F) :
    TotalSpace.mk' F (γ 0) (φ 0 (frameMonodromy hγ φ v)) = TotalSpace.mk' F (γ 1) (φ 1 v) := by
  simp [frameMonodromy_apply, mk_fiberCast]

/-- The monodromy is the unique automorphism `M` of the model fibre with `φ 0 ∘ M = φ 1` as maps
to the total space. -/
theorem frameMonodromy_eq_iff {M : F ≃L[𝕜] F} :
    frameMonodromy hγ φ = M ↔
      ∀ v, TotalSpace.mk' F (γ 0) (φ 0 (M v)) = TotalSpace.mk' F (γ 1) (φ 1 v) :=
  ⟨fun h v ↦ h ▸ mk'_frameMonodromy hγ φ v,
    fun h ↦ eq_of_frame_comp_totalSpaceMk'_eq (mk'_frameMonodromy hγ φ) h⟩

/-- A frame has trivial monodromy exactly when it is periodic, that is, when it takes the same
values in the total space at the two ends of the loop. -/
theorem frameMonodromy_eq_refl_iff :
    frameMonodromy hγ φ = ContinuousLinearEquiv.refl 𝕜 F ↔
      ∀ v, TotalSpace.mk' F (γ 0) (φ 0 v) = TotalSpace.mk' F (γ 1) (φ 1 v) :=
  frameMonodromy_eq_iff hγ φ

/-- **Change of frame.** If `ψ t = φ t ∘ A t` for automorphisms `A t` of the model fibre, the
monodromy of `ψ` is the monodromy of `φ` conjugated by the change of frame,
`(A 0)⁻¹ ∘ M ∘ A 1`. -/
theorem frameMonodromy_eq_of_forall_eq_trans {ψ : ∀ t : I, F ≃L[𝕜] E (γ t)} {A : I → F ≃L[𝕜] F}
    (hA : ∀ t, ψ t = (A t).trans (φ t)) :
    frameMonodromy hγ ψ = ((A 1).trans (frameMonodromy hγ φ)).trans (A 0).symm := by
  ext v
  simp [frameMonodromy_apply, hA]

end Monodromy

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

section Orientation

variable {ι : Type*} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F) (hγ : γ 0 = γ 1)
  {φ : ∀ t : I, F ≃L[ℝ] E (γ t)}
  (hφ : Continuous fun q : I × F ↦ TotalSpace.mk' F (γ q.1) (φ q.1 q.2))
include hφ

/-- **Transport of orientations around a loop is the action of the monodromy.** For a continuous
frame `φ` along a loop `γ`, transport of orientations around the loop sends an orientation `o` of
the fibre over `γ 0` to its image under `φ 0 ∘ M ∘ (φ 0)⁻¹`, where `M` is the monodromy of `φ`. -/
theorem orientationTransport_loop_eq_map_frameMonodromy (o : Orientation ℝ (E (γ 0)) ι) :
    VectorBundleOrientationCover.orientationTransport E hι ⟨γ, rfl, hγ.symm⟩ o =
      Orientation.map ι ((φ 0).symm.trans ((frameMonodromy hγ φ).trans (φ 0))).toLinearEquiv
        o := by
  -- The loop is `γ` as a path to `γ 1`, with its endpoint recast to the equal point `γ 0`.
  rw [show (⟨γ, rfl, hγ.symm⟩ : Path (γ 0) (γ 0)) = (⟨γ, rfl, rfl⟩ : Path (γ 0) (γ 1)).cast rfl hγ
      from rfl, VectorBundleOrientationCover.orientationTransport_eq_map_fiberCast hι _ hγ.symm,
    orientationTransport_eq_map_frameTransport hι γ hφ, ← Orientation.map_trans]
  congr 2
  ext v
  simp [frameMonodromy_apply, frameTransport_apply]

/-- **The orientation character detects the sign of the monodromy.** For a continuous frame `φ`
along a loop `γ`, the orientation character of the loop is `1`, that is, transport of orientations
around it is trivial, exactly when the monodromy of `φ` has positive determinant. -/
theorem orientationCharacter_eq_one_iff_det_frameMonodromy_pos :
    VectorBundleOrientationCover.orientationCharacter F E hι (γ 0)
        (FundamentalGroup.fromPath (.mk ⟨γ, rfl, hγ.symm⟩)) = 1 ↔
      0 < ((frameMonodromy hγ φ : F ≃L[ℝ] F) : F →L[ℝ] F).det := by
  classical
  have : FiniteDimensional ℝ (E (γ 0)) := LinearEquiv.finiteDimensional (φ 0).toLinearEquiv
  have hιE : Fintype.card ι = finrank ℝ (E (γ 0)) := hι.trans (φ 0).toLinearEquiv.finrank_eq
  -- An orientation of the fibre over `γ 0`, from a basis carried by the frame.
  let o : Orientation ℝ (E (γ 0)) ι :=
    (((Module.finBasisOfFinrankEq ℝ F hι.symm).reindex (Fintype.equivFin ι).symm).map
      (φ 0).toLinearEquiv).orientation
  rw [VectorBundleOrientationCover.orientationCharacter_fromPath_eq_one_iff hι _ o,
    orientationTransport_loop_eq_map_frameMonodromy hι hγ hφ,
    Orientation.map_eq_iff_det_pos o _ hιE]
  have hlin : (((φ 0).symm.trans ((frameMonodromy hγ φ).trans (φ 0))).toLinearEquiv :
      E (γ 0) →ₗ[ℝ] E (γ 0)) = (φ 0).toLinearEquiv.toLinearMap ∘ₗ
        ((frameMonodromy hγ φ : F ≃L[ℝ] F) : F →ₗ[ℝ] F) ∘ₗ (φ 0).toLinearEquiv.symm.toLinearMap :=
    LinearMap.ext fun _ ↦ rfl
  -- `ContinuousLinearMap.det` is the determinant of the underlying linear map.
  rw [hlin, LinearMap.det_conj, ContinuousLinearMap.det]
  rfl

end Orientation

variable [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousSMul ℝ (E b)]

/-- **Frames with prescribed monodromy.** Let `E` be a real vector bundle with finite-dimensional
model fibre `F`, `γ` a loop in its base and `R` an automorphism of `F`. Then `E` has a continuous
frame along `γ` with monodromy `R` exactly when the sign of `det R` is the orientation character of
the loop: the character is `1` exactly when `det R > 0`. For `R` the identity these are the
periodic frames (`TauCeti.exists_periodic_frame_iff_orientationCharacter_eq_one`); for a reflection
`R` they are the twisted frames along the loops that reverse orientations
(`TauCeti.exists_frameMonodromy_eq_iff_orientationCharacter_ne_one`). -/
theorem exists_frameMonodromy_eq_iff {ι : Type*} [Fintype ι] (hι : Fintype.card ι = finrank ℝ F)
    (hγ : γ 0 = γ 1) (R : F ≃L[ℝ] F) :
    (∃ φ : ∀ t : I, F ≃L[ℝ] E (γ t),
        (Continuous fun q : I × F ↦ TotalSpace.mk' F (γ q.1) (φ q.1 q.2)) ∧
          frameMonodromy hγ φ = R) ↔
      (VectorBundleOrientationCover.orientationCharacter F E hι (γ 0)
          (FundamentalGroup.fromPath (.mk ⟨γ, rfl, hγ.symm⟩)) = 1 ↔
        0 < (R : F →L[ℝ] F).det) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  refine ⟨fun ⟨φ, hφ, hR⟩ ↦ hR ▸ orientationCharacter_eq_one_iff_det_frameMonodromy_pos hι hγ hφ,
    fun h ↦ ?_⟩
  -- Correct a frame along `γ` by a path of automorphisms from the identity to `M⁻¹ ∘ R`, where
  -- `M` is its monodromy; `M` and `R` have determinants of the same sign, so `M⁻¹ ∘ R` has
  -- positive determinant.
  obtain ⟨φ, hφ⟩ := exists_continuous_frame (𝕜 := ℝ) (F := F) (E := E) γ.continuous
  set M := frameMonodromy hγ φ
  have hMR : (0 < (M : F →L[ℝ] F).det) ↔ 0 < (R : F →L[ℝ] F).det :=
    (orientationCharacter_eq_one_iff_det_frameMonodromy_pos hι hγ hφ).symm.trans h
  have hM₀ : (M : F →L[ℝ] F).det ≠ 0 :=
    (LinearEquiv.isUnit_det' M.toLinearEquiv).ne_zero
  have hdet : ((M.symm : F →L[ℝ] F).comp (R : F →L[ℝ] F)).det =
      (M : F →L[ℝ] F).det⁻¹ * (R : F →L[ℝ] F).det := by
    -- `ContinuousLinearMap.det` is the determinant of the underlying linear map, and the
    -- underlying linear map of a composition is the composition of the underlying linear maps.
    rw [← ContinuousLinearEquiv.det_coe_symm]
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  have hR₀ : (R : F →L[ℝ] F).det ≠ 0 :=
    (LinearEquiv.isUnit_det' R.toLinearEquiv).ne_zero
  -- `det M` and `det R` are nonzero with the same sign, so `(det M)⁻¹ * det R` is positive.
  have hL : 0 < ((M.symm : F →L[ℝ] F).comp (R : F →L[ℝ] F)).det := by
    rw [hdet]
    rcases hM₀.lt_or_gt with hM | hM <;> rcases hR₀.lt_or_gt with hR | hR
    · exact mul_pos_of_neg_of_neg (inv_lt_zero.2 hM) hR
    · exact absurd (hMR.2 hR) hM.not_gt
    · exact absurd (hMR.1 hM) hR.not_gt
    · exact mul_pos (inv_pos.2 hM) hR
  obtain ⟨δ, hδ, hδ₀, hδ₁, hδdet⟩ := ContinuousLinearMap.exists_contDiff_det_pos _ hL
  -- Each `δ t` has positive determinant, so it is an automorphism of `F`.
  let A (t : I) : F ≃L[ℝ] F := (δ t).toContinuousLinearEquivOfDetNeZero (hδdet t).ne'
  refine ⟨fun t ↦ (A t).trans (φ t), ?_, ?_⟩
  · exact hφ.comp (continuous_fst.prodMk
      (((hδ.continuous.comp continuous_subtypeVal).comp continuous_fst).clm_apply continuous_snd))
  · rw [frameMonodromy_eq_of_forall_eq_trans hγ φ fun _ ↦ rfl]
    ext v
    simp [A, hδ₀, hδ₁, M, ContinuousLinearEquiv.symm_apply_eq]

/-- **Periodic frames exist exactly along orientation-preserving loops.** Let `E` be a real
vector bundle with finite-dimensional model fibre `F` and `γ` a loop in its base. Then `E` has a
periodic frame along `γ`, a continuous frame `φ t : F ≃ E (γ t)` whose values at the two ends agree
in the total space, exactly when the orientation character of the loop is `1`: the pullback of `E`
to the circle traced by `γ` is trivial exactly when it is orientable. -/
theorem exists_periodic_frame_iff_orientationCharacter_eq_one {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = finrank ℝ F) (hγ : γ 0 = γ 1) :
    (∃ φ : ∀ t : I, F ≃L[ℝ] E (γ t),
        (Continuous fun q : I × F ↦ TotalSpace.mk' F (γ q.1) (φ q.1 q.2)) ∧
          ∀ v, TotalSpace.mk' F (γ 0) (φ 0 v) = TotalSpace.mk' F (γ 1) (φ 1 v)) ↔
      VectorBundleOrientationCover.orientationCharacter F E hι (γ 0)
        (FundamentalGroup.fromPath (.mk ⟨γ, rfl, hγ.symm⟩)) = 1 := by
  -- A periodic frame is a frame whose monodromy is the identity, of determinant `1`.
  have h := exists_frameMonodromy_eq_iff (E := E) hι hγ (ContinuousLinearEquiv.refl ℝ F)
  simp only [frameMonodromy_eq_refl_iff] at h
  simpa [ContinuousLinearMap.det] using h

/-- **Twisted frames exist exactly along orientation-reversing loops.** Let `E` be a real vector
bundle with finite-dimensional model fibre `F`, `γ` a loop in its base and `R` an automorphism of
`F` of negative determinant, such as a reflection. Then `E` has a continuous frame along `γ` with
monodromy `R`, a frame `φ` with `φ 1 = φ 0 ∘ R` in the total space, exactly when the orientation
character of the loop is not `1`, that is, when the pullback of `E` to the circle traced by `γ` is
not orientable. -/
theorem exists_frameMonodromy_eq_iff_orientationCharacter_ne_one {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = finrank ℝ F) (hγ : γ 0 = γ 1) {R : F ≃L[ℝ] F}
    (hR : (R : F →L[ℝ] F).det < 0) :
    (∃ φ : ∀ t : I, F ≃L[ℝ] E (γ t),
        (Continuous fun q : I × F ↦ TotalSpace.mk' F (γ q.1) (φ q.1 q.2)) ∧
          frameMonodromy hγ φ = R) ↔
      VectorBundleOrientationCover.orientationCharacter F E hι (γ 0)
        (FundamentalGroup.fromPath (.mk ⟨γ, rfl, hγ.symm⟩)) ≠ 1 := by
  rw [exists_frameMonodromy_eq_iff hι hγ R, iff_false_intro hR.not_gt, iff_false]

end TauCeti
