/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import TauCeti.Analysis.InnerProductSpace.Euclidean.UnitaryCons
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Basic
import TauCeti.Topology.VectorBundle.Section.Basic
import TauCeti.Topology.VectorBundle.Smul

/-!
# Stabilizing orthonormal frames by a unit section

Let `E` and `E'` be real vector bundles with fibre inner products over the same base `X`, with `E'`
of rank `n + 1`, let `T` be a section of unit vectors of `E'` and let `ι x : E x → E' x` be
fibrewise linear isometries whose ranges are orthogonal to `T`. So `E' = ℝ T ⊕ ι E`, as for the
tangent bundle `T(S¹ × Y) = ℝ ∂ₛ ⊕ TY` of a product with the unit vector field `∂ₛ`, or the
restriction to a hypersurface of an ambient tangent bundle with a unit normal put first.

An orthonormal frame `φ : ℝⁿ ≃ E x` then **stabilizes** to the orthonormal frame
`ℝⁿ⁺¹ ≃ E' x`, `(r, v) ↦ r T x + ι x (φ v)`, which puts `T x` in front of the image of `φ`
(`TauCeti.OrthonormalFrameBundle.stabilize`, built from `LinearIsometry.cons`). Stabilization is
continuous for the topologies of pointwise convergence of frames when `T` and `ι` are continuous
(`TauCeti.OrthonormalFrameBundle.continuous_stabilize`), and equivariant along the
stabilization `g ↦ 1 ⊕ g` of the orthogonal group (`EuclideanSpace.unitaryConsHom`,
`TauCeti.OrthonormalFrameBundle.stabilize_smul`).

So a lift of the orthonormal frame bundle of `E` along `ρ : G →* GL(ℝⁿ)` stabilizes to a lift of
the orthonormal frame bundle of `E'`, on the same principal `G`-bundle, along any `ρ'` with
`ρ' g (r, v) = (r, ρ g v)` (`TauCeti.OrthonormalFrameLift.stabilize`). For `Spinᶜ` structures this
is followed by the extension along `Spinᶜ(n) → Spinᶜ(n + 1)`
(`TauCeti.SpinCStructure.stabilize`, in
`TauCeti.Topology.VectorBundle.SpinStructure.Stabilization`).

Stabilization commutes with pullback along a continuous map `f : Y → X`: stabilizing the pullback
`f^* s` by the pulled-back data `T ∘ f` and `ι ∘ f` gives the pullback of the stabilization of `s`,
on the same principal bundle `f *ᵖ P` (`TauCeti.OrthonormalFrameLift.stabilizePullbackEquiv`).

## Main definitions

* `TauCeti.OrthonormalFrameBundle.stabilize`: the frame `(r, v) ↦ r T + ι (φ v)` of `E'` stabilizing
  a frame `φ` of `E`.
* `TauCeti.OrthonormalFrameLift.stabilize`: the stabilization of a lift of the orthonormal frame
  bundle of `E` to one of `E'`.
* `TauCeti.OrthonormalFrameLift.Equiv.stabilize`: the stabilization of an equivalence of lifts.
* `TauCeti.OrthonormalFrameLift.stabilizePullbackEquiv`: the stabilization of a pullback is the
  pullback of the stabilization.

## Main results

* `TauCeti.OrthonormalFrameBundle.stabilize_frame_toLp_cons`: the stabilized frame sends `(r, v)`
  to `r T + ι (φ v)`.
* `TauCeti.OrthonormalFrameBundle.stabilize_smul`: stabilization is equivariant along `g ↦ 1 ⊕ g`.
* `TauCeti.OrthonormalFrameBundle.continuous_stabilize`: stabilization is continuous.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §2 (Spin structures on a hypersurface and on its normal stabilization).
-/

public section

noncomputable section

open Bundle Module MulOpposite
open scoped InnerProductSpace

universe w

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : X → Type w}
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E'] {n : ℕ}
  {T : ∀ x, E' x} {ι : ∀ x, E x →ₗᵢ[ℝ] E' x}
  (hT₁ : ∀ x, ‖T x‖ = 1) (hTι : ∀ x v, ⟪T x, ι x v⟫_ℝ = 0) (hF' : finrank ℝ F' = n + 1)

namespace OrthonormalFrameBundle

/-- **The stabilization of an orthonormal frame.** For a section `T` of unit vectors of `E'` and
fibrewise linear isometries `ι x : E x → E' x` with ranges orthogonal to `T`, an orthonormal frame
`φ : ℝⁿ ≃ E x` of `E` stabilizes to the orthonormal frame `ℝⁿ⁺¹ ≃ E' x` of `E'`,
`(r, v) ↦ r T x + ι x (φ v)` (`TauCeti.OrthonormalFrameBundle.stabilize_frame_toLp_cons`). -/
@[expose] def stabilize (p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n))) :
    OrthonormalFrameBundle ℝ F' E' (EuclideanSpace ℝ (Fin (n + 1))) :=
  haveI : FiniteDimensional ℝ F' := Module.finite_of_finrank_pos (hF' ▸ Nat.succ_pos n)
  haveI := VectorBundle.finiteDimensional ℝ F' E' p.proj
  ⟨p.proj, (((ι p.proj).comp p.frame.toLinearIsometry).cons (hT₁ p.proj)
    fun _ ↦ hTι p.proj _).toLinearIsometryEquiv
      (by rw [finrank_euclideanSpace_fin, VectorBundle.finrank_eq ℝ F' E', hF'])⟩

/-- The stabilized frame lies over the same point of the base. -/
@[simp]
theorem proj_stabilize (p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n))) :
    (stabilize hT₁ hTι hF' p).proj = p.proj :=
  (rfl)

/-- The stabilized frame is the linear isometry `LinearIsometry.cons` putting `T` in front of the
frame followed by `ι`. -/
theorem stabilize_frame_apply (p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    (stabilize hT₁ hTι hF' p).frame v =
      ((ι p.proj).comp p.frame.toLinearIsometry).cons (hT₁ p.proj) (fun _ ↦ hTι p.proj _) v :=
  (rfl)

/-- **The stabilized frame sends `(r, v)` to `r T + ι (φ v)`.** -/
@[simp]
theorem stabilize_frame_toLp_cons (p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n)))
    (r : ℝ) (v : Fin n → ℝ) :
    (stabilize hT₁ hTι hF' p).frame (WithLp.toLp 2 (Fin.cons r v)) =
      r • T p.proj + ι p.proj (p.frame (WithLp.toLp 2 v)) :=
  LinearIsometry.cons_toLp_cons _ _ _ r v

/-- The stabilized frame sends the first coordinate vector to `T`. -/
@[simp]
theorem stabilize_frame_single_zero
    (p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n))) :
    (stabilize hT₁ hTι hF' p).frame (EuclideanSpace.single 0 1) = T p.proj :=
  LinearIsometry.cons_single_zero _ _ _

/-- The stabilized frame sends the coordinate vector `eᵢ₊₁` to `ι (φ eᵢ)`. -/
@[simp]
theorem stabilize_frame_single_succ
    (p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    (stabilize hT₁ hTι hF' p).frame (EuclideanSpace.single i.succ 1) =
      ι p.proj (p.frame (EuclideanSpace.single i 1)) :=
  LinearIsometry.cons_single_succ _ _ _ i

/-- **Stabilization is equivariant along `g ↦ 1 ⊕ g`**: the stabilization of `φ ∘ g` is the
stabilization of `φ` composed with the stabilized orthogonal transformation `1 ⊕ g`
(`EuclideanSpace.unitaryConsHom`). -/
theorem stabilize_smul (g : unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))
    (p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n))) :
    stabilize hT₁ hTι hF' (op g • p) =
      op (EuclideanSpace.unitaryConsHom ℝ n g) • stabilize hT₁ hTι hF' p := by
  refine ext_totalSpaceMk fun v ↦ ?_
  rw [← Fin.cons_self_tail v]
  simp only [frame_smul_apply, unop_op, EuclideanSpace.unitaryConsHom_apply_toLp_cons,
    stabilize_frame_toLp_cons, proj_smul, WithLp.toLp_ofLp]
  -- Both frames lie over `p.proj`, by `proj_stabilize` and `proj_smul`.
  rfl

variable [TopologicalSpace (TotalSpace F E)]

/-- **Stabilization is continuous** for the topologies of pointwise convergence of frames, when
the unit section `T` and the isometries `ι` are continuous. -/
theorem continuous_stabilize (hT : Continuous fun x ↦ (⟨x, T x⟩ : TotalSpace F' E'))
    (hι : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F' E')) :
    Continuous (stabilize hT₁ hTι hF' :
      OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n)) →
        OrthonormalFrameBundle ℝ F' E' (EuclideanSpace ℝ (Fin (n + 1)))) := by
  refine continuous_iff.2 fun v ↦ ?_
  obtain ⟨w, rfl⟩ : ∃ w, v = WithLp.toLp 2 w := ⟨WithLp.ofLp v, by simp⟩
  rw [← Fin.cons_self_tail w]
  simp only [stabilize_frame_toLp_cons]
  -- The two summands `r T` and `ι (φ v)` are continuous into the total space of `E'`.
  have h₁ : Continuous fun p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n)) ↦
      TotalSpace.mk' F' p.proj (w 0 • T p.proj) :=
    -- The base point is continuous: it is read off the image of `0` under `ι`.
    (continuous_const.smul_totalSpace hT).comp
      ((FiberBundle.continuous_proj F' E').comp (hι.comp (continuous_totalSpaceMk_frame 0)))
  exact h₁.add_totalSpace ℝ (hι.comp (continuous_totalSpaceMk_frame _))

end OrthonormalFrameBundle

namespace OrthonormalFrameLift


/-- The map `⟨x, w⟩ ↦ ⟨x, r T x + ι x w⟩` of total spaces, through which the stabilized frames act
on a vector `(r, v)`. -/
private def consMap (r : ℝ) (q : TotalSpace F E) : TotalSpace F' E' :=
  ⟨q.proj, r • T q.proj + ι q.proj q.snd⟩

/-- A stabilized frame applied to `(r, v)` is `consMap r` of the frame applied to `v`. -/
private theorem totalSpaceMk_stabilize_frame
    (p : OrthonormalFrameBundle ℝ F E (EuclideanSpace ℝ (Fin n))) (r : ℝ) (v : Fin n → ℝ) :
    TotalSpace.mk' F' (OrthonormalFrameBundle.stabilize hT₁ hTι hF' p).proj
        ((OrthonormalFrameBundle.stabilize hT₁ hTι hF' p).frame (WithLp.toLp 2 (Fin.cons r v))) =
      consMap (F := F) (T := T) (ι := ι) r ⟨p.proj, p.frame (WithLp.toLp 2 v)⟩ := by
  rw [OrthonormalFrameBundle.stabilize_frame_toLp_cons]
  -- Both sides are `⟨p.proj, r • T p.proj + ι p.proj (p.frame v)⟩` once `consMap` is unfolded.
  rfl

variable [TopologicalSpace (TotalSpace F E)] {G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} {ρ' : G →* (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)}
  (hρ : ∀ g r v, ρ' g (Fin.cons r v) = Fin.cons r (ρ g v))
  (hT : Continuous fun x ↦ (⟨x, T x⟩ : TotalSpace F' E'))
  (hι : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, ι v.proj v.snd⟩ : TotalSpace F' E'))

/-- **The stabilization of a lift of the orthonormal frame bundle.** For a lift `s` of the
orthonormal frame bundle of `E` along `ρ : G →* GL(ℝⁿ)` and a homomorphism `ρ' : G →* GL(ℝⁿ⁺¹)`
fixing the first coordinate and acting as `ρ` on the others, the lift of the orthonormal frame
bundle of `E'` along `ρ'` on the same principal `G`-bundle, whose frame map is that of `s` followed
by stabilization (`TauCeti.OrthonormalFrameBundle.stabilize`). -/
@[expose] def stabilize (s : OrthonormalFrameLift F E n G ρ) :
    OrthonormalFrameLift F' E' (n + 1) G ρ' where
  P := s.P
  toFrame p := OrthonormalFrameBundle.stabilize hT₁ hTι hF' (s.toFrame p)
  continuous_toFrame :=
    (OrthonormalFrameBundle.continuous_stabilize hT₁ hTι hF' hT hι).comp s.continuous_toFrame
  proj_toFrame p := s.proj_toFrame p
  toFrame_smul x p g v := by
    rw [← Fin.cons_self_tail v, hρ, totalSpaceMk_stabilize_frame, totalSpaceMk_stabilize_frame]
    exact congrArg (consMap _) (s.toFrame_smul x p g _)

@[simp]
theorem stabilize_P (s : OrthonormalFrameLift F E n G ρ) :
    (s.stabilize hT₁ hTι hF' hρ hT hι).P = s.P :=
  (rfl)

/-- The frame of a point of the stabilized lift is the stabilization of its frame in `s`. -/
@[simp]
theorem toFrame_stabilize (s : OrthonormalFrameLift F E n G ρ) (p : TotalSpace G s.P) :
    (s.stabilize hT₁ hTι hF' hρ hT hι).toFrame p =
      OrthonormalFrameBundle.stabilize hT₁ hTι hF' (s.toFrame p) :=
  (rfl)

/-- **The stabilization of an equivalence of lifts**: the same bijections between fibres, as an
equivalence of the stabilized lifts. -/
def Equiv.stabilize {s t : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t) :
    (s.stabilize hT₁ hTι hF' hρ hT hι).Equiv (t.stabilize hT₁ hTι hF' hρ hT hι) where
  toPrincipalBundleEquiv := φ.toPrincipalBundleEquiv
  toFrame_map x p := congrArg (OrthonormalFrameBundle.stabilize hT₁ hTι hF') (φ.toFrame_map x p)

@[simp]
theorem Equiv.stabilize_toEquiv {s t : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t) (x : X) :
    (φ.stabilize hT₁ hTι hF' hρ hT hι).toEquiv x = φ.toEquiv x :=
  (rfl)

@[simp]
theorem Equiv.stabilize_refl (s : OrthonormalFrameLift F E n G ρ) :
    (Equiv.refl s).stabilize hT₁ hTι hF' hρ hT hι = Equiv.refl (s.stabilize hT₁ hTι hF' hρ hT hι) :=
  -- Both sides are the identity of the same fibre, up to unfolding `stabilize_P`.
  Equiv.ext fun x _ ↦ by rw [stabilize_toEquiv, refl_toEquiv, refl_toEquiv]; rfl

@[simp]
theorem Equiv.stabilize_symm {s t : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t) :
    φ.symm.stabilize hT₁ hTι hF' hρ hT hι = (φ.stabilize hT₁ hTι hF' hρ hT hι).symm :=
  -- Both sides agree up to unfolding `stabilize_P`.
  Equiv.ext fun x _ ↦ by simp only [stabilize_toEquiv, symm_toEquiv]; rfl

@[simp]
theorem Equiv.stabilize_trans {s t u : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t)
    (ψ : t.Equiv u) :
    (φ.trans ψ).stabilize hT₁ hTι hF' hρ hT hι =
      (φ.stabilize hT₁ hTι hF' hρ hT hι).trans (ψ.stabilize hT₁ hTι hF' hρ hT hι) :=
  -- Both sides agree up to unfolding `stabilize_P`.
  Equiv.ext fun x _ ↦ by simp only [stabilize_toEquiv, trans_toEquiv]; rfl

/-! ### Pullback -/

section Pullback

variable {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]

/-- **Stabilization commutes with pullback.** For a continuous map `f : Y → X`, the stabilization
of the pullback `f^* s` by the pulled-back unit section `T ∘ f` and isometries `ι ∘ f` is the
pullback of the stabilization of `s`. Both lifts have the principal bundle `f *ᵖ P`, and the
equivalence is the identity of its fibres. -/
def stabilizePullbackEquiv (s : OrthonormalFrameLift F E n G ρ) (f : K) :
    ((s.pullback f).stabilize (E := (f : Y → X) *ᵖ E) (E' := (f : Y → X) *ᵖ E')
        (T := fun y ↦ T (f y)) (ι := fun y ↦ ι (f y))
        (fun y ↦ hT₁ (f y)) (fun y v ↦ hTι (f y) v) hF' hρ
        (Pullback.continuous_section_comp hT (map_continuous f))
        (Pullback.continuous_fiberwise (Φ := fun x ↦ ι x) hι f)).Equiv
      ((s.stabilize hT₁ hTι hF' hρ hT hι).pullback f) where
  toPrincipalBundleEquiv := .refl G ((f : Y → X) *ᵖ s.P)
  toFrame_map y p := by
    obtain ⟨φ, hφ⟩ := s.exists_toFrame_eq_mk ⟨f y, p⟩
    -- Both sides are the frame `(r, v) ↦ r T (f y) + ι (f y) (φ v)` at `y`: the stabilization of
    -- `φ` at `f y`, read in the pullback fibre, and the stabilization at `y` of `φ` read there.
    exact ((s.stabilize hT₁ hTι hF' hρ hT hι).toFrame_pullback_mk f y p
      ((s.toFrame_stabilize hT₁ hTι hF' hρ hT hι ⟨f y, p⟩).trans
        (congrArg (OrthonormalFrameBundle.stabilize hT₁ hTι hF') hφ))).trans
      (congrArg (OrthonormalFrameBundle.stabilize (E := (f : Y → X) *ᵖ E)
        (E' := (f : Y → X) *ᵖ E') (T := fun y ↦ T (f y)) (ι := fun y ↦ ι (f y))
        (fun y ↦ hT₁ (f y)) (fun y v ↦ hTι (f y) v) hF') (s.toFrame_pullback_mk f y p hφ)).symm

/-- The equivalence `stabilizePullbackEquiv` is the identity of the fibres of `f *ᵖ P`. -/
-- Not `@[simp]`: `OrthonormalFrameLift.pullback_P` rewrites the left-hand side.
theorem stabilizePullbackEquiv_toEquiv_apply (s : OrthonormalFrameLift F E n G ρ) (f : K) (y : Y)
    (p : s.P (f y)) :
    (s.stabilizePullbackEquiv hT₁ hTι hF' hρ hT hι f).toEquiv y p = p :=
  (rfl)

end Pullback

end OrthonormalFrameLift

end TauCeti
