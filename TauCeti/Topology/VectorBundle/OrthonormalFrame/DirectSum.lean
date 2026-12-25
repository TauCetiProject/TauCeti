/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.VectorBundle.FiniteDimensional
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry.Coprod
public import TauCeti.Topology.VectorBundle.OrthonormalFrame.FiberProd
import TauCeti.Topology.VectorBundle.Section.Basic

/-!
# Direct sums of lifts of orthonormal frame bundles

Let `E₁`, `E₂` and `E'` be real vector bundles with fibre inner products over the same base, `E'` of
rank `m + n`, with fibrewise linear isometries `ι₁ x : E₁ x → E' x` and `ι₂ x : E₂ x → E' x` of
orthogonal ranges, so that `E'` is the orthogonal direct sum `E₁ ⊕ E₂`. Orthonormal frames
`φ₁ : ℝᵐ ≃ E₁ x` and `φ₂ : ℝⁿ ≃ E₂ x` combine to the orthonormal frame

`(v, w) ↦ ι₁ (φ₁ v) + ι₂ (φ₂ w)`

of `E' x` (`TauCeti.OrthonormalFrameBundle.directSumFrame`). So lifts `s` and `t` of the orthonormal
frame bundles of `E₁` and `E₂`, with principal bundles `P` and `Q` of structure groups `G` and `H`,
have a **direct sum** (`TauCeti.OrthonormalFrameLift.directSum`): the lift of the orthonormal frame
bundle of `E'` on the fibre product `P ×_X Q`, whose structure group `G × H` acts on `ℝᵐ⁺ⁿ` by
blocks.

Stating the construction for a bundle `E'` with `ι₁` and `ι₂`, rather than for one model of the
direct sum, allows every fibre metric in which the two summands are orthogonal, and every splitting
of a bundle into orthogonal subbundles.

## Main definitions

* `TauCeti.OrthonormalFrameBundle.directSumFrame`: the direct sum of two orthonormal frames.
* `TauCeti.OrthonormalFrameLift.directSum`: the direct sum of two lifts.
* `TauCeti.OrthonormalFrameLift.Equiv.directSum`: the direct sum of two equivalences of lifts.
* `TauCeti.OrthonormalFrameLift.directSumPullbackEquiv`: direct sums commute with pullback.

## References

* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §1 (lifts of orthonormal frame bundles).
-/

public section

noncomputable section

open Bundle Module MulOpposite TauCeti.PrincipalBundle
open scoped InnerProductSpace

universe w

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]
  {F₁ : Type*} {E₁ : X → Type w} [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℝ (E₁ x)]
  {F₂ : Type*} {E₂ : X → Type w} [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℝ (E₂ x)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {E' : X → Type w}
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace F' E')] [FiberBundle F' E'] [VectorBundle ℝ F' E'] {m n : ℕ}
  [NeZero (m + n)] {ι₁ : ∀ x, E₁ x →ₗᵢ[ℝ] E' x} {ι₂ : ∀ x, E₂ x →ₗᵢ[ℝ] E' x}
  (hι : ∀ x v w, ⟪ι₁ x v, ι₂ x w⟫_ℝ = 0) (hF' : finrank ℝ F' = m + n)

namespace OrthonormalFrameBundle

/-- **The direct sum of two orthonormal frames.** For fibrewise linear isometries
`ι₁ x : E₁ x → E' x` and `ι₂ x : E₂ x → E' x` with orthogonal ranges into a bundle of rank `m + n`,
orthonormal frames `φ₁ : ℝᵐ ≃ E₁ x` and `φ₂ : ℝⁿ ≃ E₂ x` give the orthonormal frame
`(v, w) ↦ ι₁ (φ₁ v) + ι₂ (φ₂ w)` of `E' x`
(`TauCeti.OrthonormalFrameBundle.directSumFrame_toLp_append`). -/
def directSumFrame {x : X} (φ₁ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] E₁ x)
    (φ₂ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E₂ x) : EuclideanSpace ℝ (Fin (m + n)) ≃ₗᵢ[ℝ] E' x :=
  haveI : FiniteDimensional ℝ F' :=
    Module.finite_of_finrank_pos (hF' ▸ Nat.pos_of_ne_zero (NeZero.ne _))
  haveI := VectorBundle.finiteDimensional ℝ F' E' x
  (((ι₁ x).comp φ₁.toLinearIsometry).append ((ι₂ x).comp φ₂.toLinearIsometry)
    fun _ _ ↦ hι x _ _).toLinearIsometryEquiv
      (by rw [finrank_euclideanSpace_fin, VectorBundle.finrank_eq ℝ F' E', hF'])

/-- The direct sum of two frames sends `v` to the sum of the images of its two blocks of
coordinates. -/
theorem directSumFrame_apply {x : X} (φ₁ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] E₁ x)
    (φ₂ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E₂ x) (v : EuclideanSpace ℝ (Fin (m + n))) :
    directSumFrame hι hF' φ₁ φ₂ v =
      ι₁ x (φ₁ (EuclideanSpace.finAddEquivProd v).1) +
        ι₂ x (φ₂ (EuclideanSpace.finAddEquivProd v).2) :=
  LinearIsometry.append_apply _ _ _ v

/-- **The direct sum of two frames sends `(v, w)` to `ι₁ (φ₁ v) + ι₂ (φ₂ w)`.** -/
@[simp]
theorem directSumFrame_toLp_append {x : X} (φ₁ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] E₁ x)
    (φ₂ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E₂ x) (v : Fin m → ℝ) (w : Fin n → ℝ) :
    directSumFrame hι hF' φ₁ φ₂ (WithLp.toLp 2 (Fin.append v w)) =
      ι₁ x (φ₁ (WithLp.toLp 2 v)) + ι₂ x (φ₂ (WithLp.toLp 2 w)) :=
  LinearIsometry.append_toLp_append _ _ _ v w

/-- The direct sum of two frames sends the first coordinate vectors to the frame of `E₁`. -/
@[simp]
theorem directSumFrame_single_castAdd {x : X} (φ₁ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] E₁ x)
    (φ₂ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E₂ x) (i : Fin m) :
    directSumFrame hι hF' φ₁ φ₂ (EuclideanSpace.single (Fin.castAdd n i) 1) =
      ι₁ x (φ₁ (EuclideanSpace.single i 1)) :=
  LinearIsometry.append_single_castAdd _ _ _ i

/-- The direct sum of two frames sends the last coordinate vectors to the frame of `E₂`. -/
@[simp]
theorem directSumFrame_single_natAdd {x : X} (φ₁ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] E₁ x)
    (φ₂ : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] E₂ x) (i : Fin n) :
    directSumFrame hι hF' φ₁ φ₂ (EuclideanSpace.single (Fin.natAdd m i) 1) =
      ι₂ x (φ₂ (EuclideanSpace.single i 1)) :=
  LinearIsometry.append_single_natAdd _ _ _ i

end OrthonormalFrameBundle

namespace OrthonormalFrameLift

variable [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {ρ₁ : G →* (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ)} {ρ₂ : H →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}
  {ρ' : G × H →* (Fin (m + n) → ℝ) ≃ₗ[ℝ] (Fin (m + n) → ℝ)}
  (hρ : ∀ g v w, ρ' g (Fin.append v w) = Fin.append (ρ₁ g.1 v) (ρ₂ g.2 w))
  (hι₁ : Continuous fun v : TotalSpace F₁ E₁ ↦ (⟨v.proj, ι₁ v.proj v.snd⟩ : TotalSpace F' E'))
  (hι₂ : Continuous fun v : TotalSpace F₂ E₂ ↦ (⟨v.proj, ι₂ v.proj v.snd⟩ : TotalSpace F' E'))

omit [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [NeZero (m + n)] in
/-- The frames of a lift applied to a fixed vector and then included by a continuous fibrewise
isometry form a continuous family. -/
private theorem continuous_totalSpaceMk_comp_frameAt (hι₁ : Continuous fun v : TotalSpace F₁ E₁ ↦
      (⟨v.proj, ι₁ v.proj v.snd⟩ : TotalSpace F' E'))
    (s : OrthonormalFrameLift F₁ E₁ m G ρ₁) (v : Fin m → ℝ) :
    Continuous fun p : TotalSpace G s.P ↦
      (⟨p.proj, ι₁ p.proj (s.frameAt p.snd (WithLp.toLp 2 v))⟩ : TotalSpace F' E') :=
  (hι₁.comp ((OrthonormalFrameBundle.continuous_totalSpaceMk_frame _).comp
    s.continuous_toFrame)).congr fun p ↦ by
      rw [Function.comp_apply, Function.comp_apply, s.toFrame_mk p.snd]

/-- **The direct sum of two lifts of orthonormal frame bundles.** Let `ι₁ x : E₁ x → E' x` and
`ι₂ x : E₂ x → E' x` be continuous fibrewise linear isometries with orthogonal ranges into a bundle
of rank `m + n`, and let `ρ'` be the homomorphism `G × H →* GL(ℝᵐ⁺ⁿ)` acting on `(v, w)` by
`(ρ₁ g v, ρ₂ h w)`. For lifts `s` along `ρ₁` and `t` along `ρ₂` of the orthonormal frame bundles of
`E₁` and `E₂`, with principal bundles `P` and `Q`, this is the lift along `ρ'` of the orthonormal
frame bundle of `E'` with principal bundle `P ×_X Q`, the frame of `(p, q)` being the direct sum
`(v, w) ↦ ι₁ (φ₁ v) + ι₂ (φ₂ w)` of the frames `φ₁` of `p` and `φ₂` of `q`. -/
@[expose] def directSum (s : OrthonormalFrameLift F₁ E₁ m G ρ₁)
    (t : OrthonormalFrameLift F₂ E₂ n H ρ₂) : OrthonormalFrameLift F' E' (m + n) (G × H) ρ' where
  P := FiberProd s.P t.P
  toFrame z := ⟨z.proj, OrthonormalFrameBundle.directSumFrame hι hF' (s.frameAt z.snd.fst)
    (t.frameAt z.snd.snd)⟩
  continuous_toFrame := by
    refine OrthonormalFrameBundle.continuous_iff.2 fun v ↦ ?_
    obtain ⟨v, rfl⟩ := WithLp.toLp_surjective 2 v
    rw [← Fin.append_castAdd_natAdd (f := v)]
    simp only [OrthonormalFrameBundle.directSumFrame_toLp_append]
    exact ((continuous_totalSpaceMk_comp_frameAt hι₁ s _).comp
      FiberProd.continuous_totalSpaceMk_fst).add_totalSpace ℝ
        ((continuous_totalSpaceMk_comp_frameAt hι₂ t _).comp
          FiberProd.continuous_totalSpaceMk_snd)
  proj_toFrame _ := rfl
  toFrame_smul x z g v := by
    rw [← Fin.append_castAdd_natAdd (f := v)]
    refine congrArg (TotalSpace.mk' F' x) ?_
    rw [hρ, OrthonormalFrameBundle.directSumFrame_toLp_append,
      OrthonormalFrameBundle.directSumFrame_toLp_append, FiberProd.fst_smul, FiberProd.snd_smul,
      unop_op, frameAt_smul, frameAt_smul]

/-- The principal bundle of a direct sum of lifts is the fibre product of their principal
bundles. -/
@[simp]
theorem directSum_P (s : OrthonormalFrameLift F₁ E₁ m G ρ₁)
    (t : OrthonormalFrameLift F₂ E₂ n H ρ₂) :
    (s.directSum hι hF' hρ hι₁ hι₂ t).P = FiberProd s.P t.P :=
  (rfl)

/-- **The frame of `(p, q)`** in a direct sum of lifts is the direct sum of the frames of `p` and
`q`. -/
@[simp]
theorem frameAt_directSum (s : OrthonormalFrameLift F₁ E₁ m G ρ₁)
    (t : OrthonormalFrameLift F₂ E₂ n H ρ₂) {x : X} (z : FiberProd s.P t.P x) :
    (s.directSum hι hF' hρ hι₁ hι₂ t).frameAt z =
      OrthonormalFrameBundle.directSumFrame hι hF' (s.frameAt z.fst) (t.frameAt z.snd) :=
  OrthonormalFrameBundle.mk_eq_mk_iff.1
    ((s.directSum hι hF' hρ hι₁ hι₂ t).toFrame_mk z).symm

/-- **The direct sum of two equivalences of lifts**, `(p, q) ↦ (φ p, ψ q)`. -/
def Equiv.directSum {s s' : OrthonormalFrameLift F₁ E₁ m G ρ₁}
    {t t' : OrthonormalFrameLift F₂ E₂ n H ρ₂} (φ : s.Equiv s') (ψ : t.Equiv t') :
    (s.directSum hι hF' hρ hι₁ hι₂ t).Equiv (s'.directSum hι hF' hρ hι₁ hι₂ t') where
  toPrincipalBundleEquiv := φ.toPrincipalBundleEquiv.fiberProd ψ.toPrincipalBundleEquiv
  toFrame_map _ z := OrthonormalFrameBundle.mk_eq_mk_iff.2
    (congrArg₂ (OrthonormalFrameBundle.directSumFrame hι hF') (φ.frameAt_toEquiv z.fst)
      (ψ.frameAt_toEquiv z.snd))

@[simp]
theorem Equiv.directSum_toEquiv_mk {s s' : OrthonormalFrameLift F₁ E₁ m G ρ₁}
    {t t' : OrthonormalFrameLift F₂ E₂ n H ρ₂} (φ : s.Equiv s') (ψ : t.Equiv t') (x : X)
    (p : s.P x) (q : t.P x) :
    (φ.directSum hι hF' hρ hι₁ hι₂ ψ).toEquiv x (FiberProd.mk p q) =
      FiberProd.mk (φ.toEquiv x p) (ψ.toEquiv x q) :=
  (rfl)

/-- The direct sum of identity equivalences is the identity. -/
@[simp]
theorem Equiv.directSum_refl (s : OrthonormalFrameLift F₁ E₁ m G ρ₁)
    (t : OrthonormalFrameLift F₂ E₂ n H ρ₂) :
    (refl s).directSum hι hF' hρ hι₁ hι₂ (refl t) = refl (s.directSum hι hF' hρ hι₁ hι₂ t) :=
  -- Both sides agree up to unfolding `directSum_P`.
  Equiv.ext fun x z ↦ by
    refine (Equiv.directSum_toEquiv_mk hι hF' hρ hι₁ hι₂ _ _ x z.fst z.snd).trans ?_
    simp only [refl_toEquiv]
    rfl

/-- The inverse of a direct sum of equivalences is the direct sum of the inverses. -/
@[simp]
theorem Equiv.directSum_symm {s s' : OrthonormalFrameLift F₁ E₁ m G ρ₁}
    {t t' : OrthonormalFrameLift F₂ E₂ n H ρ₂} (φ : s.Equiv s') (ψ : t.Equiv t') :
    φ.symm.directSum hι hF' hρ hι₁ hι₂ ψ.symm = (φ.directSum hι hF' hρ hι₁ hι₂ ψ).symm :=
  Equiv.ext fun x z ↦ by
    refine (Equiv.directSum_toEquiv_mk hι hF' hρ hι₁ hι₂ _ _ x z.fst z.snd).trans ?_
    simp only [symm_toEquiv]
    refine (_root_.Equiv.eq_symm_apply _).2 ((Equiv.directSum_toEquiv_mk ..).trans ?_)
    rw [_root_.Equiv.apply_symm_apply, _root_.Equiv.apply_symm_apply]
    exact FiberProd.mk_fst_snd (P := s'.P) (Q := t'.P) z

/-- A direct sum of composites of equivalences is the composite of the direct sums. -/
@[simp]
theorem Equiv.directSum_trans {s s' s'' : OrthonormalFrameLift F₁ E₁ m G ρ₁}
    {t t' t'' : OrthonormalFrameLift F₂ E₂ n H ρ₂} (φ : s.Equiv s') (φ' : s'.Equiv s'')
    (ψ : t.Equiv t') (ψ' : t'.Equiv t'') :
    (φ.trans φ').directSum hι hF' hρ hι₁ hι₂ (ψ.trans ψ') =
      (φ.directSum hι hF' hρ hι₁ hι₂ ψ).trans (φ'.directSum hι hF' hρ hι₁ hι₂ ψ') :=
  -- Both sides agree up to unfolding `directSum_P`.
  Equiv.ext fun x z ↦ by
    refine (Equiv.directSum_toEquiv_mk hι hF' hρ hι₁ hι₂ _ _ x z.fst z.snd).trans ?_
    simp only [trans_toEquiv]
    rfl

/-! ### Pullback -/

section Pullback

variable {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]

/-- **Direct sums of lifts commute with pullback.** For a continuous map `f : Y → X`, the direct sum
of `f^* s` and `f^* t` along the pulled-back isometries `ι₁ ∘ f` and `ι₂ ∘ f` is equivalent to the
pullback of the direct sum of `s` and `t`, by `(p, q) ↦ (p, q)`. -/
def directSumPullbackEquiv (s : OrthonormalFrameLift F₁ E₁ m G ρ₁)
    (t : OrthonormalFrameLift F₂ E₂ n H ρ₂) (f : K) :
    ((s.pullback f).directSum (E₁ := (f : Y → X) *ᵖ E₁) (E₂ := (f : Y → X) *ᵖ E₂)
        (E' := (f : Y → X) *ᵖ E') (ι₁ := fun y ↦ ι₁ (f y)) (ι₂ := fun y ↦ ι₂ (f y))
        (fun y ↦ hι (f y)) hF' hρ
        (Pullback.continuous_fiberwise (Φ := fun x ↦ ι₁ x) hι₁ f)
        (Pullback.continuous_fiberwise (Φ := fun x ↦ ι₂ x) hι₂ f) (t.pullback f)).Equiv
      ((s.directSum hι hF' hρ hι₁ hι₂ t).pullback f) where
  toPrincipalBundleEquiv := (s.fiberProdPullbackEquiv (H := H) (Q := t.P) f).toPrincipalBundleEquiv
  toFrame_map y z := by
    obtain ⟨p, q, rfl⟩ : ∃ (p : s.P (f y)) (q : t.P (f y)), z = FiberProd.mk p q :=
      ⟨_, _, (FiberProd.mk_fst_snd (P := s.P) (Q := t.P) z).symm⟩
    refine (congrArg (fun r ↦ ((s.directSum hι hF' hρ hι₁ hι₂ t).pullback f).toFrame ⟨y, r⟩)
      (s.fiberProdPullbackEquiv_toEquiv_mk f y p q)).trans
        (((s.directSum hι hF' hρ hι₁ hι₂ t).toFrame_pullback_mk f y _
          ((s.directSum hι hF' hρ hι₁ hι₂ t).toFrame_mk _)).trans
            (OrthonormalFrameBundle.mk_eq_mk_iff.2 ?_))
    -- The frames of `f^* s` and `f^* t` over `y` are those of `s` and `t` over `f y`.
    exact (frameAt_directSum hι hF' hρ hι₁ hι₂ s t (FiberProd.mk p q)).trans
      (congrArg₂ (OrthonormalFrameBundle.directSumFrame (E₁ := (f : Y → X) *ᵖ E₁)
        (E₂ := (f : Y → X) *ᵖ E₂) (E' := (f : Y → X) *ᵖ E') (ι₁ := fun y ↦ ι₁ (f y))
        (ι₂ := fun y ↦ ι₂ (f y)) (fun y ↦ hι (f y)) hF') (s.frameAt_pullback f p)
        (t.frameAt_pullback f q)).symm

/-- The equivalence `directSumPullbackEquiv` sends `(p, q)` to `(p, q)`. -/
-- Not `@[simp]`: `OrthonormalFrameLift.pullback_P` rewrites the left-hand side.
theorem directSumPullbackEquiv_toEquiv_mk (s : OrthonormalFrameLift F₁ E₁ m G ρ₁)
    (t : OrthonormalFrameLift F₂ E₂ n H ρ₂) (f : K) (y : Y) (p : s.P (f y)) (q : t.P (f y)) :
    (s.directSumPullbackEquiv hι hF' hρ hι₁ hι₂ t f).toEquiv y
        (FiberProd.mk (P := (f : Y → X) *ᵖ s.P) (Q := (f : Y → X) *ᵖ t.P) p q) =
      FiberProd.mk (P := s.P) (Q := t.P) p q :=
  s.fiberProdPullbackEquiv_toEquiv_mk f y p q

end Pullback

end OrthonormalFrameLift

end TauCeti
