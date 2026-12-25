/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Submodule
public import TauCeti.RingTheory.MilnorSquare.Idempotent
public import TauCeti.Topology.VectorBundle.IdempotentRange
public import TauCeti.Topology.VectorBundle.Pushout.Basic
public import TauCeti.Topology.Algebra.Module.Matrix
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Existence of clutched bundles over a pushout

Let `i : S ⟶ X` and `j : S ⟶ Y` be maps of compact Hausdorff spaces, and let `u ∈ GLₙ(C(S, 𝕜))`.
When restriction of functions to `S` is surjective on one of the two legs, for instance when `i` is
injective and `𝕜` is `ℝ` or `ℂ` (`CompHaus.surjective_comp_of_injective`), this file
constructs a vector bundle over `pushout i j` clutched along `u`
(`CompHaus.exists_clutchingFrames`). In particular the bundle glued from `X × 𝕜ⁿ` and `Y × 𝕜ⁿ` along
`S` is locally trivial, also at the image of `S`.

The bundle is the image bundle of an explicit projection. Changes of basis `P` over `X` and `Q` over
`Y` with transition `diag(u, v)` over `S` give the projections `P diag(1, 0) P⁻¹` and
`Q diag(1, 0) Q⁻¹`, which agree over `S`. They are the two components of the Milnor idempotent
`RingHom.milnorIdempotent` over the fibre product of the rings of functions, and hence glue to a
continuous family of projections over the pushout, `CompHaus.clutchingProjection`. Its image is a
bundle by `TauCeti.rangeFiberBundle`, and the first `n` columns of `P` and of `Q` frame it along the
two legs with transition `u`. The complementary block `v` only enters through the existence of `P`
and `Q`; for `v = u⁻¹` they exist by `RingHom.exists_unitsMap_eq_mul_fromBlocksGL_inv`.

## Main definitions

* `CompHaus.clutchingProjection`: the continuous family of projections over the pushout.
* `CompHaus.clutchingProjectionFrames`: the clutching frames of its image, with transition `u`.
* `CompHaus.clutchingProjectionFiberBundle`: the image as a fibre bundle.

## Main results

* `CompHaus.clutchingProjectionVectorBundle`: the image is a vector bundle with fibre `n → 𝕜`.
* `CompHaus.exists_clutchingFrames`: every `u` is the clutching function of a vector bundle.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §2.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter I, Patching Theorem 2.7 and
  Clutching Construction 4.7.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.4.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Matrix TauCeti

namespace CompHaus

universe w v₁ v₂

variable {X Y S : CompHaus.{v₁}} {i : S ⟶ X} {j : S ⟶ Y}
  {𝕜 : Type v₂} [NontriviallyNormedField 𝕜] {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
  [DecidableEq m] {P : GL (n ⊕ m) C(X, 𝕜)} {Q : GL (n ⊕ m) C(Y, 𝕜)} {u : GL n C(S, 𝕜)}
  {v : GL m C(S, 𝕜)}
  (h : Units.map (restrictRingHom 𝕜 i).mapMatrix.toMonoidHom P =
    Units.map (restrictRingHom 𝕜 j).mapMatrix.toMonoidHom Q * fromBlocksGL (u, v))

/-- **The clutching projection.** The family over `pushout i j` of the projections of `𝕜ⁿ⁺ᵐ` given
by the values of the Milnor idempotent of the changes of basis `P` and `Q`. It is
`P(x) diag(1, 0) P(x)⁻¹` along `X` and `Q(y) diag(1, 0) Q(y)⁻¹` along `Y`. -/
def clutchingProjection (z : ↥(pushout i j)) : (n ⊕ m → 𝕜) →L[𝕜] (n ⊕ m → 𝕜) :=
  mulVecCLM <| ((RingHom.milnorIdempotent _ _ h).map
    (continuousMapPushoutRingEquiv i j 𝕜).symm).map (FunLike.evalRingHom C(↥(pushout i j), 𝕜) z)

/-- The clutching projection is a continuous family of operators. -/
theorem continuous_clutchingProjection : Continuous (clutchingProjection h) :=
  continuous_mulVecCLM.comp <| continuous_matrix fun k l ↦ by
    simpa only [map_apply, FunLike.evalRingHom_apply] using ContinuousMap.continuous _

/-- The clutching projection is idempotent at every point. -/
theorem isIdempotentElem_clutchingProjection (z : ↥(pushout i j)) :
    IsIdempotentElem (clutchingProjection h z) := by
  rw [IsIdempotentElem, clutchingProjection, ContinuousLinearMap.mul_def, ← mulVecCLM_mul,
    ← Matrix.map_mul, ← Matrix.map_mul, (RingHom.isIdempotentElem_milnorIdempotent h).eq]

/-- A matrix over the fibre product, read as a matrix of functions on the pushout and evaluated at
the image of `x ∈ X`, is its first component evaluated at `x`. -/
private theorem map_continuousMapPushoutRingEquiv_symm_map_eval_inl {k l : Type*}
    (M : Matrix k l ((restrictRingHom 𝕜 i).pullback (restrictRingHom 𝕜 j))) (x : X) :
    (M.map (continuousMapPushoutRingEquiv i j 𝕜).symm).map
        (FunLike.evalRingHom C(↥(pushout i j), 𝕜) (pushout.inl i j x)) =
      (M.map ((restrictRingHom 𝕜 i).pullbackFst (restrictRingHom 𝕜 j))).map
        (FunLike.evalRingHom C(X, 𝕜) x) := by
  ext
  simp [RingHom.pullbackFst]

/-- A matrix over the fibre product, read as a matrix of functions on the pushout and evaluated at
the image of `y ∈ Y`, is its second component evaluated at `y`. -/
private theorem map_continuousMapPushoutRingEquiv_symm_map_eval_inr {k l : Type*}
    (M : Matrix k l ((restrictRingHom 𝕜 i).pullback (restrictRingHom 𝕜 j))) (y : Y) :
    (M.map (continuousMapPushoutRingEquiv i j 𝕜).symm).map
        (FunLike.evalRingHom C(↥(pushout i j), 𝕜) (pushout.inr i j y)) =
      (M.map ((restrictRingHom 𝕜 i).pullbackSnd (restrictRingHom 𝕜 j))).map
        (FunLike.evalRingHom C(Y, 𝕜) y) := by
  ext
  simp [RingHom.pullbackSnd]

/-- Along `X`, the clutching projection is the conjugate `P(x) diag(1, 0) P(x)⁻¹`. -/
@[simp]
theorem clutchingProjection_inl (x : X) :
    clutchingProjection h (pushout.inl i j x) =
      mulVecCLM (P.val.map (FunLike.evalRingHom C(X, 𝕜) x) * fromBlocks 1 0 0 0 *
        P⁻¹.val.map (FunLike.evalRingHom C(X, 𝕜) x)) := by
  rw [clutchingProjection, map_continuousMapPushoutRingEquiv_symm_map_eval_inl,
    RingHom.milnorIdempotent_map_fst, Matrix.map_mul, Matrix.map_mul, fromBlocks_map]
  simp

/-- Along `Y`, the clutching projection is the conjugate `Q(y) diag(1, 0) Q(y)⁻¹`. -/
@[simp]
theorem clutchingProjection_inr (y : Y) :
    clutchingProjection h (pushout.inr i j y) =
      mulVecCLM (Q.val.map (FunLike.evalRingHom C(Y, 𝕜) y) * fromBlocks 1 0 0 0 *
        Q⁻¹.val.map (FunLike.evalRingHom C(Y, 𝕜) y)) := by
  rw [clutchingProjection, map_continuousMapPushoutRingEquiv_symm_map_eval_inr,
    RingHom.milnorIdempotent_map_snd, Matrix.map_mul, Matrix.map_mul, fromBlocks_map]
  simp

/-- An isomorphism of `𝕜ⁿ` onto the image of an operator that is a conjugate of `diag(1, 0)`. -/
private def frameOfConj {Z : Type*} [TopologicalSpace Z] (A : GL (n ⊕ m) C(Z, 𝕜)) (z : Z)
    {p : (n ⊕ m → 𝕜) →L[𝕜] (n ⊕ m → 𝕜)}
    (hp : p = mulVecCLM (A.val.map (FunLike.evalRingHom C(Z, 𝕜) z) * fromBlocks 1 0 0 0 *
      A⁻¹.val.map (FunLike.evalRingHom C(Z, 𝕜) z))) : (n → 𝕜) ≃L[𝕜] p.range :=
  (rangeConjEquiv (ContinuousMap.evalGL A z)).trans <| .ofEq _ _ <| by
    have hA : (ContinuousMap.evalGL A z).val =
        A.val.map (FunLike.evalRingHom C(Z, 𝕜) z) := by ext; simp
    have hA' : (ContinuousMap.evalGL A z)⁻¹.val =
        A⁻¹.val.map (FunLike.evalRingHom C(Z, 𝕜) z) := by ext; simp
    rw [hp, hA, hA']

private theorem coe_frameOfConj {Z : Type*} [TopologicalSpace Z] (A : GL (n ⊕ m) C(Z, 𝕜)) (z : Z)
    {p : (n ⊕ m → 𝕜) →L[𝕜] (n ⊕ m → 𝕜)}
    (hp : p = mulVecCLM (A.val.map (FunLike.evalRingHom C(Z, 𝕜) z) * fromBlocks 1 0 0 0 *
      A⁻¹.val.map (FunLike.evalRingHom C(Z, 𝕜) z))) (w : n → 𝕜) :
    (frameOfConj A z hp w : n ⊕ m → 𝕜) =
      A.val.map (FunLike.evalRingHom C(Z, 𝕜) z) *ᵥ Sum.elim w 0 :=
  -- `ContinuousLinearEquiv.ofEq` does not change the underlying vector.
  (coe_rangeConjEquiv_apply _ w).trans (congrArg (· *ᵥ _) (by ext; simp))

omit [DecidableEq n] [DecidableEq m] in
private theorem continuous_map_mulVec_elim {Z : Type*} [TopologicalSpace Z]
    (A : Matrix (n ⊕ m) (n ⊕ m) C(Z, 𝕜)) :
    Continuous fun q : Z × (n → 𝕜) ↦ A.map (FunLike.evalRingHom C(Z, 𝕜) q.1) *ᵥ Sum.elim q.2 0 :=
  (continuous_matrix fun k l ↦ by
    simp only [map_apply, FunLike.evalRingHom_apply]
    fun_prop).matrix_mulVec
    (continuous_pi (Sum.rec (fun k ↦ (continuous_apply k).comp continuous_snd)
      fun _ ↦ continuous_const))

/-- **The clutching frames of the image of the clutching projection.** The first `n` columns of `P`
and of `Q` are frames of the images of `CompHaus.clutchingProjection` along the two legs, with
transition `u` over `S`. -/
def clutchingProjectionFrames :
    ClutchingFrames i j u fun z ↦ (clutchingProjection h z).range where
  inl x := frameOfConj P x (clutchingProjection_inl h x)
  inr y := frameOfConj Q y (clutchingProjection_inr h y)
  continuous_inl := (isEmbedding_totalSpace_range (n → 𝕜) _).continuous_iff.2 <|
    ((ConcreteCategory.hom (pushout.inl i j)).continuous.comp continuous_fst).prodMk
      ((continuous_map_mulVec_elim P.val).congr fun q ↦ (coe_frameOfConj P q.1 _ q.2).symm)
  continuous_inr := (isEmbedding_totalSpace_range (n → 𝕜) _).continuous_iff.2 <|
    ((ConcreteCategory.hom (pushout.inr i j)).continuous.comp continuous_fst).prodMk
      ((continuous_map_mulVec_elim Q.val).congr fun q ↦ (coe_frameOfConj Q q.1 _ q.2).symm)
  mk_inl_eq_mk_inr s w := by
    refine (isEmbedding_totalSpace_range (n → 𝕜) (clutchingProjection h)).injective
      (Prod.ext congr($(pushout.condition (f := i) (g := j)) s) ?_)
    -- The transition of `P` and `Q` at the point `s`.
    have hs : P.val.map (FunLike.evalRingHom C(X, 𝕜) (i s)) =
        Q.val.map (FunLike.evalRingHom C(Y, 𝕜) (j s)) *
          fromBlocks (u.val.map (FunLike.evalRingHom C(S, 𝕜) s)) 0 0
            (v.val.map (FunLike.evalRingHom C(S, 𝕜) s)) := by
      have := congrArg (fun A ↦ A.val.map (FunLike.evalRingHom C(S, 𝕜) s)) h
      simp only [Units.val_mul, coe_fromBlocksGL, Matrix.map_mul, fromBlocks_map] at this
      convert this using 2 <;> ext <;> simp
    simp [coe_frameOfConj, hs, ← mulVec_mulVec, fromBlocks_mulVec]

/-- Along `X`, the frame of the image of the clutching projection sends `w` to `P(x) (w, 0)`. -/
@[simp]
theorem coe_clutchingProjectionFrames_inl_apply (x : X) (w : n → 𝕜) :
    ((clutchingProjectionFrames h).inl x w : n ⊕ m → 𝕜) =
      P.val.map (FunLike.evalRingHom C(X, 𝕜) x) *ᵥ Sum.elim w 0 :=
  coe_frameOfConj P x (clutchingProjection_inl h x) w

/-- Along `Y`, the frame of the image of the clutching projection sends `w` to `Q(y) (w, 0)`. -/
@[simp]
theorem coe_clutchingProjectionFrames_inr_apply (y : Y) (w : n → 𝕜) :
    ((clutchingProjectionFrames h).inr y w : n ⊕ m → 𝕜) =
      Q.val.map (FunLike.evalRingHom C(Y, 𝕜) y) *ᵥ Sum.elim w 0 :=
  coe_frameOfConj Q y (clutchingProjection_inr h y) w

/-- The images of the clutching projection have constant rank `n`. -/
theorem nonempty_continuousLinearEquiv_range_clutchingProjection (z : ↥(pushout i j)) :
    Nonempty ((n → 𝕜) ≃L[𝕜] (clutchingProjection h z).range) := by
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := pushout_jointly_surjective i j z
  exacts [⟨(clutchingProjectionFrames h).inl x⟩, ⟨(clutchingProjectionFrames h).inr y⟩]

variable [CompleteSpace 𝕜]

/-- The images of the clutching projection form a fibre bundle over the pushout with model fibre
`n → 𝕜`. Use this definition as a local instance. -/
@[instance_reducible]
def clutchingProjectionFiberBundle :
    FiberBundle (n → 𝕜) fun z ↦ (clutchingProjection h z).range :=
  rangeFiberBundle (continuous_clutchingProjection h) (isIdempotentElem_clutchingProjection h)
    (nonempty_continuousLinearEquiv_range_clutchingProjection h)

/-- The images of the clutching projection form a vector bundle over the pushout. -/
theorem clutchingProjectionVectorBundle :
    letI := clutchingProjectionFiberBundle h
    VectorBundle 𝕜 (n → 𝕜) fun z ↦ (clutchingProjection h z).range :=
  rangeVectorBundle (continuous_clutchingProjection h) (isIdempotentElem_clutchingProjection h)
    (nonempty_continuousLinearEquiv_range_clutchingProjection h)

/-- **Existence of clutched bundles.** If restriction of functions to `S` is surjective on one of
the two legs, every `u ∈ GLₖ(C(S, 𝕜))` is the clutching function of a vector bundle over the
pushout. The bundle is unique up to isomorphism by
`CompHaus.ClutchingFrames.exists_continuousLinearEquiv`. -/
theorem exists_clutchingFrames
    (h : Function.Surjective (restrictRingHom 𝕜 i) ∨ Function.Surjective (restrictRingHom 𝕜 j))
    {k : Type w} [Fintype k] [DecidableEq k] (u : GL k C(S, 𝕜)) :
    ∃ (E : ↥(pushout i j) → Type (max w v₂)) (_ : ∀ z, NormedAddCommGroup (E z))
      (_ : ∀ z, NormedSpace 𝕜 (E z)) (_ : TopologicalSpace (TotalSpace (k → 𝕜) E))
      (_ : FiberBundle (k → 𝕜) E) (_ : VectorBundle 𝕜 (k → 𝕜) E),
      Nonempty (ClutchingFrames i j u E) := by
  obtain ⟨P, Q, h⟩ := RingHom.exists_unitsMap_eq_mul_fromBlocksGL_inv h u
  exact ⟨_, inferInstance, inferInstance, inferInstance, clutchingProjectionFiberBundle h,
    clutchingProjectionVectorBundle h, ⟨clutchingProjectionFrames h⟩⟩

end CompHaus
