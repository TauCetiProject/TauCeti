/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Associated.Basic
public import TauCeti.Topology.VectorBundle.Associated.Metric
public import TauCeti.Topology.FiberBundle.Associated.Pullback
public import Mathlib.Topology.VectorBundle.Constructions

/-!
# Pullback of an associated vector bundle

When the structure group acts linearly on the model, the fibrewise comparison
`TauCeti.AssociatedBundle.pullbackEquiv` between associating after pullback and pulling back after
associating is a continuous linear equivalence
(`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv`). It still sends `[p, v]` to `[p, v]`
(`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv_mk`), it is continuous on total spaces
(`TauCeti.AssociatedBundle.continuous_pullbackContinuousLinearEquiv`), and `simp` reduces it to
`TauCeti.AssociatedBundle.pullbackEquiv`
(`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv_apply`,
`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv_symm_apply`).

When the structure group also acts isometrically, the associated fibres carry the model norm
(`TauCeti.Topology.VectorBundle.Associated.Metric`), and the comparison is a linear isometric
equivalence onto the fibre of the original associated bundle at the image point
(`TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv`). `simp` again reduces it to
`TauCeti.AssociatedBundle.pullbackEquiv`
(`TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv_apply`,
`TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv_symm_apply`), so it sends `[p, v]` to
`[p, v]` (`TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv_mk`). Natural constructions on
associated bundles, such as Clifford multiplication on spinor bundles, are compared with their
pullbacks through it.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*,
  §§10.7 and 10.11.
-/

public section

noncomputable section

open Bundle

namespace TauCeti.AssociatedBundle

variable {𝕜 B B' G F : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [TopologicalSpace B'] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, Nonempty (P b)] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [DistribMulAction G F] [SMulCommClass G 𝕜 F] [ContinuousSMul G F]
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B] (f : K)

variable (𝕜) in
/-- The pullback comparison `TauCeti.AssociatedBundle.pullbackEquiv` as a continuous linear
equivalence. On classes it sends `[p, v]` to `[p, v]`. -/
def pullbackContinuousLinearEquiv (x : B') :
    AssociatedBundle G ((f : B' → B) *ᵖ P) F x ≃L[𝕜]
      ((f : B' → B) *ᵖ (AssociatedBundle G P F)) x :=
  (mkContinuousLinearEquiv 𝕜 G (P := (f : B' → B) *ᵖ P) (F := F)
      ((FiberBundle.homeomorphAt G P (f x)).symm 1)).symm.trans
    (mkContinuousLinearEquiv 𝕜 G (P := P) (F := F) ((FiberBundle.homeomorphAt G P (f x)).symm 1))

/-- The continuous linear pullback comparison is `TauCeti.AssociatedBundle.pullbackEquiv`. -/
@[simp]
theorem pullbackContinuousLinearEquiv_apply (x : B')
    (u : AssociatedBundle G ((f : B' → B) *ᵖ P) F x) :
    pullbackContinuousLinearEquiv 𝕜 f x u = pullbackEquiv f x u := by
  let p : P (f x) := (FiberBundle.homeomorphAt G P (f x)).symm 1
  let q : ((f : B' → B) *ᵖ P) x := p
  obtain ⟨w, rfl⟩ := (mk_bijective (G := G) (P := (f : B' → B) *ᵖ P) (F := F) q).surjective u
  rw [pullbackEquiv_mk]
  -- The composite applies `mkContinuousLinearEquiv (P := f *ᵖ P)` to the frame `p : P (f x)`,
  -- which is `(f *ᵖ P) x` only at default transparency, so `simp` cannot use
  -- `ContinuousLinearEquiv.trans_apply` here. `change` retypes that frame as `q`.
  change mkContinuousLinearEquiv 𝕜 G (P := P) (F := F) p
      ((mkContinuousLinearEquiv 𝕜 G (P := (f : B' → B) *ᵖ P) (F := F) q).symm (mk G q w)) = _
  simp [p]

/-- The inverse continuous linear pullback comparison is the inverse of
`TauCeti.AssociatedBundle.pullbackEquiv`. -/
@[simp]
theorem pullbackContinuousLinearEquiv_symm_apply (x : B')
    (u : ((f : B' → B) *ᵖ (AssociatedBundle G P F)) x) :
    (pullbackContinuousLinearEquiv 𝕜 f x).symm u = (pullbackEquiv f x).symm u :=
  (pullbackEquiv f x).eq_symm_apply.mpr
    ((pullbackContinuousLinearEquiv_apply f x _).symm.trans
      ((pullbackContinuousLinearEquiv 𝕜 f x).apply_symm_apply u))

/-- The continuous linear pullback comparison sends `[p, v]` to `[p, v]`. -/
theorem pullbackContinuousLinearEquiv_mk (x : B') (p : P (f x)) (v : F) :
    pullbackContinuousLinearEquiv 𝕜 f x (mk G (P := (f : B' → B) *ᵖ P) p v) = mk G p v :=
  (pullbackContinuousLinearEquiv_apply f x _).trans (pullbackEquiv_mk f x p v)

/-- The inverse continuous linear pullback comparison sends `[p, v]` to `[p, v]`. -/
theorem pullbackContinuousLinearEquiv_symm_mk (x : B') (p : P (f x)) (v : F) :
    (pullbackContinuousLinearEquiv 𝕜 f x).symm (mk G (P := P) (F := F) p v) =
      mk G (P := (f : B' → B) *ᵖ P) p v :=
  (pullbackContinuousLinearEquiv_symm_apply f x _).trans (pullbackEquiv_symm_mk f x p v)

variable (𝕜) in
/-- The continuous linear pullback comparison is continuous on total spaces: it is the
homeomorphism `TauCeti.AssociatedBundle.pullbackHomeomorph`. -/
theorem continuous_pullbackContinuousLinearEquiv :
    Continuous fun u : TotalSpace F (AssociatedBundle G ((f : B' → B) *ᵖ P) F) ↦
      TotalSpace.mk' F (E := (f : B' → B) *ᵖ (AssociatedBundle G P F)) u.proj
        (pullbackContinuousLinearEquiv 𝕜 f u.proj u.snd) :=
  (pullbackHomeomorph f).continuous.congr fun u ↦ by
    rw [pullbackHomeomorph_apply, pullbackContinuousLinearEquiv_apply]

section Metric

variable [IsIsometricSMul G F]

variable (𝕜) in
/-- The pullback comparison as a linear isometric equivalence from the fibre at `x` of the bundle
associated with the pulled-back principal bundle onto the fibre at `f x` of the original
associated bundle: `TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv`, whose target fibre is
`AssociatedBundle G P F (f x)` with its model norm. On classes it sends `[p, v]` to `[p, v]`
(`TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv_mk`). -/
def pullbackLinearIsometryEquiv (x : B') :
    AssociatedBundle G ((f : B' → B) *ᵖ P) F x ≃ₗᵢ[𝕜] AssociatedBundle G P F (f x) where
  toLinearEquiv := (pullbackContinuousLinearEquiv 𝕜 f x).toLinearEquiv
  norm_map' u := by
    obtain ⟨p, v, rfl⟩ := exists_mk u
    -- `[p, v] ↦ [p, v]`, and both classes have the norm of `v`.
    exact (congrArg norm ((pullbackContinuousLinearEquiv_apply f x _).trans
      (pullbackEquiv_mk (P := P) f x p v))).trans
        ((norm_mk (P := P) p v).trans (norm_mk (P := (f : B' → B) *ᵖ P) p v).symm)

/-- The isometric pullback comparison is `TauCeti.AssociatedBundle.pullbackEquiv`. -/
@[simp]
theorem pullbackLinearIsometryEquiv_apply (x : B')
    (u : AssociatedBundle G ((f : B' → B) *ᵖ P) F x) :
    pullbackLinearIsometryEquiv 𝕜 f x u = pullbackEquiv f x u :=
  pullbackContinuousLinearEquiv_apply f x u

/-- The inverse isometric pullback comparison is the inverse of
`TauCeti.AssociatedBundle.pullbackEquiv`. -/
@[simp]
theorem pullbackLinearIsometryEquiv_symm_apply (x : B') (u : AssociatedBundle G P F (f x)) :
    (pullbackLinearIsometryEquiv 𝕜 f x).symm u = (pullbackEquiv f x).symm u :=
  pullbackContinuousLinearEquiv_symm_apply f x u

/-- The isometric pullback comparison sends `[p, v]` to `[p, v]`. -/
theorem pullbackLinearIsometryEquiv_mk (x : B') (p : P (f x)) (v : F) :
    pullbackLinearIsometryEquiv 𝕜 f x (mk G (P := (f : B' → B) *ᵖ P) p v) = mk G p v :=
  (pullbackLinearIsometryEquiv_apply f x _).trans (pullbackEquiv_mk f x p v)

/-- The inverse isometric pullback comparison sends `[p, v]` to `[p, v]`. -/
theorem pullbackLinearIsometryEquiv_symm_mk (x : B') (p : P (f x)) (v : F) :
    (pullbackLinearIsometryEquiv 𝕜 f x).symm (mk G p v) =
      mk G (P := (f : B' → B) *ᵖ P) p v :=
  (pullbackLinearIsometryEquiv_symm_apply f x _).trans (pullbackEquiv_symm_mk f x p v)

end Metric

end TauCeti.AssociatedBundle
