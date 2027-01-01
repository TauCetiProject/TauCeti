/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Pushout
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Matrix
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.Pullback

/-!
# Sections of a bundle clutched by an invertible matrix

Let `X` be the pushout of a closed embedding `m : S ⟶ A` into a paracompact normal space and of a
map `g : S ⟶ B` to a regular space. An invertible matrix `u` of size `n` of real or complex
continuous functions on `S` clutches a bundle over `X`
(`TauCeti.FiniteRankAtlas.matrixClutching`), which is trivialized over `A` and over `B`. In the two
trivializations, a section over `X` is a vector `a` of `n` functions on `A` and a vector `b` of `n`
functions on `B`, and two such vectors come from a section exactly when `u(s) a(m s) = b(g s)` for
all `s ∈ S`.

These pairs form the module that Milnor patches from `u` over the fibre product of the rings
`C(A, 𝕜)` and `C(B, 𝕜)` (`RingHom.patchedSubgroup`), a ring that is isomorphic to `C(X, 𝕜)`
(`CategoryTheory.IsPushout.continuousMapRingEquiv`). So the module of sections of the clutched
bundle is the patched module of its clutching matrix.

For bundles given by frames over a pushout of compact Hausdorff spaces, the corresponding
identification is `TauCeti.ClutchingFrames.sectionsEquiv`.

## Main definitions

* `TauCeti.FiniteRankAtlas.matrixClutchingSectionInlEquiv` and
  `TauCeti.FiniteRankAtlas.matrixClutchingSectionInrEquiv`: coordinates of the sections over `A`
  and over `B`.
* `TauCeti.FiniteRankAtlas.matrixClutchingSectionEquiv`: the sections over `X` as the patched
  module.

## Main results

* `TauCeti.FiniteRankAtlas.mem_patchedSubgroup_matrixClutchingSection_iff`: two sections over the
  sides have coordinates in the patched module exactly when they agree over `S`.
* `TauCeti.FiniteRankAtlas.pullback_matrixClutchingSectionEquiv_symm_inl` and
  `TauCeti.FiniteRankAtlas.pullback_matrixClutchingSectionEquiv_symm_inr`: the restrictions to the
  two sides of the section glued from an element of the patched module.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §§2–3.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter I, Clutching Construction 4.7.
-/

public section

open Bundle CategoryTheory Matrix Topology

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B} {i : A ⟶ X} {j : B ⟶ X}

section Matrix

variable [RCLike 𝕜] [NormalSpace A] [ParacompactSpace A] [RegularSpace B]
  (sq : IsPushout m g i j) (hm : IsClosedEmbedding m) {n : ℕ} (u : GL (Fin n) C(S, 𝕜))

/-- The sections over `A` of the bundle clutched by an invertible matrix are the vectors of
functions on `A`, by the trivialization `matrixClutchingPullbackInlIso`. -/
noncomputable def matrixClutchingSectionInlEquiv :
    ((matrixClutching sq hm u).pullback i.hom).Section ≃ₗ[C(A, 𝕜)] (Fin n → C(A, 𝕜)) :=
  (Section.mapEquiv (matrixClutchingPullbackInlIso sq hm u)).trans (trivialConstSectionEquiv n)

/-- The sections over `B` of the bundle clutched by an invertible matrix are the vectors of
functions on `B`, by the trivialization `matrixClutchingPullbackInrIso`. -/
noncomputable def matrixClutchingSectionInrEquiv :
    ((matrixClutching sq hm u).pullback j.hom).Section ≃ₗ[C(B, 𝕜)] (Fin n → C(B, 𝕜)) :=
  (Section.mapEquiv (matrixClutchingPullbackInrIso sq hm u)).trans (trivialConstSectionEquiv n)

-- In the next four lemmas, a vector in a fibre of the trivial bundle of rank `n` is by definition a
-- function `Fin n → 𝕜`.
@[simp] theorem matrixClutchingSectionInlEquiv_apply_apply
    (s : ((matrixClutching sq hm u).pullback i.hom).Section) (k : Fin n) (a : A) :
    matrixClutchingSectionInlEquiv sq hm u s k a =
      (matrixClutchingPullbackInlIso sq hm u).hom.fiberMap a (s a) k :=
  (trivialConstSectionEquiv_apply_apply _ k a).trans <|
    congrFun (Section.mapEquiv_apply_apply (matrixClutchingPullbackInlIso sq hm u) s a) k

@[simp] theorem matrixClutchingSectionInrEquiv_apply_apply
    (t : ((matrixClutching sq hm u).pullback j.hom).Section) (k : Fin n) (b : B) :
    matrixClutchingSectionInrEquiv sq hm u t k b =
      (matrixClutchingPullbackInrIso sq hm u).hom.fiberMap b (t b) k :=
  (trivialConstSectionEquiv_apply_apply _ k b).trans <|
    congrFun (Section.mapEquiv_apply_apply (matrixClutchingPullbackInrIso sq hm u) t b) k

/-- The section over `A` with given coordinates, by values. -/
@[simp] theorem matrixClutchingSectionInlEquiv_symm_apply_apply (y : Fin n → C(A, 𝕜)) (a : A) :
    (matrixClutchingSectionInlEquiv sq hm u).symm y a =
      (matrixClutchingPullbackInlIso sq hm u).inv.fiberMap a (fun k ↦ y k a) := by
  rw [matrixClutchingSectionInlEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    Section.mapEquiv_symm, Section.mapEquiv_apply_apply, Iso.symm_hom]
  exact congrArg _ (funext fun k ↦ trivialConstSectionEquiv_symm_apply_apply y a k)

/-- The section over `B` with given coordinates, by values. -/
@[simp] theorem matrixClutchingSectionInrEquiv_symm_apply_apply (z : Fin n → C(B, 𝕜)) (b : B) :
    (matrixClutchingSectionInrEquiv sq hm u).symm z b =
      (matrixClutchingPullbackInrIso sq hm u).inv.fiberMap b (fun k ↦ z k b) := by
  rw [matrixClutchingSectionInrEquiv, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    Section.mapEquiv_symm, Section.mapEquiv_apply_apply, Iso.symm_hom]
  exact congrArg _ (funext fun k ↦ trivialConstSectionEquiv_symm_apply_apply z b k)

/-- A pair of sections over the two sides lies in the patched module of `u`, in coordinates, exactly
when the two sections agree over the attaching space. -/
theorem mem_patchedSubgroup_matrixClutchingSection_iff
    {s : ((matrixClutching sq hm u).pullback i.hom).Section}
    {t : ((matrixClutching sq hm u).pullback j.hom).Section} :
    (matrixClutchingSectionInlEquiv sq hm u s, matrixClutchingSectionInrEquiv sq hm u t) ∈
        (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom : C(A, 𝕜) →+* C(S, 𝕜)).patchedSubgroup
          (ContinuousMap.compRightAlgHom 𝕜 𝕜 g.hom) u ↔
      ∀ x, (⟨i (m x), s (m x)⟩ : TotalSpace Unit (matrixClutching sq hm u).Fiber) =
        ⟨j (g x), t (g x)⟩ := by
  refine ContinuousMap.mem_patchedSubgroup_compRightAlgHom_iff.trans (forall_congr' fun x ↦ ?_)
  refine Iff.trans ?_ (mulVec_fiberMap_matrixClutchingPullbackInlIso_hom_eq_iff sq hm u x _ _)
  simp only [matrixClutchingSectionInlEquiv_apply_apply,
    matrixClutchingSectionInrEquiv_apply_apply]
  -- The two sides differ only in the type of the vectors `s (m x)` and `t (g x)`: the fibres of the
  -- pullbacks at `m x` and `g x` are by definition the fibres of the bundle at `i (m x)` and
  -- `j (g x)`. This identifies types, so there is no equation of terms to rewrite with.
  exact .rfl

/-- Reading a section in the two trivializations, as a semilinear map to the patched module. -/
private noncomputable def sectionCoord : (matrixClutching sq hm u).Section →ₛₗ[
    RingHomClass.toRingHom (sq.continuousMapOpRingEquiv 𝕜 𝕜)]
      (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom : C(A, 𝕜) →+* C(S, 𝕜)).patchedSubgroup
        (ContinuousMap.compRightAlgHom 𝕜 𝕜 g.hom : C(B, 𝕜) →+* C(S, 𝕜)) u where
  toFun σ := ⟨(matrixClutchingSectionInlEquiv sq hm u (Section.pullback i.hom σ),
    matrixClutchingSectionInrEquiv sq hm u (Section.pullback j.hom σ)), by
      refine (mem_patchedSubgroup_matrixClutchingSection_iff sq hm u).2 fun x ↦ ?_
      -- `Section.pullback_apply` is applied by unification: the values of a pulled-back section lie
      -- in the fibres of the pullback, which are those of the bundle only by definition.
      have h := congrArg (fun y ↦ (⟨y, σ y⟩ : TotalSpace Unit (matrixClutching sq hm u).Fiber))
        (sq.w_apply x)
      exact ((congrArg (TotalSpace.mk (i (m x))) (Section.pullback_apply i.hom σ (m x))).trans
        h).trans (congrArg (TotalSpace.mk (j (g x))) (Section.pullback_apply j.hom σ (g x))).symm⟩
  map_add' σ τ := Subtype.ext <| by simp
  map_smul' f σ := Subtype.ext <| by
    rw [RingHom.patchedSubgroup.coe_smul]
    ext <;> simp [mul_comm]

private theorem coe_sectionCoord (σ : (matrixClutching sq hm u).Section) :
    (sectionCoord sq hm u σ : (Fin n → C(A, 𝕜)) × (Fin n → C(B, 𝕜))) =
      (matrixClutchingSectionInlEquiv sq hm u (Section.pullback i.hom σ),
        matrixClutchingSectionInrEquiv sq hm u (Section.pullback j.hom σ)) := (rfl)

private theorem bijective_sectionCoord : Function.Bijective (sectionCoord sq hm u) := by
  refine ⟨fun σ τ h ↦ ?_, fun p ↦ ?_⟩
  · have h' := congrArg Subtype.val h
    rw [coe_sectionCoord, coe_sectionCoord, Prod.mk.injEq] at h'
    exact Section.ext_of_isPushout sq ((matrixClutchingSectionInlEquiv sq hm u).injective h'.1)
      ((matrixClutchingSectionInrEquiv sq hm u).injective h'.2)
  · obtain ⟨⟨y, z⟩, hp⟩ := p
    obtain ⟨s, rfl⟩ := (matrixClutchingSectionInlEquiv sq hm u).surjective y
    obtain ⟨t, rfl⟩ := (matrixClutchingSectionInrEquiv sq hm u).surjective z
    obtain ⟨σ, rfl, rfl⟩ := exists_section_pullback_eq_of_isPushout sq s t
      ((mem_patchedSubgroup_matrixClutchingSection_iff sq hm u).1 hp)
    exact ⟨σ, Subtype.ext (coe_sectionCoord sq hm u σ)⟩

/-- **The sections of the bundle clutched by an invertible matrix form the patched module.** Reading
a section in the two trivializations identifies the sections over `X` of the bundle clutched by `u`
with the pairs `(a, b)` of vectors of functions on `A` and `B` such that `u a|S = b|S`, semilinearly
along the identification of `C(X, 𝕜)` with the fibre product of `C(A, 𝕜)` and `C(B, 𝕜)`. The patched
module is a right module, so the ring of scalars is the opposite of the fibre product. -/
noncomputable def matrixClutchingSectionEquiv : (matrixClutching sq hm u).Section ≃ₛₗ[
    RingHomClass.toRingHom (sq.continuousMapOpRingEquiv 𝕜 𝕜)]
      (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom : C(A, 𝕜) →+* C(S, 𝕜)).patchedSubgroup
        (ContinuousMap.compRightAlgHom 𝕜 𝕜 g.hom : C(B, 𝕜) →+* C(S, 𝕜)) u :=
  .ofBijective (sectionCoord sq hm u) (bijective_sectionCoord sq hm u)

/-- The element of the patched module attached to a section consists of its coordinates over the two
sides. -/
@[simp] theorem coe_matrixClutchingSectionEquiv_apply (σ : (matrixClutching sq hm u).Section) :
    (matrixClutchingSectionEquiv sq hm u σ : (Fin n → C(A, 𝕜)) × (Fin n → C(B, 𝕜))) =
      (matrixClutchingSectionInlEquiv sq hm u (Section.pullback i.hom σ),
        matrixClutchingSectionInrEquiv sq hm u (Section.pullback j.hom σ)) :=
  coe_sectionCoord sq hm u σ

/-- Over `A`, the section glued from an element `(a, b)` of the patched module has coordinates
`a`. -/
@[simp] theorem pullback_matrixClutchingSectionEquiv_symm_inl
    (p : (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom : C(A, 𝕜) →+* C(S, 𝕜)).patchedSubgroup
      (ContinuousMap.compRightAlgHom 𝕜 𝕜 g.hom : C(B, 𝕜) →+* C(S, 𝕜)) u) :
    Section.pullback i.hom ((matrixClutchingSectionEquiv sq hm u).symm p) =
      (matrixClutchingSectionInlEquiv sq hm u).symm p.val.1 := by
  obtain ⟨σ, rfl⟩ := (matrixClutchingSectionEquiv sq hm u).surjective p
  simp

/-- Over `B`, the section glued from an element `(a, b)` of the patched module has coordinates
`b`. -/
@[simp] theorem pullback_matrixClutchingSectionEquiv_symm_inr
    (p : (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom : C(A, 𝕜) →+* C(S, 𝕜)).patchedSubgroup
      (ContinuousMap.compRightAlgHom 𝕜 𝕜 g.hom : C(B, 𝕜) →+* C(S, 𝕜)) u) :
    Section.pullback j.hom ((matrixClutchingSectionEquiv sq hm u).symm p) =
      (matrixClutchingSectionInrEquiv sq hm u).symm p.val.2 := by
  obtain ⟨σ, rfl⟩ := (matrixClutchingSectionEquiv sq hm u).surjective p
  simp

end Matrix

end TauCeti.FiniteRankAtlas
