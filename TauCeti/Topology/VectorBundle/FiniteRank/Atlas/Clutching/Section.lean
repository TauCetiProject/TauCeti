/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.Pushout
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Matrix
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Section.Pullback
import TauCeti.CategoryTheory.Limits.Types.Pushouts

/-!
# Sections of a bundle clutched by an invertible matrix

Let `X` be the pushout of a closed embedding `m : S ⟶ A` and a map `g : S ⟶ B`. An invertible matrix
`u` of size `n` of real or complex functions on `S` clutches a bundle over `X`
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

* `TauCeti.FiniteRankAtlas.exists_section_pullback_eq_of_isPushout`: sections of a bundle glue
  over a pushout.
* `TauCeti.FiniteRankAtlas.mem_patchedSubgroup_matrixClutchingSection_iff`: two sections over the
  sides have coordinates in the patched module exactly when they agree over `S`.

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

section Glue

variable [NontriviallyNormedField 𝕜] {D : FiniteRankAtlas 𝕜 X}

/-- **Gluing sections over a pushout.** Sections of the pullbacks of a bundle to the two sides of a
pushout that agree over the attaching space come from a section of the bundle. -/
theorem exists_section_pullback_eq_of_isPushout (sq : IsPushout m g i j)
    (s : (D.pullback i.hom).Section) (t : (D.pullback j.hom).Section)
    (h : ∀ x, (⟨i (m x), s (m x)⟩ : TotalSpace Unit D.Fiber) = ⟨j (g x), t (g x)⟩) :
    ∃ σ : D.Section, Section.pullback i.hom σ = s ∧ Section.pullback j.hom σ = t := by
  obtain ⟨σ, hs, ht⟩ := TauCeti.Types.exists_forall_eq_of_isPushout
    ((forget TopCat).map_isPushout sq) (T := D.Fiber) (fun a ↦ s a) (fun b ↦ t b)
    fun x ↦ (TotalSpace.mk.inj (h x)).2
  refine ⟨⟨σ, ?_⟩, Section.ext fun a ↦ (Section.pullback_apply _ _ a).trans (hs a),
    Section.ext fun b ↦ (Section.pullback_apply _ _ b).trans (ht b)⟩
  rw [(TopCat.isQuotientMap_sumElim_of_isPushout sq).continuous_iff, continuous_sum_dom]
  refine ⟨((D.continuous_mk_pullback_iff i.hom continuous_id _).1 s.continuous).congr fun a ↦ ?_,
    ((D.continuous_mk_pullback_iff j.hom continuous_id _).1 t.continuous).congr fun b ↦ ?_⟩
  · exact congrArg (TotalSpace.mk (i a)) (hs a).symm
  · exact congrArg (TotalSpace.mk (j b)) (ht b).symm

end Glue

section Matrix

variable [RCLike 𝕜] [NormalSpace A] [ParacompactSpace A] [RegularSpace B]
  (sq : IsPushout m g i j) (hm : IsClosedEmbedding m) {n : ℕ} (u : GL (Fin n) C(S, 𝕜))

/-- In the two trivializations of the bundle clutched by an invertible matrix `u`, a vector over the
point `s` of the attaching space, read in the two pullbacks, has coordinates that differ by the
matrix `u(s)`. -/
theorem mulVec_fiberMap_matrixClutchingPullbackInlIso_hom_eq_iff (s : S)
    (v : (matrixClutching sq hm u).Fiber (i (m s)))
    (w : (matrixClutching sq hm u).Fiber (j (g s))) :
    (u : Matrix (Fin n) (Fin n) C(S, 𝕜)).map (· s) *ᵥ
        (matrixClutchingPullbackInlIso sq hm u).hom.fiberMap (m s) v =
      (matrixClutchingPullbackInrIso sq hm u).hom.fiberMap (g s) w ↔
      (⟨i (m s), v⟩ : TotalSpace Unit (matrixClutching sq hm u).Fiber) = ⟨j (g s), w⟩ := by
  let E := matrixClutching sq hm u
  let eA := matrixClutchingPullbackInlIso sq hm u
  let eB := matrixClutchingPullbackInrIso sq hm u
  -- The fibres of pullbacks and of trivial bundles agree with those of `E` and with `𝕜ⁿ` only by
  -- definition, so the formulas below are applied by unification.
  have hv : (⟨i (m s), v⟩ : TotalSpace Unit E.Fiber) = ⟨j (g s), eB.inv.fiberMap (g s)
      ((u : Matrix (Fin n) (Fin n) C(S, 𝕜)).map (· s) *ᵥ eA.hom.fiberMap (m s) v)⟩ :=
    (congrArg (TotalSpace.mk (i (m s)))
      (eA.finiteRankAtlas_fiberMap_hom_inv_id_apply (m s) v).symm).trans <|
    ((pullbackMap_comp_hom_app_eq_iff sq.toCommSq.hom_comp_eq).1
      (pullbackMap_matrixClutchingPullbackInlIso_inv_comp sq hm u) s
        (eA.hom.fiberMap (m s) v)).trans <|
    congrArg (fun x ↦ (⟨j (g s), eB.inv.fiberMap (g s) x⟩ : TotalSpace Unit E.Fiber))
      (LinearMap.congr_fun (fiberMap_trivialMatrixHom u.val s) _)
  refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ (Eq.congr_left hv).symm
  · exact congrArg (TotalSpace.mk (j (g s))) <|
      (congrArg (eB.inv.fiberMap (g s)) h).trans
        (eB.finiteRankAtlas_fiberMap_hom_inv_id_apply (g s) w)
  · rw [← (TotalSpace.mk_inj (E := E.Fiber)).1 h]
    exact (eB.finiteRankAtlas_fiberMap_inv_hom_id_apply (g s) _).symm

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
  exact .rfl

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- Reading a section in the two trivializations, as a semilinear map to the patched module. -/
private noncomputable def sectionCoord : (matrixClutching sq hm u).Section →ₛₗ[
    RingHomClass.toRingHom (sq.continuousMapOpRingEquiv 𝕜 𝕜)]
      (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom : C(A, 𝕜) →+* C(S, 𝕜)).patchedSubgroup
        (ContinuousMap.compRightAlgHom 𝕜 𝕜 g.hom : C(B, 𝕜) →+* C(S, 𝕜)) u where
  toFun σ := ⟨(matrixClutchingSectionInlEquiv sq hm u (Section.pullback i.hom σ),
    matrixClutchingSectionInrEquiv sq hm u (Section.pullback j.hom σ)), by
      refine (mem_patchedSubgroup_matrixClutchingSection_iff sq hm u).2 fun x ↦ ?_
      have h := congrArg (fun y ↦ (⟨y, σ y⟩ : TotalSpace Unit (matrixClutching sq hm u).Fiber))
        (sq.w_apply x)
      exact ((congrArg (TotalSpace.mk (i (m x))) (Section.pullback_apply i.hom σ (m x))).trans
        h).trans (congrArg (TotalSpace.mk (j (g x))) (Section.pullback_apply j.hom σ (g x))).symm⟩
  map_add' σ τ := Subtype.ext <| by simp
  map_smul' f σ := Subtype.ext <| by
    rw [RingHom.patchedSubgroup.coe_smul]
    ext <;> simp [mul_comm]

private theorem bijective_sectionCoord : Function.Bijective (sectionCoord sq hm u) := by
  refine ⟨fun σ τ h ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨hl, hr⟩ := Prod.mk.inj (congrArg Subtype.val h)
    refine Section.ext fun x ↦ ?_
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := (TopCat.range_union_range_of_isPushout sq).ge (Set.mem_univ x)
    · exact (Section.pullback_apply i.hom σ a).symm.trans <|
        congr($((matrixClutchingSectionInlEquiv sq hm u).injective hl) a).trans
          (Section.pullback_apply i.hom τ a)
    · exact (Section.pullback_apply j.hom σ b).symm.trans <|
        congr($((matrixClutchingSectionInrEquiv sq hm u).injective hr) b).trans
          (Section.pullback_apply j.hom τ b)
  · obtain ⟨⟨y, z⟩, hp⟩ := p
    obtain ⟨s, rfl⟩ := (matrixClutchingSectionInlEquiv sq hm u).surjective y
    obtain ⟨t, rfl⟩ := (matrixClutchingSectionInrEquiv sq hm u).surjective z
    obtain ⟨σ, rfl, rfl⟩ := exists_section_pullback_eq_of_isPushout sq s t
      ((mem_patchedSubgroup_matrixClutchingSection_iff sq hm u).1 hp)
    exact ⟨σ, rfl⟩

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
  (rfl)

end Matrix

end TauCeti.FiniteRankAtlas
