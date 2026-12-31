/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Preadditive
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Basic
import TauCeti.CategoryTheory.Limits.Types.Pushouts
import TauCeti.Logic.Function.Extend
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Extension
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.LocalFrames
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Patching

/-!
# Existence of clutched vector bundles

Let `X` be the pushout of a closed embedding `m : S ⟶ A` and a map `g : S ⟶ B`, where `A` is normal
and paracompact and `B` is regular. We prove that a real or complex vector bundle `E` over `A` and a
vector bundle `F` over `B` can be clutched along every isomorphism `φ` of their pullbacks to `S`:
they are the pullbacks of a bundle over `X`, compatibly with `φ`
(`TauCeti.FiniteRankAtlas.essSurj_patchingFunctor_of_isPushout`). So bundles over `X` are equivalent
to clutching data (`TauCeti.FiniteRankAtlas.clutchingEquivalence`). The inverse of this equivalence
sends a clutching datum to the clutched bundle, functorially in `E`, `F` and `φ`. The natural
isomorphisms `TauCeti.FiniteRankAtlas.clutchingInverseCompPullbackInlIso` and
`TauCeti.FiniteRankAtlas.clutchingInverseCompPullbackInrIso` identify its pullbacks with `E` and
`F`, and they differ by `φ` over `S`
(`TauCeti.FiniteRankAtlas.pullbackMap_clutchingInverseCompPullbackInlIso_hom_app_comp`).

The fibre of the clutched bundle at a point of `X` is the fibre of `F` or of `E` at a point over it,
and the work is to find local frames. At a point that does not come from `B`, a local frame of `E`
away from `S` will do. At the image of `b : B`, take a frame of `F` over a closed neighbourhood `K`
of `b`. By `φ` it gives a frame of `E` over the closed set `m (g⁻¹ K)`, which extends to a frame
over an open set `O` of `A` by Tietze's theorem. After removing from `O` the points glued to points
of `B` outside the interior of `K`, the two frames are defined over an open subset of `X`. The
bundle is then given by `TauCeti.FiniteRankAtlas.LocalFrames.atlas`.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4, where the attaching space is the
  intersection of two closed subsets of a compact Hausdorff space.
-/

public section

open Bundle CategoryTheory CategoryTheory.Limits Set Topology
open scoped CategoryTheory.Limits.CategoricalPullback

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B}
  {i : A ⟶ X} {j : B ⟶ X} {E : FiniteRankAtlas 𝕜 A} {F : FiniteRankAtlas 𝕜 B}
  {φ : E.pullback m.hom ≅ F.pullback g.hom}

/-- The fibres of the clutched bundle: a family `V` of coordinate spaces over the corner, with
identifications of its fibres with those of `E` and `F` that differ by `φ` over the attaching
space. -/
private structure FiberData (i : A ⟶ X) (j : B ⟶ X) (φ : E.pullback m.hom ≅ F.pullback g.hom) where
  rank : X → ℕ
  inl : ∀ a, E.Fiber a ≃L[𝕜] (Fin (rank (i a)) → 𝕜)
  inr : ∀ b, F.Fiber b ≃L[𝕜] (Fin (rank (j b)) → 𝕜)
  condition : ∀ s (v : E.Fiber (m s)), (⟨i (m s), inl (m s) v⟩ : Σ x, Fin (rank x) → 𝕜) =
    ⟨j (g s), inr (g s) (φ.hom.fiberMap s v)⟩

private theorem nonempty_fiberData (sq : IsPushout m g i j) (hm : Function.Injective m) :
    Nonempty (FiberData i j φ) := by
  have hr := φ.finiteRankAtlas_rank_eq
  let rE : C(A, ℕ) := E.rank
  let rF : C(B, ℕ) := F.rank
  have hs (s : S) : rE (m s) = rF (g s) := congrArg (fun r : LocallyConstant S ℕ ↦ r s) hr
  let r : C(X, ℕ) := sq.continuousMapDesc rE rF hs
  have hi (a : A) : E.rank a = r (i a) := (sq.continuousMapDesc_inl rE rF hs a).symm
  have hj (b : B) : F.rank b = r (j b) := (sq.continuousMapDesc_inr rE rF hs b).symm
  -- Over the attaching space, the identification of `E` is prescribed by that of `F`.
  let e₀ (s : S) : E.Fiber (m s) ≃L[𝕜] (Fin (r (i (m s))) → 𝕜) :=
    (φ.finiteRankAtlasFiberEquiv s).trans <| FiniteRankBundleCore.rankCongr 𝕜 <|
      (hj (g s)).trans (congrArg r (sq.w_apply s).symm)
  let e := hm.piExtend (G := fun a ↦ E.Fiber a ≃L[𝕜] (Fin (r (i a)) → 𝕜)) e₀
    fun a ↦ FiniteRankBundleCore.rankCongr 𝕜 (hi a)
  have he (s : S) : e (m s) = e₀ s := hm.piExtend_apply ..
  refine ⟨⟨r, e, fun b ↦ FiniteRankBundleCore.rankCongr 𝕜 (hj b), fun s v ↦ ?_⟩⟩
  have hV {x y : X} (h : x = y) (h' : F.rank (g s) = r x) (h'' : F.rank (g s) = r y)
      (w : F.Fiber (g s)) :
      (⟨x, FiniteRankBundleCore.rankCongr 𝕜 h' w⟩ : Σ x, Fin (r x) → 𝕜) =
        ⟨y, FiniteRankBundleCore.rankCongr 𝕜 h'' w⟩ := by
    subst h
    -- The two proofs `h'` and `h''` now have the same type.
    rfl
  have he₀ : e₀ s v = FiniteRankBundleCore.rankCongr 𝕜
      ((hj (g s)).trans (congrArg r (sq.w_apply s).symm)) (φ.hom.fiberMap s v) := by
    rw [← φ.finiteRankAtlasFiberEquiv_apply s v]
    exact ContinuousLinearEquiv.trans_apply (φ.finiteRankAtlasFiberEquiv s) _ v
  refine Eq.trans ?_ (hV (sq.w_apply s) ((hj (g s)).trans (congrArg r (sq.w_apply s).symm))
    (hj (g s)) (φ.hom.fiberMap s v))
  rw [he s, he₀]

section Frame

/-- A frame of the clutched bundle near a point `z` of the corner: a family of operators from a
coordinate space to the fibres that is invertible on an open neighbourhood of `z`, and that is
continuous there when read in `E` and in `F`. -/
private structure FrameAt (V : FiberData i j φ) (z : X) where
  n : ℕ
  U : Set X
  isOpen : IsOpen U
  mem : z ∈ U
  f : ∀ x, (Fin n → 𝕜) →L[𝕜] (Fin (V.rank x) → 𝕜)
  isInvertible : ∀ x ∈ U, (f x).IsInvertible
  continuousOn_inl : ∀ k, ContinuousOn (fun a ↦
    (⟨a, (V.inl a).symm (f (i a) (Pi.single k 1))⟩ : TotalSpace Unit E.Fiber)) (i ⁻¹' U)
  continuousOn_inr : ∀ k, ContinuousOn (fun b ↦
    (⟨b, (V.inr b).symm (f (j b) (Pi.single k 1))⟩ : TotalSpace Unit F.Fiber)) (j ⁻¹' U)

/-- Frames of `E` over an open set `O` and of `F` over an open set `N` that correspond to each other
over the attaching space give a frame of the clutched bundle near all points of `O` and `N`. -/
private theorem nonempty_frameAt_of_isOpen (V : FiberData i j φ) (sq : IsPushout m g i j)
    {n : ℕ} {O : Set A} {N : Set B}
    (hO : IsOpen O) (hN : IsOpen N) (hON : ∀ s, m s ∈ O ↔ g s ∈ N)
    {α : ∀ a, (Fin n → 𝕜) →L[𝕜] E.Fiber a} {β : ∀ b, (Fin n → 𝕜) →L[𝕜] F.Fiber b}
    (hα : ∀ a ∈ O, (α a).IsInvertible) (hβ : ∀ b ∈ N, (β b).IsInvertible)
    (hαc : ∀ k, ContinuousOn
      (fun a ↦ (⟨a, α a (Pi.single k 1)⟩ : TotalSpace Unit E.Fiber)) O)
    (hβc : ∀ k, ContinuousOn
      (fun b ↦ (⟨b, β b (Pi.single k 1)⟩ : TotalSpace Unit F.Fiber)) N)
    (hαβ : ∀ s, g s ∈ N → ∀ v, φ.hom.fiberMap s (α (m s) v) = β (g s) v) {z : X}
    (hz : (∃ a ∈ O, i a = z) ∨ ∃ b ∈ N, j b = z) : Nonempty (FrameAt V z) := by
  classical
  -- The open subset of the corner made of `O` and `N`.
  let u : C(X, Prop) := sq.continuousMapDesc ⟨(· ∈ O), isOpen_iff_continuous_mem.1 hO⟩
    ⟨(· ∈ N), isOpen_iff_continuous_mem.1 hN⟩ fun s ↦ propext (hON s)
  have hui (a : A) : u (i a) = (a ∈ O) := sq.continuousMapDesc_inl ..
  have huj (b : B) : u (j b) = (b ∈ N) := sq.continuousMapDesc_inr ..
  -- The frames extended by zero agree over the attaching space.
  have key {x y : X} (h : x = y) {T : (Fin n → 𝕜) →L[𝕜] (Fin (V.rank x) → 𝕜)}
      {T' : (Fin n → 𝕜) →L[𝕜] (Fin (V.rank y) → 𝕜)}
      (hT : ∀ v, (⟨x, T v⟩ : Σ x, Fin (V.rank x) → 𝕜) = ⟨y, T' v⟩) : T ≍ T' := by
    subst h
    exact heq_of_eq (ContinuousLinearMap.ext fun v ↦ eq_of_heq (Sigma.ext_iff.1 (hT v)).2)
  let α' (a : A) : (Fin n → 𝕜) →L[𝕜] (Fin (V.rank (i a)) → 𝕜) :=
    if a ∈ O then (V.inl a : E.Fiber a →L[𝕜] _).comp (α a) else 0
  let β' (b : B) : (Fin n → 𝕜) →L[𝕜] (Fin (V.rank (j b)) → 𝕜) :=
    if b ∈ N then (V.inr b : F.Fiber b →L[𝕜] _).comp (β b) else 0
  have hα' {a : A} (ha : a ∈ O) : α' a = (V.inl a : E.Fiber a →L[𝕜] _).comp (α a) := ite_eq_left ha
  have hβ' {b : B} (hb : b ∈ N) : β' b = (V.inr b : F.Fiber b →L[𝕜] _).comp (β b) := ite_eq_left hb
  have hαβ' (s : S) : α' (m s) ≍ β' (g s) := key (sq.w_apply s) fun v ↦ by
    by_cases hs : g s ∈ N
    · rw [hβ' hs, hα' ((hON s).2 hs)]
      exact (V.condition s _).trans
        (congrArg (fun w ↦ (⟨j (g s), V.inr (g s) w⟩ : Σ x, Fin (V.rank x) → 𝕜)) (hαβ s hs v))
    · rw [show β' (g s) = 0 from ite_eq_right hs,
        show α' (m s) = 0 from ite_eq_right (mt (hON s).1 hs)]
      exact Sigma.ext (sq.w_apply s) (by rw [sq.w_apply s])
  obtain ⟨f, hfi, hfj⟩ : ∃ f : ∀ x, (Fin n → 𝕜) →L[𝕜] (Fin (V.rank x) → 𝕜),
      (∀ a, f (i a) = α' a) ∧ ∀ b, f (j b) = β' b :=
    TauCeti.Types.exists_forall_eq_of_isPushout ((forget TopCat).map_isPushout sq)
      (T := fun x ↦ (Fin n → 𝕜) →L[𝕜] (Fin (V.rank x) → 𝕜)) α' β' hαβ'
  refine ⟨⟨n, {x | u x}, isOpen_iff_continuous_mem.2 u.continuous, ?_, f, fun x hx ↦ ?_,
    fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · obtain ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩ := hz
    exacts [(hui a).mpr ha, (huj b).mpr hb]
  · obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ :=
      (TopCat.range_union_range_of_isPushout sq).symm ▸ Set.mem_univ x
    · have ha := (hui a).mp hx
      rw [hfi, hα' ha]
      exact (ContinuousLinearMap.isInvertible_equiv (f := V.inl a)).comp (hα a ha)
    · have hb := (huj b).mp hx
      rw [hfj, hβ' hb]
      exact (ContinuousLinearMap.isInvertible_equiv (f := V.inr b)).comp (hβ b hb)
  · refine ((hαc k).mono fun a ha ↦ (hui a).mp ha).congr fun a ha ↦ ?_
    rw [hfi, hα' ((hui a).mp ha)]
    exact congrArg (TotalSpace.mk a) ((V.inl a).symm_apply_apply _)
  · refine ((hβc k).mono fun b hb ↦ (huj b).mp hb).congr fun b hb ↦ ?_
    rw [hfj, hβ' ((huj b).mp hb)]
    exact congrArg (TotalSpace.mk b) ((V.inr b).symm_apply_apply _)

/-- Near a point of the first side outside the attaching space, use a chart of `E`. -/
private theorem nonempty_frameAt_inl (V : FiberData i j φ) (sq : IsPushout m g i j)
    (hm : IsClosedEmbedding m) {a₀ : A} (ha₀ : a₀ ∉ range m) : Nonempty (FrameAt V (i a₀)) := by
  exact nonempty_frameAt_of_isOpen V sq (α := E.chartSymmCLM a₀) (β := 0)
    (O := E.chartBaseSet a₀ \ range m) (N := ∅)
    ((E.isOpen_chartBaseSet a₀).sdiff hm.isClosed_range) isOpen_empty
    (fun s ↦ iff_of_false (fun h ↦ h.2 ⟨s, rfl⟩) id) (fun a ha ↦ isInvertible_chartSymmCLM ha.1)
    (fun _ h ↦ h.elim) (fun k ↦ (E.continuousOn_mk_chartSymmCLM_const a₀ _).mono sdiff_subset)
    (fun k ↦ continuousOn_empty _) (fun _ h ↦ h.elim)
    (.inl ⟨a₀, ⟨E.mem_chartBaseSet_self a₀, ha₀⟩, rfl⟩)

/-- The local frames of the clutched bundle. -/
private noncomputable def localFrames (V : FiberData i j φ) (sq : IsPushout m g i j)
    (P : ∀ z, FrameAt V z) :
    LocalFrames 𝕜 fun x ↦ Fin (V.rank x) → 𝕜 where
  rank z := (P z).n
  domain z := (P z).U
  isOpen_domain z := (P z).isOpen
  mem_domain_self z := (P z).mem
  frame z x := ((P z).isInvertible x x.property).choose
  continuous_transition z w := by
    refine (continuousOn_iff_continuous_domRestrict.1
      (continuousOn_inverse_comp_of_isQuotientMap_sumElim
        (TopCat.isQuotientMap_sumElim_of_isPushout sq) (V := fun x ↦ Fin (V.rank x) → 𝕜) V.inl V.inr
        ((P z).isOpen.inter (P w).isOpen)
        (fun x hx ↦ (P w).isInvertible x hx.2)
        (fun k ↦ ((P z).continuousOn_inl k).mono (preimage_mono inter_subset_left))
        (fun k ↦ ((P z).continuousOn_inr k).mono (preimage_mono inter_subset_left))
        (fun k ↦ ((P w).continuousOn_inl k).mono (preimage_mono inter_subset_right))
        fun k ↦ ((P w).continuousOn_inr k).mono (preimage_mono inter_subset_right))).congr
          fun x ↦ ?_
    refine (congrArg₂ (fun S T ↦ (ContinuousLinearMap.inverse T).comp S)
      ((P z).isInvertible x x.property.1).choose_spec
      ((P w).isInvertible x x.property.2).choose_spec).symm.trans ?_
    rw [ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.comp_coe]

private theorem localFrames_frame_apply (V : FiberData i j φ) (sq : IsPushout m g i j)
    (P : ∀ z, FrameAt V z) (z : X) (x : (P z).U) (v : Fin (P z).n → 𝕜) :
    (localFrames V sq P).frame z x v = (P z).f x v :=
  DFunLike.congr_fun ((P z).isInvertible x x.property).choose_spec v

end Frame

section RCLike

variable {𝕜 : Type v} [RCLike 𝕜] {E : FiniteRankAtlas 𝕜 A} {F : FiniteRankAtlas 𝕜 B}
  {φ : E.pullback m.hom ≅ F.pullback g.hom}

/-- Near a point of the second side, extend a frame of `F` from a closed neighbourhood over the
first side. -/
private theorem nonempty_frameAt_inr [NormalSpace A] [ParacompactSpace A] [RegularSpace B]
    (V : FiberData i j φ) (sq : IsPushout m g i j) (hm : IsClosedEmbedding m) (b₀ : B) :
    Nonempty (FrameAt V (j b₀)) := by
  obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset
    ((F.isOpen_chartBaseSet b₀).mem_nhds (F.mem_chartBaseSet_self b₀))
  -- Over the attaching space, the frame of `E` corresponding to the chart of `F`.
  let α₀ := hm.injective.piExtend (G := fun a ↦ (Fin (F.rank b₀) → 𝕜) →L[𝕜] E.Fiber a)
    (fun s ↦ (φ.inv.fiberCLM s).comp (F.chartSymmCLM b₀ (g s))) 0
  have hα₀ (s : S) : α₀ (m s) = (φ.inv.fiberCLM s).comp (F.chartSymmCLM b₀ (g s)) :=
    hm.injective.piExtend_apply ..
  have hα₀c (k) : ContinuousOn (fun a ↦
      (⟨a, α₀ a (Pi.single k 1)⟩ : TotalSpace Unit E.Fiber)) (m '' (g ⁻¹' K)) := by
    rw [hm.isInducing.continuousOn_image_iff]
    refine ((E.continuous_pullbackLift m.hom).comp_continuousOn
      (φ.inv.continuous_totalSpaceMap.comp_continuousOn
        ((F.continuousOn_mk_pullback_chartSymmCLM_const g.hom b₀ (Pi.single k 1)).mono
          (preimage_mono hKU)))).congr fun s _ ↦ ?_
    refine Eq.trans (congrArg (TotalSpace.mk (m s)) ?_) (E.pullbackLift_mk m.hom _ _).symm
    exact (DFunLike.congr_fun (hα₀ s) _).trans (φ.inv.fiberCLM_apply s _)
  obtain ⟨α, hαc, hα⟩ := E.exists_continuous_pi_clm_extension
    (hm.isClosedMap _ (hKc.preimage g.hom.continuous)) hα₀c
  -- Remove the points of `A` that are glued to points of `B` outside the interior of `K`.
  have hαs (s : S) (hs : g s ∈ interior K) : α (m s) =
      (φ.inv.fiberCLM s).comp (F.chartSymmCLM b₀ (g s)) :=
    (hα _ ⟨s, interior_subset (s := K) hs, rfl⟩).trans (hα₀ s)
  refine nonempty_frameAt_of_isOpen V sq (α := α) (β := F.chartSymmCLM b₀)
    (O := {a | (α a).IsInvertible} \ m '' (g ⁻¹' interior K)ᶜ) (N := interior K)
    ((isOpen_setOf_isInvertible hαc).sdiff <|
      hm.isClosedMap _ (isOpen_interior.preimage g.hom.continuous).isClosed_compl)
    isOpen_interior (fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ⟨?_, ?_⟩⟩) (fun a ha ↦ ha.1)
    (fun b hb ↦ isInvertible_chartSymmCLM (hKU (interior_subset hb)))
    (fun k ↦ (hαc k).continuousOn)
    (fun k ↦ (F.continuousOn_mk_chartSymmCLM_const b₀ _).mono (interior_subset.trans hKU))
    (fun s hs v ↦ ?_) (.inr ⟨b₀, mem_interior_iff_mem_nhds.2 hK, rfl⟩)
  · by_contra h
    exact hs.2 ⟨s, h, rfl⟩
  · rw [mem_ofPred_eq, hαs s hs]
    have hF := isInvertible_chartSymmCLM (hKU (interior_subset hs))
    exact ContinuousLinearMap.IsInvertible.comp
      ⟨(φ.finiteRankAtlasFiberEquiv s).symm, φ.coe_finiteRankAtlasFiberEquiv_symm s⟩ hF
  · rintro ⟨s', hs', h⟩
    exact hs' (hm.injective h ▸ hs)
  · rw [hαs s hs]
    exact (congrArg (φ.hom.fiberMap s) (φ.inv.fiberCLM_apply s _)).trans
      (φ.finiteRankAtlas_fiberMap_inv_hom_id_apply s _)

/-- **Existence of clutched bundles.** Let `X` be the pushout of `m : S ⟶ A` and `g : S ⟶ B`, where
`m` is a closed embedding, `A` is normal and paracompact and `B` is regular. Then for real or
complex bundles `E` over `A` and `F` over `B` and an isomorphism `φ` of their pullbacks to `S`,
there is a bundle over `X` whose pullbacks to `A` and `B` are isomorphic to `E` and `F`, compatibly
with `φ`. -/
theorem essSurj_patchingFunctor_of_isPushout [NormalSpace A] [ParacompactSpace A] [RegularSpace B]
    (sq : IsPushout m g i j) (hm : IsClosedEmbedding m) :
    (CategoricalPullback.patchingFunctor
      (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq)).EssSurj where
  mem_essImage P := by
    obtain ⟨E, F, φ⟩ := P
    obtain ⟨V⟩ := nonempty_fiberData (φ := φ) sq hm.injective
    have hP (z : X) : Nonempty (FrameAt V z) := by
      obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ :=
        (TopCat.range_union_range_of_isPushout sq).symm ▸ Set.mem_univ z
      · by_cases ha : a ∈ range m
        · obtain ⟨s, rfl⟩ := ha
          exact sq.w_apply s ▸ nonempty_frameAt_inr V sq hm (g s)
        · exact nonempty_frameAt_inl V sq hm ha
      · exact nonempty_frameAt_inr V sq hm b
    let P (z : X) : FrameAt V z := (hP z).some
    let L := localFrames V sq P
    have hA (z k) := (continuousOn_iff_continuous_domRestrict.1 ((P z).continuousOn_inl k)).congr
      fun a ↦ congrArg (fun w ↦ (⟨a, (V.inl a).symm w⟩ : TotalSpace Unit E.Fiber))
        (localFrames_frame_apply V sq P z ⟨i a, a.property⟩ _).symm
    have hB (z k) := (continuousOn_iff_continuous_domRestrict.1 ((P z).continuousOn_inr k)).congr
      fun b ↦ congrArg (fun w ↦ (⟨b, (V.inr b).symm w⟩ : TotalSpace Unit F.Fiber))
        (localFrames_frame_apply V sq P z ⟨j b, b.property⟩ _).symm
    let l := L.pullbackIso i.hom V.inl hA
    let r := L.pullbackIso j.hom V.inr hB
    have hlr : pullbackMap m.hom l.inv ≫
        (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq).hom.app L.atlas =
          φ.hom ≫ pullbackMap g.hom r.inv := by
      refine (pullbackMap_comp_hom_app_eq_iff sq.toCommSq.hom_comp_eq).2 fun s v ↦ ?_
      have hl := L.fiberMap_pullbackIso_inv i.hom V.inl hA (m s) v
      have hr := L.fiberMap_pullbackIso_inv j.hom V.inr hB (g s) (φ.hom.fiberMap s v)
      -- Both sides are the vector of the family `V` identified with `v`.
      exact (congrArg (TotalSpace.mk (i (m s))) hl).trans <|
        (congrArg (fun p : Σ x, Fin (V.rank x) → 𝕜 ↦ (⟨p.1, (L.fiberEquiv p.1).symm p.2⟩ :
          TotalSpace Unit L.atlas.Fiber)) (V.condition s v)).trans
            (congrArg (TotalSpace.mk (j (g s))) hr).symm
    exact ⟨L.atlas, ⟨(CategoricalPullback.mkIso l.symm r.symm hlr).symm⟩⟩

variable (𝕜) in
/-- **Clutching.** Let `X` be the pushout of `m : S ⟶ A` and `g : S ⟶ B`, where `m` is a closed
embedding, `A` is normal and paracompact and `B` is regular. Then real or complex bundles over `X`
are equivalent to clutching data: triples of a bundle over `A`, a bundle over `B` and an isomorphism
of their pullbacks to `S`. The inverse functor sends a clutching datum `(E, F, φ)` to the clutched
bundle. Its pullbacks to `A` and `B` are `E` and `F`, by `clutchingInverseCompPullbackInlIso` and
`clutchingInverseCompPullbackInrIso`, compatibly with `φ`. -/
noncomputable def clutchingEquivalence [NormalSpace A] [ParacompactSpace A]
    [RegularSpace B] (sq : IsPushout m g i j) (hm : IsClosedEmbedding m) :
    FiniteRankAtlas 𝕜 X ≌ (pullbackFunctor 𝕜 m.hom) ⊡ (pullbackFunctor 𝕜 g.hom) :=
  have : (CategoricalPullback.patchingFunctor
      (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq)).IsEquivalence :=
    { faithful := faithful_patchingFunctor_of_isPushout sq
      full := full_patchingFunctor_of_isPushout sq
      essSurj := essSurj_patchingFunctor_of_isPushout sq hm }
  (CategoricalPullback.patchingFunctor
    (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq)).asEquivalence

/-- The clutching equivalence sends a bundle over the pushout to its pullbacks to the two sides. -/
@[simp] theorem clutchingEquivalence_functor [NormalSpace A] [ParacompactSpace A] [RegularSpace B]
    (sq : IsPushout m g i j) (hm : IsClosedEmbedding m) :
    (clutchingEquivalence 𝕜 sq hm).functor =
      CategoricalPullback.patchingFunctor
        (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq) := (rfl)

/-- The clutching equivalence is additive, and hence so is its inverse: clutching sends direct sums
of clutching data to direct sums of bundles. -/
instance additive_clutchingEquivalence_functor [NormalSpace A] [ParacompactSpace A] [RegularSpace B]
    (sq : IsPushout m g i j) (hm : IsClosedEmbedding m) :
    (clutchingEquivalence 𝕜 sq hm).functor.Additive := by
  rw [clutchingEquivalence_functor]
  -- The patching functor followed by a projection is by definition the pullback functor along `i`
  -- or `j`.
  have : (CategoricalPullback.patchingFunctor (pullbackFunctorCompIsoOfCommSq 𝕜
      sq.toCommSq.hom_comp_eq) ⋙ CategoricalPullback.π₁ _ _).Additive :=
    inferInstanceAs (pullbackFunctor 𝕜 i.hom).Additive
  have : (CategoricalPullback.patchingFunctor (pullbackFunctorCompIsoOfCommSq 𝕜
      sq.toCommSq.hom_comp_eq) ⋙ CategoricalPullback.π₂ _ _).Additive :=
    inferInstanceAs (pullbackFunctor 𝕜 j.hom).Additive
  exact Functor.additive_of_comp_π₁_of_comp_π₂ _

variable (𝕜) in
/-- The pullback to `A` of the bundle clutched from `(E, F, φ)` is `E`, naturally in the datum. -/
noncomputable def clutchingInverseCompPullbackInlIso [NormalSpace A] [ParacompactSpace A]
    [RegularSpace B] (sq : IsPushout m g i j) (hm : IsClosedEmbedding m) :
    (clutchingEquivalence 𝕜 sq hm).inverse ⋙ pullbackFunctor 𝕜 i.hom ≅
      CategoricalPullback.π₁ (pullbackFunctor 𝕜 m.hom) (pullbackFunctor 𝕜 g.hom) :=
  -- The functor of `clutchingEquivalence` followed by this projection is by definition the pullback
  -- along `i` (`clutchingEquivalence_functor`, `CategoricalPullback.patchingFunctor`).
  Functor.isoWhiskerRight (clutchingEquivalence 𝕜 sq hm).counitIso (CategoricalPullback.π₁ _ _)

variable (𝕜) in
/-- The pullback to `B` of the bundle clutched from `(E, F, φ)` is `F`, naturally in the datum. -/
noncomputable def clutchingInverseCompPullbackInrIso [NormalSpace A] [ParacompactSpace A]
    [RegularSpace B] (sq : IsPushout m g i j) (hm : IsClosedEmbedding m) :
    (clutchingEquivalence 𝕜 sq hm).inverse ⋙ pullbackFunctor 𝕜 j.hom ≅
      CategoricalPullback.π₂ (pullbackFunctor 𝕜 m.hom) (pullbackFunctor 𝕜 g.hom) :=
  -- The functor of `clutchingEquivalence` followed by this projection is by definition the pullback
  -- along `j` (`clutchingEquivalence_functor`, `CategoricalPullback.patchingFunctor`).
  Functor.isoWhiskerRight (clutchingEquivalence 𝕜 sq hm).counitIso (CategoricalPullback.π₂ _ _)

/-- Over the attaching space, the identifications of the pullbacks of the clutched bundle with the
two given bundles differ by the given isomorphism. -/
theorem pullbackMap_clutchingInverseCompPullbackInlIso_hom_app_comp [NormalSpace A]
    [ParacompactSpace A] [RegularSpace B] (sq : IsPushout m g i j) (hm : IsClosedEmbedding m)
    (P : (pullbackFunctor 𝕜 m.hom) ⊡ (pullbackFunctor 𝕜 g.hom)) :
    pullbackMap m.hom ((clutchingInverseCompPullbackInlIso 𝕜 sq hm).hom.app P) ≫ P.iso.hom =
      (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq).hom.app
          ((clutchingEquivalence 𝕜 sq hm).inverse.obj P) ≫
        pullbackMap g.hom ((clutchingInverseCompPullbackInrIso 𝕜 sq hm).hom.app P) :=
  -- The two isomorphisms are by definition the components of the counit.
  ((clutchingEquivalence 𝕜 sq hm).counit.app P).w

/-- Over the attaching space, the inverse identifications of the two given bundles with the
pullbacks of the clutched bundle differ by the given isomorphism. By
`pullbackMap_comp_hom_app_eq_iff`, this describes the gluing on the vectors of the bundles. -/
theorem pullbackMap_clutchingInverseCompPullbackInlIso_inv_app_comp [NormalSpace A]
    [ParacompactSpace A] [RegularSpace B] (sq : IsPushout m g i j) (hm : IsClosedEmbedding m)
    (P : (pullbackFunctor 𝕜 m.hom) ⊡ (pullbackFunctor 𝕜 g.hom)) :
    pullbackMap m.hom ((clutchingInverseCompPullbackInlIso 𝕜 sq hm).inv.app P) ≫
        (pullbackFunctorCompIsoOfCommSq 𝕜 sq.toCommSq.hom_comp_eq).hom.app
          ((clutchingEquivalence 𝕜 sq hm).inverse.obj P) =
      P.iso.hom ≫ pullbackMap g.hom ((clutchingInverseCompPullbackInrIso 𝕜 sq hm).inv.app P) :=
  -- The two isomorphisms are by definition the components of the counit.
  ((clutchingEquivalence 𝕜 sq hm).counitInv.app P).w

end RCLike

end TauCeti.FiniteRankAtlas
