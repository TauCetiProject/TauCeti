/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Category.TopCat.Pushout
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Chart

/-!
# Clutching vector bundles over a pushout

Let `X` be the pushout of two maps `m : S ⟶ A` and `g : S ⟶ B`, for instance a space covered by two
closed subsets `A` and `B` with intersection `S`
(`CategoryTheory.IsPushout.of_isClosedEmbedding_of_range_union_range`), such as a sphere covered by
two discs or a suspension covered by two cones, or a quotient `X = A / S`, where `B` is a point. Let
`E` and `F` be vector bundles over `A` and `B`, and let `φ` be an isomorphism of their pullbacks to
`S`. A *clutching* of `E` and `F` along `φ` (`TauCeti.FiniteRankAtlas.Clutching`) is a bundle over
`X` together with isomorphisms of its pullbacks to `A` and `B` with `E` and `F` which differ over
`S` by `φ`.

Bundle maps over `X` are glued from bundle maps over `A` and `B` that agree over `S`. It follows
that clutching is functorial in `E`, `F` and `φ` (`Clutching.map`), that the clutched bundle is
unique up to a unique isomorphism compatible with the identifications (`Clutching.uniqueIso`), and
that a change of `E` and `F` by isomorphisms, such as a change of trivializations, does not change
the clutched bundle up to isomorphism (`Clutching.mapIso`). Every bundle over `X` is clutched from
its pullbacks to `A` and `B` (`Clutching.ofBundle`).

## Main declarations

* `FiniteRankAtlas.continuousOn_inverse_comp_of_isPushout`: the transition between two frames over
  `X` is continuous if the frames are continuous over the two sides.
* `FiniteRankAtlas.exists_hom_of_isPushout`, `FiniteRankAtlas.hom_ext_of_isPushout`: bundle maps
  over a pushout are glued from bundle maps over the two sides.
* `FiniteRankAtlas.Clutching`: bundles clutched along an isomorphism over the attaching space.
* `FiniteRankAtlas.Clutching.map`: functoriality of clutching.
* `FiniteRankAtlas.Clutching.mapIso`, `FiniteRankAtlas.Clutching.uniqueIso`: changes of
  trivialization, and uniqueness.
* `FiniteRankAtlas.Clutching.ofBundle`: every bundle is clutched from its pullbacks.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter I, §3.
-/

public section

open Bundle CategoryTheory Topology

namespace TauCeti.FiniteRankAtlas

universe u v w

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B}
  {i : A ⟶ X} {j : B ⟶ X}

/-- **Continuity of transitions over a pushout.** Let `V` be a family of topological vector spaces
over the corner of a pushout square whose pullbacks to the two sides are identified with the fibres
of bundles `E` and `F`, and let `f` and `f'` be families of operators from coordinate spaces to `V`
which over an open set `U` are continuous when read in `E` and in `F`. If `f'` is invertible over
`U`, then the operators `(f' x)⁻¹ ∘ f x` between coordinate spaces are continuous on `U`. -/
theorem continuousOn_inverse_comp_of_isPushout (sq : IsPushout m g i j) {V : X → Type w}
    [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
    {E : FiniteRankAtlas 𝕜 A} {F : FiniteRankAtlas 𝕜 B} (eA : ∀ a, E.Fiber a ≃L[𝕜] V (i a))
    (eB : ∀ b, F.Fiber b ≃L[𝕜] V (j b)) {ι κ : Type*} [Finite ι] [DecidableEq ι]
    [DecidableEq κ] {f : ∀ x, (ι → 𝕜) →L[𝕜] V x} {f' : ∀ x, (κ → 𝕜) →L[𝕜] V x} {U : Set X}
    (hU : IsOpen U) (hinv : ∀ x ∈ U, (f' x).IsInvertible)
    (hfA : ∀ k, ContinuousOn (fun a ↦
      (⟨a, (eA a).symm (f (i a) (Pi.single k 1))⟩ : TotalSpace Unit E.Fiber)) (i ⁻¹' U))
    (hfB : ∀ k, ContinuousOn (fun b ↦
      (⟨b, (eB b).symm (f (j b) (Pi.single k 1))⟩ : TotalSpace Unit F.Fiber)) (j ⁻¹' U))
    (hfA' : ∀ k, ContinuousOn (fun a ↦
      (⟨a, (eA a).symm (f' (i a) (Pi.single k 1))⟩ : TotalSpace Unit E.Fiber)) (i ⁻¹' U))
    (hfB' : ∀ k, ContinuousOn (fun b ↦
      (⟨b, (eB b).symm (f' (j b) (Pi.single k 1))⟩ : TotalSpace Unit F.Fiber)) (j ⁻¹' U)) :
    ContinuousOn (fun x ↦ (f' x).inverse.comp (f x)) U := by
  -- On each side, compare with the transition between the frames of `E` or `F`.
  have key {Y : Type u} [TopologicalSpace Y] {C : FiniteRankAtlas 𝕜 Y} {p : Y → X}
      (hp : Continuous p) (e : ∀ y, C.Fiber y ≃L[𝕜] V (p y))
      (hf : ∀ k, ContinuousOn (fun y ↦
        (⟨y, (e y).symm (f (p y) (Pi.single k 1))⟩ : TotalSpace Unit C.Fiber)) (p ⁻¹' U))
      (hf' : ∀ k, ContinuousOn (fun y ↦
        (⟨y, (e y).symm (f' (p y) (Pi.single k 1))⟩ : TotalSpace Unit C.Fiber)) (p ⁻¹' U))
      (y : Y) (hy : p y ∈ U) : ContinuousAt (fun y ↦ (f' (p y)).inverse.comp (f (p y))) y := by
    have hn := (hU.preimage hp).mem_nhds hy
    have he (y : Y) : ((e y).symm : V (p y) →L[𝕜] C.Fiber y).IsInvertible := ⟨_, rfl⟩
    refine (continuousAt_inverse_comp (b := id)
      (φ := fun y ↦ ((e y).symm : V (p y) →L[𝕜] C.Fiber y).comp (f (p y)))
      (ψ := fun y ↦ ((e y).symm : V (p y) →L[𝕜] C.Fiber y).comp (f' (p y)))
      (fun k ↦ (hf k).continuousAt hn) (fun k ↦ (hf' k).continuousAt hn)
      ((he y).comp (hinv _ hy))).congr (.of_forall fun y ↦ ?_)
    exact (he y).inverse_comp_comp_comp _ _
  refine ((TopCat.isQuotientMap_sumElim_of_isPushout sq).continuousOn_isOpen_iff hU).2
    fun p hp ↦ ContinuousAt.continuousWithinAt ?_
  rcases p with a | b
  · exact IsOpenEmbedding.inl.continuousAt_iff.1 (key i.hom.continuous eA hfA hfA' a hp)
  · exact IsOpenEmbedding.inr.continuousAt_iff.1 (key j.hom.continuous eB hfB hfB' b hp)

section Hom

variable {D D' : FiniteRankAtlas 𝕜 X}

/-- Bundle maps over the corner of a pushout square agree as soon as their pullbacks to the two
sides agree. -/
theorem hom_ext_of_isPushout (sq : IsPushout m g i j) {u v : D ⟶ D'}
    (hi : pullbackMap i.hom u = pullbackMap i.hom v)
    (hj : pullbackMap j.hom u = pullbackMap j.hom v) : u = v := by
  refine hom_ext fun x ↦ ?_
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ :=
    (TopCat.range_union_range_of_isPushout sq).symm ▸ Set.mem_univ x
  · exact (fiberMap_pullbackMap i.hom u a).symm.trans <|
      (congrArg (Hom.fiberMap · a) hi).trans (fiberMap_pullbackMap i.hom v a)
  · exact (fiberMap_pullbackMap j.hom u b).symm.trans <|
      (congrArg (Hom.fiberMap · b) hj).trans (fiberMap_pullbackMap j.hom v b)

/-- **Bundle maps over a pushout.** Let `D` and `D'` be bundles over the corner of a pushout square.
Bundle maps between their pullbacks to the two sides that agree over the attaching space come from a
bundle map `D ⟶ D'`. -/
theorem exists_hom_of_isPushout (sq : IsPushout m g i j)
    (α : D.pullback i.hom ⟶ D'.pullback i.hom) (β : D.pullback j.hom ⟶ D'.pullback j.hom)
    (h : ∀ s v w, (⟨i (m s), v⟩ : TotalSpace Unit D.Fiber) = ⟨j (g s), w⟩ →
      (⟨i (m s), α.fiberMap (m s) v⟩ : TotalSpace Unit D'.Fiber) =
        ⟨j (g s), β.fiberMap (g s) w⟩) :
    ∃ u : D ⟶ D', pullbackMap i.hom u = α ∧ pullbackMap j.hom u = β := by
  have heq {x y : X} (hxy : x = y) (T : D.Fiber x →ₗ[𝕜] D'.Fiber x)
      (T' : D.Fiber y →ₗ[𝕜] D'.Fiber y)
      (hT : ∀ v w, (⟨x, v⟩ : TotalSpace Unit D.Fiber) = ⟨y, w⟩ →
        (⟨x, T v⟩ : TotalSpace Unit D'.Fiber) = ⟨y, T' w⟩) : T ≍ T' := by
    subst hxy
    exact heq_of_eq (LinearMap.ext fun v ↦ (TotalSpace.mk_inj (E := D'.Fiber)).1 (hT v v rfl))
  obtain ⟨φ, hα, hβ⟩ := sq.exists_forall_eq_of_heq (T := fun x ↦ D.Fiber x →ₗ[𝕜] D'.Fiber x)
    (fun a ↦ α.fiberMap a) (fun b ↦ β.fiberMap b) fun s ↦ heq (sq.w_apply s) _ _ (h s)
  let Φ (x : X) : D.Fiber x →L[𝕜] D'.Fiber x := ⟨φ x, LinearMap.continuous_on_pi _⟩
  refine ⟨⟨φ, (continuous_totalSpaceMap_iff (φ := Φ)).2 fun z ↦ ?_⟩,
    hom_ext fun a ↦ (fiberMap_pullbackMap _ _ a).trans (hα a),
    hom_ext fun b ↦ (fiberMap_pullbackMap _ _ b).trans (hβ b)⟩
  let U := D.chartBaseSet z ∩ D'.chartBaseSet z
  have hU : IsOpen U := (D.isOpen_chartBaseSet z).inter (D'.isOpen_chartBaseSet z)
  have hz : U ∈ 𝓝 z := hU.mem_nhds ⟨D.mem_chartBaseSet_self z, D'.mem_chartBaseSet_self z⟩
  -- On each side, the image under `φ` of the frame of `D` at `z` is a continuous section.
  have key {Y : Type u} [TopologicalSpace Y] (p : C(Y, X)) (γ : D.pullback p ⟶ D'.pullback p)
      (hγ : ∀ y, φ (p y) = γ.fiberMap y) (k) : ContinuousOn (fun y ↦
        (⟨y, φ (p y) (D.chartSymmCLM z (p y) (Pi.single k 1))⟩ :
          TotalSpace Unit (D'.pullback p).Fiber)) (p ⁻¹' U) :=
    (γ.continuous_totalSpaceMap.comp_continuousOn
      ((D.continuousOn_mk_pullback_chartSymmCLM p z (Pi.single k 1)).mono
        (Set.preimage_mono Set.inter_subset_left))).congr
          fun y _ ↦ congrArg (TotalSpace.mk y) (LinearMap.congr_fun (hγ y) _)
  have hT := continuousOn_inverse_comp_of_isPushout sq (V := D'.Fiber)
    (E := D'.pullback i.hom) (F := D'.pullback j.hom) (fun a ↦ .refl 𝕜 _) (fun b ↦ .refl 𝕜 _)
    (f := fun x ↦ (Φ x).comp (D.chartSymmCLM z x)) (f' := fun x ↦ D'.chartSymmCLM z x) hU
    (fun x hx ↦ isInvertible_chartSymmCLM hx.2) (key i.hom α hα) (key j.hom β hβ)
    (fun k ↦ (D'.continuousOn_mk_pullback_chartSymmCLM i.hom z _).mono
      (Set.preimage_mono Set.inter_subset_right))
    (fun k ↦ (D'.continuousOn_mk_pullback_chartSymmCLM j.hom z _).mono
      (Set.preimage_mono Set.inter_subset_right))
  refine ⟨_, hT.continuousAt hz, ?_⟩
  filter_upwards [hz] with x hx
  rw [ContinuousLinearMap.inverse_eq (chartSymmCLM_comp_chartCLM hx.2)
    (chartCLM_comp_chartSymmCLM hx.2), ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, chartSymmCLM_comp_chartCLM hx.1, ContinuousLinearMap.comp_id]

end Hom

variable {E E' E'' : FiniteRankAtlas 𝕜 A} {F F' F'' : FiniteRankAtlas 𝕜 B}
  {φ : E.pullback m.hom ≅ F.pullback g.hom} {φ' : E'.pullback m.hom ≅ F'.pullback g.hom}
  {φ'' : E''.pullback m.hom ≅ F''.pullback g.hom}

/-- The two pullbacks of a bundle over the corner of a commutative square to the attaching space
are isomorphic, by the identity on every fibre. -/
def pullbackIsoOfCommSq (h : m ≫ i = g ≫ j) (D : FiniteRankAtlas 𝕜 X) :
    (D.pullback i.hom).pullback m.hom ≅ (D.pullback j.hom).pullback g.hom :=
  eqToIso (congrArg (fun f : S ⟶ X ↦ D.pullback f.hom) h)

/-- A vector of the pullback of a bundle along the first way round a commutative square is the same
vector of the bundle as its image under `pullbackIsoOfCommSq`. -/
theorem mk_fiberMap_pullbackIsoOfCommSq_hom (h : m ≫ i = g ≫ j) (D : FiniteRankAtlas 𝕜 X) (s : S)
    (v : D.Fiber (i (m s))) :
    (⟨j (g s), (pullbackIsoOfCommSq h D).hom.fiberMap s v⟩ : TotalSpace Unit D.Fiber) =
      ⟨i (m s), v⟩ := by
  have key {f f' : S ⟶ X} (hf : f = f') (v : D.Fiber (f s)) :
      (⟨f' s, (eqToHom (congrArg (fun f : S ⟶ X ↦ D.pullback f.hom) hf)).fiberMap s v⟩ :
        TotalSpace Unit D.Fiber) = ⟨f s, v⟩ := by
    subst hf
    rw [eqToHom_refl, fiberMap_id]
    exact congrArg (TotalSpace.mk (f s)) (LinearMap.id_apply v)
  exact key h v

/-- If isomorphisms `α` and `β` carry `φ` to `φ'`, then their inverses carry `φ'` to `φ`. -/
theorem pullbackMap_inv_comp_eq_comp_pullbackMap_inv (α : E ≅ E') (β : F ≅ F')
    (h : pullbackMap m.hom α.hom ≫ φ'.hom = φ.hom ≫ pullbackMap g.hom β.hom) :
    pullbackMap m.hom α.inv ≫ φ.hom = φ'.hom ≫ pullbackMap g.hom β.inv := by
  have h' : φ.hom = pullbackMap m.hom α.hom ≫ φ'.hom ≫ pullbackMap g.hom β.inv := by
    rw [reassoc_of% h, ← pullbackMap_comp, β.hom_inv_id, pullbackMap_id, Category.comp_id]
  rw [h', ← Category.assoc, ← pullbackMap_comp, α.inv_hom_id, pullbackMap_id, Category.id_comp]

variable (i j φ) in
/-- Let `S ⟶ A` and `S ⟶ B` be the two attaching maps of a commutative square with corner `X`. A
*clutching* of a bundle `E` over `A` and a bundle `F` over `B` along an isomorphism `φ` of their
pullbacks to `S` is a bundle over `X` whose pullbacks to `A` and `B` are `E` and `F`, identified
over `S` by `φ`. -/
structure Clutching where
  /-- The clutched bundle. -/
  bundle : FiniteRankAtlas 𝕜 X
  /-- The pullback of the clutched bundle to the first side is the first bundle. -/
  inl : bundle.pullback i.hom ≅ E
  /-- The pullback of the clutched bundle to the second side is the second bundle. -/
  inr : bundle.pullback j.hom ≅ F
  /-- A vector of `E` over the attaching space is identified with its image under `φ`. -/
  condition : ∀ (s : S) (v : E.Fiber (m s)),
    (⟨i (m s), inl.inv.fiberMap (m s) v⟩ : TotalSpace Unit bundle.Fiber) =
      ⟨j (g s), inr.inv.fiberMap (g s) (φ.hom.fiberMap s v)⟩

namespace Clutching

/-- Vectors of the pullbacks of a clutched bundle to the two sides that are the same vector of the
clutched bundle correspond to each other under the clutching isomorphism. -/
theorem fiberMap_inl_eq (G : Clutching i j φ) (s : S) {v : G.bundle.Fiber (i (m s))}
    {w : G.bundle.Fiber (j (g s))}
    (h : (⟨i (m s), v⟩ : TotalSpace Unit G.bundle.Fiber) = ⟨j (g s), w⟩) :
    φ.hom.fiberMap s (G.inl.hom.fiberMap (m s) v) = G.inr.hom.fiberMap (g s) w := by
  have hv := G.condition s (G.inl.hom.fiberMap (m s) v)
  have hl (v : (G.bundle.pullback i.hom).Fiber (m s)) :
      G.inl.inv.fiberMap (m s) (G.inl.hom.fiberMap (m s) v) = v := by
    simpa only [Iso.finiteRankAtlasFiberEquiv_symm_apply, Iso.finiteRankAtlasFiberEquiv_apply]
      using (G.inl.finiteRankAtlasFiberEquiv (m s)).symm_apply_apply v
  have hr (w : F.Fiber (g s)) : G.inr.hom.fiberMap (g s) (G.inr.inv.fiberMap (g s) w) = w := by
    simpa only [Iso.finiteRankAtlasFiberEquiv_symm_apply, Iso.finiteRankAtlasFiberEquiv_apply]
      using (G.inr.finiteRankAtlasFiberEquiv (g s)).apply_symm_apply w
  have hv' := congrArg (TotalSpace.mk (F := Unit) (E := G.bundle.Fiber) (i (m s))) (hl v)
  obtain rfl := (TotalSpace.mk_inj (E := G.bundle.Fiber)).1 (h.symm.trans (hv'.symm.trans hv))
  exact (hr _).symm

section Map

variable (sq : IsPushout m g i j) (G : Clutching i j φ) (G' : Clutching i j φ')
  (G'' : Clutching i j φ'')

include sq in
private theorem exists_map (α : E ⟶ E') (β : F ⟶ F')
    (h : pullbackMap m.hom α ≫ φ'.hom = φ.hom ≫ pullbackMap g.hom β) :
    ∃ u : G.bundle ⟶ G'.bundle, pullbackMap i.hom u = G.inl.hom ≫ α ≫ G'.inl.inv ∧
      pullbackMap j.hom u = G.inr.hom ≫ β ≫ G'.inr.inv := by
  refine exists_hom_of_isPushout sq _ _ fun s v w hvw ↦ ?_
  have hs := LinearMap.congr_fun (congrArg (Hom.fiberMap · s) h) (G.inl.hom.fiberMap (m s) v)
  simp only [fiberMap_comp, fiberMap_pullbackMap] at hs ⊢
  exact (G'.condition s _).trans <| congrArg (fun w ↦ (⟨j (g s), G'.inr.inv.fiberMap (g s) w⟩ :
    TotalSpace Unit G'.bundle.Fiber)) <|
      hs.trans (congrArg (β.fiberMap (g s)) (G.fiberMap_inl_eq s hvw))

/-- **Functoriality of clutching.** Bundle maps `α : E ⟶ E'` and `β : F ⟶ F'` that commute with the
clutching isomorphisms over the attaching space induce a bundle map of the clutched bundles. It is
the unique one that is `α` and `β` on the two sides (`Clutching.eq_map`). -/
noncomputable def map (α : E ⟶ E') (β : F ⟶ F')
    (h : pullbackMap m.hom α ≫ φ'.hom = φ.hom ≫ pullbackMap g.hom β) : G.bundle ⟶ G'.bundle :=
  (exists_map sq G G' α β h).choose

variable (α : E ⟶ E') (β : F ⟶ F')
  (h : pullbackMap m.hom α ≫ φ'.hom = φ.hom ≫ pullbackMap g.hom β)

/-- On the first side, the map of clutched bundles induced by `α` and `β` is `α`. -/
@[simp] theorem pullbackMap_inl_map :
    pullbackMap i.hom (map sq G G' α β h) = G.inl.hom ≫ α ≫ G'.inl.inv :=
  (exists_map sq G G' α β h).choose_spec.1

/-- On the second side, the map of clutched bundles induced by `α` and `β` is `β`. -/
@[simp] theorem pullbackMap_inr_map :
    pullbackMap j.hom (map sq G G' α β h) = G.inr.hom ≫ β ≫ G'.inr.inv :=
  (exists_map sq G G' α β h).choose_spec.2

/-- The map of clutched bundles induced by `α` and `β` is determined by its pullbacks to the two
sides. -/
theorem eq_map {u : G.bundle ⟶ G'.bundle}
    (hi : pullbackMap i.hom u = G.inl.hom ≫ α ≫ G'.inl.inv)
    (hj : pullbackMap j.hom u = G.inr.hom ≫ β ≫ G'.inr.inv) : u = map sq G G' α β h :=
  hom_ext_of_isPushout sq (hi.trans (pullbackMap_inl_map ..).symm)
    (hj.trans (pullbackMap_inr_map ..).symm)

/-- Clutching sends identities to the identity. -/
@[simp] theorem map_id :
    map sq G G (𝟙 E) (𝟙 F) (by simp only [pullbackMap_id, Category.id_comp, Category.comp_id]) =
      𝟙 G.bundle :=
  (eq_map _ _ _ _ _ _ (by simp) (by simp)).symm

/-- Clutching is compatible with composition. -/
@[reassoc (attr := simp)] theorem map_comp_map (α' : E' ⟶ E'') (β' : F' ⟶ F'')
    (h' : pullbackMap m.hom α' ≫ φ''.hom = φ'.hom ≫ pullbackMap g.hom β') :
    map sq G G' α β h ≫ map sq G' G'' α' β' h' =
      map sq G G'' (α ≫ α') (β ≫ β') (by
        rw [pullbackMap_comp, pullbackMap_comp, Category.assoc, h', reassoc_of% h]) :=
  eq_map _ _ _ _ _ _ (by simp) (by simp)

end Map

section Iso

variable (sq : IsPushout m g i j) (G : Clutching i j φ) (G' : Clutching i j φ')

/-- **Changes of trivialization.** Isomorphisms `α : E ≅ E'` and `β : F ≅ F'` that carry the
clutching isomorphism `φ` to `φ'` induce an isomorphism of the clutched bundles. -/
noncomputable def mapIso (α : E ≅ E') (β : F ≅ F')
    (h : pullbackMap m.hom α.hom ≫ φ'.hom = φ.hom ≫ pullbackMap g.hom β.hom) :
    G.bundle ≅ G'.bundle where
  hom := map sq G G' α.hom β.hom h
  inv := map sq G' G α.inv β.inv (pullbackMap_inv_comp_eq_comp_pullbackMap_inv α β h)
  hom_inv_id := by simp
  inv_hom_id := by simp

@[simp] theorem mapIso_hom (α : E ≅ E') (β : F ≅ F') (h) :
    (mapIso sq G G' α β h).hom = map sq G G' α.hom β.hom h := (rfl)

@[simp] theorem mapIso_inv (α : E ≅ E') (β : F ≅ F') (h) :
    (mapIso sq G G' α β h).inv =
      map sq G' G α.inv β.inv (pullbackMap_inv_comp_eq_comp_pullbackMap_inv α β h) := (rfl)

/-- **Uniqueness of clutching.** Two clutchings of the same bundles along the same isomorphism are
isomorphic, compatibly with their identifications with `E` and `F`. -/
noncomputable def uniqueIso (G₁ G₂ : Clutching i j φ) : G₁.bundle ≅ G₂.bundle :=
  mapIso sq G₁ G₂ (Iso.refl E) (Iso.refl F) (by simp)

@[simp] theorem pullbackMap_inl_uniqueIso_hom (G₁ G₂ : Clutching i j φ) :
    pullbackMap i.hom (uniqueIso sq G₁ G₂).hom = G₁.inl.hom ≫ G₂.inl.inv := by
  simp [uniqueIso]

@[simp] theorem pullbackMap_inr_uniqueIso_hom (G₁ G₂ : Clutching i j φ) :
    pullbackMap j.hom (uniqueIso sq G₁ G₂).hom = G₁.inr.hom ≫ G₂.inr.inv := by
  simp [uniqueIso]

@[simp] theorem uniqueIso_inv (G₁ G₂ : Clutching i j φ) :
    (uniqueIso sq G₁ G₂).inv = (uniqueIso sq G₂ G₁).hom := by
  simp [uniqueIso]

end Iso

section OfBundle

/-- Every bundle over the corner of a commutative square is clutched from its pullbacks to the two
sides. -/
@[expose, simps]
def ofBundle (h : m ≫ i = g ≫ j) (D : FiniteRankAtlas 𝕜 X) :
    Clutching i j (pullbackIsoOfCommSq h D) where
  bundle := D
  inl := Iso.refl _
  inr := Iso.refl _
  condition s v := (mk_fiberMap_pullbackIsoOfCommSq_hom h D s v).symm

end OfBundle

end Clutching

end TauCeti.FiniteRankAtlas
