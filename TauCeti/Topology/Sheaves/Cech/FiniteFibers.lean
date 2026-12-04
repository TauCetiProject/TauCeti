/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Products.Fibers
public import TauCeti.Topology.Sheaves.Cech.Functoriality
public import TauCeti.Topology.Sheaves.SheafCondition.EqualizerProducts

/-!
# Čech cohomology of a direct image along a closed map with finite fibres

Let `f : X ⟶ Y` be a closed map with finite fibres from a Hausdorff space, for instance a proper
map with finite fibres (`IsProperMap.isClosedMap`), and let `Q` be a sheaf on `X`. Pullback along
`f` (`TopCat.Hom.cechCohomologyPullback`) is then an isomorphism `Hⁿ(Y, f_* Q) ≅ Hⁿ(X, Q)` of
open-cover Čech cohomology in every degree
(`TopCat.Hom.isIso_cechCohomologyPullback_of_isClosedMap_of_finite_fibers`,
`TauCeti.Topology.cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers`). This is the
non-compactly-supported part of Pardon's Lemma A.4.8; its compactly supported version is not
covered here. The quotient map of a finite group action is such a map, which is how Čech cohomology
of a quotient is compared with the invariant cohomology upstairs.

The inverse-image cover `f⁻¹ U` of a cover `U` of `Y` need not refine a given cover `V` of `X`,
since a member `f⁻¹(U y)` contains the whole fibre over `y`. It does so after splitting:

* **Splitting a cover.** Given a point-neighborhood cover `V` of `X`, separate the finitely many
  points `x` of each fibre `f⁻¹(y)` by pairwise disjoint open neighbourhoods `G y x ⊆ V x`. As `f`
  is closed, `y` has an open neighbourhood `U y` whose inverse image lies in the union of the
  `G y x`. The opens `f⁻¹(U y) ∩ G y x`, indexed by the pairs `(y, x)` with `f x = y`, refine `V`,
  and over each `y` they are pairwise disjoint with union `f⁻¹(U y)`.
* **Disjoint splittings do not change the Čech complex.** If a family `W` refines a family `U`
  through a map whose members over each `U i` are pairwise disjoint and cover it, then for a sheaf
  the refinement map of Čech complexes is an isomorphism
  (`TauCeti.Topology.isIso_cechComplexMap_of_pairwise_disjoint`): every finite intersection of
  members of `U` is the disjoint union of the corresponding intersections of members of `W`, so its
  sections are their product (`TopCat.Sheaf.isIso_pi_lift_map_of_pairwise_disjoint`).

Composing the pullback `Č(U, f_* Q) ≅ Č(f⁻¹ U, Q)` with the inverse of such a refinement gives,
for every cover of `X`, a map from its Čech cohomology to that of `f_* Q`. Any two splittings
have a common refinement, and all refinement maps induce the same map on cohomology, so these
maps are independent of the splitting and assemble to the inverse of the pullback. This
construction of the inverse, with one leg per point-neighborhood cover glued by
`TauCeti.CategoryTheory.cechCohomologyDesc`, follows the proof of
`TopCat.Hom.isIso_cechCohomologyPullback_of_isInducing_of_isClosed_range` in
`TauCeti.Topology.Sheaves.Cech.ClosedEmbedding`.

Finiteness of the fibres and the Hausdorff property are used only to separate the points of a
fibre. The sheaf condition cannot be dropped: for the fold map of two points onto one point and a
presheaf with `Q(X) = 0` but nonzero sections over each point, `Q` and `f_* Q` have different
degree zero Čech cohomology.

## Main results

* `TauCeti.Topology.isIso_cechComplexMap_of_pairwise_disjoint`: a refinement which splits each
  member into pairwise disjoint pieces induces an isomorphism of Čech complexes of a sheaf.
* `TopCat.Hom.isIso_cechCohomologyPullback_of_isClosedMap_of_finite_fibers`: for a closed map with
  finite fibres from a Hausdorff space, a sheaf `Q` and an isomorphism `P ≅ f_* Q`, the pullback
  `Hⁿ(Y, P) ⟶ Hⁿ(X, Q)` is an isomorphism.
* `TauCeti.Topology.cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers`: the isomorphism
  `Hⁿ(Y, f_* Q) ≅ Hⁿ(X, Q)`, natural in `Q`
  (`TauCeti.Topology.cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers_naturality`).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, arXiv:1309.2370v6, Appendix A,
  Lemma A.4.8.
* The Stacks Project, Cohomology of Sheaves, §20.15 (tag 09UY), for refinement maps of Čech
  complexes.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite _root_.Topology
open TauCeti.CategoryTheory TauCeti.Topology

universe u v w

variable {A : Type v} [Category.{w} A] [Preadditive A] [HasProducts.{u} A] {X Y : TopCat.{u}}

namespace TauCeti.Topology

/-- **Disjoint splittings induce isomorphisms of Čech complexes.** Let `φ` be a morphism from a
family of opens `W` to a family `U` such that, over each `U i`, the members `W k` with
`φ.f k = i` are pairwise disjoint and cover `U i`. Then for a sheaf `F` the map of Čech complexes
`Č(U, F) ⟶ Č(W, F)` induced by `φ` is an isomorphism. -/
theorem isIso_cechComplexMap_of_pairwise_disjoint (F : X.Sheaf A) {ι κ : Type u}
    {U : ι → Opens X} {W : κ → Opens X} (φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ U)
    (hdisj : ∀ k k', φ.f k = φ.f k' → k ≠ k' → Disjoint (W k) (W k'))
    (hcov : ∀ i, U i ≤ ⨆ k : {k // φ.f k = i}, W k.val) :
    IsIso (cechComplexMap F.obj φ) := by
  have (n : ℕ) : IsIso ((cechComplexMap F.obj φ).f n) := by
    -- in degree `n` the map regroups the factors indexed by `a : Fin (n + 1) → κ` along `φ.f ∘ ·`
    have e : (cechComplexMap F.obj φ).f n =
        Pi.map' (f := fun b : Fin (n + 1) → ι ↦ F.obj.obj (op (∏ᶜ fun j ↦ U (b j))))
          (g := fun a : Fin (n + 1) → κ ↦ F.obj.obj (op (∏ᶜ fun j ↦ W (a j))))
          (fun a : Fin (n + 1) → κ ↦ φ.f ∘ a)
          (fun a ↦ F.obj.map (Limits.Pi.map fun j ↦ φ.φ (a j)).op) :=
      Pi.hom_ext _ _ fun a ↦ (cechComplexMap_f_π F.obj φ n a).trans (by symm; apply Pi.map'_comp_π)
    rw [e]
    refine Pi.isIso_map'_of_isIso_lift _ _ fun b ↦ ?_
    have hle (a : {a : Fin (n + 1) → κ // φ.f ∘ a = b}) :
        (∏ᶜ fun j ↦ W (a.val j)) ≤ ∏ᶜ fun j ↦ U (b j) := by
      obtain ⟨a, rfl⟩ := a
      exact (Limits.Pi.map fun j ↦ φ.φ (a j)).le
    have e' : (Pi.lift fun a : {a : Fin (n + 1) → κ // φ.f ∘ a = b} ↦
        eqToHom (congrArg (fun b ↦ F.obj.obj (op (∏ᶜ fun j ↦ U (b j)))) a.property.symm) ≫
          F.obj.map (Limits.Pi.map fun j ↦ φ.φ (a.val j)).op) =
        Pi.lift fun a ↦ F.obj.map (homOfLE (hle a)).op := by
      refine Pi.hom_ext _ _ fun ⟨a, ha⟩ ↦ ?_
      subst ha
      simp only [Pi.lift_comp_π, eqToHom_refl, Category.id_comp]
      -- any two inclusions of opens agree
      exact congrArg (fun g ↦ F.obj.map (Quiver.Hom.op g)) (Subsingleton.elim _ _)
    rw [e']
    refine TopCat.Sheaf.isIso_pi_lift_map_of_pairwise_disjoint F ?_ hle ?_
    · -- two tuples over `b` differ in some coordinate, where their members are disjoint
      rintro ⟨a, ha⟩ ⟨a', ha'⟩ hne
      obtain ⟨j, hj⟩ := Function.ne_iff.1 fun h ↦ hne (Subtype.ext h)
      refine (hdisj (a j) (a' j) ?_ hj).mono (Pi.π _ j).le (Pi.π _ j).le
      exact (congrFun ha j).trans (congrFun ha' j).symm
    · -- a point of `U (b 0) ∩ ⋯ ∩ U (b n)` lies in some member over each `U (b j)`
      intro x hx
      have hx' : ∀ j, ∃ k : {k // φ.f k = b j}, x ∈ W k.val := fun j ↦
        Opens.mem_iSup.1 (hcov (b j) ((Pi.π (fun l ↦ U (b l)) j).le hx))
      choose k hk using hx'
      refine Opens.mem_iSup.2 ⟨⟨fun j ↦ (k j).val, funext fun j ↦ (k j).property⟩, ?_⟩
      -- the finite infimum of the members is their intersection, and lies in their product
      refine (Pi.lift fun j ↦ homOfLE (iInf_le (fun l ↦ W (k l).val) j)).le ?_
      rw [← SetLike.mem_coe, Opens.coe_iInf]
      exact Set.mem_iInter.2 hk
  exact HomologicalComplex.Hom.isIso_of_components _

end TauCeti.Topology

namespace TopCat.Hom

variable {f : X ⟶ Y}

/-- **Refinements commute with pullback on cohomology.** Let `r` refine a family `U₂` of opens of
`Y` to a family `U₁`, and let `a` and `b` refine `f⁻¹ U₁` and `f⁻¹ U₂` by the same family `W`. Then
pulling back along `f` and refining by `a` agrees on cohomology with refining by `r`, pulling back
and refining by `b`, since `a` and `b ≫ f⁻¹ r` are homotopic refinements. -/
private theorem homologyMap_cechComplexPullback_comp_cechComplexMap [CategoryWithHomology A]
    (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) {ν₁ ν₂ κ : Type u} {U₁ : ν₁ → Opens Y}
    {U₂ : ν₂ → Opens Y} {W : κ → Opens X} (r : FormalCoproduct.mk _ U₂ ⟶ FormalCoproduct.mk _ U₁)
    (a : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U₁ i))
    (b : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U₂ i)) :
    HomologicalComplex.homologyMap (cechComplexPullback f U₁ α ≫ cechComplexMap Q a) n =
      HomologicalComplex.homologyMap
        (cechComplexMap P r ≫ cechComplexPullback f U₂ α ≫ cechComplexMap Q b) n := by
  rw [cechComplexMap_comp_cechComplexPullback_assoc, ← cechComplexMap_comp]
  exact ((cechComplexMapHomotopy Q a (b ≫ comapRefinement f r)).compLeft _).homologyMap_eq n

/-- A splitting of the inverse image of an open cover of `Y`, refining a family `T` of opens of
`X`: a family `W` refining `T`, together with a refinement of `f⁻¹ U` by `W` whose members over
each `f⁻¹(U i)` are pairwise disjoint and cover it. -/
private structure FiberSplitting (f : X ⟶ Y) {τ : Type u} (T : τ → Opens X) where
  /-- The index type of the cover of `Y`. -/
  I : Type u
  /-- The cover of `Y`. -/
  U : I → Opens Y
  isOpenCover : IsOpenCover U
  /-- The index type of the splitting. -/
  K : Type u
  /-- The splitting. -/
  W : K → Opens X
  /-- The splitting refines `T`. -/
  toFamily : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ T
  /-- The splitting refines the inverse image of the cover of `Y`. -/
  split : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U i)
  disjoint : ∀ k k', split.f k = split.f k' → k ≠ k' → Disjoint (W k) (W k')
  cover : ∀ i, (Opens.map f).obj (U i) ≤ ⨆ k : {k // split.f k = i}, W k.val

namespace FiberSplitting

variable {τ τ' : Type u} {T : τ → Opens X} {T' : τ' → Opens X}

/-- A splitting of the inverse image of a cover is a cover. -/
private theorem isOpenCover_W (D : FiberSplitting f T) : IsOpenCover D.W := by
  refine IsOpenCover.mk (top_unique fun x _ ↦ ?_)
  obtain ⟨i, hi⟩ := D.isOpenCover.exists_mem (f x)
  obtain ⟨k, hk⟩ := Opens.mem_iSup.1 (D.cover i hi)
  exact Opens.mem_iSup.2 ⟨k.val, hk⟩

/-- A splitting refining `T` refines every family that `T` refines. -/
private def comp (D : FiberSplitting f T) (g : FormalCoproduct.mk _ T ⟶ FormalCoproduct.mk _ T') :
    FiberSplitting f T' where
  __ := D
  toFamily := D.toFamily ≫ g

/-- The composite splitting refines `T'` through `T`. -/
private theorem comp_toFamily (D : FiberSplitting f T)
    (g : FormalCoproduct.mk _ T ⟶ FormalCoproduct.mk _ T') : (D.comp g).toFamily = D.toFamily ≫ g :=
  rfl

/-- The map of Čech complexes `Č(U, P) ⟶ Č(W, Q)`: pullback to `f⁻¹ U`, followed by the
refinement to the splitting. -/
private def comparison (D : FiberSplitting f T) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) :
    (cechComplexFunctor D.U).obj P ⟶ (cechComplexFunctor D.W).obj Q :=
  cechComplexPullback f D.U α ≫ cechComplexMap Q D.split

/-- For a sheaf, the comparison map of a splitting is an isomorphism. -/
private theorem isIso_comparison (D : FiberSplitting f T) {P : Y.Presheaf A} {Q : X.Presheaf A}
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) [IsIso α] (hQ : Q.IsSheaf) :
    IsIso (D.comparison α) := by
  have := isIso_cechComplexMap_of_pairwise_disjoint ⟨Q, hQ⟩ D.split D.disjoint D.cover
  rw [comparison]
  infer_instance

/-- The inverse image of the cover of `Y` of a splitting is a cover of `X`. -/
private theorem isOpenCover_comap (D : FiberSplitting f T) :
    IsOpenCover fun i ↦ (Opens.map f).obj (D.U i) :=
  D.isOpenCover.comap f.hom

/-- **Splittings exist.** If `f` is a closed map with finite fibres from a Hausdorff space, then
for every open cover `T` of `X` and every point-neighborhood cover `U₀` of `Y` there is a splitting
refining `T` whose cover of `Y` refines `U₀`. -/
private theorem exists_fiberSplitting [T2Space X] (hf : IsClosedMap f)
    (hfin : ∀ y, (f ⁻¹' {y}).Finite) (hT : IsOpenCover T) (U₀ : PointOpenCover Y) :
    ∃ D : FiberSplitting f T, Nonempty (FormalCoproduct.mk _ D.U ⟶ U₀.toFormalCoproduct) := by
  obtain ⟨V, ⟨ψ⟩⟩ := PointOpenCover.exists_refinement T hT
  -- separate the points of each fibre by pairwise disjoint open neighbourhoods inside `V`
  choose G hG hGd using fun y ↦ (hfin y).t2_separation
  let G' : Y → X → Opens X := fun y x ↦ V.opens x ⊓ ⟨G y x, (hG y x).2⟩
  -- the union of the neighbourhoods of the points of the fibre over `y`
  let N : Y → Set X := fun y ↦ ⋃ x ∈ f ⁻¹' {y}, (G' y x : Set X)
  have hN (y : Y) : IsOpen (N y) := isOpen_biUnion fun x _ ↦ (G' y x).isOpen
  -- the points of `Y` whose fibre lies in `N y`, an open neighbourhood of `y` as `f` is closed
  let O : Y → Opens Y := fun y ↦ ⟨(f '' (N y)ᶜ)ᶜ, (hf _ (hN y).isClosed_compl).isOpen_compl⟩
  have hyO (y : Y) : y ∈ O y := by
    rintro ⟨z, hz, hzy⟩
    exact hz (Set.mem_biUnion (x := z) hzy ⟨V.mem_opens z, (hG y z).1⟩)
  have hON {y : Y} {z : X} (hz : f z ∈ O y) : z ∈ N y := by
    by_contra h
    exact hz ⟨z, h, rfl⟩
  let U : PointOpenCover Y := ⟨fun y ↦ U₀.opens y ⊓ O y, fun y ↦ ⟨U₀.mem_opens y, hyO y⟩⟩
  refine ⟨⟨Y, U.opens, U.isOpenCover, Σ y : Y, {x : X // f x = y},
    fun p ↦ (Opens.map f).obj (U.opens p.1) ⊓ G' p.1 p.2.val,
    ⟨fun p ↦ p.2.val, fun p ↦ homOfLE (inf_le_right.trans inf_le_left)⟩ ≫ ψ,
    ⟨Sigma.fst, fun p ↦ homOfLE inf_le_left⟩, ?_, ?_⟩, ⟨⟨id, fun y ↦ homOfLE inf_le_left⟩⟩⟩
  · rintro ⟨y, x, hx⟩ ⟨y', x', hx'⟩ (rfl : y = y') hne
    have hxx : x ≠ x' := fun h ↦ hne (by subst h; rfl)
    refine Disjoint.mono inf_le_right inf_le_right (Disjoint.mono inf_le_right inf_le_right ?_)
    exact disjoint_iff_inf_le.2 fun z hz ↦ ((hGd y hx hx' hxx).le_bot ⟨hz.1, hz.2⟩).elim
  · intro y z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hON hz.2)
    exact Opens.mem_iSup.2 ⟨⟨⟨y, x, hx⟩, rfl⟩, hz, hzx⟩

/-- Any two splittings refining `T` have a common refinement refining `T`. -/
private theorem exists_common_refinement [T2Space X] (hf : IsClosedMap f)
    (hfin : ∀ y, (f ⁻¹' {y}).Finite) (D₁ D₂ : FiberSplitting f T) :
    ∃ D : FiberSplitting f T,
      Nonempty (FormalCoproduct.mk _ D.U ⟶ FormalCoproduct.mk _ D₁.U) ∧
      Nonempty (FormalCoproduct.mk _ D.W ⟶ FormalCoproduct.mk _ D₁.W) ∧
      Nonempty (FormalCoproduct.mk _ D.U ⟶ FormalCoproduct.mk _ D₂.U) ∧
      Nonempty (FormalCoproduct.mk _ D.W ⟶ FormalCoproduct.mk _ D₂.W) := by
  -- the pairwise intersections of the two splittings, and of the two covers of `Y`
  let S : D₁.K × D₂.K → Opens X := fun k ↦ D₁.W k.1 ⊓ D₂.W k.2
  have hS : IsOpenCover S := by
    refine IsOpenCover.mk (top_unique fun x _ ↦ ?_)
    obtain ⟨k₁, h₁⟩ := D₁.isOpenCover_W.exists_mem x
    obtain ⟨k₂, h₂⟩ := D₂.isOpenCover_W.exists_mem x
    exact Opens.mem_iSup.2 ⟨(k₁, k₂), h₁, h₂⟩
  let R : D₁.I × D₂.I → Opens Y := fun i ↦ D₁.U i.1 ⊓ D₂.U i.2
  have hR : IsOpenCover R := by
    refine IsOpenCover.mk (top_unique fun y _ ↦ ?_)
    obtain ⟨i₁, h₁⟩ := D₁.isOpenCover.exists_mem y
    obtain ⟨i₂, h₂⟩ := D₂.isOpenCover.exists_mem y
    exact Opens.mem_iSup.2 ⟨(i₁, i₂), h₁, h₂⟩
  obtain ⟨U₀, ⟨ρ⟩⟩ := PointOpenCover.exists_refinement R hR
  obtain ⟨D, ⟨r⟩⟩ := exists_fiberSplitting hf hfin hS U₀
  let s₁ : FormalCoproduct.mk _ S ⟶ FormalCoproduct.mk _ D₁.W :=
    ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩
  let s₂ : FormalCoproduct.mk _ S ⟶ FormalCoproduct.mk _ D₂.W :=
    ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩
  let r₁ : FormalCoproduct.mk _ R ⟶ FormalCoproduct.mk _ D₁.U :=
    ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩
  let r₂ : FormalCoproduct.mk _ R ⟶ FormalCoproduct.mk _ D₂.U :=
    ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩
  exact ⟨D.comp (s₁ ≫ D₁.toFamily), ⟨r ≫ ρ ≫ r₁⟩, ⟨D.toFamily ≫ s₁⟩, ⟨r ≫ ρ ≫ r₂⟩,
    ⟨D.toFamily ≫ s₂⟩⟩

variable [CategoryWithHomology A] (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
  (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) [IsIso α] (hQ : Q.IsSheaf)
  [HasColimitsOfShape (PointOpenCover Y) A]

/-- The map from the cohomology of `Č(T, Q)` to the Čech cohomology of `P` given by a splitting:
refine to the splitting, invert its comparison map, and map to the Čech cohomology of `Y`. -/
private def leg (D : FiberSplitting f T) :
    ((cechComplexFunctor T).obj Q).homology n ⟶ (TauCeti.Topology.cechCohomology Y A n).obj P :=
  haveI := D.isIso_comparison α hQ
  HomologicalComplex.homologyMap (cechComplexMap Q D.toFamily) n ≫
    inv (HomologicalComplex.homologyMap (D.comparison α) n) ≫
      (TauCeti.Topology.toCechCohomology A n D.U D.isOpenCover).app P

/-- Refining before `leg` is `leg` of the composite splitting. -/
private theorem homologyMap_cechComplexMap_comp_leg (D : FiberSplitting f T)
    (g : FormalCoproduct.mk _ T ⟶ FormalCoproduct.mk _ T') :
    HomologicalComplex.homologyMap (cechComplexMap Q g) n ≫ D.leg n α hQ =
      (D.comp g).leg n α hQ := by
  rw [leg, leg, ← HomologicalComplex.homologyMap_comp_assoc, ← cechComplexMap_comp, comp_toFamily]
  -- the remaining data of `D.comp g` (the covers, `split` and hence the comparison map) are
  -- those of `D` by definition
  rfl

/-- `leg` does not change when passing to a splitting refining both the cover of `Y` and the
splitting; no compatibility of the refinement maps is needed. -/
private theorem leg_eq_of_hom (D D' : FiberSplitting f T)
    (r : FormalCoproduct.mk _ D'.U ⟶ FormalCoproduct.mk _ D.U)
    (t : FormalCoproduct.mk _ D'.W ⟶ FormalCoproduct.mk _ D.W) :
    D.leg n α hQ = D'.leg n α hQ := by
  have := D.isIso_comparison α hQ
  have := D'.isIso_comparison α hQ
  -- the comparison maps commute with the refinements, up to the homotopy between the two
  -- refinements of `f⁻¹ U` by the splitting `W'`
  have key : HomologicalComplex.homologyMap (D.comparison α) n ≫
      HomologicalComplex.homologyMap (cechComplexMap Q t) n =
      HomologicalComplex.homologyMap (cechComplexMap P r) n ≫
        HomologicalComplex.homologyMap (D'.comparison α) n := by
    simp only [comparison, ← HomologicalComplex.homologyMap_comp, Category.assoc,
      ← cechComplexMap_comp]
    exact homologyMap_cechComplexPullback_comp_cechComplexMap n α r (t ≫ D.split) D'.split
  have key' : inv (HomologicalComplex.homologyMap (D.comparison α) n) ≫
      HomologicalComplex.homologyMap (cechComplexMap P r) n =
      HomologicalComplex.homologyMap (cechComplexMap Q t) n ≫
        inv (HomologicalComplex.homologyMap (D'.comparison α) n) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, key]
  rw [leg, leg, ← homologyMap_cechComplexMap_comp_toCechCohomology_app A n r D.isOpenCover
      D'.isOpenCover P, reassoc_of% key', ← HomologicalComplex.homologyMap_comp_assoc,
    ← cechComplexMap_comp, (cechComplexMapHomotopy Q (t ≫ D.toFamily) D'.toFamily).homologyMap_eq n]

/-- `leg` is independent of the splitting. -/
private theorem leg_eq [T2Space X] (hf : IsClosedMap f) (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (D₁ D₂ : FiberSplitting f T) : D₁.leg n α hQ = D₂.leg n α hQ := by
  obtain ⟨D, ⟨r₁⟩, ⟨t₁⟩, ⟨r₂⟩, ⟨t₂⟩⟩ := exists_common_refinement hf hfin D₁ D₂
  exact (leg_eq_of_hom n α hQ D₁ D r₁ t₁).trans (leg_eq_of_hom n α hQ D₂ D r₂ t₂).symm

/-- Pulling back after `leg` recovers the structure map of the cover `T`. -/
private theorem leg_comp_cechCohomologyPullback [HasColimitsOfShape (PointOpenCover X) A]
    (D : FiberSplitting f T) (hT : IsOpenCover T) :
    D.leg n α hQ ≫ cechCohomologyPullback f n α =
      (TauCeti.Topology.toCechCohomology A n T hT).app Q := by
  have := D.isIso_comparison α hQ
  rw [leg, Category.assoc, Category.assoc, toCechCohomology_app_comp_cechCohomologyPullback,
    ← homologyMap_cechComplexMap_comp_toCechCohomology_app A n D.split D.isOpenCover_comap
      D.isOpenCover_W Q, ← HomologicalComplex.homologyMap_comp_assoc, ← comparison,
    IsIso.inv_hom_id_assoc, homologyMap_cechComplexMap_comp_toCechCohomology_app]

/-- `leg` after pulling back a class of a cover `U'` of `Y` refined by the splitting, through a
refinement of `f⁻¹ U'` by `T`, recovers the structure map of `U'`. -/
private theorem homologyMap_cechComplexPullback_comp_leg (D : FiberSplitting f T) {ν : Type u}
    {U' : ν → Opens Y} (hU' : IsOpenCover U')
    (r : FormalCoproduct.mk _ D.U ⟶ FormalCoproduct.mk _ U')
    (ψ : FormalCoproduct.mk _ T ⟶ FormalCoproduct.mk _ fun i ↦ (Opens.map f).obj (U' i)) :
    HomologicalComplex.homologyMap (cechComplexPullback f U' α) n ≫
        HomologicalComplex.homologyMap (cechComplexMap Q ψ) n ≫ D.leg n α hQ =
      (TauCeti.Topology.toCechCohomology A n U' hU').app P := by
  have := D.isIso_comparison α hQ
  have key : HomologicalComplex.homologyMap (cechComplexPullback f U' α) n ≫
      HomologicalComplex.homologyMap (cechComplexMap Q ψ) n ≫
        HomologicalComplex.homologyMap (cechComplexMap Q D.toFamily) n =
      HomologicalComplex.homologyMap (cechComplexMap P r) n ≫
        HomologicalComplex.homologyMap (D.comparison α) n := by
    simp only [comparison, ← HomologicalComplex.homologyMap_comp, ← cechComplexMap_comp]
    exact homologyMap_cechComplexPullback_comp_cechComplexMap n α r (D.toFamily ≫ ψ) D.split
  rw [leg, ← homologyMap_cechComplexMap_comp_toCechCohomology_app A n r hU' D.isOpenCover P,
    reassoc_of% key, IsIso.hom_inv_id_assoc]

end FiberSplitting

variable [CategoryWithHomology A] (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
  (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) [IsIso α] (hQ : Q.IsSheaf) [T2Space X]
  (hf : IsClosedMap f) (hfin : ∀ y, (f ⁻¹' {y}).Finite)
  [HasColimitsOfShape (PointOpenCover Y) A]

/-- The candidate inverse of the pullback on the cohomology of a point-neighborhood cover `V` of
`X`: `leg` of a chosen splitting refining `V`. -/
private def finiteFibersLeg (V : PointOpenCover X) :
    ((cechComplexFunctor V.opens).obj Q).homology n ⟶
      (TauCeti.Topology.cechCohomology Y A n).obj P :=
  (FiberSplitting.exists_fiberSplitting hf hfin V.isOpenCover default).choose.leg n α hQ

/-- `finiteFibersLeg` may be computed with any splitting refining `V`. -/
private theorem finiteFibersLeg_eq (V : PointOpenCover X) (D : FiberSplitting f V.opens) :
    finiteFibersLeg n α hQ hf hfin V = D.leg n α hQ :=
  FiberSplitting.leg_eq n α hQ hf hfin _ _

/-- The legs `finiteFibersLeg` are compatible with refinement. -/
private theorem homologyMap_cechComplexMap_comp_finiteFibersLeg {V V' : PointOpenCover X}
    (φ : V'.toFormalCoproduct ⟶ V.toFormalCoproduct) :
    HomologicalComplex.homologyMap (cechComplexMap Q φ) n ≫ finiteFibersLeg n α hQ hf hfin V' =
      finiteFibersLeg n α hQ hf hfin V := by
  rw [finiteFibersLeg_eq n α hQ hf hfin V'
      (FiberSplitting.exists_fiberSplitting hf hfin V'.isOpenCover default).choose,
    FiberSplitting.homologyMap_cechComplexMap_comp_leg, finiteFibersLeg_eq]

variable [HasColimitsOfShape (PointOpenCover X) A]

/-- The inverse of the pullback along a closed map with finite fibres, assembled from
`finiteFibersLeg`. -/
private def finiteFibersInv :
    (TauCeti.Topology.cechCohomology X A n).obj Q ⟶
      (TauCeti.Topology.cechCohomology Y A n).obj P :=
  cechCohomologyDesc PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n
    (finiteFibersLeg n α hQ hf hfin) fun _ _ _ φ ↦
      homologyMap_cechComplexMap_comp_finiteFibersLeg n α hQ hf hfin φ

@[reassoc]
private theorem toCechCohomology_app_comp_finiteFibersInv (V : PointOpenCover X) :
    (TauCeti.Topology.toCechCohomology A n V.opens V.isOpenCover).app Q ≫
        finiteFibersInv n α hQ hf hfin = finiteFibersLeg n α hQ hf hfin V := by
  rw [toCechCohomology_opens]
  exact cechCohomologyι_app_cechCohomologyDesc _ _ n _ _ V

/-- Pulling back after `finiteFibersInv` is the identity on the Čech cohomology of `X`. -/
private theorem finiteFibersInv_comp_cechCohomologyPullback :
    finiteFibersInv n α hQ hf hfin ≫ cechCohomologyPullback f n α = 𝟙 _ := by
  ext V
  rw [← toCechCohomology_opens]
  refine (toCechCohomology_app_comp_finiteFibersInv_assoc n α hQ hf hfin V _).trans ?_
  rw [finiteFibersLeg, FiberSplitting.leg_comp_cechCohomologyPullback n α hQ _ V.isOpenCover]
  exact (Category.comp_id _).symm

/-- `finiteFibersInv` after pulling back is the identity on the Čech cohomology of `Y`: compute
`finiteFibersInv` on a cover of `X` refining `f⁻¹ U` with a splitting whose cover of `Y` refines
`U`. -/
private theorem cechCohomologyPullback_comp_finiteFibersInv :
    cechCohomologyPullback f n α ≫ finiteFibersInv n α hQ hf hfin = 𝟙 _ := by
  ext U
  -- state the cover proof of the inverse-image family for `Opens.map`, as the complex is
  have hU : IsOpenCover fun y ↦ (Opens.map f).obj (U.opens y) := U.isOpenCover.comap f.hom
  obtain ⟨V, ⟨ψ⟩⟩ := PointOpenCover.exists_refinement _ hU
  obtain ⟨D, ⟨r⟩⟩ := FiberSplitting.exists_fiberSplitting hf hfin V.isOpenCover U
  have h : (TauCeti.Topology.toCechCohomology A n U.opens U.isOpenCover).app P ≫
      cechCohomologyPullback f n α ≫ finiteFibersInv n α hQ hf hfin =
      (TauCeti.Topology.toCechCohomology A n U.opens U.isOpenCover).app P := by
    rw [toCechCohomology_app_comp_cechCohomologyPullback_assoc,
      ← homologyMap_cechComplexMap_comp_toCechCohomology_app A n ψ hU V.isOpenCover Q,
      Category.assoc, toCechCohomology_app_comp_finiteFibersInv,
      finiteFibersLeg_eq n α hQ hf hfin V D,
      FiberSplitting.homologyMap_cechComplexPullback_comp_leg n α hQ D U.isOpenCover r ψ]
  rw [← toCechCohomology_opens]
  exact h.trans (Category.comp_id _).symm

include hQ hf hfin in
/-- **Pullback along a closed map with finite fibres is an isomorphism on Čech cohomology**
(Pardon, Lemma A.4.8, without compact supports). Let `f : X ⟶ Y` be a closed map with finite
fibres from a Hausdorff space, for instance a proper map with finite fibres
(`IsProperMap.isClosedMap`), let `Q` be a sheaf on `X`, and let the coefficient morphism
`P ⟶ f_* Q` be an isomorphism. Then pullback `Hⁿ(Y, P) ⟶ Hⁿ(X, Q)` is an isomorphism. -/
theorem isIso_cechCohomologyPullback_of_isClosedMap_of_finite_fibers :
    IsIso (cechCohomologyPullback f n α) :=
  ⟨finiteFibersInv n α hQ hf hfin, cechCohomologyPullback_comp_finiteFibersInv n α hQ hf hfin,
    finiteFibersInv_comp_cechCohomologyPullback n α hQ hf hfin⟩

end TopCat.Hom

namespace TauCeti.Topology

variable [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A]
  [HasColimitsOfShape (PointOpenCover Y) A] {f : X ⟶ Y} [T2Space X] (hf : IsClosedMap f)
  (hfin : ∀ y, (f ⁻¹' {y}).Finite) (n : ℕ) (Q : X.Sheaf A)

include hf hfin in
/-- **Čech cohomology of a direct image along a closed map with finite fibres** (Pardon,
Lemma A.4.8, without compact supports). For a closed map `f` with finite fibres from a Hausdorff
space, for instance a proper map with finite fibres, and a sheaf `Q` on `X`, the Čech cohomology
of `f_* Q` on `Y` is the Čech cohomology of `Q` on `X`, by pullback along `f`. -/
def cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers :
    (cechCohomology Y A n).obj ((TopCat.Presheaf.pushforward A f).obj Q.obj) ≅
      (cechCohomology X A n).obj Q.obj :=
  have := TopCat.Hom.isIso_cechCohomologyPullback_of_isClosedMap_of_finite_fibers n
    (𝟙 ((TopCat.Presheaf.pushforward A f).obj Q.obj)) Q.property hf hfin
  asIso (TopCat.Hom.cechCohomologyPullback f n (𝟙 _))

/-- The isomorphism `Hⁿ(Y, f_* Q) ≅ Hⁿ(X, Q)` is pullback along `f`. -/
@[simp]
theorem cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers_hom :
    (cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers hf hfin n Q).hom =
      TopCat.Hom.cechCohomologyPullback f n (𝟙 _) :=
  (rfl)

/-- The isomorphism `Hⁿ(Y, f_* Q) ≅ Hⁿ(X, Q)` is natural in the sheaf `Q`. -/
@[reassoc]
theorem cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers_naturality {Q' : X.Sheaf A}
    (γ : Q ⟶ Q') :
    (cechCohomology Y A n).map ((TopCat.Presheaf.pushforward A f).map γ.hom) ≫
        (cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers hf hfin n Q').hom =
      (cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers hf hfin n Q).hom ≫
        (cechCohomology X A n).map γ.hom := by
  rw [cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers_hom,
    cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers_hom]
  exact TopCat.Hom.cechCohomologyPullback_naturality f n (𝟙 _) (𝟙 _) _ γ.hom (by simp)

end TauCeti.Topology
