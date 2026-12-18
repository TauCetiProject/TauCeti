/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Products.Fibers
public import TauCeti.Topology.Sheaves.Cech.Splitting
public import TauCeti.Topology.Sheaves.SheafCondition.EqualizerProducts
import TauCeti.Topology.Sets.OpenCover

/-!
# Čech cohomology of a direct image along a closed map with finite fibres

Let `f : X ⟶ Y` be a closed map with finite fibres from a Hausdorff space, for instance a proper
map with finite fibres (`IsProperMap.isClosedMap`), and let `Q` be a sheaf on `X`. Pullback along
`f` (`TopCat.Hom.cechCohomologyPullback`) is then an isomorphism `Hⁿ(Y, f_* Q) ≅ Hⁿ(X, Q)` of
open-cover Čech cohomology in every degree
(`TopCat.Hom.isIso_cechCohomologyPullback_of_isClosedMap_of_finite_fibers`,
`TauCeti.Topology.cechCohomologyPushforwardIsoOfIsClosedMapOfFiniteFibers`). This is the
non-compactly-supported part of Pardon's Lemma A.4.8; for its compactly supported version see
`TauCeti.Topology.compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers`
(in `TauCeti.Topology.Sheaves.Cech.Supports.Pullback`). The quotient map of a finite group action
is such a map, which is how Čech cohomology of a quotient is compared with the invariant
cohomology upstairs.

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
  (`TopCat.Sheaf.isIso_cechComplexMap_of_pairwise_disjoint`): every finite intersection of
  members of `U` is the disjoint union of the corresponding intersections of members of `W`, so its
  sections are their product (`TopCat.Sheaf.isIso_pi_lift_map_of_pairwise_disjoint`).

So the pullback `Č(U, f_* Q) ≅ Č(f⁻¹ U, Q)` followed by such a refinement is an isomorphism of
Čech complexes: a splitting in the sense of `TopCat.Hom.CechPullbackSplitting`. Splittings refining
every cover of `X`, with covers refining every cover of `Y`, make pullback an isomorphism on Čech
cohomology (`TopCat.Hom.isIso_cechCohomologyPullback_of_forall_exists_splitting`).

Finiteness of the fibres and the Hausdorff property are used only to separate the points of a
fibre. The sheaf condition cannot be dropped: for the fold map of two points onto one point and a
presheaf with `Q(X) = Q(∅) = 0` but nonzero sections over each point, `Q` and `f_* Q` have
different degree zero Čech cohomology.

## Main results

* `TopCat.Sheaf.isIso_cechComplexMap_of_pairwise_disjoint`: a refinement which splits each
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

namespace TopCat.Sheaf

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
    refine isIso_pi_lift_map_of_pairwise_disjoint F ?_ hle ?_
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

end TopCat.Sheaf

namespace TopCat.Hom

variable {f : X ⟶ Y} {P : Y.Presheaf A} {Q : X.Presheaf A}

/-- **Splittings exist.** If `f` is a closed map with finite fibres from a Hausdorff space, then
for every open cover `T` of `X` and every point-neighborhood cover `U₀` of `Y` there is a
splitting refining `T` whose cover of `Y` refines `U₀`: the inverse image of the cover of `Y`,
split into pairwise disjoint pieces over each member. -/
private theorem exists_splitting_of_isClosedMap
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) [IsIso α] (hQ : Q.IsSheaf) [T2Space X]
    (hf : IsClosedMap f) (hfin : ∀ y, (f ⁻¹' {y}).Finite) {τ : Type u} (T : τ → Opens X)
    (hT : IsOpenCover T) (U₀ : PointOpenCover Y) :
    ∃ D : CechPullbackSplitting α T,
      Nonempty (FormalCoproduct.mk _ D.U ⟶ U₀.toFormalCoproduct) := by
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
  let W : (Σ y : Y, {x : X // f x = y}) → Opens X :=
    fun p ↦ (Opens.map f).obj (U.opens p.1) ⊓ G' p.1 p.2.val
  let split : FormalCoproduct.mk _ W ⟶
      FormalCoproduct.mk _ fun y ↦ (Opens.map f).obj (U.opens y) :=
    ⟨Sigma.fst, fun p ↦ homOfLE inf_le_left⟩
  have hdisj (k k' : Σ y : Y, {x : X // f x = y}) (h : split.f k = split.f k') (hne : k ≠ k') :
      Disjoint (W k) (W k') := by
    obtain ⟨y, x, hx⟩ := k
    obtain ⟨y', x', hx'⟩ := k'
    obtain rfl : y = y' := h
    have hxx : x ≠ x' := fun h ↦ hne (by subst h; rfl)
    refine Disjoint.mono inf_le_right inf_le_right (Disjoint.mono inf_le_right inf_le_right ?_)
    exact disjoint_iff_inf_le.2 fun z hz ↦ ((hGd y hx hx' hxx).le_bot ⟨hz.1, hz.2⟩).elim
  have hcov (y : Y) : (Opens.map f).obj (U.opens y) ≤
      ⨆ k : {k // split.f k = y}, W k.val := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hON hz.2)
    exact Opens.mem_iSup.2 ⟨⟨⟨y, x, hx⟩, rfl⟩, hz, hzx⟩
  have hWcov : IsOpenCover W := IsOpenCover.of_forall_exists_mem fun x ↦
    have ⟨k, hk⟩ := Opens.mem_iSup.1 (hcov (f x) (U.mem_opens (f x)))
    ⟨k.val, hk⟩
  have := TopCat.Sheaf.isIso_cechComplexMap_of_pairwise_disjoint ⟨Q, hQ⟩ split hdisj hcov
  exact ⟨⟨Y, U.opens, U.isOpenCover, _, W, hWcov,
    ⟨fun p ↦ p.2.val, fun p ↦ homOfLE (inf_le_right.trans inf_le_left)⟩ ≫ ψ, split,
    inferInstance⟩, ⟨PointOpenCover.homOfOpensLE (V := U) fun _ ↦ inf_le_left⟩⟩

/-- **Pullback along a closed map with finite fibres is an isomorphism on Čech cohomology**
(Pardon, Lemma A.4.8, without compact supports). Let `f : X ⟶ Y` be a closed map with finite
fibres from a Hausdorff space, for instance a proper map with finite fibres
(`IsProperMap.isClosedMap`), let `Q` be a sheaf on `X`, and let the coefficient morphism
`P ⟶ f_* Q` be an isomorphism. Then pullback `Hⁿ(Y, P) ⟶ Hⁿ(X, Q)` is an isomorphism. -/
theorem isIso_cechCohomologyPullback_of_isClosedMap_of_finite_fibers [CategoryWithHomology A]
    [HasColimitsOfShape (PointOpenCover X) A] [HasColimitsOfShape (PointOpenCover Y) A] (n : ℕ)
    (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q) [IsIso α] (hQ : Q.IsSheaf) [T2Space X]
    (hf : IsClosedMap f) (hfin : ∀ y, (f ⁻¹' {y}).Finite) :
    IsIso (cechCohomologyPullback f n α) :=
  isIso_cechCohomologyPullback_of_forall_exists_splitting n fun T hT U₀ ↦
    exists_splitting_of_isClosedMap α hQ hf hfin T hT U₀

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
