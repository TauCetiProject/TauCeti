/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.BaseChangeNhds
public import TauCeti.Topology.Sheaves.Cech.FiniteFibers
public import TauCeti.Topology.Sheaves.Cech.Functoriality
public import TauCeti.Topology.Sheaves.Cech.Supports
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Pullback of Čech cohomology with supports

Let `f : X ⟶ Y` be a continuous map, `P` a presheaf on `Y`, `Q` a presheaf on `X`, and
`α : P ⟶ f_* Q` a coefficient morphism. A section of `P` over `W` supported in a closed subset
`S ⊆ Y` is sent by `α` to a section of `Q` over `f⁻¹(W)` supported in `f⁻¹(S)`, since
`f⁻¹(W ∖ S) = f⁻¹(W) ∖ f⁻¹(S)`. This gives a coefficient morphism
`Γ_S P ⟶ f_* Γ_{f⁻¹(S)} Q` (`TopCat.Hom.supportedSectionsPullback`), and so a pullback

`Hⁿ_S(Y; P) ⟶ Hⁿ_{f⁻¹(S)}(X; Q)`

on Čech cohomology with supports (`TopCat.Hom.supportedCechCohomologyPullback`), compatible with
support enlargement and with forgetting the supports.

When `f` is proper, the preimage of a compact subset is compact, and these maps for the compact
subsets `K ⊆ Y` assemble into the pullback on Čech cohomology with compact supports

`Hⁿ_c(Y; P) ⟶ Hⁿ_c(X; Q)`

(`TopCat.Hom.compactSupportCechCohomologyPullback`, Pardon, Definition A.4.21).

**Pardon's Lemma A.4.8 with compact supports.** Let `X` be Hausdorff, `Q` a sheaf and `α` an
isomorphism. If `f` is a closed map with finite fibres, the pullback with supports in any closed
`S ⊆ Y` is an isomorphism
(`TopCat.Hom.isIso_supportedCechCohomologyPullback_of_isClosedMap_of_finite_fibers`): it is the
version without supports (`TopCat.Hom.isIso_cechCohomologyPullback_of_isClosedMap_of_finite_fibers`)
for the sheaf `Γ_{f⁻¹(S)} Q`, as `Γ_S P ≅ f_* Γ_{f⁻¹(S)} Q`. If moreover `Y` is Hausdorff and `f`
is a proper map with finite fibres, the pullback with compact supports is an isomorphism
(`TopCat.Hom.isIso_compactSupportCechCohomologyPullback_of_finite_fibers`): the preimages `f⁻¹(K)`
of the compact subsets of `Y` are cofinal among the compact subsets of `X`, as every compact
`L ⊆ X` lies in `f⁻¹(f(L))`, so `Hⁿ_c(X; Q)` is also the colimit of the `Hⁿ_{f⁻¹(K)}(X; Q)`. This
gives the isomorphism `Hⁿ_c(Y; f_* Q) ≅ Hⁿ_c(X; Q)` of Pardon's Lemma A.4.8, natural in `Q`
(`TauCeti.Topology.compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers`).

## Main definitions

* `TopCat.Hom.supportedSectionsPullback`: the coefficient morphism `Γ_S P ⟶ f_* Γ_{f⁻¹(S)} Q`.
* `TopCat.Hom.supportedCechCohomologyPullback`: the pullback `Hⁿ_S(Y; P) ⟶ Hⁿ_{f⁻¹(S)}(X; Q)`.
* `TopCat.Hom.compactSupportCechCohomologyPullback`: for a proper map, the pullback
  `Hⁿ_c(Y; P) ⟶ Hⁿ_c(X; Q)`.

## Main results

* `TopCat.Hom.isIso_supportedCechCohomologyPullback_of_isClosedMap_of_finite_fibers`: pullback with
  supports along a closed map with finite fibres from a Hausdorff space, for a sheaf `Q` and an
  isomorphism `α : P ≅ f_* Q`, is an isomorphism.
* `TopCat.Hom.isIso_compactSupportCechCohomologyPullback_of_finite_fibers`: pullback with compact
  supports along a proper map with finite fibres between Hausdorff spaces, for a sheaf `Q` and an
  isomorphism `α : P ≅ f_* Q`, is an isomorphism.
* `TauCeti.Topology.compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers`:
  `Hⁿ_c(Y; f_* Q) ≅ Hⁿ_c(X; Q)` for a proper map with finite fibres and a sheaf `Q`.
* `TopCat.Hom.compactSupportCechCohomologyPullback_id`,
  `TopCat.Hom.compactSupportCechCohomologyPullback_comp`: pullback with compact supports is
  functorial in proper maps, as are pullback with supports
  (`TopCat.Hom.supportedCechCohomologyPullback_id`,
  `TopCat.Hom.supportedCechCohomologyPullback_comp`) and pullback of supported sections.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, arXiv:1309.2370v6, Appendix A,
  Lemma A.4.8 and Definition A.4.21.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite
open TauCeti.Topology

universe u v w

variable {A : Type v} [Category.{w} A] [Preadditive A] [HasKernels A] {X Y : TopCat.{u}}

namespace TopCat.Hom

variable (f : X ⟶ Y) (n : ℕ) {P : Y.Presheaf A} {Q : X.Presheaf A}
  (α : P ⟶ (TopCat.Presheaf.pushforward A f).obj Q)

/-! ### Supported sections -/

/-- A section of `P` supported in `S` is sent by `α : P ⟶ f_* Q` to a section of `Q` supported in
`f⁻¹(S)`. -/
private theorem supportedSectionsι_app_app_comp_app_comp_map (S : Closeds Y) (W : Opens Y) :
    (((supportedSectionsι A S).app P).app (op W) ≫ α.app (op W)) ≫
      Q.map ((S.preimage f.hom.continuous).complInclusion ((Opens.map f).obj W)).op = 0 := by
  -- the restriction from `f⁻¹(W)` to `f⁻¹(W) ∖ f⁻¹(S)` factors through `f⁻¹(W ∖ S)`
  have hg : Q.map ((S.preimage f.hom.continuous).complInclusion ((Opens.map f).obj W)).op =
      Q.map ((Opens.map f).map (S.complInclusion W)).op ≫
        Q.map (homOfLE (fun _ hx ↦ hx) : (Opens.map f).obj W ⊓ (S.preimage f.hom.continuous).compl
          ⟶ (Opens.map f).obj (W ⊓ S.compl)).op := by
    rw [← Q.map_comp, ← op_comp]
    exact congrArg (fun g ↦ Q.map (Quiver.Hom.op g)) (Subsingleton.elim _ _)
  have hα : P.map (S.complInclusion W).op ≫ α.app (op (W ⊓ S.compl)) =
      α.app (op W) ≫ Q.map ((Opens.map f).map (S.complInclusion W)).op :=
    α.naturality _
  simp only [hg, Category.assoc, ← reassoc_of% hα, supportedSectionsι_app_app_comp_map_assoc,
    zero_comp]

/-- The component at `W` of `TopCat.Hom.supportedSectionsPullback`. -/
private def supportedSectionsPullbackApp (S : Closeds Y) (W : Opens Y) :
    ((supportedSections A S).obj P).obj (op W) ⟶
      ((supportedSections A (S.preimage f.hom.continuous)).obj Q).obj (op ((Opens.map f).obj W)) :=
  (isLimitSupportedSectionsObjObj _ Q ((Opens.map f).obj W)).lift
    (KernelFork.ofι _ (supportedSectionsι_app_app_comp_app_comp_map f α S W))

@[reassoc]
private theorem supportedSectionsPullbackApp_ι (S : Closeds Y) (W : Opens Y) :
    supportedSectionsPullbackApp f α S W ≫
        ((supportedSectionsι A (S.preimage f.hom.continuous)).app Q).app
          (op ((Opens.map f).obj W)) =
      ((supportedSectionsι A S).app P).app (op W) ≫ α.app (op W) :=
  (isLimitSupportedSectionsObjObj _ Q ((Opens.map f).obj W)).fac _ WalkingParallelPair.zero

/-- **Pullback of supported sections.** For a coefficient morphism `α : P ⟶ f_* Q` and a closed
subset `S` of `Y`, the morphism `Γ_S P ⟶ f_* Γ_{f⁻¹(S)} Q` induced by `α`: a section of `P` over
`W` supported in `S` goes to a section of `Q` over `f⁻¹(W)` supported in `f⁻¹(S)`. -/
def supportedSectionsPullback (S : Closeds Y) :
    (supportedSections A S).obj P ⟶
      (TopCat.Presheaf.pushforward A f).obj
        ((supportedSections A (S.preimage f.hom.continuous)).obj Q) where
  app W := supportedSectionsPullbackApp f α S W.unop
  naturality W W' g := by
    obtain ⟨W⟩ := W
    obtain ⟨W'⟩ := W'
    refine (cancel_mono (((supportedSectionsι A (S.preimage f.hom.continuous)).app Q).app
      (op ((Opens.map f).obj W')))).1 ?_
    have h₁ := ((supportedSectionsι A (S.preimage f.hom.continuous)).app Q).naturality
      ((Opens.map f).map g.unop).op
    have h₂ := ((supportedSectionsι A S).app P).naturality g
    have h₃ := α.naturality g
    simp only [TopCat.Presheaf.pushforward_obj_map, Functor.id_obj] at h₁ h₂ h₃ ⊢
    simp only [Category.assoc, supportedSectionsPullbackApp_ι, h₁,
      supportedSectionsPullbackApp_ι_assoc, reassoc_of% h₂, h₃]

/-- The pullback of supported sections is the pullback of sections, restricted to the sections
supported in `S`. -/
@[reassoc (attr := simp)]
theorem supportedSectionsPullback_app_comp_supportedSectionsι_app_app (S : Closeds Y)
    (W : (Opens Y)ᵒᵖ) :
    (supportedSectionsPullback f α S).app W ≫
        ((supportedSectionsι A (S.preimage f.hom.continuous)).app Q).app
          (op ((Opens.map f).obj W.unop)) =
      ((supportedSectionsι A S).app P).app W ≫ α.app W :=
  supportedSectionsPullbackApp_ι f α S W.unop

/-- The pullback of supported sections is compatible with the inclusions of the supported
sections. -/
@[reassoc (attr := simp)]
theorem supportedSectionsPullback_comp_pushforward_map_supportedSectionsι_app (S : Closeds Y) :
    supportedSectionsPullback f α S ≫ (TopCat.Presheaf.pushforward A f).map
        ((supportedSectionsι A (S.preimage f.hom.continuous)).app Q) =
      (supportedSectionsι A S).app P ≫ α :=
  NatTrans.ext <| funext
    (supportedSectionsPullback_app_comp_supportedSectionsι_app_app f α S)

/-- The pullback of supported sections is compatible with support enlargement. -/
@[reassoc]
theorem supportedSectionsMap_app_comp_supportedSectionsPullback {S S' : Closeds Y} (h : S ≤ S') :
    (supportedSectionsMap A h).app P ≫ supportedSectionsPullback f α S' =
      supportedSectionsPullback f α S ≫ (TopCat.Presheaf.pushforward A f).map
        ((supportedSectionsMap A (show S.preimage f.hom.continuous ≤ S'.preimage f.hom.continuous
          from fun _ hx ↦ h hx)).app Q) := by
  refine NatTrans.ext <| funext fun W ↦ (cancel_mono (((supportedSectionsι A
    (S'.preimage f.hom.continuous)).app Q).app (op ((Opens.map f).obj W.unop)))).1 ?_
  simp only [NatTrans.comp_app, Category.assoc, TopCat.Presheaf.pushforward_map_app',
    supportedSectionsPullback_app_comp_supportedSectionsι_app_app,
    supportedSectionsMap_app_app_comp_supportedSectionsι_app_app,
    supportedSectionsMap_app_app_comp_supportedSectionsι_app_app_assoc]

/-- The pullback of supported sections is natural in the coefficient morphism: a commutative square
of coefficient morphisms induces a commutative square of supported sections. -/
@[reassoc]
theorem supportedSectionsPullback_naturality {P' : Y.Presheaf A} {Q' : X.Presheaf A}
    (α' : P' ⟶ (TopCat.Presheaf.pushforward A f).obj Q') (β : P ⟶ P') (γ : Q ⟶ Q')
    (h : β ≫ α' = α ≫ (TopCat.Presheaf.pushforward A f).map γ) (S : Closeds Y) :
    (supportedSections A S).map β ≫ supportedSectionsPullback f α' S =
      supportedSectionsPullback f α S ≫ (TopCat.Presheaf.pushforward A f).map
        ((supportedSections A (S.preimage f.hom.continuous)).map γ) := by
  refine NatTrans.ext <| funext fun W ↦ (cancel_mono (((supportedSectionsι A
    (S.preimage f.hom.continuous)).app Q').app (op ((Opens.map f).obj W.unop)))).1 ?_
  have hS := congr_app ((supportedSectionsι A S).naturality β) W
  have hS' := congr_app ((supportedSectionsι A (S.preimage f.hom.continuous)).naturality γ)
    (op ((Opens.map f).obj W.unop))
  have hW := congr_app h W
  simp only [Functor.id_obj, Functor.id_map, NatTrans.comp_app,
    TopCat.Presheaf.pushforward_map_app'] at hS hS' hW
  simp only [NatTrans.comp_app, Category.assoc, TopCat.Presheaf.pushforward_map_app',
    supportedSectionsPullback_app_comp_supportedSectionsι_app_app, hS', reassoc_of% hS, hW,
    supportedSectionsPullback_app_comp_supportedSectionsι_app_app_assoc]

/-- **Pullback of supported sections along an isomorphism of coefficients is an isomorphism**:
for `α : P ≅ f_* Q`, the sections of `P` supported in `S` are the sections of `Q` supported in
`f⁻¹(S)`. -/
instance isIso_supportedSectionsPullback [IsIso α] (S : Closeds Y) :
    IsIso (supportedSectionsPullback f α S) := by
  let e := asIso α
  have hinv (W : Opens Y) : (((supportedSectionsι A (S.preimage f.hom.continuous)).app Q).app
      (op ((Opens.map f).obj W)) ≫ e.inv.app (op W)) ≫ P.map (S.complInclusion W).op = 0 := by
    have hβ : e.inv.app (op W) ≫ P.map (S.complInclusion W).op =
        Q.map ((Opens.map f).map (S.complInclusion W)).op ≫ e.inv.app (op (W ⊓ S.compl)) :=
      (e.inv.naturality _).symm
    rw [Category.assoc, hβ, ← Category.assoc,
      supportedSectionsι_app_app_comp_map_eq_zero _ Q
        ((Opens.map f).map (S.complInclusion W)) (Set.disjoint_left.2 fun _ hx hxS ↦ hx.2 hxS),
      zero_comp]
  have (W : (Opens Y)ᵒᵖ) : IsIso ((supportedSectionsPullback f α S).app W) := by
    obtain ⟨W⟩ := W
    let g := (isLimitSupportedSectionsObjObj S P W).lift (KernelFork.ofι _ (hinv W))
    have hg : g ≫ ((supportedSectionsι A S).app P).app (op W) =
        ((supportedSectionsι A (S.preimage f.hom.continuous)).app Q).app
          (op ((Opens.map f).obj W)) ≫ e.inv.app (op W) :=
      (isLimitSupportedSectionsObjObj S P W).fac _ WalkingParallelPair.zero
    refine ⟨g, ?_, ?_⟩
    · refine (cancel_mono (((supportedSectionsι A S).app P).app (op W))).1 ?_
      rw [Category.assoc, Category.id_comp, hg, ← Category.assoc,
        supportedSectionsPullback_app_comp_supportedSectionsι_app_app, Category.assoc]
      exact (congrArg (_ ≫ ·) (e.hom_inv_id_app (op W))).trans (Category.comp_id _)
    · refine (cancel_mono (((supportedSectionsι A (S.preimage f.hom.continuous)).app Q).app
        (op ((Opens.map f).obj W)))).1 ?_
      rw [Category.assoc, Category.id_comp,
        supportedSectionsPullback_app_comp_supportedSectionsι_app_app f α S (op W),
        ← Category.assoc, hg, Category.assoc]
      exact (congrArg (_ ≫ ·) (e.inv_hom_id_app (op W))).trans (Category.comp_id _)
  exact NatIso.isIso_of_isIso_app _

/-- Pullback of supported sections along the identity, with the identity coefficient morphism, is
the identity. -/
@[simp]
theorem supportedSectionsPullback_id (P : X.Presheaf A) (S : Closeds X) :
    supportedSectionsPullback (𝟙 X) (TopCat.Presheaf.Pushforward.id P).inv S =
      (TopCat.Presheaf.Pushforward.id ((supportedSections A S).obj P)).inv := by
  refine NatTrans.ext <| funext fun W ↦
    (cancel_mono (((supportedSectionsι A S).app P).app (op W.unop))).1 ?_
  refine (supportedSectionsPullback_app_comp_supportedSectionsι_app_app (𝟙 X) _ S W).trans ?_
  rw [TopCat.Presheaf.Pushforward.id_inv_app, TopCat.Presheaf.Pushforward.id_inv_app]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **Pullback of supported sections along a composite.** For `f : X ⟶ Y`, `g : Y ⟶ Z` and
coefficient morphisms `β : T ⟶ g_* P` and `α : P ⟶ f_* Q`, the pullback of the sections supported
in `S` along `f ≫ g` is the pullback along `g` followed by the pullback along `f` of the sections
supported in `g⁻¹(S)`. -/
theorem supportedSectionsPullback_comp {Z : TopCat.{u}} (g : Y ⟶ Z) {T : Z.Presheaf A}
    (β : T ⟶ (TopCat.Presheaf.pushforward A g).obj P) (S : Closeds Z) :
    supportedSectionsPullback (f ≫ g)
        (β ≫ (TopCat.Presheaf.pushforward A g).map α ≫
          (TopCat.Presheaf.Pushforward.comp f g Q).inv) S =
      supportedSectionsPullback g β S ≫
        (TopCat.Presheaf.pushforward A g).map
          (supportedSectionsPullback f α (S.preimage g.hom.continuous)) ≫
        (TopCat.Presheaf.Pushforward.comp f g _).inv := by
  refine NatTrans.ext <| funext fun W ↦ (cancel_mono (((supportedSectionsι A
    (S.preimage (f ≫ g).hom.continuous)).app Q).app (op ((Opens.map (f ≫ g)).obj W.unop)))).1 ?_
  refine (supportedSectionsPullback_app_comp_supportedSectionsι_app_app (f ≫ g) _ S W).trans ?_
  have h := supportedSectionsPullback_app_comp_supportedSectionsι_app_app f α
    (S.preimage g.hom.continuous) (op ((Opens.map g).obj W.unop))
  simp only [NatTrans.comp_app, TopCat.Presheaf.pushforward_map_app',
    TopCat.Presheaf.Pushforward.comp_inv_app]
  -- the identities of `Pushforward.comp` sit at objects equal to their neighbours only by
  -- unfolding (`(f ≫ g)⁻¹(S)` against `f⁻¹(g⁻¹(S))`), so `rw` cannot remove them
  erw [Category.comp_id, Category.comp_id]
  exact ((Category.assoc _ _ _).trans
    ((congrArg ((supportedSectionsPullback g β S).app W ≫ ·) h).trans
      (supportedSectionsPullback_app_comp_supportedSectionsι_app_app_assoc g β S W _))).symm

/-! ### Čech cohomology with supports -/

section Cohomology

variable [HasProducts.{u} A] [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A]
  [HasColimitsOfShape (PointOpenCover Y) A]

/-- **Pullback of Čech cohomology with supports.** For a coefficient morphism `α : P ⟶ f_* Q` and a
closed subset `S` of `Y`, the map `Hⁿ_S(Y; P) ⟶ Hⁿ_{f⁻¹(S)}(X; Q)` induced by the pullback of
supported sections. -/
def supportedCechCohomologyPullback (S : Closeds Y) :
    ((supportedCechCohomology Y A n).obj S).obj P ⟶
      ((supportedCechCohomology X A n).obj (S.preimage f.hom.continuous)).obj Q :=
  (cechCohomologyPullback (P := (supportedSections A S).obj P)
    (Q := (supportedSections A (S.preimage f.hom.continuous)).obj Q) f n
      (supportedSectionsPullback f α S) :)

/-- Pullback of Čech cohomology with supports in `S` is the pullback of Čech cohomology along the
pullback of supported sections `Γ_S P ⟶ f_* Γ_{f⁻¹(S)} Q`. -/
theorem supportedCechCohomologyPullback_def (S : Closeds Y) :
    supportedCechCohomologyPullback f n α S =
      cechCohomologyPullback (P := (supportedSections A S).obj P)
        (Q := (supportedSections A (S.preimage f.hom.continuous)).obj Q) f n
        (supportedSectionsPullback f α S) :=
  (rfl)

/-- Pullback of Čech cohomology with supports is compatible with support enlargement. -/
@[reassoc]
theorem supportedCechCohomology_map_app_comp_supportedCechCohomologyPullback {S S' : Closeds Y}
    (h : S ⟶ S') :
    ((supportedCechCohomology Y A n).map h).app P ≫ supportedCechCohomologyPullback f n α S' =
      supportedCechCohomologyPullback f n α S ≫
        ((supportedCechCohomology X A n).map (homOfLE fun _ hx ↦ leOfHom h hx :
          S.preimage f.hom.continuous ⟶ S'.preimage f.hom.continuous)).app Q := by
  rw [supportedCechCohomologyPullback_def, supportedCechCohomologyPullback_def]
  exact cechCohomologyPullback_naturality f n (supportedSectionsPullback f α S)
    (supportedSectionsPullback f α S') ((supportedSectionsMap A (leOfHom h)).app P)
    ((supportedSectionsMap A (show S.preimage f.hom.continuous ≤ S'.preimage f.hom.continuous
      from fun _ hx ↦ leOfHom h hx)).app Q)
    (supportedSectionsMap_app_comp_supportedSectionsPullback f α (leOfHom h))

/-- Pullback of Čech cohomology with supports is natural in the coefficient morphism. -/
@[reassoc]
theorem supportedCechCohomologyPullback_naturality {P' : Y.Presheaf A} {Q' : X.Presheaf A}
    (α' : P' ⟶ (TopCat.Presheaf.pushforward A f).obj Q') (β : P ⟶ P') (γ : Q ⟶ Q')
    (h : β ≫ α' = α ≫ (TopCat.Presheaf.pushforward A f).map γ) (S : Closeds Y) :
    ((supportedCechCohomology Y A n).obj S).map β ≫ supportedCechCohomologyPullback f n α' S =
      supportedCechCohomologyPullback f n α S ≫
        ((supportedCechCohomology X A n).obj (S.preimage f.hom.continuous)).map γ := by
  rw [supportedCechCohomologyPullback_def, supportedCechCohomologyPullback_def]
  exact cechCohomologyPullback_naturality f n (supportedSectionsPullback f α S)
    (supportedSectionsPullback f α' S) ((supportedSections A S).map β)
    ((supportedSections A (S.preimage f.hom.continuous)).map γ)
    (supportedSectionsPullback_naturality f α α' β γ h S)

/-- Pullback of Čech cohomology with supports is compatible with forgetting the supports. -/
@[reassoc]
theorem supportedCechCohomologyPullback_comp_supportedCechCohomologyToCech_app_app
    (S : Closeds Y) :
    supportedCechCohomologyPullback f n α S ≫
        ((supportedCechCohomologyToCech X A n).app (S.preimage f.hom.continuous)).app Q =
      ((supportedCechCohomologyToCech Y A n).app S).app P ≫ cechCohomologyPullback f n α := by
  rw [supportedCechCohomologyPullback_def]
  exact (cechCohomologyPullback_naturality f n (supportedSectionsPullback f α S) α
    ((supportedSectionsι A S).app P) ((supportedSectionsι A (S.preimage f.hom.continuous)).app Q)
    (supportedSectionsPullback_comp_pushforward_map_supportedSectionsι_app f α S).symm).symm

/-- Pullback of Čech cohomology with supports along the identity, with the identity coefficient
morphism, is the identity. -/
@[simp]
theorem supportedCechCohomologyPullback_id (P : X.Presheaf A) (S : Closeds X) :
    supportedCechCohomologyPullback (𝟙 X) n (TopCat.Presheaf.Pushforward.id P).inv S = 𝟙 _ := by
  rw [supportedCechCohomologyPullback_def, supportedSectionsPullback_id]
  exact cechCohomologyPullback_id n _

/-- **Pullback of Čech cohomology with supports along a composite.** For `f : X ⟶ Y`, `g : Y ⟶ Z`
and coefficient morphisms `β : T ⟶ g_* P` and `α : P ⟶ f_* Q`, the pullback
`Hⁿ_S(Z; T) ⟶ Hⁿ_{(f ≫ g)⁻¹(S)}(X; Q)` along `f ≫ g` is the pullback along `g` followed by the
pullback along `f` with supports in `g⁻¹(S)`. -/
theorem supportedCechCohomologyPullback_comp {Z : TopCat.{u}}
    [HasColimitsOfShape (PointOpenCover Z) A] (g : Y ⟶ Z) {T : Z.Presheaf A}
    (β : T ⟶ (TopCat.Presheaf.pushforward A g).obj P) (S : Closeds Z) :
    supportedCechCohomologyPullback (f ≫ g) n
        (β ≫ (TopCat.Presheaf.pushforward A g).map α ≫
          (TopCat.Presheaf.Pushforward.comp f g Q).inv) S =
      supportedCechCohomologyPullback g n β S ≫
        supportedCechCohomologyPullback f n α (S.preimage g.hom.continuous) := by
  rw [supportedCechCohomologyPullback_def, supportedCechCohomologyPullback_def,
    supportedCechCohomologyPullback_def, supportedSectionsPullback_comp]
  exact cechCohomologyPullback_comp f n _ g _

/-- **Pullback with supports along a closed map with finite fibres is an isomorphism** (Pardon,
Lemma A.4.8, with supports in a closed subset). Let `f : X ⟶ Y` be a closed map with finite fibres
from a Hausdorff space, `Q` a sheaf on `X`, and `α : P ⟶ f_* Q` an isomorphism. Then for every
closed `S ⊆ Y` the pullback `Hⁿ_S(Y; P) ⟶ Hⁿ_{f⁻¹(S)}(X; Q)` is an isomorphism. -/
theorem isIso_supportedCechCohomologyPullback_of_isClosedMap_of_finite_fibers [IsIso α]
    (hQ : Q.IsSheaf) [T2Space X] (hf : IsClosedMap f) (hfin : ∀ y, (f ⁻¹' {y}).Finite)
    (S : Closeds Y) : IsIso (supportedCechCohomologyPullback f n α S) := by
  rw [supportedCechCohomologyPullback_def]
  exact isIso_cechCohomologyPullback_of_isClosedMap_of_finite_fibers n _
    (isSheaf_supportedSections_obj hQ _) hf hfin

/-! ### Čech cohomology with compact supports -/

variable [T2Space X] [T2Space Y] [HasColimitsOfShape (Compacts X) A]
  [HasColimitsOfShape (Compacts Y) A]

/-- **Pullback of Čech cohomology with compact supports along a proper map** (Pardon,
Definition A.4.21). For a proper map `f` and a coefficient morphism `α : P ⟶ f_* Q`, the map
`Hⁿ_c(Y; P) ⟶ Hⁿ_c(X; Q)` induced by the pullbacks `Hⁿ_K(Y; P) ⟶ Hⁿ_{f⁻¹(K)}(X; Q)` for the compact
subsets `K` of `Y`, whose preimages `f⁻¹(K)` are compact. -/
def compactSupportCechCohomologyPullback (hf : IsProperMap f) :
    (compactSupportCechCohomology Y A n).obj P ⟶ (compactSupportCechCohomology X A n).obj Q :=
  compactSupportCechCohomologyDesc Y A n
    (fun K ↦ supportedCechCohomologyPullback f n α K.toCloseds ≫
      (compactSupportCechCohomologyι X A n (Compacts.properPreimage hf K)).app Q)
    (fun _ _ h ↦
      (supportedCechCohomology_map_app_comp_supportedCechCohomologyPullback_assoc f n α
        ((Compacts.toClosedsFunctor Y).map h) _).trans
      (congrArg (_ ≫ ·) (supportedCechCohomology_map_app_comp_compactSupportCechCohomologyι_app
        n (homOfLE (Compacts.properPreimage_mono hf (leOfHom h))) Q)))

/-- On `Hⁿ_K(Y; P)`, the pullback with compact supports is the pullback with supports in `K`
followed by the structure map of `Hⁿ_{f⁻¹(K)}(X; Q)`. -/
@[reassoc (attr := simp)]
theorem compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyPullback
    (hf : IsProperMap f) (K : Compacts Y) :
    (compactSupportCechCohomologyι Y A n K).app P ≫ compactSupportCechCohomologyPullback f n α hf =
      supportedCechCohomologyPullback f n α K.toCloseds ≫
        (compactSupportCechCohomologyι X A n (Compacts.properPreimage hf K)).app Q :=
  compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyDesc n _ _ K

/-- Pullback of Čech cohomology with compact supports is natural in the coefficient morphism. -/
@[reassoc]
theorem compactSupportCechCohomologyPullback_naturality (hf : IsProperMap f) {P' : Y.Presheaf A}
    {Q' : X.Presheaf A} (α' : P' ⟶ (TopCat.Presheaf.pushforward A f).obj Q') (β : P ⟶ P')
    (γ : Q ⟶ Q') (h : β ≫ α' = α ≫ (TopCat.Presheaf.pushforward A f).map γ) :
    (compactSupportCechCohomology Y A n).map β ≫ compactSupportCechCohomologyPullback f n α' hf =
      compactSupportCechCohomologyPullback f n α hf ≫
        (compactSupportCechCohomology X A n).map γ := by
  refine compactSupportCechCohomology_hom_ext n fun K ↦ ?_
  rw [← (compactSupportCechCohomologyι Y A n K).naturality_assoc,
    compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyPullback,
    compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyPullback_assoc]
  -- the structure map of `f⁻¹(K)` has source `Hⁿ_{(properPreimage hf K).toCloseds}`, the pullback
  -- has target `Hⁿ_{K.toCloseds.preimage _}`: these closed sets agree by definition only, inside
  -- the types of the morphisms, where `rw` and `simp` cannot rewrite, so the steps are terms
  exact (supportedCechCohomologyPullback_naturality_assoc f n α α' β γ h K.toCloseds _).trans
    (supportedCechCohomologyPullback f n α K.toCloseds ≫=
      (compactSupportCechCohomologyι X A n (Compacts.properPreimage hf K)).naturality γ) |>.trans
    (Category.assoc _ _ _).symm

/-- A morphism of presheaves on `Y` followed by pullback with compact supports along `f` is
pullback with compact supports along `f` with the composite coefficient morphism. -/
@[reassoc (attr := simp)]
theorem compactSupportCechCohomology_map_comp_compactSupportCechCohomologyPullback
    (hf : IsProperMap f) {P' : Y.Presheaf A} (β : P' ⟶ P) :
    (compactSupportCechCohomology Y A n).map β ≫ compactSupportCechCohomologyPullback f n α hf =
      compactSupportCechCohomologyPullback f n (β ≫ α) hf := by
  rw [compactSupportCechCohomologyPullback_naturality f n (β ≫ α) hf α β (𝟙 Q) (by simp),
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- Pullback of Čech cohomology with compact supports is compatible with forgetting the
supports. -/
@[reassoc]
theorem compactSupportCechCohomologyPullback_comp_compactSupportCechCohomologyToCech_app
    (hf : IsProperMap f) :
    compactSupportCechCohomologyPullback f n α hf ≫
        (compactSupportCechCohomologyToCech X A n).app Q =
      (compactSupportCechCohomologyToCech Y A n).app P ≫ cechCohomologyPullback f n α := by
  refine compactSupportCechCohomology_hom_ext n fun K ↦ ?_
  rw [compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyPullback_assoc,
    compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyToCech_app_assoc]
  -- the structure map of `f⁻¹(K)` has source `Hⁿ_{(properPreimage hf K).toCloseds}`, the pullback
  -- has target `Hⁿ_{K.toCloseds.preimage _}`: these closed sets agree by definition only, inside
  -- the types of the morphisms, where `rw` and `simp` cannot rewrite, so the steps are terms
  exact (Category.assoc _ _ _).trans <| (supportedCechCohomologyPullback f n α K.toCloseds ≫=
    compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyToCech_app n
      (Compacts.properPreimage hf K) Q).trans
    (supportedCechCohomologyPullback_comp_supportedCechCohomologyToCech_app_app f n α _)

/-- Pullback of Čech cohomology with compact supports along the identity, with the identity
coefficient morphism, is the identity. -/
@[simp]
theorem compactSupportCechCohomologyPullback_id (P : X.Presheaf A) (hf : IsProperMap (𝟙 X)) :
    compactSupportCechCohomologyPullback (𝟙 X) n (TopCat.Presheaf.Pushforward.id P).inv hf =
      𝟙 _ := by
  refine compactSupportCechCohomology_hom_ext n fun K ↦ ?_
  rw [compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyPullback,
    supportedCechCohomologyPullback_id]
  -- the preimage of `K` under the identity is `K` by unfolding
  exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- **Pullback of Čech cohomology with compact supports along a composite.** For proper maps
`f : X ⟶ Y` and `g : Y ⟶ Z` and coefficient morphisms `β : T ⟶ g_* P` and `α : P ⟶ f_* Q`, the
pullback `Hⁿ_c(Z; T) ⟶ Hⁿ_c(X; Q)` along `f ≫ g` is the pullback along `g` followed by the
pullback along `f`. -/
theorem compactSupportCechCohomologyPullback_comp {Z : TopCat.{u}}
    [HasColimitsOfShape (PointOpenCover Z) A] [T2Space Z] [HasColimitsOfShape (Compacts Z) A]
    (g : Y ⟶ Z) {T : Z.Presheaf A} (β : T ⟶ (TopCat.Presheaf.pushforward A g).obj P)
    (hf : IsProperMap f) (hg : IsProperMap g) (hfg : IsProperMap (f ≫ g)) :
    compactSupportCechCohomologyPullback (f ≫ g) n
        (β ≫ (TopCat.Presheaf.pushforward A g).map α ≫
          (TopCat.Presheaf.Pushforward.comp f g Q).inv) hfg =
      compactSupportCechCohomologyPullback g n β hg ≫
        compactSupportCechCohomologyPullback f n α hf := by
  refine compactSupportCechCohomology_hom_ext n fun K ↦ ?_
  rw [compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyPullback,
    compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyPullback_assoc,
    supportedCechCohomologyPullback_comp]
  -- `(f ≫ g)⁻¹(K)` is `f⁻¹(g⁻¹(K))` by unfolding, inside the types of the morphisms
  exact (Category.assoc _ _ _).trans (supportedCechCohomologyPullback g n β K.toCloseds ≫=
    (compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyPullback f n α hf
      (Compacts.properPreimage hg K)).symm) |>.trans (Category.assoc _ _ _).symm

/-- Pullback of Čech cohomology with compact supports along equal maps: transporting the
coefficient morphism along `f = f'` does not change the pullback. -/
theorem compactSupportCechCohomologyPullback_congr {f' : X ⟶ Y} (h : f = f')
    (hf : IsProperMap f) :
    compactSupportCechCohomologyPullback f n α hf =
      compactSupportCechCohomologyPullback f' n
        (α ≫ (TopCat.Presheaf.pushforwardEq h Q).hom) (h ▸ hf) := by
  subst h
  congr 1
  ext U
  simp [TopCat.Presheaf.pushforwardEq_hom_app]

/-- **Pullback with compact supports along a proper map with finite fibres is an isomorphism**
(Pardon, Lemma A.4.8, with compact supports). Let `f : X ⟶ Y` be a proper map with finite fibres
between Hausdorff spaces, `Q` a sheaf on `X`, and `α : P ⟶ f_* Q` an isomorphism. Then the pullback
`Hⁿ_c(Y; P) ⟶ Hⁿ_c(X; Q)` is an isomorphism: it is an isomorphism with supports in each compact
`K ⊆ Y`, and the preimages `f⁻¹(K)` are cofinal among the compact subsets of `X`. -/
theorem isIso_compactSupportCechCohomologyPullback_of_finite_fibers [IsIso α] (hQ : Q.IsSheaf)
    (hf : IsProperMap f) (hfin : ∀ y, (f ⁻¹' {y}).Finite) :
    IsIso (compactSupportCechCohomologyPullback f n α hf) := by
  let τ : (Compacts.toClosedsFunctor Y ⋙ supportedCechCohomology Y A n).flip.obj P ⟶
      (Compacts.properPreimage_mono hf).functor ⋙
        (Compacts.toClosedsFunctor X ⋙ supportedCechCohomology X A n).flip.obj Q :=
    { app K := supportedCechCohomologyPullback f n α K.toCloseds
      naturality _ _ h :=
        supportedCechCohomology_map_app_comp_supportedCechCohomologyPullback f n α _ }
  have (K : Compacts Y) : IsIso (τ.app K) :=
    isIso_supportedCechCohomologyPullback_of_isClosedMap_of_finite_fibers f n α hQ
      hf.isClosedMap hfin K.toCloseds
  have : IsIso τ := NatIso.isIso_of_isIso_app τ
  -- every compact `L ⊆ X` lies in the preimage of the compact `f(L)`
  have : (Compacts.properPreimage_mono hf).functor.Final :=
    (Monotone.final_functor_iff _).2 fun L ↦
      ⟨L.map f f.hom.continuous, fun x hx ↦ ⟨x, hx, rfl⟩⟩
  -- so the `Hⁿ_{f⁻¹(K)}(X; Q)` also have colimit `Hⁿ_c(X; Q)`
  let hX := (Functor.Final.isColimitWhiskerEquiv (Compacts.properPreimage_mono hf).functor
    (compactSupportCechCohomologyCocone X A n Q)).symm
      (isColimitCompactSupportCechCohomologyCocone X A n Q)
  have e : compactSupportCechCohomologyPullback f n α hf =
      (IsColimit.coconePointsIsoOfNatIso (isColimitCompactSupportCechCohomologyCocone Y A n P) hX
        (asIso τ)).hom := by
    refine compactSupportCechCohomology_hom_ext n fun K ↦ ?_
    rw [compactSupportCechCohomologyι_app_comp_compactSupportCechCohomologyPullback]
    exact (IsColimit.comp_coconePointsIsoOfNatIso_hom
      (isColimitCompactSupportCechCohomologyCocone Y A n P) hX (asIso τ) K).symm
  rw [e]
  exact Iso.isIso_hom _

end Cohomology

end TopCat.Hom

namespace TauCeti.Topology

variable [HasProducts.{u} A] [CategoryWithHomology A] [HasColimitsOfShape (PointOpenCover X) A]
  [HasColimitsOfShape (PointOpenCover Y) A] [T2Space X] [T2Space Y]
  [HasColimitsOfShape (Compacts X) A] [HasColimitsOfShape (Compacts Y) A] {f : X ⟶ Y}
  (hf : IsProperMap f) (hfin : ∀ y, (f ⁻¹' {y}).Finite) (n : ℕ) (Q : X.Sheaf A)

include hfin in
/-- **Čech cohomology with compact supports of a direct image along a proper map with finite
fibres** (Pardon, Lemma A.4.8). For a proper map `f` with finite fibres between Hausdorff spaces
and a sheaf `Q` on `X`, the Čech cohomology with compact supports of `f_* Q` on `Y` is that of `Q`
on `X`, by pullback along `f`. -/
def compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers :
    (compactSupportCechCohomology Y A n).obj ((TopCat.Presheaf.pushforward A f).obj Q.obj) ≅
      (compactSupportCechCohomology X A n).obj Q.obj :=
  have := TopCat.Hom.isIso_compactSupportCechCohomologyPullback_of_finite_fibers f n
    (𝟙 ((TopCat.Presheaf.pushforward A f).obj Q.obj)) Q.property hf hfin
  asIso (TopCat.Hom.compactSupportCechCohomologyPullback f n (𝟙 _) hf)

/-- The isomorphism `Hⁿ_c(Y; f_* Q) ≅ Hⁿ_c(X; Q)` is pullback along `f`. -/
@[simp]
theorem compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers_hom :
    (compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers hf hfin n Q).hom =
      TopCat.Hom.compactSupportCechCohomologyPullback f n (𝟙 _) hf :=
  (rfl)

/-- The isomorphism `Hⁿ_c(Y; f_* Q) ≅ Hⁿ_c(X; Q)` is natural in the sheaf `Q`. -/
@[reassoc]
theorem compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers_naturality
    {Q' : X.Sheaf A} (γ : Q ⟶ Q') :
    (compactSupportCechCohomology Y A n).map ((TopCat.Presheaf.pushforward A f).map γ.hom) ≫
        (compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers hf hfin n Q').hom =
      (compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers hf hfin n Q).hom ≫
        (compactSupportCechCohomology X A n).map γ.hom := by
  rw [compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers_hom,
    compactSupportCechCohomologyPushforwardIsoOfIsProperMapOfFiniteFibers_hom]
  exact TopCat.Hom.compactSupportCechCohomologyPullback_naturality f n (𝟙 _) hf (𝟙 _) _ γ.hom
    (by simp)

end TauCeti.Topology
