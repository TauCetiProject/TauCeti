/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Abelian
import TauCeti.RepresentationTheory.Rep.Colimits

/-!
# Colimits of smooth representations

Let `A` be a ring and `G` a topological group with separately continuous multiplication. A
representation whose underlying module is spanned by the images of intertwining maps out of smooth
representations is smooth (`Representation.isSmooth_of_iSup_range_eq_top`): the smooth vectors
form a submodule, and an intertwining map sends smooth vectors to smooth vectors. The legs of a
colimit cocone in `Rep A G` jointly span its point (`TauCeti.Rep.iSup_range_eq_top_of_isColimit`).
So the property "smooth" on `Rep A G` is closed under colimits of every shape, in any universe, in
particular under arbitrary direct sums and filtered colimits. Hence `SmoothRep A G` has all
colimits, computed in `Rep A G`, and the inclusion `SmoothRep A G ⥤ Rep A G` preserves them.
(That it preserves finite limits and finite colimits, so is exact, is the general
`CategoryTheory.ObjectProperty.preservesFiniteLimits_ι` and
`CategoryTheory.ObjectProperty.preservesFiniteColimits_ι`.)

## Main results

* `TauCeti.SmoothRep.isClosedUnderColimitsOfShape`: smoothness is closed under colimits in
  `Rep A G`.
* `TauCeti.SmoothRep.hasColimitsOfSize`: `SmoothRep A G` has all colimits.
* `TauCeti.SmoothRep.preservesColimitsOfSize_ι`: the inclusion into `Rep A G` preserves all
  colimits.
* `TauCeti.SmoothRep.iSup_range_eq_top_of_isColimit`: the legs of a colimit cocone in
  `SmoothRep A G` jointly span its point.
* `TauCeti.SmoothRep.nonempty_isColimit_of_finsum_eq`,
  `TauCeti.SmoothRep.finite_ne_zero_of_isColimit` and
  `TauCeti.SmoothRep.finsum_inj_apply_eq_of_isColimit`: a cofan with projections is a coproduct if
  and only if every vector of its point has finitely many nonzero components and is their sum.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.1 and §2.
-/

@[expose] public section

open CategoryTheory Limits Representation Function

universe w w' u v

namespace TauCeti

namespace SmoothRep

variable (A : Type u) [Ring A] (G : Type v) [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- **Smoothness passes to colimits**: the point of a colimit cocone in `Rep A G` over a diagram
of smooth representations is smooth, since the images of the legs span it. -/
instance isClosedUnderColimitsOfShape (J : Type*) [Category* J] :
    (isSmoothProperty.{w} A G).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    have : ∀ j, IsSmooth (p.diag.obj j).ρ := p.prop_diag_obj
    exact isSmooth_of_iSup_range_eq_top (fun j ↦ (p.ι.app j).hom)
      (Rep.iSup_range_eq_top_of_isColimit p.isColimit)

/-- The category of smooth representations has all colimits, computed in `Rep A G`. -/
instance hasColimitsOfSize : HasColimitsOfSize.{w, w} (SmoothRep.{w} A G) where
  has_colimits_of_shape _ _ := inferInstance

/-- The inclusion `SmoothRep A G ⥤ Rep A G` preserves all colimits. -/
instance preservesColimitsOfSize_ι : PreservesColimitsOfSize.{w, w} (ι.{w} A G) where
  preservesColimitsOfShape := inferInstance

variable {A G}

/-- The ranges of the legs of a colimit cocone in `SmoothRep A G` span its point. The cocone need
not be a colimit in `Rep A G` a priori, so there is no condition on the size of `J`. -/
theorem iSup_range_eq_top_of_isColimit {J : Type*} [Category* J] {F : J ⥤ SmoothRep.{w} A G}
    {c : Cocone F} (hc : IsColimit c) :
    ⨆ j, LinearMap.range (Rep.Hom.hom (B := c.pt.obj) (c.ι.app j).hom).toLinearMap = ⊤ := by
  set T := ⨆ j, LinearMap.range (Rep.Hom.hom (B := c.pt.obj) (c.ι.app j).hom).toLinearMap
  have hT (g : G) : T ≤ T.comap (c.pt.obj.ρ g) := iSup_le fun j ↦ by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_iSup_of_mem j ⟨_, Rep.hom_comm_apply (c.ι.app j).hom g v⟩
  -- The quotient `c.pt ⧸ T` is smooth, and the projection onto it vanishes on every leg.
  have : Epi (Rep.mkQ c.pt.obj T hT) :=
    (Rep.epi_iff_surjective _).2 (Submodule.mkQ_surjective T)
  let q : c.pt ⟶ ⟨_, (isSmoothProperty A G).prop_of_epi (Rep.mkQ c.pt.obj T hT) c.pt.property⟩ :=
    ObjectProperty.homMk (Rep.mkQ c.pt.obj T hT)
  have h : q = 0 := hc.hom_ext fun j ↦ by
    refine ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun v ↦ ?_))
    exact (Submodule.Quotient.mk_eq_zero T).2
      (Submodule.mem_iSup_of_mem j (LinearMap.mem_range_self _ v))
  exact eq_top_iff.2 fun x _ ↦ (Submodule.Quotient.mk_eq_zero T).1 congr(($h).hom.hom x)

section Coproduct

variable {α : Type w'} {X : α → SmoothRep.{w} A G} {c : Cofan X}

omit [SeparatelyContinuousMul G] in
/-- A cofan of smooth representations is a coproduct if it has projections such that every vector
of its point is the sum of the images of its components. Only finitely many components are then
nonzero, since the sum over an infinite support is zero by definition. -/
theorem nonempty_isColimit_of_finsum_eq (pr : ∀ i, c.pt ⟶ X i)
    (self : ∀ i, c.inj i ≫ pr i = 𝟙 _) (ne : ∀ i j, i ≠ j → c.inj i ≫ pr j = 0)
    (total : ∀ p : c.pt.obj, ∑ᶠ i, (c.inj i).hom.hom ((pr i).hom.hom p) = p) :
    Nonempty (IsColimit c) := by
  have fin (p : c.pt.obj) : {i | (pr i).hom.hom p ≠ 0}.Finite := by
    by_contra hf
    have hs : {i | (pr i).hom.hom p ≠ 0} ⊆
        support fun i ↦ (c.inj i).hom.hom ((pr i).hom.hom p) := fun i hi h ↦
      hi (congr(($(self i)).hom.hom ((pr i).hom.hom p)).symm.trans
        ((congrArg (pr i).hom.hom h).trans (map_zero _)))
    have h0 : p = 0 := (total p).symm.trans
      (finsum_of_infinite_support fun h ↦ hf (h.subset hs))
    exact hf (by simp [h0])
  have hsupp (s : Cofan X) (p : c.pt.obj) :
      (support fun i ↦ (s.inj i).hom.hom ((pr i).hom.hom p)).Finite :=
    (fin p).subset fun i hi h ↦ hi ((congrArg (s.inj i).hom.hom h).trans (map_zero _))
  let d (s : Cofan X) : c.pt ⟶ s.pt :=
    ObjectProperty.homMk <| Rep.ofHom
      { toFun := fun p ↦ ∑ᶠ i, (s.inj i).hom.hom ((pr i).hom.hom p)
        map_add' := fun x y ↦ by
          rw [← finsum_add_distrib (hsupp s x) (hsupp s y)]
          simp only [map_add]
        map_smul' := fun a x ↦ by
          rw [RingHom.id_apply, smul_finsum' a (hsupp s x)]
          simp only [map_smul]
        isIntertwining' := fun g ↦ LinearMap.ext fun p ↦ by
          refine Eq.trans (finsum_congr fun i ↦ ?_) (map_finsum (s.pt.obj.ρ g) (hsupp s p)).symm
          rw [Rep.hom_comm_apply (pr i).hom]
          exact Rep.hom_comm_apply (s.inj i).hom g _ }
  have d_apply (s : Cofan X) (p : c.pt.obj) :
      (d s).hom.hom p = ∑ᶠ i, (s.inj i).hom.hom ((pr i).hom.hom p) := rfl
  refine ⟨Cofan.IsColimit.mk c d (fun s j ↦ ?_) fun s m hm ↦ ?_⟩
  · refine ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun x ↦ ?_))
    refine (d_apply s _).trans ((finsum_eq_single _ j fun i h ↦ ?_).trans ?_)
    · exact (congrArg (s.inj i).hom.hom congr(($(ne j i h.symm)).hom.hom x)).trans (map_zero _)
    · exact congrArg (s.inj j).hom.hom congr(($(self j)).hom.hom x)
  · refine ObjectProperty.hom_ext _ (Rep.hom_ext (DFunLike.ext _ _ fun p ↦ ?_))
    refine (congrArg m.hom.hom (total p).symm).trans <|
      (map_finsum m.hom.hom (hsupp c p)).trans <|
        (finsum_congr fun i ↦ ?_).trans (d_apply s p).symm
    exact congr(($(hm i)).hom.hom ((pr i).hom.hom p))

/-- In a coproduct of smooth representations, every vector has only finitely many nonzero
components. -/
theorem finite_ne_zero_of_isColimit (hc : IsColimit c) (pr : ∀ i, c.pt ⟶ X i)
    (ne : ∀ i j, i ≠ j → c.inj i ≫ pr j = 0) (p : c.pt.obj) :
    {i | (pr i).hom.hom p ≠ 0}.Finite := by
  have hp : p ∈ ⨆ j, LinearMap.range (Rep.Hom.hom (B := c.pt.obj) (c.ι.app j).hom).toLinearMap :=
    iSup_range_eq_top_of_isColimit hc ▸ Submodule.mem_top
  induction hp using Submodule.iSup_induction' with
  | mem j x hx =>
    obtain ⟨j⟩ := j
    obtain ⟨y, rfl⟩ := hx
    exact (Set.finite_singleton j).subset fun i hi ↦ by_contra fun h ↦
      hi congr(($(ne j i (Ne.symm h))).hom.hom y)
  | zero => simp
  | add x y _ _ hx hy =>
    refine (hx.union hy).subset fun i hi ↦ ?_
    by_contra h
    exact hi (by rw [map_add, not_not.1 fun h' ↦ h (.inl h'), not_not.1 fun h' ↦ h (.inr h'),
      add_zero])

/-- In a coproduct of smooth representations, every vector is the finite sum of the images of its
components. -/
theorem finsum_inj_apply_eq_of_isColimit (hc : IsColimit c) (pr : ∀ i, c.pt ⟶ X i)
    (self : ∀ i, c.inj i ≫ pr i = 𝟙 _) (ne : ∀ i j, i ≠ j → c.inj i ≫ pr j = 0)
    (p : c.pt.obj) : ∑ᶠ i, (c.inj i).hom.hom ((pr i).hom.hom p) = p := by
  have hsupp (x : c.pt.obj) : (support fun i ↦ (c.inj i).hom.hom ((pr i).hom.hom x)).Finite :=
    (finite_ne_zero_of_isColimit hc pr ne x).subset fun i hi h ↦
      hi ((congrArg (c.inj i).hom.hom h).trans (map_zero _))
  have hp : p ∈ ⨆ j, LinearMap.range (Rep.Hom.hom (B := c.pt.obj) (c.ι.app j).hom).toLinearMap :=
    iSup_range_eq_top_of_isColimit hc ▸ Submodule.mem_top
  induction hp using Submodule.iSup_induction' with
  | mem j x hx =>
    obtain ⟨j⟩ := j
    obtain ⟨y, rfl⟩ := hx
    refine (finsum_eq_single _ j fun i h ↦ ?_).trans ?_
    · exact (congrArg (c.inj i).hom.hom congr(($(ne j i h.symm)).hom.hom y)).trans (map_zero _)
    · exact congrArg (c.inj j).hom.hom congr(($(self j)).hom.hom y)
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add]
    rw [finsum_add_distrib (hsupp x) (hsupp y), hx, hy]

end Coproduct

end SmoothRep

end TauCeti
