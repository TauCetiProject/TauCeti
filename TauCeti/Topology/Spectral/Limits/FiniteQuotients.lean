/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.SetLike.Fintype
public import TauCeti.CategoryTheory.Limits.Presentation
public import TauCeti.Order.Category.BddDistLat
public import TauCeti.Topology.Spectral.Limits.LatticeSpectrum

/-!
# A spectral space is a limit of finite T₀ spaces

A bounded distributive lattice is the filtered colimit of its finite bounded sublattices. Under
Stone duality this presents every spectral space as a cofiltered limit of finite spectral (hence
T₀) spaces, the spectra of the finite bounded sublattices of its lattice of quasi-compact open
sets, with surjective projections.

## Main definitions

* `TauCeti.SpectralSpaceCat.asProLimit`: the chosen presentation of a spectral space as a
  cofiltered limit of finite T₀ spaces, constant for a finite space.

* `TauCeti.SpectralSpaceCat.finiteQuotients`: the diagram of finite quotients of a spectral space.
* `TauCeti.SpectralSpaceCat.finiteQuotientsCone`: the cone from the space to this diagram.

## Main results

* `TauCeti.SpectralSpaceCat.isLimitFiniteQuotientsCone`: a spectral space is the limit of its
  finite quotients.

## References

* M. Hochster, *Prime ideal structure in commutative rings*, Trans. Amer. Math. Soc. 142 (1969).
* P. Scholze, *Étale cohomology of diamonds*, §2.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Order

namespace TauCeti

namespace SpectralSpaceCat

variable (X : SpectralSpaceCat.{u})

/-- The diagram of finite quotients of a spectral space: the spectra of the finite bounded
sublattices of its lattice of quasi-compact open sets. -/
-- Exposed: `finiteQuotientsCone` is stated as a cone over the composite functor below.
@[expose]
noncomputable def finiteQuotients :
    (Finset (compactOpensFunctor.obj X).unop)ᵒᵖ ⥤ SpectralSpaceCat.{u} :=
  (BddDistLat.finiteSublattices (compactOpensFunctor.obj X).unop).op ⋙
    LatticeSpectrum.spectralSpaceCatFunctor

/-- The finite quotients of a spectral space are finite, hence finite T₀ spaces. -/
instance (s : (Finset (compactOpensFunctor.obj X).unop)ᵒᵖ) : Finite ((finiteQuotients X).obj s) :=
  inferInstanceAs <| Finite <| LatticeSpectrum <|
    (BddDistLat.finiteSublattices (compactOpensFunctor.obj X).unop).obj s.unop

/-- The projections of a spectral space onto its finite quotients. -/
noncomputable def finiteQuotientsπ :
    (Functor.const _).obj X ⟶ finiteQuotients X :=
  ((LatticeSpectrum.spectralSpaceCatFunctor.mapCone
    (BddDistLat.finiteSublatticesCocone (compactOpensFunctor.obj X).unop).op).extend
      (isoLatticeSpectrum X).hom).π

/-- The projection onto a finite quotient restricts the prime filter of quasi-compact open sets
containing a point to the finite sublattice. -/
theorem finiteQuotientsπ_app_apply (s : (Finset (compactOpensFunctor.obj X).unop)ᵒᵖ) (x : X) :
    (finiteQuotientsπ X).app s x = LatticeSpectrum.comap
      ((BddDistLat.finiteSublatticesCocone (compactOpensFunctor.obj X).unop).ι.app s.unop).hom
      (LatticeSpectrum.ofPoint x) := by
  change LatticeSpectrum.comap _ ((isoLatticeSpectrum X).hom x) = _
  rw [isoLatticeSpectrum_hom_apply]
  rfl

/-- The cone from a spectral space onto its finite quotients. -/
-- Exposed: files which use the cone need its point to be `X` by definition.
@[expose]
noncomputable def finiteQuotientsCone : Cone (finiteQuotients X) where
  pt := X
  π := finiteQuotientsπ X

@[simp]
theorem finiteQuotientsCone_pt : (finiteQuotientsCone X).pt = X :=
  (rfl)

/-- **A spectral space is the limit of its finite quotients**, a cofiltered diagram of finite T₀
spaces. -/
noncomputable def isLimitFiniteQuotientsCone : IsLimit (finiteQuotientsCone X) := by
  let s := LatticeSpectrum.spectralSpaceCatFunctor.mapCone
    (BddDistLat.finiteSublatticesCocone (compactOpensFunctor.obj X).unop).op
  let e : X ≅ s.pt := isoLatticeSpectrum X
  exact IsLimit.extendIso (s := s) e.hom
    (LatticeSpectrum.isLimitSpectralSpaceCatFunctorMapCone
      (BddDistLat.isColimitForgetMapCoconeFiniteSublattices (compactOpensFunctor.obj X).unop))

/-- The maps from a spectral space onto its finite quotients are surjective. -/
theorem finiteQuotientsCone_π_app_surjective (s : (Finset (compactOpensFunctor.obj X).unop)ᵒᵖ) :
    Function.Surjective ((finiteQuotientsCone X).π.app s) := by
  intro y
  obtain ⟨p, rfl⟩ := LatticeSpectrum.comap_surjective_of_injective
    (BddDistLat.finiteSublatticesCocone_ι_app_injective _ s.unop) y
  obtain ⟨x, rfl⟩ := (LatticeSpectrum.ofPointHomeomorph X).surjective p
  refine ⟨x, (finiteQuotientsπ_app_apply X s x).trans ?_⟩
  rw [LatticeSpectrum.ofPointHomeomorph_apply]

/-- The index order of `asProLimit`: the finite sets of quasi-compact open sets of `X`, where for
finite `X` only the set of all of them is kept. -/
abbrev AsProLimitIndex : Type u :=
  {s : Finset (compactOpensFunctor.obj X).unop // Finite X → ∀ U, U ∈ s}

/-- For a finite space there is only one index. -/
instance [Finite X] : Subsingleton (AsProLimitIndex X) :=
  ⟨fun s t ↦ Subtype.ext <| Finset.ext fun U ↦
    iff_of_true (s.property inferInstance U) (t.property inferInstance U)⟩

noncomputable instance : SemilatticeSup (AsProLimitIndex X) := by
  classical
  exact Subtype.semilatticeSup fun _ _ hs _ h U ↦ Finset.mem_union_left _ (hs h U)

instance : Nonempty (AsProLimitIndex X) := by
  by_cases h : Finite X
  · have : Finite (compactOpensFunctor.obj X).unop := inferInstanceAs (Finite (CompactOpens X))
    have := Fintype.ofFinite (compactOpensFunctor.obj X).unop
    exact ⟨⟨Finset.univ, fun _ ↦ Finset.mem_univ⟩⟩
  · exact ⟨⟨∅, fun hX ↦ absurd hX h⟩⟩

/-- **The chosen presentation of a spectral space as a cofiltered limit of finite T₀ spaces.** For
a finite space it is the constant diagram on `X` over the category with one object. For an infinite
space it is the diagram `finiteQuotients X` of its finite quotients. -/
noncomputable def asProLimit : LimitPresentation (AsProLimitIndex X)ᵒᵖ X := by
  classical
  exact if h : Finite X then
    { diag := (Functor.const _).obj X
      π := 𝟙 _
      isLimit := isLimitConstCone _ _ }
  else
    let e : AsProLimitIndex X ≃o Finset (compactOpensFunctor.obj X).unop :=
      { Equiv.subtypeUnivEquiv fun _ hX ↦ absurd hX h with map_rel_iff' := Iff.rfl }
    ({ diag := finiteQuotients X
       π := finiteQuotientsπ X
       isLimit := isLimitFiniteQuotientsCone X } :
      LimitPresentation _ X).reindex e.equivalence.op.functor

/-- For a finite space, the chosen diagram is the constant diagram on the space. -/
@[simp]
theorem asProLimit_diag_of_finite [Finite X] : (asProLimit X).diag = (Functor.const _).obj X := by
  rw [asProLimit, dite_eq_left ‹Finite X›]

/-- For an infinite space, the chosen diagram is the diagram of finite quotients, pulled back along
the inclusion of the index order. This also gives its transition maps. -/
theorem asProLimit_diag_of_infinite [Infinite X] :
    (asProLimit X).diag =
      (Subtype.val_monotone fun s : Finset (compactOpensFunctor.obj X).unop ↦
        Finite X → ∀ U, U ∈ s).functor.op ⋙ finiteQuotients X := by
  rw [asProLimit, dite_eq_right (not_finite_iff_infinite.2 ‹Infinite X›)]
  rfl

/-- For an infinite space, the chosen diagram consists of the finite quotients. -/
@[simp]
theorem asProLimit_diag_obj_of_infinite [Infinite X] (s : (AsProLimitIndex X)ᵒᵖ) :
    (asProLimit X).diag.obj s = (finiteQuotients X).obj (op s.unop.val) := by
  rw [asProLimit, dite_eq_right (not_finite_iff_infinite.2 ‹Infinite X›)]
  rfl

/-- For a finite space, the projections of the chosen presentation are identities. -/
theorem asProLimit_π_app_of_finite [Finite X] (s : (AsProLimitIndex X)ᵒᵖ) :
    (asProLimit X).π.app s ≫
      eqToHom (congrArg (fun F ↦ F.obj s) (asProLimit_diag_of_finite X)) = 𝟙 X := by
  have h : asProLimit X =
      { diag := (Functor.const _).obj X, π := 𝟙 _, isLimit := isLimitConstCone _ _ } := by
    rw [asProLimit, dite_eq_left ‹Finite X›]
  exact LimitPresentation.π_app_comp_eqToHom h s

/-- For an infinite space, the projections of the chosen presentation are the projections onto the
finite quotients. -/
theorem asProLimit_π_app_of_infinite [Infinite X] (s : (AsProLimitIndex X)ᵒᵖ) :
    (asProLimit X).π.app s ≫ eqToHom (asProLimit_diag_obj_of_infinite X s) =
      (finiteQuotientsπ X).app (op s.unop.val) := by
  let e : AsProLimitIndex X ≃o Finset (compactOpensFunctor.obj X).unop :=
    { Equiv.subtypeUnivEquiv fun _ hX ↦ absurd hX (not_finite_iff_infinite.2 ‹Infinite X›) with
      map_rel_iff' := Iff.rfl }
  have h : asProLimit X =
      ({ diag := finiteQuotients X, π := finiteQuotientsπ X,
         isLimit := isLimitFiniteQuotientsCone X } :
        LimitPresentation _ X).reindex e.equivalence.op.functor := by
    rw [asProLimit, dite_eq_right (not_finite_iff_infinite.2 ‹Infinite X›)]
  exact LimitPresentation.π_app_comp_eqToHom h s

/-- The spaces in the chosen diagram are finite. -/
instance (s : (AsProLimitIndex X)ᵒᵖ) : Finite ((asProLimit X).diag.obj s) := by
  by_cases h : Finite X
  · rw [asProLimit_diag_of_finite]
    exact h
  · have := not_finite_iff_infinite.1 h
    rw [asProLimit_diag_obj_of_infinite]
    infer_instance

/-- The projections of the chosen presentation are surjective. -/
theorem asProLimit_π_app_surjective (s : (AsProLimitIndex X)ᵒᵖ) :
    Function.Surjective ((asProLimit X).π.app s) := by
  by_cases h : Finite X
  · rw [asProLimit, dite_eq_left h]
    exact Function.surjective_id
  · rw [asProLimit, dite_eq_right h]
    exact finiteQuotientsCone_π_app_surjective X _

end SpectralSpaceCat

end TauCeti
