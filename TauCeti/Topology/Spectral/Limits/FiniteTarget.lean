/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Spectral.Limits.FiniteQuotients

/-!
# Maps from a spectral space to a finite spectral space

A spectral map to a finite spectral space factors through a finite quotient. It suffices to
include the pullbacks of all opens of the target among the generators of the quotient.
Surjectivity of the projections then gives the filtered colimit formula for maps to this target.

## Main results

* `TauCeti.SpectralSpaceCat.exists_asProLimit_factorization`: a map to a finite target factors
  through a projection of the chosen presentation.
* `TauCeti.SpectralSpaceCat.isColimitAsProLimitYoneda`: the sets of maps from the stages to a
  finite target have colimit the set of maps from the space.

## References

* P. Scholze, *Étale cohomology of diamonds*, §2, Theorem 2.2.
* The colimit argument follows `ProfiniteGrp.isColimitMapCoconeOpYonedaObj`.
-/

public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace TauCeti.SpectralSpaceCat

variable {X Y : SpectralSpaceCat.{u}} [Finite Y]

/-- Every spectral map to a finite spectral space factors through a projection of the chosen
presentation by finite quotients. -/
theorem exists_asProLimit_factorization (f : X ⟶ Y) :
    ∃ (i : (AsProLimitIndex X)ᵒᵖ) (g : (asProLimit X).diag.obj i ⟶ Y),
      (asProLimit X).π.app i ≫ g = f := by
  classical
  by_cases h : Finite X
  · let i : (AsProLimitIndex X)ᵒᵖ := Classical.arbitrary _
    refine ⟨i, eqToHom (congrArg (fun F ↦ F.obj i) (asProLimit_diag_of_finite X)) ≫ f, ?_⟩
    rw [← Category.assoc, asProLimit_π_app_of_finite]
    exact Category.id_comp f
  have := not_finite_iff_infinite.mp h
  -- Keep the choice of generators and the verification together, since the type of the
  -- restricted homomorphism depends on exactly this set of generators.
  let a := f.hom.compactOpensComap
  let s := (Set.finite_range a).toFinset
  let i : (AsProLimitIndex X)ᵒᵖ := op ⟨s, fun hx ↦ (h hx).elim⟩
  let b : BoundedLatticeHom (CompactOpens Y)
      (Sublattice.boundedClosure (s : Set (CompactOpens X))) :=
    { toFun := fun U ↦ ⟨a U, Sublattice.subset_boundedClosure
        (Set.Finite.mem_toFinset _ |>.mpr (Set.mem_range_self U))⟩
      map_sup' := fun U V ↦ Subtype.ext (map_sup a U V)
      map_inf' := fun U V ↦ Subtype.ext (map_inf a U V)
      map_top' := Subtype.ext (map_top a)
      map_bot' := Subtype.ext (map_bot a) }
  refine ⟨i, eqToHom (asProLimit_diag_obj_of_infinite X i) ≫
    ofHom (LatticeSpectrum.comap b) ≫ (isoLatticeSpectrum Y).inv, ?_⟩
  rw [← Category.assoc, asProLimit_π_app_of_infinite]
  -- The object of finiteQuotients at i is the spectrum of the bounded closure of s.
  -- Reassociation by rw cannot identify the functor value with this spectrum.
  erw [← Category.assoc, Iso.comp_inv_eq]
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  -- The same identification is needed to evaluate the composite at x.
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, finiteQuotientsπ_app_apply,
    isoLatticeSpectrum_hom_apply]
  refine LatticeSpectrum.ext <| BoundedLatticeHom.ext fun U ↦ ?_
  -- The two occurrences of the middle lattice use the functor and the subtype respectively.
  erw [LatticeSpectrum.toHom_comap, BoundedLatticeHom.comp_apply,
    LatticeSpectrum.toHom_comap, BoundedLatticeHom.comp_apply]
  have hb : (BddDistLat.finiteSublatticesCocone (compactOpensFunctor.obj X).unop).ι.app s
      (b U) = a U :=
    BddDistLat.finiteSublatticesCocone_ι_app_apply (compactOpensFunctor.obj X).unop s (b U)
  -- The inclusion uses BddDistLat.Hom.hom in the composite, but ConcreteCategory.hom in hb.
  refine (congrArg (fun V : CompactOpens X ↦ (LatticeSpectrum.ofPoint x).toHom V) hb).trans ?_
  apply Bool.eq_iff_iff.2
  exact LatticeSpectrum.ofPoint_toHom_eq_true_iff.trans
    ((SpectralMap.mem_compactOpensComap (f := f.hom) (U := U) (x := x)).trans
      LatticeSpectrum.ofPoint_toHom_eq_true_iff.symm)

/-- **The Hom colimit for a finite spectral target.** Maps from a spectral space to a finite
spectral space form the filtered colimit of the sets of maps from its chosen finite stages. -/
noncomputable def isColimitAsProLimitYoneda (X Y : SpectralSpaceCat.{u}) [Finite Y] :
    IsColimit ((yoneda.obj Y).mapCocone (asProLimit X).cone.op) :=
  Types.FilteredColimit.isColimitOf' _ _
    (fun f ↦ by
      obtain ⟨i, g, hg⟩ := exists_asProLimit_factorization (X := X) (Y := Y) f
      exact ⟨op i, g, hg.symm⟩)
    (fun i g g' h ↦ by
      refine ⟨i, 𝟙 _, congrArg _ ?_⟩
      -- Evaluate the Yoneda cocone, whose components are precomposition by the projections.
      change (asProLimit X).π.app i.unop ≫ g = (asProLimit X).π.app i.unop ≫ g' at h
      refine ConcreteCategory.hom_ext _ _ fun y ↦ ?_
      obtain ⟨x, rfl⟩ := asProLimit_π_app_surjective X i.unop y
      exact ConcreteCategory.congr_hom h x)

end TauCeti.SpectralSpaceCat
