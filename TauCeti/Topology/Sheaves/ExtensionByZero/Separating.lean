/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Spectral.Prespectral
public import TauCeti.Algebra.Category.ModuleCat.FilteredColimits
public import TauCeti.Algebra.Homology.DerivedCategory.Separating
public import TauCeti.Topology.Sheaves.ExtensionByZero
import TauCeti.Algebra.Category.ModuleCat.Generator

/-!
# Detecting zero complexes on a prespectral space

Let `X` be a prespectral space and `Λ` a ring in the same universe.
`DerivedCategory.isZero_of_forall_hom_extendByZero_shift` detects zero objects in the
unbounded derived category of sheaves of left `Λ`-modules on `X`. The test objects are the
extensions by zero of the constant sheaves with value `Λ` on the compact opens, in degree zero.

## References

* P. Scholze, *Étale cohomology of diamonds*, Proposition 20.17, p. 121, for the analogous
  generation argument on a spatial diamond.
* Stacks Project, Tag 09SQ, for generation by a family in a triangulated category.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u v

namespace DerivedCategory

/-- On a prespectral space, a complex of sheaves of modules over a ring is zero if every
map from the degree-zero extension by zero of the constant rank-one free module on any
compact open to any integral shift of the complex vanishes. -/
theorem isZero_of_forall_hom_extendByZero_shift {Λ : Type u} [Ring Λ]
    {X : TopCat.{u}} [PrespectralSpace X] [HasDerivedCategory.{v} (X.Sheaf (ModuleCat.{u} Λ))]
    (A : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ)))
    (h : ∀ U : Opens X, IsCompact (U : Set X) → ∀ n : ℤ,
      Subsingleton ((singleFunctor (X.Sheaf (ModuleCat.{u} Λ)) 0).obj
        ((U.extendByZero (ModuleCat.{u} Λ)).obj
          ((constantSheaf (Opens.grothendieckTopology U) (ModuleCat.{u} Λ)).obj
            (ModuleCat.of Λ Λ))) ⟶ A⟦n⟧)) : IsZero A := by
  let B := {U : Opens X | IsCompact (U : Set X)}
  have hB : Opens.IsBasis (Set.range (Subtype.val : B → Opens X)) := by
    rw [Subtype.range_val]
    exact PrespectralSpace.isBasis_opens X
  let G (U : B) := (U.val.extendByZero (ModuleCat.{u} Λ)).obj
    ((constantSheaf (Opens.grothendieckTopology U.val) (ModuleCat.{u} Λ)).obj (ModuleCat.of Λ Λ))
  have hG : (ObjectProperty.ofObj G).IsSeparating := by
    intro F F' f g hfg
    refine CategoryTheory.Sheaf.hom_ext (TopCat.Sheaf.hom_ext F.obj F' hB fun U ↦ ?_)
    let adj := ((constantSheafAdj (Opens.grothendieckTopology U.val) (ModuleCat.{u} Λ)
      isTerminalTop).comp (U.val.extendByZeroAdjunction (ModuleCat.{u} Λ))).ofNatIsoRight
        U.val.sheafRestrictSectionsTopIso.symm
    let ev := (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj (op U.val)
    refine (ModuleCat.isSeparator_of_isGenerator (ModuleCat.of Λ Λ)).def
      (ev.map f) (ev.map g) fun k ↦ ?_
    apply (adj.homEquiv (ModuleCat.of Λ Λ) F').symm.injective
    rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_right_symm]
    exact hfg _ ⟨U⟩ _
  refine isZero_of_isSeparating_of_forall_shift_hom_eq_zero hG ?_
  rintro _ ⟨U⟩ k f
  let e := (shiftEquiv _ k).toAdjunction.homEquiv ((singleFunctor _ 0).obj (G U)) A
  exact e.injective ((h U.val U.property (-k)).elim (e f) (e 0))

end DerivedCategory
