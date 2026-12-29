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
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal

/-!
# Detecting zero complexes on a basis of opens

Let `Λ` be a ring and `X` a topological space in the same universe.

* `TopologicalSpace.Opens.IsBasis.isSeparating_extendByZero_constantSheaf`: on any basis of
  opens, the extensions by zero of the constant sheaves with value `Λ` separate morphisms
  of sheaves of left `Λ`-modules.
* `DerivedCategory.isZero_of_forall_hom_extendByZero_shift_of_isBasis`: the same sheaves in
  degree zero detect zero objects in the unbounded derived category by maps to all shifts.
* `DerivedCategory.isZero_of_forall_hom_extendByZero_shift`: on a prespectral space the
  compact opens suffice for this test.

## References

* P. Scholze, *Étale cohomology of diamonds*, Proposition 20.17, p. 121, for the analogous
  generation argument on a spatial diamond.
* Stacks Project, Tag 09SQ, for generation by a family in a triangulated category.
-/

public section

open CategoryTheory Limits TopologicalSpace Opposite

universe u v

variable {X : TopCat.{u}} {ι : Type*} {B : ι → Opens X}

/-- Extensions by zero of the constant sheaf with value the regular module over a ring
on the members of a basis separate morphisms of module sheaves. -/
theorem TopologicalSpace.Opens.IsBasis.isSeparating_extendByZero_constantSheaf
    (hB : Opens.IsBasis (Set.range B)) (Λ : Type u) [Ring Λ] :
    (ObjectProperty.ofObj fun i ↦ ((B i).extendByZero (ModuleCat.{u} Λ)).obj
      ((constantSheaf (Opens.grothendieckTopology (B i)) (ModuleCat.{u} Λ)).obj
        (ModuleCat.of Λ Λ))).IsSeparating := by
  intro F F' f g hfg
  refine CategoryTheory.Sheaf.hom_ext (TopCat.Sheaf.hom_ext F.obj F' hB fun i ↦ ?_)
  let adj := ((constantSheafAdj (Opens.grothendieckTopology (B i)) (ModuleCat.{u} Λ)
    isTerminalTop).comp ((B i).extendByZeroAdjunction (ModuleCat.{u} Λ))).ofNatIsoRight
      (B i).sheafRestrictSectionsTopIso.symm
  let ev := (sheafSections (Opens.grothendieckTopology X) (ModuleCat.{u} Λ)).obj (op (B i))
  refine (ModuleCat.isSeparator_of_isGenerator (ModuleCat.of Λ Λ)).def
    (ev.map f) (ev.map g) fun k ↦ ?_
  apply (adj.homEquiv (ModuleCat.of Λ Λ) F').symm.injective
  rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_right_symm]
  exact hfg _ ⟨i⟩ _

namespace DerivedCategory

/-- A complex of sheaves of modules over a ring is zero if all maps to its integral shifts
from the degree-zero extensions by zero of the constant regular module on a basis vanish. -/
theorem isZero_of_forall_hom_extendByZero_shift_of_isBasis {Λ : Type u} [Ring Λ]
    [HasDerivedCategory.{v} (X.Sheaf (ModuleCat.{u} Λ))]
    (A : DerivedCategory (X.Sheaf (ModuleCat.{u} Λ))) (hB : Opens.IsBasis (Set.range B))
    (h : ∀ i, ∀ n : ℤ,
      Subsingleton ((singleFunctor (X.Sheaf (ModuleCat.{u} Λ)) 0).obj
        (((B i).extendByZero (ModuleCat.{u} Λ)).obj
          ((constantSheaf (Opens.grothendieckTopology (B i)) (ModuleCat.{u} Λ)).obj
            (ModuleCat.of Λ Λ))) ⟶ A⟦n⟧)) : IsZero A := by
  refine isZero_of_isSeparating_of_forall_shift_hom_eq_zero
    (hB.isSeparating_extendByZero_constantSheaf Λ) ?_
  rintro _ ⟨i⟩ k
  exact (forall_shift_hom_eq_zero_iff _ A (add_neg_cancel k)).2 fun φ ↦ (h i (-k)).elim φ 0

/-- On a prespectral space, a complex of sheaves of modules over a ring is zero if every
map from the degree-zero extension by zero of the constant rank-one free module on any
compact open to any integral shift of the complex vanishes. -/
theorem isZero_of_forall_hom_extendByZero_shift {Λ : Type u} [Ring Λ]
    [PrespectralSpace X] [HasDerivedCategory.{v} (X.Sheaf (ModuleCat.{u} Λ))]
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
  exact isZero_of_forall_hom_extendByZero_shift_of_isBasis A hB fun U ↦ h U.val U.property

end DerivedCategory
