/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import TauCeti.RepresentationTheory.Smooth.Colimits
import Mathlib.CategoryTheory.Generator.Preadditive
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift

/-!
# Smooth representations form a Grothendieck abelian category

Let `G` be a topological group and `A` a ring. A smooth vector is fixed by an open
subgroup `U`, so it is the image of the coset `U` under a morphism from the permutation
representation `A[G ⧸ U]`. Hence the representations `A[G ⧸ U]` form a separating class, also if `U`
runs only through a class of open subgroups that is cofinal among the open subgroups. Filtered
colimits are exact, because they are computed on the underlying modules. So the category of smooth
representations is Grothendieck abelian.

## Main results

* `TauCeti.SmoothRep.ab5OfSize`: filtered colimits of smooth representations are exact.
* `TauCeti.SmoothRep.isSeparating_ofMulAction_quotient`: the representations `A[G ⧸ K]` for
  `K ∈ 𝒦` form a separating class if each open subgroup contains a member of `𝒦`.
* `TauCeti.SmoothRep.isGrothendieckAbelian`: smooth representations form a Grothendieck abelian
  category.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §§1-2.
-/

public section

open CategoryTheory Limits Representation

universe u v w

namespace TauCeti.SmoothRep

variable (A : Type u) [Ring A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

variable (G) in
/-- Filtered colimits of smooth representations are exact. -/
instance ab5OfSize : AB5OfSize.{w, w} (SmoothRep.{w} A G) where
  ofShape J _ _ :=
    HasExactColimitsOfShape.domain_of_functor J
      (ι.{w} A G ⋙ forget₂ (Rep.{w} A G) (ModuleCat.{w} A))

/-- Let `𝒦` be a class of open subgroups of `G` such that each open subgroup contains a member of
`𝒦`. The permutation representations `A[G ⧸ K]` for `K ∈ 𝒦` form a separating class of smooth
representations. -/
theorem isSeparating_ofMulAction_quotient {𝒦 : Set (OpenSubgroup G)}
    (h𝒦 : ∀ U : OpenSubgroup G, ∃ K ∈ 𝒦, K ≤ U) :
    (ObjectProperty.ofObj fun K : 𝒦 ↦
      SmoothRep.of.{max u v} (ofMulAction A G (G ⧸ (K.val : Subgroup G)))).IsSeparating := by
  refine (Preadditive.isSeparating_iff _).2 fun V W f h ↦ ?_
  ext v
  -- The vector `v` is the image of the coset `K` for some `K ∈ 𝒦` in the stabilizer of `v`.
  obtain ⟨K, hK, hKv⟩ := h𝒦 ⟨V.obj.ρ.stabilizer v, IsSmooth.isOpen_stabilizer v⟩
  let g : SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G))) ⟶ V :=
    ObjectProperty.homMk (Rep.ofHom (V.obj.ρ.cosetLift (K : Subgroup G) v hKv))
  have hg : g.hom.hom (MonoidAlgebra.single ((1 : G) : G ⧸ (K : Subgroup G)) 1) = v := by
    simp [g]
  have h0 := h _ (ObjectProperty.ofObj_apply _ (⟨K, hK⟩ : 𝒦)) g
  rw [← hg]
  exact congr(($h0).hom.hom (MonoidAlgebra.single ((1 : G) : G ⧸ (K : Subgroup G)) 1))

/-- **Smooth representations form a Grothendieck abelian category.** The coproduct of the
permutation representations `A[G ⧸ U]` over all open subgroups `U` is a separator. -/
instance isGrothendieckAbelian :
    IsGrothendieckAbelian.{max u v} (SmoothRep.{max u v} A G) where
  hasSeparator :=
    have : HasCoproductsOfShape (Set.univ : Set (OpenSubgroup G)) (SmoothRep.{max u v} A G) :=
      hasCoproductsOfShape_of_small.{max u v} _ _
    ⟨_, (isSeparating_ofMulAction_quotient A
      (𝒦 := Set.univ) fun U ↦ ⟨U, trivial, le_rfl⟩).isSeparator_coproduct⟩

end TauCeti.SmoothRep
