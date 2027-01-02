/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Center.Basic
import TauCeti.CategoryTheory.Generator.NatTrans
import TauCeti.RepresentationTheory.Smooth.Grothendieck

/-!
# Compatibility of central actions along a functor

Let `F` be a functor from smooth representations of a topological group `M` to a category `D`. An
element `z` of the centre of `D` and an element `y` of the smooth centre of `M` both act on the
objects `F(V)`: by `z_{F(V)}` and by `F(y_V)`. If `F` preserves epimorphisms and direct sums, the
two actions agree on every `F(V)` as soon as they agree on the permutation representations
`A[M ⧸ K]`, because every smooth representation is a quotient of a direct sum of these.

## Main results

* `CategoryTheory.CatCenter.app_eq_map_iff_ofMulAction_quotient`: the two actions agree iff they
  agree on `A[M ⧸ K]` for a cofinal family of open subgroups `K` of `M`.
-/

public section

open TauCeti CategoryTheory.Limits Representation

namespace CategoryTheory.CatCenter

universe u v

variable {A : Type u} [CommRing A] {M : Type v} [Group M] [TopologicalSpace M]

/-- Let `F` be a functor from smooth representations of `M` to a category `D` that preserves
epimorphisms and direct sums. An element `z` of the centre of `D` acts on every `F(V)` by the image
of an element `y` of the smooth centre of `M` iff this holds for the permutation representations of
a cofinal family of open subgroups. The family need not consist of compact subgroups. -/
theorem app_eq_map_iff_ofMulAction_quotient [SeparatelyContinuousMul M]
    {D : Type*} [Category* D] (z : CatCenter D) (y : SmoothCenter.{max u v} A M)
    (F : SmoothRep.{max u v} A M ⥤ D) [F.PreservesEpimorphisms]
    [∀ I : Type (max u v), PreservesColimitsOfShape (Discrete I) F]
    {𝒦 : Set (OpenSubgroup M)} (h𝒦 : ∀ U : OpenSubgroup M, ∃ K ∈ 𝒦, K ≤ U) :
    (∀ V, z.app (F.obj V) = F.map (y.app V)) ↔
      ∀ K ∈ 𝒦,
        let X := SmoothRep.of (ofMulAction A M (M ⧸ (K : Subgroup M)))
        z.app (F.obj X) = F.map (y.app X) := by
  refine ⟨fun h _ _ ↦ h _, fun h V ↦ ?_⟩
  let P := ObjectProperty.ofObj fun K : 𝒦 ↦
    SmoothRep.of.{max u v} (ofMulAction A M (M ⧸ (K.val : Subgroup M)))
  have hP : P.IsSeparating := SmoothRep.isSeparating_ofMulAction_quotient A h𝒦
  have hasCoproduct (W : SmoothRep.{max u v} A M) :
      HasCoproduct (P.coproductFromFamily W) :=
    have := hasCoproductsOfShape_of_small.{max u v} (SmoothRep.{max u v} A M)
      (CostructuredArrow P.ι W)
    inferInstance
  have preservesCoproduct (W : SmoothRep.{max u v} A M) :
      PreservesColimit (Discrete.functor (P.coproductFromFamily W)) F :=
    have := preservesColimitsOfShape_of_equiv
      (Discrete.equivalence (equivShrink.{max u v} (CostructuredArrow P.ι W))).symm F
    inferInstance
  -- Both actions are natural endomorphisms of `F`, by the unitors `F ⋙ 𝟭 D ≅ F` and `𝟭 _ ⋙ F ≅ F`.
  let α : F ⟶ F := F.rightUnitor.inv ≫ Functor.whiskerLeft F z.asHom ≫ F.rightUnitor.hom
  let β : F ⟶ F := F.leftUnitor.inv ≫ Functor.whiskerRight y.asHom F ≫ F.leftUnitor.hom
  have hα (W) : α.app W = z.app (F.obj W) := by simp [α]
  have hβ (W) : β.app W = F.map (y.app W) := by simp [β]
  have hαβ : α = β := hP.natTrans_ext fun X hX ↦ by
    obtain ⟨K⟩ := hX
    rw [hα, hβ]
    exact h K.val K.property
  rw [← hα, ← hβ, hαβ]

end CategoryTheory.CatCenter
