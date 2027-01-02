/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Center.Basic
public import TauCeti.RepresentationTheory.Smooth.Grothendieck
import TauCeti.CategoryTheory.Generator.NatTrans

/-!
# Compatibility of central actions along a functor

Let `A` be a ring, and let `M` be a topological group with separately continuous multiplication. Let
`F` be a functor from smooth representations of `M` over `A` to a category `D`. An element `z` of
the centre of `D` and an element `y` of the centre of the category of smooth representations both
act on the objects `F(V)`: by `z_{F(V)}` and by `F(y_V)`. If `F` preserves epimorphisms and direct
sums, the two actions agree on every `F(V)` as soon as they agree on the permutation representations
`A[M ⧸ K]`, because every smooth representation is a quotient of a direct sum of these. It suffices
to take `K` in a family of open subgroups such that every open subgroup of `M` contains a member of
the family.

## Main results

* `CategoryTheory.CatCenter.app_eq_map_iff_ofMulAction_quotient`: the two actions agree iff they
  agree on `A[M ⧸ K]` for all `K` in a family of open subgroups of `M` such that every open subgroup
  of `M` contains a member of the family.
-/

public section

open TauCeti CategoryTheory.Limits Representation

namespace CategoryTheory.CatCenter

universe u v w

variable {A : Type u} [Ring A] {M : Type v} [Group M] [TopologicalSpace M]

/-- Let `M` be a topological group with separately continuous multiplication, and let `F` be a
functor from smooth representations of `M` to a category `D` that preserves epimorphisms and direct
sums. Let `𝒦` be a family of open subgroups such that every open subgroup of `M` contains a member
of `𝒦`. An element `z` of the centre of `D` acts on every `F(V)` by the image of an element `y` of
the centre of the category of smooth representations iff this holds for the permutation
representations `A[M ⧸ K]` with `K ∈ 𝒦`. The members of `𝒦` need not be compact.

The smooth representations can be on modules in a larger universe than that of `A` and `M`. Hence
the statement uses the lift of `M ⧸ K` to this universe. -/
theorem app_eq_map_iff_ofMulAction_quotient [SeparatelyContinuousMul M]
    {D : Type*} [Category* D] (z : CatCenter D) (y : CatCenter (SmoothRep.{max u v w} A M))
    (F : SmoothRep.{max u v w} A M ⥤ D) [F.PreservesEpimorphisms]
    [∀ I : Type (max u v w), PreservesColimitsOfShape (Discrete I) F]
    {𝒦 : Set (OpenSubgroup M)} (h𝒦 : ∀ U : OpenSubgroup M, ∃ K ∈ 𝒦, K ≤ U) :
    (∀ V, z.app (F.obj V) = F.map (y.app V)) ↔
      ∀ K ∈ 𝒦,
        let X := SmoothRep.of (ofMulAction A M (ULift.{w} (M ⧸ (K : Subgroup M))))
        z.app (F.obj X) = F.map (y.app X) := by
  refine ⟨fun h _ _ ↦ h _, fun h V ↦ ?_⟩
  let P := ObjectProperty.ofObj fun K : 𝒦 ↦
    SmoothRep.of.{max u v w} (ofMulAction A M (ULift.{w} (M ⧸ (K.val : Subgroup M))))
  have hP : P.IsSeparating := SmoothRep.isSeparating_ofMulAction_ulift_quotient.{u, v, w} A h𝒦
  have : Small.{max u v w} 𝒦 := small_lift.{v, max u w} 𝒦
  have hasCoproduct (W : SmoothRep.{max u v w} A M) :
      HasCoproduct (P.coproductFromFamily W) :=
    have := hasCoproductsOfShape_of_small.{max u v w} (SmoothRep.{max u v w} A M)
      (CostructuredArrow P.ι W)
    inferInstance
  have preservesCoproduct (W : SmoothRep.{max u v w} A M) :
      PreservesColimit (Discrete.functor (P.coproductFromFamily W)) F :=
    have := preservesColimitsOfShape_of_equiv
      (Discrete.equivalence (equivShrink.{max u v w} (CostructuredArrow P.ι W))).symm F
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
