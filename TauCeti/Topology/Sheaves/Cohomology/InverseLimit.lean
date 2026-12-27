/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Category.TopCat.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
import TauCeti.CategoryTheory.CofilteredSystem
import TauCeti.CategoryTheory.Limits.Types.SectionOfCone
import TauCeti.CategoryTheory.Sites.SheafCohomology.InverseLimit

/-!
# Cohomology of an inverse limit of abelian sheaves on a topological space

Let `F` be an inverse sequence of abelian sheaves on a topological space `X`, with limit sheaf
`c.pt`, and let `B` be a basis of the topology. Suppose that

* for `V ∈ B` and every `i`, the inverse system of the groups `Hⁱ(V, F.obj k)` is Mittag-Leffler;
* for `V ∈ B`, `i > 0` and `x ∈ V`, each compatible family of classes in `Hⁱ(V, F.obj k)` vanishes
  on some `W ∈ B` with `x ∈ W ⊆ V`, for all `k` at once.

This file compares the cohomology of `c.pt` with the limit of the cohomology groups of the sheaves
`F.obj k`.

## Main results

* `TopCat.surjective_sectionOfCone_functorH`: under these hypotheses, `Hⁿ(X, c.pt)` maps onto the
  limit of the groups `Hⁿ(X, F.obj k)`.
* `TopCat.bijective_sectionOfCone_functorH`: under these hypotheses, this map is bijective, if the
  groups `Hⁿ⁻¹(X, F.obj k)` are Mittag-Leffler.

## References

* A. Grothendieck, *Éléments de géométrie algébrique III₁*, Publ. Math. IHÉS 11 (1961), Chapter 0,
  Proposition 13.3.1.
-/

public section

universe v

open CategoryTheory Limits Opposite TopologicalSpace

namespace TopCat

variable {X : TopCat.{v}}
  [HasExt.{v} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{v})]
  {F : ℕᵒᵖ ⥤ CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{v}}

omit [HasExt.{v} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{v})] in
/-- The members of a basis cover every open set. -/
private theorem generate_mem_of_isBasis {B : Set (Opens X)} (hB : Opens.IsBasis B) (U : Opens X) :
    Sieve.generate (fun V (_ : V ⟶ U) ↦ V ∈ B) ∈ Opens.grothendieckTopology X U := by
  intro x hx
  obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.1 hB hx
  exact ⟨V, homOfLE hVU, ⟨V, 𝟙 V, homOfLE hVU, hV, Category.id_comp _⟩, hxV⟩

/-- Classes that vanish near each point of `V` vanish on a covering sieve of `V`. -/
private theorem exists_sieve_map_eq_zero {V : Opens X} (i : ℕ)
    (y : ∀ k, ((F.obj k).cohomologyPresheaf i).obj (op V))
    (h : ∀ x ∈ V, ∃ W, x ∈ W ∧ ∃ h : W ≤ V, ∀ k,
      ((F.obj k).cohomologyPresheaf i).map (homOfLE h).op (y k) = 0) :
    ∃ S ∈ Opens.grothendieckTopology X V, ∀ ⦃W⦄ (f : W ⟶ V), S f → ∀ k,
      ((F.obj k).cohomologyPresheaf i).map f.op (y k) = 0 := by
  let S : Sieve V :=
    { arrows := fun W f ↦ ∀ k, ((F.obj k).cohomologyPresheaf i).map f.op (y k) = 0
      downward_closed := fun {W W'} f hf g k ↦ by
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hf k, map_zero] }
  refine ⟨S, fun x hx ↦ ?_, fun _ _ h ↦ h⟩
  obtain ⟨W, hxW, h, hW⟩ := h x hx
  exact ⟨W, homOfLE h, hW, hxW⟩

/-- Let `F` be an inverse sequence of abelian sheaves on `X` with limit `c`, and `B` a basis of the
topology. Suppose that for `V ∈ B` the groups `Hⁱ(V, F.obj k)` are Mittag-Leffler in all degrees,
and that each compatible family of classes of positive degree over `V ∈ B` vanishes on a member of
`B` around each point of `V`. Then `Hⁿ(X, c.pt)` maps onto the limit of the groups
`Hⁿ(X, F.obj k)`. -/
theorem surjective_sectionOfCone_functorH {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (hML : ∀ V ∈ B, ∀ i, (F ⋙ CategoryTheory.Sheaf.cohomologyPresheafFunctor _ i ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
      CategoryTheory.forget AddCommGrpCat).IsMittagLeffler)
    (hzero : ∀ V ∈ B, ∀ i, ∀ y ∈ (F ⋙ CategoryTheory.Sheaf.cohomologyPresheafFunctor _ (i + 1) ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
        CategoryTheory.forget AddCommGrpCat).sections,
      ∀ x ∈ V, ∃ W ∈ B, x ∈ W ∧ ∃ h : W ≤ V, ∀ k,
        ((F.obj k).cohomologyPresheaf (i + 1)).map (homOfLE h).op (y k) = 0)
    {c : Cone F} (hc : IsLimit c) (n : ℕ) :
    Function.Surjective (Types.sectionOfCone
      ((CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology X) n ⋙
        CategoryTheory.forget AddCommGrpCat.{v}).mapCone c)) :=
  (Types.surjective_sectionOfCone_mapCone_iff (Functor.isoWhiskerRight
    (CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH _ n
      (isTerminalTop (α := Opens X))) (CategoryTheory.forget _)) c).1
    (CategoryTheory.Sheaf.surjective_sectionOfCone_cohomologyPresheaf hc
      (generate_mem_of_isBasis hB) hML (fun V hV i y hy ↦ exists_sieve_map_eq_zero (i + 1) y
        fun x hx ↦ (hzero V hV i y hy x hx).imp fun _ h ↦ h.2) n ⊤)

/-- Under the hypotheses of `surjective_sectionOfCone_functorH`, the map from `Hⁿ(X, c.pt)` to the
limit of the groups `Hⁿ(X, F.obj k)` is bijective, if the groups `Hⁿ⁻¹(X, F.obj k)` are
Mittag-Leffler (no condition for `n = 0`). -/
theorem bijective_sectionOfCone_functorH {B : Set (Opens X)} (hB : Opens.IsBasis B)
    (hML : ∀ V ∈ B, ∀ i, (F ⋙ CategoryTheory.Sheaf.cohomologyPresheafFunctor _ i ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
      CategoryTheory.forget AddCommGrpCat).IsMittagLeffler)
    (hzero : ∀ V ∈ B, ∀ i, ∀ y ∈ (F ⋙ CategoryTheory.Sheaf.cohomologyPresheafFunctor _ (i + 1) ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{v}).obj (op V) ⋙
        CategoryTheory.forget AddCommGrpCat).sections,
      ∀ x ∈ V, ∃ W ∈ B, x ∈ W ∧ ∃ h : W ≤ V, ∀ k,
        ((F.obj k).cohomologyPresheaf (i + 1)).map (homOfLE h).op (y k) = 0)
    {c : Cone F} (hc : IsLimit c) (n : ℕ)
    (h : ∀ i, i + 1 = n → (F ⋙ CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology X) i ⋙
      CategoryTheory.forget AddCommGrpCat.{v}).IsMittagLeffler) :
    Function.Bijective (Types.sectionOfCone
      ((CategoryTheory.Sheaf.functorH (Opens.grothendieckTopology X) n ⋙
        CategoryTheory.forget AddCommGrpCat.{v}).mapCone c)) := by
  refine ⟨?_, surjective_sectionOfCone_functorH hB hML hzero hc n⟩
  exact (Types.injective_sectionOfCone_mapCone_iff (Functor.isoWhiskerRight
    (CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH _ n
      (isTerminalTop (α := Opens X))) (CategoryTheory.forget _)) c).1
    (CategoryTheory.Sheaf.injective_sectionOfCone_cohomologyPresheaf hc
      (generate_mem_of_isBasis hB) hML (fun V hV i y hy ↦ exists_sieve_map_eq_zero (i + 1) y
        fun x hx ↦ (hzero V hV i y hy x hx).imp fun _ h ↦ h.2) n ⊤
      fun i hi ↦ (h i hi).of_iso (Functor.isoWhiskerLeft F (Functor.isoWhiskerRight
        (CategoryTheory.Sheaf.cohomologyPresheafEvaluationIsoFunctorH _ i
          (isTerminalTop (α := Opens X))) (CategoryTheory.forget _)).symm))

end TopCat
