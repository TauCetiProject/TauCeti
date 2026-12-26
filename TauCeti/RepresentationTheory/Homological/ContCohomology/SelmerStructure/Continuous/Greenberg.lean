/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.TopRep.Subquotients
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
public import TauCeti.RepresentationTheory.Homological.ContCohomology.SelmerStructure.Continuous.Unramified

/-!
# Greenberg's local condition

Let `G` be a topological group, standing for a decomposition group `G_v` at a place above `p`,
`I ≤ G` a subgroup, standing for its inertia subgroup, and `X` a topological representation of
`G` with a `G`-stable submodule `F⁺X`. **Greenberg's local condition** is

```text
L^Gr = ker(H¹(G, X) → H¹(I, X ⧸ F⁺X)),
```

the classes whose image in `H¹(G, X ⧸ F⁺X)` is unramified. Only stability of `F⁺X` under `G`
is required, not under a global Galois group: for an elliptic curve with good ordinary reduction
at `p`, the ordinary line of `V_p E` is stable under `G_{ℚ_p}` but not under `G_ℚ`.

The condition is defined as the preimage of the unramified condition
`TauCeti.ContinuousCohomology.unramifiedCondition` of the quotient representation
`TopRep.quotient X F⁺X` under the coefficient map of the projection. It contains the unramified
classes of `X`, grows with `F⁺X`, is everything for `F⁺X = X` and is the unramified condition for
`F⁺X = 0`.

## Main definitions

* `TauCeti.ContinuousCohomology.greenbergCondition`: Greenberg's local condition.

## Main results

* `TauCeti.ContinuousCohomology.mem_greenbergCondition_iff`: a class satisfies Greenberg's
  condition exactly when its image in `H¹(G, X ⧸ F⁺X)` restricts to zero on `I`.
* `TauCeti.ContinuousCohomology.unramifiedCondition_le_greenbergCondition`: unramified classes
  satisfy Greenberg's condition.
* `TauCeti.ContinuousCohomology.greenbergCondition_mono`: the condition is monotone in `F⁺X`.
* `TauCeti.ContinuousCohomology.greenbergCondition_top`: for `F⁺X = X` it is the relaxed
  condition.
* `TauCeti.ContinuousCohomology.greenbergCondition_bot`: for `F⁺X = 0` it is the unramified
  condition.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  arXiv:2309.15692v2, §13.5.1, Definition 13.19(1).
* R. Greenberg, *Iwasawa theory for p-adic representations*, Adv. Stud. Pure Math. 17 (1989),
  §1.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

universe u v w

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Greenberg's local condition** `ker(H¹(G, X) → H¹(I, X ⧸ F))` for a subgroup `I` of `G` and
a `G`-stable submodule `F` of `X`: the classes whose image in `H¹(G, X ⧸ F)` is unramified. With
`G` a decomposition group at `p`, `I` its inertia subgroup and `F = F⁺X`, this is the ordinary
local condition of Greenberg's Selmer groups. -/
def greenbergCondition (I : Subgroup G) (X : TopRep.{max v w} R G) (F : Submodule R X.V)
    (hF : ∀ g x, x ∈ F → X.ρ g x ∈ F) : Submodule R (continuousCohomology 1 X) :=
  (unramifiedCondition I (TopRep.quotient X F hF)).comap
    ((continuousCohomologyFunctor _ _ 1).map (TopRep.quotientπ X F hF)).hom.toLinearMap

variable (I : Subgroup G) (X : TopRep.{max v w} R G) {F : Submodule R X.V}
  (hF : ∀ g x, x ∈ F → X.ρ g x ∈ F)

/-- Greenberg's condition is the preimage of the unramified condition of `X ⧸ F` under the
coefficient map of the projection `X ⟶ X ⧸ F`. -/
theorem greenbergCondition_def :
    greenbergCondition I X F hF =
      (unramifiedCondition I (TopRep.quotient X F hF)).comap
        ((continuousCohomologyFunctor _ _ 1).map (TopRep.quotientπ X F hF)).hom.toLinearMap :=
  (rfl)

variable {X} in
/-- A class satisfies Greenberg's condition exactly when its image in `H¹(G, X ⧸ F)` restricts
to zero on `I`. -/
@[simp]
theorem mem_greenbergCondition_iff {c : continuousCohomology 1 X} :
    c ∈ greenbergCondition I X F hF ↔
      res I (TopRep.quotient X F hF) 1
        ((continuousCohomologyFunctor _ _ 1).map (TopRep.quotientπ X F hF) c) = 0 :=
  mem_unramifiedCondition_iff I

/-- **Unramified classes satisfy Greenberg's condition.** -/
theorem unramifiedCondition_le_greenbergCondition :
    unramifiedCondition I X ≤ greenbergCondition I X F hF :=
  fun _ hc ↦ coeffMap_mem_unramifiedCondition I (TopRep.quotientπ X F hF) hc

/-- **Coefficient maps preserve Greenberg's condition**: a morphism `f : X ⟶ Y` carrying `F`
into a `G`-stable submodule `F'` of `Y` carries the Greenberg classes for `F` into those for `F'`,
through the induced map `X ⧸ F ⟶ Y ⧸ F'`. -/
theorem map_greenbergCondition_le {Y : TopRep.{max v w} R G} {F' : Submodule R Y.V}
    (hF' : ∀ g y, y ∈ F' → Y.ρ g y ∈ F') (f : X ⟶ Y) (hf : ∀ x ∈ F, f.hom x ∈ F') :
    (greenbergCondition I X F hF).map ((continuousCohomologyFunctor _ _ 1).map f).hom.toLinearMap ≤
      greenbergCondition I Y F' hF' := by
  rintro _ ⟨c, hc, rfl⟩
  have hq : ∀ x ∈ F, (f ≫ TopRep.quotientπ Y F' hF').hom x = 0 := fun x hx ↦ by
    rw [TopRep.comp_apply, TopRep.quotientπ_apply, Submodule.Quotient.mk_eq_zero]
    exact hf x hx
  rw [SetLike.mem_coe, mem_greenbergCondition_iff, ← mem_unramifiedCondition_iff] at hc
  rw [ContinuousLinearMap.coe_coe, mem_greenbergCondition_iff, ← mem_unramifiedCondition_iff]
  have := coeffMap_mem_unramifiedCondition I
    (TopRep.quotientDesc X F hF (f ≫ TopRep.quotientπ Y F' hF') hq) hc
  rwa
    [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
      TopRep.quotientπ_comp_quotientDesc,
    CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] at this

/-- **Greenberg's condition is monotone in the submodule**: enlarging `F` to `F'` enlarges the
condition. -/
theorem greenbergCondition_mono {F' : Submodule R X.V} (hF' : ∀ g x, x ∈ F' → X.ρ g x ∈ F')
    (h : F ≤ F') : greenbergCondition I X F hF ≤ greenbergCondition I X F' hF' := by
  intro c hc
  have := map_greenbergCondition_le I X hF hF' (𝟙 X) (fun x hx ↦ h hx)
    (Submodule.mem_map_of_mem hc)
  rwa [CategoryTheory.Functor.map_id] at this

/-- **For `F = X` Greenberg's condition is the relaxed condition**: `H¹(I, X ⧸ X) = 0`. -/
@[simp]
theorem greenbergCondition_top : greenbergCondition I X ⊤ (fun _ _ _ ↦ trivial) = ⊤ := by
  refine eq_top_iff.mpr fun c _ ↦ ?_
  -- Both `TopRep.res` and `TopRep.quotient` keep the underlying module, so the carrier is
  -- `X.V ⧸ ⊤`, which is a subsingleton.
  have : Subsingleton (TopRep.res (I.subtype : I →* G)
      (TopRep.quotient X ⊤ fun _ _ _ ↦ trivial)) :=
    inferInstanceAs (Subsingleton (X.V ⧸ (⊤ : Submodule R X.V)))
  have := subsingleton_continuousCohomology_of_subsingleton
    (TopRep.res (I.subtype : I →* G) (TopRep.quotient X ⊤ fun _ _ _ ↦ trivial)) 1
  exact (mem_greenbergCondition_iff I _).mpr (Subsingleton.elim _ _)

/-- **For `F = 0` Greenberg's condition is the unramified condition**: the projection
`X ⟶ X ⧸ 0` has a retraction, so its coefficient map on `H¹(I, -)` is injective. -/
@[simp]
theorem greenbergCondition_bot :
    greenbergCondition I X ⊥ (TopRep.bot_stable X) = unramifiedCondition I X := by
  refine le_antisymm (fun c hc ↦ ?_) (unramifiedCondition_le_greenbergCondition I X _)
  have hid : ∀ x ∈ (⊥ : Submodule R X.V), (𝟙 X : X ⟶ X).hom x = 0 := fun x hx ↦ by
    rw [(Submodule.mem_bot R).mp hx, _root_.map_zero]
  -- The retraction `X ⧸ 0 ⟶ X` of the projection exhibits `c` as a coefficient image of the
  -- class `(continuousCohomologyFunctor _ _ 1).map π c`, which is unramified on `X ⧸ 0`.
  have hc' : c =
    (continuousCohomologyFunctor _ _ 1).map
      (TopRep.quotientDesc X ⊥ (TopRep.bot_stable X) (𝟙 X) hid)
      ((continuousCohomologyFunctor _ _ 1).map (TopRep.quotientπ X ⊥ (TopRep.bot_stable X)) c) := by
    rw
      [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp,
        TopRep.quotientπ_comp_quotientDesc,
      CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  rw [mem_greenbergCondition_iff, ← mem_unramifiedCondition_iff] at hc
  rw [hc']
  exact coeffMap_mem_unramifiedCondition I _ hc

end TauCeti.ContinuousCohomology
