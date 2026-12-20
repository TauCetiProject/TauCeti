/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Comparison
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Restriction

/-!
# The unramified local condition on continuous cohomology

Let `G` be a topological group, standing for a decomposition group `G_v`, and `I ≤ G` a subgroup,
standing for its inertia subgroup `I_v`. For a topological representation `X` of `G` over a
topological ring `R` — a discrete torsion module, a compact lattice `T` or a rational
representation `V` — the **unramified condition** is the `R`-submodule

```text
H¹_ur(G, X) = ker(H¹(G, X) → H¹(I, X))
```

of Mathlib's continuous cohomology `continuousCohomology 1 X`, the kernel of restriction to `I`.
It is the local condition imposed at places away from `p` in a Selmer structure, and the
Greenberg condition of `TauCeti.ContinuousCohomology.greenbergCondition` is the preimage of the
unramified condition of a quotient of `X`.

Coefficient maps carry unramified classes to unramified classes, and the condition grows when the
subgroup shrinks. For a normal subgroup `I`, every class inflated from `H¹(G ⧸ I, Xᴵ)` is
unramified, with no hypothesis on `X`. When moreover `G` is compact, `I` is compact and `X` is a
discrete module, inflation–restriction identifies the unramified classes with the inflated
classes: this is the explicit exact sequence `TauCeti.ContCohomology.explicitInfRes_exact`,
transported to the canonical cohomology along the comparisons
`TauCeti.ContCohomology.explicitIso_res` and `TauCeti.ContCohomology.explicitIso_infl`.

## Main definitions

* `TauCeti.ContinuousCohomology.unramifiedCondition`: the kernel of restriction
  `H¹(G, X) → H¹(I, X)`.

## Main results

* `TauCeti.ContinuousCohomology.mem_unramifiedCondition_iff`: a class is unramified exactly when
  its restriction to `I` vanishes.
* `TauCeti.ContinuousCohomology.map_unramifiedCondition_le`: coefficient maps preserve
    unramified classes.
* `TauCeti.ContinuousCohomology.unramifiedCondition_antitone`: a class unramified for `I` is
  unramified for every smaller subgroup.
* `TauCeti.ContinuousCohomology.range_infl_le_unramifiedCondition`: inflated
    classes are unramified.
* `TauCeti.ContinuousCohomology.unramifiedCondition_ofDiscreteModule_eq_range`: for a discrete
  module over a compact group, the unramified classes are exactly the inflations from
  `H¹(G ⧸ I, Mᴵ)`.

## References

* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press,
  2000, Chapter I, §3.1, Definition 3.1, and Appendix B, Proposition 2.5(i).
* B. Mazur and K. Rubin, *Kolyvagin systems*, Mem. Amer. Math. Soc. 168 (2004),
  Definition 1.1.4.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

universe u v w

section General

variable {R : Type u} [Ring R] [TopologicalSpace R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The unramified condition** `H¹_ur(G, X) = ker(H¹(G, X) → H¹(I, X))` for a subgroup `I` of
`G`: the classes whose restriction to `I` vanishes. With `G` a decomposition group and `I` its
inertia subgroup, this is the unramified local condition of a Selmer structure. -/
def unramifiedCondition (I : Subgroup G) (X : TopRep.{max v w} R G) :
    Submodule R (continuousCohomology 1 X) :=
  LinearMap.ker (res I X 1).hom.toLinearMap

variable (I : Subgroup G) {X : TopRep.{max v w} R G}

/-- The unramified condition is the kernel of restriction to `I`. -/
theorem unramifiedCondition_def (X : TopRep.{max v w} R G) :
    unramifiedCondition I X = LinearMap.ker (res I X 1).hom.toLinearMap :=
  (rfl)

/-- A class is unramified exactly when its restriction to `I` vanishes. -/
@[simp]
theorem mem_unramifiedCondition_iff {c : continuousCohomology 1 X} :
    c ∈ unramifiedCondition I X ↔ res I X 1 c = 0 :=
  LinearMap.mem_ker

/-- **Coefficient maps preserve unramified classes**: by naturality of restriction, a morphism
`f : X ⟶ Y` carries the unramified classes of `X` into those of `Y`. -/
theorem map_unramifiedCondition_le {Y : TopRep.{max v w} R G} (f : X ⟶ Y) :
    (unramifiedCondition I X).map ((continuousCohomologyFunctor _ _ 1).map f).hom.toLinearMap ≤
        unramifiedCondition I Y := by
  rintro _ ⟨c, hc, rfl⟩
  rw [SetLike.mem_coe, mem_unramifiedCondition_iff] at hc
  rw [mem_unramifiedCondition_iff, ContinuousLinearMap.coe_coe, ← ConcreteCategory.comp_apply,
    coeffMap_comp_res, ConcreteCategory.comp_apply, hc, map_zero]

/-- A coefficient map sends an unramified class to an unramified class. -/
theorem coeffMap_mem_unramifiedCondition {Y : TopRep.{max v w} R G} (f : X ⟶ Y)
    {c : continuousCohomology 1 X} (hc : c ∈ unramifiedCondition I X) :
    (continuousCohomologyFunctor _ _ 1).map f c ∈ unramifiedCondition I Y :=
  map_unramifiedCondition_le I f (Submodule.mem_map_of_mem hc)

/-- **The unramified condition is antitone in the subgroup**: a class whose restriction to `J`
vanishes also restricts to zero on every subgroup `I ≤ J`. -/
theorem unramifiedCondition_antitone (X : TopRep.{max v w} R G) :
    Antitone fun I : Subgroup G ↦ unramifiedCondition I X := by
  intro I J h c hc
  rw [mem_unramifiedCondition_iff] at hc ⊢
  rw [← res_comp_resLE h, ConcreteCategory.comp_apply, hc, map_zero]

/-- **Inflated classes are unramified**: for a normal subgroup `N`, every class inflated from
`H¹(G ⧸ N, Xᴺ)` restricts to zero on `N`. -/
theorem range_infl_le_unramifiedCondition (N : Subgroup G) [N.Normal] (X : TopRep.{max v w} R G) :
    LinearMap.range (infl N X 1).hom.toLinearMap ≤ unramifiedCondition N X := by
  rintro _ ⟨x, rfl⟩
  exact res_infl_apply N X 0 x

end General

section Discrete

open ContCohomology

variable {G M : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
  [ContinuousSMul G M] (I : Subgroup G) [I.Normal] [CompactSpace I]

/-- **Inflation–restriction for the unramified condition.** For a discrete module `M` over a
compact group `G` and a compact normal subgroup `I`, the unramified classes of `H¹(G, M)` are
exactly the classes inflated from `H¹(G ⧸ I, Mᴵ)`. -/
theorem unramifiedCondition_ofDiscreteModule_eq_range :
    -- Universes pinned at `.{0, u, u}`, the levels the statement elaborates to, as in
    -- `TauCeti.ContCohomology.coeffMap_ofDiscreteModuleQuotient_comp_infl`.
    unramifiedCondition I (ofDiscreteModule ℤ G M) =
      LinearMap.range
          ((continuousCohomologyFunctor.{0, u, u} _ _ 1).map (ofDiscreteModuleQuotient G M I) ≫
        infl.{0, u, u} I (ofDiscreteModule ℤ G M) 1).hom.toLinearMap := by
  refine le_antisymm (fun c hc ↦ ?_) ?_
  · -- Read `c` and its restriction in the explicit model, where inflation–restriction is exact.
    obtain ⟨x, rfl⟩ :=
      (ConcreteCategory.bijective_of_isIso (explicitH1IsoContinuousCohomology G M).hom).2 c
    rw [mem_unramifiedCondition_iff, explicitIso_res] at hc
    have hx : discreteH1Equiv G M x ∈ (explicitRes1 G M I).ker := by
      rw [AddMonoidHom.mem_ker, ← AddEquiv.map_eq_zero_iff (discreteH1Equiv I M).symm,
        ← (ConcreteCategory.bijective_of_isIso
          (explicitH1IsoContinuousCohomology I M).hom).1.eq_iff' (map_zero _)]
      exact hc
    obtain ⟨y, hy⟩ := (explicitInfRes_exact G M I).ge hx
    refine ⟨(explicitH1IsoContinuousCohomology (G ⧸ I) _).hom ((discreteH1Equiv _ _).symm y), ?_⟩
    have := explicitIso_infl G M I ((discreteH1Equiv _ _).symm y)
    rw [AddEquiv.apply_symm_apply, hy, AddEquiv.symm_apply_apply] at this
    exact (ConcreteCategory.comp_apply _ _ _).trans this
  · rintro _ ⟨y, rfl⟩
    exact range_infl_le_unramifiedCondition I _
      ⟨(continuousCohomologyFunctor _ _ 1).map (ofDiscreteModuleQuotient G M I) y,
          (ConcreteCategory.comp_apply
        ((continuousCohomologyFunctor _ _ 1).map (ofDiscreteModuleQuotient G M I))
            (infl I (ofDiscreteModule ℤ G M) 1) y).symm⟩

end Discrete

end TauCeti.ContinuousCohomology
