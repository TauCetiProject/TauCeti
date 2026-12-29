/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
public import TauCeti.Algebra.Category.ModuleCat.Topology.Iso
public import TauCeti.Algebra.Category.ModuleCat.Topology.Zero
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TopHomologySequence

/-!
# The long exact sequence of continuous cohomology in every degree

A short exact sequence `0 → A → B → C → 0` of discrete `G`-modules over a compact topological
group `G` induces a long exact sequence

```text
⋯ → Hⁿ(G, A) → Hⁿ(G, B) → Hⁿ(G, C) --δ--> Hⁿ⁺¹(G, A) → Hⁿ⁺¹(G, B) → ⋯
```

of Mathlib's canonical continuous cohomology `continuousCohomology n`, in every degree `n`. This
file constructs the connecting map `δ` and proves exactness at the three repeating nodes and
naturality of `δ` in compatible pairs: along a continuous homomorphism `φ : H →ₜ* G` of compact
groups, maps of short exact sequences that are equivariant along `φ` carry `δ` over `G` to `δ`
over `H`. Morphisms of short exact sequences over `G` and restriction to a compact subgroup are the
two instances stated here; inflation is stated in
`TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.ConnectingMap`.

The construction starts from the short complex of homogeneous-cochain complexes
`TauCeti.ContCohomology.DiscreteShortExact.continuousCochainsShortExact`, which becomes a short
exact sequence of cochain complexes of `ℤ`-modules after forgetting topologies. `TopModuleCat ℤ`
is not abelian, so the snake lemma (`CategoryTheory.ShortComplex.ShortExact.δ`) is applied in
`ModuleCat ℤ`. The
forgetful functor `TopModuleCat ℤ ⥤ ModuleCat ℤ` is both a left and a right adjoint, so it
preserves homology, and `CategoryTheory.ShortComplex.mapHomologyIso` identifies the homology of the
forgotten complexes with the underlying modules of continuous cohomology. This produces `δ` as a
linear map. It is continuous because continuous cohomology of a discrete representation of a
compact group is discrete (`TauCeti.discreteTopology_continuousCohomology`), so `δ` is a morphism
in `TopModuleCat ℤ`. After forgetting topologies it is the connecting map
`CategoryTheory.ShortComplex.TopShortExact.delta` of the long exact sequence for topological
coefficients (`forget₂_map_delta_eq_topShortExact_delta`), from which the computation on
representatives and the exactness statements are transported. The naturality squares are
transported from `ModuleCat ℤ` in the same way.

The coefficient maps are the images under `continuousCohomologyFunctor` of the canonical
coefficient maps `TauCeti.ofDiscreteModuleMap`, the form in which a consumer meets them.

## Main definitions

* `TauCeti.ContCohomology.DiscreteShortExact.delta`: the connecting map
  `Hⁿ(G, C) ⟶ Hⁿ⁺¹(G, A)` in `TopModuleCat ℤ`.

## Main results

* `TauCeti.ContCohomology.DiscreteShortExact.forget₂_map_delta_eq_topShortExact_delta`: `δ` is
  the connecting map of the long exact sequence for topological coefficients.
* `TauCeti.ContCohomology.DiscreteShortExact.delta_apply`: `δ` on representatives: lift a
  cocycle on `C` to a cochain on `B`, differentiate, and read the result as a cocycle on `A`.
* `TauCeti.ContCohomology.DiscreteShortExact.isIso_delta`: `δ` is an isomorphism when `Hⁿ(G, B)`
  and `Hⁿ⁺¹(G, B)` vanish.
* `TauCeti.ContCohomology.DiscreteShortExact.longExact_exact₁`,
  `longExact_exact₂` and `longExact_exact₃`: exactness at `Hⁿ⁺¹(G, A)`, `Hⁿ(G, B)` and
  `Hⁿ(G, C)`.
* `TauCeti.ContCohomology.DiscreteShortExact.coeffMap_proj_injective` and
  `coeffMap_incl_injective`: `Hⁿ(G, B) → Hⁿ(G, C)` is injective when `Hⁿ(G, A)` vanishes, and
  `Hⁿ⁺¹(G, A) → Hⁿ⁺¹(G, B)` is injective when `Hⁿ(G, C)` vanishes.
* `TauCeti.ContCohomology.DiscreteShortExact.coeffMap_proj_surjective`: `Hⁿ(G, B) → Hⁿ(G, C)` is
  surjective when `Hⁿ⁺¹(G, A)` vanishes.
* `TauCeti.ContCohomology.DiscreteShortExact.delta_map`: the maps induced by compatible pairs
  commute with `δ`.
* `TauCeti.ContCohomology.DiscreteShortExact.delta_naturality`: a morphism of short exact
  sequences commutes with `δ`.
* `TauCeti.ContCohomology.DiscreteShortExact.delta_res`: restriction to a compact subgroup
  commutes with `δ`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  (1.3.2) (the long exact cohomology sequence of a short exact sequence of discrete modules) and
  Ch. I, §5 (compatibility of the connecting maps with change of groups).
-/

public section

open CategoryTheory

namespace TauCeti

namespace ContCohomology.DiscreteShortExact

open _root_.ContinuousCohomology _root_.TauCeti _root_.TauCeti.ContinuousCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type u} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  {C : Type u} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- **The connecting map of continuous cohomology** `δ : Hⁿ(G, C) ⟶ Hⁿ⁺¹(G, A)` attached to a
short exact sequence `0 → A → B → C → 0` of discrete `G`-modules over a compact group, in every
degree `n`. It is the connecting map `CategoryTheory.ShortComplex.TopShortExact.delta` of the
topologically short exact sequence `S.toShortComplex` (`forget₂_map_delta_eq_topShortExact_delta`);
it is continuous because its source is discrete. -/
noncomputable def delta (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ G C) ⟶
      continuousCohomology (n + 1) (ofDiscreteModule ℤ G A) :=
  TopModuleCat.ofHom
    ⟨(S.topShortExact.delta n).hom,
      -- The expected type presents the source through Mathlib's homology data rather than as
      -- `continuousCohomology n _`, so the discreteness instance is supplied by name.
      @continuous_of_discreteTopology _ _ (discreteTopology_continuousCohomology _ n) _ _ _⟩

/-- **`δ` is the connecting map for topological coefficients.** After forgetting topologies, the
connecting map of a short exact sequence of discrete modules is the connecting map
`CategoryTheory.ShortComplex.TopShortExact.delta` of the topologically short exact sequence
`S.toShortComplex`. -/
theorem forget₂_map_delta_eq_topShortExact_delta (n : ℕ) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (S.delta n) = S.topShortExact.delta n := by
  -- `delta` is defined from `S.topShortExact.delta`. The `rfl` tactic checks this inside the
  -- proof; the term `rfl` is rejected because the body of `delta` is not exposed.
  rfl

/-- **The connecting map on representatives.** Let `z₃` be a homogeneous `n`-cocycle with values in
`C`, `x₂` a homogeneous `n`-cochain with values in `B` lifting it, and `z₁` a homogeneous
`(n + 1)`-cocycle with values in `A` whose image in `B` is the differential of `x₂`. Then `δ` sends
the class of `z₃` to the class of `z₁`. This is the continuous counterpart of Mathlib's
`CategoryTheory.ShortComplex.ShortExact.δ_apply`, and the form in which `δ` is compared with
explicit connecting maps. -/
theorem delta_apply (n : ℕ) (z₃ : cocycles (ofDiscreteModule ℤ G C) n)
    (x₂ : S.continuousCochainsShortExact.X₂.X n)
    (hx₂ : (S.continuousCochainsShortExact.g.f n).hom x₂ =
      (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C)).iCycles n z₃)
    (z₁ : cocycles (ofDiscreteModule ℤ G A) (n + 1))
    (hx₁ : (S.continuousCochainsShortExact.f.f (n + 1)).hom
        ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G A)).iCycles (n + 1) z₁) =
      (S.continuousCochainsShortExact.X₂.d n (n + 1)).hom x₂) :
    (S.delta n).hom (π (ofDiscreteModule ℤ G C) n z₃) =
      π (ofDiscreteModule ℤ G A) (n + 1) z₁ :=
  (ConcreteCategory.congr_hom (S.forget₂_map_delta_eq_topShortExact_delta n) _).trans
    (S.topShortExact.delta_apply n z₃ x₂ (by simp only [cochainsResMap_id_eq]; exact hx₂) z₁
      (by simp only [cochainsResMap_id_eq]; exact hx₁))

omit [CompactSpace G] in
/-- The data `TauCeti.ContCohomology.DiscreteShortExact.delta_apply` computes the connecting map
from: a lift `x₂` of the cocycle `z` to `B`, and a cocycle `z₁` on `A` whose image is `d x₂`. -/
theorem exists_delta_witness (m : ℕ)
    (z : cocycles (ofDiscreteModule ℤ G C) m) :
    ∃ (x₂ : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G B)).X m)
      (z₁ : cocycles (ofDiscreteModule ℤ G A) (m + 1)),
      (S.continuousCochainsShortExact.g.f m).hom x₂ =
          (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C)).iCycles m z ∧
        (S.continuousCochainsShortExact.f.f (m + 1)).hom
            ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G A)).iCycles (m + 1) z₁) =
          ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G B)).d m (m + 1)).hom x₂ := by
  obtain ⟨x₂, z₁, h₂, h₁⟩ := S.topShortExact.exists_delta_witness m z
  simp only [cochainsResMap_id_eq] at h₂ h₁
  exact ⟨x₂, z₁, h₂, h₁⟩

/-- **The connecting map is an isomorphism when the middle term is acyclic in the two adjacent
degrees**: if `Hⁿ(G, B)` and `Hⁿ⁺¹(G, B)` vanish, then `δ : Hⁿ(G, C) ⟶ Hⁿ⁺¹(G, A)` is an
isomorphism of topological modules. This is the snake-lemma statement
`CategoryTheory.ShortComplex.ShortExact.isIso_δ` on the forgotten cochain complexes, transported
to the discrete cohomology modules. -/
theorem isIso_delta (n : ℕ) [Subsingleton (continuousCohomology n (ofDiscreteModule ℤ G B))]
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G B))] :
    IsIso (S.delta n) := by
  -- the middle term of the forgotten cochain sequence has zero homology in the two degrees
  have hzero (m : ℕ) [Subsingleton (continuousCohomology m (ofDiscreteModule ℤ G B))] :
      Limits.IsZero ((S.continuousCochainsShortExact.map
        ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapHomologicalComplex _)).X₂.homology m) :=
    ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map_isZero (TopModuleCat.isZero_of_subsingleton
      (continuousCohomology m (ofDiscreteModule ℤ G B)))).of_iso
      ((S.continuousCochainsShortExact.X₂.sc m).mapHomologyIso
        (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)))
  have : IsIso ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (S.delta n)) := by
    rw [S.forget₂_map_delta_eq_topShortExact_delta, ShortComplex.TopShortExact.delta_def]
    -- the objects of the composite match the ends of the two `mapHomologyIso`s only after
    -- unfolding, which instance resolution does not do, so the instances are given by hand
    exact IsIso.comp_isIso' (Iso.isIso_inv _) (IsIso.comp_isIso'
      (S.continuousCochainsShortExact_shortExact_moduleCat.isIso_δ n (n + 1) rfl
        (hzero n) (hzero (n + 1)))
      (Iso.isIso_hom _))
  exact TopModuleCat.isIso_of_isIso_forget₂_map _

/-- **Exactness at `Hⁿ⁺¹(G, A)`**: the image of the connecting map `Hⁿ(G, C) ⟶ Hⁿ⁺¹(G, A)` is
the kernel of the coefficient map induced by `A → B`. -/
theorem longExact_exact₁ (n : ℕ) :
    Function.Exact (M := continuousCohomology n (ofDiscreteModule ℤ G C))
      (N := continuousCohomology (n + 1) (ofDiscreteModule ℤ G A))
      (P := continuousCohomology (n + 1) (ofDiscreteModule ℤ G B)) (S.delta n)
      ((continuousCohomologyFunctor ℤ G (n + 1)).map
        (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant)) := by
  -- The underlying maps are those of the general sequence for topological coefficients.
  have h := S.topShortExact.longExact_exact₁ n
  rwa [← S.forget₂_map_delta_eq_topShortExact_delta] at h

omit [CompactSpace G] in
/-- **Exactness at `Hⁿ(G, B)`**: the image of the coefficient map induced by `A → B` is the
kernel of the coefficient map induced by `B → C`. No connecting map is involved, so `G`
need not be compact. -/
theorem longExact_exact₂ (n : ℕ) :
    Function.Exact (M := continuousCohomology n (ofDiscreteModule ℤ G A))
      (N := continuousCohomology n (ofDiscreteModule ℤ G B))
      (P := continuousCohomology n (ofDiscreteModule ℤ G C))
      ((continuousCohomologyFunctor ℤ G n).map
        (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant))
      ((continuousCohomologyFunctor ℤ G n).map
        (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant)) :=
  S.topShortExact.longExact_exact₂ n

/-- **Exactness at `Hⁿ(G, C)`**: the image of the coefficient map induced by `B → C` is the
kernel of the connecting map `Hⁿ(G, C) ⟶ Hⁿ⁺¹(G, A)`. -/
theorem longExact_exact₃ (n : ℕ) :
    Function.Exact (M := continuousCohomology n (ofDiscreteModule ℤ G B))
      (N := continuousCohomology n (ofDiscreteModule ℤ G C))
      (P := continuousCohomology (n + 1) (ofDiscreteModule ℤ G A))
      ((continuousCohomologyFunctor ℤ G n).map
        (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant)) (S.delta n) := by
  -- The underlying maps are those of the general sequence for topological coefficients.
  have h := S.topShortExact.longExact_exact₃ n
  rwa [← S.forget₂_map_delta_eq_topShortExact_delta] at h

-- The `simp` lemmas below state their coefficient maps through `dsimp% only`: Mathlib's
-- `continuousCohomologyFunctor` is an `abbrev`, which `simp` unfolds to a `homologyMap` before it
-- looks a term up, so the plain `(continuousCohomologyFunctor _ _ n).map f` form is never found.
/-- The connecting map kills the image of `Hⁿ(G, B) → Hⁿ(G, C)`. -/
@[reassoc (attr := simp)]
theorem coeffMap_proj_comp_delta (n : ℕ) :
    (dsimp% only [Functor.comp_map, HomologicalComplex.homologyFunctor_map]
      ((continuousCohomologyFunctor _ _ n).map
        (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant))) ≫ S.delta n = 0 :=
  ConcreteCategory.hom_ext _ _ fun x ↦ (S.longExact_exact₃ n).apply_apply_eq_zero x

/-- The coefficient map `Hⁿ⁺¹(G, A) → Hⁿ⁺¹(G, B)` kills the image of the connecting map. -/
@[reassoc (attr := simp)]
theorem delta_comp_coeffMap_incl (n : ℕ) :
    S.delta n ≫
      (dsimp% only [Functor.comp_map, HomologicalComplex.homologyFunctor_map]
        ((continuousCohomologyFunctor _ _ (n + 1)).map
          (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant))) =
      0 :=
  ConcreteCategory.hom_ext _ _ fun x ↦ (S.longExact_exact₁ n).apply_apply_eq_zero x

omit [CompactSpace G] in
/-- If `Hⁿ(G, A)` vanishes, the coefficient map `Hⁿ(G, B) → Hⁿ(G, C)` is injective, by exactness
at `Hⁿ(G, B)`. -/
theorem coeffMap_proj_injective {n : ℕ}
    [Subsingleton (continuousCohomology n (ofDiscreteModule ℤ G A))] :
    Function.Injective (α := continuousCohomology n (ofDiscreteModule ℤ G B))
      (β := continuousCohomology n (ofDiscreteModule ℤ G C))
      ((continuousCohomologyFunctor ℤ G n).map
        (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant)) :=
  (LinearMap.injective_iff_eq_zero_of_exact (S.longExact_exact₂ n)).2
    (Subsingleton.elim _ _)

omit [CompactSpace G] in
/-- If `Hⁿ(G, C)` vanishes, the coefficient map `Hⁿ⁺¹(G, A) → Hⁿ⁺¹(G, B)` is injective, by
exactness at `Hⁿ⁺¹(G, A)`. The group need not be compact. -/
theorem coeffMap_incl_injective {n : ℕ}
    [Subsingleton (continuousCohomology n (ofDiscreteModule ℤ G C))] :
    Function.Injective (α := continuousCohomology (n + 1) (ofDiscreteModule ℤ G A))
      (β := continuousCohomology (n + 1) (ofDiscreteModule ℤ G B))
      ((continuousCohomologyFunctor ℤ G (n + 1)).map
        (ofDiscreteModuleMap S.incl.toIntLinearMap S.incl_equivariant)) :=
  (LinearMap.injective_iff_eq_zero_of_exact (S.topShortExact.longExact_exact₁ n)).2
    (LinearMap.ext fun c ↦ (congrArg _
      (Subsingleton.elim (α := continuousCohomology n (ofDiscreteModule ℤ G C)) c 0)).trans
        (_root_.map_zero (S.topShortExact.delta n).hom))

omit [CompactSpace G] in
/-- If `Hⁿ⁺¹(G, A)` vanishes, the coefficient map `Hⁿ(G, B) → Hⁿ(G, C)` is surjective, by
exactness at `Hⁿ(G, C)`: the connecting map `δ : Hⁿ(G, C) ⟶ Hⁿ⁺¹(G, A)` is zero, so every class
of `Hⁿ(G, C)` lies in its kernel, which is the image of `Hⁿ(G, B)`. The group need not be
compact. -/
theorem coeffMap_proj_surjective {n : ℕ}
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G A))] :
    Function.Surjective (α := continuousCohomology n (ofDiscreteModule ℤ G B))
      (β := continuousCohomology n (ofDiscreteModule ℤ G C))
      ((continuousCohomologyFunctor ℤ G n).map
        (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant)) :=
  (LinearMap.surjective_iff_eq_zero_of_exact (S.topShortExact.longExact_exact₃ n)).2
    (LinearMap.ext fun _ ↦
      Subsingleton.elim (α := continuousCohomology (n + 1) (ofDiscreteModule ℤ G A)) _ _)

omit [CompactSpace G] in
/-- Let `0 → K → M → I → 0` and `0 → I → M → Q → 0` be short exact sequences of discrete
`G`-modules such that the composite `M → I → M` is multiplication by `p`. If `Hʲ⁺¹(G, K)` and
`Hʲ(G, Q)` vanish, then multiplication by `p` is injective on `Hʲ⁺¹(G, M)`. -/
theorem nsmul_right_injective_of_shortExact {p : ℕ} {K M I Q : Type u}
    [AddCommGroup K] [TopologicalSpace K] [DiscreteTopology K] [DistribMulAction G K]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [ContinuousSMul G M]
    [AddCommGroup I] [TopologicalSpace I] [DiscreteTopology I] [DistribMulAction G I]
    [AddCommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q] [DistribMulAction G Q]
    (S₁ : DiscreteShortExact G K M I) (S₂ : DiscreteShortExact G I M Q)
    (hS : ∀ m, S₂.incl (S₁.proj m) = p • m) (j : ℕ)
    [Subsingleton (continuousCohomology (j + 1) (ofDiscreteModule ℤ G K))]
    [Subsingleton (continuousCohomology j (ofDiscreteModule ℤ G Q))] :
    Function.Injective
      fun x : continuousCohomology (j + 1) (ofDiscreteModule ℤ G M) ↦ p • x := by
  -- `Hʲ⁺¹(G, M) → Hʲ⁺¹(G, I)` and `Hʲ⁺¹(G, I) → Hʲ⁺¹(G, M)` are injective
  have hinj₁ := S₁.coeffMap_proj_injective (n := j + 1)
  have hinj₂ := S₂.coeffMap_incl_injective (n := j)
  -- multiplication by `p` on `M`, as the composite `M → I → M`
  have hfac : ofDiscreteModuleMap (nsmulAddMonoidHom p : M →+ M).toIntLinearMap
        (fun g m ↦ smul_comm p g m) =
      ofDiscreteModuleMap S₁.proj.toIntLinearMap S₁.proj_equivariant ≫
        ofDiscreteModuleMap S₂.incl.toIntLinearMap S₂.incl_equivariant := by
    ext (m : M)
    have h := TopRep.comp_apply (ofDiscreteModuleMap S₁.proj.toIntLinearMap S₁.proj_equivariant)
      (ofDiscreteModuleMap S₂.incl.toIntLinearMap S₂.incl_equivariant) m
    refine (ofDiscreteModuleMap_hom_apply _ _ m).trans (.symm (h.trans ?_))
    refine (ofDiscreteModuleMap_hom_apply _ _ _).trans
      ((congrArg S₂.incl.toIntLinearMap (ofDiscreteModuleMap_hom_apply _ _ m)).trans ?_)
    exact (hS m).trans (nsmulAddMonoidHom_apply p m).symm
  have hmap : (continuousCohomologyFunctor ℤ G (j + 1)).map
      (ofDiscreteModuleMap (nsmulAddMonoidHom p : M →+ M).toIntLinearMap
        (fun g m ↦ smul_comm p g m)) =
      p • 𝟙 (continuousCohomology (j + 1) (ofDiscreteModule ℤ G M)) :=
    ContinuousCohomology.coeffMap_nsmulAddMonoidHom (G := G) p (j + 1)
  rw [hfac, CategoryTheory.Functor.map_comp] at hmap
  have hinj : Function.Injective
      (p • 𝟙 (continuousCohomology (j + 1) (ofDiscreteModule ℤ G M))).hom := by
    rw [← hmap]
    exact hinj₂.comp hinj₁
  refine fun x y hxy ↦ hinj ?_
  simpa only [TopModuleCat.hom_nsmul, smul_apply, TopModuleCat.hom_id,
    ContinuousLinearMap.id_apply] using hxy

section Map

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  {A' : Type u} [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A']
    [DistribMulAction H A']
  {B' : Type u} [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B']
    [DistribMulAction H B'] [ContinuousSMul H B']
  {C' : Type u} [AddCommGroup C'] [TopologicalSpace C'] [DiscreteTopology C']
    [DistribMulAction H C']

omit [CompactSpace G] [CompactSpace H] in
/-- Compatible pairs `(φ, f)` and `(φ, f')` and equivariant coefficient maps `i` and `j`
induce a commuting square of homogeneous-cochain complexes when `f' (i m) = j (f m)` for every
`m : M`. -/
private theorem cochainsMap_comp_cochainsMap_id
    {M M' : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [AddCommGroup M'] [TopologicalSpace M'] [DiscreteTopology M']
    [DistribMulAction G M']
    {N N' : Type u} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N]
    [DistribMulAction H N] [AddCommGroup N'] [TopologicalSpace N'] [DiscreteTopology N']
    [DistribMulAction H N'] (φ : H →ₜ* G)
    (f : M →+ N) (hf : ∀ (h : H) (m : M), f (φ h • m) = h • f m)
    (f' : M' →+ N') (hf' : ∀ (h : H) (m : M'), f' (φ h • m) = h • f' m)
    (i : M →+ M') (hi : ∀ (g : G) (m : M), i (g • m) = g • i m)
    (j : N →+ N') (hj : ∀ (h : H) (n : N), j (h • n) = h • j n)
    (hcomm : ∀ m : M, f' (i m) = j (f m)) :
    cochainsResMap φ (ofDiscreteModulePair (φ : H →* G) f.toIntLinearMap hf) ≫
        (homogeneousCochainsFunctor ℤ H).map (ofDiscreteModuleMap j.toIntLinearMap hj) =
      (homogeneousCochainsFunctor ℤ G).map (ofDiscreteModuleMap i.toIntLinearMap hi) ≫
        cochainsResMap φ (ofDiscreteModulePair (φ : H →* G) f'.toIntLinearMap hf') := by
  rw [← cochainsResMap_id_eq, ← cochainsResMap_id_eq]
  -- Both compositions act along `φ`; equality reduces to the coefficient maps on elements.
  exact (cochainsResMap_comp φ (ContinuousMonoidHom.id H) _ _).symm.trans <|
    (congrArg (cochainsResMap φ) <| by
      ext (m : M)
      exact (congrArg j
        (ofDiscreteModulePair_hom_apply (φ : H →* G) f.toIntLinearMap hf m)).trans <|
          (hcomm m).symm.trans
            (ofDiscreteModulePair_hom_apply (φ : H →* G) f'.toIntLinearMap hf' (i m)).symm).trans <|
    cochainsResMap_comp (ContinuousMonoidHom.id G) φ _ _

/-- **Naturality of the connecting map in compatible pairs.** Let `φ : H →ₜ* G` be a continuous
homomorphism of compact groups, `S` a short exact sequence of discrete `G`-modules and `T` one of
discrete `H`-modules, and let `fA`, `fB`, `fC` be additive maps from the terms of `S` to those of
`T` that are equivariant along `φ` (`f (φ h • x) = h • f x`) and commute with the inclusions and
the projections. Then the maps these compatible pairs induce on continuous cohomology carry the
connecting map of `S` to that of `T`:

```text
Hⁿ(G, C) ---δ---> Hⁿ⁺¹(G, A)
   |                  |
 (φ, fC)            (φ, fA)
   v                  v
Hⁿ(H, C') --δ--> Hⁿ⁺¹(H, A')
```

Coefficient maps (`delta_naturality`, at `φ = id`), restriction (`delta_res`) and inflation
(`delta_infl`) are instances of this square. -/
@[reassoc]
theorem delta_map (T : DiscreteShortExact H A' B' C') (φ : H →ₜ* G)
    (fA : A →+ A') (fB : B →+ B') (fC : C →+ C')
    (hA : ∀ (h : H) (a : A), fA (φ h • a) = h • fA a)
    (hB : ∀ (h : H) (b : B), fB (φ h • b) = h • fB b)
    (hC : ∀ (h : H) (c : C), fC (φ h • c) = h • fC c)
    (hincl : ∀ a : A, fB (S.incl a) = T.incl (fA a))
    (hproj : ∀ b : B, fC (S.proj b) = T.proj (fB b)) (n : ℕ) :
    S.delta n ≫ resMap φ (ofDiscreteModulePair (φ : H →* G) fA.toIntLinearMap hA) (n + 1) =
      resMap φ (ofDiscreteModulePair (φ : H →* G) fC.toIntLinearMap hC) n ≫ T.delta n := by
  -- The morphism of short exact sequences of homogeneous-cochain complexes given by the three
  -- compatible pairs, and its image on the forgotten complexes.
  let ψ : S.toShortComplex.map (homogeneousCochainsFunctor ℤ G) ⟶
      T.toShortComplex.map (homogeneousCochainsFunctor ℤ H) :=
    ShortComplex.homMk
      (cochainsResMap φ (ofDiscreteModulePair (φ : H →* G) fA.toIntLinearMap hA))
      (cochainsResMap φ (ofDiscreteModulePair (φ : H →* G) fB.toIntLinearMap hB))
      (cochainsResMap φ (ofDiscreteModulePair (φ : H →* G) fC.toIntLinearMap hC))
      (cochainsMap_comp_cochainsMap_id φ fA hA fB hB S.incl S.incl_equivariant T.incl
        T.incl_equivariant hincl)
      (cochainsMap_comp_cochainsMap_id φ fB hB fC hC S.proj S.proj_equivariant T.proj
        T.proj_equivariant hproj)
  let Φ := ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).mapHomologicalComplex _).mapShortComplex.map ψ
  -- Three commuting squares in `ModuleCat ℤ`: the snake-lemma naturality in the middle, and the
  -- compatible-pair maps read through `mapHomologyIso` on either side (`forget₂_map_map`).
  have h := HomologicalComplex.HomologySequence.δ_naturality Φ
    S.continuousCochainsShortExact_shortExact_moduleCat
    T.continuousCochainsShortExact_shortExact_moduleCat n (n + 1) rfl
  have h₁ := (Iso.eq_inv_comp _).1 (forget₂_map_map φ
    (ofDiscreteModulePair (φ : H →* G) fA.toIntLinearMap hA) (n + 1))
  have h₃ := (Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans
    (forget₂_map_map φ (ofDiscreteModulePair (φ : H →* G) fC.toIntLinearMap hC) n).symm)
  apply (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map_injective
  rw [Functor.map_comp, Functor.map_comp, forget₂_map_delta_eq_topShortExact_delta,
    forget₂_map_delta_eq_topShortExact_delta, ShortComplex.TopShortExact.delta_def,
    ShortComplex.TopShortExact.delta_def]
  -- Paste the three squares. `Category.assoc` cannot be rewritten here because the objects of the
  -- two sides agree only after unfolding `continuousCohomology`.
  exact ((CommSq.mk h₃).horiz_comp ((CommSq.mk h).horiz_comp (CommSq.mk h₁))).w

end Map

section Naturality

variable {A' : Type u} [AddCommGroup A'] [TopologicalSpace A'] [DiscreteTopology A']
    [DistribMulAction G A']
  {B' : Type u} [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B']
    [DistribMulAction G B'] [ContinuousSMul G B']
  {C' : Type u} [AddCommGroup C'] [TopologicalSpace C'] [DiscreteTopology C']
    [DistribMulAction G C']

/-- **Naturality of the connecting map.** Equivariant maps `fA`, `fB`, `fC` from one short exact
sequence of discrete `G`-modules to another, commuting with the inclusions and the projections,
carry the connecting map of the first sequence to that of the second:

```text
Hⁿ(G, C) ---δ---> Hⁿ⁺¹(G, A)
   |                  |
   fC                 fA
   v                  v
Hⁿ(G, C') --δ--> Hⁿ⁺¹(G, A')
```
-/
@[reassoc]
theorem delta_naturality (T : DiscreteShortExact G A' B' C')
    (fA : A →+[G] A') (fB : B →+[G] B') (fC : C →+[G] C')
    (hincl : ∀ a : A, fB (S.incl a) = T.incl (fA a))
    (hproj : ∀ b : B, fC (S.proj b) = T.proj (fB b)) (n : ℕ) :
    S.delta n ≫
        (continuousCohomologyFunctor _ _ (n + 1)).map
          (ofDiscreteModuleMap fA.toAddMonoidHom.toIntLinearMap fun g a ↦ map_smul fA g a) =
      (continuousCohomologyFunctor _ _ n).map
        (ofDiscreteModuleMap fC.toAddMonoidHom.toIntLinearMap fun g c ↦ map_smul fC g c) ≫
        T.delta n := by
  -- A coefficient map is the compatible pair at `φ = id`.
  -- `_root_.map_smul` is named in full: the bare name also resolves to
  -- `ContinuousCohomology.map_smul`, and elaborating that failed alternative costs 0.05 s each.
  have hA : ofDiscreteModulePair (ContinuousMonoidHom.id G : G →* G)
      fA.toAddMonoidHom.toIntLinearMap (fun g a ↦ _root_.map_smul fA g a) =
      ofDiscreteModuleMap fA.toAddMonoidHom.toIntLinearMap fun g a ↦ _root_.map_smul fA g a :=
    ofDiscreteModulePair_eq_of_hom_apply _ _ _ _ fun _ ↦ rfl
  have hC : ofDiscreteModulePair (ContinuousMonoidHom.id G : G →* G)
      fC.toAddMonoidHom.toIntLinearMap (fun g c ↦ _root_.map_smul fC g c) =
      ofDiscreteModuleMap fC.toAddMonoidHom.toIntLinearMap fun g c ↦ _root_.map_smul fC g c :=
    ofDiscreteModulePair_eq_of_hom_apply _ _ _ _ fun _ ↦ rfl
  rw [continuousCohomologyFunctor_map, continuousCohomologyFunctor_map, ← hA, ← hC]
  exact S.delta_map T (ContinuousMonoidHom.id G) fA.toAddMonoidHom fB.toAddMonoidHom
    fC.toAddMonoidHom (fun g a ↦ _root_.map_smul fA g a) (fun g b ↦ _root_.map_smul fB g b)
    (fun g c ↦ _root_.map_smul fC g c) hincl hproj n

end Naturality

/-- **Restriction commutes with the connecting map.** For a compact subgroup `T` of `G`, restricting
the connecting map of `S` to `T` gives the connecting map of the restricted sequence
`S.restrict T`:

```text
Hⁿ(G, C) ---δ---> Hⁿ⁺¹(G, A)
   |                  |
  res                res
   v                  v
Hⁿ(T, C) ---δ---> Hⁿ⁺¹(T, A)
```

The restriction of `ofDiscreteModule ℤ G M` to `T` is `ofDiscreteModule ℤ T M` by definition
(`TauCeti.res_ofDiscreteModule`), which is how the two sides compose. -/
@[reassoc]
theorem delta_res (T : Subgroup G) [CompactSpace T] (n : ℕ) :
    S.delta n ≫ res T (ofDiscreteModule ℤ G A) (n + 1) =
      res T (ofDiscreteModule ℤ G C) n ≫ (S.restrict T).delta n := by
  -- Restriction is the compatible pair of the inclusion `T ↪ G` and the identity.
  have hA : ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype T : T →* G)
      (AddMonoidHom.id A).toIntLinearMap (fun _ _ ↦ rfl) =
      𝟙 (TopRep.res (T.subtype : T →* G) (ofDiscreteModule ℤ G A)) :=
    ofDiscreteModulePair_eq_of_hom_apply _ _ _ _ fun _ ↦ rfl
  have hC : ofDiscreteModulePair (ContinuousMonoidHom.subgroupSubtype T : T →* G)
      (AddMonoidHom.id C).toIntLinearMap (fun _ _ ↦ rfl) =
      𝟙 (TopRep.res (T.subtype : T →* G) (ofDiscreteModule ℤ G C)) :=
    ofDiscreteModulePair_eq_of_hom_apply _ _ _ _ fun _ ↦ rfl
  rw [res_def, res_def, ← hA, ← hC]
  exact S.delta_map (S.restrict T) (ContinuousMonoidHom.subgroupSubtype T) (AddMonoidHom.id A)
    (AddMonoidHom.id B) (AddMonoidHom.id C) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ by simp) (fun _ ↦ by simp) n

end ContCohomology.DiscreteShortExact

end TauCeti
