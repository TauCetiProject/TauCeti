/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.ConnectingMap
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero

/-!
# Inflation is an isomorphism for coefficients that are acyclic on the subgroup

Let `N` be a closed normal subgroup of a profinite group `G`, and `M` a discrete `G`-module with
`Hⁱ(N, M) = 0` for `0 < i ≤ n`. Then inflation

```text
Hⁿ(G ⧸ N, M ^ N) → Hⁿ(G, M)
```

is an isomorphism. When `M` has no cohomology on `N` in any positive degree, this holds in every
degree and is the degenerate case of the Hochschild-Serre spectral sequence. It is obtained here
without a spectral sequence, by dimension shifting along
`0 → M → Coind_1^G M → Coind_1^G M ⧸ M → 0`: the middle term is acyclic on `N`, and its
`N`-invariants are acyclic for `G ⧸ N`.

## Main results

* `TauCeti.ContCohomology.isIso_infl_of_forall_subsingleton`: inflation is an isomorphism in degree
  `n` if `M` has no cohomology on `N` in degrees `1` to `n`.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter I, §2.6 and §3.3.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.3.7), (1.6.7)
  and (2.4.1).
-/

public section

open CategoryTheory

namespace TauCeti

universe u

namespace ContCohomology

section Inflation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal]

/-- Inflation from the cohomology of the discrete `G ⧸ N`-module `M ^ N`. -/
private noncomputable def fixedPointsInfl (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N M)) ⟶
      continuousCohomology n (ofDiscreteModule ℤ G M) :=
  (continuousCohomologyFunctor.{0, u, u} _ _ n).map (ofDiscreteModuleQuotient G M N) ≫
    TauCeti.ContinuousCohomology.infl.{0, u, u} N (ofDiscreteModule ℤ G M) n

variable [CompactSpace G]
  {A : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type u} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  {C : Type u} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]

/-- A commutative square of topological modules, on elements. Stated for general objects: applying
`ConcreteCategory.congr_hom` to the cohomology groups themselves exceeds the heartbeat limit. -/
private theorem hom_apply_of_comp_eq {W X Y Z : TopModuleCat ℤ} {f : W ⟶ X} {g : X ⟶ Z}
    {f' : W ⟶ Y} {g' : Y ⟶ Z} (h : f ≫ g = f' ≫ g') (x : W) :
    g.hom (f.hom x) = g'.hom (f'.hom x) := ConcreteCategory.congr_hom h x

omit [CompactSpace G] [ContinuousSMul G B] in
/-- Inflation from the invariants is natural in the projection of a short exact sequence. -/
private theorem coeffMap_proj_comp_fixedPointsInfl (S : DiscreteShortExact G A B C)
    (SN : DiscreteShortExact (G ⧸ N) (FixedPoints.addSubgroup N A)
      (FixedPoints.addSubgroup N B) (FixedPoints.addSubgroup N C))
    (hproj : ∀ b, (SN.proj b : C) = S.proj b) (n : ℕ) :
    (continuousCohomologyFunctor ℤ (G ⧸ N) n).map
        (ofDiscreteModuleMap SN.proj.toIntLinearMap SN.proj_equivariant) ≫
      fixedPointsInfl N C n = fixedPointsInfl N B n ≫ (continuousCohomologyFunctor ℤ G n).map
        (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) := by
  have hsq : ofDiscreteModuleMap SN.proj.toIntLinearMap SN.proj_equivariant ≫
      ofDiscreteModuleQuotient G C N = ofDiscreteModuleQuotient G B N ≫
        TopRep.quotientToInvariantsMap
          (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) N := by
    ext b
    exact (ofDiscreteModuleQuotient_apply G C N (SN.proj b)).trans
      ((hproj b).trans (congrArg S.proj (ofDiscreteModuleQuotient_apply G B N b)).symm)
  rw [fixedPointsInfl, fixedPointsInfl, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    hsq, CategoryTheory.Functor.map_comp, Category.assoc,
    TauCeti.ContinuousCohomology.coeffMap_comp_infl,
    Category.assoc]

/-- The step of the dimension shift: inflation for `A` in degree `n + 1` is bijective if it is
surjective for `B` and bijective for `C` in degree `n`, and `B` is acyclic in degree `n + 1`. -/
private theorem bijective_fixedPointsInfl_succ (S : DiscreteShortExact G A B C)
    (SN : DiscreteShortExact (G ⧸ N) (FixedPoints.addSubgroup N A)
      (FixedPoints.addSubgroup N B) (FixedPoints.addSubgroup N C))
    (hincl : ∀ a, (SN.incl a : B) = S.incl a) (hproj : ∀ b, (SN.proj b : C) = S.proj b) (n : ℕ)
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G B))]
    [Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N B)))]
    (hB : Function.Surjective (fixedPointsInfl N B n).hom)
    (hC : Function.Bijective (fixedPointsInfl N C n).hom) :
    Function.Bijective (fixedPointsInfl N A (n + 1)).hom := by
  have hδ : SN.delta n ≫ fixedPointsInfl N A (n + 1) = fixedPointsInfl N C n ≫ S.delta n := by
    rw [fixedPointsInfl, fixedPointsInfl, Category.assoc]
    exact S.delta_infl N SN hincl hproj n
  have sq₁ (x : continuousCohomology n
      (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N C))) :
      (fixedPointsInfl N A (n + 1)).hom ((SN.delta n).hom x) =
        (S.delta n).hom ((fixedPointsInfl N C n).hom x) :=
    hom_apply_of_comp_eq hδ x
  have sq₂ (x : continuousCohomology n
      (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N B))) :
      (fixedPointsInfl N C n).hom (((continuousCohomologyFunctor ℤ (G ⧸ N) n).map
        (ofDiscreteModuleMap SN.proj.toIntLinearMap SN.proj_equivariant)).hom x) =
      ((continuousCohomologyFunctor ℤ G n).map
        (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant)).hom
          ((fixedPointsInfl N B n).hom x) :=
    hom_apply_of_comp_eq (coeffMap_proj_comp_fixedPointsInfl N S SN hproj n) x
  refine ⟨(injective_iff_map_eq_zero (fixedPointsInfl N A (n + 1)).hom).2 fun x hx ↦ ?_,
    fun x ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (SN.longExact_exact₁ n x).1 (Subsingleton.elim (α := continuousCohomology
      (n + 1) (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N B))) _ 0)
    obtain ⟨z, hz⟩ := (S.longExact_exact₃ n _).1 ((sq₁ y).symm.trans hx)
    obtain ⟨w, rfl⟩ := hB z
    exact (SN.longExact_exact₃ n y).2 ⟨w, hC.1 ((sq₂ w).trans hz)⟩
  · obtain ⟨y, rfl⟩ := (S.longExact_exact₁ n x).1 (Subsingleton.elim (α := continuousCohomology
      (n + 1) (ofDiscreteModule ℤ G B)) _ 0)
    obtain ⟨z, rfl⟩ := hC.2 y
    exact ⟨(SN.delta n).hom z, sq₁ z⟩

variable [TotallyDisconnectedSpace G]

/-- Inflation in degree `n` from the discrete `G ⧸ N`-module `M ^ N` is bijective if
`Hⁱ(N, M) = 0` for `0 < i ≤ n`. -/
private theorem bijective_fixedPointsInfl (hN : IsClosed (N : Set G)) (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction G M] [ContinuousSMul G M],
      (∀ i < n, Subsingleton (continuousCohomology (i + 1) (ofDiscreteModule ℤ N M))) →
        Function.Bijective (fixedPointsInfl N M n).hom := by
  induction n with
  | zero =>
    intro M _ _ _ _ _ _
    have := TauCeti.ContinuousCohomology.isIso_infl_zero N (ofDiscreteModule ℤ G M)
    have : IsIso (fixedPointsInfl N M 0) := by
      rw [fixedPointsInfl]
      infer_instance
    exact ConcreteCategory.bijective_of_isIso (fixedPointsInfl N M 0)
  | succ n ih =>
    intro M _ _ _ _ _ hM
    have := hM 0 n.succ_pos
    have : Subsingleton (H1 N M) :=
      (explicitH1AddEquivContinuousCohomology N M).toEquiv.subsingleton
    have := subsingleton_continuousCohomology_quotient_fixedPoints_discreteCoind_bot M N n
    refine bijective_fixedPointsInfl_succ N (coindShortExact G ⊥ M)
      ((coindShortExact G ⊥ M).fixedPoints N)
      (fun a ↦ DiscreteShortExact.coe_fixedPoints_incl _ N a)
      (fun b ↦ DiscreteShortExact.coe_fixedPoints_proj _ N b) n
      (ih _ fun i _ ↦ subsingleton_continuousCohomology_subgroup_discreteCoind_bot M hN i).2
      (ih _ fun i hi ↦ ?_)
    have := hM (i + 1) (by omega)
    exact subsingleton_continuousCohomology_subgroup_coindQuotient hN i

/-- **Inflation is an isomorphism for coefficients that are acyclic on the subgroup.** For a closed
normal subgroup `N` of a profinite group `G` and a discrete `G`-module `M` with `Hⁱ(N, M) = 0` for
`0 < i ≤ n`, inflation `Hⁿ(G ⧸ N, M ^ N) → Hⁿ(G, M)` is an isomorphism. -/
theorem isIso_infl_of_forall_subsingleton (hN : IsClosed (N : Set G)) (M : Type u)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [ContinuousSMul G M]
    (n : ℕ)
    (hM : ∀ i : ℕ, 0 < i → i ≤ n → Subsingleton (continuousCohomology i (ofDiscreteModule ℤ N M))) :
    IsIso (TauCeti.ContinuousCohomology.infl.{0, u, u} N (ofDiscreteModule ℤ G M) n) := by
  have : DiscreteTopology (continuousCohomology n (ofDiscreteModule ℤ G M)) :=
    discreteTopology_continuousCohomology _ n
  have : IsIso (fixedPointsInfl N M n) := TopModuleCat.isIso_of_bijective _
    (bijective_fixedPointsInfl N hN n M fun i hi ↦ hM (i + 1) i.succ_pos (by omega))
  exact IsIso.of_isIso_fac_left (f := (continuousCohomologyFunctor.{0, u, u} _ _ n).map
    (ofDiscreteModuleQuotient G M N)) (h := fixedPointsInfl N M n) rfl

end Inflation

end ContCohomology

end TauCeti
