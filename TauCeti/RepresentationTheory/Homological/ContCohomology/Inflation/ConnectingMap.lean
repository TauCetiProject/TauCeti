/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.Comparison

/-!
# Inflation and the connecting maps of continuous cohomology

Let `0 → A → B → C → 0` be a short exact sequence of discrete `G`-modules over a compact group
`G`, and `N` a normal subgroup. Taking `N`-invariants gives a sequence
`0 → A ^ N → B ^ N → C ^ N → 0` of discrete `G ⧸ N`-modules which is left exact but in general not
exact on the right: the obstruction is `H¹(N, A)`. When it *is* short exact, inflation along
`G → G ⧸ N` commutes with the connecting maps of the two long exact sequences, in every degree:

```text
Hⁿ(G ⧸ N, C ^ N) ---δ---> Hⁿ⁺¹(G ⧸ N, A ^ N)
       |                          |
      inf                        inf
       v                          v
   Hⁿ(G, C) -------δ------> Hⁿ⁺¹(G, A)
```

The short exact sequence of invariants is therefore a hypothesis, `SN`, together with the
compatibility of its maps with those of the sequence over `G`. Inflation is Mathlib's
compatible-pair map read through the coefficient dictionary
(`TauCeti.ContCohomology.coeffMap_ofDiscreteModuleQuotient_comp_infl`), so the square is an
instance of the naturality of the connecting map in compatible pairs,
`TauCeti.ContCohomology.DiscreteShortExact.delta_map`.

## Main definitions

* `TauCeti.ContCohomology.DiscreteShortExact.fixedPoints`: the short exact sequence of
  `N`-invariants, when `H¹(N, A) = 0`.

## Main results

* `TauCeti.ContCohomology.DiscreteShortExact.delta_infl`: inflation commutes with the connecting
  map in every degree.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer (2008),
  (1.3.2) and Ch. I, §5.
-/

public section

open CategoryTheory

namespace TauCeti.ContCohomology.DiscreteShortExact

open _root_.TauCeti.ContinuousCohomology

universe u

section FixedPoints

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  [ContinuousSMul G A]
  {B : Type u} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  {C : Type u} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C) (N : Subgroup G) [N.Normal] [Subsingleton (H1 N A)]

omit [TopologicalSpace A] [DiscreteTopology A] [ContinuousSMul G A] [TopologicalSpace B]
  [DiscreteTopology B] [ContinuousSMul G B] in
/-- A map of `N`-invariants induced by a `G`-equivariant map commutes with the action of
`G ⧸ N`. -/
private theorem explicitCoeff0_quotient_smul (f : A →+[N] B) (hf : ∀ (g : G) a, f (g • a) = g • f a)
    (q : G ⧸ N) (a : FixedPoints.addSubgroup N A) :
    explicitCoeff0 N A f (q • a) = q • explicitCoeff0 N A f a := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  apply Subtype.ext
  exact (coe_explicitCoeff0 N A f _).trans
    ((congrArg f (N.fixedPoints_subtype_quotientMk_smul g a)).trans ((hf g a).trans
      ((congrArg (g • ·) (coe_explicitCoeff0 N A f a).symm).trans
        (N.fixedPoints_subtype_quotientMk_smul g _).symm)))

/-- If `H¹(N, A) = 0`, the `N`-invariants of a short exact sequence `0 → A → B → C → 0` of discrete
`G`-modules form a short exact sequence `0 → A ^ N → B ^ N → C ^ N → 0` of discrete
`G ⧸ N`-modules. -/
def fixedPoints : DiscreteShortExact (G ⧸ N) (FixedPoints.addSubgroup N A)
    (FixedPoints.addSubgroup N B) (FixedPoints.addSubgroup N C) where
  incl := explicitCoeff0 N A (S.restrict N).inclDistribMulActionHom
  proj := explicitCoeff0 N B (S.restrict N).projDistribMulActionHom
  incl_equivariant := explicitCoeff0_quotient_smul N _ fun g a ↦ by
    simp only [DiscreteShortExact.inclDistribMulActionHom_apply, DiscreteShortExact.restrict_incl,
      S.incl_equivariant]
  proj_equivariant := explicitCoeff0_quotient_smul N _ fun g b ↦ by
    simp only [DiscreteShortExact.projDistribMulActionHom_apply, DiscreteShortExact.restrict_proj,
      S.proj_equivariant]
  incl_injective a a' h := Subtype.ext <| S.incl_injective <| by
    simpa only [coe_explicitCoeff0, DiscreteShortExact.inclDistribMulActionHom_apply,
      DiscreteShortExact.restrict_incl] using congrArg Subtype.val h
  proj_surjective := (S.restrict N).explicitCoeff0_surjective_of_subsingleton
  exact b := by
    refine ⟨fun hb ↦ ?_, ?_⟩
    · have hb' : S.proj b = 0 := by
        simpa only [coe_explicitCoeff0, DiscreteShortExact.projDistribMulActionHom_apply,
          DiscreteShortExact.restrict_proj, ZeroMemClass.coe_zero] using congrArg Subtype.val hb
      obtain ⟨a, ha⟩ := (S.exact b).1 hb'
      refine ⟨⟨a, (FixedPoints.mem_addSubgroup N A a).2 fun n ↦ S.incl_injective ?_⟩,
        Subtype.ext ?_⟩
      · exact (S.incl_equivariant (n : G) a).trans
          ((congrArg ((n : G) • ·) ha).trans ((b.property n).trans ha.symm))
      · simpa only [coe_explicitCoeff0, DiscreteShortExact.inclDistribMulActionHom_apply,
          DiscreteShortExact.restrict_incl] using ha
    · rintro ⟨a, rfl⟩
      apply Subtype.ext
      simp only [coe_explicitCoeff0, DiscreteShortExact.inclDistribMulActionHom_apply,
        DiscreteShortExact.projDistribMulActionHom_apply, DiscreteShortExact.restrict_incl,
        DiscreteShortExact.restrict_proj, S.proj_incl, ZeroMemClass.coe_zero]

/-- The inclusion of the invariant sequence is the restriction of the inclusion of `S`. -/
@[simp]
theorem coe_fixedPoints_incl (a : FixedPoints.addSubgroup N A) :
    ((S.fixedPoints N).incl a : B) = S.incl a :=
  (coe_explicitCoeff0 N _ (S.restrict N).inclDistribMulActionHom a).trans (by
    rw [DiscreteShortExact.inclDistribMulActionHom_apply, DiscreteShortExact.restrict_incl])

/-- The projection of the invariant sequence is the restriction of the projection of `S`. -/
@[simp]
theorem coe_fixedPoints_proj (b : FixedPoints.addSubgroup N B) :
    ((S.fixedPoints N).proj b : C) = S.proj b :=
  (coe_explicitCoeff0 N _ (S.restrict N).projDistribMulActionHom b).trans (by
    rw [DiscreteShortExact.projDistribMulActionHom_apply, DiscreteShortExact.restrict_proj])

end FixedPoints

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type u} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  {C : Type u} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- **Inflation commutes with the connecting map.** For a normal subgroup `N` of `G`, let `SN` be a
short exact sequence of the `N`-invariants `A ^ N → B ^ N → C ^ N` whose maps are the
restrictions of those of `S`. Then inflation along `G → G ⧸ N`, read through the coefficient
dictionary `TauCeti.ofDiscreteModuleQuotient`, carries the connecting map of `SN` to that of `S`
in every degree. -/
@[reassoc]
theorem delta_infl (N : Subgroup G) [N.Normal]
    (SN : DiscreteShortExact (G ⧸ N) (FixedPoints.addSubgroup N A)
      (FixedPoints.addSubgroup N B) (FixedPoints.addSubgroup N C))
    (hincl : ∀ a, (SN.incl a : B) = S.incl a) (hproj : ∀ b, (SN.proj b : C) = S.proj b)
    (n : ℕ) :
    SN.delta n ≫ (continuousCohomologyFunctor _ _ (n + 1)).map (ofDiscreteModuleQuotient G A N) ≫
        infl N (ofDiscreteModule ℤ G A) (n + 1) =
      (continuousCohomologyFunctor _ _ n).map (ofDiscreteModuleQuotient G C N) ≫
        infl N (ofDiscreteModule ℤ G C) n ≫
        S.delta n := by
  rw [coeffMap_ofDiscreteModuleQuotient_comp_infl, ← Category.assoc,
    coeffMap_ofDiscreteModuleQuotient_comp_infl]
  exact SN.delta_map S (QuotientTopGroup.mk N) (FixedPoints.addSubgroup N
    A).subtype
    (FixedPoints.addSubgroup N B).subtype (FixedPoints.addSubgroup N C).subtype
    N.fixedPoints_subtype_quotientMk_smul N.fixedPoints_subtype_quotientMk_smul
    N.fixedPoints_subtype_quotientMk_smul hincl hproj n

end TauCeti.ContCohomology.DiscreteShortExact
