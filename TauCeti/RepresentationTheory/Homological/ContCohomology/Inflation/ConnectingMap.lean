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

/-- If `H¹(N, A) = 0`, the `N`-invariants of a short exact sequence `0 → A → B → C → 0` of discrete
`G`-modules form a short exact sequence `0 → A ^ N → B ^ N → C ^ N → 0` of discrete
`G ⧸ N`-modules. -/
def fixedPoints : DiscreteShortExact (G ⧸ N) (FixedPoints.addSubgroup N A)
    (FixedPoints.addSubgroup N B) (FixedPoints.addSubgroup N C) where
  incl := (S.incl.comp (FixedPoints.addSubgroup N A).subtype).codRestrict _ fun a ↦
    (FixedPoints.mem_addSubgroup N B _).2 fun n ↦
      (S.incl_equivariant (n : G) a).symm.trans (congrArg S.incl (a.property n))
  proj := (S.proj.comp (FixedPoints.addSubgroup N B).subtype).codRestrict _ fun b ↦
    (FixedPoints.mem_addSubgroup N C _).2 fun n ↦
      (S.proj_equivariant (n : G) b).symm.trans (congrArg S.proj (b.property n))
  incl_equivariant q a := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    apply Subtype.ext
    exact (congrArg S.incl (N.fixedPoints_subtype_quotientMk_smul g a)).trans
      ((S.incl_equivariant g a).trans (N.fixedPoints_subtype_quotientMk_smul g ⟨S.incl a,
        (FixedPoints.mem_addSubgroup N B _).2 fun n ↦
          (S.incl_equivariant (n : G) a).symm.trans (congrArg S.incl (a.property n))⟩).symm)
  proj_equivariant q b := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    apply Subtype.ext
    exact (congrArg S.proj (N.fixedPoints_subtype_quotientMk_smul g b)).trans
      ((S.proj_equivariant g b).trans (N.fixedPoints_subtype_quotientMk_smul g ⟨S.proj b,
        (FixedPoints.mem_addSubgroup N C _).2 fun n ↦
          (S.proj_equivariant (n : G) b).symm.trans (congrArg S.proj (b.property n))⟩).symm)
  incl_injective a a' h := Subtype.ext (S.incl_injective (congrArg Subtype.val h))
  proj_surjective c := by
    obtain ⟨b, hb⟩ := (S.restrict N).explicitCoeff0_surjective_of_subsingleton c
    refine ⟨b, Subtype.ext ?_⟩
    have h := congrArg Subtype.val hb
    rw [coe_explicitCoeff0, DiscreteShortExact.projDistribMulActionHom_apply,
      DiscreteShortExact.restrict_proj] at h
    exact h
  exact b := by
    refine ⟨fun hb ↦ ?_, ?_⟩
    · obtain ⟨a, ha⟩ := (S.exact b).1 (congrArg Subtype.val hb)
      refine ⟨⟨a, (FixedPoints.mem_addSubgroup N A a).2 fun n ↦ S.incl_injective ?_⟩,
        Subtype.ext ha⟩
      exact (S.incl_equivariant (n : G) a).trans
        ((congrArg ((n : G) • ·) ha).trans ((b.property n).trans ha.symm))
    · rintro ⟨a, rfl⟩
      exact Subtype.ext (S.proj_incl a)

/-- The inclusion of the invariant sequence is the restriction of the inclusion of `S`. -/
@[simp]
theorem coe_fixedPoints_incl (a : FixedPoints.addSubgroup N A) :
    ((S.fixedPoints N).incl a : B) = S.incl a :=
  (rfl)

/-- The projection of the invariant sequence is the restriction of the projection of `S`. -/
@[simp]
theorem coe_fixedPoints_proj (b : FixedPoints.addSubgroup N B) :
    ((S.fixedPoints N).proj b : C) = S.proj b :=
  (rfl)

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
