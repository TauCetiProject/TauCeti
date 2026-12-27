/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact
import TauCeti.RepresentationTheory.Homological.ContCohomology.TopologicalShortExact

/-!
# The explicit long exact sequence in low degrees

A short exact sequence `0 → A → B → C → 0` of discrete modules over a topological group `G`
induces the exact sequence

```text
0 → H⁰(G, A) → H⁰(G, B) → H⁰(G, C) →δ⁰→ H¹(G, A) → H¹(G, B) → H¹(G, C) →δ¹→ H²(G, A) → H²(G, B)
```

of the explicit continuous-cochain model. This file proves exactness at each of its eight nodes.

The two leftmost nodes need no topology on `G` at all; the remaining six carry exactly the
hypotheses their maps require, so the three nodes touching `H²` also ask for a continuous
multiplication on `G`.

The arguments are the ordinary diagram chases, run on continuous cochains. The three nodes touching
`H²` are the discrete case of the exact sequence for topological coefficients in
`TopologicalShortExact.lean`. For the others the retraction input is in `ShortExact.lean`: a
continuous cochain into `B` killed by the projection retracts to a continuous cochain into `A`.
Once a chase has produced a cochain, the cocycle descent of `LowDegree.lean`,
`mem_Z1_of_injective_comp_mem_Z1` applied to the inclusion, puts it back into the continuous
cocycles.

## Main statements

* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H0A`: the coefficient inclusion is
  injective on `H⁰`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H0B`: exactness at `H⁰(G, B)`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H0C`: exactness at `H⁰(G, C)`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H1A`: exactness at `H¹(G, A)`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H1B`: exactness at `H¹(G, B)`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H1C`: exactness at `H¹(G, C)`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H2A`: exactness at `H²(G, A)`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitLongExact_H2B`: exactness at `H²(G, B)`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitDelta0_surjective_of_subsingleton` and
  `explicitDelta1_bijective_of_subsingleton`: when `H¹(G, B)` and `H²(G, B)` vanish, `δ⁰` is onto
  and `δ¹` is bijective.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitCoeff2_proj_injective_iff` and
  `nsmul_H2_injective_iff_explicitDelta1_surjective`: `H²(G, B) → H²(G, C)` is injective exactly
  when `δ¹` is onto; when `B → C` is multiplication by `n` on `B`, this says when multiplication
  by `n` is injective on `H²(G, B)`.
* `TauCeti.ContCohomology.DiscreteShortExact.explicitCoeff0_surjective_of_subsingleton`: when
  `H¹(G, A)` vanishes, `H⁰(G, B) → H⁰(G, C)` is onto.
* `TauCeti.ContCohomology.DiscreteShortExact.ker_explicitDelta0_comp`,
  `range_explicitDelta0_comp` and `exact_lift_explicitDelta0_comp`: the kernel and image of `δ⁰`
  and the induced exact sequence `X ⧸ N → H¹(G, A) → H¹(G, B)`, with `H⁰(G, C)` read through a
  group `X`. Kummer maps are built and analysed this way.

The maps and their normalization are those of
`TauCeti/RepresentationTheory/Homological/ContCohomology/LowDegree.lean`,
`ExplicitFunctoriality.lean` and `ShortExact.lean`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.3.2): the
  low-degree long exact sequence used here.
-/

public section

namespace TauCeti.ContCohomology

universe u vA vB vC

/-! ### Coefficient maps on chosen representatives

The chases below in degree one hand a cocycle to a coefficient map and have to recognize the result
as the class of a cocycle already in hand. This lemma does that recognition once; it is the
`explicitCoeff1` counterpart of `explicitDelta0_apply`. -/

section Representatives

variable (G : Type u) [Group G] [TopologicalSpace G]
  {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
  {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [DistribMulAction G N] [ContinuousSMul G N]

/-- A coefficient map sends the class of `c` to the class of any cocycle lying under `c`. -/
private theorem explicitCoeff1_eq_of_apply (f : M →+[G] N) (hf : Continuous f)
    (c : Z1 G M) (d : Z1 G N) (h : ∀ g : G, (d : G → N) g = f ((c : G → M) g)) :
    explicitCoeff1 G M f hf (c : H1 G M) = (d : H1 G N) := by
  rw [explicitCoeff1_mk]
  refine congrArg (fun z : Z1 G N => (z : H1 G N)) (Subtype.ext (funext fun g => ?_))
  exact (cocyclesMap1_apply G M G N (ContinuousMonoidHom.id G) (f : M →+ N) hf
    (fun g m => f.map_smul g m) c g).trans (h g).symm

end Representatives

namespace DiscreteShortExact

section

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

omit [TopologicalSpace G] [ContinuousSMul G A] [ContinuousSMul G B] in
/-- Exactness at `H⁰(G, A)`: the coefficient inclusion remains injective on invariants. -/
theorem explicitLongExact_H0A :
    Function.Injective (explicitCoeff0 G A S.inclDistribMulActionHom) := by
  intro a a' h
  apply Subtype.ext
  apply S.incl_injective
  simpa only [coe_explicitCoeff0, inclDistribMulActionHom_apply] using congrArg Subtype.val h

omit [TopologicalSpace G] [ContinuousSMul G A] [ContinuousSMul G B] in
/-- Exactness at `H⁰(G, B)`: the invariant elements killed by the projection are precisely
the invariant elements coming from `A`. -/
theorem explicitLongExact_H0B :
    (explicitCoeff0 G A S.inclDistribMulActionHom).range =
      (explicitCoeff0 G B S.projDistribMulActionHom).ker := by
  apply le_antisymm
  · rintro b ⟨a, rfl⟩
    apply AddMonoidHom.mem_ker.2
    apply Subtype.ext
    simp only [coe_explicitCoeff0, inclDistribMulActionHom_apply,
      projDistribMulActionHom_apply, S.proj_incl,
      AddSubgroup.coe_zero]
  · intro b hb
    have hproj : S.proj (b : B) = 0 := by
      have := congrArg Subtype.val (AddMonoidHom.mem_ker.1 hb)
      simpa only [coe_explicitCoeff0, projDistribMulActionHom_apply,
        AddSubgroup.coe_zero] using this
    obtain ⟨a, ha⟩ := S.exists_incl_eq hproj
    have ha_fixed : a ∈ H0 G A := (FixedPoints.mem_addSubgroup G A a).2 fun g => by
      apply S.incl_injective
      rw [S.incl_equivariant, ha]
      exact (FixedPoints.mem_addSubgroup G B (b : B)).1 b.property g
    refine ⟨⟨a, ha_fixed⟩, Subtype.ext ?_⟩
    simpa only [coe_explicitCoeff0, inclDistribMulActionHom_apply] using ha

/-- The image of `H⁰(G, B)` lies in the kernel of the connecting map. -/
private theorem range_coeff0_le_ker_delta0 :
    (explicitCoeff0 G B S.projDistribMulActionHom).range ≤ S.explicitDelta0.ker := by
  rintro c ⟨b, rfl⟩
  apply AddMonoidHom.mem_ker.2
  have hb : S.proj (b : B) =
      ((explicitCoeff0 G B S.projDistribMulActionHom b : H0 G C) : C) := by
    simp only [coe_explicitCoeff0, projDistribMulActionHom_apply]
  rw [S.explicitDelta0_apply (explicitCoeff0 G B S.projDistribMulActionHom b) hb (a := 0)]
  · exact map_zero (H1pi G A)
  · intro g
    rw [Pi.zero_apply, map_zero, (FixedPoints.mem_addSubgroup G B (b : B)).1 b.property g,
      sub_self]

/-- If `δ⁰(c) = 0`, then `c` has an invariant preimage in `B`. -/
private theorem ker_delta0_le_range_coeff0 :
    S.explicitDelta0.ker ≤ (explicitCoeff0 G B S.projDistribMulActionHom).range := by
  intro c hc
  obtain ⟨b, hb⟩ := S.proj_surjective (c : C)
  have hb_fixed : S.proj b ∈ H0 G C := by
    rw [hb]
    exact c.property
  obtain ⟨a, _, ha_incl⟩ :=
    S.exists_continuous_incl_comp_eq (continuous_d0_apply (G := G) b)
      (S.proj_d0_eq_zero hb_fixed)
  have ha_cocycle : a ∈ Z1 G A :=
    mem_Z1_of_injective_comp_eq_d0 S.incl_injective S.incl_equivariant fun g => by
      simpa only [d0_apply] using ha_incl g
  have ha_class : H1pi G A ⟨a, ha_cocycle⟩ = 0 := by
    rw [← S.explicitDelta0_apply c hb (a := a) (fun g => by
      simpa only [d0_apply] using ha_incl g)]
    exact AddMonoidHom.mem_ker.1 hc
  obtain ⟨a₀, ha₀⟩ := mem_B1_iff.1 (H1pi_eq_zero_iff.1 ha_class)
  let b₀ : B := b - S.incl a₀
  have hb₀_fixed : b₀ ∈ H0 G B := (FixedPoints.mem_addSubgroup G B b₀).2 fun g => by
    have ha₀' : a g = g • a₀ - a₀ := by simpa using (ha₀ g).symm
    have hdiff : g • b - b = g • S.incl a₀ - S.incl a₀ := by
      rw [← d0_apply b g, ← ha_incl g, ha₀', map_sub, S.incl_equivariant]
    dsimp only [b₀]
    rw [smul_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mpr hdiff
  refine ⟨⟨b₀, hb₀_fixed⟩, ?_⟩
  apply Subtype.ext
  dsimp only [b₀]
  simp only [coe_explicitCoeff0, projDistribMulActionHom_apply, map_sub, S.proj_incl, sub_zero, hb]

/-- Exactness at `H⁰(G, C)`: the image of the projection on invariants is the kernel of the
connecting homomorphism `δ⁰ : H⁰(G, C) → H¹(G, A)`. -/
theorem explicitLongExact_H0C :
    (explicitCoeff0 G B S.projDistribMulActionHom).range = S.explicitDelta0.ker :=
  le_antisymm S.range_coeff0_le_ker_delta0 S.ker_delta0_le_range_coeff0

end

/-! ### The degree-one nodes

Exactness at `H¹(G, A)` and at `H¹(G, B)`. Neither node mentions `H²`, so neither needs a
continuous multiplication on `G`. -/

section DegreeOne

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C]
  (S : DiscreteShortExact G A B C)

omit [ContinuousSMul G C] in
/-- The image of the connecting map lies in the kernel of the coefficient inclusion: a
representative of `δ⁰ c` lies under the coboundary of a preimage of `c`. -/
private theorem range_delta0_le_ker_coeff1 :
    S.explicitDelta0.range ≤
      (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology).ker := by
  rintro _ ⟨c, rfl⟩
  obtain ⟨b, hb⟩ := S.proj_surjective (c : C)
  have hbinv : S.proj b ∈ H0 G C := hb ▸ c.property
  obtain ⟨a, -, haincl⟩ :=
    S.exists_continuous_incl_comp_eq (continuous_d0_apply (G := G) b) (S.proj_d0_eq_zero hbinv)
  have hab : ∀ g : G, S.incl (a g) = g • b - b := fun g => (haincl g).trans (d0_apply b g)
  have hd0 : d0 G B b ∈ B1 G B := mem_B1_iff.2 ⟨b, fun g => (d0_apply b g).symm⟩
  refine AddMonoidHom.mem_ker.2 ?_
  rw [S.explicitDelta0_apply c hb hab,
    QuotientAddGroup.mk'_apply,
    explicitCoeff1_eq_of_apply G S.inclDistribMulActionHom continuous_of_discreteTopology
      ⟨a, mem_Z1_of_injective_comp_eq_d0 S.incl_injective S.incl_equivariant hab⟩
      ⟨d0 G B b, B1_le_Z1 G B hd0⟩
      fun g => by rw [inclDistribMulActionHom_apply, haincl g]]
  exact H1pi_eq_zero_iff.2 hd0

omit [ContinuousSMul G C] in
/-- A class killed by the coefficient inclusion is a value of the connecting map: a representative
`a` becomes the coboundary of some `b : B`, whose image in `C` is then invariant, and `δ⁰` of that
invariant is the class of `a`. -/
private theorem ker_coeff1_le_range_delta0 :
    (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology).ker ≤
      S.explicitDelta0.range := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    intro hx
    obtain ⟨b, hb⟩ := (explicitCoeff1_eq_zero_iff G A S.inclDistribMulActionHom
      continuous_of_discreteTopology a).1 (AddMonoidHom.mem_ker.1 hx)
    have hab : ∀ g : G, S.incl ((a : G → A) g) = g • b - b := fun g => by
      rw [← inclDistribMulActionHom_apply]
      exact (hb g).symm
    have hbinv : S.proj b ∈ H0 G C := (FixedPoints.mem_addSubgroup G C (S.proj b)).2 fun g => by
      have h := congrArg S.proj (hab g)
      rw [S.proj_incl, map_sub, S.proj_equivariant] at h
      exact sub_eq_zero.1 h.symm
    exact ⟨⟨S.proj b, hbinv⟩, by
      rw [S.explicitDelta0_apply ⟨S.proj b, hbinv⟩ rfl hab, QuotientAddGroup.mk'_apply]⟩

omit [ContinuousSMul G C] in
/-- **Exactness at `H¹(G, A)`**, the node where `δ⁰` lands. -/
theorem explicitLongExact_H1A :
    S.explicitDelta0.range =
      (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology).ker :=
  le_antisymm S.range_delta0_le_ker_coeff1 S.ker_coeff1_le_range_delta0

/-- The composite `A → B → C` being zero, so is the composite of the two coefficient maps. -/
private theorem range_coeff1_le_ker_coeff1 :
    (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology).range ≤
      (explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology).ker := by
  rintro _ ⟨x, rfl⟩
  induction x using QuotientAddGroup.induction_on with
  | _ a =>
    have hmem : (fun g => S.incl ((a : G → A) g)) ∈ Z1 G B :=
      mem_Z1_iff.2 ⟨continuous_of_discreteTopology.comp (mem_Z1_iff.1 a.property).1, fun g h => by
        simp only [(mem_Z1_iff.1 a.property).2 g h, map_add, S.incl_equivariant]⟩
    refine AddMonoidHom.mem_ker.2 ?_
    rw [explicitCoeff1_eq_of_apply G S.inclDistribMulActionHom continuous_of_discreteTopology a
        ⟨_, hmem⟩ (fun g => by rw [inclDistribMulActionHom_apply]),
      explicitCoeff1_eq_of_apply G S.projDistribMulActionHom continuous_of_discreteTopology
        ⟨_, hmem⟩ 0 fun g => by
          rw [ZeroMemClass.coe_zero, Pi.zero_apply, projDistribMulActionHom_apply]
          exact (S.proj_incl _).symm]
    exact map_zero (H1pi G C)

/-- A class killed by the projection has a representative lying in the image of `A`: correcting a
representative by the coboundary of a preimage of its primitive in `C` makes it vanish in `C`, and
what remains retracts to a continuous `1`-cocycle on `A`. -/
private theorem ker_coeff1_le_range_coeff1 :
    (explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology).ker ≤
      (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology).range := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | _ e =>
    intro hx
    obtain ⟨c₀, hc₀⟩ := (explicitCoeff1_eq_zero_iff G B S.projDistribMulActionHom
      continuous_of_discreteTopology e).1 (AddMonoidHom.mem_ker.1 hx)
    obtain ⟨b₀, hb₀⟩ := S.proj_surjective c₀
    have hd0 : d0 G B b₀ ∈ B1 G B := mem_B1_iff.2 ⟨b₀, fun g => (d0_apply b₀ g).symm⟩
    obtain ⟨e', hcoe⟩ : ∃ e' : Z1 G B, (e' : G → B) = (e : G → B) - d0 G B b₀ :=
      ⟨e - ⟨d0 G B b₀, B1_le_Z1 G B hd0⟩, by rw [AddSubgroup.coe_sub]⟩
    have hproj : ∀ g : G, S.proj ((e' : G → B) g) = 0 := fun g => by
      rw [hcoe, Pi.sub_apply, map_sub, d0_apply, map_sub, S.proj_equivariant, hb₀,
        ← projDistribMulActionHom_apply, ← hc₀ g, sub_self]
    obtain ⟨a, -, haincl⟩ := S.exists_continuous_incl_comp_eq (mem_Z1_iff.1 e'.property).1 hproj
    have ha_mem : a ∈ Z1 G A :=
      mem_Z1_of_injective_comp_mem_Z1 S.incl_injective S.incl_equivariant haincl e'.property
    refine ⟨(⟨a, ha_mem⟩ : Z1 G A), ?_⟩
    rw [explicitCoeff1_eq_of_apply G S.inclDistribMulActionHom continuous_of_discreteTopology
      ⟨a, ha_mem⟩ e'
      (fun g => by rw [inclDistribMulActionHom_apply, haincl g])]
    refine H1pi_eq_iff.2 ?_
    rw [hcoe, sub_sub_cancel_left]
    exact neg_mem hd0

/-- **Exactness at `H¹(G, B)`.** -/
theorem explicitLongExact_H1B :
    (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology).range =
      (explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology).ker :=
  le_antisymm S.range_coeff1_le_ker_coeff1 S.ker_coeff1_le_range_coeff1

end DegreeOne

/-! ### The nodes touching degree two

Exactness at `H¹(G, C)`, where `δ¹` leaves, and at `H²(G, A)` and `H²(G, B)`. All three mention
`H²`, hence carry the continuous multiplication on `G` that makes `d¹` preserve continuity. They are
the corresponding statements for `S.toTopological`. -/

section DegreeTwo

variable {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C] [ContinuousSMul G C]
  (S : DiscreteShortExact G A B C)

/-- **Exactness at `H¹(G, C)`**, the node where `δ¹` leaves. -/
theorem explicitLongExact_H1C :
    (explicitCoeff1 G B S.projDistribMulActionHom continuous_of_discreteTopology).range =
      S.explicitDelta1.ker := by
  simpa only [toTopological_proj, toTopological_explicitDelta1] using
    S.toTopological.range_explicitCoeff1_proj

/-- **Exactness at `H²(G, A)`**, the node where `δ¹` lands. -/
theorem explicitLongExact_H2A :
    S.explicitDelta1.range =
      (explicitCoeff2 G A S.inclDistribMulActionHom continuous_of_discreteTopology).ker := by
  simpa only [toTopological_incl, toTopological_explicitDelta1] using
    S.toTopological.range_explicitDelta1

/-- **Exactness at `H²(G, B)`**, the eighth and last node. -/
theorem explicitLongExact_H2B :
    (explicitCoeff2 G A S.inclDistribMulActionHom continuous_of_discreteTopology).range =
      (explicitCoeff2 G B S.projDistribMulActionHom continuous_of_discreteTopology).ker := by
  simpa only [toTopological_incl, toTopological_proj] using
    S.toTopological.range_explicitCoeff2_incl

/-- **The projection is injective on `H²` exactly when `δ¹` is onto.** Both conditions say that
`H²(G, A) → H²(G, B)` is zero. -/
theorem explicitCoeff2_proj_injective_iff :
    Function.Injective
        (explicitCoeff2 G B S.projDistribMulActionHom continuous_of_discreteTopology) ↔
      Function.Surjective S.explicitDelta1 := by
  rw [← AddMonoidHom.ker_eq_bot_iff, ← S.explicitLongExact_H2B, AddMonoidHom.range_eq_bot_iff,
    ← AddMonoidHom.ker_eq_top_iff, ← S.explicitLongExact_H2A, AddMonoidHom.range_eq_top]

end DegreeTwo

/-! ### Multiplication by an integer on `H²` -/

/-- **Multiplication by `n` on `H²` and the connecting map.** Let `0 → A → B → B → 0` be a short
exact sequence of discrete `G`-modules whose second map is multiplication by `n`. Then
multiplication by `n` is injective on `H²(G, B)` exactly when the connecting map
`H¹(G, B) → H²(G, A)` is surjective. -/
theorem nsmul_H2_injective_iff_explicitDelta1_surjective
    {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
    {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
    (S : DiscreteShortExact G A B B) {n : ℕ} (hS : ∀ b, S.proj b = n • b) :
    Function.Injective (fun x : H2 G B ↦ n • x) ↔ Function.Surjective S.explicitDelta1 := by
  rw [← S.explicitCoeff2_proj_injective_iff]
  exact iff_of_eq (congrArg Function.Injective (funext fun x ↦
    (explicitCoeff2_eq_nsmul G B S.projDistribMulActionHom continuous_of_discreteTopology
      (fun b ↦ (S.projDistribMulActionHom_apply b).trans (hS b)) x).symm))

/-! ### An acyclic middle term

When `B` has vanishing `H¹` and `H²`, the long exact sequence makes the connecting maps shift
degree: `δ⁰` is onto and `δ¹` is an isomorphism. This is the step of the dimension-shifting
argument that does not depend on how the acyclic module was built. -/

section AcyclicMiddle

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- If the middle term has vanishing `H¹`, then `δ⁰ : H⁰(G, C) → H¹(G, A)` is surjective. -/
theorem explicitDelta0_surjective_of_subsingleton [Subsingleton (H1 G B)] :
    Function.Surjective S.explicitDelta0 := fun x => by
  have hx : x ∈ (explicitCoeff1 G A S.inclDistribMulActionHom
      continuous_of_discreteTopology).ker := Subsingleton.elim _ _
  rwa [← S.explicitLongExact_H1A] at hx

/-- If the middle term has vanishing `H¹` and `H²`, then `δ¹ : H¹(G, C) → H²(G, A)` is
bijective. -/
theorem explicitDelta1_bijective_of_subsingleton [ContinuousMul G] [ContinuousSMul G C]
    [Subsingleton (H1 G B)] [Subsingleton (H2 G B)] :
    Function.Bijective S.explicitDelta1 := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun x => ?_⟩
  · have hx' : x ∈ S.explicitDelta1.ker := hx
    rw [← S.explicitLongExact_H1C] at hx'
    obtain ⟨y, rfl⟩ := hx'
    rw [Subsingleton.elim y 0, map_zero]
  · have hx : x ∈ (explicitCoeff2 G A S.inclDistribMulActionHom
        continuous_of_discreteTopology).ker := Subsingleton.elim _ _
    rwa [← S.explicitLongExact_H2A] at hx

end AcyclicMiddle

/-! ### An acyclic first term

When `A` has vanishing `H¹`, the connecting map `δ⁰` is zero, so taking invariants is exact on the
right: every invariant of `C` is the image of an invariant of `B`. -/

section AcyclicLeft

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  (S : DiscreteShortExact G A B C)

/-- If the first term has vanishing `H¹`, then `H⁰(G, B) → H⁰(G, C)` is surjective. -/
theorem explicitCoeff0_surjective_of_subsingleton [Subsingleton (H1 G A)] :
    Function.Surjective (explicitCoeff0 G B S.projDistribMulActionHom) := fun c => by
  have hc : c ∈ S.explicitDelta0.ker := Subsingleton.elim _ _
  rwa [← S.explicitLongExact_H0C] at hc

end AcyclicLeft

/-! ### Reading the low-degree sequence through the invariants

In applications `H⁰(G, B)` and `H⁰(G, C)` are usually known groups `Y` and `X`, such as the
rational points of an elliptic curve, and the projection on invariants is a known map `f : Y → X`.
Composing `δ⁰` with the identification of `X` gives a map `X → H¹(G, A)`, such as a Kummer map.
Its kernel is the image of `f`, its image is the kernel of `H¹(G, A) → H¹(G, B)`, and it induces
an exact sequence `X ⧸ f(Y) → H¹(G, A) → H¹(G, B)`. -/

section ThroughInvariants

variable {G : Type u} [Group G] [TopologicalSpace G]
  {A : Type vA} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    [DistribMulAction G A] [ContinuousSMul G A]
  {B : Type vB} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B]
  {C : Type vC} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    [DistribMulAction G C]
  (S : DiscreteShortExact G A B C) {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- **The kernel of `δ⁰` read through the invariants.** Let `e : X → H⁰(G, C)` be injective,
`eY : Y → H⁰(G, B)` surjective, and `f : Y → X` the projection on invariants read through them.
Then the kernel of `δ⁰ ∘ e` is the image of `f`. This is exactness at `H⁰(G, C)`. -/
theorem ker_explicitDelta0_comp {e : X →+ H0 G C} (he : Function.Injective e)
    {eY : Y →+ H0 G B} (heY : Function.Surjective eY) {f : Y →+ X}
    (hf : ∀ y, explicitCoeff0 G B S.projDistribMulActionHom (eY y) = e (f y)) :
    (S.explicitDelta0.comp e).ker = f.range := by
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, ← AddMonoidHom.mem_ker,
    ← S.explicitLongExact_H0C, AddMonoidHom.mem_range, AddMonoidHom.mem_range]
  refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨y, hy⟩ => ⟨eY y, by rw [hf, hy]⟩⟩
  obtain ⟨y, rfl⟩ := heY u
  exact ⟨y, he (by rw [← hf, hu])⟩

/-- **The image of `δ⁰` read through the invariants.** If `e : X → H⁰(G, C)` is surjective, the
image of `δ⁰ ∘ e` is the kernel of `H¹(G, A) → H¹(G, B)`. This is exactness at `H¹(G, A)`. -/
theorem range_explicitDelta0_comp {e : X →+ H0 G C} (he : Function.Surjective e) :
    (S.explicitDelta0.comp e).range =
      (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology).ker := by
  rw [← S.explicitLongExact_H1A, AddMonoidHom.range_comp, AddMonoidHom.range_eq_top.2 he,
    ← AddMonoidHom.range_eq_map]

/-- **The quotient sequence read through the invariants.** If `e : X → H⁰(G, C)` is surjective,
then `δ⁰ ∘ e` induces on any quotient of `X` by a subgroup `N` of its kernel an exact sequence
`X ⧸ N → H¹(G, A) → H¹(G, B)`. -/
theorem exact_lift_explicitDelta0_comp {e : X →+ H0 G C} (he : Function.Surjective e)
    {N : AddSubgroup X} (hN : N ≤ (S.explicitDelta0.comp e).ker) :
    Function.Exact (QuotientAddGroup.lift N (S.explicitDelta0.comp e) hN)
      (explicitCoeff1 G A S.inclDistribMulActionHom continuous_of_discreteTopology) := by
  rw [AddMonoidHom.exact_iff, ← S.range_explicitDelta0_comp he]
  ext c
  refine ⟨fun ⟨x, hx⟩ => ⟨QuotientAddGroup.mk x, hx⟩, fun ⟨x, hx⟩ => ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | _ x => exact ⟨x, hx⟩

end ThroughInvariants

end DiscreteShortExact

end TauCeti.ContCohomology
