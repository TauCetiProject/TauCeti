/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Torsion
public import TauCeti.Topology.Algebra.GroupAction.QuotientAddGroup
public import Mathlib.GroupTheory.Divisible
import TauCeti.Algebra.Module.Torsion.Int
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.CoprimeDescent

/-!
# Vanishing for divisible discrete coefficients

For a compact group, vanishing in a positive degree for every discrete torsion module implies
vanishing in that degree for every divisible discrete module. No triviality of the action is
required. This reduces divisible-coefficient calculations to torsion-coefficient calculations,
in particular for the profinite integers.

Degree zero is excluded: the invariants of a trivial divisible module need not vanish.

In degree two the file also proves a criterion that treats one prime at a time. Let `B` be a
discrete module over a compact group `G`. The group `H²(G, B)` is torsion, so it vanishes as soon
as multiplication by each prime `p` is injective on it. This can be tested on an open subgroup
`U` of index prime to `p`. If `0 → A → B → B → 0` is an exact sequence of `U`-modules with
multiplication by `p` as second map, the test is the surjectivity of the connecting map
`H¹(U, B) → H²(U, A)`. Tate's proof that `H²(G_F, ℚ/ℤ) = 0` for a number field `F` has this form,
with `U` the absolute Galois group of `F(μ_p)`.

The condition can fail: for `G = ℤ/2 × ℤ/2`, `B = ℚ/ℤ` with trivial action and `p = 2`, only
`U = G` has odd index, and `H²(G, ℚ/ℤ) = ℤ/2`. The connecting map goes from
`H¹(G, ℚ/ℤ) = (ℤ/2)²` to `H²(G, ℤ/2) = (ℤ/2)³`.

## Main results

* `subsingleton_continuousCohomology_of_divisible_of_forall_isAddTorsion`, in the namespace
  `TauCeti.ContinuousCohomology`: vanishing for torsion modules implies vanishing
  for divisible modules.
* `TauCeti.ContCohomology.isAddTorsion_H2`: `H²(G, B)` is torsion, in the explicit model.
* `TauCeti.ContCohomology.subsingleton_H2_of_forall_prime_nsmul_injective`: `H²(G, B) = 0` if
  multiplication by each prime is injective on it.
* `TauCeti.ContCohomology.subsingleton_H2_of_forall_prime_explicitDelta1_surjective`: the
  criterion with connecting maps on open subgroups of index prime to `p`.

## References

* J.-P. Serre, *Local Fields*, Chapter XIII, §1, Proposition 2, for the divisible-coefficient
  calculation for the profinite integers.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  (1.3.2), (1.5.7) and (1.6.1), for the long exact sequence, the composite of restriction and
  corestriction, and torsion in positive degrees.
* S. Patrikis, *Variations on a theorem of Tate*, Theorem 2.1.1, for the proof of Tate's theorem.
-/

public section

namespace TauCeti.ContinuousCohomology

open CategoryTheory ContCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- If continuous cohomology in a positive degree vanishes for all discrete torsion modules,
it also vanishes for all divisible discrete modules, with arbitrary continuous action. -/
theorem subsingleton_continuousCohomology_of_divisible_of_forall_isAddTorsion (n : ℕ)
    (h : ∀ (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction G A] [ContinuousSMul G A], IsAddTorsion A →
        Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G A)))
    (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] [IsDivisibleBy M ℕ] :
    Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G M)) := by
  suffices hz : ∀ x : continuousCohomology (n + 1) (ofDiscreteModule ℤ G M), x = 0 from
    ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  intro x
  -- Torsion of positive-degree cohomology: NSW (1.6.1).
  obtain ⟨k, hk, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp
    (isAddTorsion_continuousCohomology n x)
  -- The kernel of multiplication by the annihilator is a discrete torsion module.
  let K := (nsmulAddMonoidHom k : M →+ M).ker
  have hK : ∀ g : G, ∀ m ∈ K, g • m ∈ K := fun g m hm ↦ by
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply] at hm ⊢
    rw [smul_comm, hm, smul_zero]
  let := K.restrictDistribMulAction hK
  have : ContinuousSMul G K := K.restrictDistribMulAction_continuousSMul hK
  have hKt : IsAddTorsion K := fun m ↦ isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    ⟨k, hk, Subtype.ext (AddMonoidHom.mem_ker.mp m.property)⟩
  have := h K hKt
  -- Divisibility makes multiplication by k surjective, giving a short exact sequence.
  let S : DiscreteShortExact G K M M :=
    { incl := K.subtype
      proj := nsmulAddMonoidHom k
      incl_equivariant := K.restrictDistribMulAction_coe_smul hK
      proj_equivariant := fun g m ↦ smul_comm k g m
      incl_injective := K.subtype_injective
      proj_surjective := IsDivisibleBy.surjective_smul M ℕ (Nat.ne_of_gt hk)
      exact := fun m ↦ by
        simp only [← AddMonoidHom.mem_ker, Set.mem_range]
        exact ⟨fun hm ↦ ⟨⟨m, hm⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.property⟩ }
  have hmap : (continuousCohomologyFunctor _ _ (n + 1)).map
    (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) =
      k • 𝟙 (continuousCohomology (n + 1) (ofDiscreteModule ℤ G M)) :=
    coeffMap_nsmulAddMonoidHom (G := G) k (n + 1)
  apply S.coeffMap_proj_injective (n := n + 1)
  simpa only [hmap, TopModuleCat.hom_nsmul, smul_apply, continuousCohomologyFunctor_obj,
    TopModuleCat.hom_id, ContinuousLinearMap.id_apply, _root_.map_zero] using hx

end TauCeti.ContinuousCohomology

namespace TauCeti.ContCohomology

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {B : Type u} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
  [DistribMulAction G B] [ContinuousSMul G B]

variable (G B) in
/-- **`H²(G, B)` is torsion** for a compact group `G` and a discrete module `B`, in the explicit
model. The module `B` need not be torsion. -/
theorem isAddTorsion_H2 : IsAddTorsion (H2 G B) := fun _ ↦
  ((explicitH2AddEquivContinuousCohomology G B).injective.isOfFinAddOrder_iff
    (f := (explicitH2AddEquivContinuousCohomology G B).toAddMonoidHom)).1
      (ContinuousCohomology.isAddTorsion_continuousCohomology 1 _)

/-- **`H²(G, B)` vanishes if multiplication by each prime is injective on it**, for a compact
group `G` and a discrete module `B`: the group is torsion. -/
theorem subsingleton_H2_of_forall_prime_nsmul_injective
    (h : ∀ p : ℕ, p.Prime → Function.Injective fun x : H2 G B ↦ p • x) :
    Subsingleton (H2 G B) := by
  have := hasUniqueDiv_of_forall_prime h
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨n, hn, hx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (isAddTorsion_H2 G B x)
  exact nsmul_right_injective hn.ne' (hx.trans (nsmul_zero n).symm)

/-- **A criterion for `H²(G, B) = 0`, one prime at a time.** Let `G` be a compact group and `B` a
discrete `G`-module. For each prime `p` let `U p` be an open subgroup of index prime to `p`, and
let `0 → A p → B → B → 0` be an exact sequence of discrete `U p`-modules with multiplication by
`p` as second map, so that `A p` is a model of `B[p]`. If each connecting map
`H¹(U p, B) → H²(U p, A p)` is surjective, then `H²(G, B) = 0`. -/
theorem subsingleton_H2_of_forall_prime_explicitDelta1_surjective
    {U : Nat.Primes → Subgroup G} (hU : ∀ p, IsOpen (U p : Set G))
    (hindex : ∀ p, (U p).index.Coprime p)
    {A : Nat.Primes → Type v} [∀ p, AddCommGroup (A p)] [∀ p, TopologicalSpace (A p)]
    [∀ p, DiscreteTopology (A p)] [∀ p, DistribMulAction (U p) (A p)]
    [∀ p, ContinuousSMul (U p) (A p)]
    (S : ∀ p, DiscreteShortExact (U p) (A p) B B) (hS : ∀ p b, (S p).proj b = (p : ℕ) • b)
    (hδ : ∀ p, Function.Surjective (S p).explicitDelta1) :
    Subsingleton (H2 G B) := by
  have h (p : Nat.Primes) : Function.Injective fun x : H2 G B ↦ (p : ℕ) • x := by
    have := (U p).quotient_finite_of_isOpen (hU p)
    have : (U p).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    exact (U p).nsmul_H2_injective_of_coprime_index (hU p) (hindex p)
      (((S p).nsmul_H2_injective_iff_explicitDelta1_surjective (hS p)).2 (hδ p))
  exact subsingleton_H2_of_forall_prime_nsmul_injective fun p hp ↦ h ⟨p, hp⟩

end TauCeti.ContCohomology
