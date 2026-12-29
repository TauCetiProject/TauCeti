/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

import TauCeti.LinearAlgebra.Span.AddMonoidHom
import TauCeti.RingTheory.Ideal.Operations

/-!
# The localisation topology: the universal property

A ring homomorphism from `Aₛ` to a ring with a nonarchimedean additive topology is continuous
if its restriction along `algebraMap` is continuous at zero and the images of the fractions `t/s`
generate a bounded submonoid. For a finite numerator set it suffices that each image is
power-bounded. For an infinite set, power-bounded elements need not generate a bounded submonoid.
The universal property below is the second half of Wedhorn's Proposition and Definition 5.51.

The construction of the topology is in `LocalizationTopology.Basic`, and the completion `A⟨T/s⟩`
in `LocalizationTopology.Completion`.

The power-boundedness prerequisite this needs — `isBounded_submonoidClosure_divBy`, which says
the fractions `t/s` form a power-bounded set in `Aₛ`, since they lie in the bounded subring `D`
(`isBounded_locSubring`) — is in `LocalizationTopology.Basic` and imported from there.

## Main results

* `continuous_of_forall_exists_pow_mul_locSubring_mem`: an additive map `f` from `Aₛ` to a
  nonarchimedean additive group is continuous for the localisation topology if, for every open
  additive subgroup `G`, some `m` satisfies `f (x · b) ∈ G` for all `x ∈ D` and `b ∈ Iᵐ`.
* `continuous_of_continuousAt_algebraMap_of_isBounded_submonoidClosure`: a sufficient criterion for
  a ring homomorphism out of `Aₛ` to be continuous, for an arbitrary numerator set. The converse
  is not proved here.
* `continuous_of_continuousAt_algebraMap_of_isPowerBounded`: its form for a finite numerator set,
  asking only that each fraction be sent to a power-bounded element.
* `locTopology_congr_pairOfDefinition`: the topology on `Aₛ` does not depend on the pair of
  definition.
* `existsUnique_continuous_ringHom_locTopology_of_isBounded_submonoidClosure`: the universal
  property — a continuous `φ : A →+* B` inverting `s` and sending the fractions `t/s` to a
  power-bounded set extends to `Aₛ` in exactly one continuous way.
* `existsUnique_continuous_ringHom_locTopology`: its form for a finite numerator set, with each
  fraction sent to a power-bounded element.
* `isInducing_locTopology_of_preimage_subset`: a criterion, for a Tate ring `A`, for the topology on
  `Aₛ` to be induced along a ring homomorphism `Aₛ → B`.

## Provenance

The declarations here other than `locTopology_congr_pairOfDefinition`,
`isInducing_locTopology_of_preimage_subset` and the two `…_of_isBounded_submonoidClosure` forms
for an arbitrary numerator set are relocated from the AINTLIB port recorded in
`LocalizationTopology.Basic`; see that module's Provenance section for the source file and commit.

The continuity criterion is generalized here from ring homomorphisms to additive maps.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic], Proposition and Definition 5.51, §5.6
-/

open Pointwise Topology

namespace TauCeti.Huber

open TauCeti.Localization

public section

variable {A : Type*} [CommRing A] [TopologicalSpace A]

namespace PairOfDefinition

/-! ### A sufficient criterion for continuity -/

/-- Along `algebraMap`, some power of the ideal of definition multiplies the image of `A₀` into
any prescribed open subgroup of `B`. This is the `A₀`-level base case of
`exists_pow_mul_locSubring_mem`. -/
private theorem exists_pow_mul_algebraMap_mem {B : Type*} [Ring B] [TopologicalSpace B]
    (P : PairOfDefinition A)
    (S : Type*) [Ring S] [Algebra A S] (f : S →+* B)
    (hf : ContinuousAt (f.comp (algebraMap A S)) 0) (G : OpenAddSubgroup B) :
    ∃ m : ℕ, ∀ x ∈ P.ringOfDefinition.map (algebraMap A S),
      ∀ b ∈ P.idealOfDefinition ^ m,
        f (x * algebraMap A S (b : A)) ∈ (G : Set B) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ b ∈ P.idealOfDefinition ^ m,
      f (algebraMap A S (b : A)) ∈ (G : Set B) := by
    have hcont : Filter.Tendsto (f.comp (algebraMap A S)) (𝓝 0) (𝓝 0) := by
      rw [← map_zero (f.comp (algebraMap A S))]
      exact hf
    obtain ⟨n, -, hn⟩ := P.hasBasis_nhds_zero.mem_iff.mp (hcont (G.isOpen.mem_nhds G.zero_mem))
    exact ⟨n, fun b hb ↦ hn ((P.mem_idealImage n).mpr ⟨b, hb, rfl⟩)⟩
  refine ⟨m, ?_⟩
  rintro _ ⟨a₀, ha₀, rfl⟩ b hb
  rw [← map_mul (algebraMap A S)]
  exact hm ⟨(a₀ : A) * (b : A), P.ringOfDefinition.mul_mem ha₀ b.property⟩
    (Ideal.mul_mem_left _ ⟨a₀, ha₀⟩ hb)

/-- The statement of `exists_pow_mul_algebraMap_mem` with `A₀` replaced by all of `D = A₀[T/s]`,
for a numerator set `T` whose fractions `f (t/s)` generate a bounded submonoid `M` of `B`.
Every element of `D` is an `A₀`-linear combination of products of fractions, so `x · b` with
`b ∈ Iᵐ` is a sum of terms
`(a · b) · μ` with `a ∈ A₀` and `μ` a product of fractions, and `f` sends each to a product of an
element close to zero with an element of `M`. -/
private theorem exists_pow_mul_locSubring_mem_of_isBounded {B : Type*} [Ring B]
    [TopologicalSpace B] [NonarchimedeanAddGroup B] (P : PairOfDefinition A) (T : Set A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S] (f : S →+* B)
    (hf : ContinuousAt (f.comp (algebraMap A S)) 0)
    (hpow : IsBounded (Submonoid.closure ((fun t ↦ f (divBy t s)) '' T) : Set B))
    (G : OpenAddSubgroup B) :
    ∃ m : ℕ, ∀ x ∈ locSubring P T s S, ∀ b ∈ P.idealOfDefinition ^ m,
      f (x * algebraMap A S (b : A)) ∈ (G : Set B) := by
  obtain ⟨V, hV, hVM⟩ := isBounded_iff.mp hpow (G : Set B) (G.isOpen.mem_nhds G.zero_mem)
  obtain ⟨W, hWV⟩ := NonarchimedeanAddGroup.is_nonarchimedean V hV
  obtain ⟨m, hm⟩ := exists_pow_mul_algebraMap_mem P S f hf W
  -- `f` sends each product of fractions into the bounded submonoid `M`
  have hμ {μ : S} (hμ : μ ∈ Submonoid.closure (Set.range fun t : T ↦ (divBy (t : A) s : S))) :
      f μ ∈ Submonoid.closure ((fun t ↦ f (divBy t s)) '' T) := by
    refine (Submonoid.closure_le (S := (Submonoid.closure _).comap (f : S →* B))).mpr ?_ hμ
    rintro _ ⟨t, rfl⟩
    exact Submonoid.subset_closure ⟨t, t.property, rfl⟩
  refine ⟨m, fun x hx ↦ ?_⟩
  -- `D` is the `A₀`-span of the products of fractions
  have hx' : x ∈ Submodule.span P.ringOfDefinition
      (Submonoid.closure (Set.range fun t : T ↦ (divBy (t : A) s : S)) : Set S) := by
    rw [← Algebra.adjoin_eq_span]
    rwa [locSubring_eq_adjoin] at hx
  clear hx
  intro c hc
  rw [mul_comm, ← Algebra.smul_def, ← Subring.smul_def c]
  refine Submodule.map_smul_mem_of_mem_span f.toAddMonoidHom G.toAddSubgroup.toAddSubmonoid
    (P.idealOfDefinition ^ m) ?_ hx' c hc
  intro μ hμmem b hb
  rw [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  rw [Subring.smul_def, Algebra.smul_def, map_mul]
  have hb' := hm 1 (Subring.one_mem _) b hb
  rw [one_mul] at hb'
  exact hVM (Set.mul_mem_mul (hWV hb') (hμ hμmem))

/-- The same statement for a finite numerator set `U`, asking only that each fraction be sent to a
power-bounded element: the induction adjoins one `t/s` at a time and writes an element of the
larger ring as a polynomial in it, whose powers a bounded set absorbs. This does not follow from
`exists_pow_mul_locSubring_mem_of_isBounded` for a noncommutative `B`: the bound on the submonoid
generated by finitely many power-bounded elements, `isBounded_submonoidClosure`, uses
commutativity.

Stated over an arbitrary `U : Finset A` rather than the `T` of the theorem that uses it, because
that is what the `Finset.induction` needs. -/
private theorem exists_pow_mul_locSubring_mem {B : Type*} [Ring B] [TopologicalSpace B]
    [NonarchimedeanAddGroup B] (P : PairOfDefinition A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (f : S →+* B)
    (hf : ContinuousAt (f.comp (algebraMap A S)) 0) (U : Finset A) :
    (∀ t ∈ U, IsPowerBounded (f (divBy t s))) →
      ∀ G : OpenAddSubgroup B, ∃ m : ℕ, ∀ x ∈ locSubring P U s S,
        ∀ b ∈ P.idealOfDefinition ^ m,
          f (x * algebraMap A S (b : A)) ∈ (G : Set B) := by
  classical
  induction U using Finset.induction with
  | empty =>
    intro _ G
    obtain ⟨m, hm⟩ := exists_pow_mul_algebraMap_mem P S f hf G
    exact ⟨m, fun x hx b hb ↦ hm x (by rwa [Finset.coe_empty, locSubring_empty] at hx) b hb⟩
  | insert t U' _ ih =>
    intro hpowU G
    obtain ⟨V, hV, hzV⟩ := isBounded_iff.mp (isPowerBounded_iff.mp
      (hpowU t (Finset.mem_insert_self t U'))) (G : Set B) (G.isOpen.mem_nhds G.zero_mem)
    obtain ⟨W, hWV⟩ := NonarchimedeanAddGroup.is_nonarchimedean V hV
    obtain ⟨m, hm⟩ := ih (fun t' ht' ↦ hpowU t' (Finset.mem_insert_of_mem ht')) W
    refine ⟨m, fun x hx b hb ↦ ?_⟩
    -- Write `x` as a polynomial in `t/s` with coefficients in the smaller subring: that is
    -- exactly what the insertion formula says `x` is a member of.
    have hx_adj : x ∈ Algebra.adjoin (locSubring P U' s S) ({divBy t s} : Set S) :=
      (locSubring_insert P t U' s S).le (by rwa [Finset.coe_insert] at hx)
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.mem_range] at hx_adj
    obtain ⟨p, hp⟩ := hx_adj
    rw [← hp, Polynomial.aeval_eq_sum_range, Finset.sum_mul, map_sum]
    refine G.toAddSubgroup.sum_mem fun i _ ↦ ?_
    rw [Algebra.smul_def, Algebra.algebraMap_ofSubsemiring_apply, mul_right_comm,
      map_mul, map_pow]
    exact hzV (Set.mul_mem_mul (hWV (hm _ (p.coeff i).property b hb)) ⟨i, rfl⟩)

/-- An additive map `f` from `Aₛ` to a nonarchimedean additive group is continuous for the
localisation topology if, for every open additive subgroup `G`, there is an `m` such that
`f (x · b) ∈ G` for all `x ∈ D` and `b ∈ Iᵐ`. -/
theorem continuous_of_forall_exists_pow_mul_locSubring_mem {B : Type*}
    [AddGroup B] [TopologicalSpace B] [NonarchimedeanAddGroup B] [SeparatelyContinuousMul A]
    (P : PairOfDefinition A) (T : Set A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (f : S →+ B)
    (hfull : ∀ G : OpenAddSubgroup B, ∃ m : ℕ, ∀ x ∈ locSubring P T s S,
      ∀ b ∈ P.idealOfDefinition ^ m, f (x * algebraMap A S (b : A)) ∈ (G : Set B)) :
    @Continuous _ _ (locTopology P T s S hden) _ f := by
  let _ : TopologicalSpace S := locTopology P T s S hden
  have : IsTopologicalRing S := isTopologicalRing_locTopology P T s S hden
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, map_zero, Filter.tendsto_def]
  intro V hV
  obtain ⟨W, hWV⟩ := NonarchimedeanAddGroup.is_nonarchimedean V hV
  obtain ⟨m, hm⟩ := hfull W
  refine Filter.mem_of_superset
    ((hasBasis_nhds_zero_locTopology P T s S hden).mem_iff.mpr ⟨m, trivial, le_refl _⟩) ?_
  intro x hx
  obtain ⟨d, hd, rfl⟩ := (mem_locIdealImage_iff P T s S m).mp hx
  refine hWV ?_
  rw [locIdeal_pow_eq_span] at hd
  refine Ideal.coe_span_subset_of_forall_mul_mem
    (U := W.toAddSubgroup.toAddSubmonoid.comap
      (f.comp (locSubring P T s S).subtype.toAddMonoidHom)) ?_ hd
  rintro _ ⟨b, hb, rfl⟩ y
  rw [AddSubmonoid.mem_comap, AddMonoidHom.comp_apply,
    RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  rw [Subring.coe_subtype, MulMemClass.coe_mul, toLocSubring_apply]
  exact hm y.val y.property b hb

/-- A ring homomorphism from `Aₛ` to a ring with a nonarchimedean additive topology is continuous
for the localisation topology if its restriction along `algebraMap` is continuous at zero and
the images of the fractions `t/s` for `t ∈ T` generate a bounded submonoid. -/
theorem continuous_of_continuousAt_algebraMap_of_isBounded_submonoidClosure {B : Type*}
    [Ring B] [TopologicalSpace B] [NonarchimedeanAddGroup B] [SeparatelyContinuousMul A]
    (P : PairOfDefinition A) (T : Set A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (f : S →+* B)
    (hf : ContinuousAt (f.comp (algebraMap A S)) 0)
    (hpow : IsBounded (Submonoid.closure ((fun t ↦ f (divBy t s)) '' T) : Set B)) :
    @Continuous _ _ (locTopology P T s S hden) _ f :=
  continuous_of_forall_exists_pow_mul_locSubring_mem P T s S hden f.toAddMonoidHom
    (exists_pow_mul_locSubring_mem_of_isBounded P T s S f hf hpow)

/-- For a finite numerator set `T`, a ring homomorphism from `Aₛ` to a ring with a nonarchimedean
additive topology is continuous for the localisation topology if its restriction along `algebraMap`
is continuous at zero and the image of each fraction `t/s` for `t ∈ T` is power-bounded.
For arbitrary `T` see `continuous_of_continuousAt_algebraMap_of_isBounded_submonoidClosure`. -/
theorem continuous_of_continuousAt_algebraMap_of_isPowerBounded {B : Type*}
    [Ring B] [TopologicalSpace B] [NonarchimedeanAddGroup B] [SeparatelyContinuousMul A]
    (P : PairOfDefinition A) (T : Finset A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S)
    (f : S →+* B)
    (hf : ContinuousAt (f.comp (algebraMap A S)) 0)
    (hpow : ∀ t ∈ T, IsPowerBounded (f (divBy t s))) :
    @Continuous _ _ (locTopology P T s S hden) _ f :=
  continuous_of_forall_exists_pow_mul_locSubring_mem P T s S hden f.toAddMonoidHom
    (exists_pow_mul_locSubring_mem P s S f hf T hpow)

/-- **The localisation topology does not depend on the pair of definition.** Two pairs of
definition for which `(T, s)` satisfies the standing hypothesis `HasDenominatorPower` give `Aₛ`
the same topology. Wedhorn's Proposition and Definition 5.51 characterises `A(T/s)` by a universal
property that names no pair of definition; this is the corresponding fact for `locTopology`, which
is built from one.

Compare `locTopology_congr`, which instead fixes the pair of definition and changes the presentation
`(T, s)` to one with the same ring of definition. When `T` spans an open ideal,
`hasDenominatorPower_of_isOpen_span` supplies both standing hypotheses. -/
theorem locTopology_congr_pairOfDefinition [IsTopologicalRing A] (P P' : PairOfDefinition A)
    (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (hden' : HasDenominatorPower P' T s S) :
    locTopology P T s S hden = locTopology P' T s S hden' := by
  -- the identity of `Aₛ` is continuous from either topology to the other: the continuity
  -- criterion applies with the other topology on the target
  have hle (Q Q' : PairOfDefinition A) (h : HasDenominatorPower Q T s S)
      (h' : HasDenominatorPower Q' T s S) : locTopology Q T s S h ≤ locTopology Q' T s S h' := by
    let _ := locTopology Q' T s S h'
    have _ := nonarchimedeanRing_locTopology Q' T s S h'
    exact continuous_id_iff_le.mp <|
      continuous_of_continuousAt_algebraMap_of_isBounded_submonoidClosure Q T s S h (RingHom.id S)
        (continuous_algebraMap_locTopology Q' T s S h').continuousAt
        (isBounded_submonoidClosure_divBy Q' T s S h')
  exact le_antisymm (hle P P' hden hden') (hle P' P hden' hden)

/-! ### The universal property -/

/-- **Wedhorn 5.51, the universal property of `Aₛ` under `locTopology`**, for an arbitrary
numerator set `T`. A ring homomorphism `φ : A →+* B` into a nonarchimedean ring extends to `Aₛ` in
exactly one continuous way, provided `φ` is continuous, `φ s` is a unit, and the fractions
`φ t / φ s`, `t ∈ T`, form a power-bounded set: the submonoid they generate is bounded.

The condition on the fractions is stated as sufficient, and only that. It is *not* forced by
continuity: a continuous ring homomorphism need not carry power-bounded elements to power-bounded
elements — `IsBounded.image` in `Huber/Bounded.lean` is stated for the image under a map, and
`IsBounded.image_of_isOpenMap` needs openness on top, precisely because continuity alone does not
suffice. Whether some weaker condition is also necessary is not addressed here.

The map itself is Mathlib's `IsLocalization.Away.lift`, which is purely algebraic and needs no
topology; the topology's contribution is that this lift is *continuous*, supplied by
`continuous_of_continuousAt_algebraMap_of_isBounded_submonoidClosure`. Uniqueness is
`IsLocalization.ringHom_ext` and is algebraic too: a homomorphism out of a localisation is already
determined by its restriction along `algebraMap`, so nothing topological enters there. -/
theorem existsUnique_continuous_ringHom_locTopology_of_isBounded_submonoidClosure {B : Type*}
    [CommRing B] [TopologicalSpace B] [NonarchimedeanRing B] [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Set A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {φ : A →+* B} (hφ : ContinuousAt φ 0) (hs : IsUnit (φ s))
    (hpow : IsBounded (Submonoid.closure ((fun t ↦ φ t * ↑hs.unit⁻¹) '' T) : Set B)) :
    letI := locTopology P T s S hden
    ∃! f : S →+* B, Continuous f ∧ f.comp (algebraMap A S) = φ := by
  let _ := locTopology P T s S hden
  have hdiv (t : A) : IsLocalization.Away.lift s hs (divBy t s : S) = φ t * ↑hs.unit⁻¹ :=
    map_divBy_eq_mul_inv (S := S) t s
      (fun a ↦ RingHom.congr_fun (IsLocalization.Away.lift_comp s hs) a)
  refine ⟨IsLocalization.Away.lift s hs, ⟨?_, IsLocalization.Away.lift_comp s hs⟩, ?_⟩
  · refine continuous_of_continuousAt_algebraMap_of_isBounded_submonoidClosure P T s S hden _ ?_ ?_
    · rw [IsLocalization.Away.lift_comp s hs]; exact hφ
    · simpa only [hdiv] using hpow
  · rintro g ⟨-, hg⟩
    exact IsLocalization.ringHom_ext (Submonoid.powers s)
      (hg.trans (IsLocalization.Away.lift_comp s hs).symm)

/-- **Wedhorn 5.51, the universal property of `Aₛ` under `locTopology`**, for a finite numerator
set `T`. A ring homomorphism `φ : A →+* B` into a nonarchimedean ring extends to `Aₛ` in exactly
one continuous way, provided `φ` is continuous, `φ s` is a unit, and each fraction `φ t / φ s` is
power-bounded. For finitely many fractions this is the bounded-submonoid condition of
`existsUnique_continuous_ringHom_locTopology_of_isBounded_submonoidClosure`
(`isBounded_submonoidClosure`). -/
theorem existsUnique_continuous_ringHom_locTopology {B : Type*} [CommRing B] [TopologicalSpace B]
    [NonarchimedeanRing B] [IsTopologicalRing A] (P : PairOfDefinition A) (T : Finset A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {φ : A →+* B} (hφ : ContinuousAt φ 0) (hs : IsUnit (φ s))
    (hpow : ∀ t ∈ T, IsPowerBounded (φ t * ↑hs.unit⁻¹)) :
    letI := locTopology P T s S hden
    ∃! f : S →+* B, Continuous f ∧ f.comp (algebraMap A S) = φ :=
  existsUnique_continuous_ringHom_locTopology_of_isBounded_submonoidClosure P T s S hden hφ hs
    (isBounded_submonoidClosure (T.finite_toSet.image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ hpow t ht)

/-! ### Recognising the localisation topology -/

/-- **The localisation topology is induced from `B`** along a ring homomorphism `f : Aₛ → B`, for a
Tate ring `A`, if the restriction of `f` to `A` is continuous, each fraction `t/s` is sent to a
power-bounded element, and some neighbourhood of `0` in `B` has its preimage inside the ring of
definition `D = A₀[T/s]`. -/
theorem isInducing_locTopology_of_preimage_subset {B : Type*} [Ring B] [TopologicalSpace B]
    [NonarchimedeanRing B] [IsTopologicalRing A] [IsTateRing A] (P : PairOfDefinition A)
    (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (f : S →+* B)
    (hf : Continuous (f.comp (algebraMap A S))) (hpow : ∀ t ∈ T, IsPowerBounded (f (divBy t s)))
    {U : Set B} (hU : U ∈ 𝓝 0) (hUD : f ⁻¹' U ⊆ locSubring P T s S) :
    @IsInducing _ _ (locTopology P T s S hden) _ f := by
  let _ := locTopology P T s S hden
  have _ := isTopologicalRing_locTopology P T s S hden
  have hfc := continuous_of_continuousAt_algebraMap_of_isPowerBounded P T s S hden f
    hf.continuousAt hpow
  refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr
    (le_antisymm (map_zero f ▸ hfc.tendsto 0).le_comap fun V hV ↦ ?_)
  -- As `D` is bounded, `V` contains `ϖ ^ n D` for a pseudouniformizer `ϖ` of `A` and some `n`.
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨V', hV', hV'V⟩ := isBounded_iff.mp (isBounded_locSubring P T s S hden) V hV
  obtain ⟨n, hn⟩ := (hϖ.isTopologicallyNilpotent.map
    (continuous_algebraMap_locTopology P T s S hden)).exists_pow_mem_of_mem_nhds hV'
  -- This contains the preimage of `ϖ ^ n U`, which is a neighbourhood of `0`.
  obtain ⟨w, hw⟩ := ((hϖ.isUnit.map (algebraMap A S)).pow n).exists_right_inv
  refine ⟨(f w * ·) ⁻¹' U, (continuous_const_mul (f w)).continuousAt.preimage_mem_nhds
    (by simpa using hU), fun x hx ↦ hV'V ?_⟩
  rw [← one_mul x, ← hw, mul_assoc]
  exact Set.mul_mem_mul hn (hUD (by simpa using hx))

end PairOfDefinition

end

end TauCeti.Huber
