/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Finiteness.Ideal
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.Ring.Ideal
public import TauCeti.RingTheory.Huber.PowerBounded
import Mathlib.RingTheory.FiniteType
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import TauCeti.Algebra.Group.Pow
import TauCeti.RingTheory.Subsemiring.SpanSingleton
import TauCeti.Topology.Algebra.Group.Neighborhood
public import TauCeti.Topology.Algebra.Group.FirstCountable
public import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.RingTheory.Ideal.Maps

/-!
# Huber rings and Tate rings

A *pair of definition* for a topological ring `A` is an open subring `A₀ ⊆ A` together with a
finitely generated ideal `I ⊆ A₀` whose adic topology is the subspace topology of `A₀`. A ring
admitting one is a *Huber ring* (Wedhorn's *f-adic* ring), and a Huber ring containing a
topologically nilpotent unit is a *Tate ring*.

Everything the later layers use about the topology of a Huber ring comes from one statement: the
images in `A` of the powers `Iⁿ` are a neighbourhood basis of zero
(`TauCeti.Huber.PairOfDefinition.hasBasis_nhds_zero`). They are open additive subgroups, so a
Huber ring is nonarchimedean, which is exactly the hypothesis under which
`TauCeti/RingTheory/Huber/PowerBounded.lean` makes `A°` a subring.

## Main definitions

* `TauCeti.Huber.PairOfDefinition`: a pair of definition `(A₀, I)` for `A`.
* `TauCeti.Huber.IsHuberRing`: `A` admits a pair of definition.
* `TauCeti.Huber.IsTateRing`: a Huber ring with a topologically nilpotent unit.
* `TauCeti.Huber.IsPseudoUniformizer`: a topologically nilpotent unit of `A`.
* `TauCeti.Huber.PairOfDefinition.ofIsPseudoUniformizer`: the pair of definition `(A₀, ϖ A₀)`
  attached to an open bounded subring `A₀` containing a pseudouniformiser `ϖ`.
* `TauCeti.Huber.PairOfDefinition.map`: the image of a pair of definition along an open quotient
  map.
* `TauCeti.Huber.PairOfDefinition.quotient`: the image of a pair of definition in a quotient
  ring `A ⧸ J`.
* `TauCeti.Huber.PairOfDefinition.comap`: the pullback of a pair of definition along an
  embedding whose image contains the ring of definition.

## Main results

* `TauCeti.Huber.PairOfDefinition.mem_idealImage` and
  `TauCeti.Huber.PairOfDefinition.coe_idealImage`: membership in the image of `Iⁿ`.
* `TauCeti.Huber.PairOfDefinition.finiteType_map`: finite generation over a ring of definition
  descends along an open quotient map.
* `TauCeti.Huber.PairOfDefinition.span_image_eq_extendedIdealOfDefinition`: generators of `I`
  continue to generate its extension to `A`.
* `TauCeti.Huber.PairOfDefinition.hasBasis_nhds_zero`: the images of `Iⁿ` are a neighbourhood
  basis of zero.
* `TauCeti.Huber.PairOfDefinition.exists_pow_mem_idealImage_of_continuous`: a continuous map out
  of a ring with an adic topology maps some power of its ideal into the image of a given `Iⁿ`.
* `TauCeti.Huber.PairOfDefinition.isOpen_closure_zero_of_eventually_constant_powers`: if two
  adjacent powers of `I` agree, the closure of zero in the Huber ring is open.
* `TauCeti.Huber.PairOfDefinition.exists_pow_idealOfDefinition_mul_mem`: some `Iⁿ`
  multiplies a given element into a given open subring.
* `TauCeti.Huber.IsTateRing.of_continuous`: a continuous homomorphism out of a Tate ring makes a
  Huber target Tate.
* `TauCeti.Huber.IsPseudoUniformizer.mul_left_of_isUnit_of_isPowerBounded`: multiplying a
  pseudouniformiser by a power-bounded unit in a commutative monoid with zero and a topology
  gives a pseudouniformiser.
* `TauCeti.Huber.IsPseudoUniformizer.of_pow`: a root of a pseudouniformiser is a pseudouniformiser.
* `TauCeti.Huber.IsBounded.image_of_isPseudoUniformizer` and
  `TauCeti.Huber.IsPowerBounded.map_of_isPseudoUniformizer`: out of a topological monoid with zero
  admitting a pseudouniformiser, any morphism continuous at zero preserves boundedness and
  power-boundedness.
* `TauCeti.Huber.isInducing_of_isBounded_preimage`: a ring homomorphism which is continuous at `0`,
  out of a ring with a pseudouniformiser, is inducing if some neighbourhood of `0` has bounded
  preimage.
* `TauCeti.Huber.IsHuberRing.toNonarchimedeanRing`: a Huber ring is nonarchimedean.
* `TauCeti.Huber.IsHuberRing.isCountablyGenerated_nhds_zero`: its neighbourhoods of zero are
  countably generated. With the previous bullet these are exactly the two hypotheses Henkel's open
  mapping theorem asks of the underlying group, so both are instances.
* `IsTopologicallyNilpotent.exists_pow_mul` and
  `TauCeti.Huber.IsTateRing.exists_isTopologicallyNilpotent_pow_mul`: a power of a topologically
  nilpotent element — a pseudouniformiser, in the Tate case — rescales any element of `A` to a
  topologically nilpotent one. The multiplier is a unit in the Tate case, so the rescaled element
  is an associate of the original.
* `TauCeti.Huber.IsHuberRing.of_isOpenQuotientMap`: an open quotient of a Huber ring is a Huber
  ring.
* `TauCeti.Huber.IsHuberRing.quotient` and `TauCeti.Huber.IsTateRing.quotient`: a quotient of a
  Huber ring is a Huber ring, and a quotient of a Tate ring is a Tate ring.
* `TauCeti.Huber.PairOfDefinition.map_idealImage` and
  `TauCeti.Huber.PairOfDefinition.quotient_idealImage`: the neighbourhood basis of zero of the
  image (resp. quotient) pair of definition is the image of that of the original pair.
* `TauCeti.Huber.PairOfDefinition.comap_idealImage`: the neighbourhood basis of zero of the
  pullback pair of definition is the preimage of that of the original pair.
* `TauCeti.Huber.PairOfDefinition.isBounded_ringOfDefinition`: a ring of definition is bounded,
  hence `A₀ ≤ A°` (`TauCeti.Huber.PairOfDefinition.le_powerBoundedSubring`). This is the
  boundedness half of Wedhorn Corollary 6.4.
* `TauCeti.Huber.PairOfDefinition.isAdicComplete_idealOfDefinition`: the ring of definition of a
  complete Hausdorff Huber ring is complete for its ideal of definition.
* `TauCeti.Huber.isOpen_powerBoundedSubring`: `A°` is open in a Huber ring.
* `TauCeti.Huber.IsPseudoUniformizer.hasBasis_nhds_zero`: for a pseudouniformiser `ϖ` and a ring
  of definition `A₀` of a Tate ring, the sets `ϖⁿ A₀` are a neighbourhood basis of zero; the
  Tate-ring form is `TauCeti.Huber.IsTateRing.exists_hasBasis_nhds_zero`.
* `TauCeti.Huber.IsTateRing.of_isOpen_isBounded` and
  `TauCeti.Huber.isTateRing_iff_exists_isOpen_isBounded`: conversely, a topological ring with an
  open bounded subring and a pseudouniformiser is a Tate ring. This is how Tate rings given by a
  norm, such as nonarchimedean normed fields, are recognised.
* `TauCeti.Huber.IsHuberRing.of_discreteTopology`: a discrete ring is Huber, the simplest
  example.
* `TauCeti.Huber.PairOfDefinition.exists_pow_idealOfDefinition_eq_bot`: every ideal
  of definition of a discrete ring is nilpotent.
* `TauCeti.Huber.exists_sum_eq_of_mem_span_mul`: pure algebra, stated here because it is what
  finite generation of an ideal of definition is used through — an element of `(G) * K`, for a
  finite family `G`, is a `K`-linear combination of `G` itself.

## Provenance

`PairOfDefinition` and `IsHuberRing` follow the shape of sfingali's mathlib4#42312, which bundles
the same five fields; the name `PairOfDefinition` is used rather than that PR's `RingOfDefinition`
because the structure carries the pair `(A₀, I)`, which is what Wedhorn calls a pair of
definition — a ring of definition is the `A₀` alone. Everything else here is new.

## Implementation notes

The pair of definition is *data*, not a `Prop`-valued field of the ring: a Huber ring has many
pairs of definition and later layers choose between them. `IsHuberRing` is the `Prop` asserting
that the type of pairs is nonempty, in the shape used by mathlib4#42312.

## References

* [Wedhorn, *Adic Spaces*][wedhorn_adic], Proposition and Definition 6.1, Lemma 6.2 and
  Corollary 6.4.
* sfingali, *feat(Topology): huber (f-adic) rings*,
  [mathlib4#42312](https://github.com/leanprover-community/mathlib4/pull/42312).
-/

public section

open Filter Pointwise Topology

namespace TauCeti.Huber

section SpanMul

variable {R : Type*} [CommSemiring R]

/-- An element of `(G) * K` is a `K`-linear combination of the finite family `G`.

This is Mathlib's `Submodule.mem_ideal_smul_span_iff_exists_sum'` in the form the Huber theory
uses it: a `Finset.sum` over `G` itself, with cofactors given by a function on all of `R`, rather
than a `Finsupp` on the subtype `↥G`. It is what bounds, uniformly in `k`, the number of terms
needed to write an element of `Iⁿ⁺ᵏ = Iⁿ * Iᵏ` over generators of `Iⁿ`, both in Wedhorn Remark 6.8
(`TauCeti.RingTheory.Huber.Completion.Basic`) and in the identification of the neighbourhood
subgroups of `A⟨X⟩_T` with the powers of one finitely generated ideal
(`TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PairOfDefinition`). -/
theorem exists_sum_eq_of_mem_span_mul (G : Finset R) (K : Ideal R) {b : R}
    (hb : b ∈ Ideal.span (G : Set R) * K) :
    ∃ c : R → R, (∀ z, c z ∈ K) ∧ ∑ z ∈ G, z * c z = b := by
  classical
  -- Present `(G) * K` as `K • span (id '' G)`, so that the coefficients are handed to us.
  rw [mul_comm, ← Ideal.smul_eq_mul, ← Set.image_id (G : Set R)] at hb
  obtain ⟨a, ha, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum' _ _ _ _).mp hb
  -- Extend the coefficients from `G` to all of `R` by zero.
  refine ⟨fun z ↦ if h : z ∈ G then a ⟨z, h⟩ else 0, fun z ↦ ?_, ?_⟩
  · dsimp only
    split_ifs
    exacts [ha _, K.zero_mem]
  · rw [Finsupp.sum_fintype _ _ (by simp),
      ← Finset.sum_finset_coe (fun z ↦ z * if h : z ∈ G then a ⟨z, h⟩ else 0) G]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Finset.mem_coe.mp i.property, mul_comm]

end SpanMul

/-- A *pair of definition* `(A₀, I)` for a topological ring `A`: an open subring `A₀` together
with a finitely generated ideal `I` of `A₀` whose adic topology is the subspace topology.

This is data rather than a proposition, because a Huber ring generally has many pairs of
definition and the later theory chooses among them. -/
structure PairOfDefinition (A : Type*) [CommRing A] [TopologicalSpace A] where
  /-- The ring of definition `A₀`. -/
  ringOfDefinition : Subring A
  /-- The ring of definition is open in `A`. -/
  isOpen_ringOfDefinition : IsOpen (ringOfDefinition : Set A)
  /-- The ideal of definition `I ⊆ A₀`. -/
  idealOfDefinition : Ideal ringOfDefinition
  /-- The ideal of definition is finitely generated. -/
  fg_idealOfDefinition : idealOfDefinition.FG
  /-- The subspace topology on `A₀` is the `I`-adic topology. -/
  isAdic_idealOfDefinition : IsAdic idealOfDefinition

/-- A topological ring is a *Huber ring* — Wedhorn's *f-adic* ring — if it admits a pair of
definition. -/
class IsHuberRing (A : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] : Prop where
  /-- A Huber ring admits at least one pair of definition. -/
  nonempty_pairOfDefinition : Nonempty (PairOfDefinition A)

/-- A *pseudouniformiser* of a topological ring is a topologically nilpotent unit.

This is the topological notion, unrelated to Mathlib's `Valuation.IsUniformizer`, which asks a
*discretely valued* ring's element to have valuation the generator of the value group. A Tate
ring need carry no valuation at all. -/
def IsPseudoUniformizer {A : Type*} [MonoidWithZero A] [TopologicalSpace A] (a : A) : Prop :=
  IsUnit a ∧ IsTopologicallyNilpotent a

/-- Unfolding lemma for `TauCeti.Huber.IsPseudoUniformizer`. -/
@[simp]
theorem isPseudoUniformizer_iff {A : Type*} [MonoidWithZero A] [TopologicalSpace A] {a : A} :
    IsPseudoUniformizer a ↔ IsUnit a ∧ IsTopologicallyNilpotent a := (Iff.rfl)

/-- A pseudouniformiser is a unit. -/
theorem IsPseudoUniformizer.isUnit {A : Type*} [MonoidWithZero A] [TopologicalSpace A] {a : A}
    (ha : IsPseudoUniformizer a) : IsUnit a := ha.1

/-- A pseudouniformiser is topologically nilpotent. -/
theorem IsPseudoUniformizer.isTopologicallyNilpotent {A : Type*} [MonoidWithZero A]
    [TopologicalSpace A] {a : A} (ha : IsPseudoUniformizer a) :
    IsTopologicallyNilpotent a := ha.2

/-- **A continuous morphism of topological monoids with zero sends pseudouniformisers to
pseudouniformisers.** -/
theorem IsPseudoUniformizer.map {A B F : Type*} [MonoidWithZero A] [TopologicalSpace A]
    [MonoidWithZero B] [TopologicalSpace B] [FunLike F A B] [MonoidWithZeroHomClass F A B]
    {φ : F} (hφ : Continuous φ) {a : A} (ha : IsPseudoUniformizer a) :
    IsPseudoUniformizer (φ a) :=
  isPseudoUniformizer_iff.mpr ⟨ha.isUnit.map φ, ha.isTopologicallyNilpotent.map hφ⟩

/-- Multiplication on the left by a power-bounded unit preserves pseudouniformisers. -/
theorem IsPseudoUniformizer.mul_left_of_isUnit_of_isPowerBounded
    {A : Type*} [CommMonoidWithZero A] [TopologicalSpace A] {a u : A}
    (ha : IsPseudoUniformizer a) (hu : IsUnit u) (hb : IsPowerBounded u) :
    IsPseudoUniformizer (u * a) :=
  isPseudoUniformizer_iff.mpr ⟨hu.mul ha.isUnit,
    hb.isTopologicallyNilpotent_mul ha.isTopologicallyNilpotent⟩

/-- **A product of pseudouniformisers is a pseudouniformiser**: a topologically nilpotent element
is power-bounded, and a power-bounded element times a topologically nilpotent one is
topologically nilpotent. -/
theorem IsPseudoUniformizer.mul {A : Type*} [CommMonoidWithZero A] [TopologicalSpace A]
    [ContinuousMul A] {a b : A} (ha : IsPseudoUniformizer a) (hb : IsPseudoUniformizer b) :
    IsPseudoUniformizer (a * b) :=
  hb.mul_left_of_isUnit_of_isPowerBounded ha.isUnit
    (IsPowerBounded.of_isTopologicallyNilpotent ha.isTopologicallyNilpotent)

/-- **A root of a pseudouniformiser is a pseudouniformiser**: if `a ^ n` is a pseudouniformiser for
some `n ≠ 0`, then so is `a`. -/
theorem IsPseudoUniformizer.of_pow {A : Type*} [MonoidWithZero A] [TopologicalSpace A]
    [SeparatelyContinuousMul A] {a : A} {n : ℕ} (hn : n ≠ 0) (ha : IsPseudoUniformizer (a ^ n)) :
    IsPseudoUniformizer a :=
  isPseudoUniformizer_iff.mpr ⟨(isUnit_pow_iff hn).mp ha.isUnit,
    (isTopologicallyNilpotent_pow_iff hn).mp ha.isTopologicallyNilpotent⟩

/-- **Out of a topological monoid with zero admitting a pseudouniformiser, any morphism continuous
at zero sends bounded sets to bounded sets.** -/
theorem IsBounded.image_of_isPseudoUniformizer {A B F : Type*} [MonoidWithZero A]
    [TopologicalSpace A] [MonoidWithZero B] [TopologicalSpace B] [ContinuousMul B]
    [FunLike F A B] [MonoidWithZeroHomClass F A B] {ϖ : A} (hϖ : IsPseudoUniformizer ϖ)
    {φ : F} (hφ : ContinuousAt φ 0) {S : Set A} (hS : IsBounded S) :
    IsBounded (φ '' S) := by
  refine isBounded_iff.mpr fun U hU ↦ ?_
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := Filter.mem_prod_iff.mp
    ((by simpa [nhds_prod_eq] using (continuous_mul (M := B)).tendsto ((0 : B), (0 : B)) :
      Filter.Tendsto (fun p : B × B ↦ p.1 * p.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0)) hU)
  obtain ⟨m, hm⟩ := hS.exists_pow_mul_subset hϖ.isTopologicallyNilpotent (hφ (map_zero φ ▸ hW₂))
  obtain ⟨u, hu⟩ := hϖ.isUnit.pow m
  let v : Bˣ := Units.map (MonoidHom.ofClass φ) u
  refine ⟨(· * (↑v⁻¹ : B)) ⁻¹' W₁,
    (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds (by simpa using hW₁), ?_⟩
  rintro _ ⟨b, hb, _, ⟨s, hs, rfl⟩, rfl⟩
  have hmem₂ : (v : B) * φ s ∈ W₂ := by
    simpa [v, hu, ← map_pow, ← map_mul] using hm (Set.mul_mem_mul (Set.mem_singleton _) hs)
  simpa [mul_assoc] using hW (Set.mk_mem_prod hb hmem₂)

/-- **Out of a topological monoid with zero admitting a pseudouniformiser, any morphism continuous
at zero preserves power-boundedness.** -/
theorem IsPowerBounded.map_of_isPseudoUniformizer {A B F : Type*} [MonoidWithZero A]
    [TopologicalSpace A] [MonoidWithZero B] [TopologicalSpace B] [ContinuousMul B]
    [FunLike F A B] [MonoidWithZeroHomClass F A B] {ϖ : A} (hϖ : IsPseudoUniformizer ϖ)
    {φ : F} (hφ : ContinuousAt φ 0) {a : A} (ha : IsPowerBounded a) :
    IsPowerBounded (φ a) := by
  refine isPowerBounded_iff.mpr
    (((isPowerBounded_iff.mp ha).image_of_isPseudoUniformizer hϖ hφ).subset ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨a ^ n, ⟨n, rfl⟩, map_pow φ a n⟩

/-- **A ring homomorphism which is continuous at `0`, with bounded preimage of some neighbourhood of
`0`, is inducing**, if its source has a pseudouniformiser. Of the topologies, only continuity of
translations is used, and continuity of left multiplications of the target. -/
theorem isInducing_of_isBounded_preimage {A D : Type*} [Ring A] [TopologicalSpace A]
    [ContinuousConstVAdd A A] [Ring D] [TopologicalSpace D] [ContinuousConstVAdd D D]
    [ContinuousConstSMul D D] {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {ψ : A →+* D}
    (hψ : ContinuousAt ψ 0) {V : Set D} (hV : V ∈ 𝓝 0) (hb : IsBounded (ψ ⁻¹' V)) :
    IsInducing ψ := by
  refine isInducing_iff_nhds_zero.mpr
    (le_antisymm (by simpa using hψ.tendsto.le_comap) fun U hU ↦ ?_)
  -- As `ψ⁻¹(V)` is bounded, `U` contains `ϖ ^ n ψ⁻¹(V)` for some `n`. This contains the preimage of
  -- `ψ(ϖ ^ n) V`, which is a neighbourhood of `0`.
  obtain ⟨n, hn⟩ := hb.exists_pow_mul_subset hϖ.isTopologicallyNilpotent hU
  obtain ⟨w, hw⟩ := (hϖ.isUnit.pow n).exists_right_inv
  refine Filter.mem_comap.mpr ⟨(ψ w • ·) ⁻¹' V,
    (continuous_const_smul (ψ w)).tendsto' 0 0 (smul_zero _) hV, fun s hs ↦ ?_⟩
  have h := hn (Set.mul_mem_mul rfl (show w * s ∈ ψ ⁻¹' V by simpa using hs))
  rwa [← mul_assoc, hw, one_mul] at h

/-- A *Tate ring* is a Huber ring containing a pseudouniformiser, that is, a topologically
nilpotent unit. -/
class IsTateRing (A : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] : Prop
    extends IsHuberRing A where
  /-- A Tate ring contains a topologically nilpotent unit. -/
  exists_isPseudoUniformizer : ∃ a : A, IsPseudoUniformizer a

section Transport

variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

/-- **A continuous homomorphism out of a Tate ring makes a Huber target Tate** (Wedhorn,
*Adic Spaces*, Proposition 6.25): the image of a pseudouniformiser of `A` is a pseudouniformiser
of `B`.

The target must already be known to be Huber; this supplies only the pseudouniformiser. -/
theorem IsTateRing.of_continuous {F : Type*} [IsTateRing A] [IsHuberRing B] [FunLike F A B]
    [MonoidWithZeroHomClass F A B] {φ : F} (hφ : Continuous φ) : IsTateRing B where
  exists_isPseudoUniformizer :=
    (IsTateRing.exists_isPseudoUniformizer (A := A)).imp' φ fun _ ha ↦ ha.map hφ

end Transport

namespace PairOfDefinition

variable {A : Type*} [CommRing A] [TopologicalSpace A]

/-- The image in `A` of the `n`-th power of the ideal of definition. These sets are the
neighbourhood basis of zero of a Huber ring. -/
def idealImage (P : PairOfDefinition A) (n : ℕ) : AddSubgroup A :=
  (P.idealOfDefinition ^ n).toAddSubgroup.map P.ringOfDefinition.subtype.toAddMonoidHom

/-- As a set, `Iⁿ`'s image in `A` is the image of `Iⁿ ⊆ A₀` under the inclusion `A₀ → A`. -/
@[simp]
theorem coe_idealImage (P : PairOfDefinition A) (n : ℕ) : (P.idealImage n : Set A) =
    Subtype.val ''
      ((P.idealOfDefinition ^ n : Ideal P.ringOfDefinition) : Set P.ringOfDefinition) := by
  ext x
  simp [idealImage]

/-- Membership in the image of `Iⁿ`. -/
@[simp]
theorem mem_idealImage (P : PairOfDefinition A) (n : ℕ) {x : A} :
    x ∈ P.idealImage n ↔
      ∃ y ∈ (P.idealOfDefinition ^ n : Ideal P.ringOfDefinition), (y : A) = x := by
  simp [idealImage]

/-- The images of the powers of the ideal of definition are nested. -/
theorem idealImage_anti (P : PairOfDefinition A) {m n : ℕ} (h : m ≤ n) :
    P.idealImage n ≤ P.idealImage m := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (P.mem_idealImage n).mp hx
  exact (P.mem_idealImage m).mpr ⟨y, Ideal.pow_le_pow_right h hy, rfl⟩

/-- `Iⁿ ⊆ A` lies in the ring of definition. -/
theorem idealImage_le_ringOfDefinition (P : PairOfDefinition A) (n : ℕ) :
    P.idealImage n ≤ P.ringOfDefinition.toAddSubgroup := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := (P.mem_idealImage n).mp hx
  exact y.property

/-- `Iⁿ ⊆ A` absorbs multiplication by an element of the ring of definition. -/
theorem mul_mem_idealImage (P : PairOfDefinition A) {n : ℕ} {a x : A}
    (ha : a ∈ P.ringOfDefinition) (hx : x ∈ P.idealImage n) : a * x ∈ P.idealImage n := by
  obtain ⟨y, hy, rfl⟩ := (P.mem_idealImage n).mp hx
  exact (P.mem_idealImage n).mpr ⟨⟨a, ha⟩ * y, Ideal.mul_mem_left _ _ hy, by push_cast; ring⟩

/-- The images of the powers of the ideal of definition multiply: `Iᵃ · Iᵇ ⊆ Iᵃ⁺ᵇ`. -/
theorem mul_mem_idealImage_add (P : PairOfDefinition A) {a b : ℕ} {x y : A}
    (hx : x ∈ P.idealImage a) (hy : y ∈ P.idealImage b) : x * y ∈ P.idealImage (a + b) := by
  obtain ⟨u, hu, rfl⟩ := (P.mem_idealImage a).mp hx
  obtain ⟨v, hv, rfl⟩ := (P.mem_idealImage b).mp hy
  exact (P.mem_idealImage (a + b)).mpr
    ⟨u * v, (pow_add P.idealOfDefinition a b).symm ▸ Ideal.mul_mem_mul hu hv, by push_cast; ring⟩

/-- **One coefficient, decomposed.** An element of `Iⁿ⁺¹ ⊆ A` is a combination of a finite
generating set `G` of `I` with cofactors in `Iⁿ`. -/
theorem exists_sum_eq_of_mem_idealImage_succ (P : PairOfDefinition A)
    {G : Finset P.ringOfDefinition}
    (hG : Ideal.span (G : Set P.ringOfDefinition) = P.idealOfDefinition) (n : ℕ) {x : A}
    (hx : x ∈ P.idealImage (n + 1)) :
    ∃ c : P.ringOfDefinition → A,
      (∀ z, c z ∈ P.idealImage n) ∧ ∑ z ∈ G, (z : A) * c z = x := by
  obtain ⟨y, hy, rfl⟩ := (P.mem_idealImage (n + 1)).mp hx
  have hy' : y ∈ Ideal.span (G : Set P.ringOfDefinition) * P.idealOfDefinition ^ n := by
    rw [hG, ← pow_succ']
    exact hy
  obtain ⟨c, hc, hsum⟩ := exists_sum_eq_of_mem_span_mul G (P.idealOfDefinition ^ n) hy'
  refine ⟨fun z ↦ (c z : A), fun z ↦ (P.mem_idealImage n).mpr ⟨c z, hc z, rfl⟩, ?_⟩
  rw [← hsum]
  push_cast
  rfl

/-- The ideal `I · A` of `A` generated by the ideal of definition `I ⊆ A₀`. This is core data of
a pair of definition; `TauCeti/RingTheory/Huber/OpenIdeal.lean` characterises the open ideals of
`A` in terms of its powers. -/
def extendedIdealOfDefinition (P : PairOfDefinition A) : Ideal A :=
  P.idealOfDefinition.map P.ringOfDefinition.subtype

/-- Unfolding lemma for `TauCeti.Huber.PairOfDefinition.extendedIdealOfDefinition`. -/
theorem extendedIdealOfDefinition_def (P : PairOfDefinition A) :
    P.extendedIdealOfDefinition = P.idealOfDefinition.map P.ringOfDefinition.subtype := (rfl)

/-- Membership in `I · A` is membership in the ideal *spanned* by the image of `I`.

There is no simpler characterisation: the image of `I` under `A₀ → A` is an additive subgroup but
not in general an ideal of `A`, so `x ∈ I · A` is strictly weaker than `∃ y ∈ I, ↑y = x`. For
`A₀ = ℤ_[p] ⊆ A = ℚ_[p]` and `I = p • ℤ_[p]` the image is `p • ℤ_[p]` while the ideal it
generates is all of `ℚ_[p]`. -/
@[simp]
theorem mem_extendedIdealOfDefinition_iff (P : PairOfDefinition A) {x : A} :
    x ∈ P.extendedIdealOfDefinition ↔
      x ∈ Ideal.span (Subtype.val '' (P.idealOfDefinition : Set P.ringOfDefinition)) := by
  rw [P.extendedIdealOfDefinition_def, ← Ideal.span_eq P.idealOfDefinition, Ideal.map_span]
  simp

/-- The extended ideal `I · A` is finitely generated, because `I` is. -/
theorem fg_extendedIdealOfDefinition (P : PairOfDefinition A) :
    P.extendedIdealOfDefinition.FG :=
  P.fg_idealOfDefinition.map _

open scoped Classical in
/-- A finite generating set of the ideal of definition, mapped into `A`, generates the extended
ideal of definition. -/
theorem span_image_eq_extendedIdealOfDefinition (P : PairOfDefinition A)
    (G : Finset P.ringOfDefinition)
    (hG : Ideal.span (G : Set P.ringOfDefinition) = P.idealOfDefinition) :
    Ideal.span ((G.image ((↑) : P.ringOfDefinition → A) : Finset A) : Set A) =
      P.extendedIdealOfDefinition := by
  rw [P.extendedIdealOfDefinition_def, ← hG, Ideal.map_span]
  congr 1
  ext a
  simp

/-- Each `Iⁿ` is open in `A`. -/
theorem isOpen_idealImage (P : PairOfDefinition A) (n : ℕ) :
    IsOpen (P.idealImage n : Set A) :=
  P.isOpen_ringOfDefinition.isOpenEmbedding_subtypeVal.isOpenMap _
    (P.isAdic_idealOfDefinition.isOpen_pow n)

/-- The image of `Iⁿ` as an open additive subgroup of `A`. -/
private def openAddSubgroup (P : PairOfDefinition A) (n : ℕ) :
    OpenAddSubgroup A where
  toAddSubgroup := P.idealImage n
  isOpen' := P.isOpen_idealImage n

/-- Wedhorn Proposition and Definition 6.1: the images in `A` of the powers of the ideal of
definition are a neighbourhood basis of zero. -/
theorem hasBasis_nhds_zero (P : PairOfDefinition A) :
    (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (P.idealImage n : Set A) := by
  have hmap : Filter.map ((↑) : P.ringOfDefinition → A) (𝓝 0) = 𝓝 (0 : A) :=
    P.isOpen_ringOfDefinition.isOpenEmbedding_subtypeVal.map_nhds_eq 0
  rw [← hmap]
  exact P.isAdic_idealOfDefinition.hasBasis_nhds_zero.map _

/-- A continuous map out of a ring with an `I`-adic topology maps a power of `I` into the image in
`A` of any given power of the ideal of definition of `P`, these being a neighbourhood basis of zero
(`TauCeti.Huber.PairOfDefinition.hasBasis_nhds_zero`). -/
theorem exists_pow_mem_idealImage_of_continuous (P : PairOfDefinition A) {R : Type*} [CommRing R]
    [TopologicalSpace R] {I : Ideal R} (hI : IsAdic I) {g : R →+* A} (hg : Continuous g)
    (k : ℕ) : ∃ m, ∀ w ∈ I ^ m, g w ∈ P.idealImage k := by
  obtain ⟨m, -, hm⟩ := (hI.hasBasis_nhds_zero.tendsto_iff P.hasBasis_nhds_zero).mp
    (map_zero g ▸ hg.tendsto 0) k trivial
  exact ⟨m, fun w hw ↦ hm w hw⟩

/-- If two adjacent powers of an ideal of definition agree, then the closure of zero in the
ambient Huber ring is open. The stable image of that power is both a basic open neighbourhood
and the intersection of all basic neighbourhoods. -/
theorem isOpen_closure_zero_of_eventually_constant_powers [IsTopologicalRing A]
    (P : PairOfDefinition A)
    (hstable : ∃ n : ℕ,
      P.idealOfDefinition ^ (n + 1) = P.idealOfDefinition ^ n) :
    IsOpen (Ideal.closure (⊥ : Ideal A) : Set A) := by
  obtain ⟨n, hsucc⟩ := hstable
  have hn : ∀ k, n ≤ k →
      P.idealOfDefinition ^ k = P.idealOfDefinition ^ n :=
    fun k hk ↦ TauCeti.pow_eq_pow_of_pow_succ_eq_pow hsucc hk
  have hclosed : IsClosed (P.idealImage n : Set A) :=
    AddSubgroup.isClosed_of_isOpen _ (P.isOpen_idealImage n)
  have hclosure_le : (Ideal.closure (⊥ : Ideal A) : Set A) ⊆ P.idealImage n := by
    rw [Ideal.coe_closure, Submodule.bot_coe]
    exact closure_minimal (by simp) hclosed
  have himage_le : (P.idealImage n : Set A) ⊆ Ideal.closure (⊥ : Ideal A) := by
    intro x hx
    rw [Ideal.coe_closure, Submodule.bot_coe]
    refine mem_closure_iff_nhds.mpr fun U hU ↦ ?_
    rw [← map_add_left_nhds_zero x, Filter.mem_map] at hU
    obtain ⟨k, -, hk⟩ := P.hasBasis_nhds_zero.mem_iff.mp hU
    have hx' : x ∈ P.idealImage (n + k) := by
      obtain ⟨a, ha, rfl⟩ := (P.mem_idealImage n).mp hx
      exact (P.mem_idealImage (n + k)).mpr
        ⟨a, by rw [hn (n + k) (Nat.le_add_right n k)]; exact ha, rfl⟩
    have hneg : -x ∈ P.idealImage k :=
      (P.idealImage_anti (Nat.le_add_left k n)) ((P.idealImage (n + k)).neg_mem hx')
    refine ⟨0, ?_, Set.mem_singleton 0⟩
    simpa using hk hneg
  rw [Set.Subset.antisymm hclosure_le himage_le]
  exact P.isOpen_idealImage n

/-- **A power of the ideal of definition multiplies any element into any open subring.**
Multiplication by `x` is continuous, so the preimage of `B` is a neighbourhood of `0`, and the
images of the powers of `I` are a neighbourhood basis there
(`TauCeti.Huber.PairOfDefinition.hasBasis_nhds_zero`). -/
theorem exists_pow_idealOfDefinition_mul_mem [SeparatelyContinuousMul A] (P : PairOfDefinition A)
    {B : Subring A} (hB : IsOpen (B : Set A)) (x : A) :
    ∃ n : ℕ, ∀ a ∈ P.idealOfDefinition ^ n, x * (a : A) ∈ B := by
  have h0 : (0 : A) ∈ (x * ·) ⁻¹' (B : Set A) := by simp
  obtain ⟨n, -, hn⟩ :=
    P.hasBasis_nhds_zero.mem_iff.mp ((hB.preimage (continuous_const_mul x)).mem_nhds h0)
  exact ⟨n, fun a ha ↦ hn ((P.mem_idealImage n).mpr ⟨a, ha, rfl⟩)⟩

/-- **A unit multiple of one level of the filtration contains a deeper level**: for a unit `u` of
`A` and any `N`, some `Iᴺ'` lands inside `u · Iᴺ`.

This is what lets a denominator be rescaled by a unit: the standing hypotheses of a presentation
are stated at some level of the filtration, and rescaling moves that level by a unit. -/
theorem exists_idealImage_subset_image_mul_left [IsTopologicalRing A] (P : PairOfDefinition A)
    {u : A} (hu : IsUnit u) (N : ℕ) :
    ∃ N' : ℕ, (P.idealImage N' : Set A) ⊆ (u * ·) '' (P.idealImage N : Set A) := by
  have hmem : (u * ·) '' (P.idealImage N : Set A) ∈ 𝓝 (0 : A) := by
    have h := smul_mem_nhds_smul (α := A) hu.unit
      ((P.isOpen_idealImage N).mem_nhds (P.idealImage N).zero_mem)
    simpa [← Set.image_smul, Units.smul_def] using h
  obtain ⟨N', -, hN'⟩ := P.hasBasis_nhds_zero.mem_iff.mp hmem
  exact ⟨N', hN'⟩

/-- **An element of the ideal of definition is topologically nilpotent.** Its powers lie in the
successive `Iⁿ`, whose images are a neighbourhood basis of zero
(`TauCeti.Huber.PairOfDefinition.hasBasis_nhds_zero`), so they converge to `0` in `A`.

This is the property Wedhorn uses throughout §7.2: it is what forces a continuous valuation to
have cofinal values on `I`, and hence `v a < 1` there (Theorem 7.10). -/
theorem isTopologicallyNilpotent_of_mem_idealOfDefinition (P : PairOfDefinition A)
    {a : P.ringOfDefinition} (ha : a ∈ P.idealOfDefinition) :
    IsTopologicallyNilpotent (a : A) := by
  rw [IsTopologicallyNilpotent, P.hasBasis_nhds_zero.tendsto_right_iff]
  intro n _
  filter_upwards [Filter.eventually_ge_atTop n] with m hm
  refine (P.mem_idealImage n).mpr ⟨a ^ m, ?_, by push_cast; ring⟩
  exact Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow ha m)

/-- **An element of the image of `Iⁿ` is topologically nilpotent**, for `n ≠ 0`. Unpacking the
membership gives an element of `Iⁿ ⊆ I`, so `isTopologicallyNilpotent_of_mem_idealOfDefinition`
applies. This is the form consumers meet, `idealImage` being what
`TauCeti.Huber.PairOfDefinition.hasBasis_nhds_zero` is stated with.

`n ≠ 0` is needed, not incidental: `I ^ 0 = ⊤`, so `idealImage 0` is the image of the whole ring
of definition and its elements are not topologically nilpotent in general. -/
theorem isTopologicallyNilpotent_of_mem_idealImage (P : PairOfDefinition A) {n : ℕ} (hn : n ≠ 0)
    {a : A} (ha : a ∈ P.idealImage n) : IsTopologicallyNilpotent a := by
  obtain ⟨y, hy, rfl⟩ := (P.mem_idealImage n).mp ha
  exact P.isTopologicallyNilpotent_of_mem_idealOfDefinition (Ideal.pow_le_self hn hy)

/-- A ring admitting a pair of definition is nonarchimedean. -/
theorem toNonarchimedeanRing [IsTopologicalRing A] (P : PairOfDefinition A) :
    NonarchimedeanRing A where
  is_nonarchimedean U hU := by
    obtain ⟨n, -, hn⟩ := P.hasBasis_nhds_zero.mem_iff.mp hU
    exact ⟨P.openAddSubgroup n, hn⟩

/-- Wedhorn Corollary 6.4: a ring of definition is bounded. -/
theorem isBounded_ringOfDefinition (P : PairOfDefinition A) :
    IsBounded (P.ringOfDefinition : Set A) := by
  rw [isBounded_iff]
  intro U hU
  obtain ⟨n, -, hn⟩ := P.hasBasis_nhds_zero.mem_iff.mp hU
  refine ⟨P.idealImage n, (P.isOpen_idealImage n).mem_nhds (P.idealImage n).zero_mem, ?_⟩
  rintro _ ⟨_, ⟨x, hx, rfl⟩, a, ha, rfl⟩
  exact hn ⟨x * ⟨a, ha⟩, Ideal.mul_mem_right _ _ hx, rfl⟩

/-- A ring of definition consists of power-bounded elements: `A₀ ≤ A°`. The nonarchimedean
hypothesis is only needed to state it, since `P` itself supplies one. -/
theorem le_powerBoundedSubring [NonarchimedeanRing A] (P : PairOfDefinition A) :
    P.ringOfDefinition ≤ powerBoundedSubring A := fun _ ha ↦
  mem_powerBoundedSubring.mpr (P.isBounded_ringOfDefinition.isPowerBounded_of_mem ha)

/-- A ring of definition is closed, being an open additive subgroup. -/
theorem isClosed_ringOfDefinition [IsTopologicalAddGroup A] (P : PairOfDefinition A) :
    IsClosed (P.ringOfDefinition : Set A) :=
  P.ringOfDefinition.toAddSubgroup.isClosed_of_isOpen P.isOpen_ringOfDefinition

/-- A sum of elements of `c A₀` lies in `c A₀`, for `c` a unit: the set is closed, being the
image of the closed subring `A₀` under multiplication by a unit. -/
theorem mem_smul_of_hasSum [IsTopologicalRing A] (P : PairOfDefinition A) {c : A} (hc : IsUnit c)
    {ι : Type*} {f : ι → A} {s : A} (hs : HasSum f s)
    (hf : ∀ i, f i ∈ c • (P.ringOfDefinition : Set A)) :
    s ∈ c • (P.ringOfDefinition : Set A) := by
  obtain ⟨u, rfl⟩ := hc
  simp only [Set.mem_smul_set, SetLike.mem_coe] at hf ⊢
  refine ⟨↑u⁻¹ * s, (hs.mul_left _).mem (s := P.ringOfDefinition) P.isClosed_ringOfDefinition
    fun i ↦ ?_, ?_⟩
  · obtain ⟨r, hr, hfi⟩ := hf i
    rwa [← hfi, smul_eq_mul, Units.inv_mul_cancel_left]
  · rw [smul_eq_mul, Units.mul_inv_cancel_left]

/-- The image of a pair of definition along an open quotient map `f : A →+* B`: its ring of
definition is the image of `A₀` and its ideal of definition is the image of `I`. -/
def map {B : Type*} [CommRing B] [TopologicalSpace B]
    (P : PairOfDefinition A) (f : A →+* B) (hf : IsOpenQuotientMap f) : PairOfDefinition B := by
  let A₀ : Subring B := P.ringOfDefinition.map f
  let f₀ : P.ringOfDefinition →+* A₀ :=
    (f.comp P.ringOfDefinition.subtype).codRestrict A₀ fun a ↦
      Subring.mem_map.mpr ⟨a, a.property, rfl⟩
  have hf₀_cont : Continuous f₀ := (hf.continuous.comp continuous_subtypeVal).subtype_mk _
  have hf₀_open : IsOpenMap f₀ :=
    hf.isOpenMap.subtype_map P.isOpen_ringOfDefinition
      (fun a ha ↦ Subring.mem_map.mpr ⟨a, ha, rfl⟩)
  have hf₀_surj : Function.Surjective f₀ := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, rfl⟩ := Subring.mem_map.mp hx
    exact ⟨⟨a, ha⟩, rfl⟩
  refine
    { ringOfDefinition := A₀
      isOpen_ringOfDefinition := by
        rw [Subring.coe_map]
        exact hf.isOpenMap _ P.isOpen_ringOfDefinition
      idealOfDefinition := P.idealOfDefinition.map f₀
      fg_idealOfDefinition := P.fg_idealOfDefinition.map f₀
      isAdic_idealOfDefinition :=
        P.isAdic_idealOfDefinition.map_of_isOpenQuotientMap f₀ ⟨hf₀_surj, hf₀_cont, hf₀_open⟩ }

/-- The ring of definition of the image of a pair of definition along an open quotient map is the
image of the original one. -/
@[simp]
theorem map_ringOfDefinition {B : Type*} [CommRing B] [TopologicalSpace B]
    (P : PairOfDefinition A) (f : A →+* B) (hf : IsOpenQuotientMap f) :
    (P.map f hf).ringOfDefinition = P.ringOfDefinition.map f :=
  (rfl)

/-- The ideal of definition of the image pair of definition is the image of the original one,
under the map `A₀ → f(A₀)` induced by `f`. -/
@[simp]
theorem map_idealOfDefinition {B : Type*} [CommRing B]
    [TopologicalSpace B] (P : PairOfDefinition A) (f : A →+* B)
    (hf : IsOpenQuotientMap f) :
    (P.map f hf).idealOfDefinition = P.idealOfDefinition.map
      ((f.comp P.ringOfDefinition.subtype).codRestrict
        (P.map f hf).ringOfDefinition fun a ↦
          P.map_ringOfDefinition f hf ▸ Subring.mem_map.mpr ⟨a, a.property, rfl⟩) :=
  (rfl)

/-- **The neighbourhood basis of the image pair is the image of the original one**: the image in
`B` of the `n`-th power of the ideal of definition of `P.map f hf` is the image of
`P.idealImage n` under `f`. -/
@[simp]
theorem map_idealImage {B : Type*} [CommRing B] [TopologicalSpace B]
    (P : PairOfDefinition A) (f : A →+* B) (hf : IsOpenQuotientMap f)
    (n : ℕ) :
    (P.map f hf).idealImage n = (P.idealImage n).map (f : A →+ B) := by
  set f₀ : P.ringOfDefinition →+* (P.map f hf).ringOfDefinition :=
    (f.comp P.ringOfDefinition.subtype).codRestrict
      (P.map f hf).ringOfDefinition fun a ↦ Subring.mem_map.mpr ⟨a, a.property, rfl⟩
  have hf₀ : Function.Surjective f₀ := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, rfl⟩ := Subring.mem_map.mp hx
    exact ⟨⟨a, ha⟩, rfl⟩
  ext x
  simp only [mem_idealImage, AddSubgroup.mem_map, AddMonoidHom.coe_ofClass]
  rw [map_idealOfDefinition, ← Ideal.map_pow]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective f₀ hf₀).mp hy
    exact ⟨a, ⟨a, ha, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨f₀ a, Ideal.mem_map_of_mem f₀ ha, rfl⟩

/-- **Finite generation over a ring of definition descends along an open quotient map**: if `A` is
finite type over `P.ringOfDefinition` and `f : A →+* B` is an open quotient map, then `B` is
finite type over the image ring of definition `(P.map f hf).ringOfDefinition`. -/
instance finiteType_map {B : Type*} [CommRing B] [TopologicalSpace B]
    (P : PairOfDefinition A) [hfg : Algebra.FiniteType P.ringOfDefinition A]
    (f : A →+* B) (hf : IsOpenQuotientMap f) :
    Algebra.FiniteType (P.map f hf).ringOfDefinition B := by
  let f₀ : P.ringOfDefinition →+* (P.map f hf).ringOfDefinition :=
    (f.comp P.ringOfDefinition.subtype).codRestrict _ fun a ↦
      Subring.mem_map.mpr ⟨a, a.property, rfl⟩
  have hcomp : ((algebraMap (P.map f hf).ringOfDefinition B).comp f₀).FiniteType :=
    (RingHom.finiteType_algebraMap.mpr hfg).comp_surjective hf.surjective
  exact RingHom.finiteType_algebraMap.mp (RingHom.FiniteType.of_comp_finiteType hcomp)

/-- The image of a pair of definition in a quotient ring `A ⧸ J`, with the quotient topology: its
ring of definition is the image of `A₀` (`TauCeti.Huber.PairOfDefinition.quotient_ringOfDefinition`)
and its ideal of definition is the image of `I`. -/
def quotient [IsTopologicalRing A] (P : PairOfDefinition A) (J : Ideal A) :
    PairOfDefinition (A ⧸ J) :=
  P.map (Ideal.Quotient.mk J) (QuotientRing.isOpenQuotientMap_mk J)

/-- The ring of definition of the quotient pair of definition is the image of the original one. -/
theorem quotient_ringOfDefinition [IsTopologicalRing A] (P : PairOfDefinition A) (J : Ideal A) :
    (P.quotient J).ringOfDefinition = P.ringOfDefinition.map (Ideal.Quotient.mk J) :=
  P.map_ringOfDefinition _ _

/-- **The neighbourhood basis of the quotient pair is the image of the original one**: the image
in `A ⧸ J` of the `n`-th power of the ideal of definition of the quotient pair is the image of
`P.idealImage n` under the quotient map. -/
theorem quotient_idealImage [IsTopologicalRing A] (P : PairOfDefinition A) (J : Ideal A)
    (n : ℕ) :
    (P.quotient J).idealImage n = (P.idealImage n).map (Ideal.Quotient.mk J).toAddMonoidHom :=
  P.map_idealImage _ _ n

/-- The identification of `f⁻¹(A₀)` with `A₀` induced by an injective `f` whose image contains
the ring of definition `A₀`. -/
private noncomputable def comapRingOfDefinitionEquiv (P : PairOfDefinition A) {B : Type*}
    [CommRing B] (f : B →+* A) (hf : Function.Injective f) (hP : P.ringOfDefinition ≤ f.range) :
    P.ringOfDefinition.comap f ≃+* P.ringOfDefinition :=
  (Subring.equivMapOfInjective _ f hf).trans
    (RingEquiv.subringCongr (Subring.map_comap_eq_self hP))

/-- The identification `f⁻¹(A₀) ≃+* A₀` acts as `f` on underlying elements. -/
private theorem coe_comapRingOfDefinitionEquiv_apply (P : PairOfDefinition A) {B : Type*}
    [CommRing B] (f : B →+* A) (hf : Function.Injective f) (hP : P.ringOfDefinition ≤ f.range)
    (b : P.ringOfDefinition.comap f) :
    (P.comapRingOfDefinitionEquiv f hf hP b : A) = f b :=
  -- Both `Subring.equivMapOfInjective` and `RingEquiv.subringCongr` act as the identity on the
  -- underlying element in `A`, so this holds by unfolding them.
  rfl

/-- The pullback of a pair of definition along an embedding `f : B →+* A` whose image
contains the ring of definition: its ring of definition is `f⁻¹(A₀)`, which `f` identifies with
`A₀` as a topological ring, and its ideal of definition is the preimage of `I` under that
identification (`TauCeti.Huber.PairOfDefinition.mem_comap_idealOfDefinition`). -/
noncomputable def comap {B : Type*} [CommRing B] [TopologicalSpace B]
    (P : PairOfDefinition A) (f : B →+* A) (hf : IsEmbedding f)
    (hP : P.ringOfDefinition ≤ f.range) : PairOfDefinition B :=
  let e := P.comapRingOfDefinitionEquiv f hf.injective hP
  have he : IsInducing e :=
    (hf.isInducing.comp IsInducing.subtypeVal).codRestrict fun b ↦ b.property
  { ringOfDefinition := P.ringOfDefinition.comap f
    isOpen_ringOfDefinition := P.isOpen_ringOfDefinition.preimage hf.continuous
    idealOfDefinition := P.idealOfDefinition.comap (e : P.ringOfDefinition.comap f →+* _)
    fg_idealOfDefinition := by
      rw [← Ideal.map_symm]
      exact P.fg_idealOfDefinition.map (RingHomClass.toRingHom e.symm)
    -- Elaborating this field as a tactic block, once the ideal above is fixed, avoids a costly
    -- unification of the bundled coercion of `e` against the structure's own field.
    isAdic_idealOfDefinition := by exact P.isAdic_idealOfDefinition.comap e he }

/-- The ring of definition of the pullback pair of definition is the preimage of the original
one. -/
@[simp]
theorem comap_ringOfDefinition {B : Type*} [CommRing B]
    [TopologicalSpace B] (P : PairOfDefinition A) (f : B →+* A)
    (hf : IsEmbedding f) (hP : P.ringOfDefinition ≤ f.range) :
    (P.comap f hf hP).ringOfDefinition = P.ringOfDefinition.comap f :=
  (rfl)

/-- An element of the ring of definition of the pullback pair of definition lies in its ideal of
definition exactly when its image lies in the original ideal of definition. -/
@[simp]
theorem mem_comap_idealOfDefinition {B : Type*} [CommRing B]
    [TopologicalSpace B] (P : PairOfDefinition A) (f : B →+* A)
    (hf : IsEmbedding f) (hP : P.ringOfDefinition ≤ f.range)
    {b : (P.comap f hf hP).ringOfDefinition} :
    b ∈ (P.comap f hf hP).idealOfDefinition ↔
      (⟨f b, Subring.mem_comap.mp (P.comap_ringOfDefinition f hf hP ▸ b.property)⟩ :
        P.ringOfDefinition) ∈ P.idealOfDefinition :=
  Ideal.mem_comap.trans <| Iff.of_eq <| congrArg (· ∈ P.idealOfDefinition) <| Subtype.ext <|
    P.coe_comapRingOfDefinitionEquiv_apply f hf.injective hP b

/-- **The neighbourhood basis of the pullback pair is the preimage of the original one**: the
image in `B` of the `n`-th power of the ideal of definition of `P.comap f hf hP` is the preimage
of `P.idealImage n` under `f`. -/
@[simp]
theorem comap_idealImage {B : Type*} [CommRing B] [TopologicalSpace B]
    (P : PairOfDefinition A) (f : B →+* A) (hf : IsEmbedding f)
    (hP : P.ringOfDefinition ≤ f.range) (n : ℕ) :
    (P.comap f hf hP).idealImage n = (P.idealImage n).comap (f : B →+ A) := by
  let e : (P.comap f hf hP).ringOfDefinition ≃+* P.ringOfDefinition :=
    P.comapRingOfDefinitionEquiv f hf.injective hP
  -- The ideal of definition of the pullback is, by construction, the preimage under `e`.
  have hI : (P.comap f hf hP).idealOfDefinition = P.idealOfDefinition.comap e := rfl
  ext x
  simp only [mem_idealImage, AddSubgroup.mem_comap, AddMonoidHom.coe_ofClass]
  rw [hI, ← Ideal.comap_pow_of_ringEquiv]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e y, hy, P.coe_comapRingOfDefinitionEquiv_apply f hf.injective hP y⟩
  · rintro ⟨z, hz, hzx⟩
    have hx : f x ∈ P.ringOfDefinition := hzx ▸ z.property
    have hez : e ⟨x, hx⟩ = z := Subtype.ext <|
      (P.coe_comapRingOfDefinitionEquiv_apply f hf.injective hP ⟨x, hx⟩).trans hzx.symm
    exact ⟨⟨x, hx⟩, by rwa [Ideal.mem_comap, RingHom.coe_coe, hez], rfl⟩


end PairOfDefinition

section Complete

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
  [T0Space A]

/-- **The ring of definition of a complete Hausdorff Huber ring is adically complete.** If `A` is
complete and Hausdorff, then for every pair of definition `(A₀, I)` the ring `A₀` is `I`-adically
complete: being an open subgroup it is closed, hence complete, and its topology is `I`-adic. -/
instance PairOfDefinition.isAdicComplete_idealOfDefinition (P : PairOfDefinition A) :
    IsAdicComplete P.idealOfDefinition P.ringOfDefinition := by
  have : IsUniformAddGroup P.ringOfDefinition := P.ringOfDefinition.toAddSubgroup.isUniformAddGroup
  have : CompleteSpace P.ringOfDefinition := P.isClosed_ringOfDefinition.completeSpace_coe
  exact P.isAdic_idealOfDefinition.isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

end Complete

/-- **A topologically nilpotent element rescales any element to a topologically nilpotent one.**
In a Huber ring, for topologically nilpotent `ϖ` and any `s`, some `ϖ ^ i * s` is topologically
nilpotent.

Use it to make a hypothesis of topological nilpotence available for an element that need not have
it: replace `s` by `ϖ ^ i * s`, which differs from it by a factor drawn from the topology rather
than an arbitrary one. When `ϖ` is a pseudouniformiser that factor is a unit, so the replacement
is an associate of `s`; `TauCeti.Huber.IsTateRing.exists_isTopologicallyNilpotent_pow_mul` is the
form that records this. -/
theorem _root_.IsTopologicallyNilpotent.exists_pow_mul {A : Type*} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] {ϖ : A}
    (hϖ : IsTopologicallyNilpotent ϖ) (s : A) : ∃ i : ℕ, IsTopologicallyNilpotent (ϖ ^ i * s) := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  have := P.toNonarchimedeanRing
  obtain ⟨i, hi⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hϖ
    (P.isOpen_ringOfDefinition.mem_nhds (zero_mem _)) s
  rw [mul_comm] at hi
  have hpb : IsPowerBounded (ϖ ^ i * s) :=
    mem_powerBoundedSubring.mp (P.le_powerBoundedSubring hi)
  exact ⟨i + 1, by simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using
    hpb.isTopologicallyNilpotent_mul hϖ⟩

/-- **A pseudouniformiser rescales any element to a topologically nilpotent one.** For `s : A`
in a Tate ring there are a pseudouniformiser `ϖ` and an exponent `i` with `ϖ ^ i * s`
topologically nilpotent.

`ϖ ^ i` is a unit, so `s` and `ϖ ^ i * s` are associated. Any construction depending on an
element only up to associates is therefore unchanged by the rescaling, while hypotheses asking
topological nilpotence of that element become available; `IsLocalization.Away` is the case that
matters, by `IsLocalization.Away.of_associated`.

Rescaling a *denominator* alone is not such a construction: the fractions `t / s` are not the
fractions `t / (ϖ ^ i * s)`, so a rational localisation `A⟨T/s⟩` is preserved only if the
numerators are rescaled by the same unit.

A caller who already holds a topologically nilpotent element should use
`IsTopologicallyNilpotent.exists_pow_mul`, which neither asks for a Tate ring nor chooses the
multiplier. -/
theorem IsTateRing.exists_isTopologicallyNilpotent_pow_mul {A : Type*} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] (s : A) :
    ∃ (ϖ : A) (i : ℕ), IsPseudoUniformizer ϖ ∧ IsTopologicallyNilpotent (ϖ ^ i * s) := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨-, hnil⟩ := isPseudoUniformizer_iff.mp hϖ
  obtain ⟨i, hi⟩ := hnil.exists_pow_mul s
  exact ⟨ϖ, i, hϖ, hi⟩

/-- **An open quotient of a Huber ring is a Huber ring**: if `f : A →+* B` is an open quotient map
and `A` is Huber, then so is `B`. -/
theorem IsHuberRing.of_isOpenQuotientMap {A B : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    {f : A →+* B} (hf : IsOpenQuotientMap f) : IsHuberRing B :=
  ⟨IsHuberRing.nonempty_pairOfDefinition.elim fun P ↦ ⟨P.map f hf⟩⟩

/-- Quotients of Huber rings, with the quotient topology, are Huber rings. -/
instance IsHuberRing.quotient {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] (J : Ideal A) : IsHuberRing (A ⧸ J) :=
  ⟨IsHuberRing.nonempty_pairOfDefinition.elim fun P ↦ ⟨P.quotient J⟩⟩

/-- Quotients of Tate rings, with the quotient topology, are Tate rings: the image of a
pseudouniformiser is a pseudouniformiser. -/
instance IsTateRing.quotient {A : Type*} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] (J : Ideal A) : IsTateRing (A ⧸ J) :=
  IsTateRing.of_continuous (φ := Ideal.Quotient.mk J) continuous_quot_mk

section Discrete

variable (A : Type*) [CommRing A] [TopologicalSpace A] [DiscreteTopology A]

/-- The pair of definition of a discrete ring: the whole ring, with the zero ideal. -/
def PairOfDefinition.discrete : PairOfDefinition A where
  ringOfDefinition := ⊤
  isOpen_ringOfDefinition := by simp
  idealOfDefinition := ⊥
  fg_idealOfDefinition := Submodule.fg_bot
  isAdic_idealOfDefinition := is_bot_adic_iff.mpr inferInstance

@[simp]
theorem PairOfDefinition.discrete_ringOfDefinition :
    (PairOfDefinition.discrete A).ringOfDefinition = ⊤ := (rfl)

@[simp]
theorem PairOfDefinition.discrete_idealOfDefinition :
    (PairOfDefinition.discrete A).idealOfDefinition = ⊥ := (rfl)

variable {A} in
/-- **The ideal of definition of a discrete ring is nilpotent.** The singleton `{0}` is a
neighbourhood of zero, so it contains the image of some power `Iⁿ` of the ideal of definition, and
the inclusion `A₀ → A` is injective. -/
theorem PairOfDefinition.exists_pow_idealOfDefinition_eq_bot (P : PairOfDefinition A) :
    ∃ n : ℕ, P.idealOfDefinition ^ n = ⊥ := by
  obtain ⟨n, -, hn⟩ := P.hasBasis_nhds_zero.mem_iff.mp
    ((isOpen_discrete ({0} : Set A)).mem_nhds rfl)
  refine ⟨n, (Submodule.eq_bot_iff _).mpr fun x hx ↦ Subtype.ext ?_⟩
  simpa using hn ((P.mem_idealImage n).mpr ⟨x, hx, rfl⟩)

/-- A discrete ring is Huber, with `(A, 0)` as a pair of definition. This is the simplest example,
and the witness that `IsHuberRing` is not vacuous. -/
instance (priority := 100) IsHuberRing.of_discreteTopology [IsTopologicalRing A] :
    IsHuberRing A :=
  ⟨⟨PairOfDefinition.discrete A⟩⟩

end Discrete

section HuberRing

variable (A : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]

/-- Every Huber ring is nonarchimedean. This is what makes `A°` a subring. -/
instance (priority := 100) IsHuberRing.toNonarchimedeanRing : NonarchimedeanRing A :=
  IsHuberRing.nonempty_pairOfDefinition.elim fun P ↦ P.toNonarchimedeanRing

/-- **The neighbourhoods of zero in a Huber ring are countably generated.** The images of the
powers of an ideal of definition are a basis of `𝓝 0` indexed by `ℕ`
(`TauCeti.Huber.PairOfDefinition.hasBasis_nhds_zero`), and a basis indexed by a countable type
generates a countably generated filter.

This is one of the two hypotheses Henkel's open mapping theorem asks of a topological group, the
other being `TauCeti.Huber.IsHuberRing.toNonarchimedeanRing` above: nonarchimedean makes the open
subgroups a basis at zero, and countable generation extracts an antitone *sequence* from that
basis (`NonarchimedeanAddGroup.exists_antitone_basis_openAddSubgroup`). Being an instance is the
point — it is what lets a Huber ring be handed to that theorem without the caller discharging
anything. -/
instance IsHuberRing.isCountablyGenerated_nhds_zero : (𝓝 (0 : A)).IsCountablyGenerated :=
  IsHuberRing.nonempty_pairOfDefinition.elim fun P ↦ P.hasBasis_nhds_zero.isCountablyGenerated

/-- Wedhorn Corollary 6.4: the power-bounded subring of a Huber ring is open. -/
theorem isOpen_powerBoundedSubring : IsOpen (powerBoundedSubring A : Set A) := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  exact AddSubgroup.isOpen_mono (H₁ := P.ringOfDefinition.toAddSubgroup)
    (H₂ := (powerBoundedSubring A).toAddSubgroup) (fun x hx ↦ P.le_powerBoundedSubring hx)
    P.isOpen_ringOfDefinition

end HuberRing

section Tate

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

namespace IsPseudoUniformizer

variable {a : A} (ha : IsPseudoUniformizer a)
include ha

omit [IsTopologicalRing A] in
/-- Wedhorn: sufficiently high powers of a pseudouniformiser lie in a given ring of definition. -/
theorem eventually_pow_mem_ringOfDefinition (P : PairOfDefinition A) :
    ∀ᶠ n in atTop, a ^ n ∈ P.ringOfDefinition :=
  ha.isTopologicallyNilpotent.eventually_mem
    (P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem)

omit [IsTopologicalRing A] in
/-- The scaled copy `ϖⁿ A₀` of a ring of definition is a neighbourhood of zero.

Only continuity of multiplication by a constant is needed: multiplication by the unit `ϖⁿ` is a
homeomorphism, so it carries the neighbourhood `A₀` of zero to a neighbourhood of zero. -/
theorem smul_ringOfDefinition_mem_nhds_zero [ContinuousConstSMul A A] (P : PairOfDefinition A)
    (n : ℕ) :
    (a ^ n) • (P.ringOfDefinition : Set A) ∈ 𝓝 (0 : A) := by
  have h := (ha.isUnit.pow n).smul_mem_nhds_smul_iff
    (s := (P.ringOfDefinition : Set A)) (a := (0 : A))
  rw [smul_zero] at h
  exact h.mpr (P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem)

/-- Wedhorn: in a Tate ring the sets `ϖⁿ A₀` are a neighbourhood basis of zero, for any
pseudouniformiser `ϖ` and any ring of definition `A₀`.

Cofinality is the boundedness of `A₀` (`PairOfDefinition.isBounded_ringOfDefinition`) together
with `ϖⁿ → 0`; that each `ϖⁿ A₀` is itself a neighbourhood is
`smul_ringOfDefinition_mem_nhds_zero`. -/
theorem hasBasis_nhds_zero (P : PairOfDefinition A) :
    (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (a ^ n) • (P.ringOfDefinition : Set A) := by
  refine Filter.hasBasis_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ :=
      P.isBounded_ringOfDefinition.exists_pow_mul_subset ha.isTopologicallyNilpotent hU
    exact ⟨n, trivial, by
      simpa only [Set.singleton_mul, ← Set.image_smul, smul_eq_mul] using hn⟩
  · rintro ⟨n, -, hn⟩
    exact Filter.mem_of_superset (ha.smul_ringOfDefinition_mem_nhds_zero P n) hn

end IsPseudoUniformizer

/-- In a Tate ring one may choose a pseudouniformiser `ϖ` and a ring of definition `A₀` whose
scaled copies `ϖⁿ A₀` are a neighbourhood basis of zero. -/
theorem IsTateRing.exists_hasBasis_nhds_zero (A : Type*) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] : ∃ (a : A) (P : PairOfDefinition A),
      IsPseudoUniformizer a ∧
        (𝓝 (0 : A)).HasBasis (fun _ : ℕ ↦ True) fun n ↦ (a ^ n) • (P.ringOfDefinition : Set A) := by
  obtain ⟨a, ha⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  exact ⟨a, P, ha, ha.hasBasis_nhds_zero P⟩

/-- Every ring of definition of a Tate ring contains a pseudouniformiser of the ambient ring: a
high enough power of any pseudouniformiser lies in it. -/
theorem PairOfDefinition.exists_isPseudoUniformizer [IsTateRing A] (P : PairOfDefinition A) :
    ∃ ϖ : P.ringOfDefinition, IsPseudoUniformizer (ϖ : A) := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hϖ.eventually_pow_mem_ringOfDefinition P)
  exact ⟨⟨ϖ ^ (N + 1), hN _ N.le_succ⟩, isPseudoUniformizer_iff.mpr
    ⟨hϖ.isUnit.pow _, hϖ.isTopologicallyNilpotent.pow N.succ_ne_zero⟩⟩

/-- In a Tate ring, finitely many elements are moved into `A°` by a common unit `c ∈ A°`, which
may be taken to be a power of a pseudouniformiser. -/
theorem IsTateRing.exists_isUnit_mul_mem_powerBoundedSubring [IsTateRing A] {s : Set A}
    (hs : s.Finite) : ∃ c : powerBoundedSubring A,
      IsUnit (c : A) ∧ ∀ b ∈ s, (c : A) * b ∈ powerBoundedSubring A := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hev : ∀ b ∈ s, ∀ᶠ k in atTop, ϖ ^ k * b ∈ powerBoundedSubring A := fun b _ ↦ by
    have h := hϖ.isTopologicallyNilpotent.mul_const b
    rw [zero_mul] at h
    exact h.eventually_mem ((isOpen_powerBoundedSubring A).mem_nhds (zero_mem _))
  obtain ⟨k, hk⟩ := ((Filter.eventually_all_finite hs).mpr hev).exists
  exact ⟨⟨ϖ ^ k, pow_mem (mem_powerBoundedSubring.mpr
    (IsPowerBounded.of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent)) k⟩,
    hϖ.isUnit.pow k, hk⟩

namespace PairOfDefinition

variable (A₀ : Subring A) (hA₀ : IsOpen (A₀ : Set A)) (hb : IsBounded (A₀ : Set A)) {ϖ : A}
  (hϖ : IsPseudoUniformizer ϖ) (hϖA₀ : ϖ ∈ A₀)

include hA₀ hb hϖ in
/-- The topology of an open bounded subring `A₀` containing a pseudouniformiser `ϖ` is the
`ϖ A₀`-adic one. Each `ϖⁿ A₀` is open, being the image of the open `A₀` under multiplication by the
unit `ϖⁿ`; they are cofinal because `A₀` is bounded and `ϖⁿ → 0`. -/
theorem _root_.Subring.isAdic_span_singleton_of_isOpen_of_isBounded :
    IsAdic (Ideal.span {(⟨ϖ, hϖA₀⟩ : A₀)}) := by
  rw [isAdic_iff]
  refine ⟨fun n ↦ ?_, fun s hs ↦ ?_⟩
  · rw [SubsemiringClass.coe_span_singleton_pow A₀ hϖA₀]
    exact (hA₀.smul (hϖ.isUnit.pow n).unit).preimage continuous_subtypeVal
  · rw [IsInducing.subtypeVal.nhds_eq_comap, ZeroMemClass.coe_zero, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨n, hn⟩ := hb.exists_pow_mul_subset hϖ.isTopologicallyNilpotent ht
    refine ⟨n, ?_⟩
    rw [SubsemiringClass.coe_span_singleton_pow A₀ hϖA₀]
    refine fun x hx ↦ hts (hn ?_)
    rw [Set.singleton_mul]
    exact hx

/-- **The pair of definition `(A₀, ϖ A₀)`** of a topological ring with an open bounded subring
`A₀` containing a pseudouniformiser `ϖ`: the topology of `A₀` is the `ϖ`-adic one. -/
noncomputable def ofIsPseudoUniformizer : PairOfDefinition A where
  ringOfDefinition := A₀
  isOpen_ringOfDefinition := hA₀
  idealOfDefinition := Ideal.span {(⟨ϖ, hϖA₀⟩ : A₀)}
  fg_idealOfDefinition := Submodule.fg_span_singleton _
  isAdic_idealOfDefinition := A₀.isAdic_span_singleton_of_isOpen_of_isBounded hA₀ hb hϖ hϖA₀

/-- The ring of definition of `ofIsPseudoUniformizer` is the given subring. -/
@[simp]
theorem ofIsPseudoUniformizer_ringOfDefinition :
    (ofIsPseudoUniformizer A₀ hA₀ hb hϖ hϖA₀).ringOfDefinition = A₀ := (rfl)

/-- **The ideal of definition of `ofIsPseudoUniformizer` is `ϖ A₀`**, in membership form: an element
belongs exactly when it is `ϖ` times an element of `A₀`.

As for the other explicit pairs of definition, the membership form is used because the type of
`idealOfDefinition` depends on the pair's `ringOfDefinition`. -/
@[simp]
theorem mem_ofIsPseudoUniformizer_idealOfDefinition
    {x : (ofIsPseudoUniformizer A₀ hA₀ hb hϖ hϖA₀).ringOfDefinition} :
    x ∈ (ofIsPseudoUniformizer A₀ hA₀ hb hϖ hϖA₀).idealOfDefinition ↔
      ∃ y ∈ A₀, ϖ * y = x := by
  -- the ideal of definition is `Ideal.span {ϖ}` by construction, and `x` is an element of `A₀`
  exact SubsemiringClass.mem_span_singleton_iff A₀ hϖA₀

end PairOfDefinition

/-- An open bounded subring of a complete Hausdorff topological ring is complete and separated
for the ideal generated by any pseudouniformiser it contains. No nonarchimedean or uniform-ring
hypothesis is needed. -/
theorem _root_.Subring.isAdicComplete_span_singleton {A : Type*} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A] [T0Space A]
    (S : Subring A) (hS : IsOpen (S : Set A)) (hb : IsBounded (S : Set A))
    (a : S) (ha : IsPseudoUniformizer (a : A)) :
    IsAdicComplete (Ideal.span {a}) S := by
  have : IsUniformAddGroup S := S.toAddSubgroup.isUniformAddGroup
  have hclosed : IsClosed (S : Set A) := S.toAddSubgroup.isClosed_of_isOpen hS
  have : CompleteSpace S := hclosed.completeSpace_coe
  exact (S.isAdic_span_singleton_of_isOpen_of_isBounded hS hb ha
    a.property).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

/-- The ring of definition is complete for the ideal generated by any pseudouniformizer it
contains, not just for the ideal originally specified by its pair of definition. -/
theorem PairOfDefinition.isAdicComplete_span_singleton {A : Type*} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A] [T0Space A]
    (P : PairOfDefinition A) (ϖ : P.ringOfDefinition) (hϖ : IsPseudoUniformizer (ϖ : A)) :
    IsAdicComplete (Ideal.span {ϖ}) P.ringOfDefinition :=
  P.ringOfDefinition.isAdicComplete_span_singleton P.isOpen_ringOfDefinition
    P.isBounded_ringOfDefinition ϖ hϖ

/-- **A topological ring with an open bounded subring and a pseudouniformiser is a Tate ring.** The
pseudouniformiser need not lie in the subring: a high enough power of it does, and that power is
again a pseudouniformiser, so `PairOfDefinition.ofIsPseudoUniformizer` applies to it. -/
theorem IsTateRing.of_isOpen_isBounded (A₀ : Subring A) (hA₀ : IsOpen (A₀ : Set A))
    (hb : IsBounded (A₀ : Set A)) {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) : IsTateRing A := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hϖ.isTopologicallyNilpotent.eventually_mem (hA₀.mem_nhds A₀.zero_mem))
  have hϖN : IsPseudoUniformizer (ϖ ^ (N + 1)) := by
    refine ⟨hϖ.isUnit.pow _, ?_⟩
    have h := hϖ.isTopologicallyNilpotent.comp
      (tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m N.succ_pos) tendsto_id)
    simpa only [IsTopologicallyNilpotent, Function.comp_def, id, pow_mul] using h
  exact
    { nonempty_pairOfDefinition :=
        ⟨PairOfDefinition.ofIsPseudoUniformizer A₀ hA₀ hb hϖN (hN _ N.le_succ)⟩
      exists_isPseudoUniformizer := ⟨ϖ, hϖ⟩ }

/-- **A topological ring is a Tate ring exactly when it has an open bounded subring and a
pseudouniformiser.** One direction is `IsTateRing.of_isOpen_isBounded`; conversely, a ring of
definition is open and bounded. -/
theorem isTateRing_iff_exists_isOpen_isBounded :
    IsTateRing A ↔ (∃ A₀ : Subring A, IsOpen (A₀ : Set A) ∧ IsBounded (A₀ : Set A)) ∧
      ∃ ϖ : A, IsPseudoUniformizer ϖ := by
  refine ⟨fun _ ↦ ⟨?_, IsTateRing.exists_isPseudoUniformizer⟩, ?_⟩
  · obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
    exact ⟨P.ringOfDefinition, P.isOpen_ringOfDefinition, P.isBounded_ringOfDefinition⟩
  · rintro ⟨⟨A₀, hA₀, hb⟩, ϖ, hϖ⟩
    exact IsTateRing.of_isOpen_isBounded A₀ hA₀ hb hϖ

end Tate

end TauCeti.Huber
