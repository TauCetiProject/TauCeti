/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.OpenSubgroupBasis
public import TauCeti.Algebra.Algebra.NatCast
public import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
public import TauCeti.Topology.Algebra.Group.Profinite.Order
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import Mathlib.Topology.Separation.Connected
import TauCeti.Data.Nat.Cast.Prime
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup

/-!
# Profinite groups of invertible pro-order

Let `A` be a semiring and `U` a topological group. We say that `U` has **invertible pro-order** in
`A` (`TauCeti.HasUnitProOrder A U`) when for every open normal subgroup `N` of `U` the quotient
cardinality `Nat.card (U ⧸ N)` casts to a unit of `A`. On a compact group with separately
continuous multiplication these quotients are finite; passing to the open normal core shows that the
condition is equivalent to invertibility in `A` of the index of every open subgroup of `U`, and
factoring those positive quotient orders into primes shows that it is equivalent to invertibility in
`A` of every prime in the support of `TauCeti.profiniteOrder U`.

Invertible pro-order is preserved along ring homomorphisms `A →+* B` and continuous surjective group
homomorphisms. It passes from a compact group with separately continuous multiplication to every
open subgroup, and from a profinite group to every subgroup (closedness of the subgroup is not
needed, since every open normal subgroup of the subgroup still contains the pullback of an ambient
open normal subgroup). By Cauchy's theorem, every compact pro-`p` group (`TauCeti.IsProP p U`) has
invertible pro-order in `A` whenever `(p : A)` is a unit; when `p` is prime and `U` is a nontrivial
profinite pro-`p` group, the converse holds as well.

For an ambient topological group `G`, `TauCeti.HasCofinalUnitProOrder A G` asserts that every
neighbourhood of `1 : G` contains a compact open subgroup `K` with `HasUnitProOrder A K`, or
equivalently that the compact open subgroups of `G` with invertible pro-order in `A` form a
neighbourhood basis of `1`; such a topological group is then nonarchimedean and locally compact.
Every discrete group satisfies this condition via the trivial subgroup.
In a nonarchimedean group (and hence in every locally profinite group), it is equivalent to those
compact open subgroups forming a coinitial family inside `OpenSubgroup G`. Finally, if `G` is a
non-discrete totally disconnected topological group admitting a compact open pro-`p` subgroup (for
`p` prime), then `HasCofinalUnitProOrder A G` holds if and only if `(p : A)` is a unit.

## Main definitions

* `TauCeti.HasUnitProOrder A U`: every quotient `U ⧸ N` by an open normal subgroup has `Nat.card`
  invertible in `A`.
* `TauCeti.HasCofinalUnitProOrder A G`: every neighbourhood of `1 : G` contains a compact open
  subgroup `K` with `HasUnitProOrder A K`.

## Main results

* `TauCeti.hasUnitProOrder_iff_forall_openSubgroup_isUnit_index`: for a compact group with
  separately continuous multiplication, `HasUnitProOrder A U` is equivalent to every open subgroup
  having index invertible in `A`.
* `TauCeti.hasUnitProOrder_iff_forall_profiniteOrder_ne_zero`,
  `TauCeti.hasUnitProOrder_iff_forall_dvd_profiniteOrder`: equivalence with every prime dividing
  `TauCeti.profiniteOrder U` casting to a unit of `A`.
* `TauCeti.HasUnitProOrder.sup`: the join of two subgroups of invertible pro-order, one of which
  normalizes the other, has invertible pro-order.
* `TauCeti.hasUnitProOrder_of_algebra`, `IsCompact.hasUnitProOrder_of_algebra`: compact groups and
  compact subgroups have invertible pro-order in characteristic zero.
* `TauCeti.HasUnitProOrder.of_isOpen`, `TauCeti.HasUnitProOrder.openSubgroup`,
  `OpenSubgroup.hasUnitProOrder_and_isUnit_index_iff`: open-subgroup inheritance and the index
  multiplicativity equivalence on compact groups.
* `TauCeti.HasUnitProOrder.subgroup`: inheritance from a profinite group to an arbitrary subgroup
  (in particular to every closed subgroup), a case of
  `TauCeti.HasUnitProOrder.subgroup_of_forall_mem_nhds_one`.
* `TauCeti.HasUnitProOrder.of_isEmbedding`: inheritance along an embedding into a compact
  nonarchimedean group, for instance a profinite one.
* `TauCeti.HasUnitProOrder.comap`, `TauCeti.HasUnitProOrder.comap_subtype`: the preimage of a
  compact open subgroup under an embedding, if that subgroup is nonarchimedean, and its trace on a
  subgroup.
* `TauCeti.HasCofinalUnitProOrder.comap`: inheritance of `HasCofinalUnitProOrder` along a closed
  embedding.
* `TauCeti.IsProP.hasUnitProOrder`, `TauCeti.IsProP.hasUnitProOrder_iff`: invertible pro-order for
  compact pro-`p` groups when `IsUnit (p : A)`, and the exact criterion for nontrivial profinite
  pro-`p` groups.
* `TauCeti.HasUnitProOrder.map`, `TauCeti.HasCofinalUnitProOrder.map`: base change along ring
  homomorphisms `A →+* B`.
* `TauCeti.hasUnitProOrder_prod_iff`, `TauCeti.hasCofinalUnitProOrder_prod_iff`: finite products
  have (cofinal) invertible pro-order in `A` if and only if both factors do.
* `TauCeti.hasCofinalUnitProOrder_iff_hasBasis_nhds_one`,
  `TauCeti.hasCofinalUnitProOrder_iff_forall_openSubgroup_exists_le`: neighbourhood-basis and
  coinitiality characterizations of `HasCofinalUnitProOrder`.
* `TauCeti.HasCofinalUnitProOrder.exists_openNormalSubgroup`: if `G` has cofinal invertible
  pro-order in `A`, then every compact subgroup has an open normal subgroup of invertible pro-order.
* `TauCeti.HasCofinalUnitProOrder.isTopologicalGroup`: a group with separately continuous
  multiplication and cofinal unit pro-order is a topological group.
* `TauCeti.HasCofinalUnitProOrder.nonarchimedeanGroup`,
  `TauCeti.HasCofinalUnitProOrder.locallyCompactSpace`: a topological group with cofinal unit
  pro-order is nonarchimedean and locally compact.
* `TauCeti.hasCofinalUnitProOrder_of_discreteTopology`: discrete groups have cofinal unit pro-order
  over every semiring.
* `TauCeti.hasCofinalUnitProOrder_iff_isUnit_of_isProP`: for a non-discrete totally disconnected
  topological group with a compact open pro-`p` subgroup (`p` prime), `HasCofinalUnitProOrder A G`
  holds if and only if `IsUnit (p : A)`.

## References

* J. Bernstein, *Second adjointness for representations of reductive p-adic groups*, Section 1.3.
* L. Ribes and P. Zalesskii, *Profinite Groups*, Sections 2.2 and 2.3.
-/

public section

open Filter
open scoped Topology

namespace TauCeti

universe u v w

/-! ### Groups of invertible pro-order -/

/-- A topological group `U` has **invertible pro-order** in a semiring `A` when the `Nat.card` of
every quotient by an open normal subgroup casts to a unit in `A`. For a compact group with
separately continuous multiplication, these quotients are finite and represent all continuous finite
quotients of `U`. -/
def HasUnitProOrder (A : Type u) [Semiring A] (U : Type v) [Group U] [TopologicalSpace U] : Prop :=
  ∀ N : OpenNormalSubgroup U, IsUnit (Nat.card (U ⧸ N.toSubgroup) : A)

section Basic

variable {A : Type u} [Semiring A] {U : Type v} [Group U] [TopologicalSpace U]

/-- Defining characterization of `TauCeti.HasUnitProOrder`. -/
theorem hasUnitProOrder_iff :
    HasUnitProOrder A U ↔ ∀ N : OpenNormalSubgroup U, IsUnit (Nat.card (U ⧸ N.toSubgroup) : A) :=
  (Iff.rfl)

/-- For a group of invertible pro-order in `A`, every quotient by an open normal subgroup has order
invertible in `A`. -/
theorem HasUnitProOrder.isUnit_card_quotient (hU : HasUnitProOrder A U)
    (N : OpenNormalSubgroup U) : IsUnit (Nat.card (U ⧸ N.toSubgroup) : A) :=
  hU N

/-- For a group of invertible pro-order in `A`, every open normal subgroup has index invertible in
`A`. -/
theorem HasUnitProOrder.isUnit_index_openNormalSubgroup (hU : HasUnitProOrder A U)
    (N : OpenNormalSubgroup U) : IsUnit (N.toSubgroup.index : A) := by
  rw [Subgroup.index_eq_card]
  exact hU N

/-- Over a subsingleton semiring every group has invertible pro-order. -/
@[simp]
theorem hasUnitProOrder_of_subsingleton_left [Subsingleton A] : HasUnitProOrder A U :=
  fun _ ↦ isUnit_of_subsingleton _

/-- A trivial group has invertible pro-order in every semiring. -/
@[simp]
theorem hasUnitProOrder_of_subsingleton [Subsingleton U] : HasUnitProOrder A U := by
  intro N
  have : Subsingleton (U ⧸ N.toSubgroup) := QuotientGroup.mk_surjective.subsingleton
  rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩, Nat.cast_one]
  exact isUnit_one

/-- A preconnected group with separately continuous multiplication has invertible pro-order in every
semiring, because its only open normal subgroup is `⊤`. -/
theorem hasUnitProOrder_of_preconnectedSpace [SeparatelyContinuousMul U] [PreconnectedSpace U] :
    HasUnitProOrder A U := by
  intro N
  have htop : N.toSubgroup = ⊤ :=
    Subgroup.coe_eq_univ.mp (N.toOpenSubgroup.isClopen.eq_univ ⟨1, N.one_mem⟩)
  have : Subsingleton (U ⧸ N.toSubgroup) := QuotientGroup.subsingleton_iff.mpr htop
  rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩, Nat.cast_one]
  exact isUnit_one

/-- Every compact group with separately continuous multiplication has invertible pro-order in any
algebra over a characteristic-zero semifield `K`, for instance in every `ℚ`-algebra. -/
theorem hasUnitProOrder_of_algebra (K : Type*) [Semifield K] [CharZero K] [Algebra K A]
    [SeparatelyContinuousMul U] [CompactSpace U] : HasUnitProOrder A U :=
  fun _ ↦ isUnit_natCast_of_ne_zero K Nat.card_pos.ne'

/-- Every compact subgroup of a group with separately continuous multiplication has invertible
pro-order in any algebra over a characteristic-zero semifield `K`. The subgroup may be bundled, for
instance as an `OpenSubgroup`. -/
theorem _root_.IsCompact.hasUnitProOrder_of_algebra [SeparatelyContinuousMul U] {S : Type*}
    [SetLike S U] [SubgroupClass S U] {V : S} (hV : IsCompact (V : Set U)) (K : Type*)
    [Semifield K] [CharZero K] [Algebra K A] : HasUnitProOrder A V :=
  have := isCompact_iff_compactSpace.1 hV
  have : SeparatelyContinuousMul V :=
    Topology.IsInducing.separatelyContinuousMul (SubgroupClass.subtype V) .subtypeVal
  TauCeti.hasUnitProOrder_of_algebra K

/-- Invertible pro-order is preserved along semiring homomorphisms. -/
theorem HasUnitProOrder.map {B : Type w} [Semiring B] (hU : HasUnitProOrder A U) (f : A →+* B) :
    HasUnitProOrder B U :=
  fun N ↦ map_natCast f (Nat.card (U ⧸ N.toSubgroup)) ▸ (hU N).map f

/-- Invertible pro-order is invariant under ring isomorphism of the coefficient semiring. -/
theorem hasUnitProOrder_congr_ring {B : Type w} [Semiring B] (e : A ≃+* B) :
    HasUnitProOrder A U ↔ HasUnitProOrder B U :=
  ⟨fun h ↦ h.map e.toRingHom, fun h ↦ h.map e.symm.toRingHom⟩

/-- A continuous surjective homomorphism carries invertible pro-order to its target. -/
theorem HasUnitProOrder.of_surjective {V : Type w} [Group V] [TopologicalSpace V]
    (hU : HasUnitProOrder A U) (f : U →* V) (hf : Continuous f) (hsurj : Function.Surjective f) :
    HasUnitProOrder A V := by
  intro M
  let N := OpenNormalSubgroup.comap M f hf
  let q : U →* V ⧸ M.toSubgroup := (QuotientGroup.mk' M.toSubgroup).comp f
  have hqsurj : Function.Surjective q := (QuotientGroup.mk'_surjective M.toSubgroup).comp hsurj
  have hker : q.ker = N.toSubgroup := by
    ext x
    simp [q, N]
  have hcard : Nat.card (V ⧸ M.toSubgroup) = Nat.card (U ⧸ N.toSubgroup) := by
    simpa only [hker] using
      (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hqsurj).toEquiv).symm
  rw [hcard]
  exact hU N

/-- Every quotient of a group of invertible pro-order by a normal subgroup again has invertible
pro-order. -/
theorem HasUnitProOrder.quotient (hU : HasUnitProOrder A U) (N : Subgroup U) [N.Normal] :
    HasUnitProOrder A (U ⧸ N) :=
  hU.of_surjective (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective N)

/-- The image of a subgroup of invertible pro-order under a continuous homomorphism has invertible
pro-order. -/
theorem HasUnitProOrder.map_subgroup {V : Type w} [Group V] [TopologicalSpace V] {K : Subgroup U}
    (hK : HasUnitProOrder A K) {φ : U →* V} (hφ : Continuous φ) : HasUnitProOrder A (K.map φ) :=
  hK.of_surjective (φ.subgroupMap K) ((hφ.comp continuous_subtypeVal).subtype_mk _)
    (φ.subgroupMap_surjective K)

/-- Invertible pro-order is preserved along topological group isomorphisms. -/
theorem HasUnitProOrder.of_equiv {V : Type w} [Group V] [TopologicalSpace V]
    (hU : HasUnitProOrder A U) (e : U ≃ₜ* V) : HasUnitProOrder A V :=
  hU.of_surjective e.toMulEquiv.toMonoidHom e.continuous e.surjective

/-- Invertible pro-order is invariant under topological group isomorphism. -/
theorem hasUnitProOrder_congr {V : Type w} [Group V] [TopologicalSpace V] (e : U ≃ₜ* V) :
    HasUnitProOrder A U ↔ HasUnitProOrder A V :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- For subgroups `H ≤ K` of a topological group, `H` has invertible pro-order exactly when
`H.subgroupOf K` does. -/
theorem _root_.Subgroup.hasUnitProOrder_subgroupOf_iff {H K : Subgroup U} (hHK : H ≤ K) :
    HasUnitProOrder A (H.subgroupOf K) ↔ HasUnitProOrder A H :=
  hasUnitProOrder_congr
    { toMulEquiv := Subgroup.subgroupOfEquivOfLe hHK
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }

/-- The top subgroup of `U` has invertible pro-order if and only if `U` does. -/
@[simp]
theorem hasUnitProOrder_top_iff : HasUnitProOrder A (⊤ : Subgroup U) ↔ HasUnitProOrder A U :=
  hasUnitProOrder_congr Subgroup.topContinuousMulEquiv

/-- On a discrete group `U` (finite or infinite), `HasUnitProOrder A U` holds if and only if
`Nat.card U` casts to a unit in `A`. When `U` is infinite, `Nat.card U = 0`, and both sides hold
only for the zero semiring. -/
theorem hasUnitProOrder_iff_isUnit_card [DiscreteTopology U] :
    HasUnitProOrder A U ↔ IsUnit (Nat.card U : A) := by
  refine ⟨fun h ↦ ?_, fun hu N ↦ ?_⟩
  · have hcard : Nat.card (U ⧸ (⊥ : OpenNormalSubgroup U).toSubgroup) = Nat.card U :=
      Nat.card_congr QuotientGroup.quotientBot.toEquiv
    exact hcard ▸ h ⊥
  · rw [← Subgroup.index_eq_card]
    exact hu.natCast_of_dvd ⟨Nat.card N.toSubgroup, by
      rw [mul_comm]
      exact N.toSubgroup.card_mul_index.symm⟩

/-- A product of two topological groups with invertible pro-order in `A` again has invertible
pro-order in `A`. -/
theorem HasUnitProOrder.prod {V : Type w} [Group V] [TopologicalSpace V]
    (hU : HasUnitProOrder A U) (hV : HasUnitProOrder A V) : HasUnitProOrder A (U × V) := by
  intro N
  let N₁ : OpenNormalSubgroup U :=
    N.comap (MonoidHom.inl U V) (continuous_id.prodMk continuous_const)
  let N₂ : OpenNormalSubgroup V :=
    N.comap (MonoidHom.inr U V) (continuous_const.prodMk continuous_id)
  have hle : N₁.toSubgroup.prod N₂.toSubgroup ≤ N.toSubgroup := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    simpa only [MonoidHom.inl_apply, MonoidHom.inr_apply, Prod.mk_mul_mk, mul_one, one_mul] using
      N.toSubgroup.mul_mem hu hv
  have hdvd : Nat.card ((U × V) ⧸ N.toSubgroup) ∣
      Nat.card (U ⧸ N₁.toSubgroup) * Nat.card (V ⧸ N₂.toSubgroup) := by
    rw [← Nat.card_prod,
      ← Nat.card_congr (QuotientGroup.prodEquiv N₁.toSubgroup N₂.toSubgroup),
      ← Subgroup.index_eq_card, ← Subgroup.index_eq_card]
    exact Subgroup.index_dvd_of_le hle
  have hmul : IsUnit ((Nat.card (U ⧸ N₁.toSubgroup) * Nat.card (V ⧸ N₂.toSubgroup) : ℕ) : A) := by
    rw [Nat.cast_mul]
    exact (hU N₁).mul (hV N₂)
  exact hmul.natCast_of_dvd hdvd

/-- A product `U × V` of topological groups has invertible pro-order in `A` if and only if both
factors do. -/
@[simp]
theorem hasUnitProOrder_prod_iff {V : Type w} [Group V] [TopologicalSpace V] :
    HasUnitProOrder A (U × V) ↔ HasUnitProOrder A U ∧ HasUnitProOrder A V :=
  ⟨fun h ↦ ⟨h.of_surjective (MonoidHom.fst U V) continuous_fst fun u ↦ ⟨(u, 1), rfl⟩,
    h.of_surjective (MonoidHom.snd U V) continuous_snd fun v ↦ ⟨(1, v), rfl⟩⟩,
    fun ⟨hU, hV⟩ ↦ hU.prod hV⟩

end Basic

/-! ### Open-subgroup index and supernatural-order criteria -/

section Characterizations

variable {A : Type u} [Semiring A] {U : Type v} [Group U] [TopologicalSpace U]

/-- If every open subgroup of `U` has index invertible in `A`, then `U` has invertible pro-order in
`A`. -/
theorem hasUnitProOrder_of_forall_openSubgroup_isUnit_index
    (h : ∀ U' : OpenSubgroup U, IsUnit (U'.toSubgroup.index : A)) : HasUnitProOrder A U :=
  fun N ↦ Subgroup.index_eq_card N.toSubgroup ▸ h N.toOpenSubgroup

/-- Every prime in the support of `TauCeti.profiniteOrder U` casts to a unit in `A` whenever
`HasUnitProOrder A U` holds. -/
theorem HasUnitProOrder.isUnit_of_profiniteOrder_ne_zero (hU : HasUnitProOrder A U)
    {p : Nat.Primes} (hp : profiniteOrder U p ≠ 0) : IsUnit ((p : ℕ) : A) := by
  rw [profiniteOrder_apply] at hp
  have hex : ∃ N : OpenNormalSubgroup U,
      (padicValNat p (Nat.card (U ⧸ N.toSubgroup)) : ℕ∞) ≠ 0 := by
    by_contra! hall
    exact hp (ENat.iSup_eq_zero.mpr hall)
  obtain ⟨N, hN⟩ := hex
  have hdvd : (p : ℕ) ∣ Nat.card (U ⧸ N.toSubgroup) := by
    by_contra hndvd
    rw [Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero] at hN
    exact hN rfl
  exact (hU N).natCast_of_dvd hdvd

/-- In a group with separately continuous multiplication and invertible pro-order, every open
subgroup of finite index has index invertible in `A`, via its open normal core. -/
theorem HasUnitProOrder.isUnit_index_of_finiteIndex [SeparatelyContinuousMul U]
    (hU : HasUnitProOrder A U) {H : Subgroup U} (hH : IsOpen (H : Set U)) [H.FiniteIndex] :
    IsUnit (H.index : A) := by
  have : (OpenSubgroup.mk H hH).toSubgroup.FiniteIndex := ‹_›
  obtain ⟨N, hNH, -⟩ := (OpenSubgroup.mk H hH).exists_openNormalSubgroup_le
  exact (hU.isUnit_index_openNormalSubgroup N).natCast_of_dvd (Subgroup.index_dvd_of_le hNH)

section Compact

variable [SeparatelyContinuousMul U] [CompactSpace U]

/-- In a compact group with separately continuous multiplication and invertible pro-order, every
open subgroup has index invertible in `A`. -/
theorem HasUnitProOrder.isUnit_index (hU : HasUnitProOrder A U) {H : Subgroup U}
    (hH : IsOpen (H : Set U)) : IsUnit (H.index : A) := by
  have : Finite (U ⧸ H) := H.quotient_finite_of_isOpen hH
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact hU.isUnit_index_of_finiteIndex hH

/-- Bundled `OpenSubgroup` form of `TauCeti.HasUnitProOrder.isUnit_index`. -/
theorem HasUnitProOrder.isUnit_index_openSubgroup (hU : HasUnitProOrder A U)
    (U' : OpenSubgroup U) : IsUnit (U'.toSubgroup.index : A) :=
  hU.isUnit_index U'.isOpen

/-- **Open-subgroup index criterion.** A compact group with separately continuous multiplication has
invertible pro-order in `A` if and only if the index of every open subgroup is invertible in `A`. -/
theorem hasUnitProOrder_iff_forall_openSubgroup_isUnit_index :
    HasUnitProOrder A U ↔ ∀ U' : OpenSubgroup U, IsUnit (U'.toSubgroup.index : A) :=
  ⟨fun hU U' ↦ hU.isUnit_index_openSubgroup U',
    hasUnitProOrder_of_forall_openSubgroup_isUnit_index⟩

/-- **Supernatural-order criterion.** A compact group with separately continuous multiplication has
invertible pro-order in `A` if and only if every prime in the support of `TauCeti.profiniteOrder U`
casts to a unit in `A`. -/
theorem hasUnitProOrder_iff_forall_profiniteOrder_ne_zero :
    HasUnitProOrder A U ↔ ∀ p : Nat.Primes, profiniteOrder U p ≠ 0 → IsUnit ((p : ℕ) : A) := by
  refine ⟨fun hU _ hp ↦ hU.isUnit_of_profiniteOrder_ne_zero hp, fun hp N ↦ ?_⟩
  have hn : Nat.card (U ⧸ N.toSubgroup) ≠ 0 := Nat.card_pos.ne'
  refine isUnit_natCast_of_forall_prime_dvd hn fun q hq hqd ↦ ?_
  let P : Nat.Primes := ⟨q, hq⟩
  refine hp P fun hzero ↦ ?_
  have hval : (padicValNat q (Nat.card (U ⧸ N.toSubgroup)) : ℕ∞) ≤ 0 := by
    rw [← hzero, profiniteOrder_apply]
    exact le_iSup
      (fun M : OpenNormalSubgroup U ↦ (padicValNat P (Nat.card (U ⧸ M.toSubgroup)) : ℕ∞)) N
  have hpos : 1 ≤ padicValNat q (Nat.card (U ⧸ N.toSubgroup)) := by
    rw [Nat.padicValNat_def, ← Nat.pow_dvd_iff_le_multiplicity hq.ne_one hn, pow_one]
    exact hqd
  exact absurd (Nat.cast_le.mpr hpos) (not_le_of_gt (lt_of_le_of_lt hval zero_lt_one))

/-- Supernatural-divisibility form of `TauCeti.hasUnitProOrder_iff_forall_profiniteOrder_ne_zero`:
a compact group with separately continuous multiplication has invertible pro-order in `A` if and
only if every prime dividing `TauCeti.profiniteOrder U` casts to a unit in `A`. -/
theorem hasUnitProOrder_iff_forall_dvd_profiniteOrder :
    HasUnitProOrder A U ↔
      ∀ p : Nat.Primes, (p : Supernatural) ∣ profiniteOrder U → IsUnit ((p : ℕ) : A) := by
  simp_rw [Supernatural.coe_prime_dvd_iff]
  exact hasUnitProOrder_iff_forall_profiniteOrder_ne_zero

end Compact

end Characterizations

/-! ### Subgroup inheritance -/

section Subgroups

variable {A : Type u} [Semiring A] {U : Type v} [Group U] [TopologicalSpace U]

/-- If a subgroup `H` of `U` has invertible pro-order in `A` and its index `[U : H]` is invertible
in `A`, then `U` itself has invertible pro-order in `A`. Neither openness of `H` nor compactness of
`U` is needed. -/
theorem HasUnitProOrder.of_subgroup_of_isUnit_index {H : Subgroup U} (hH : HasUnitProOrder A H)
    (hind : IsUnit (H.index : A)) : HasUnitProOrder A U := by
  intro N
  let V : OpenNormalSubgroup H := N.comap H.subtype continuous_subtypeVal
  have hV : V.toSubgroup = N.toSubgroup.comap H.subtype :=
    OpenNormalSubgroup.toSubgroup_comap N H.subtype continuous_subtypeVal
  have hcard_img : IsUnit (Nat.card (H.map (QuotientGroup.mk' N.toSubgroup)) : A) := by
    rw [← Subgroup.index_comap_subtype_eq_card_map, ← hV, Subgroup.index_eq_card]
    exact hH V
  have hind_img : IsUnit ((H.map (QuotientGroup.mk' N.toSubgroup)).index : A) := by
    rw [Subgroup.index_map_mk'_eq_index_sup]
    exact hind.natCast_of_dvd (Subgroup.index_dvd_of_le le_sup_left)
  rw [← (H.map (QuotientGroup.mk' N.toSubgroup)).card_mul_index, Nat.cast_mul]
  exact hcard_img.mul hind_img

/-- If two subgroups `H` and `K` of `U` have invertible pro-order in `A` and `H` normalizes `K`,
then so does the subgroup `H ⊔ K`. Neither subgroup need be open or compact. -/
theorem HasUnitProOrder.sup {H K : Subgroup U} (hH : HasUnitProOrder A H)
    (hK : HasUnitProOrder A K) (hHK : H ≤ Subgroup.normalizer K) :
    HasUnitProOrder A (H ⊔ K : Subgroup U) := by
  intro N
  have hN {L : Subgroup U} (hL : HasUnitProOrder A L) (hle : L ≤ H ⊔ K) :
      IsUnit (N.toSubgroup.relIndex (L.subgroupOf (H ⊔ K)) : A) := by
    have h := ((Subgroup.hasUnitProOrder_subgroupOf_iff hle).2 hL).isUnit_index_openNormalSubgroup
      (N.comap (L.subgroupOf (H ⊔ K)).subtype continuous_subtypeVal)
    rwa [OpenNormalSubgroup.toSubgroup_comap N _ continuous_subtypeVal] at h
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hHK
  -- The index of `N` is the product of those of `N` in `N K` and of `N K` in the whole group.
  have hdvd : (N.toSubgroup ⊔ K.subgroupOf (H ⊔ K)).index ∣
      N.toSubgroup.relIndex (H.subgroupOf (H ⊔ K)) := by
    have htop : H.subgroupOf (H ⊔ K) ⊔ (N.toSubgroup ⊔ K.subgroupOf (H ⊔ K)) = ⊤ := by
      rw [sup_left_comm, (Subgroup.codisjoint_subgroupOf_sup H K).eq_top, sup_top_eq]
    rw [← Subgroup.relIndex_top_right, ← htop, Subgroup.relIndex_sup_right]
    exact Subgroup.relIndex_dvd_of_le_left _ le_sup_left
  rw [← Subgroup.index_eq_card, ← Subgroup.relIndex_mul_index
    (le_sup_left : N.toSubgroup ≤ N.toSubgroup ⊔ K.subgroupOf (H ⊔ K)),
    Subgroup.relIndex_sup_left, Nat.cast_mul]
  exact (hN hK le_sup_right).mul ((hN hH le_sup_left).natCast_of_dvd hdvd)

/-- In a compact group with separately continuous multiplication, invertible pro-order passes to
every open subgroup, through the open normal core in the ambient group. -/
theorem HasUnitProOrder.of_isOpen [SeparatelyContinuousMul U] [CompactSpace U]
    (hU : HasUnitProOrder A U) {H : Subgroup U} (hH : IsOpen (H : Set U)) :
    HasUnitProOrder A H := by
  intro M
  let M' : Subgroup U := M.toSubgroup.map H.subtype
  have hM'open : IsOpen (M' : Set U) := by
    rw [Subgroup.coe_map]
    exact hH.isOpenMap_subtypeVal _ M.toOpenSubgroup.isOpen
  have hM'sub : M'.subgroupOf H = M.toSubgroup := by
    rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]
  have hdvd : Nat.card (H ⧸ M.toSubgroup) ∣ M'.index := by
    rw [← Subgroup.index_eq_card, ← hM'sub]
    exact ⟨H.index, (Subgroup.relIndex_mul_index (Subgroup.map_subtype_le M.toSubgroup)).symm⟩
  exact (hU.isUnit_index hM'open).natCast_of_dvd hdvd

/-- Bundled `OpenSubgroup` form of `TauCeti.HasUnitProOrder.of_isOpen`. -/
theorem HasUnitProOrder.openSubgroup [SeparatelyContinuousMul U] [CompactSpace U]
    (hU : HasUnitProOrder A U) (K : OpenSubgroup U) : HasUnitProOrder A K :=
  hU.of_isOpen K.isOpen

/-- In a compact group with separately continuous multiplication, an ambient group `U` has
invertible pro-order in `A` if and only if an open subgroup `K` has invertible pro-order and
invertible index in `A`. -/
theorem _root_.OpenSubgroup.hasUnitProOrder_and_isUnit_index_iff
    [SeparatelyContinuousMul U] [CompactSpace U] (K : OpenSubgroup U) :
    HasUnitProOrder A K ∧ IsUnit (K.toSubgroup.index : A) ↔ HasUnitProOrder A U :=
  ⟨fun ⟨hK, hind⟩ ↦ hK.of_subgroup_of_isUnit_index hind,
    fun hU ↦ ⟨hU.openSubgroup K, hU.isUnit_index_openSubgroup K⟩⟩

private theorem with_compact_openSubgroup [SeparatelyContinuousMul U]
    {K : OpenSubgroup U} (hKc : IsCompact (K : Set U)) {P : Prop}
    (h : [SeparatelyContinuousMul K] → [CompactSpace K] → P) : P := by
  have : SeparatelyContinuousMul K :=
    Topology.IsInducing.separatelyContinuousMul K.toSubgroup.subtype .subtypeVal
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  exact h

/-- If `K` is a compact open subgroup of `G` with invertible pro-order in `A`, then for every open
subgroup `H` of `G` the relative index `[K : H ∩ K]` is invertible in `A`. -/
theorem HasUnitProOrder.isUnit_relIndex_openSubgroup [SeparatelyContinuousMul U]
    {K : OpenSubgroup U} (hK : HasUnitProOrder A K) (hKc : IsCompact (K : Set U))
    (H : OpenSubgroup U) : IsUnit ((H.toSubgroup.relIndex K.toSubgroup) : A) :=
  with_compact_openSubgroup hKc fun {_ _} ↦
    hK.isUnit_index (H.isOpen.preimage continuous_subtypeVal)

/-- If `P` is a compact subgroup with invertible pro-order in `A`, then every subgroup `S ≤ P`
whose copy `S.subgroupOf P` is open in `P` also has invertible pro-order in `A`. -/
theorem HasUnitProOrder.of_le_of_isOpen_subgroupOf [SeparatelyContinuousMul U]
    {S P : Subgroup U} [CompactSpace P] (hP : HasUnitProOrder A P) (hSP : S ≤ P)
    (hS : IsOpen ((S.subgroupOf P : Subgroup P) : Set P)) : HasUnitProOrder A S :=
  (Subgroup.hasUnitProOrder_subgroupOf_iff hSP).mp (hP.of_isOpen hS)

/-- If `K` is a compact open subgroup of `G` with invertible pro-order in `A`, then every open
subgroup `H ≤ K` also has invertible pro-order in `A`. -/
theorem HasUnitProOrder.mono_openSubgroup [SeparatelyContinuousMul U]
    {H K : OpenSubgroup U} (hK : HasUnitProOrder A K) (hKc : IsCompact (K : Set U))
    (hHK : H ≤ K) : HasUnitProOrder A H :=
  with_compact_openSubgroup hKc fun {_ _} ↦
    hK.of_le_of_isOpen_subgroupOf hHK (H.isOpen.preimage continuous_subtypeVal)

/-- **Subgroups inherit invertible pro-order.** Let `U` be a compact group whose open subgroups form
a neighbourhood basis of `1`. If `U` has invertible pro-order in `A`, then so does every subgroup
`H` in the subspace topology. For profinite `U`, see `TauCeti.HasUnitProOrder.subgroup`. -/
theorem HasUnitProOrder.subgroup_of_forall_mem_nhds_one [SeparatelyContinuousMul U]
    [CompactSpace U] (hU : HasUnitProOrder A U)
    (h : ∀ s ∈ 𝓝 (1 : U), ∃ W : OpenSubgroup U, (W : Set U) ⊆ s) (H : Subgroup U) :
    HasUnitProOrder A H := fun M ↦ by
  obtain ⟨s, hs, hsM⟩ := isOpen_induced_iff.1 M.isOpen
  obtain ⟨W, hWs⟩ := h s (hs.mem_nhds ((Set.ext_iff.1 hsM 1).2 M.one_mem))
  have : W.toSubgroup.FiniteIndex := W.finiteIndex_toSubgroup
  obtain ⟨N, hNW, -⟩ := W.exists_openNormalSubgroup_le
  have hNM : N.toSubgroup.subgroupOf H ≤ M.toSubgroup :=
    fun x hx ↦ (Set.ext_iff.1 hsM x).1 (hWs (hNW hx))
  rw [← Subgroup.index_eq_card]
  exact (hU.isUnit_index_openNormalSubgroup N).natCast_of_dvd
    ((Subgroup.index_dvd_of_le hNM).trans (Subgroup.relIndex_dvd_index_of_normal _ _))

/-- In a profinite group, invertible pro-order passes to every subgroup `H` in the subspace
topology. Closedness of `H` is not needed here (it is needed only when `H` must itself be
compact); in particular, every closed subgroup of a profinite group inherits invertible
pro-order. -/
theorem HasUnitProOrder.subgroup [IsTopologicalGroup U] [CompactSpace U]
    [TotallyDisconnectedSpace U] (hU : HasUnitProOrder A U) (H : Subgroup U) :
    HasUnitProOrder A H :=
  hU.subgroup_of_forall_mem_nhds_one (fun _ hs ↦
    let ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
      (mem_interior_iff_mem_nhds.2 hs)
    ⟨N.toOpenSubgroup, hN.trans interior_subset⟩) H

/-- If a topological group `V` embeds into a compact nonarchimedean group of invertible pro-order,
for instance a profinite one, then `V` has invertible pro-order. -/
theorem HasUnitProOrder.of_isEmbedding {A U V : Type*} [Semiring A] [Group U] [TopologicalSpace U]
    [NonarchimedeanGroup U] [CompactSpace U] [Group V] [TopologicalSpace V]
    (hU : HasUnitProOrder A U) {f : V →* U} (hf : Topology.IsEmbedding f) :
    HasUnitProOrder A V :=
  (hU.subgroup_of_forall_mem_nhds_one NonarchimedeanGroup.is_nonarchimedean f.range).of_equiv
    (ContinuousMonoidHom.equivRangeOfIsEmbedding ⟨f, hf.continuous⟩ hf).symm

/-- The preimage of a compact open subgroup of invertible pro-order under an embedding has
invertible pro-order, if the subgroup is nonarchimedean. This holds in particular if the ambient
group is nonarchimedean. -/
theorem HasUnitProOrder.comap {A G Γ : Type*} [Semiring A] [Group G] [TopologicalSpace G]
    [Group Γ] [TopologicalSpace Γ] {U₀ : OpenSubgroup G} [NonarchimedeanGroup U₀]
    (h : HasUnitProOrder A U₀) (hU₀ : IsCompact (U₀ : Set G))
    {f : Γ →* G} (hf : Topology.IsEmbedding f) :
    HasUnitProOrder A (U₀.comap f hf.continuous) := by
  have : CompactSpace U₀ := isCompact_iff_compactSpace.mp hU₀
  exact h.of_isEmbedding (f := f.subgroupComap U₀.toSubgroup)
    ((hf.comp .subtypeVal).codRestrict _ fun x ↦ x.property)

/-- In a totally disconnected topological group, the trace of a compact open subgroup of invertible
pro-order on any subgroup has invertible pro-order. If the compact open subgroup is known to be
nonarchimedean, then `TauCeti.HasUnitProOrder.comap` applies in any group with a topology. -/
theorem HasUnitProOrder.comap_subtype {A G : Type*} [Semiring A] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [TotallyDisconnectedSpace G] {U₀ : OpenSubgroup G}
    (h : HasUnitProOrder A U₀) (hU₀ : IsCompact (U₀ : Set G)) (H : Subgroup G) :
    HasUnitProOrder A (U₀.comap H.subtype continuous_subtypeVal) := by
  have : CompactSpace U₀ := isCompact_iff_compactSpace.mp hU₀
  have : IsTopologicalGroup U₀ := inferInstanceAs (IsTopologicalGroup (U₀ : Subgroup G))
  exact h.comap hU₀ (f := H.subtype) .subtypeVal

end Subgroups

/-! ### Pro-`p` groups -/

section ProP

variable {p : ℕ} {A : Type u} [Semiring A] {U : Type v} [Group U] [TopologicalSpace U]

/-- **Every compact pro-`p` group with separately continuous multiplication has invertible
pro-order in any semiring `A` where `(p : A)` is a unit.** Primality of `p` is not required: by
Cauchy's theorem, every prime dividing a finite quotient order divides `p`. -/
theorem IsProP.hasUnitProOrder [SeparatelyContinuousMul U] [CompactSpace U]
    (hU : IsProP p U) (hp : IsUnit (p : A)) : HasUnitProOrder A U := by
  intro N
  have : Finite (U ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.toOpenSubgroup.isOpen
  refine isUnit_natCast_of_forall_prime_dvd Nat.card_pos.ne' fun q hq hqd ↦ ?_
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := U ⧸ N.toSubgroup) q hqd
  obtain ⟨m, hm⟩ := isProP_iff.mp hU N x
  have hqp : q ∣ p := hq.dvd_of_dvd_pow (hx ▸ orderOf_dvd_of_pow_eq_one hm)
  exact hp.natCast_of_dvd hqp

/-- A nontrivial profinite pro-`p` group (with `p` prime) has invertible pro-order in `A` if and
only if `(p : A)` is a unit. -/
theorem IsProP.hasUnitProOrder_iff [Fact p.Prime] [IsTopologicalGroup U] [CompactSpace U]
    [TotallyDisconnectedSpace U] [Nontrivial U] (hU : IsProP p U) :
    HasUnitProOrder A U ↔ IsUnit (p : A) := by
  refine ⟨fun hunit ↦ ?_, hU.hasUnitProOrder⟩
  obtain ⟨x, hx⟩ := exists_ne (1 : U)
  have hex : ∃ N : OpenNormalSubgroup U, x ∉ N.toSubgroup := by
    by_contra! hall
    exact hx (Subgroup.eq_one_of_mem_iInf_openNormalSubgroup hall)
  obtain ⟨N, hN⟩ := hex
  have : Nontrivial (U ⧸ N.toSubgroup) :=
    ⟨⟨(x : U ⧸ N.toSubgroup), 1, fun h ↦ hN ((QuotientGroup.eq_one_iff x).mp h)⟩⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (isProP_iff.mp hU N)
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact (Finite.one_lt_card (α := U ⧸ N.toSubgroup)).ne' hk
  exact (hunit N).natCast_of_dvd (hk ▸ dvd_pow_self p hk0)

end ProP

/-! ### Cofinal families of compact open subgroups of invertible pro-order -/

/-- A topological group `G` has **cofinal invertible pro-order** in a semiring `A` when every
neighbourhood of `1 : G` contains a compact open subgroup `K` with `HasUnitProOrder A K`. -/
def HasCofinalUnitProOrder (A : Type u) [Semiring A] (G : Type v) [Group G]
    [TopologicalSpace G] : Prop :=
  ∀ s ∈ 𝓝 (1 : G), ∃ K : OpenSubgroup G,
    IsCompact (K : Set G) ∧ HasUnitProOrder A K ∧ (K : Set G) ⊆ s

section Cofinal

variable {A : Type u} [Semiring A] {G : Type v} [Group G] [TopologicalSpace G]

/-- Defining characterization of `TauCeti.HasCofinalUnitProOrder`. -/
theorem hasCofinalUnitProOrder_iff :
    HasCofinalUnitProOrder A G ↔
      ∀ s ∈ 𝓝 (1 : G), ∃ K : OpenSubgroup G,
        IsCompact (K : Set G) ∧ HasUnitProOrder A K ∧ (K : Set G) ⊆ s :=
  (Iff.rfl)

/-- Every neighbourhood of `1` in a group with `HasCofinalUnitProOrder A G` contains a compact open
subgroup of invertible pro-order in `A`. -/
theorem HasCofinalUnitProOrder.exists_openSubgroup_subset (hG : HasCofinalUnitProOrder A G)
    {s : Set G} (hs : s ∈ 𝓝 (1 : G)) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ HasUnitProOrder A K ∧ (K : Set G) ⊆ s :=
  hG s hs

/-- **Neighbourhood-basis characterization.** `HasCofinalUnitProOrder A G` holds if and only if the
compact open subgroups of `G` with invertible pro-order in `A` form a neighbourhood basis of `1`. -/
theorem hasCofinalUnitProOrder_iff_hasBasis_nhds_one :
    HasCofinalUnitProOrder A G ↔
      (𝓝 (1 : G)).HasBasis
        (fun K : OpenSubgroup G ↦ IsCompact (K : Set G) ∧ HasUnitProOrder A K)
        (fun K ↦ (K : Set G)) := by
  rw [Filter.hasBasis_iff, hasCofinalUnitProOrder_iff]
  refine forall_congr' fun s ↦ ⟨fun h ↦ ⟨fun hs ↦ ?_, ?_⟩, fun h hs ↦ ?_⟩
  · obtain ⟨K, hKc, hKu, hKs⟩ := h hs
    exact ⟨K, ⟨hKc, hKu⟩, hKs⟩
  · rintro ⟨K, -, hKs⟩
    exact Filter.mem_of_superset (K.isOpen.mem_nhds K.one_mem) hKs
  · obtain ⟨K, ⟨hKc, hKu⟩, hKs⟩ := h.mp hs
    exact ⟨K, hKc, hKu, hKs⟩

/-- The compact open subgroups of `G` with invertible pro-order in `A` form a neighbourhood basis
of `1`. -/
theorem HasCofinalUnitProOrder.hasBasis_nhds_one (hG : HasCofinalUnitProOrder A G) :
    (𝓝 (1 : G)).HasBasis
      (fun K : OpenSubgroup G ↦ IsCompact (K : Set G) ∧ HasUnitProOrder A K)
      (fun K ↦ (K : Set G)) :=
  hasCofinalUnitProOrder_iff_hasBasis_nhds_one.mp hG

/-- Every open subgroup of a group with `HasCofinalUnitProOrder A G` contains a compact open
subgroup of invertible pro-order in `A`. -/
theorem HasCofinalUnitProOrder.exists_le (hG : HasCofinalUnitProOrder A G) (U : OpenSubgroup G) :
    ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ HasUnitProOrder A K ∧ K ≤ U :=
  hG (U : Set G) (U.isOpen.mem_nhds U.one_mem)

/-- Under `HasCofinalUnitProOrder A G`, every compact subgroup `K` of `G` has an open normal
subgroup of invertible pro-order in `A`. -/
theorem HasCofinalUnitProOrder.exists_openNormalSubgroup [SeparatelyContinuousMul G]
    (hG : HasCofinalUnitProOrder A G) {K : Subgroup G} (hK : IsCompact (K : Set G)) :
    ∃ N : OpenNormalSubgroup K, HasUnitProOrder A N.toSubgroup := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : SeparatelyContinuousMul K := K.toSubmonoid.separatelyContinuousMul
  obtain ⟨V, hVc, hV, -⟩ := hG.exists_openSubgroup_subset Filter.univ_mem
  have : CompactSpace V := isCompact_iff_compactSpace.1 hVc
  have : SeparatelyContinuousMul V := V.toSubgroup.toSubmonoid.separatelyContinuousMul
  let V' : OpenSubgroup K := ⟨V.toSubgroup.subgroupOf K, V.isOpen.preimage continuous_subtypeVal⟩
  have : V'.toSubgroup.FiniteIndex := V'.finiteIndex_toSubgroup
  obtain ⟨N, hNV, -⟩ := V'.exists_openNormalSubgroup_le
  have hN : N.toSubgroup.map K.subtype ≤ V.toSubgroup := Subgroup.map_le_iff_le_comap.2 hNV
  -- `N` has invertible pro-order as a subgroup of `V`, whose open subgroups are a basis at `1`.
  have h := (Subgroup.hasUnitProOrder_subgroupOf_iff hN).1
    (hV.subgroup_of_forall_mem_nhds_one (fun s hs ↦ by
      obtain ⟨t, ht, hts⟩ := mem_nhds_subtype _ _ _ |>.1 hs
      obtain ⟨W, -, -, hWt⟩ := hG.exists_openSubgroup_subset ht
      exact ⟨⟨W.toSubgroup.subgroupOf V, W.isOpen.preimage continuous_subtypeVal⟩,
        fun x hx ↦ hts (hWt hx)⟩) _)
  rw [← Subgroup.hasUnitProOrder_subgroupOf_iff (Subgroup.map_subtype_le N.toSubgroup)] at h
  rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective K.subtype_injective] at h
  exact ⟨N, h⟩

/-- Under `HasCofinalUnitProOrder A G`, the compact open subgroups of `G` with invertible pro-order
in `A` form a downward-directed family. -/
theorem HasCofinalUnitProOrder.directedOn_ge (hG : HasCofinalUnitProOrder A G) :
    DirectedOn (· ≥ ·) {K : OpenSubgroup G | IsCompact (K : Set G) ∧ HasUnitProOrder A K} := by
  rintro K₁ - K₂ -
  obtain ⟨K, hKc, hKu, hK⟩ := hG.exists_le (K₁ ⊓ K₂)
  exact ⟨K, ⟨hKc, hKu⟩, le_inf_iff.mp hK⟩

/-- A group with separately continuous multiplication and `HasCofinalUnitProOrder A G` is a
topological group. -/
theorem HasCofinalUnitProOrder.isTopologicalGroup [SeparatelyContinuousMul G]
    (hG : HasCofinalUnitProOrder A G) : IsTopologicalGroup G :=
  isTopologicalGroup_of_hasBasis_openSubgroup hG.hasBasis_nhds_one

/-- A topological group with `HasCofinalUnitProOrder A G` is nonarchimedean. -/
theorem HasCofinalUnitProOrder.nonarchimedeanGroup [IsTopologicalGroup G]
    (hG : HasCofinalUnitProOrder A G) : NonarchimedeanGroup G where
  is_nonarchimedean _ hs := (hG.exists_openSubgroup_subset hs).imp fun _ h ↦ h.2.2

/-- A topological group with `HasCofinalUnitProOrder A G` is locally compact: it has a compact
open subgroup, which is a compact neighbourhood of `1`. -/
theorem HasCofinalUnitProOrder.locallyCompactSpace [IsTopologicalGroup G]
    (hG : HasCofinalUnitProOrder A G) : LocallyCompactSpace G := by
  obtain ⟨K, hKc, -, -⟩ := hG.exists_openSubgroup_subset Filter.univ_mem
  exact hKc.locallyCompactSpace_of_mem_nhds_of_group K.mem_nhds_one

/-- In a group with separately continuous multiplication, the compact open subgroups of invertible
pro-order in `A` are closed under binary intersection and hence downward-directed, even without
`HasCofinalUnitProOrder A G`. -/
theorem directedOn_ge_isCompact_hasUnitProOrder [SeparatelyContinuousMul G] :
    DirectedOn (· ≥ ·) {K : OpenSubgroup G | IsCompact (K : Set G) ∧ HasUnitProOrder A K} := by
  rintro K₁ ⟨hK₁c, hK₁u⟩ K₂ -
  exact ⟨K₁ ⊓ K₂, ⟨hK₁c.inter_right K₂.isClosed, hK₁u.mono_openSubgroup hK₁c inf_le_left⟩,
    inf_le_left, inf_le_right⟩

/-- In a nonarchimedean topological group (and hence in every locally profinite group),
`HasCofinalUnitProOrder A G` holds if and only if every open subgroup contains a compact open
subgroup with invertible pro-order in `A`. -/
theorem hasCofinalUnitProOrder_iff_forall_openSubgroup_exists_le [NonarchimedeanGroup G] :
    HasCofinalUnitProOrder A G ↔
      ∀ U : OpenSubgroup G, ∃ K : OpenSubgroup G,
        IsCompact (K : Set G) ∧ HasUnitProOrder A K ∧ K ≤ U := by
  refine ⟨fun hG ↦ hG.exists_le, fun h s hs ↦ ?_⟩
  obtain ⟨U, hUs⟩ := NonarchimedeanGroup.is_nonarchimedean s hs
  obtain ⟨K, hKc, hKu, hKU⟩ := h U
  exact ⟨K, hKc, hKu, Set.Subset.trans hKU hUs⟩

/-- Every discrete group has `HasCofinalUnitProOrder A G` over every semiring `A`, witnessed by the
trivial subgroup. -/
theorem hasCofinalUnitProOrder_of_discreteTopology [DiscreteTopology G] :
    HasCofinalUnitProOrder A G := by
  intro s hs
  let B : OpenSubgroup G := ⟨⊥, isOpen_discrete _⟩
  have hB : (B : Set G) = {1} := Subgroup.coe_bot
  have : Subsingleton B :=
    ⟨fun x y ↦ Subtype.ext ((Subgroup.mem_bot.mp x.property).trans
        (Subgroup.mem_bot.mp y.property).symm)⟩
  refine ⟨B, hB ▸ isCompact_singleton, hasUnitProOrder_of_subsingleton, ?_⟩
  rw [hB, Set.singleton_subset_iff]
  exact mem_of_mem_nhds hs

/-- `HasCofinalUnitProOrder` is preserved along semiring homomorphisms. -/
theorem HasCofinalUnitProOrder.map {B : Type w} [Semiring B] (hG : HasCofinalUnitProOrder A G)
    (f : A →+* B) : HasCofinalUnitProOrder B G := by
  intro s hs
  obtain ⟨K, hKc, hKu, hKs⟩ := hG s hs
  exact ⟨K, hKc, hKu.map f, hKs⟩

/-- `HasCofinalUnitProOrder` is invariant under ring isomorphism of the coefficient semiring. -/
theorem hasCofinalUnitProOrder_congr_ring {B : Type w} [Semiring B] (e : A ≃+* B) :
    HasCofinalUnitProOrder A G ↔ HasCofinalUnitProOrder B G :=
  ⟨fun h ↦ h.map e.toRingHom, fun h ↦ h.map e.symm.toRingHom⟩

/-- `HasCofinalUnitProOrder` is preserved along topological group isomorphisms. -/
theorem HasCofinalUnitProOrder.of_equiv {H : Type w} [Group H] [TopologicalSpace H]
    (hG : HasCofinalUnitProOrder A G) (e : G ≃ₜ* H) : HasCofinalUnitProOrder A H := by
  intro s hs
  have hpre : e ⁻¹' s ∈ 𝓝 (1 : G) :=
    ((map_continuous e).continuousAt (x := 1)).preimage_mem_nhds (by rwa [map_one])
  obtain ⟨K, hKc, hKu, hKs⟩ := hG (e ⁻¹' s) hpre
  let K' : OpenSubgroup H := K.comap e.symm.toMulEquiv.toMonoidHom (map_continuous e.symm)
  have hcoe : (K' : Set H) = e '' (K : Set G) := by
    ext y
    refine ⟨fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩
    have hx' : e.symm (e x) ∈ K := (e.symm_apply_apply x).symm ▸ hx
    exact hx'
  have hmem (x : K) : e x.val ∈ K' := by
    rw [← SetLike.mem_coe, hcoe]
    exact ⟨x.val, x.property, rfl⟩
  have hequiv : K ≃ₜ* K' :=
    { toMulEquiv :=
        { toFun := fun x ↦ ⟨e x.val, hmem x⟩
          invFun := fun y ↦ ⟨e.symm y.val, y.property⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
          map_mul' := fun x y ↦ Subtype.ext (map_mul e x.val y.val) }
      continuous_toFun := ((map_continuous e).comp continuous_subtypeVal).subtype_mk hmem
      continuous_invFun := ((map_continuous e.symm).comp continuous_subtypeVal).subtype_mk
        fun y ↦ y.property }
  refine ⟨K', hcoe ▸ hKc.image (map_continuous e), hKu.of_equiv hequiv, ?_⟩
  rw [hcoe, Set.image_subset_iff]
  exact hKs

/-- `HasCofinalUnitProOrder` is invariant under topological group isomorphism. -/
theorem hasCofinalUnitProOrder_congr {H : Type w} [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    HasCofinalUnitProOrder A G ↔ HasCofinalUnitProOrder A H :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- `HasCofinalUnitProOrder` passes to a group with a closed embedding into a group with
separately continuous multiplication, in particular to every closed subgroup. -/
theorem HasCofinalUnitProOrder.comap {H : Type w} [Group H] [TopologicalSpace H]
    [SeparatelyContinuousMul G] (hG : HasCofinalUnitProOrder A G) {f : H →* G}
    (hf : Topology.IsClosedEmbedding f) : HasCofinalUnitProOrder A H := by
  have := hG.isTopologicalGroup
  have := hG.nonarchimedeanGroup
  intro s hs
  rw [hf.isInducing.nhds_eq_comap, map_one, Filter.mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  obtain ⟨K, hKc, hKu, hKt⟩ := hG t ht
  exact ⟨K.comap f hf.continuous, hf.isCompact_preimage hKc,
    hKu.comap hKc hf.isEmbedding, (Set.preimage_mono hKt).trans hts⟩

/-- A product of two topological groups with `HasCofinalUnitProOrder` in `A` again has
`HasCofinalUnitProOrder` in `A`. -/
theorem HasCofinalUnitProOrder.prod {H : Type w} [Group H] [TopologicalSpace H]
    (hG : HasCofinalUnitProOrder A G) (hH : HasCofinalUnitProOrder A H) :
    HasCofinalUnitProOrder A (G × H) := by
  intro s hs
  rw [Prod.one_eq_mk, nhds_prod_eq, Filter.mem_prod_iff] at hs
  obtain ⟨s₁, hs₁, s₂, hs₂, hsub⟩ := hs
  obtain ⟨K₁, hK₁c, hK₁u, hK₁s⟩ := hG s₁ hs₁
  obtain ⟨K₂, hK₂c, hK₂u, hK₂s⟩ := hH s₂ hs₂
  refine ⟨K₁.prod K₂, ?_,
    (hK₁u.prod hK₂u).of_equiv (Subgroup.prodContinuousMulEquiv K₁.toSubgroup K₂.toSubgroup).symm,
    ?_⟩
  · rw [OpenSubgroup.coe_prod]
    exact hK₁c.prod hK₂c
  · rw [OpenSubgroup.coe_prod]
    exact (Set.prod_mono hK₁s hK₂s).trans hsub

private theorem HasCofinalUnitProOrder.of_prod_left {H : Type w} [Group H] [TopologicalSpace H]
    (hGH : HasCofinalUnitProOrder A (G × H)) : HasCofinalUnitProOrder A G := by
  intro s hs
  have hprod : s ×ˢ (Set.univ : Set H) ∈ 𝓝 (1 : G × H) := by
    rw [Prod.one_eq_mk, nhds_prod_eq]
    exact Filter.prod_mem_prod hs Filter.univ_mem
  obtain ⟨K, hKc, hKu, hKs⟩ := hGH (s ×ˢ Set.univ) hprod
  have hK₁open : IsOpen ((K.toSubgroup.map (MonoidHom.fst G H) : Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    exact isOpenMap_fst _ K.isOpen
  let K₁ : OpenSubgroup G := ⟨K.toSubgroup.map (MonoidHom.fst G H), hK₁open⟩
  have hcoe : (K₁ : Set G) = Prod.fst '' (K : Set (G × H)) := Subgroup.coe_map _ _
  let p₁ : K →* K₁ :=
    { toFun := fun x ↦ ⟨x.val.1, ⟨x.val, x.property, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hp₁c : Continuous p₁ :=
    (continuous_fst.comp continuous_subtypeVal).subtype_mk fun x ↦ ⟨x.val, x.property, rfl⟩
  have hp₁s : Function.Surjective p₁ := by
    rintro ⟨g, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨K₁, hcoe ▸ hKc.image continuous_fst, hKu.of_surjective p₁ hp₁c hp₁s, ?_⟩
  rw [hcoe, Set.image_subset_iff]
  exact fun x hx ↦ (hKs hx).1

/-- A product `G × H` of topological groups has `HasCofinalUnitProOrder` in `A` if and only if both
factors do. -/
@[simp]
theorem hasCofinalUnitProOrder_prod_iff {H : Type w} [Group H] [TopologicalSpace H] :
    HasCofinalUnitProOrder A (G × H) ↔
      HasCofinalUnitProOrder A G ∧ HasCofinalUnitProOrder A H := by
  have eswap : (G × H) ≃ₜ* (H × G) :=
    { toMulEquiv := MulEquiv.prodComm
      continuous_toFun := continuous_swap
      continuous_invFun := continuous_swap }
  exact ⟨fun h ↦ ⟨h.of_prod_left, (h.of_equiv eswap).of_prod_left⟩, fun ⟨hG, hH⟩ ↦ hG.prod hH⟩

/-- An open subgroup `U` of `G` has `HasCofinalUnitProOrder A U` if and only if `G` does. -/
@[simp]
theorem _root_.OpenSubgroup.hasCofinalUnitProOrder_iff (U : OpenSubgroup G) :
    HasCofinalUnitProOrder A U ↔ HasCofinalUnitProOrder A G := by
  constructor
  · intro hU s hs
    have hpre : Subtype.val ⁻¹' s ∈ 𝓝 (1 : U) :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds hs
    obtain ⟨K', hK'c, hK'u, hK's⟩ := hU (Subtype.val ⁻¹' s) hpre
    have hKopen : IsOpen ((K'.toSubgroup.map U.toSubgroup.subtype : Subgroup G) : Set G) := by
      rw [Subgroup.coe_map]
      exact U.isOpen.isOpenMap_subtypeVal _ K'.isOpen
    let K : OpenSubgroup G := ⟨K'.toSubgroup.map U.toSubgroup.subtype, hKopen⟩
    have hcoe : (K : Set G) = Subtype.val '' (K' : Set U) := Subgroup.coe_map _ _
    have hsub : K.toSubgroup.subgroupOf U.toSubgroup = K'.toSubgroup := by
      rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]
    have hKu : HasUnitProOrder A K := by
      refine (Subgroup.hasUnitProOrder_subgroupOf_iff (Subgroup.map_subtype_le K'.toSubgroup)).mp ?_
      rw [hsub]
      exact hK'u
    exact ⟨K, hcoe ▸ hK'c.image continuous_subtypeVal, hKu, hcoe ▸ Set.image_subset_iff.mpr hK's⟩
  · intro hG s hs
    have himg : (Subtype.val '' s : Set G) ∈ 𝓝 (1 : G) :=
      U.isOpen.isOpenMap_subtypeVal.image_mem_nhds hs
    obtain ⟨K, hKc, hKu, hKs⟩ := hG (Subtype.val '' s) himg
    have hKU : K.toSubgroup ≤ U.toSubgroup :=
      fun g hg ↦ let ⟨u, _, hu⟩ := hKs hg; hu ▸ u.property
    let K' : OpenSubgroup U := K.comap U.toSubgroup.subtype continuous_subtypeVal
    have himg_K' : Subtype.val '' (K' : Set U) = (K : Set G) := by
      ext g
      simp only [K', Set.mem_image]
      exact ⟨fun ⟨_, hu, hug⟩ ↦ hug ▸ hu, fun hg ↦ ⟨⟨g, hKU hg⟩, hg, rfl⟩⟩
    have hK'c : IsCompact (K' : Set U) :=
      Topology.IsInducing.subtypeVal.isCompact_iff.mpr (himg_K' ▸ hKc)
    have hK'u : HasUnitProOrder A K' :=
      (Subgroup.hasUnitProOrder_subgroupOf_iff hKU).mpr hKu
    refine ⟨K', hK'c, hK'u, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hyx⟩ := hKs hx
    exact Subtype.ext hyx ▸ hy

/-- `HasCofinalUnitProOrder` passes to every open subgroup. -/
theorem HasCofinalUnitProOrder.openSubgroup (hG : HasCofinalUnitProOrder A G)
    (U : OpenSubgroup G) : HasCofinalUnitProOrder A U :=
  U.hasCofinalUnitProOrder_iff.mpr hG

/-- Every profinite group of invertible pro-order in `A` also has `HasCofinalUnitProOrder A U`. -/
theorem HasUnitProOrder.hasCofinalUnitProOrder [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (hG : HasUnitProOrder A G) :
    HasCofinalUnitProOrder A G := by
  intro s hs
  obtain ⟨W, hWs, hWopen, h1W⟩ := mem_nhds_iff.mp hs
  obtain ⟨N, hNW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWopen h1W
  exact ⟨N.toOpenSubgroup, N.toOpenSubgroup.isClosed.isCompact,
    hG.openSubgroup N.toOpenSubgroup, hNW.trans hWs⟩

/-- **Locally pro-`p` criterion for `HasCofinalUnitProOrder`.** Let `G` be a non-discrete totally
disconnected topological group admitting a compact open pro-`p` subgroup `U₀` (with `p` prime).
Then `HasCofinalUnitProOrder A G` holds if and only if `(p : A)` is a unit. -/
theorem hasCofinalUnitProOrder_iff_isUnit_of_isProP {p : ℕ} [Fact p.Prime]
    [IsTopologicalGroup G] [TotallyDisconnectedSpace G] (hnd : ¬ DiscreteTopology G)
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hproP : IsProP p U₀) :
    HasCofinalUnitProOrder A G ↔ IsUnit (p : A) := by
  have : IsTopologicalGroup U₀ :=
    Topology.IsInducing.subtypeVal.isTopologicalGroup U₀.toSubgroup.subtype
  have : CompactSpace U₀ := isCompact_iff_compactSpace.mp hU₀
  rw [← U₀.hasCofinalUnitProOrder_iff]
  refine ⟨fun h ↦ ?_, fun hp ↦ (hproP.hasUnitProOrder hp).hasCofinalUnitProOrder⟩
  obtain ⟨K, -, hKu, -⟩ := h Set.univ Filter.univ_mem
  have : IsTopologicalGroup K :=
    Topology.IsInducing.subtypeVal.isTopologicalGroup K.toSubgroup.subtype
  have : CompactSpace K := isCompact_iff_compactSpace.mp K.isClosed.isCompact
  have hK_inf : Infinite K := by
    refine Infinite.mk fun _ ↦ hnd ?_
    have open_one {X : Type v} [Group X] [TopologicalSpace X] (U : OpenSubgroup X)
        (h1 : IsOpen ({(1 : U)} : Set U)) : IsOpen ({(1 : X)} : Set X) := by
      have himg : (Subtype.val : U → X) '' {(1 : U)} = {(1 : X)} := by
        rw [Set.image_singleton, OneMemClass.coe_one]
      rw [← himg]
      exact U.isOpen.isOpenMap_subtypeVal _ h1
    exact discreteTopology_iff_isOpen_singleton_one.mpr
      (open_one U₀ (open_one K (isOpen_discrete _)))
  exact ((hproP.subgroup K.toSubgroup).hasUnitProOrder_iff).mp hKu

end Cofinal

end TauCeti
