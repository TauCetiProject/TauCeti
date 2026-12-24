/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Topology.Algebra.Group.TopologicalAbelianization
public import Mathlib.Topology.Instances.ZMod
public import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Separation.Connected
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Group.Profinite.Basic

/-!
# Pro-p groups

A profinite group is pro-`p` when each of its continuous finite quotients is a `p`-group.
For the unbundled profinite groups used in Tau Ceti, these quotients are represented by the
quotients by open normal subgroups. This file introduces that quotient-form predicate, which is
defined for every topological group and a natural number `p` (meant to be prime), and its
basic covariant API: abstract `p`-groups are pro-`p`, continuous surjective images of pro-`p`
groups are pro-`p`, and hence so are topological quotients. It also records invariance under
topological group isomorphism and agreement with `IsPGroup` for a discrete topology.

Closedness of a normal subgroup is not needed for the predicate to descend to its quotient.
It is needed only when one wants the quotient of a profinite group to be profinite again; that
separate topological fact is supplied by `QuotientGroup.instTotallyDisconnectedSpace`.

## Main results

* `IsProP`: every quotient by an open normal subgroup is a `p`-group.
* `isProP_iff`: the defining property, as a lemma usable outside this module.
* `IsPGroup.isProP`: an abstract `p`-group with any topology is pro-`p`.
* `isProP_of_module_zmod`: a commutative group whose additive copy is a `ZMod p`-module, for
  instance an elementary abelian group, is pro-`p`.
* `isProP_of_tendsto_pow_pow`: a topological group in which `g ^ p ^ n → 1` for every `g` is
  pro-`p`.
* `isProP_iff_isPGroup`: for a discrete topology, pro-`p` agrees with `IsPGroup`.
* `isProP_multiplicative_zmod_pow`: the discrete cyclic group `ℤ/pⁿ` is pro-`p`.
* `IsProP.exists_forall_pow_pow_eq_one`: each finite quotient of a pro-`p` group is killed by
  a power of `p`.
* `IsProP.subsingleton_of_coprime`, `IsProP.subsingleton_of_ne`: a profinite group that is pro-`p`
  and pro-`q` for coprime `p`, `q`, in particular for distinct primes, is trivial.
* `IsProP.of_surjective`: a continuous surjective image of a pro-`p` group is pro-`p`.
* `IsProP.quotient`: a quotient of a pro-`p` group by a normal subgroup is pro-`p`.
* `IsProP.topologicalAbelianization_self`: the topological abelianization of a pro-`p` group is
  pro-`p`.
* `IsProP.top`: the top subgroup of a pro-`p` group is pro-`p`.
* `IsProP.tendsto_pow_pow`: in a pro-`p` profinite group `g ^ p ^ n` tends to `1`.
* `IsProP.of_equiv`: the target of a topological group isomorphism from a pro-`p` group is
  pro-`p`.
* `IsProP.isPGroup_range`: a homomorphism from a pro-`p` group with open kernel has a
  `p`-group as its range.
* `IsProP.ker_eq_top_of_coprime_card`: a continuous homomorphism to a discrete group of
  order coprime to `p` is trivial.
* `IsProP.isPGroup_map_mk'`: the image of a pro-`p` subgroup in the quotient by an open normal
  subgroup is a `p`-group.
* `IsProP.exists_relIndex_eq_pow`: the relative indices of an open subgroup of finite index in a
  pro-`p` group are powers of `p`.
* `IsProP.exists_openNormalSubgroup_le_pow_dvd_relIndex`: in an infinite pro-`p` group every open
  normal subgroup contains open normal subgroups of arbitrarily large `p`-power relative index.
* `isProP_congr`: the predicate is invariant under topological group isomorphism.
* `Subgroup.isProP_subgroupOf_iff`: for `H ≤ K`, the predicate for `H` does not depend on whether
  `H` is viewed inside `G` or inside `K`.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 2.2.
-/

public section

namespace TauCeti

universe u v

/-- A topological group is **pro-`p`** when every quotient by an open normal subgroup is a
`p`-group. For a profinite group these are exactly its continuous finite quotients, so this is
the pro-`p` notion of Ribes-Zalesskii only for profinite groups: the predicate is defined for
every topological group and holds, for instance, for every connected group, whose only open
subgroup is the whole group. The number `p` is meant to be prime; `p = 0` gives the trivial
condition, since every group is a `0`-group. -/
def IsProP (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup)

variable {p : ℕ}

/-- The defining property of `IsProP`, available to modules that only see the declaration and
not its body. -/
theorem isProP_iff {G : Type u} [Group G] [TopologicalSpace G] :
    IsProP p G ↔ ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ U.toSubgroup) :=
  Iff.rfl

namespace IsPGroup

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- An abstract `p`-group is pro-`p` for any topology: all of its group quotients are
`p`-groups. -/
theorem _root_.IsPGroup.isProP (hG : IsPGroup p G) : IsProP p G :=
  fun U ↦ hG.to_quotient U.toSubgroup

end IsPGroup

/-- A commutative topological group whose additive copy is a `ZMod p`-module is pro-`p`: it is an
abstract `p`-group by `ZModModule.isPGroup_multiplicative`. -/
theorem isProP_of_module_zmod {W : Type u} [CommGroup W] [TopologicalSpace W]
    [Module (ZMod p) (Additive W)] : IsProP p W :=
  IsPGroup.isProP (G := W) (ZModModule.isPGroup_multiplicative (n := p) (G := Additive W))

open Filter Topology in
/-- A topological group in which `g ^ p ^ n → 1` for every `g` is pro-`p`: the image of `g` in the
quotient by an open normal subgroup `U` is killed by `p ^ n` as soon as `g ^ p ^ n ∈ U`. -/
theorem isProP_of_tendsto_pow_pow {G : Type u} [Group G] [TopologicalSpace G]
    (h : ∀ g : G, Tendsto (fun n ↦ g ^ p ^ n) atTop (𝓝 1)) : IsProP p G := by
  intro U g
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨n, hn⟩ :=
    ((h u).eventually (U.toOpenSubgroup.isOpen.mem_nhds U.toSubgroup.one_mem)).exists
  exact ⟨n, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hn⟩

section Discrete

variable {G : Type u} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- On a group with the discrete topology, being pro-`p` is equivalent to being a `p`-group. -/
@[simp]
theorem isProP_iff_isPGroup : IsProP p G ↔ IsPGroup p G := by
  refine ⟨fun hG ↦ ?_, IsPGroup.isProP⟩
  -- The trivial open normal subgroup is `⊥` only through its characterization lemma, so
  -- reach `G ⧸ ⊥` by rewriting the subgroup rather than by definitional unfolding.
  exact (hG ⊥).of_equiv
    ((QuotientGroup.quotientMulEquivOfEq OpenNormalSubgroup.toSubgroup_bot).trans
      QuotientGroup.quotientBot)

/-- The cyclic group `ℤ/pⁿ`, written multiplicatively and with its discrete topology, is
pro-`p`. This holds for every natural number `p`, including composite numbers. For
`p = 0` the group `ℤ/pⁿ` is infinite when `n ≠ 0`, and the statement is only the trivial
condition. -/
theorem isProP_multiplicative_zmod_pow (p n : ℕ) :
    IsProP p (Multiplicative (ZMod (p ^ n))) :=
  (ZModModule.isPGroup_multiplicative (n := p ^ n) (G := ZMod (p ^ n))).of_pow.isProP

end Discrete

namespace IsProP

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {H : Type v} [Group H] [TopologicalSpace H]

/-- Each finite quotient of a pro-`p` group is killed by a single power of `p`: the exponent
in `IsPGroup` can be chosen uniformly in the element. -/
theorem exists_forall_pow_pow_eq_one (hG : IsProP p G)
    (U : OpenNormalSubgroup G) [Finite (G ⧸ U.toSubgroup)] :
    ∃ n : ℕ, ∀ g : G ⧸ U.toSubgroup, g ^ p ^ n = 1 :=
  isPGroup_iff_exists_pow_pow_eq_one.mp (isProP_iff.mp hG U)

open Filter Topology in
/-- In a pro-`p` profinite group `g ^ p ^ n → 1` for every `g`. The converse is
`TauCeti.isProP_of_tendsto_pow_pow`. -/
theorem tendsto_pow_pow [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (hG : IsProP p G) (g : G) :
    Tendsto (fun n ↦ g ^ p ^ n) atTop (𝓝 1) := by
  refine tendsto_nhds.2 fun U hU h1 ↦ ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  obtain ⟨n, hn⟩ := isProP_iff.1 hG N g
  filter_upwards [eventually_ge_atTop n] with m hm
  refine hN ?_
  have hmem : g ^ p ^ n ∈ N.toSubgroup := by
    rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  have := N.toSubgroup.pow_mem hmem (p ^ k)
  rwa [← pow_mul, ← pow_add] at this

/-- A profinite group that is pro-`p` and pro-`q` for coprime `p` and `q` is trivial: its finite
quotients are simultaneously `p`-groups and `q`-groups. -/
theorem subsingleton_of_coprime [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] {q : ℕ} (hG : IsProP p G) (hG' : IsProP q G) (hpq : p.Coprime q) :
    Subsingleton G :=
  subsingleton_of_forall_eq 1 fun x ↦ Subgroup.eq_one_of_mem_iInf_openNormalSubgroup fun U ↦ by
    have := (hG U).subsingleton_of_coprime (hG' U) hpq
    exact (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim _ _)

/-- **A profinite group that is pro-`p` and pro-`q` for two distinct primes is trivial.** -/
theorem subsingleton_of_ne [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    {q : ℕ} [Fact p.Prime] [Fact q.Prime] (hG : IsProP p G) (hG' : IsProP q G) (hpq : p ≠ q) :
    Subsingleton G :=
  hG.subsingleton_of_coprime hG' ((Nat.coprime_primes Fact.out Fact.out).mpr hpq)

/-- A continuous surjective image of a pro-`p` group is pro-`p`. -/
theorem of_surjective (hG : IsProP p G) (f : G →* H) (hf : Continuous f)
    (hsurj : Function.Surjective f) : IsProP p H := by
  intro U
  let V := OpenNormalSubgroup.comap U f hf
  let _ : V.toSubgroup.Normal := V.isNormal'
  have hVU : V.toSubgroup ≤ U.toSubgroup.comap f := by simp [V]
  let q : G ⧸ V.toSubgroup →* H ⧸ U.toSubgroup :=
    QuotientGroup.map V.toSubgroup U.toSubgroup f hVU
  apply (hG V).of_surjective q
  exact QuotientGroup.map_surjective_of_surjective V.toSubgroup U.toSubgroup f
    ((QuotientGroup.mk'_surjective U.toSubgroup).comp hsurj) hVU

/-- A quotient of a pro-`p` group by a normal subgroup is pro-`p`.

No closedness hypothesis is needed here: closedness controls whether the quotient topology is
Hausdorff and profinite, not whether its open-normal quotients are `p`-groups. -/
theorem quotient (hG : IsProP p G) (N : Subgroup G) [N.Normal] : IsProP p (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    (QuotientGroup.mk'_surjective N)

/-- The topological abelianization of a pro-`p` group is pro-`p`. -/
theorem topologicalAbelianization_self [IsTopologicalGroup G] (hG : IsProP p G) :
    IsProP p (TopologicalAbelianization G) :=
  hG.quotient _

/-- The top subgroup of a pro-`p` group, with its subspace topology, is pro-`p`. -/
theorem top (hG : IsProP p G) : IsProP p (⊤ : Subgroup G) :=
  hG.of_surjective (Subgroup.topEquiv (G := G)).symm.toMonoidHom
    (continuous_induced_rng.mpr continuous_id) (Subgroup.topEquiv (G := G)).symm.surjective

/-- A topological group isomorphism carries the pro-`p` property to its target. -/
theorem of_equiv (hG : IsProP p G) (e : G ≃ₜ* H) : IsProP p H :=
  hG.of_surjective e.toMulEquiv.toMonoidHom e.continuous e.surjective

omit [TopologicalSpace H] in
/-- The range of a homomorphism from a pro-`p` group with open kernel is a `p`-group.
In particular, this applies to continuous homomorphisms to discrete groups. -/
theorem isPGroup_range (hG : IsProP p G) (f : G →* H)
    (hf : IsOpen (f.ker : Set G)) : IsPGroup p f.range :=
  (hG ⟨⟨f.ker, hf⟩, inferInstance⟩).of_equiv (QuotientGroup.quotientKerEquivRange f)

/-- A continuous homomorphism from a pro-`p` group to a discrete group of order coprime
to `p` has full kernel. -/
theorem ker_eq_top_of_coprime_card (hG : IsProP p G) [DiscreteTopology H]
    {f : G →* H} (hf : Continuous f) (hH : (Nat.card H).Coprime p) :
    f.ker = ⊤ := by
  have hopen : IsOpen (f.ker : Set G) := by
    rw [MonoidHom.coe_ker]
    exact (isOpen_discrete {1}).preimage hf
  have hrange := hG.isPGroup_range f hopen
  refine MonoidHom.ker_eq_top_iff.mpr (MonoidHom.ext fun x ↦ ?_)
  obtain ⟨n, hn⟩ := hrange.exists_pow_pow_eq_one_map f.range.subtype
    ⟨f x, ⟨x, rfl⟩⟩
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hH.pow_right n)
    (orderOf_dvd_natCard (f x)) (orderOf_dvd_of_pow_eq_one hn))

/-- The image of a pro-`p` subgroup in the quotient by an open normal subgroup is a
`p`-group. -/
theorem isPGroup_map_mk' {P : Subgroup G} (hP : IsProP p P)
    (U : OpenNormalSubgroup G) : IsPGroup p (P.map (QuotientGroup.mk' U.toSubgroup)) := by
  rw [← MonoidHom.domRestrict_range]
  apply hP.isPGroup_range
  simpa [MonoidHom.ker_domRestrict, Subgroup.coe_subgroupOf] using
    U.isOpen.preimage continuous_subtypeVal

/-- In a pro-`p` group, the relative index of an open subgroup of finite index in any subgroup is a
power of `p`. The open subgroup need not be normal. -/
theorem exists_relIndex_eq_pow [Fact p.Prime] [SeparatelyContinuousMul G] (hG : IsProP p G)
    {U : Subgroup G} [U.FiniteIndex] (hU : IsOpen (U : Set G)) (K : Subgroup G) :
    ∃ n, U.relIndex K = p ^ n := by
  let V : OpenNormalSubgroup G := ⟨⟨U.normalCore, OpenSubgroup.isOpen_normalCore ⟨U, hU⟩⟩,
    inferInstance⟩
  have hV : V.toSubgroup = U.normalCore := rfl
  have : Finite (G ⧸ V.toSubgroup) := by rw [hV]; infer_instance
  obtain ⟨m, hm⟩ := (isProP_iff.1 hG V).exists_card_eq
  rw [← Subgroup.index_eq_card, hV] at hm
  have hd : U.relIndex K ∣ p ^ m := hm ▸ (Subgroup.relIndex_dvd_of_le_left K U.normalCore_le).trans
    (U.normalCore.relIndex_dvd_index_of_normal K)
  exact ((Nat.dvd_prime_pow Fact.out).1 hd).imp fun _ ↦ And.right

/-- **Open normal subgroups of large `p`-power relative index.** In an infinite pro-`p` group every
open normal subgroup `U` contains, for every `n`, an open normal subgroup `V` with
`p ^ n ∣ [U : V]`. Taking `p ^ n` to be the exponent of a finite `p`-primary `G`-module `M` on
which `U` acts trivially produces a `V ≤ U` whose relative index `[U : V]` kills `M`; this is the
choice of subgroup behind the co-effaceability of `H⁰` on such modules. -/
theorem exists_openNormalSubgroup_le_pow_dvd_relIndex [Fact p.Prime] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G] (hG : IsProP p G)
    (U : OpenNormalSubgroup G) (n : ℕ) :
    ∃ V : OpenNormalSubgroup G, V.toSubgroup ≤ U.toSubgroup ∧
      p ^ n ∣ V.toSubgroup.relIndex U.toSubgroup := by
  -- The finite quotients of `G` are `p`-groups of unbounded order, so some open normal `N` has
  -- index exceeding `[G : U] · p ^ n`; then `V = N ⊓ U` has `p`-power relative index
  -- `[U : V] > p ^ n` in `U`.
  obtain ⟨N, hN⟩ :=
    exists_openNormalSubgroup_lt_card_quotient (G := G) (U.toSubgroup.index * p ^ n)
  rw [← Subgroup.index_eq_card] at hN
  refine ⟨N ⊓ U, inf_le_right, ?_⟩
  have hVU : (N ⊓ U).toSubgroup ≤ U.toSubgroup := inf_le_right
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (N ⊓ U).toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hmul := Subgroup.relIndex_mul_index hVU
  obtain ⟨j, hj⟩ := hG.exists_relIndex_eq_pow (N ⊓ U).isOpen' U.toSubgroup
  -- `[G : U] · p ^ n < [G : N] ≤ [G : N ⊓ U] = [U : N ⊓ U] · [G : U]`, so `p ^ n < [U : N ⊓ U]`.
  have hle : N.toSubgroup.index ≤ (N ⊓ U).toSubgroup.index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero)
      (Subgroup.index_dvd_of_le inf_le_left)
  have hlt : p ^ n < (N ⊓ U).toSubgroup.relIndex U.toSubgroup := by
    refine Nat.lt_of_mul_lt_mul_left (a := U.toSubgroup.index) ?_
    rw [mul_comm _ ((N ⊓ U).toSubgroup.relIndex U.toSubgroup), hmul]
    exact hN.trans_le hle
  rw [hj] at hlt ⊢
  exact Nat.pow_dvd_pow p ((Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).1 hlt).le

end IsProP

/-- Being pro-`p` is invariant under topological group isomorphism. -/
theorem isProP_congr {G : Type u} {H : Type v} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) : IsProP p G ↔ IsProP p H :=
  ⟨fun hG ↦ hG.of_equiv e, fun hH ↦ hH.of_equiv e.symm⟩

/-- For subgroups `H ≤ K` of a topological group, `H` is pro-`p` exactly when it is pro-`p` as a
subgroup of `K`: `Subgroup.subgroupOfEquivOfLe` is a homeomorphism for the subspace
topologies. -/
theorem _root_.Subgroup.isProP_subgroupOf_iff {G : Type u} [Group G] [TopologicalSpace G]
    {H K : Subgroup G} (hHK : H ≤ K) : IsProP p (H.subgroupOf K) ↔ IsProP p H :=
  isProP_congr
    { toMulEquiv := Subgroup.subgroupOfEquivOfLe hHK
      continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }

end TauCeti
