/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Log
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.LowerCentral.Powerful
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.CohomFp
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Product
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Rank
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Subgroup
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Torsion
import Mathlib.Algebra.Group.Subgroup.Map
import TauCeti.Data.Nat.Pow
import TauCeti.GroupTheory.Index.Basic

/-!
# Uniform pro-`p` groups and constant lower-`p`-series indices

A pro-`p` group is **uniform** (`TauCeti.IsUniform`) when it is topologically finitely generated,
torsion-free and powerful (`TauCeti.IsPowerful`, with the fourth-power condition at `p = 2`).
Uniform groups are the open subgroups through which Lazard's theory describes compact `p`-adic
analytic groups: every compact `p`-adic analytic group has an open normal uniform subgroup, and the
completed group algebra of a uniform group behaves like a power series ring in `d` variables.

The **dimension** of a uniform group `U` is its topological generator rank
`TauCeti.topologicalGeneratorRankNat U`, the least number `d` of topological generators. In a
powerful group the commutators are already `p`-th powers, so the closed power subgroup `Uᵖ` is the
first term `λ_1 = Φ(U)` of the lower `p`-series; hence `[U : Uᵖ] = p ^ d`
(`TauCeti.IsUniform.index_closedPowerSubgroup`) and `d = log_p [U : Uᵖ]`. Torsion-freeness makes
every `p`-power operator `π : gr_k(U) → gr_{k+1}(U)` bijective, so every successive index
`[λ_k : λ_{k+1}]` of the lower `p`-series is `p ^ d` and `[U : U^{p^k}] = p ^ (d * k)`. Conversely
a topologically finitely generated powerful pro-`p` group with constant successive indices has
surjective `π` (`TauCeti.IsPowerful.gradedPow_surjective`) between finite graded pieces of
equal size, hence injective `π`, so it is torsion-free
(`TauCeti.IsProP.isMulTorsionFree_of_gradedPow_injective`); thus the predicate agrees with the
definition of uniformity by constant indices
(`TauCeti.IsProP.isUniform_iff_isPowerful_and_relIndex_eq`). Trivial groups are uniform,
topological isomorphisms and canonical subgroups `λ_k(G) = G^{p^k}` preserve both uniformity and
dimension, and binary and finite indexed products preserve uniformity with additive dimension.

Every topologically finitely generated powerful pro-`p` group is virtually uniform: its successive
indices are non-increasing, hence eventually constant, so `λ_k` is uniform for all large `k`. The
dimension is an invariant of the commensurability class: an open uniform subgroup of a uniform group
has the same dimension, since the indices `[G : G^{p^k}] = p ^ (d * k)` grow at the rate `d`, and
any two open uniform subgroups of a compact group share an open uniform subgroup.

For commutative groups the notion is classical: a commutative profinite group is uniform exactly
when it is topologically isomorphic to `ℤ_p ^ d` for some `d`
(`TauCeti.isUniform_iff_exists_continuousMulEquiv_pi_padicInt`), and then `d` is its dimension.
By contrast `ℤ/p` is powerful but not uniform, having indices `p, 1, 1, …`. Nonabelian uniform
witnesses and open non-powerful counterexamples from the `p`-adic Heisenberg group are developed in
`TauCeti.Topology.Algebra.Group.Profinite.ProP.Uniform.Heisenberg`.

## Main definitions

* `TauCeti.IsUniform p G`: `G` is pro-`p`, topologically finitely generated, torsion-free and
  powerful.

## Main results

* `TauCeti.IsPowerful.index_closedPowerSubgroup`, `TauCeti.IsUniform.index_closedPowerSubgroup`:
  for a topologically finitely generated powerful pro-`p` group, `[G : Gᵖ] = p ^ d(G)`.
* `TauCeti.IsUniform.topologicalGeneratorRankNat_eq_log_index`: the dimension is
  `log_p [G : Gᵖ]`.
* `TauCeti.IsPowerful.relIndex_pLowerCentralSeries_le`: in a topologically finitely generated
  powerful pro-`p` group every successive index `[λ_k : λ_{k+1}]` of the lower `p`-series is at
  most `p ^ d(G)`.
* `TauCeti.isUniform_congr`, `TauCeti.IsUniform.prod`, `TauCeti.IsUniform.pi`, uniformity is
  invariant under topological group isomorphism and stable under binary and finite indexed products,
  with additive dimension (`TauCeti.IsUniform.topologicalGeneratorRankNat_prod`,
  `TauCeti.IsUniform.topologicalGeneratorRankNat_pi`); `TauCeti.isUniform_top_iff`,
  `TauCeti.isUniform_subgroupOf_iff` and `TauCeti.isUniform_map_subtype_iff` transport it between
  the ways of viewing a subgroup.
* `TauCeti.IsUniform.to_pLowerCentralSeries`, `TauCeti.IsUniform.to_closedPowerSubgroup_pow`: the
  terms `λ_k = G^{p^k}` of the lower `p`-series of a uniform group are uniform, of the same
  dimension (`TauCeti.IsUniform.topologicalGeneratorRankNat_pLowerCentralSeries`,
  `TauCeti.IsUniform.topologicalGeneratorRankNat_closedPowerSubgroup_pow`).
* `TauCeti.IsUniform.gradedPow_bijective`, `TauCeti.IsUniform.gradedPowIter_bijective`: the
  `p`-power operator of a uniform group is bijective in every degree, and so are its iterates
  `π^k : gr_0(G) → gr_k(G)`.
* Taking the `p`-th power is a homeomorphism from each term `λ_k` to `λ_{k+1}`,
  with inverse given by taking the unique `p`-th root (`TauCeti.IsUniform.powHomeomorph`).
* `TauCeti.IsUniform.relIndex_pLowerCentralSeries`, `TauCeti.IsUniform.index_pLowerCentralSeries`,
  `TauCeti.IsUniform.index_closedPowerSubgroup_pow`: `[λ_k : λ_{k+1}] = p ^ d` and
  `[G : G^{p^k}] = [G : λ_k] = p ^ (d * k)`.
* `TauCeti.IsProP.isUniform_iff_isPowerful_and_relIndex_eq`: a topologically finitely generated
  pro-`p` group is uniform exactly when it is powerful with every `[λ_k : λ_{k+1}]` equal to
  `[G : λ_1]` (DDMS Theorem 4.5).
* `TauCeti.IsPowerful.eventually_isUniform_pLowerCentralSeries`: in a topologically finitely
  generated powerful pro-`p` group, `λ_k` is uniform for all large `k`;
  `TauCeti.IsPowerful.exists_isUniform_map_pLowerCentralSeries_subset`: if such a group is an open
  subgroup of a compact totally disconnected group, every neighbourhood of the identity contains a
  term `λ_k` that is open and uniform in the ambient group.
* `TauCeti.IsUniform.topologicalGeneratorRankNat_subgroup_eq`,
  `TauCeti.IsUniform.topologicalGeneratorRankNat_eq_of_le`,
  `TauCeti.IsUniform.topologicalGeneratorRankNat_eq_of_isOpen`: open uniform subgroups of a
  uniform group, and any two open uniform subgroups of a compact totally disconnected group, have
  the same dimension.
* `TauCeti.isUniform_of_subsingleton`: the trivial group is uniform; its dimension is `0` by
  `TauCeti.topologicalGeneratorRankNat_of_subsingleton`.
* `TauCeti.isUniform_multiplicative_pi_padicInt`, `TauCeti.isUniform_multiplicative_padicInt`:
  `ℤ_p ^ X` for finite `X` is uniform, of dimension `#X`; in particular `ℤ_p` is uniform of
  dimension `1`.
* `TauCeti.IsUniform.nonempty_continuousMulEquiv_pi_padicInt`,
  `TauCeti.isUniform_iff_exists_continuousMulEquiv_pi_padicInt`: the commutative uniform groups are
  exactly the groups `ℤ_p ^ d`, with `d` the dimension.
* `TauCeti.not_isUniform_multiplicative_zmod`,
  `TauCeti.index_pLowerCentralSeries_one_multiplicative_zmod`,
  `TauCeti.relIndex_pLowerCentralSeries_multiplicative_zmod`: `ℤ/p` is powerful but not uniform,
  with indices `p, 1, 1, …`.

## References

* J. D. Dixon, M. P. F. du Sautoy, A. Mann and D. Segal, *Analytic pro-`p` groups*, second
  edition, Chapter 4, including Lemma 4.10 for the power maps. Their Definition 4.1 asks instead
  for constant indices along the lower `p`-series. Theorem 4.5 shows that for finitely generated
  powerful pro-`p` groups this is equivalent to torsion-freeness, the form used here
  (`TauCeti.IsProP.isUniform_iff_isPowerful_and_relIndex_eq`).
* K. Ardakov and K. A. Brown, *Ring-theoretic properties of Iwasawa algebras: a survey*, §2.3.
-/

public section

open Multiplicative Subgroup

namespace TauCeti

universe u v

/-! ### Uniform pro-`p` groups -/

/-- A topological group is **uniform** at `p` when it is pro-`p`, topologically finitely
generated, torsion-free and powerful (`TauCeti.IsPowerful`, with the fourth-power condition at
`p = 2`). Its dimension is its topological generator rank `TauCeti.topologicalGeneratorRankNat`,
which is `log_p [G : Gᵖ]` by `TauCeti.IsUniform.topologicalGeneratorRankNat_eq_log_index`. -/
structure IsUniform (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Prop where
  /-- A uniform group is pro-`p`. -/
  isProP : IsProP p G
  /-- A uniform group is topologically finitely generated. -/
  isTopologicallyFinitelyGenerated : IsTopologicallyFinitelyGenerated G
  /-- A uniform group is torsion-free. -/
  isMulTorsionFree : IsMulTorsionFree G
  /-- A uniform group is powerful. -/
  isPowerful : IsPowerful p G

variable {p : ℕ}

section Index

variable [hp : Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The index of `Gᵖ` in a powerful group.** For a topologically finitely generated powerful
pro-`p` group, the closed power subgroup `Gᵖ` has index `p ^ d`, where `d` is the topological
generator rank: `Gᵖ` is the first term of the lower `p`-series, which is the Frattini
subgroup. -/
theorem IsPowerful.index_closedPowerSubgroup (hG : IsPowerful p G) (hP : IsProP p G)
    (hfg : IsTopologicallyFinitelyGenerated G) :
    (closedPowerSubgroup p G).index = p ^ topologicalGeneratorRankNat G hfg := by
  rw [hG.closedPowerSubgroup_eq_pLowerCentralSeries_one,
    pLowerCentralSeries_one_eq_proPFrattini hp.out, Subgroup.index_eq_card,
    hP.natCard_quotient_proPFrattini hfg]

/-- **The index of `Gᵖ` in a uniform group** is `p ^ d`, where `d` is the dimension. -/
theorem IsUniform.index_closedPowerSubgroup (hG : IsUniform p G) :
    (closedPowerSubgroup p G).index =
      p ^ topologicalGeneratorRankNat G hG.isTopologicallyFinitelyGenerated :=
  hG.isPowerful.index_closedPowerSubgroup hG.isProP _

/-- **The dimension of a uniform group** is `log_p [G : Gᵖ]`. -/
theorem IsUniform.topologicalGeneratorRankNat_eq_log_index (hG : IsUniform p G) :
    topologicalGeneratorRankNat G hG.isTopologicallyFinitelyGenerated =
      Nat.log p (closedPowerSubgroup p G).index := by
  rw [hG.index_closedPowerSubgroup, Nat.log_pow hp.out.one_lt]

/-- **The successive indices of the lower `p`-series of a powerful group are at most `p ^ d`**:
for a topologically finitely generated powerful pro-`p` group, `[λ_k : λ_{k+1}] ≤ p ^ d` for every
`k`, where `d` is the topological generator rank. At `k = 0` this is an equality, by
`TauCeti.IsPowerful.index_closedPowerSubgroup` and
`TauCeti.IsPowerful.closedPowerSubgroup_eq_pLowerCentralSeries_one`. -/
theorem IsPowerful.relIndex_pLowerCentralSeries_le (hG : IsPowerful p G) (hP : IsProP p G)
    (hfg : IsTopologicallyFinitelyGenerated G) (k : ℕ) :
    (pLowerCentralSeries p G (k + 1)).relIndex (pLowerCentralSeries p G k) ≤
      p ^ topologicalGeneratorRankNat G hfg := by
  induction k with
  | zero =>
    rw [pLowerCentralSeries_zero, Subgroup.relIndex_top_right,
      ← hG.closedPowerSubgroup_eq_pLowerCentralSeries_one, hG.index_closedPowerSubgroup hP hfg]
  | succ k ih => exact (hG.relIndex_pLowerCentralSeries_succ_le hp.out hfg k).trans ih

end Index

section Closure

variable {G : Type u} {H : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Uniformity transfers across a topological group isomorphism. -/
theorem IsUniform.of_equiv (hG : IsUniform p G) (e : G ≃ₜ* H) : IsUniform p H where
  isProP := hG.isProP.of_equiv e
  isTopologicallyFinitelyGenerated :=
    (isTopologicallyFinitelyGenerated_congr e).mp hG.isTopologicallyFinitelyGenerated
  isMulTorsionFree :=
    have := hG.isMulTorsionFree
    Function.Injective.isMulTorsionFree (e.symm : H →* G) e.symm.injective
  isPowerful := (isPowerful_congr e).mp hG.isPowerful

/-- Uniformity is invariant under topological group isomorphism. -/
theorem isUniform_congr (e : G ≃ₜ* H) : IsUniform p G ↔ IsUniform p H :=
  ⟨fun hG ↦ hG.of_equiv e, fun hH ↦ hH.of_equiv e.symm⟩

variable (p G) in
/-- **The trivial group is uniform**, of dimension `0` by
`TauCeti.topologicalGeneratorRankNat_of_subsingleton`. -/
theorem isUniform_of_subsingleton [Subsingleton G] : IsUniform p G where
  isProP := IsPGroup.isProP fun _ ↦ ⟨0, Subsingleton.elim _ _⟩
  isTopologicallyFinitelyGenerated := (Set.finite_empty (α := G)).isTopologicallyFinitelyGenerated
    (Subsingleton.elim _ _)
  isMulTorsionFree := ⟨fun _ _ a b _ _ ↦ Subsingleton.elim a b⟩
  isPowerful := isPowerful_of_isMulCommutative

/-- **A product of two uniform groups is uniform.** -/
theorem IsUniform.prod (hG : IsUniform p G) (hH : IsUniform p H) : IsUniform p (G × H) where
  isProP := hG.isProP.prod hH.isProP
  isTopologicallyFinitelyGenerated :=
    hG.isTopologicallyFinitelyGenerated.prod hH.isTopologicallyFinitelyGenerated
  isMulTorsionFree :=
    have := hG.isMulTorsionFree
    have := hH.isMulTorsionFree
    inferInstance
  isPowerful := hG.isPowerful.prod hH.isPowerful

/-- The dimension of a binary product of uniform pro-`p` groups is the sum of their dimensions. -/
theorem IsUniform.topologicalGeneratorRankNat_prod [hp : Fact p.Prime]
    [CompactSpace G] [TotallyDisconnectedSpace G] [CompactSpace H] [TotallyDisconnectedSpace H]
    (hG : IsUniform p G) (hH : IsUniform p H) :
    topologicalGeneratorRankNat (G × H)
        (hG.isTopologicallyFinitelyGenerated.prod hH.isTopologicallyFinitelyGenerated) =
      topologicalGeneratorRankNat G hG.isTopologicallyFinitelyGenerated +
        topologicalGeneratorRankNat H hH.isTopologicallyFinitelyGenerated := by
  apply Nat.pow_right_injective hp.out.two_le
  dsimp only
  rw [← (hG.prod hH).index_closedPowerSubgroup, closedPowerSubgroup_prod, Subgroup.index_prod,
    hG.index_closedPowerSubgroup, hH.index_closedPowerSubgroup, pow_add]

/-- A finite indexed product of uniform pro-`p` groups is uniform. -/
theorem IsUniform.pi {ι : Type*} [Finite ι] {F : ι → Type*}
    [∀ i, Group (F i)] [∀ i, TopologicalSpace (F i)] [∀ i, IsTopologicalGroup (F i)]
    (hF : ∀ i, IsUniform p (F i)) : IsUniform p (∀ i, F i) where
  isProP := IsProP.pi fun i ↦ (hF i).isProP
  isTopologicallyFinitelyGenerated :=
    IsTopologicallyFinitelyGenerated.pi fun i ↦ (hF i).isTopologicallyFinitelyGenerated
  isMulTorsionFree :=
    have := fun i ↦ (hF i).isMulTorsionFree
    inferInstance
  isPowerful := IsPowerful.pi fun i ↦ (hF i).isPowerful

/-- The dimension of a finite indexed product of uniform pro-`p` groups is the sum of their
dimensions. -/
theorem IsUniform.topologicalGeneratorRankNat_pi [hp : Fact p.Prime] {ι : Type*} [Fintype ι]
    {F : ι → Type*} [∀ i, Group (F i)] [∀ i, TopologicalSpace (F i)]
    [∀ i, IsTopologicalGroup (F i)] [∀ i, CompactSpace (F i)]
    [∀ i, TotallyDisconnectedSpace (F i)] (hF : ∀ i, IsUniform p (F i)) :
    topologicalGeneratorRankNat (∀ i, F i)
        (IsTopologicallyFinitelyGenerated.pi fun i ↦ (hF i).isTopologicallyFinitelyGenerated) =
      ∑ i, topologicalGeneratorRankNat (F i) (hF i).isTopologicallyFinitelyGenerated := by
  apply Nat.pow_right_injective hp.out.two_le
  dsimp only
  rw [← (IsUniform.pi hF).index_closedPowerSubgroup, closedPowerSubgroup_pi, Subgroup.index_pi',
    Finset.prod_congr rfl fun i _ ↦ (hF i).index_closedPowerSubgroup,
    Finset.prod_pow_eq_pow_sum]

/-- The top subgroup is uniform exactly when the group is. -/
@[simp]
theorem isUniform_top_iff : IsUniform p (⊤ : Subgroup G) ↔ IsUniform p G :=
  isUniform_congr
    { Subgroup.topEquiv (G := G) with
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := continuous_induced_rng.mpr continuous_id }

/-- A subgroup `K ≤ H` is uniform as a subgroup of `H` exactly when it is uniform as a subgroup of
the ambient group. -/
theorem isUniform_subgroupOf_iff {H K : Subgroup G} (hKH : K ≤ H) :
    IsUniform p (K.subgroupOf H) ↔ IsUniform p K :=
  isUniform_congr (Subgroup.subgroupOfContinuousMulEquivOfLe hKH)

/-- A subgroup `K` of a subgroup `H` is uniform exactly when its image in the ambient group is
uniform. -/
@[simp]
theorem isUniform_map_subtype_iff {H : Subgroup G} {K : Subgroup H} :
    IsUniform p (K.map H.subtype) ↔ IsUniform p K := by
  rw [← isUniform_subgroupOf_iff (Subgroup.map_subtype_le K), Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective]

end Closure

section PowerSubgroups

variable [hp : Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **The canonical power subgroups of a uniform group are uniform**: every term
`λ_k = G^{p^k}` (`TauCeti.IsPowerful.pLowerCentralSeries_eq_closedPowerSubgroup`) of the lower
`p`-series of a uniform group is uniform. It is open, hence topologically finitely generated, and
powerful by `TauCeti.IsPowerful.to_pLowerCentralSeries`. -/
theorem IsUniform.to_pLowerCentralSeries (hG : IsUniform p G) (k : ℕ) :
    IsUniform p (pLowerCentralSeries p G k) where
  isProP := hG.isProP.subgroup _
  isTopologicallyFinitelyGenerated := hG.isTopologicallyFinitelyGenerated.of_openSubgroup
    ⟨pLowerCentralSeries p G k, hG.isTopologicallyFinitelyGenerated.isOpen_pLowerCentralSeries
      hp.out k⟩
  isMulTorsionFree :=
    have := hG.isMulTorsionFree
    Function.Injective.isMulTorsionFree (pLowerCentralSeries p G k).subtype
      (pLowerCentralSeries p G k).subtype_injective
  isPowerful := hG.isPowerful.to_pLowerCentralSeries hp.out hG.isProP
    hG.isTopologicallyFinitelyGenerated k

/-- **The closed power subgroups `G^{p^n}` of a uniform group are uniform**: they are the terms of
the lower `p`-series (`TauCeti.IsPowerful.pLowerCentralSeries_eq_closedPowerSubgroup`), which are
uniform by `TauCeti.IsUniform.to_pLowerCentralSeries`. -/
theorem IsUniform.to_closedPowerSubgroup_pow (hG : IsUniform p G) (n : ℕ) :
    IsUniform p (closedPowerSubgroup (p ^ n) G) :=
  hG.isPowerful.pLowerCentralSeries_eq_closedPowerSubgroup hp.out hG.isProP
    hG.isTopologicallyFinitelyGenerated n ▸ hG.to_pLowerCentralSeries n

/-! ### Constant indices along the lower `p`-series -/

/-- **The `p`-power operator of a uniform group is bijective**: `π` maps `gr_k(G)` bijectively onto
`gr_{k+1}(G)` in every degree. -/
theorem IsUniform.gradedPow_bijective (hG : IsUniform p G) (k : ℕ) :
    Function.Bijective (gradedPow p G k) :=
  have := hG.isMulTorsionFree
  ⟨hG.isPowerful.gradedPow_injective hp.out hG.isProP hG.isTopologicallyFinitelyGenerated k,
    hG.isPowerful.gradedPow_surjective hp.out
      (hG.isTopologicallyFinitelyGenerated.isOpen_pLowerCentralSeries hp.out _)⟩

/-- **The iterated `p`-power operator of a uniform group is bijective**: `π^k` maps `gr_0(G)`
bijectively onto `gr_k(G)` for every `k`. -/
theorem IsUniform.gradedPowIter_bijective (hG : IsUniform p G) (k : ℕ) :
    Function.Bijective (gradedPowIter p G k) := by
  induction k with
  | zero => exact (funext gradedPowIter_zero : gradedPowIter p G 0 = id) ▸ Function.bijective_id
  | succ k ih =>
    exact (funext (gradedPowIter_succ k) : gradedPowIter p G (k + 1) = _) ▸
      (hG.gradedPow_bijective k).comp ih

/-- In a uniform group, taking the `p`-th power advances membership in the lower
`p`-series by exactly one term. -/
theorem IsUniform.pow_mem_pLowerCentralSeries_succ_iff (hG : IsUniform p G)
    {n : ℕ} {x : G} :
    x ^ p ∈ pLowerCentralSeries p G (n + 1) ↔ x ∈ pLowerCentralSeries p G n := by
  refine ⟨?_, pow_mem_pLowerCentralSeries⟩
  induction n with
  | zero => exact fun _ ↦ mem_pLowerCentralSeries_zero p x
  | succ n ih =>
    intro hx
    have hx' := ih (pLowerCentralSeries_succ_le _ hx)
    let x' : pLowerCentralSeries p G n := ⟨x, hx'⟩
    have hz : gradedPow p G n (gradedMk p G n x') = 0 := by
      rw [gradedPow_gradedMk, gradedMk_eq_zero_iff]
      exact hx
    exact gradedMk_eq_zero_iff.mp ((hG.gradedPow_bijective n).injective
      (hz.trans (gradedPow_zero (p := p) (G := G) (k := n)).symm))

/-- The `p`-th power map on a uniform group is injective. -/
theorem IsUniform.pow_injective (hG : IsUniform p G) : Function.Injective (fun x : G ↦ x ^ p) := by
  intro x y hxy
  suffices ∀ n, x⁻¹ * y ∈ pLowerCentralSeries p G n by
    exact inv_mul_eq_one.mp (Subgroup.mem_bot.mp
      (hG.isProP.iInf_pLowerCentralSeries_eq_bot hp.out ▸ Subgroup.mem_iInf.mpr this))
  intro n
  induction n with
  | zero => exact mem_pLowerCentralSeries_zero p _
  | succ n ih =>
    let w : pLowerCentralSeries p G n := ⟨x⁻¹ * y, ih⟩
    have he : (x * (w : G)) ^ p = x ^ p := by simpa [w] using hxy.symm
    have hm := hG.isPowerful.mk_mul_pow hp.out
      (hG.isTopologicallyFinitelyGenerated.isOpen_pLowerCentralSeries hp.out _) x w.property
    rw [he] at hm
    simp only [← QuotientGroup.mk'_apply, map_mul, left_eq_mul] at hm
    have hw : (w : G) ^ p ∈ pLowerCentralSeries p G (n + 1 + 1) :=
      (QuotientGroup.eq_one_iff _).mp (by simpa [QuotientGroup.mk'_apply] using hm)
    exact hG.pow_mem_pLowerCentralSeries_succ_iff.mp hw

/-- The `p`-th power map gives a homeomorphism between consecutive terms of the lower
`p`-series of a uniform group. -/
noncomputable def IsUniform.powHomeomorph (hG : IsUniform p G) (n : ℕ) :
    pLowerCentralSeries p G n ≃ₜ pLowerCentralSeries p G (n + 1) := by
  let f (x : pLowerCentralSeries p G n) : pLowerCentralSeries p G (n + 1) :=
    ⟨(x : G) ^ p, pow_mem_pLowerCentralSeries x.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h ↦ Subtype.ext (hG.pow_injective (congrArg Subtype.val h)), ?_⟩
    intro x
    have hx : ((1 : G) ^ p)⁻¹ * x ∈ pLowerCentralSeries p G (n + 1) := by
      simpa only [one_pow, inv_one, one_mul] using x.property
    obtain ⟨y, hy, hyx⟩ := hG.isPowerful.exists_pow_eq_of_inv_mul_mem_pLowerCentralSeries_succ
      hp.out hG.isProP hG.isTopologicallyFinitelyGenerated hx
    exact ⟨⟨y, by simpa only [inv_one, one_mul] using hy⟩, Subtype.ext hyx⟩
  letI : CompactSpace (pLowerCentralSeries p G n) :=
    isCompact_iff_compactSpace.mp (isClosed_pLowerCentralSeries n).isCompact
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((continuous_subtypeVal.pow p).subtype_mk _)

@[simp]
theorem IsUniform.coe_powHomeomorph_apply (hG : IsUniform p G) (n : ℕ)
    (x : pLowerCentralSeries p G n) : (hG.powHomeomorph n x : G) = (x : G) ^ p :=
  (rfl)

/-- The inverse of the power homeomorphism takes the `p`-th root in the preceding term. -/
@[simp]
theorem IsUniform.coe_powHomeomorph_symm_apply_pow (hG : IsUniform p G) (n : ℕ)
    (x : pLowerCentralSeries p G (n + 1)) : ((hG.powHomeomorph n).symm x : G) ^ p = x := by
  rw [← hG.coe_powHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- **The successive indices of the lower `p`-series of a uniform group are all `p ^ d`**:
`[λ_k : λ_{k+1}] = p ^ d` for every `k`, where `d` is the dimension. -/
theorem IsUniform.relIndex_pLowerCentralSeries (hG : IsUniform p G) (k : ℕ) :
    (pLowerCentralSeries p G (k + 1)).relIndex (pLowerCentralSeries p G k) =
      p ^ topologicalGeneratorRankNat G hG.isTopologicallyFinitelyGenerated := by
  induction k with
  | zero =>
    rw [pLowerCentralSeries_zero, Subgroup.relIndex_top_right,
      ← hG.isPowerful.closedPowerSubgroup_eq_pLowerCentralSeries_one, hG.index_closedPowerSubgroup]
  | succ k ih =>
    rw [← ih, ← natCard_gradedPiece, ← natCard_gradedPiece]
    exact (Nat.card_congr (Equiv.ofBijective _ (hG.gradedPow_bijective k))).symm

/-- **The index of `λ_k` in a uniform group** is `p ^ (d * k)`, where `d` is the dimension. -/
theorem IsUniform.index_pLowerCentralSeries (hG : IsUniform p G) (k : ℕ) :
    (pLowerCentralSeries p G k).index =
      p ^ (topologicalGeneratorRankNat G hG.isTopologicallyFinitelyGenerated * k) := by
  induction k with
  | zero => rw [pLowerCentralSeries_zero, Subgroup.index_top, mul_zero, pow_zero]
  | succ k ih =>
    rw [← Subgroup.relIndex_mul_index (pLowerCentralSeries_succ_le k),
      hG.relIndex_pLowerCentralSeries, ih, ← pow_add, mul_add_one, add_comm]

/-- **The index of `G^{p^k}` in a uniform group** is `p ^ (d * k)`, where `d` is the dimension:
`G^{p^k}` is the term `λ_k` of the lower `p`-series. -/
theorem IsUniform.index_closedPowerSubgroup_pow (hG : IsUniform p G) (k : ℕ) :
    (closedPowerSubgroup (p ^ k) G).index =
      p ^ (topologicalGeneratorRankNat G hG.isTopologicallyFinitelyGenerated * k) := by
  rw [← hG.isPowerful.pLowerCentralSeries_eq_closedPowerSubgroup hp.out hG.isProP
    hG.isTopologicallyFinitelyGenerated, hG.index_pLowerCentralSeries]

/-- Every term `λ_k(G)` of the lower `p`-series of a uniform pro-`p` group `G` has the same
dimension as `G`. -/
theorem IsUniform.topologicalGeneratorRankNat_pLowerCentralSeries (hU : IsUniform p G) (k : ℕ) :
    topologicalGeneratorRankNat (pLowerCentralSeries p G k)
        (hU.to_pLowerCentralSeries k).isTopologicallyFinitelyGenerated =
      topologicalGeneratorRankNat G hU.isTopologicallyFinitelyGenerated := by
  apply Nat.pow_right_injective hp.out.two_le
  dsimp only
  have hmap := hU.isPowerful.map_subtype_pLowerCentralSeries_pLowerCentralSeries hp.out hU.isProP
    hU.isTopologicallyFinitelyGenerated k
  have hrel : (pLowerCentralSeries p (pLowerCentralSeries p G k) 1).index =
      (pLowerCentralSeries p G (k + 1)).relIndex (pLowerCentralSeries p G k) := by
    have h := Subgroup.relIndex_map_map_of_injective
      (pLowerCentralSeries p (pLowerCentralSeries p G k) 1) ⊤
      (Subgroup.subtype_injective (pLowerCentralSeries p G k))
    rw [Subgroup.relIndex_top_right, Subgroup.map_top, Subgroup.subtype_range, hmap 1] at h
    exact h.symm
  have hU_k := hU.to_pLowerCentralSeries k
  rw [← hU_k.index_closedPowerSubgroup,
    hU_k.isPowerful.closedPowerSubgroup_eq_pLowerCentralSeries_one, hrel,
    hU.relIndex_pLowerCentralSeries]

/-- Every canonical closed power subgroup `G^{p^k}` of a uniform pro-`p` group `G` has the same
dimension as `G`. -/
theorem IsUniform.topologicalGeneratorRankNat_closedPowerSubgroup_pow (hU : IsUniform p G)
    (k : ℕ) :
    topologicalGeneratorRankNat (closedPowerSubgroup (p ^ k) G)
        (hU.to_closedPowerSubgroup_pow k).isTopologicallyFinitelyGenerated =
      topologicalGeneratorRankNat G hU.isTopologicallyFinitelyGenerated := by
  have h (H : Subgroup G) (hH : IsTopologicallyFinitelyGenerated H)
      (heq : H = pLowerCentralSeries p G k) :
      topologicalGeneratorRankNat H hH =
        topologicalGeneratorRankNat G hU.isTopologicallyFinitelyGenerated := by
    subst heq
    exact hU.topologicalGeneratorRankNat_pLowerCentralSeries k
  exact h _ _ (hU.isPowerful.pLowerCentralSeries_eq_closedPowerSubgroup hp.out hU.isProP
    hU.isTopologicallyFinitelyGenerated k).symm

/-- **Uniformity is powerfulness with constant indices along the lower `p`-series**
(Dixon–du Sautoy–Mann–Segal, Theorem 4.5): a topologically finitely generated pro-`p` group is
uniform exactly when it is powerful and every successive index `[λ_k : λ_{k+1}]` equals `[G : λ_1]`.
This is the definition of uniform groups used by Dixon–du Sautoy–Mann–Segal (Definition 4.1). -/
theorem IsProP.isUniform_iff_isPowerful_and_relIndex_eq (hP : IsProP p G)
    (hfg : IsTopologicallyFinitelyGenerated G) :
    IsUniform p G ↔ IsPowerful p G ∧ ∀ k, (pLowerCentralSeries p G (k + 1)).relIndex
      (pLowerCentralSeries p G k) = (pLowerCentralSeries p G 1).index := by
  refine ⟨fun hG ↦ ⟨hG.isPowerful, fun k ↦ ?_⟩, fun ⟨hpow, hidx⟩ ↦ ⟨hP, hfg, ?_, hpow⟩⟩
  · rw [hG.relIndex_pLowerCentralSeries,
      ← hG.isPowerful.closedPowerSubgroup_eq_pLowerCentralSeries_one, hG.index_closedPowerSubgroup]
  · -- Constant indices make the surjections `π` between the finite graded pieces bijective.
    refine hP.isMulTorsionFree_of_gradedPow_injective hp.out fun k ↦ ?_
    have := hfg.finite_gradedPiece hp.out k
    refine ((hpow.gradedPow_surjective hp.out (hfg.isOpen_pLowerCentralSeries hp.out _))
      |>.bijective_of_nat_card_le ?_).1
    rw [natCard_gradedPiece, natCard_gradedPiece, hidx, hidx]

/-! ### Uniform terms of the lower `p`-series of a powerful group -/

/-- **A powerful group is virtually uniform**: in a topologically finitely generated powerful
pro-`p` group, the term `λ_k` of the lower `p`-series is uniform for every large enough `k`
(Dixon–du Sautoy–Mann–Segal, Theorem 4.2). -/
theorem IsPowerful.eventually_isUniform_pLowerCentralSeries (hG : IsPowerful p G)
    (hP : IsProP p G) (hfg : IsTopologicallyFinitelyGenerated G) :
    ∀ᶠ k in Filter.atTop, IsUniform p (pLowerCentralSeries p G k) := by
  let a : ℕ → ℕ := fun k ↦
    (pLowerCentralSeries p G (k + 1)).relIndex (pLowerCentralSeries p G k)
  have ha : Antitone a :=
    antitone_nat_of_succ_le fun k ↦ hG.relIndex_pLowerCentralSeries_succ_le hp.out hfg k
  -- The successive indices `[λ_k : λ_{k+1}]` are non-increasing, so they are constant from a
  -- point where they attain their minimum; from there on `λ_k` is powerful with constant indices.
  have hconst : ∀ k ≥ Function.argmin a, a k = a (Function.argmin a) := fun k hk ↦
    le_antisymm (ha hk) (Function.argmin_le a k)
  refine Filter.eventually_atTop.mpr ⟨Function.argmin a, fun k hk ↦ ?_⟩
  have hmap := hG.map_subtype_pLowerCentralSeries_pLowerCentralSeries hp.out hP hfg k
  refine ((hP.subgroup _).isUniform_iff_isPowerful_and_relIndex_eq
    (hfg.of_openSubgroup ⟨_, hfg.isOpen_pLowerCentralSeries hp.out k⟩)).mpr
    ⟨hG.to_pLowerCentralSeries hp.out hP hfg k, fun j ↦ ?_⟩
  rw [← Subgroup.relIndex_top_right, ← pLowerCentralSeries_zero,
    ← Subgroup.relIndex_map_map_of_injective _ _ (Subgroup.subtype_injective _),
    ← Subgroup.relIndex_map_map_of_injective _ _ (Subgroup.subtype_injective _),
    hmap, hmap, hmap, hmap]
  exact (hconst (k + j) (by omega)).trans (hconst (k + 0) (by omega)).symm

end PowerSubgroups

section Dimension

/-! ### The dimension of an open uniform subgroup -/

variable [hp : Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- **Open uniform subgroups inside a neighbourhood of the identity.** If an open subgroup `U` of a
compact totally disconnected group is a topologically finitely generated powerful pro-`p` group,
then every neighbourhood `S` of the identity contains a term `λ_k` of the lower `p`-series of `U`
that is open and uniform as a subgroup of the ambient group. -/
theorem IsPowerful.exists_isUniform_map_pLowerCentralSeries_subset {U : Subgroup G}
    (hU : IsPowerful p U) (hUo : IsOpen (U : Set G)) (hP : IsProP p U)
    (hfg : IsTopologicallyFinitelyGenerated U) {S : Set G} (hS : S ∈ nhds (1 : G)) :
    ∃ k, IsOpen ((pLowerCentralSeries p U k).map U.subtype : Set G) ∧
      IsUniform p ((pLowerCentralSeries p U k).map U.subtype) ∧
      ((pLowerCentralSeries p U k).map U.subtype : Set G) ⊆ S := by
  have : CompactSpace U :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen U hUo).isCompact
  obtain ⟨k, hk, hkS⟩ := ((hU.eventually_isUniform_pLowerCentralSeries hP hfg).and
    ((hP.hasAntitoneBasis_nhds_one_pLowerCentralSeries hfg hp.out).eventually_subset
      (continuous_subtypeVal.continuousAt.preimage_mem_nhds hS))).exists
  refine ⟨k, ?_, isUniform_map_subtype_iff.mpr hk, ?_⟩
  · rw [Subgroup.coe_map]
    exact hUo.isOpenMap_subtypeVal _ (hfg.isOpen_pLowerCentralSeries hp.out k)
  · rintro _ ⟨x, hx, rfl⟩
    exact hkS hx

/-- **An open uniform subgroup of a uniform group has the same dimension.** -/
theorem IsUniform.topologicalGeneratorRankNat_subgroup_eq (hG : IsUniform p G) {W : Subgroup G}
    (hWo : IsOpen (W : Set G)) (hW : IsUniform p W) :
    topologicalGeneratorRankNat W hW.isTopologicallyFinitelyGenerated =
      topologicalGeneratorRankNat G hG.isTopologicallyFinitelyGenerated := by
  -- The dimension is the exponential growth rate of the indices `[G : G^{p^k}] = p ^ (d * k)`,
  -- and `G^{p^{m+k}} ≤ W^{p^k} ≤ G^{p^k}` once `G^{p^m} ≤ W`.
  have hWc := Subgroup.isClosed_of_isOpen W hWo
  have : CompactSpace W := isCompact_iff_compactSpace.mp hWc.isCompact
  have : Finite (G ⧸ W) := Subgroup.quotient_finite_of_isOpen W hWo
  have hWi : 0 < W.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  obtain ⟨m, hm⟩ := (hG.isProP.hasAntitoneBasis_nhds_one_pLowerCentralSeries
    hG.isTopologicallyFinitelyGenerated hp.out).mem_iff.mp (hWo.mem_nhds W.one_mem)
  -- `W^{p^k}`, as a subgroup of `G`, has index `p ^ (dim W * k) * [G : W]`.
  have hidx (k : ℕ) : ((closedPowerSubgroup (p ^ k) W).map W.subtype).index =
      p ^ (topologicalGeneratorRankNat W hW.isTopologicallyFinitelyGenerated * k) * W.index := by
    rw [Subgroup.index_map_subtype, hW.index_closedPowerSubgroup_pow]
  refine le_antisymm (Nat.le_of_forall_pow_mul_le_mul_pow hp.out.one_lt
    (C := p ^ (topologicalGeneratorRankNat G hG.isTopologicallyFinitelyGenerated * m)) fun k ↦ ?_)
    (Nat.le_of_forall_pow_mul_le_mul_pow hp.out.one_lt (C := W.index) fun k ↦ ?_)
  · -- `G^{p^{m+k}} ≤ W^{p^k}`, since every `p^m`-th power lies in `λ_m ≤ W`.
    have hle : closedPowerSubgroup (p ^ m * p ^ k) G ≤
        (closedPowerSubgroup (p ^ k) W).map W.subtype :=
      closedPowerSubgroup_mul_le_map_subtype_closedPowerSubgroup hWc fun g ↦ hm (by
        simpa using pow_pow_mem_pLowerCentralSeries (mem_pLowerCentralSeries_zero p g) m)
    rw [← pow_add] at hle
    have := Nat.le_of_dvd (by rw [hG.index_closedPowerSubgroup_pow]; exact pow_pos hp.out.pos _)
      (Subgroup.index_dvd_of_le hle)
    rw [hidx, hG.index_closedPowerSubgroup_pow, mul_add, pow_add] at this
    exact (Nat.le_mul_of_pos_right _ hWi).trans this
  · -- `W^{p^k} ≤ G^{p^k}`.
    have := Nat.le_of_dvd (by rw [hidx]; exact Nat.mul_pos (pow_pos hp.out.pos _) hWi)
      (Subgroup.index_dvd_of_le
        (W.subtype.map_closedPowerSubgroup_le (n := p ^ k) continuous_subtypeVal))
    rw [hidx, hG.index_closedPowerSubgroup_pow] at this
    exact this.trans_eq (mul_comm _ _)

/-- **A uniform subgroup has the dimension of each open uniform subgroup it contains.** -/
theorem IsUniform.topologicalGeneratorRankNat_eq_of_le {V W : Subgroup G} (hWV : W ≤ V)
    (hWo : IsOpen (W : Set G)) (hV : IsUniform p V) (hW : IsUniform p W) :
    topologicalGeneratorRankNat W hW.isTopologicallyFinitelyGenerated =
      topologicalGeneratorRankNat V hV.isTopologicallyFinitelyGenerated := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp
    (Subgroup.isClosed_of_isOpen V (Subgroup.isOpen_mono hWV hWo)).isCompact
  have e := Subgroup.subgroupOfContinuousMulEquivOfLe hWV
  exact (topologicalGeneratorRankNat_congr e _).symm.trans
    (hV.topologicalGeneratorRankNat_subgroup_eq (Subgroup.subgroupOf_isOpen V W hWo)
      ((isUniform_subgroupOf_iff hWV).mpr hW))

/-- **Two open uniform subgroups have the same dimension.** -/
theorem IsUniform.topologicalGeneratorRankNat_eq_of_isOpen {U V : Subgroup G} (hU : IsUniform p U)
    (hUo : IsOpen (U : Set G)) (hVo : IsOpen (V : Set G)) (hV : IsUniform p V) :
    topologicalGeneratorRankNat U hU.isTopologicallyFinitelyGenerated =
      topologicalGeneratorRankNat V hV.isTopologicallyFinitelyGenerated := by
  -- A term `λ_k(U)` of the lower `p`-series of `U` with large `k` is an open uniform subgroup of
  -- `G` contained in both.
  obtain ⟨k, hTo, hT, hTV⟩ := hU.isPowerful.exists_isUniform_map_pLowerCentralSeries_subset hUo
    hU.isProP hU.isTopologicallyFinitelyGenerated (hVo.mem_nhds V.one_mem)
  exact (hU.topologicalGeneratorRankNat_eq_of_le (Subgroup.map_subtype_le _) hTo hT).symm.trans
    (hV.topologicalGeneratorRankNat_eq_of_le hTV hTo hT)

end Dimension

/-! ### Commutative uniform pro-`p` groups -/

section PadicInt

variable (p) [hp : Fact p.Prime]

/-- **`ℤ_p ^ X` is uniform** for finite `X`, of dimension `#X` by
`TauCeti.topologicalGeneratorRankNat_multiplicative_pi_padicInt`. -/
theorem isUniform_multiplicative_pi_padicInt (X : Type*) [Finite X] :
    IsUniform p (Multiplicative (X → ℤ_[p])) where
  isProP := isProP_multiplicative_pi_padicInt p X
  isTopologicallyFinitelyGenerated :=
    isTopologicallyFinitelyGenerated_multiplicative_pi_padicInt p X
  isMulTorsionFree := inferInstance
  isPowerful := isPowerful_of_isMulCommutative

/-- **`ℤ_p` is uniform**, of dimension `1` by
`TauCeti.topologicalGeneratorRankNat_multiplicative_padicInt`. -/
theorem isUniform_multiplicative_padicInt : IsUniform p (Multiplicative ℤ_[p]) where
  isProP := isProP_multiplicative_padicInt p
  isTopologicallyFinitelyGenerated := isTopologicallyFinitelyGenerated_multiplicative_padicInt p
  isMulTorsionFree := inferInstance
  isPowerful := isPowerful_of_isMulCommutative

end PadicInt

section Commutative

variable [Fact p.Prime] {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [TotallyDisconnectedSpace A]

/-- **A commutative uniform group is `ℤ_p ^ d`**, where `d` is its dimension: this is the
structure theorem for torsion-free topologically finitely generated abelian pro-`p` groups. -/
theorem IsUniform.nonempty_continuousMulEquiv_pi_padicInt (hA : IsUniform p A) :
    Nonempty (A ≃ₜ* Multiplicative
      (Fin (topologicalGeneratorRankNat A hA.isTopologicallyFinitelyGenerated) → ℤ_[p])) := by
  have := hA.isMulTorsionFree
  obtain ⟨r, ⟨e⟩⟩ := hA.isProP.exists_continuousMulEquiv_pi_padicInt
    hA.isTopologicallyFinitelyGenerated
  have hr : topologicalGeneratorRankNat A hA.isTopologicallyFinitelyGenerated = r := by
    rw [topologicalGeneratorRankNat_congr e, topologicalGeneratorRankNat_multiplicative_pi_padicInt,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hr]
  exact ⟨e⟩

/-- **The commutative uniform groups are exactly the groups `ℤ_p ^ d`.** -/
theorem isUniform_iff_exists_continuousMulEquiv_pi_padicInt :
    IsUniform p A ↔ ∃ d : ℕ, Nonempty (A ≃ₜ* Multiplicative (Fin d → ℤ_[p])) :=
  ⟨fun hA ↦ ⟨_, hA.nonempty_continuousMulEquiv_pi_padicInt⟩, fun ⟨d, ⟨e⟩⟩ ↦
    (isUniform_multiplicative_pi_padicInt p (Fin d)).of_equiv e.symm⟩

end Commutative

/-! ### Concrete examples and counterexamples -/

section Examples

variable (p) [hp : Fact p.Prime]

/-- **`ℤ/p` is not uniform**, for any group topology: the class of `1` is a nontrivial element of
order `p`. Being commutative, `ℤ/p` is nevertheless powerful, by
`TauCeti.isPowerful_of_isMulCommutative`. -/
theorem not_isUniform_multiplicative_zmod [TopologicalSpace (Multiplicative (ZMod p))]
    [IsTopologicalGroup (Multiplicative (ZMod p))] : ¬ IsUniform p (Multiplicative (ZMod p)) := by
  intro hG
  have := hG.isMulTorsionFree
  have h : (ofAdd (1 : ZMod p)) ^ p = 1 ^ p := by
    rw [one_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero]
  have h1 := eq_of_pow_eq_pow_of_commute (Fact.out : p.Prime).ne_zero (Commute.one_right _) h
  exact one_ne_zero (ofAdd_eq_one.mp h1)

/-- The index `[ℤ/p : λ_1(ℤ/p)]` is `p`. -/
theorem index_pLowerCentralSeries_one_multiplicative_zmod :
    (pLowerCentralSeries p (Multiplicative (ZMod p)) 1).index = p := by
  rw [pLowerCentralSeries_one_eq_proPFrattini hp.out, proPFrattini_multiplicative_zmod_eq_bot,
    Subgroup.index_bot, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Every higher successive lower-`p`-series relative index `[λ_{k+1} : λ_{k+2}]` of `ℤ/p` is `1`,
so the lower-`p`-series indices of `ℤ/p` are `p, 1, 1, …`. -/
theorem relIndex_pLowerCentralSeries_multiplicative_zmod (k : ℕ) :
    (pLowerCentralSeries p (Multiplicative (ZMod p)) (k + 2)).relIndex
      (pLowerCentralSeries p (Multiplicative (ZMod p)) (k + 1)) = 1 := by
  have h1 : pLowerCentralSeries p (Multiplicative (ZMod p)) 1 = ⊥ :=
    (pLowerCentralSeries_one_eq_proPFrattini hp.out).trans
      (proPFrattini_multiplicative_zmod_eq_bot p)
  have hbot : ∀ m, 1 ≤ m → pLowerCentralSeries p (Multiplicative (ZMod p)) m = ⊥ := fun m hm ↦
    le_bot_iff.mp ((pLowerCentralSeries_antitone hm).trans h1.le)
  rw [Subgroup.relIndex, hbot (k + 2) (by omega), hbot (k + 1) (by omega),
    Subgroup.bot_subgroupOf, Subgroup.index_bot, Nat.card_unique]

end Examples

end TauCeti
