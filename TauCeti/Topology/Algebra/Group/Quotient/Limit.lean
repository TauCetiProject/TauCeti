/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Algebra.Group.Cocompact
import TauCeti.Topology.Compactness.Compact.Directed

/-!
# A group as the projective limit of its quotients by compact subgroups

Let `K i` be a family of closed subgroups of a topological group `G`, at least one of them compact.
The map `g ↦ (g K i)ᵢ` from `G` to the product of the coset spaces `G ⧸ K i` is proper, because its
composite with the projection to one factor `G ⧸ K i₀` with `K i₀` compact is. If the `K i` have
trivial intersection it is therefore a closed embedding. If the family is directed downwards, its
range is the set of compatible families: those `y` for which `y j` is sent to `y i` by
`G ⧸ K j → G ⧸ K i` whenever `K j ≤ K i`.

So a Hausdorff group `G` is the projective limit of the quotients `G ⧸ K i` by a directed family of
compact subgroups with trivial intersection. This is how a compactly generated locally compact
abelian group is approximated by elementary groups, and a compact group by Lie groups. The group
need be neither commutative nor locally compact, and the subgroups need not be normal: the
statements concern coset spaces.

## Main results

* `QuotientGroup.isProperMap_pi_mk`: the map `G → ∀ i, G ⧸ K i` is proper.
* `QuotientGroup.isClosedEmbedding_pi_mk`: it is a closed embedding if the `K i` have trivial
  intersection.
* `QuotientGroup.exists_forall_mk_eq_of_directed`, `QuotientGroup.range_pi_mk_of_directed`: its
  range is the set of compatible families if the `K i` are directed downwards.
* `TauCeti.exists_forall_quotientGroupMk_eq`: compatibility can also be stated in terms of coset
  representatives over a codirected index order.
* `QuotientGroup.exists_subset_of_mem_nhds_one_of_directed`: every neighbourhood of `1` contains
  some `K i` if the family is directed downwards and has trivial intersection.
* `QuotientGroup.isClosedEmbedding_pi_mk_of_directed`: the two statements for a directed family of
  compact subgroups of a Hausdorff group.

## References

* E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis I*, 2nd ed., Springer (1979).
* S. A. Morris, *Pontryagin Duality and the Structure of Locally Compact Abelian Groups*, Cambridge
  University Press (1977).
-/

public section

open Set Topology

namespace QuotientGroup

variable {ι G : Type*} [Group G] [TopologicalSpace G] {K : ι → Subgroup G} {i₀ : ι}

/-- **Compatible cosets come from a group element.** Let `K` be a family of closed subgroups,
directed downwards, at least one of them compact. A family of cosets `y i ∈ G ⧸ K i` such that `y j`
is sent to `y i` whenever `K j ≤ K i` is the family of cosets of some element of `G`. -/
@[to_additive /-- **Compatible cosets come from a group element.** Let `K` be a family of closed
additive subgroups, directed downwards, at least one of them compact. A family of cosets
`y i ∈ G ⧸ K i` such that `y j` is sent to `y i` whenever `K j ≤ K i` is the family of cosets of
some element of `G`. -/]
theorem exists_forall_mk_eq_of_directed [SeparatelyContinuousMul G] (hdir : Directed (· ≥ ·) K)
    (hclosed : ∀ i, IsClosed (K i : Set G)) (hcomp : IsCompact (K i₀ : Set G))
    (y : ∀ i, G ⧸ K i)
    (hy : ∀ i j (h : K j ≤ K i), Subgroup.quotientMapOfLE h (y j) = y i) :
    ∃ g : G, ∀ i, (g : G ⧸ K i) = y i := by
  have : Nonempty ι := ⟨i₀⟩
  -- The cosets `y i`, as subsets of `G`, are closed and directed, and `y i₀` is compact.
  let F (i : ι) : Set G := QuotientGroup.mk ⁻¹' {y i}
  have hFcl (i : ι) : IsClosed (F i) := by
    have : T1Space (G ⧸ K i) := QuotientGroup.t1Space_iff.mpr (hclosed i)
    exact isClosed_singleton.preimage QuotientGroup.continuous_mk
  have hFcomp : IsCompact (F i₀) := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (y i₀)
    convert (Homeomorph.mulLeft g⁻¹).isCompact_preimage.2 hcomp using 1
    ext x
    simp [F, ← hg, eq_comm (a := (x : G ⧸ K i₀)), QuotientGroup.eq]
  have hFmono {i j : ι} (h : K j ≤ K i) : F j ⊆ F i := fun g (hg : (g : G ⧸ K j) = y j) ↦ by
    simp [F, ← hy i j h, ← hg]
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun i ↦ F i ∩ F i₀)
    (fun i j ↦ let ⟨k, hki, hkj⟩ := hdir i j
      ⟨k, inter_subset_inter_left _ (hFmono hki), inter_subset_inter_left _ (hFmono hkj)⟩)
    (fun i ↦ by
      obtain ⟨k, hki, hk₀⟩ := hdir i i₀
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (y k)
      exact ⟨g, hFmono hki hg, hFmono hk₀ hg⟩)
    (fun i ↦ hFcomp.inter_left (hFcl i)) (fun i ↦ (hFcl i).inter (hFcl i₀))
  exact ⟨g, fun i ↦ (mem_iInter.1 hg i).1⟩

/-- The families of cosets of the elements of `G` are the compatible ones, for a family of closed
subgroups which is directed downwards and has a compact member. -/
@[to_additive /-- The families of cosets of the elements of `G` are the compatible ones, for a
family of closed additive subgroups which is directed downwards and has a compact member. -/]
theorem range_pi_mk_of_directed [SeparatelyContinuousMul G] (hdir : Directed (· ≥ ·) K)
    (hclosed : ∀ i, IsClosed (K i : Set G)) (hcomp : IsCompact (K i₀ : Set G)) :
    range (fun (g : G) i ↦ (g : G ⧸ K i)) =
      {y | ∀ i j (h : K j ≤ K i), Subgroup.quotientMapOfLE h (y j) = y i} := by
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨g, rfl⟩ i j h
    exact Subgroup.quotientMapOfLE_apply_mk h g
  · obtain ⟨g, hg⟩ := exists_forall_mk_eq_of_directed hdir hclosed hcomp y hy
    exact ⟨g, funext hg⟩

/-- Every neighbourhood of `1` contains a member of a downward directed family of closed subgroups
with trivial intersection if at least one member is compact. -/
@[to_additive /-- Every neighbourhood of `0` contains a member of a downward directed family of
closed additive subgroups with trivial intersection if at least one member is compact. -/]
theorem exists_subset_of_mem_nhds_one_of_directed (hdir : Directed (· ≥ ·) K)
    (hclosed : ∀ i, IsClosed (K i : Set G)) (hcomp : IsCompact (K i₀ : Set G))
    (hinf : ⨅ i, K i = ⊥) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ i, (K i : Set G) ⊆ U := by
  have hdirSet : Directed (· ⊇ ·) (fun i ↦ (K i : Set G)) := fun i j ↦ by
    obtain ⟨k, hki, hkj⟩ := hdir i j
    exact ⟨k, SetLike.coe_subset_coe.mpr hki, SetLike.coe_subset_coe.mpr hkj⟩
  refine hcomp.exists_subset_of_directed (V := fun i ↦ (K i : Set G)) hclosed hdirSet ?_
  rwa [← Subgroup.coe_iInf, hinf, Subgroup.coe_bot, nhdsSet_singleton]

variable [IsTopologicalGroup G]

/-- The map from a topological group to the product of its coset spaces by a family of closed
subgroups is proper if one of the subgroups is compact. -/
@[to_additive /-- The map from a topological additive group to the product of its coset spaces by a
family of closed additive subgroups is proper if one of the subgroups is compact. -/]
theorem isProperMap_pi_mk (hclosed : ∀ i, IsClosed (K i : Set G))
    (hcomp : IsCompact (K i₀ : Set G)) : IsProperMap fun (g : G) i ↦ (g : G ⧸ K i) :=
  have (i : ι) : T2Space (G ⧸ K i) := have := hclosed i; inferInstance
  isProperMap_of_comp_of_t2 (continuous_pi fun _ ↦ QuotientGroup.continuous_mk)
    (continuous_apply i₀) (QuotientGroup.isProperMap_mk_of_isCompact hcomp)

/-- The map from a topological group to the product of its coset spaces by a family of closed
subgroups with trivial intersection is a closed embedding if one of the subgroups is compact. -/
@[to_additive /-- The map from a topological additive group to the product of its coset spaces by a
family of closed additive subgroups with trivial intersection is a closed embedding if one of the
subgroups is compact. -/]
theorem isClosedEmbedding_pi_mk (hclosed : ∀ i, IsClosed (K i : Set G))
    (hcomp : IsCompact (K i₀ : Set G)) (hinf : ⨅ i, K i = ⊥) :
    IsClosedEmbedding fun (g : G) i ↦ (g : G ⧸ K i) := by
  have hproper := isProperMap_pi_mk hclosed hcomp
  refine .of_continuous_injective_isClosedMap hproper.continuous (fun x y h ↦ ?_)
    hproper.isClosedMap
  have hxy : x⁻¹ * y ∈ ⨅ i, K i :=
    Subgroup.mem_iInf.2 fun i ↦ QuotientGroup.eq.1 (congrFun h i)
  rwa [hinf, Subgroup.mem_bot, inv_mul_eq_one] at hxy

/-- **A Hausdorff group is the projective limit of its quotients by compact subgroups.** Let `K` be
a family of compact subgroups of a Hausdorff topological group `G`, directed downwards and with
trivial intersection. Then the map from `G` to the product of the coset spaces `G ⧸ K i` is a closed
embedding, and its range is the set of compatible families. -/
@[to_additive /-- **A Hausdorff additive group is the projective limit of its quotients by compact
subgroups.** Let `K` be a family of compact additive subgroups of a Hausdorff topological additive
group `G`, directed downwards and with trivial intersection. Then the map from `G` to the product of
the coset spaces `G ⧸ K i` is a closed embedding, and its range is the set of compatible
families. -/]
theorem isClosedEmbedding_pi_mk_of_directed [T2Space G] (hdir : Directed (· ≥ ·) K)
    (hcomp : ∀ i, IsCompact (K i : Set G)) (hinf : ⨅ i, K i = ⊥) :
    IsClosedEmbedding (fun (g : G) i ↦ (g : G ⧸ K i)) ∧
      range (fun (g : G) i ↦ (g : G ⧸ K i)) =
        {y | ∀ i j (h : K j ≤ K i), Subgroup.quotientMapOfLE h (y j) = y i} := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · -- For the empty family the hypothesis says that `G` is trivial.
    have : Subsingleton G :=
      Subgroup.subsingleton_iff.1 (subsingleton_of_bot_eq_top (by simp [← hinf]))
    exact ⟨.of_continuous_injective_isClosedMap (by fun_prop) (Function.injective_of_subsingleton _)
      fun s _ ↦ (subsingleton_of_subsingleton (s := _ '' s)).isClosed,
      by ext y; simpa using ⟨1, Subsingleton.elim _ _⟩⟩
  · have hclosed (i : ι) := (hcomp i).isClosed
    exact ⟨isClosedEmbedding_pi_mk hclosed (hcomp i₀) hinf,
      range_pi_mk_of_directed hdir hclosed (hcomp i₀)⟩

end QuotientGroup

namespace TauCeti

variable {ι G : Type*} [Group G] [TopologicalSpace G] [Preorder ι] [IsCodirectedOrder ι]
  {H : ι → Subgroup G}

/-- **Compatible cosets come from a group element.** Let the multiplication of `G` be
separately continuous, and let `H` be a family of closed subgroups of `G` indexed by a codirected
order, at least one of them compact. Then a family of cosets `x i ∈ G ⧸ H i`, such that a
representative of `x i` represents `x j` whenever `i ≤ j`, is realized by an element of `G`. Such a
family of cosets exists only if `H` is monotone. Neither compactness of `G` nor normality of the
subgroups is assumed. -/
theorem exists_forall_quotientGroupMk_eq [SeparatelyContinuousMul G]
    (hclosed : ∀ i, IsClosed (H i : Set G)) {i₀ : ι} (hcomp : IsCompact (H i₀ : Set G))
    (x : ∀ i, G ⧸ H i)
    (hx : ∀ ⦃i j⦄, i ≤ j → ∀ g : G, (g : G ⧸ H i) = x i → (g : G ⧸ H j) = x j) :
    ∃ g : G, ∀ i, (g : G ⧸ H i) = x i := by
  -- For a representative `g` of `x i` and `h ∈ H i`, both `g` and `g * h` represent `x j`.
  have hmono : Monotone H := fun i j hij h hh ↦ by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (x i)
    have hgh : ((g * h : G) : G ⧸ H i) = x i := (QuotientGroup.mk_mul_of_mem g hh).trans hg
    simpa using QuotientGroup.eq.1 ((hx hij g hg).trans (hx hij _ hgh).symm)
  refine QuotientGroup.exists_forall_mk_eq_of_directed hmono.directed_ge hclosed hcomp x
    fun i j h ↦ ?_
  obtain ⟨k, hki, hkj⟩ := exists_le_le i j
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (x k)
  rw [← hx hki g hg, ← hx hkj g hg, Subgroup.quotientMapOfLE_apply_mk]

end TauCeti
