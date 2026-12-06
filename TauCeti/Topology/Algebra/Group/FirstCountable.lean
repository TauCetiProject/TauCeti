/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# A group with countably generated neighbourhoods of the identity is first countable

`FirstCountableTopology` asks every point's neighbourhood filter to be countably generated. In a
group whose left translations are continuous it is enough to ask it at the identity: left
translation by `a` is then a homeomorphism, so `𝓝 a` is the image of `𝓝 1` under it, and the image
of a countably generated filter is countably generated.

This matters because countable generation at the identity is what the *proofs* in this area
assume — Henkel's open mapping theorem and
`NonarchimedeanAddGroup.exists_antitone_basis_openAddSubgroup` both state it that way — whereas
`FirstCountableTopology` is the class **Mathlib's own instances are keyed on**. Without the bridge
the two do not meet. For a countable index type `ι`, countable generation of `𝓝 (0 : ι → G)`
is a mathematical *consequence* of countable generation at `0` in `G` — but it does not
**synthesize**: `𝓝` on a `Pi` type is not syntactically a `Filter.pi`, so
`Filter.pi.isCountablyGenerated` never fires on the goal as stated. The obstruction there is
purely one of instance search. With this instance that product, and the subtype and
additive-quotient forms, all resolve.

Countability of the index set is a real hypothesis there and not merely a syntactic one: an
uncountable product of nontrivial groups is not first countable at all, which is why Mathlib's `Pi`
instance carries `[Countable ι]`.

Mathlib's own route into the class for groups runs through the uniformity —
`IsUniformGroup.uniformity_countably_generated` derives `(𝓤 G).IsCountablyGenerated` from
`[(𝓝 (1 : G)).IsCountablyGenerated]`, and `UniformSpace.firstCountableTopology` turns that into
the class. That route is a theorem rather than an instance and needs a `UniformSpace` structure on
`G`; the instance below covers a plain topological group and makes the synthesis automatic.
`Mathlib/Topology/Bases.lean` carries a standing "more fine grained instances for
`FirstCountableTopology`" note where this would sit.

## Main results

* `ContinuousConstSMul.toFirstCountableTopology`, with its additive form
  `ContinuousConstVAdd.toFirstCountableTopology`.
* `Subgroup.instFirstCountableTopology`, with its additive form
  `AddSubgroup.instFirstCountableTopology`: a subgroup of a first-countable group is first
  countable.
-/

namespace TauCeti

open scoped Pointwise

open Filter Topology

public section

/-- **A group whose identity has countably generated neighbourhoods is first countable.** Left
translation by `a` is a homeomorphism carrying `𝓝 1` to `𝓝 a`, and `Filter.map` preserves
countable generation.

Only the identity is assumed, because that is the form the surrounding theory states — see the
module docstring. Only continuity of left translations is needed (`ContinuousConstSMul G G`, which
`SeparatelyContinuousMul G` and hence `ContinuousMul G` provide); neither continuity of right
translations nor continuity of inversion is used. -/
@[to_additive ContinuousConstVAdd.toFirstCountableTopology]
-- see Note [lower instance priority]
instance (priority := 100) ContinuousConstSMul.toFirstCountableTopology {G : Type*} [Group G]
    [TopologicalSpace G] [ContinuousConstSMul G G] [(𝓝 (1 : G)).IsCountablyGenerated] :
    FirstCountableTopology G :=
  ⟨fun a ↦ by
    rw [← mul_one a, ← smul_eq_mul, nhds_smul, ← Filter.map_smul]
    infer_instance⟩

/-- Every neighbourhood of zero in a first-countable topological additive group contains `V 0` for
an antitone basis `V` of closed symmetric neighbourhoods of zero satisfying
`V (n + 1) + V (n + 1) ⊆ V n`. -/
theorem exists_antitone_basis_closed_symmetric_add_subset {M : Type*}
    [AddGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [(𝓝 (0 : M)).IsCountablyGenerated] {U : Set M} (hU : U ∈ 𝓝 (0 : M)) :
    ∃ V : ℕ → Set M, (𝓝 (0 : M)).HasAntitoneBasis V ∧ V 0 ⊆ U ∧
      (∀ n, IsClosed (V n)) ∧ (∀ n, -V n = V n) ∧ (∀ n, V (n + 1) + V (n + 1) ⊆ V n) := by
  classical
  obtain ⟨B, hB⟩ := (𝓝 (0 : M)).exists_antitone_basis
  -- Package the properties maintained at each step of the recursive choice.
  let P : ℕ → Set M → Prop := fun n S ↦ S ∈ 𝓝 (0 : M) ∧ S ⊆ B n ∧ IsClosed S ∧ -S = S
  have h0 : ∃ S : Set M, P 0 S ∧ S ⊆ U := by
    obtain ⟨S, hSm, hSc, hSn, hSU⟩ :=
      exists_closed_nhds_zero_neg_eq_add_subset (Filter.inter_mem hU (hB.mem 0))
    have hSsub : S ⊆ U ∩ B 0 := fun x hx ↦ hSU ⟨0, mem_of_mem_nhds hSm, x, hx, zero_add x⟩
    exact ⟨S, ⟨hSm, hSsub.trans Set.inter_subset_right, hSc, hSn⟩,
      hSsub.trans Set.inter_subset_left⟩
  have hstep : ∀ (n : ℕ) (T : {S : Set M // P n S}),
      ∃ S' : {S : Set M // P (n + 1) S}, S'.val + S'.val ⊆ T.val := by
    rintro n ⟨T, hTm, -, -, -⟩
    obtain ⟨S', hS'm, hS'c, hS'n, hS'sub⟩ :=
      exists_closed_nhds_zero_neg_eq_add_subset (Filter.inter_mem hTm (hB.mem (n + 1)))
    have hS'B : S' ⊆ B (n + 1) := fun x hx ↦
      (hS'sub ⟨0, mem_of_mem_nhds hS'm, x, hx, zero_add x⟩).2
    exact ⟨⟨S', hS'm, hS'B, hS'c, hS'n⟩, hS'sub.trans Set.inter_subset_left⟩
  choose f hf using hstep
  let seq : ∀ n, {S : Set M // P n S} := fun n ↦
    Nat.rec (motive := fun n ↦ {S : Set M // P n S}) ⟨h0.choose, h0.choose_spec.1⟩ f n
  let V : ℕ → Set M := fun n ↦ (seq n).val
  have hadd : ∀ n, V (n + 1) + V (n + 1) ⊆ V n := fun n ↦ hf n (seq n)
  have hanti : Antitone V := antitone_nat_of_succ_le fun n x hx ↦
    hadd n ⟨0, mem_of_mem_nhds (seq (n + 1)).property.1, x, hx, zero_add x⟩
  refine ⟨V, ⟨⟨fun S ↦ ?_⟩, hanti⟩, h0.choose_spec.2,
    fun n ↦ (seq n).property.2.2.1, fun n ↦ (seq n).property.2.2.2, hadd⟩
  refine ⟨fun hS ↦ ?_, fun ⟨n, _, hn⟩ ↦ Filter.mem_of_superset (seq n).property.1 hn⟩
  obtain ⟨n, hn⟩ := hB.mem_iff.1 hS
  exact ⟨n, trivial, (seq n).property.2.1.trans hn⟩

end

end TauCeti

public section

/-- **A subgroup of a first-countable group is first countable** in the subspace topology,
since first countability passes to subspaces. Mathlib's `Subtype.firstCountableTopology` is
stated for coercions of sets and is not found by instance search for the coercion of a
subgroup, so this records the subgroup form. -/
@[to_additive
  /-- An additive subgroup of a first-countable additive group is first countable in the subspace
  topology. -/]
instance Subgroup.instFirstCountableTopology {G : Type*} [Group G] [TopologicalSpace G]
    [FirstCountableTopology G] (H : Subgroup G) : FirstCountableTopology H :=
  Topology.IsInducing.subtypeVal.firstCountableTopology

end
