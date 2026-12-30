/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.RestrictedProduct.Basic
public import TauCeti.Topology.Algebra.RestrictedProduct.Principal
import TauCeti.Topology.Algebra.Group.Subgroup
import TauCeti.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Product levels in restricted products

Every compact open subgroup of a restricted product of topological groups contains,
and is contained in, a product of compact open local subgroups equal to the reference subgroups
outside finitely many indices. The inner factors are the inverse images along single-coordinate
inclusions; the outer factors are the coordinate images. Thus these choices require neither
commutativity nor a local basis of compact open subgroups as an extra hypothesis.

Compactness makes integrality uniform outside a finite set. Openness supplies the reverse
inclusion at almost every coordinate. A closed subgroup containing every single-coordinate
part of a point contains that point, by convergence of finite multiplicative indicators.
These facts give both product comparisons and allow compact adelic levels to be compared with
local levels.

A product of local subgroups is compact exactly when all its factors are compact and almost all of
them lie in the reference subgroups. The maximal compact subgroups of the restricted product are
the products of maximal compact subgroups almost all of which lie in the reference subgroups.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, §1.7, p. 8.
-/

public section

open Filter Topology
open scoped RestrictedProduct

namespace TauCeti

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] {B : ∀ i, Subgroup (G i)}

/-- A compact subset of a restricted product lies in one principal level: all its points are
integral outside the same finite set. -/
theorem exists_subset_levelOpenSubgroup_of_isCompact
    (hB : ∀ i, IsOpen (B i : Set (G i))) {C : Set (Πʳ i, [G i, B i])} (hC : IsCompact C) :
    ∃ S : Finset ι, C ⊆ levelOpenSubgroup B S (fun i _ ↦ hB i) := by
  classical
  refine hC.elim_directed_cover (fun S : Finset ι ↦
    (levelOpenSubgroup B S (fun i _ ↦ hB i) : Set (Πʳ i, [G i, B i])))
    (fun S ↦ (levelOpenSubgroup B S _).isOpen) ?_ ?_
  · intro x _
    obtain ⟨S, _, hx⟩ := exists_superset_mem_levelOpenSubgroup B ∅ (fun i _ ↦ hB i) x
    exact Set.mem_iUnion.mpr ⟨S, hx⟩
  · intro S T
    exact ⟨S ∪ T, levelOpenSubgroup_mono B Finset.subset_union_left _ _,
      levelOpenSubgroup_mono B Finset.subset_union_right _ _⟩

/-- For a compact subset, every coordinate is integral at almost every index, uniformly in the
point of that subset. -/
theorem eventually_forall_mem_of_isCompact
    (hB : ∀ i, IsOpen (B i : Set (G i))) {C : Set (Πʳ i, [G i, B i])} (hC : IsCompact C) :
    ∀ᶠ i in cofinite, ∀ x ∈ C, x i ∈ B i :=
  (RestrictedProduct.eventually_forall_mem_open_of_isCompact hC).mono
    fun i h x hx ↦ h x hx _ (hB i) subset_rfl

end TauCeti

namespace Subgroup

open TauCeti

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] {B : ∀ i, Subgroup (G i)}

/-- A closed subgroup of a restricted product contains a point if it contains that point's
single-coordinate parts. -/
theorem mem_of_forall_mulSingle_mem [DecidableEq ι]
    (U : Subgroup (Πʳ i, [G i, B i])) (hU : IsClosed (U : Set (Πʳ i, [G i, B i])))
    {x : Πʳ i, [G i, B i]} (hx : ∀ i, RestrictedProduct.mulSingle B i (x i) ∈ U) : x ∈ U := by
  have hf (S : Finset ι) : x.mulIndicator S ∈ U := by
    induction S using Finset.induction_on with
    | empty => simpa only [RestrictedProduct.mulIndicator_empty] using U.one_mem
    | @insert i S hi ih =>
      rw [RestrictedProduct.mulIndicator_insert x hi]
      exact U.mul_mem (hx i) ih
  exact hU.mem_of_tendsto (RestrictedProduct.tendsto_mulIndicator_atTop x) (.of_forall hf)

/-- Openness of a subgroup forces it to contain the reference subgroup supported at one index
for all but finitely many indices. -/
theorem eventually_le_comap_mulSingle [DecidableEq ι]
    (U : Subgroup (Πʳ i, [G i, B i])) (hU : IsOpen (U : Set (Πʳ i, [G i, B i]))) :
    ∀ᶠ i in cofinite, B i ≤ U.comap (RestrictedProduct.mulSingleMonoidHom B i) := by
  classical
  let g (i : ι) : B i :=
    if h : ∃ a : B i, RestrictedProduct.mulSingle B i a ∉ U then h.choose else 1
  have ht := tendsto_restrictedProduct_mulSingle_cofinite B (fun i ↦ (g i).property)
  have hmem := ht.eventually (hU.mem_nhds U.one_mem)
  filter_upwards [hmem] with i hi a ha
  by_contra hnot
  have hex : ∃ a : B i, RestrictedProduct.mulSingle B i a ∉ U := ⟨⟨a, ha⟩, hnot⟩
  have hbad : RestrictedProduct.mulSingle B i (g i) ∉ U := by
    simpa only [g, dite_eq_left hex] using hex.choose_spec
  exact hbad hi

/-- For a compact open subgroup, both its single-coordinate inverse images and its coordinate
images agree with the reference subgroups at almost every index. -/
theorem eventually_comap_mulSingle_eq_and_map_eval_eq [DecidableEq ι]
    (U : Subgroup (Πʳ i, [G i, B i])) (hU : IsOpen (U : Set (Πʳ i, [G i, B i])))
    (hUc : IsCompact (U : Set (Πʳ i, [G i, B i]))) (hB : ∀ i, IsOpen (B i : Set (G i))) :
    ∀ᶠ i in cofinite,
      U.comap (RestrictedProduct.mulSingleMonoidHom B i) = B i ∧
      U.map (RestrictedProduct.evalMonoidHom G i) = B i := by
  filter_upwards [U.eventually_le_comap_mulSingle hU,
    eventually_forall_mem_of_isCompact hB hUc] with i hle hmem
  have hmap : U.map (RestrictedProduct.evalMonoidHom G i) ≤ B i := by
    rintro g ⟨x, hx, rfl⟩
    exact hmem x hx
  have hcomap : U.comap (RestrictedProduct.mulSingleMonoidHom B i) ≤
      U.map (RestrictedProduct.evalMonoidHom G i) := by
    intro g hg
    exact ⟨RestrictedProduct.mulSingle B i g, hg, by simp⟩
  exact ⟨le_antisymm (hcomap.trans hmap) hle, le_antisymm hmap (hle.trans hcomap)⟩

end Subgroup

namespace TauCeti

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] {B : ∀ i, Subgroup (G i)}

/-- Every compact open subgroup contains a compact open product level, with local factors equal
to the reference subgroups outside a finite set. The factors are its inverse images under the
single-coordinate inclusions. -/
theorem exists_compactOpen_product_le [∀ i, IsTopologicalGroup (G i)]
    (hB : ∀ i, IsOpen (B i : Set (G i)))
    (U : OpenSubgroup (Πʳ i, [G i, B i])) (hU : IsCompact (U : Set (Πʳ i, [G i, B i]))) :
    ∃ V : ∀ i, Subgroup (G i),
      (∀ i, IsOpen (V i : Set (G i))) ∧ (∀ i, IsCompact (V i : Set (G i))) ∧
      (∀ᶠ i in cofinite, V i = B i) ∧ integralSubgroupOf B V ≤ U.toSubgroup := by
  classical
  have _ : Fact (∀ i, IsOpen (B i : Set (G i))) := ⟨hB⟩
  have hopen (i : ι) : IsOpen
      (U.toSubgroup.comap (RestrictedProduct.mulSingleMonoidHom B i) : Set (G i)) :=
    U.isOpen.preimage (continuous_restrictedProduct_mulSingle B i)
  -- The inverse images are closed, being open subgroups, and lie in the compact coordinate images.
  refine ⟨fun i ↦ U.toSubgroup.comap (RestrictedProduct.mulSingleMonoidHom B i), hopen,
    fun i ↦ (hU.image (RestrictedProduct.continuous_eval i)).of_isClosed_subset
      (Subgroup.isClosed_of_isOpen _ (hopen i))
      fun g hg ↦ ⟨RestrictedProduct.mulSingle B i g, hg, by simp⟩, ?_, ?_⟩
  · exact (U.toSubgroup.eventually_comap_mulSingle_eq_and_map_eval_eq U.isOpen hU hB).mono
      fun _ hi ↦ hi.1
  · intro x hx
    exact U.toSubgroup.mem_of_forall_mulSingle_mem U.isClosed
      ((mem_integralSubgroupOf B _ x).mp hx)

/-- Every compact open subgroup is contained in a compact open product level, with local factors
equal to the reference subgroups outside a finite set. The factors are its coordinate images. -/
theorem exists_compactOpen_product_ge (hB : ∀ i, IsOpen (B i : Set (G i)))
    (U : OpenSubgroup (Πʳ i, [G i, B i])) (hU : IsCompact (U : Set (Πʳ i, [G i, B i]))) :
    ∃ V : ∀ i, Subgroup (G i),
      (∀ i, IsOpen (V i : Set (G i))) ∧ (∀ i, IsCompact (V i : Set (G i))) ∧
      (∀ᶠ i in cofinite, V i = B i) ∧ U.toSubgroup ≤ integralSubgroupOf B V := by
  classical
  refine ⟨fun i ↦ U.toSubgroup.map (RestrictedProduct.evalMonoidHom G i),
    fun i ↦ by
      rw [Subgroup.coe_map]
      have he : (RestrictedProduct.evalMonoidHom G i : (Πʳ j, [G j, B j]) → G i) =
          fun x ↦ x i := funext fun x ↦ RestrictedProduct.evalMonoidHom_apply G x i
      rw [he]
      exact isOpenMap_restrictedProduct_eval i _ U.isOpen,
    fun i ↦ hU.image (RestrictedProduct.continuous_eval i), ?_, ?_⟩
  · exact (U.toSubgroup.eventually_comap_mulSingle_eq_and_map_eval_eq U.isOpen hU hB).mono
      fun _ hi ↦ hi.2
  · intro x hx
    exact (mem_integralSubgroupOf B _ x).mpr fun i ↦ ⟨x, hx, rfl⟩

omit [∀ i, TopologicalSpace (G i)] in
/-- The projection of a product level to the coordinate `i` is its factor at `i`. -/
@[simp]
theorem map_evalMonoidHom_integralSubgroupOf (V : ∀ i, Subgroup (G i)) (i : ι) :
    (integralSubgroupOf B V).map (RestrictedProduct.evalMonoidHom G i) = V i := by
  classical
  refine le_antisymm ?_ fun g hg ↦ ⟨RestrictedProduct.mulSingle B i g,
    mulSingle_mem_integralSubgroupOf_iff.2 hg, by simp⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (mem_integralSubgroupOf B V x).1 hx i

/-- A product level is compact exactly when its factors are compact and almost all of them lie in
the reference subgroups. -/
theorem isCompact_integralSubgroupOf_iff (hB : ∀ i, IsOpen (B i : Set (G i)))
    {V : ∀ i, Subgroup (G i)} :
    IsCompact (integralSubgroupOf B V : Set (Πʳ i, [G i, B i])) ↔
      (∀ i, IsCompact (V i : Set (G i))) ∧ ∀ᶠ i in cofinite, V i ≤ B i := by
  classical
  refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩,
    fun h ↦ isCompact_integralSubgroupOf_of_eventually_le B V h.1 h.2⟩
  · rw [← map_evalMonoidHom_integralSubgroupOf (B := B) V i]
    exact Subgroup.isCompact_map h _ (RestrictedProduct.continuous_eval i)
  · filter_upwards [eventually_forall_mem_of_isCompact hB h] with i hi g hg
    simpa using hi _ (mulSingle_mem_integralSubgroupOf_iff.2 hg)

/-- **A product level `∏ i, V i` is a maximal compact subgroup of the restricted product exactly
when every factor `V i` is a maximal compact subgroup of `G i` and almost all of them lie in the
reference subgroups.** -/
theorem maximal_isCompact_integralSubgroupOf_iff (hB : ∀ i, IsOpen (B i : Set (G i)))
    {V : ∀ i, Subgroup (G i)} :
    Maximal (fun U : Subgroup (Πʳ i, [G i, B i]) ↦ IsCompact (U : Set (Πʳ i, [G i, B i])))
        (integralSubgroupOf B V) ↔
      (∀ i, Maximal (fun U : Subgroup (G i) ↦ IsCompact (U : Set (G i))) (V i)) ∧
        ∀ᶠ i in cofinite, V i ≤ B i := by
  classical
  constructor
  · intro h
    obtain ⟨hV, hVB⟩ := (isCompact_integralSubgroupOf_iff hB).1 h.1
    refine ⟨fun i ↦ ⟨hV i, fun U hU hle ↦ ?_⟩, hVB⟩
    -- Replacing the factor `V i` by `U` gives a compact subgroup containing the product level.
    have hc : IsCompact (integralSubgroupOf B (Function.update V i U) :
        Set (Πʳ i, [G i, B i])) := by
      refine isCompact_integralSubgroupOf_of_eventually_le B _ (fun j ↦ ?_) ?_
      · obtain rfl | hj := eq_or_ne j i
        · simpa using hU
        · simpa [hj] using hV j
      · filter_upwards [hVB, (Set.finite_singleton i).eventually_cofinite_notMem] with j hj hji
        simpa [show j ≠ i from hji] using hj
    have hle' : V ≤ Function.update V i U := le_update_iff.2 ⟨hle, fun _ _ ↦ le_rfl⟩
    simpa using (integralSubgroupOf_le_integralSubgroupOf_iff B _ V).1
      (h.2 hc ((integralSubgroupOf_le_integralSubgroupOf_iff B V _).2 hle')) i
  · rintro ⟨hV, hVB⟩
    refine ⟨isCompact_integralSubgroupOf_of_eventually_le B V (fun i ↦ (hV i).1) hVB,
      fun U hU hle x hx ↦ (mem_integralSubgroupOf B V x).2 fun i ↦ ?_⟩
    refine (hV i).2 (Subgroup.isCompact_map hU (RestrictedProduct.evalMonoidHom G i)
      (RestrictedProduct.continuous_eval i)) ?_ ⟨x, hx, rfl⟩
    exact (map_evalMonoidHom_integralSubgroupOf (B := B) V i).ge.trans (Subgroup.map_mono hle)

/-- **The maximal compact subgroups of a restricted product are product levels.** They are the
subgroups `∏ i, V i` where every `V i` is a maximal compact subgroup of `G i` and almost all `V i`
lie in the reference subgroups. -/
theorem maximal_isCompact_iff_exists_eq_integralSubgroupOf (hB : ∀ i, IsOpen (B i : Set (G i)))
    {U : Subgroup (Πʳ i, [G i, B i])} :
    Maximal (fun U : Subgroup (Πʳ i, [G i, B i]) ↦ IsCompact (U : Set (Πʳ i, [G i, B i]))) U ↔
      ∃ V : ∀ i, Subgroup (G i),
        (∀ i, Maximal (fun U : Subgroup (G i) ↦ IsCompact (U : Set (G i))) (V i)) ∧
          (∀ᶠ i in cofinite, V i ≤ B i) ∧ U = integralSubgroupOf B V := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hU : U = integralSubgroupOf B fun i ↦ U.map (RestrictedProduct.evalMonoidHom G i) := by
      refine h.eq_of_le ?_ fun x hx ↦ (mem_integralSubgroupOf B _ x).2 fun i ↦ ⟨x, hx, rfl⟩
      refine isCompact_integralSubgroupOf_of_eventually_le B _
        (fun i ↦ Subgroup.isCompact_map h.1 _ (RestrictedProduct.continuous_eval i)) ?_
      filter_upwards [eventually_forall_mem_of_isCompact hB h.1] with i hi
      rintro _ ⟨x, hx, rfl⟩
      exact hi x hx
    obtain ⟨h₁, h₂⟩ := (maximal_isCompact_integralSubgroupOf_iff hB).1 (hU ▸ h)
    exact ⟨_, h₁, h₂, hU⟩
  · rintro ⟨V, hV, hVB, rfl⟩
    exact (maximal_isCompact_integralSubgroupOf_iff hB).2 ⟨hV, hVB⟩

end TauCeti

