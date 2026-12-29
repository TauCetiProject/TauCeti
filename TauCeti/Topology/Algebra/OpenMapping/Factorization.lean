/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Defs.Sequences
public import Mathlib.Topology.GDelta.Basic
public import TauCeti.Topology.Algebra.ZeroSequenceOfUnits
import Mathlib.Topology.Sequences
import TauCeti.Topology.Algebra.Group.Baire
import TauCeti.Topology.Algebra.Group.FirstCountable
import TauCeti.Topology.Algebra.IsUniformGroup.Submodule
import TauCeti.Topology.Algebra.OpenMapping.Converse
import TauCeti.Topology.Algebra.OpenMapping.Henkel

/-!
# Banach's theorem for non-meagre ranges and Grothendieck's factorization theorem

An *F-space* over `ℝ` or `ℂ` is a complete metrizable topological vector space, not necessarily
locally convex. As in `TauCeti.Topology.Algebra.OpenMapping.FSpace`, this is expressed by a complete
uniform additive group with countably generated neighbourhoods of zero, a continuous scalar
multiplication and a `T₀` topology, and the scalars are any topological ring with a sequence of
units tending to zero (`TauCeti.HasZeroSequenceOfUnits`), for instance a nontrivially normed field.

**Banach's theorem** says that a continuous linear map `f` from an F-space into a Hausdorff
topological vector space is surjective and open as soon as its range is not meagre, and that the
target is then an F-space too. So the range of a continuous linear map between F-spaces is
either meagre or everything: the range of the inclusion of `ℓ¹` into `ℓ²` is meagre in `ℓ²`.

**Grothendieck's factorization theorem** concerns a linear map `u` with sequentially closed graph
from an F-space `E` into a space `F`, whose range is covered by the ranges of countably many
continuous linear maps `v i : G i → F` from F-spaces. Then the range of `u` is contained in the
range of a single `v i`, and `u` factors through a continuous linear map from `E` into
`G i ⧸ ker (v i)`; in particular `u` is continuous. It applies to maps into countable inductive
limits of Fréchet spaces, and is what the closed graph and open mapping theorems for such spaces
rest on. The source has to be an F-space: the identity of the space of finitely supported sequences
`𝕜^(ℕ) = ⋃ 𝕜ⁿ` with its finest locally convex topology is continuous and its range lies in no `𝕜ⁿ`.

For the proof, the pairs `(x, y)` with `u x = v i y` form a closed subspace of `E × G i`, hence an
F-space. The ranges of the projections of these spaces to `E` cover `E`, which is a Baire space, so
one of these ranges is not meagre, and Banach's theorem makes that projection surjective and
open.

Nothing is asked of the topology of `F` beyond the graph condition: neither the Hausdorff property
nor the continuity of the operations of `F` is used.

## Main results

* `ContinuousLinearMap.isOpenMap_of_not_isMeagre_range`,
  `ContinuousLinearMap.surjective_of_not_isMeagre_range`,
  `ContinuousLinearMap.completeSpace_of_not_isMeagre_range` and
  `ContinuousLinearMap.isCountablyGenerated_nhds_zero_of_not_isMeagre_range`: Banach's theorem.
* `LinearMap.exists_range_subset_of_isSeqClosed_graph`: Grothendieck's factorization theorem.
* `LinearMap.existsUnique_factorization_quotient_ker_of_isSeqClosed_graph` and
  `LinearMap.existsUnique_factorization_of_isSeqClosed_graph_of_injective`: the continuous
  factorization through `G ⧸ ker v`, and through `G` when `v` is injective.
* `LinearMap.continuous_of_isSeqClosed_graph_of_range_subset_iUnion`: a linear map with sequentially
  closed graph whose range is covered by the ranges of countably many continuous linear maps from
  F-spaces is continuous.

## References

* W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, Theorem 2.11.
* N. Bourbaki, *Topological Vector Spaces*, Chapter I, §3.
* A. Grothendieck, *Produits tensoriels topologiques et espaces nucléaires*, Mem. Amer. Math.
  Soc. **16** (1955), Introduction, IV, Théorème A.
* R. Meise, D. Vogt, *Introduction to Functional Analysis*, Oxford University Press, 1997,
  Theorem 24.33.
-/

public section

open Filter Function Topology

namespace ContinuousLinearMap

section IsOpenMap

variable {R E F : Type*} [Semiring R] [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [Module R E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [ContinuousSMul R E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F] [IsTopologicalAddGroup F] [T0Space F]
  [ContinuousConstSMul R F]

/-- **Banach's theorem**: a continuous linear map from an F-space into a Hausdorff topological
vector space is open if its range is not meagre. For surjections onto an F-space this is
`ContinuousLinearMap.isOpenMap_of_hasZeroSequenceOfUnits`.
See Rudin, *Functional Analysis*, Theorem 2.11. -/
theorem isOpenMap_of_not_isMeagre_range (f : E →L[R] F) (hf : ¬ IsMeagre (Set.range f)) :
    IsOpenMap f :=
  TauCeti.HasZeroSequenceOfUnits.isOpenMap_of_not_isMeagre_range f hf f.continuous.continuousAt
    fun _ ↦ (continuous_id.smul continuous_const).continuousAt

/-- **Banach's theorem**: if a continuous linear map from an F-space into a Hausdorff topological
vector space has a range that is not meagre, then the target is first countable at zero. Together
with `ContinuousLinearMap.completeSpace_of_not_isMeagre_range` this says that the target is an
F-space. -/
theorem isCountablyGenerated_nhds_zero_of_not_isMeagre_range (f : E →L[R] F)
    (hf : ¬ IsMeagre (Set.range f)) : (𝓝 (0 : F)).IsCountablyGenerated := by
  rw [← map_zero f,
    ← (f.isOpenMap_of_not_isMeagre_range hf).map_nhds_eq f.continuous.continuousAt]
  infer_instance

end IsOpenMap

section Ring

variable {R E F : Type*} [Ring R] [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [Module R E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [ContinuousSMul R E] [AddCommGroup F] [Module R F]

/-- **Banach's theorem**: a continuous linear map from an F-space into a Hausdorff topological
vector space is surjective if its range is not meagre.
See Rudin, *Functional Analysis*, Theorem 2.11. -/
theorem surjective_of_not_isMeagre_range [TopologicalSpace F] [IsTopologicalAddGroup F] [T0Space F]
    [ContinuousSMul R F] (f : E →L[R] F) (hf : ¬ IsMeagre (Set.range f)) : Surjective f :=
  f.toLinearMap.surjective_of_isOpenMap (f.isOpenMap_of_not_isMeagre_range hf)

/-- **Banach's theorem**: if a continuous linear map from an F-space into a Hausdorff topological
vector space has a range that is not meagre, then the target is complete.
See Rudin, *Functional Analysis*, Theorem 2.11. -/
theorem completeSpace_of_not_isMeagre_range [UniformSpace F] [IsUniformAddGroup F] [T0Space F]
    [ContinuousSMul R F] (f : E →L[R] F) (hf : ¬ IsMeagre (Set.range f)) : CompleteSpace F :=
  have := IsUniformAddGroup.uniformity_countably_generated (α := E)
  f.toLinearMap.completeSpace_of_isOpenMap f.continuous (f.isOpenMap_of_not_isMeagre_range hf)

end Ring

end ContinuousLinearMap

namespace LinearMap

variable {R E F : Type*} [Ring R] [TopologicalSpace R] [TauCeti.HasZeroSequenceOfUnits R]
  [AddCommGroup E] [Module R E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [(𝓝 (0 : E)).IsCountablyGenerated] [T0Space E] [ContinuousSMul R E]
  [AddCommGroup F] [Module R F] [TopologicalSpace F]

section Single

variable {G : Type*} [AddCommGroup G] [Module R G] [UniformSpace G] [IsUniformAddGroup G]
  [CompleteSpace G] [(𝓝 (0 : G)).IsCountablyGenerated] [ContinuousSMul R G]

/-- **The pullback of a sequentially closed graph.** Let `S` be the space of pairs `(x, y)` with
`v y = u x`. If the set of `x` with `u x ∈ range v`, which is the range of the first projection
`S → E`, is not meagre, then this projection is an open quotient map. Indeed `S` is closed in
`E × G`, because `u` has a sequentially closed graph, so it is an F-space and Banach's theorem
applies. -/
private theorem exists_isOpenQuotientMap_fst (u : E →ₗ[R] F)
    (hu : IsSeqClosed (u.graph : Set (E × F))) (v : G →L[R] F)
    (h : ¬ IsMeagre (u ⁻¹' Set.range v)) :
    ∃ S : Submodule R (E × G), (∀ p, p ∈ S ↔ v p.2 = u p.1) ∧
      IsOpenQuotientMap fun p : S ↦ (p : E × G).1 := by
  let S : Submodule R (E × G) := u.graph.comap (id.prodMap v.toLinearMap)
  have hS (p : E × G) : p ∈ S ↔ v p.2 = u p.1 := by simp [S, mem_graph_iff]
  have hclosed : IsClosed (S : Set (E × G)) :=
    (hu.preimage (continuous_id.prodMap v.continuous).seqContinuous).isClosed
  have : CompleteSpace S := hclosed.completeSpace_coe
  have : (𝓝 (0 : S)).IsCountablyGenerated := by
    rw [nhds_induced, ZeroMemClass.coe_zero, Prod.zero_eq_mk, nhds_prod_eq]
    infer_instance
  let π : S →L[R] E := (ContinuousLinearMap.fst R E G).comp S.subtypeL
  have hπ : ¬ IsMeagre (Set.range π) := by
    refine fun hm ↦ h (hm.mono ?_)
    rintro x ⟨y, hy⟩
    exact ⟨⟨(x, y), (hS _).2 hy⟩, by simp [π]⟩
  exact ⟨S, hS, π.surjective_of_not_isMeagre_range hπ, π.continuous,
    π.isOpenMap_of_not_isMeagre_range hπ⟩

/-- If the range of `u` is contained in the range of `v`, then the pairs `(x, y)` with `v y = u x`
project onto the F-space `E` by an open quotient map, so a function `w` on `E` is continuous as soon
as it is a continuous function of `y` on these pairs. -/
private theorem continuous_of_forall_apply_eq {Z : Type*} [TopologicalSpace Z] (u : E →ₗ[R] F)
    (hu : IsSeqClosed (u.graph : Set (E × F))) (v : G →L[R] F) (h : Set.range u ⊆ Set.range v)
    {w : E → Z} {q : G → Z} (hq : Continuous q) (hw : ∀ x y, v y = u x → w x = q y) :
    Continuous w := by
  have : BaireSpace E := TauCeti.baireSpace_of_complete_isUniformAddGroup
  have huniv : u ⁻¹' Set.range v = Set.univ := Set.eq_univ_of_forall fun x ↦ h ⟨x, rfl⟩
  obtain ⟨S, hS, hfst⟩ := u.exists_isOpenQuotientMap_fst hu v
    (huniv ▸ not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty)
  rw [hfst.isQuotientMap.continuous_iff]
  exact (hq.comp continuous_subtypeVal.snd).congr fun p ↦ (hw _ _ ((hS p).1 p.property)).symm

/-- **Continuity from a sequentially closed graph.** A linear map `u` with sequentially closed graph
from an F-space `E` into a space `F` is continuous if its range is contained in the range of a
continuous linear map `v` from an F-space. When `v` is the identity of an F-space, this is the
closed graph theorem `LinearMap.continuous_of_isClosed_graph_of_hasZeroSequenceOfUnits`. -/
theorem continuous_of_isSeqClosed_graph_of_range_subset (u : E →ₗ[R] F)
    (hu : IsSeqClosed (u.graph : Set (E × F))) (v : G →L[R] F)
    (h : Set.range u ⊆ Set.range v) : Continuous u :=
  u.continuous_of_forall_apply_eq hu v h v.continuous fun _ _ hxy ↦ hxy.symm

/-- **Unique continuous factorization.** Suppose `range u ⊆ range v`, and that `v` is a continuous
linear map `q : G → Z` followed by an injective linear map `j : Z → F`. Then `u` is a continuous
linear map `E → Z` followed by `j`, in a unique way. -/
private theorem existsUnique_forall_apply_eq_of_injective {Z : Type*} [AddCommGroup Z] [Module R Z]
    [TopologicalSpace Z] (u : E →ₗ[R] F) (hu : IsSeqClosed (u.graph : Set (E × F))) (v : G →L[R] F)
    (h : Set.range u ⊆ Set.range v) (q : G →L[R] Z) (j : Z →ₗ[R] F) (hj : Injective j)
    (hjq : ∀ y, j (q y) = v y) : ∃! w : E →L[R] Z, ∀ x, j (w x) = u x := by
  have hmem (x : E) : u x ∈ j.range := by
    obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
    exact ⟨q y, (hjq y).trans hy⟩
  -- Mathlib's `LinearMap.codRestrictOfInjective` is this map over a commutative ring.
  let w : E →ₗ[R] Z := (LinearEquiv.ofInjective j hj).symm ∘ₗ u.codRestrict j.range hmem
  have hw (x : E) : j (w x) = u x :=
    congrArg Subtype.val ((LinearEquiv.ofInjective j hj).apply_symm_apply ⟨u x, hmem x⟩)
  have hwc : Continuous w := u.continuous_of_forall_apply_eq hu v h q.continuous fun x y hxy ↦
    hj (by rw [hw, hjq, hxy])
  exact ⟨⟨w, hwc⟩, hw, fun w' hw' ↦ ContinuousLinearMap.ext fun x ↦
    hj ((hw' x).trans (hw x).symm)⟩

/-- **Grothendieck's factorization through a quotient.** Let `u` be a linear map with sequentially
closed graph from an F-space `E` into `F`, and `v` a continuous linear map from an F-space `G` into
`F` with `range u ⊆ range v`. Then `u` factors uniquely as a continuous linear map `E → G ⧸ ker v`
followed by the injection `G ⧸ ker v → F` induced by `v`. -/
theorem existsUnique_factorization_quotient_ker_of_isSeqClosed_graph (u : E →ₗ[R] F)
    (hu : IsSeqClosed (u.graph : Set (E × F))) (v : G →L[R] F)
    (h : Set.range u ⊆ Set.range v) :
    ∃! w : E →L[R] G ⧸ v.ker, ∀ x, v.ker.liftQL v le_rfl (w x) = u x :=
  u.existsUnique_forall_apply_eq_of_injective hu v h v.ker.mkQL (v.ker.liftQL v le_rfl)
    (ker_eq_bot.1 (v.ker.ker_liftQ_eq_bot _ _ le_rfl)) fun y ↦ by simp

/-- **Grothendieck's factorization through an injective map.** Let `u` be a linear map with
sequentially closed graph from an F-space `E` into `F`, and `v` an injective continuous linear map
from an F-space `G` into `F` with `range u ⊆ range v`. Then `u` factors uniquely as a continuous
linear map `E → G` followed by `v`. -/
theorem existsUnique_factorization_of_isSeqClosed_graph_of_injective (u : E →ₗ[R] F)
    (hu : IsSeqClosed (u.graph : Set (E × F))) (v : G →L[R] F) (hv : Injective v)
    (h : Set.range u ⊆ Set.range v) : ∃! w : E →L[R] G, ∀ x, v (w x) = u x :=
  u.existsUnique_forall_apply_eq_of_injective hu v h (.id R G) v.toLinearMap hv fun _ ↦ rfl

end Single

section Countable

variable {ι : Type*} [Countable ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
  [∀ i, UniformSpace (G i)] [∀ i, IsUniformAddGroup (G i)] [∀ i, CompleteSpace (G i)]
  [∀ i, (𝓝 (0 : G i)).IsCountablyGenerated] [∀ i, ContinuousSMul R (G i)]

/-- **Grothendieck's factorization theorem.** Let `u` be a linear map with sequentially closed graph
from an F-space `E` into `F`. If the range of `u` is covered by the ranges of countably many
continuous linear maps `v i` from F-spaces, then it is contained in the range of one of them. By
`LinearMap.existsUnique_factorization_quotient_ker_of_isSeqClosed_graph`, `u` then factors
continuously through the corresponding quotient `G i ⧸ ker (v i)`. -/
theorem exists_range_subset_of_isSeqClosed_graph (u : E →ₗ[R] F)
    (hu : IsSeqClosed (u.graph : Set (E × F))) (v : ∀ i, G i →L[R] F)
    (h : Set.range u ⊆ ⋃ i, Set.range (v i)) : ∃ i, Set.range u ⊆ Set.range (v i) := by
  have : BaireSpace E := TauCeti.baireSpace_of_complete_isUniformAddGroup
  have hcover : ⋃ i, u ⁻¹' Set.range (v i) = Set.univ := by
    rw [← Set.preimage_iUnion]
    exact Set.eq_univ_of_forall fun x ↦ h ⟨x, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, ¬ IsMeagre (u ⁻¹' Set.range (v i)) := by
    by_contra! hm
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty (hcover ▸ isMeagre_iUnion hm)
  obtain ⟨S, hS, hfst⟩ := u.exists_isOpenQuotientMap_fst hu (v i) hi
  refine ⟨i, Set.range_subset_iff.2 fun x ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hfst.surjective x
  exact ⟨_, (hS p).1 p.property⟩

/-- A linear map with sequentially closed graph from an F-space `E` into `F` is continuous if its
range is covered by the ranges of countably many continuous linear maps from F-spaces. In particular
this applies when `F` is an inductive limit of a sequence of Fréchet spaces. -/
theorem continuous_of_isSeqClosed_graph_of_range_subset_iUnion (u : E →ₗ[R] F)
    (hu : IsSeqClosed (u.graph : Set (E × F))) (v : ∀ i, G i →L[R] F)
    (h : Set.range u ⊆ ⋃ i, Set.range (v i)) : Continuous u :=
  let ⟨i, hi⟩ := u.exists_range_subset_of_isSeqClosed_graph hu v h
  u.continuous_of_isSeqClosed_graph_of_range_subset hu (v i) hi

end Countable

end LinearMap
