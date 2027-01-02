/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.LocallyFinsupp

/-!
# Locally finite sums of functions with locally finite support

If `c : ι → Function.locallyFinsupp X Y` is a family of functions with locally finite support
whose supports form a locally finite family of subsets of `X`, then near every point only finitely
many `c j` are nonzero, so the pointwise sum `x ↦ ∑ᶠ j, c j x` is a genuine sum and again has
locally finite support. This is `Function.locallyFinsupp.locallyFiniteSum`.

Such sums are how algebraic cycles are added up over infinite families, for instance in the
definition of rational equivalence on a scheme that is not quasi-compact
([Stacks, Tag 02RV](https://stacks.math.columbia.edu/tag/02RV)). The file records the evaluation
formula and compatibility with negation, with sums over a disjoint union of index types and with
empty families.

A family `c : X → Function.locallyFinsupp X Y` indexed by the points of `X`, with the support of
each `c x` in the closure of `x`, extends linearly to functions with locally finite support:
`Function.locallyFinsupp.linearCombination c hc D = Σ_x D x • c x`. The supports of the summands
are locally finite because a point of `closure {x}` in an open set forces `x` into it. For
algebraic cycles this extends an operation defined on the cycles `[closure {x}]` of integral
closed subschemes to all cycles. The linear extension commutes with locally finite sums
(`Function.locallyFinsupp.linearCombination_locallyFiniteSum`).
-/

public section

open Set Filter Topology

namespace Function.locallyFinsupp

variable {X Y ι κ : Type*} [TopologicalSpace X]

section AddCommMonoid

variable [AddCommMonoid Y]

/-- The sum of a family of functions with locally finite support whose supports form a locally
finite family. Near each point only finitely many members are nonzero, so the pointwise `finsum`
is a genuine finite sum. -/
noncomputable def locallyFiniteSum (c : ι → locallyFinsupp X Y)
    (hc : LocallyFinite fun j ↦ (c j).support) : locallyFinsupp X Y where
  toFun x := ∑ᶠ j, c j x
  supportWithinDomain' := subset_univ _
  supportLocallyFiniteWithinDomain' z _ := by
    obtain ⟨t, ht, hfin⟩ := hc z
    choose u hu hufin using fun j ↦ (c j).supportLocallyFiniteWithinDomain' z (mem_univ z)
    refine ⟨t ∩ ⋂ j ∈ {j | ((c j).support ∩ t).Nonempty}, u j,
      inter_mem ht ((biInter_mem hfin).mpr fun j _ ↦ hu j), ?_⟩
    refine (hfin.biUnion fun j _ ↦ hufin j).subset ?_
    rintro x ⟨⟨hxt, hxu⟩, hx⟩
    obtain ⟨j, hj⟩ : ∃ j, c j x ≠ 0 := by
      by_contra! h
      exact hx (finsum_eq_zero_of_forall_eq_zero h)
    have hjJ : ((c j).support ∩ t).Nonempty := ⟨x, hj, hxt⟩
    exact mem_biUnion hjJ ⟨mem_iInter₂.mp hxu j hjJ, hj⟩

/-- A locally finite sum is evaluated pointwise as a `finsum`. -/
@[simp]
lemma locallyFiniteSum_apply (c : ι → locallyFinsupp X Y)
    (hc : LocallyFinite fun j ↦ (c j).support) (x : X) :
    locallyFiniteSum c hc x = ∑ᶠ j, c j x :=
  (rfl)

/-- Over a finite index type the locally finite sum agrees with the ordinary sum. -/
lemma locallyFiniteSum_eq_sum [Fintype ι] (c : ι → locallyFinsupp X Y)
    (hc : LocallyFinite fun j ↦ (c j).support) :
    locallyFiniteSum c hc = ∑ j, c j := by
  ext x
  simp only [locallyFiniteSum_apply, finsum_eq_sum_of_fintype,
    locallyFinsuppWithin.coe_sum, Finset.sum_apply]

/-- At each point, only finitely many members of a family with locally finite supports are
nonzero. -/
lemma finite_support_apply (c : ι → locallyFinsupp X Y)
    (hc : LocallyFinite fun j ↦ (c j).support) (x : X) :
    (Function.support fun j ↦ c j x).Finite :=
  hc.point_finite x

/-- The locally finite sum of an empty family is zero. -/
@[simp]
lemma locallyFiniteSum_of_isEmpty [IsEmpty ι] (c : ι → locallyFinsupp X Y)
    (hc : LocallyFinite fun j ↦ (c j).support) :
    locallyFiniteSum c hc = 0 := by
  ext x
  simp [finsum_of_isEmpty]

/-- A locally finite sum over a disjoint union of index types is the sum of the two locally finite
sums. -/
lemma locallyFiniteSum_sumElim (c : ι → locallyFinsupp X Y) (d : κ → locallyFinsupp X Y)
    (hc : LocallyFinite fun j ↦ (c j).support) (hd : LocallyFinite fun j ↦ (d j).support)
    (hcd : LocallyFinite fun j ↦ (Sum.elim c d j).support) :
    locallyFiniteSum (Sum.elim c d) hcd = locallyFiniteSum c hc + locallyFiniteSum d hd := by
  ext x
  have hfin := finite_support_apply _ hcd x
  rw [locallyFiniteSum_apply, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
    locallyFiniteSum_apply, locallyFiniteSum_apply, ← finsum_mem_univ,
    ← Set.range_inl_union_range_inr,
    finsum_mem_union' Set.isCompl_range_inl_range_inr.disjoint (hfin.subset inter_subset_right)
      (hfin.subset inter_subset_right),
    finsum_mem_range Sum.inl_injective, finsum_mem_range Sum.inr_injective]
  rfl

end AddCommMonoid

/-- The locally finite sum of the negatives is the negative of the locally finite sum. -/
lemma locallyFiniteSum_neg [AddCommGroup Y] (c : ι → locallyFinsupp X Y)
    (hc : LocallyFinite fun j ↦ (c j).support) (hc' : LocallyFinite fun j ↦ (-c j).support) :
    locallyFiniteSum (fun j ↦ -c j) hc' = -locallyFiniteSum c hc := by
  ext x
  simp [finsum_neg_distrib]

section LinearCombination

variable [AddCommGroup Y]

/-- If the support of each `c x` lies in the closure of `x`, the summands `D x • c x` have
locally finite supports: an open neighbourhood of a point meeting finitely many points of the
support of `D` meets `closure {x}` only for those `x`. -/
lemma locallyFinite_support_zsmul (c : X → locallyFinsupp X Y)
    (hc : ∀ x, (c x).support ⊆ closure {x}) (D : locallyFinsupp X ℤ) :
    LocallyFinite fun x ↦ (D x • c x).support := by
  intro z
  obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain' z (mem_univ z)
  refine ⟨interior t, interior_mem_nhds.mpr ht, hfin.subset ?_⟩
  rintro x ⟨w, hw, hwt⟩
  have hDx : D x ≠ 0 := fun h ↦ hw (by simp [h])
  have hxw : x ⤳ w := specializes_iff_mem_closure.mpr
    (hc x (Function.mem_support.mpr fun h ↦ hw (by simp [h])))
  exact ⟨interior_subset (hxw.mem_open isOpen_interior hwt), hDx⟩

/-- The linear extension `D ↦ Σ_x D x • c x` of a family `c` of functions with locally finite
support indexed by the points of `X`, with the support of each `c x` in the closure of `x`. -/
noncomputable def linearCombination (c : X → locallyFinsupp X Y)
    (hc : ∀ x, (c x).support ⊆ closure {x}) : locallyFinsupp X ℤ →+ locallyFinsupp X Y where
  toFun D := locallyFiniteSum (fun x ↦ D x • c x) (locallyFinite_support_zsmul c hc D)
  map_zero' := by
    ext y
    simp
  map_add' D D' := by
    ext y
    have hD := finite_support_apply _ (locallyFinite_support_zsmul c hc D) y
    have hD' := finite_support_apply _ (locallyFinite_support_zsmul c hc D') y
    simp only [locallyFiniteSum_apply, Function.locallyFinsuppWithin.coe_add, Pi.add_apply,
      Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply, add_smul]
    exact finsum_add_distrib hD hD'

/-- The linear extension is evaluated pointwise as a `finsum`. -/
lemma linearCombination_apply (c : X → locallyFinsupp X Y)
    (hc : ∀ x, (c x).support ⊆ closure {x}) (D : locallyFinsupp X ℤ) (y : X) :
    linearCombination c hc D y = ∑ᶠ x, D x • c x y :=
  (rfl)

/-- The linear extension sends `n [x]` to `n • c x`. -/
@[simp]
lemma linearCombination_single [DecidableEq X] (c : X → locallyFinsupp X Y)
    (hc : ∀ x, (c x).support ⊆ closure {x}) (x : X) (n : ℤ) :
    linearCombination c hc (Function.locallyFinsuppWithin.single x n) = n • c x := by
  ext y
  rw [linearCombination_apply, finsum_eq_single _ x fun x' hx' ↦ by simp [hx']]
  simp

/-- The linear extension is additive in the family. -/
lemma linearCombination_add (c d : X → locallyFinsupp X Y)
    (hc : ∀ x, (c x).support ⊆ closure {x}) (hd : ∀ x, (d x).support ⊆ closure {x}) :
    linearCombination (fun x ↦ c x + d x)
        (fun x ↦ Function.locallyFinsuppWithin.mem_supported.mp
          (add_mem (Function.locallyFinsuppWithin.mem_supported.mpr (hc x))
            (Function.locallyFinsuppWithin.mem_supported.mpr (hd x)))) =
      linearCombination c hc + linearCombination d hd := by
  ext D y
  have hc' := finite_support_apply _ (locallyFinite_support_zsmul c hc D) y
  have hd' := finite_support_apply _ (locallyFinite_support_zsmul d hd D) y
  simp only [linearCombination_apply, add_apply,
    Function.locallyFinsuppWithin.coe_add, Pi.add_apply, smul_add]
  exact finsum_add_distrib hc' hd'

/-- The support of the linear extension lies in the union of the supports of the `c x` over the
support of `D`. -/
lemma support_linearCombination_subset (c : X → locallyFinsupp X Y)
    (hc : ∀ x, (c x).support ⊆ closure {x}) (D : locallyFinsupp X ℤ) :
    (linearCombination c hc D).support ⊆ ⋃ x ∈ D.support, (c x).support := by
  intro y hy
  rw [Function.mem_support, linearCombination_apply] at hy
  obtain ⟨x, hx⟩ : ∃ x, D x • c x y ≠ 0 := by
    by_contra! h
    exact hy (finsum_eq_zero_of_forall_eq_zero h)
  exact mem_biUnion (x := x) (Function.mem_support.mpr fun h ↦ hx (by simp [h]))
    (Function.mem_support.mpr fun h ↦ hx (by simp [h]))

/-- The linear extension of a function supported in a set `Z` stable under specialization (for
instance a closed set) is supported in `Z`. -/
lemma support_linearCombination_subset_of_stableUnderSpecialization (c : X → locallyFinsupp X Y)
    (hc : ∀ x, (c x).support ⊆ closure {x}) {D : locallyFinsupp X ℤ} {Z : Set X}
    (hZ : StableUnderSpecialization Z) (hD : D.support ⊆ Z) :
    (linearCombination c hc D).support ⊆ Z :=
  (support_linearCombination_subset c hc D).trans <| iUnion₂_subset fun x hx _ hy ↦
    hZ (specializes_iff_mem_closure.mpr (hc x hy)) (hD hx)

/-- The linear extension sends a family with locally finite supports to such a family: an open set
meeting `closure {x}` contains `x`. -/
lemma locallyFinite_support_linearCombination (c : X → locallyFinsupp X Y)
    (hc : ∀ x, (c x).support ⊆ closure {x}) {D : ι → locallyFinsupp X ℤ}
    (hD : LocallyFinite fun i ↦ (D i).support) :
    LocallyFinite fun i ↦ (linearCombination c hc (D i)).support := by
  intro z
  obtain ⟨t, ht, hfin⟩ := hD z
  refine ⟨interior t, interior_mem_nhds.mpr ht, hfin.subset ?_⟩
  rintro i ⟨w, hw, hwt⟩
  obtain ⟨x, hx, hxw⟩ := mem_iUnion₂.mp (support_linearCombination_subset c hc (D i) hw)
  exact ⟨x, hx, interior_subset
    ((specializes_iff_mem_closure.mpr (hc x hxw)).mem_open isOpen_interior hwt)⟩

/-- The linear extension commutes with locally finite sums. -/
lemma linearCombination_locallyFiniteSum (c : X → locallyFinsupp X Y)
    (hc : ∀ x, (c x).support ⊆ closure {x}) (D : ι → locallyFinsupp X ℤ)
    (hD : LocallyFinite fun i ↦ (D i).support) :
    linearCombination c hc (locallyFiniteSum D hD) =
      locallyFiniteSum (fun i ↦ linearCombination c hc (D i))
        (locallyFinite_support_linearCombination c hc hD) := by
  ext y
  obtain ⟨U, hU, hfin⟩ := hD y
  -- The points contributing at `y` lie in `U`, on which only finitely many `D i` are nonzero.
  have hz (i : ι) (hi : i ∉ hfin.toFinset) (x : X) : D i x • c x y = 0 := by
    by_contra h
    have hyx : x ⤳ y := specializes_iff_mem_closure.mpr (hc x (right_ne_zero_of_smul h))
    exact hi (hfin.mem_toFinset.mpr
      ⟨x, left_ne_zero_of_smul h, mem_of_mem_nhds (hyx.nhds_le_nhds hU)⟩)
  have hs (i : ι) : (Function.support fun x ↦ D i x • c x y).Finite :=
    finite_support_apply _ (locallyFinite_support_zsmul c hc (D i)) y
  simp only [linearCombination_apply, locallyFiniteSum_apply]
  rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ fun i hi ↦ by
    by_contra h
    exact hi (finsum_eq_zero_of_forall_eq_zero (hz i h)), ← finsum_sum_comm _ _ fun i _ ↦ hs i]
  refine finsum_congr fun x ↦ ?_
  rw [finsum_smul' (finite_support_apply D hD x)]
  exact finsum_eq_sum_of_support_subset _ fun i hi ↦ by
    by_contra h
    exact hi (hz i h x)

end LinearCombination

end Function.locallyFinsupp
