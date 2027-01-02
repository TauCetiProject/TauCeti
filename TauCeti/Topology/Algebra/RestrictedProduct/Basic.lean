/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.Topology.Algebra.RestrictedProduct.Box
public import TauCeti.Topology.Algebra.RestrictedProduct.Commute
import TauCeti.Topology.Algebra.RestrictedProduct.ContinuousRng
import TauCeti.Topology.Constructions.Pi

/-!
# Integral subgroups of restricted products

This file packages the everywhere-integral part of a restricted product of groups equipped
with topologies.  The reference family used to form the restricted product and a second family of
subgroups are kept separate, so changing the integral model at finitely many indices is
represented without changing the ambient restricted product.  The resulting openness and
compactness statements are the point-set input for maps and decompositions of restricted
products.

It also names the restricted product of a family of groups relative to a family of reference
subgroups, and its product with a distinguished factor carrying no integrality condition. These
are the shapes in which restricted products appear when a family of local groups is assembled
into an adelic one: the finite adelic points, and the full adelic points with the archimedean
factor set apart.

Every neighbourhood of the identity in a restricted product contains the elements lying in the
reference subgroups at every index and trivial on some finite set of indices
(`RestrictedProduct.exists_finset_forall_mem_of_mem_nhds_one`); for discrete factors these form
arbitrarily small open subgroups
(`RestrictedProduct.exists_isOpen_subgroup_subset_of_mem_nhds_one`).
Dividing an element by its coordinates on a finite set of indices trivialises it there
(`RestrictedProduct.div_prod_mulSingle_apply`). The operation `RestrictedProduct.mulIndicator`
retains a point on a finite set and takes value one elsewhere. Its empty-set and insertion
formulas describe the finite multiplicative indicators, which are the products of the components in
the finite set (`RestrictedProduct.mulIndicator_eq_noncommProd`). In the commutative case a point is
the unconditional product of its components (`RestrictedProduct.hasProd_mulSingle`).

For open subgroups `U i`, the everywhere-integral subgroup is also available as an open subgroup
(`integralOpenSubgroup`), the reference level at which test functions and Haar measures on the
restricted product are normalized.

Every construction and theorem here is also stated for additive groups (`integralAddSubgroup`,
`RestrictedProductAddGroup`, `CompactOpenAddSubgroups`, …).

The eventual comparison results are adapted from the FLT project
(`ImperialCollegeLondon/FLT`, file `TopologicalSpace.lean`, source commit
`bc2fe8ff7396469a16c2a6d51d6117f5825d93a0`, FLT PR #1088, Apache 2.0), whose source file
credits Matthew Jasper, Kevin Buzzard, Bhavik Mehta, Ruben Van de Velde, Bryan Wang Peng Jun,
and Pietro Monticone.

## References

* N. Bourbaki, *General Topology*.
* A. Weil, *Basic Number Theory*.
-/

public section

open Filter
open scoped RestrictedProduct

namespace RestrictedProduct

/-- The coercion homomorphism from a restricted product to the full product acts as the
coercion. -/
@[to_additive (attr := simp)]
theorem coeMonoidHom_apply {ι : Type*} {R : ι → Type*} {S : ι → Type*}
    [∀ i, SetLike (S i) (R i)] {B : ∀ i, S i} {𝓕 : Filter ι} [∀ i, Monoid (R i)]
    [∀ i, SubmonoidClass (S i) (R i)] (x : Πʳ i, [R i, B i]_[𝓕]) :
    coeMonoidHom x = ⇑x :=
  rfl

end RestrictedProduct

/-- A family of open subgroups satisfies the openness condition which makes `Πʳ i, [G i, U i]` a
topological group. -/
@[to_additive /-- A family of open additive subgroups satisfies the openness condition which makes
`Πʳ i, [G i, U i]` a topological additive group. -/]
instance OpenSubgroup.fact_forall_isOpen {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] (U : ∀ i, OpenSubgroup (G i)) :
    Fact (∀ i, IsOpen (U i : Set (G i))) :=
  ⟨fun i ↦ (U i).isOpen⟩

namespace TauCeti

universe u v w

variable {ι : Type u} {G : ι → Type v}
variable [∀ i, Group (G i)]

/-- The restricted product of the family `G` relative to the reference subgroups `U`: the
elements of `Π i, G i` whose coordinates lie in `U i` for all but finitely many `i`. -/
@[to_additive /-- The restricted product of the family of additive groups `G` relative to the
reference subgroups `U`: the elements of `Π i, G i` whose coordinates lie in `U i` for all but
finitely many `i`. -/]
abbrev RestrictedProductGroup (U : ∀ i, Subgroup (G i)) :=
  Πʳ i, [G i, (U i : Set (G i))]

/-- A restricted product together with a distinguished factor `H` carrying **no** integrality
condition. -/
@[to_additive /-- A restricted product of additive groups together with a distinguished factor
`H` carrying **no** integrality condition. -/]
abbrev RestrictedProductGroupWithFactor (H : Type w) (U : ∀ i, Subgroup (G i)) :=
  H × RestrictedProductGroup U

/-- The subgroup of a restricted product cut out by a second family of subgroups. -/
@[to_additive /-- The additive subgroup of a restricted product cut out by a second family of
additive subgroups. -/]
def integralSubgroupOf (U V : ∀ i, Subgroup (G i)) :
    Subgroup (Πʳ i, [G i, (U i : Set (G i))]) :=
  (Subgroup.pi Set.univ V).comap RestrictedProduct.coeMonoidHom

/-- Membership means that every coordinate belongs to the corresponding subgroup `V i`. -/
@[to_additive (attr := simp)]
theorem mem_integralSubgroupOf (U V : ∀ i, Subgroup (G i))
    (x : Πʳ i, [G i, (U i : Set (G i))]) :
    x ∈ integralSubgroupOf U V ↔ ∀ i, x i ∈ V i := by
  simp [integralSubgroupOf, Subgroup.mem_pi]

/-- The subgroup whose coordinates lie in the reference subgroup at every index. -/
@[to_additive /-- The additive subgroup whose coordinates lie in the reference subgroup at every
index. -/]
def integralSubgroup (U : ∀ i, Subgroup (G i)) :
    Subgroup (Πʳ i, [G i, (U i : Set (G i))]) :=
  integralSubgroupOf U U

/-- Membership means that every coordinate belongs to the reference subgroup `U i`. -/
@[to_additive (attr := simp)]
theorem mem_integralSubgroup (U : ∀ i, Subgroup (G i))
    (x : Πʳ i, [G i, (U i : Set (G i))]) :
    x ∈ integralSubgroup U ↔ ∀ i, x i ∈ U i := by
  simp [integralSubgroup, mem_integralSubgroupOf]

/-- Cutting the reference family out by itself gives the everywhere-integral subgroup. This is the
definition of `integralSubgroup`; it is not a `simp` lemma, since `simp [integralSubgroup]` would
then loop. -/
@[to_additive]
theorem integralSubgroupOf_self (U : ∀ i, Subgroup (G i)) :
    integralSubgroupOf U U = integralSubgroup U :=
  (rfl)

/-- The subgroup cut out by a family of normal subgroups is normal. -/
@[to_additive /-- The additive subgroup cut out by a family of normal additive subgroups is
normal. -/]
instance normal_integralSubgroupOf (U V : ∀ i, Subgroup (G i)) [h : ∀ i, (V i).Normal] :
    (integralSubgroupOf U V).Normal :=
  ⟨fun x hx g ↦ (mem_integralSubgroupOf U V _).mpr fun i ↦
    (h i).conj_mem _ ((mem_integralSubgroupOf U V x).mp hx i) (g i)⟩

/-- The subgroup of integral points with respect to normal subgroups is normal. -/
@[to_additive /-- The additive subgroup of integral points with respect to normal additive subgroups
is normal. -/]
instance normal_integralSubgroup (U : ∀ i, Subgroup (G i)) [∀ i, (U i).Normal] :
    (integralSubgroup U).Normal :=
  normal_integralSubgroupOf U U

/-- An element of the factor `G i` lies in the subgroup cut out by a family `V` exactly when it lies
in `V i`. -/
@[to_additive /-- An element of the factor `G i` lies in the additive subgroup cut out by a family
`V` exactly when it lies in `V i`. -/]
theorem mulSingle_mem_integralSubgroupOf_iff [DecidableEq ι] {U V : ∀ i, Subgroup (G i)} {i : ι}
    {g : G i} : RestrictedProduct.mulSingle U i g ∈ integralSubgroupOf U V ↔ g ∈ V i := by
  rw [mem_integralSubgroupOf]
  refine ⟨fun h ↦ by simpa using h i, fun hg j ↦ ?_⟩
  obtain rfl | hj := eq_or_ne j i
  · simpa using hg
  · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ hj]

/-- The projection to the factor `G i` of the subgroup cut out by a family `V` is `V i`. -/
@[to_additive (attr := simp) /-- The projection to the factor `G i` of the additive subgroup cut out
by a family `V` is `V i`. -/]
theorem map_evalMonoidHom_integralSubgroupOf (U V : ∀ i, Subgroup (G i)) (i : ι) :
    (integralSubgroupOf U V).map (RestrictedProduct.evalMonoidHom G i) = V i := by
  classical
  refine le_antisymm ?_ fun g hg ↦ ⟨RestrictedProduct.mulSingle U i g,
    mulSingle_mem_integralSubgroupOf_iff.2 hg, by simp⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (mem_integralSubgroupOf U V x).1 hx i

/-- An element which is `1` at `i` lies in the subgroup cut out by a family `V` if its components
at the other indices do. -/
@[to_additive /-- An element which is `0` at `i` lies in the additive subgroup cut out by a family
`V` if its components at the other indices do. -/]
theorem mem_integralSubgroupOf_of_apply_eq_one {U V : ∀ i, Subgroup (G i)} {i : ι}
    {x : Πʳ i, [G i, (U i : Set (G i))]} (hi : x i = 1) (hx : ∀ j ≠ i, x j ∈ V j) :
    x ∈ integralSubgroupOf U V := by
  refine (mem_integralSubgroupOf U V x).2 fun j ↦ ?_
  obtain rfl | hj := eq_or_ne j i
  · exact hi ▸ one_mem _
  · exact hx j hj

/-- Inside a fixed restricted product, the subgroup cut out by a family `V` is contained in the
one cut out by `V'` exactly when `V i ≤ V' i` at every index: the single-coordinate elements
detect every `V i`. -/
@[to_additive]
theorem integralSubgroupOf_le_integralSubgroupOf_iff (U V V' : ∀ i, Subgroup (G i)) :
    integralSubgroupOf U V ≤ integralSubgroupOf U V' ↔ ∀ i, V i ≤ V' i := by
  classical
  refine ⟨fun h i g hg ↦ mulSingle_mem_integralSubgroupOf_iff.1
    (h (mulSingle_mem_integralSubgroupOf_iff.2 hg)), fun h x hx ↦ ?_⟩
  rw [mem_integralSubgroupOf] at hx ⊢
  exact fun i ↦ h i (hx i)

/-- The subgroup cut out by a family `V` lies in the everywhere-integral subgroup exactly when
`V i ≤ U i` at every index. -/
@[to_additive]
theorem integralSubgroupOf_le_integralSubgroup_iff (U V : ∀ i, Subgroup (G i)) :
    integralSubgroupOf U V ≤ integralSubgroup U ↔ ∀ i, V i ≤ U i :=
  integralSubgroupOf_le_integralSubgroupOf_iff U V U

/-- As a subset of `Πʳ i, [G i, U i]`, `integralSubgroupOf U V` is the coordinate box of `V`. -/
@[to_additive
  /-- As a subset of `Πʳ i, [G i, U i]`, `integralAddSubgroupOf U V` is the coordinate box of
  `V`. -/]
theorem coe_integralSubgroupOf_eq_box (U V : ∀ i, Subgroup (G i)) :
    (integralSubgroupOf U V : Set (Πʳ i, [G i, (U i : Set (G i))])) =
      RestrictedProduct.box (fun i ↦ (V i : Set (G i))) := by
  ext x
  simp

/-- As a subset of `Πʳ i, [G i, U i]`, `integralSubgroup U` is the coordinate box of `U`. -/
@[to_additive
  /-- As a subset of `Πʳ i, [G i, U i]`, `integralAddSubgroup U` is the coordinate box of
  `U`. -/]
theorem coe_integralSubgroup_eq_box (U : ∀ i, Subgroup (G i)) :
    (integralSubgroup U : Set (Πʳ i, [G i, (U i : Set (G i))])) =
      RestrictedProduct.box (fun i ↦ (U i : Set (G i))) :=
  coe_integralSubgroupOf_eq_box U U

variable [∀ i, TopologicalSpace (G i)]

/-- Openness when every `V i` is open and the reference subgroup `U i` lies in `V i` at all but
finitely many indices. -/
@[to_additive]
theorem isOpen_integralSubgroupOf_of_eventually_le (U V : ∀ i, Subgroup (G i))
    (hV : ∀ i, IsOpen (V i : Set (G i))) (hUV : ∀ᶠ i in cofinite, U i ≤ V i) :
    IsOpen (integralSubgroupOf U V : Set (Πʳ i, [G i, (U i : Set (G i))])) := by
  rw [coe_integralSubgroupOf_eq_box]
  exact RestrictedProduct.isOpen_box hV hUV

/-- Compactness when every `V i` is compact and lies in the reference subgroup `U i` at all but
finitely many indices. -/
@[to_additive]
theorem isCompact_integralSubgroupOf_of_eventually_le (U V : ∀ i, Subgroup (G i))
    (hV : ∀ i, IsCompact (V i : Set (G i))) (hVU : ∀ᶠ i in cofinite, V i ≤ U i) :
    IsCompact (integralSubgroupOf U V : Set (Πʳ i, [G i, (U i : Set (G i))])) := by
  rw [coe_integralSubgroupOf_eq_box]
  exact RestrictedProduct.isCompact_box hV hVU

/-- Openness of the everywhere-integral subgroup from coordinatewise openness. -/
@[to_additive]
theorem isOpen_integralSubgroup (U : ∀ i, Subgroup (G i))
    (hU : ∀ i, IsOpen (U i : Set (G i))) :
    IsOpen (integralSubgroup U : Set (Πʳ i, [G i, (U i : Set (G i))])) := by
  rw [← integralSubgroupOf_self]
  exact isOpen_integralSubgroupOf_of_eventually_le U U hU (.of_forall fun _ ↦ le_rfl)

/-- Compactness of the everywhere-integral subgroup needs only coordinatewise compactness. -/
@[to_additive]
theorem isCompact_integralSubgroup (U : ∀ i, Subgroup (G i))
    (hK : ∀ i, IsCompact (U i : Set (G i))) :
    IsCompact (integralSubgroup U : Set (Πʳ i, [G i, (U i : Set (G i))])) := by
  rw [← integralSubgroupOf_self]
  exact isCompact_integralSubgroupOf_of_eventually_le U U hK (.of_forall fun _ ↦ le_rfl)

/-- The open subgroup `∏ i, U i` of the restricted product `Πʳ i, [G i, U i]`, consisting of the
points all of whose coordinates are integral: `integralSubgroup` as an open subgroup. -/
@[to_additive /-- The open additive subgroup `∏ i, U i` of the restricted product
`Πʳ i, [G i, U i]`, consisting of the points all of whose coordinates are integral:
`integralAddSubgroup` as an open additive subgroup. -/]
def integralOpenSubgroup (U : ∀ i, OpenSubgroup (G i)) :
    OpenSubgroup (Πʳ i, [G i, (U i : Set (G i))]) where
  toSubgroup := integralSubgroup fun i ↦ (U i).toSubgroup
  isOpen' := isOpen_integralSubgroup _ fun i ↦ (U i).isOpen

section IntegralOpenSubgroup

variable {U : ∀ i, OpenSubgroup (G i)}

/-- The subgroup underlying `integralOpenSubgroup U` is `integralSubgroup`. -/
@[to_additive (attr := simp)
  /-- The additive subgroup underlying `integralOpenAddSubgroup U` is `integralAddSubgroup`. -/]
theorem toSubgroup_integralOpenSubgroup :
    (integralOpenSubgroup U).toSubgroup = integralSubgroup fun i ↦ (U i).toSubgroup :=
  (rfl)

/-- Membership means that every coordinate belongs to the reference subgroup `U i`. -/
@[to_additive (attr := simp)]
theorem mem_integralOpenSubgroup {x : Πʳ i, [G i, (U i : Set (G i))]} :
    x ∈ integralOpenSubgroup U ↔ ∀ i, x i ∈ U i :=
  mem_integralSubgroup (fun i ↦ (U i).toSubgroup) x

/-- As a subset of `Πʳ i, [G i, U i]`, `integralOpenSubgroup U` is the coordinate box of `U`. -/
@[to_additive
  /-- As a subset of `Πʳ i, [G i, U i]`, `integralOpenAddSubgroup U` is the coordinate box of
  `U`. -/]
theorem coe_integralOpenSubgroup_eq_box :
    (integralOpenSubgroup U : Set (Πʳ i, [G i, (U i : Set (G i))])) =
      RestrictedProduct.box (fun i ↦ (U i : Set (G i))) :=
  coe_integralSubgroup_eq_box fun i ↦ (U i).toSubgroup

/-- The open subgroup `∏ i, U i` is compact when every `U i` is. -/
@[to_additive /-- The open additive subgroup `∏ i, U i` is compact when every `U i` is. -/]
theorem isCompact_integralOpenSubgroup (hU : ∀ i, IsCompact (U i : Set (G i))) :
    IsCompact (integralOpenSubgroup U : Set (Πʳ i, [G i, (U i : Set (G i))])) :=
  isCompact_integralSubgroup (fun i ↦ (U i).toSubgroup) hU

end IntegralOpenSubgroup

/-- A family of compact open additive subgroups, one in each factor. -/
structure CompactOpenAddSubgroups (G : ι → Type v) [∀ i, AddGroup (G i)]
    [∀ i, TopologicalSpace (G i)] where
  /-- The compact open additive subgroup chosen in each factor. -/
  addSubgroup : ∀ i, OpenAddSubgroup (G i)
  /-- Compactness of the chosen additive subgroup in each factor. -/
  isCompact_addSubgroup : ∀ i, IsCompact (addSubgroup i : Set (G i))

/-- A family of compact open subgroups, one in each factor. -/
@[to_additive CompactOpenAddSubgroups]
structure CompactOpenSubgroups (G : ι → Type v) [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] where
  /-- The compact open subgroup chosen in each factor. -/
  subgroup : ∀ i, OpenSubgroup (G i)
  /-- Compactness of the chosen subgroup in each factor. -/
  isCompact_subgroup : ∀ i, IsCompact (subgroup i : Set (G i))

@[to_additive (attr := ext)]
theorem CompactOpenSubgroups.ext {K L : CompactOpenSubgroups G}
    (h : K.subgroup = L.subgroup) : K = L := by
  cases K
  cases L
  cases h
  rfl

end TauCeti

namespace RestrictedProduct

open Topology TauCeti

variable {ι : Type*}

/-- Every neighbourhood of `1` in a restricted product contains the elements lying in the
reference subobjects at every index and equal to `1` on some finite set of indices. -/
@[to_additive /-- Every neighbourhood of `0` in a restricted product contains the elements lying
in the reference subobjects at every index and vanishing on some finite set of indices. -/]
theorem exists_finset_forall_mem_of_mem_nhds_one {R : ι → Type*} [∀ i, One (R i)]
    [∀ i, TopologicalSpace (R i)] {S : ι → Type*} [∀ i, SetLike (S i) (R i)]
    [∀ i, OneMemClass (S i) (R i)] {C : ∀ i, S i} {s : Set (Πʳ i, [R i, (C i : Set (R i))])}
    (hs : s ∈ 𝓝 1) :
    ∃ T : Finset ι, ∀ z : Πʳ i, [R i, (C i : Set (R i))],
      (∀ i, z i ∈ C i) → (∀ i ∈ T, z i = 1) → z ∈ s := by
  let f := structureMap R (fun i ↦ (C i : Set (R i))) cofinite
  have hf : Continuous f := isEmbedding_structureMap.continuous
  have hs' : f ⁻¹' s ∈ 𝓝 (fun i ↦ ⟨1, one_mem (C i)⟩ : ∀ i, (C i : Set (R i))) :=
    hf.continuousAt.preimage_mem_nhds hs
  obtain ⟨T, hT⟩ := TauCeti.exists_finset_forall_mem_of_mem_nhds hs'
  exact ⟨T, fun z hz hzT ↦ hT (fun i ↦ ⟨z i, hz i⟩) fun i hi ↦ Subtype.ext (hzT i hi)⟩

/-- A restricted product of discrete groups has arbitrarily small open subgroups: every
neighbourhood of `1` contains the open subgroup of the elements lying in the reference subgroups
at every index and equal to `1` on some finite set of indices. -/
@[to_additive /-- A restricted product of discrete additive groups has arbitrarily small open
additive subgroups: every neighbourhood of `0` contains the open additive subgroup of the elements
lying in the reference subgroups at every index and vanishing on some finite set of indices. -/]
theorem exists_isOpen_subgroup_subset_of_mem_nhds_one {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, DiscreteTopology (G i)] {C : ∀ i, Subgroup (G i)}
    {s : Set (Πʳ i, [G i, (C i : Set (G i))])} (hs : s ∈ 𝓝 1) :
    ∃ (T : Finset ι) (V : Subgroup (Πʳ i, [G i, (C i : Set (G i))])),
      (∀ z, z ∈ V ↔ (∀ i, z i ∈ C i) ∧ ∀ i ∈ T, z i = 1) ∧
        IsOpen (SetLike.coe V) ∧ SetLike.coe V ⊆ s := by
  classical
  obtain ⟨T, hT⟩ := exists_finset_forall_mem_of_mem_nhds_one hs
  -- `V` is cut out by the trivial subgroup on `T` and by the reference subgroup off `T`.
  have hV (z : Πʳ i, [G i, (C i : Set (G i))]) :
      z ∈ integralSubgroupOf C (fun i ↦ if i ∈ T then ⊥ else C i) ↔
        (∀ i, z i ∈ C i) ∧ ∀ i ∈ T, z i = 1 := by
    rw [mem_integralSubgroupOf, ← forall_and]
    refine forall_congr' fun i ↦ ?_
    by_cases hi : i ∈ T
    · simpa [hi] using fun h : z i = 1 ↦ h ▸ one_mem (C i)
    · simp [hi]
  exact ⟨T, _, hV, isOpen_integralSubgroupOf_of_eventually_le C _ (fun _ ↦ isOpen_discrete _)
      (T.eventually_cofinite_notMem.mono fun i hi ↦ by simp [hi]),
    fun z hz ↦ hT z ((hV z).1 hz).1 ((hV z).1 hz).2⟩

/-- Dividing `y` by its coordinates at a finite set `T` of indices leaves an element equal to `1`
on `T` and agreeing with `y` off `T`. -/
@[to_additive /-- Subtracting from `y` its coordinates at a finite set `T` of indices leaves an
element vanishing on `T` and agreeing with `y` off `T`. -/]
theorem div_prod_mulSingle_apply [DecidableEq ι] {G : ι → Type*} [∀ i, CommGroup (G i)]
    {S : ι → Type*} [∀ i, SetLike (S i) (G i)] [∀ i, SubgroupClass (S i) (G i)] {C : ∀ i, S i}
    (y : Πʳ i, [G i, (C i : Set (G i))]) (T : Finset ι) (i : ι) :
    (y / ∏ j ∈ T, mulSingle C j (y j)) i = if i ∈ T then 1 else y i := by
  have hprod : (∏ j ∈ T, mulSingle C j (y j)) i = if i ∈ T then y i else 1 :=
    (map_prod (evalMonoidHom (B := C) (𝓕 := cofinite) G i) _ T).trans
      (Finset.prod_pi_mulSingle i (fun j ↦ y j) T)
  rw [div_apply, hprod]
  split_ifs <;> simp

section MulIndicator

variable [DecidableEq ι] {G A : ι → Type*}
  [∀ i, SetLike (A i) (G i)] {B : ∀ i, A i}

section One

variable [∀ i, One (G i)] [∀ i, OneMemClass (A i) (G i)]

/-- The multiplicative indicator of a restricted-product element keeps its coordinates in `S`
and takes value one elsewhere. -/
@[to_additive /-- The indicator of a restricted-product element keeps its coordinates in `S`
and takes value zero elsewhere. -/]
def mulIndicator (x : Πʳ i, [G i, B i]) (S : Finset ι) : Πʳ i, [G i, B i] :=
  ⟨fun i ↦ if i ∈ S then x i else 1,
    Filter.Eventually.mono S.finite_toSet.compl_mem_cofinite fun i hi ↦ by
      dsimp only
      split_ifs with hiS
      · exact (hi hiS).elim
      · exact one_mem (B i)⟩

/-- The multiplicative indicator agrees with the original element on the finite set. -/
@[to_additive (attr := simp) /-- The indicator agrees with the original element
on the finite set. -/]
theorem mulIndicator_apply (x : Πʳ i, [G i, B i]) (S : Finset ι) (i : ι) :
    x.mulIndicator S i = if i ∈ S then x i else 1 := (rfl)

/-- The multiplicative indicator of the empty set is the identity element. -/
@[to_additive (attr := simp) /-- The indicator of the empty set is the zero element. -/]
theorem mulIndicator_empty (x : Πʳ i, [G i, B i]) : x.mulIndicator ∅ = 1 := by
  ext i
  simp

end One

/-- Inserting a new index into the multiplicative indicator multiplies it by the single element. -/
@[to_additive /-- Inserting a new index into the indicator adds
the corresponding single element. -/]
theorem mulIndicator_insert [∀ i, MulOneClass (G i)] [∀ i, SubmonoidClass (A i) (G i)]
    (x : Πʳ i, [G i, B i]) {i : ι} {S : Finset ι} (hi : i ∉ S) :
    x.mulIndicator (insert i S) = mulSingle B i (x i) * x.mulIndicator S := by
  ext j
  rw [mul_apply]
  by_cases hji : j = i
  · subst j
    simp [hi]
  · simp [hji, mulSingle_eq_of_ne _ _ hji]

/-- The multiplicative indicator on a finite set is the product of the components in that set, which
commute with each other. -/
@[to_additive /-- The indicator on a finite set is the sum of the components in that set, which
commute with each other. -/]
theorem mulIndicator_eq_noncommProd [∀ i, Monoid (G i)] [∀ i, SubmonoidClass (A i) (G i)]
    (x : Πʳ i, [G i, B i]) (S : Finset ι) :
    x.mulIndicator S =
      S.noncommProd (fun i ↦ mulSingle B i (x i)) (pairwise_commute_mulSingle x S) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [mulIndicator_insert x hi, ih, Finset.noncommProd_insert_of_notMem _ _ _ _ hi]

/-- An element of a restricted product is the limit of its multiplicative indicators on finite
sets. -/
@[to_additive /-- An element of a restricted product is the limit of its indicators on finite
sets. -/]
theorem tendsto_mulIndicator_atTop [∀ i, One (G i)] [∀ i, OneMemClass (A i) (G i)]
    [∀ i, TopologicalSpace (G i)] (x : Πʳ i, [G i, B i]) :
    Tendsto (fun S : Finset ι ↦ x.mulIndicator S) atTop (𝓝 x) := by
  -- The indicators lie in the reference sets wherever `x` does.
  refine (TauCeti.tendsto_restrictedProduct_iff_of_eventually_mem
    (le_principal_iff.mpr x.eventually) (.of_forall fun S i hi ↦ ?_)).mpr fun i ↦ ?_
  · rw [mulIndicator_apply]
    split_ifs
    exacts [hi, one_mem _]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop {i}] with S hS
    rw [mulIndicator_apply, ite_eq_left (hS (Finset.mem_singleton_self i))]

/-- **An element of a restricted product is the product of its components**: `x` is the
unconditional product of the elements `mulSingle B i (x i)` supported at one index. -/
@[to_additive /-- **An element of a restricted product is the sum of its components**: `x` is the
unconditional sum of the elements `single B i (x i)` supported at one index. -/]
theorem hasProd_mulSingle [∀ i, CommMonoid (G i)] [∀ i, SubmonoidClass (A i) (G i)]
    [∀ i, TopologicalSpace (G i)] (x : Πʳ i, [G i, B i]) :
    HasProd (fun i ↦ mulSingle B i (x i)) x := by
  have h (S : Finset ι) : ∏ i ∈ S, mulSingle B i (x i) = x.mulIndicator S := by
    rw [mulIndicator_eq_noncommProd, Finset.noncommProd_eq_prod]
  rw [HasProd, SummationFilter.unconditional_filter, funext h]
  exact tendsto_mulIndicator_atTop x

end MulIndicator

end RestrictedProduct
