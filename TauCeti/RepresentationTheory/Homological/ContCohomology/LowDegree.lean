/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.ContinuousMap.Algebra
public import TauCeti.GroupTheory.GroupAction.FixedPoints
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Topology

import Mathlib.Tactic.Abel
import TauCeti.Topology.Algebra.GroupAction.Discrete
import TauCeti.Topology.Discrete
import TauCeti.Topology.LocallyConstant.Compact

/-!
# The explicit low-degree complex of continuous cochains

Continuous cochain cohomology of a topological group `G` acting on a topological module `M` is
computed in low degrees by an explicit complex of *plain functions carrying continuity as a
predicate*: `C¹` is the additive subgroup of continuous elements of `G → M` and `C²` the
subgroup of continuous elements of `G × G → M`. This file builds that complex, its differentials,
its cocycles and coboundaries, and the three low-degree cohomology groups

```text
H⁰(G, M) = M^G,   H¹(G, M) = Z¹/B¹,   H²(G, M) = Z²/B².
```

## Main definitions

* `TauCeti.ContCohomology.C1`, `TauCeti.ContCohomology.C2`: the continuous cochains.
* `TauCeti.ContCohomology.d0`, `d1`, `d2`: the inhomogeneous differentials, as additive
  homomorphisms of the ambient function groups.
* `TauCeti.ContCohomology.Z1`, `Z2`: the continuous cocycles, `Cⁱ ⊓ ker dⁱ`.
* `TauCeti.ContCohomology.B1`, `B2`: the coboundaries, `range d⁰` and the image `d¹(C¹)` of the
  *continuous* `1`-cochains.
* `TauCeti.ContCohomology.H0`, `H1`, `H2`, their class maps `H1pi`, `H2pi`, and the discrete
  carriers `DiscreteH1`, `DiscreteH2` used by the comparison with canonical cohomology, together
  with their identifications `discreteH1Equiv`, `discreteH2Equiv` with `H1` and `H2`.
* `TauCeti.ContCohomology.sumCocycle`: the additive map sending a finite-group `2`-cocycle to
  the invariant obtained by summing it over its first argument.
* `TauCeti.ContCohomology.explicitMap0`: the compatible-pair pullback on the explicit degree-zero
  carrier, with `TauCeti.ContCohomology.explicitRes0` and `explicitCoeff0` its two named
  instances.

## Main statements

* `TauCeti.ContCohomology.d1_comp_d0` and `TauCeti.ContCohomology.d2_comp_d1`: `d ∘ d = 0`.
* `TauCeti.ContCohomology.mem_ker_d0_iff_of_mk_smul_eq`: for an action factoring through `G ⧸ U`,
  the kernel of `d⁰` is the group of vectors fixed by `G ⧸ U`.
* `TauCeti.ContCohomology.continuous_d0_of_isOpen`: the coboundary of a vector fixed by an open
  subgroup is continuous, whatever the topology of `M`.
* `TauCeti.ContCohomology.exists_continuous_d0_eq`: for `G` compact and `M` discrete, a continuous
  family of `1`-coboundaries is the family of coboundaries of a continuous family in `M`.
* `TauCeti.ContCohomology.continuous_mk_discreteH1`: for `G` compact and `M` discrete, the class in
  `DiscreteH1 G M` of a continuous family of `1`-cocycles is continuous.
* `TauCeti.ContCohomology.B1_le_Z1` and `TauCeti.ContCohomology.B2_le_Z2`: the form of `d ∘ d = 0`
  that the two quotients need, coboundaries being continuous.
* `TauCeti.ContCohomology.B1_le_Z1_of_continuous_smul`: `B¹ ≤ Z¹` as soon as every orbit map
  `g ↦ g • m` is continuous, with `TauCeti.ContCohomology.B1_le_Z1_of_isOpen_stabilizer` its form
  for open stabilizers.
* `TauCeti.ContCohomology.mem_Z1_of_injective_comp_mem_Z1` and `mem_Z2_of_injective_comp_mem_Z2`:
  continuous cocycles descend along an injective equivariant map into a discrete module, whatever
  the topology of the source, with `mem_Z1_of_injective_comp_eq_d0` and
  `mem_Z2_of_injective_comp_eq_d1` their forms over a coboundary.
  `TauCeti.ContCohomology.mem_Z2_of_continuous_of_injective_comp_mem_Z2` is the version for a
  continuous `2`-cochain and arbitrary topological coefficients.
* `TauCeti.ContCohomology.subsingleton_H1_of_subsingleton` and
  `subsingleton_H2_of_subsingleton`: a trivial group has vanishing `H¹` and `H²`.
* `TauCeti.ContCohomology.subsingleton_H1_of_subsingleton_coefficients` and
  `subsingleton_H2_of_subsingleton_coefficients`: a zero coefficient group has vanishing `H¹` and
  `H²`.
* `TauCeti.ContCohomology.nsmul_H1_eq_zero` and `nsmul_H2_eq_zero`: `H¹(G, M)` and `H²(G, M)`
  are killed by whatever kills the coefficients `M`.
* `TauCeti.ContCohomology.natCard_nsmul_H1_eq_zero` and `natCard_nsmul_H2_eq_zero`: `H¹(G, M)` and
  `H²(G, M)` are killed by `Nat.card G`.
* `TauCeti.ContCohomology.H1EquivOfSmulEqSelf`: for a trivial action, `H¹(G, M)` is the group of
  continuous homomorphisms `G →ₜ* Multiplicative M`. This is the statement that makes `H¹` of a
  profinite group computable, and it is false without continuity.
* `TauCeti.ContCohomology.subsingleton_H1_of_isAddTorsionFree` and
  `subsingleton_H1_of_finite_of_isAddTorsionFree`: for a trivial action on a torsion-free `M`,
  `H¹(G, M) = 0` if `G` is compact and `M` discrete, or if `G` is finite.

## Implementation notes

The differentials and the cocycle identities follow the conventions of Mathlib's
`Mathlib/RepresentationTheory/Homological/GroupCohomology/LowDegree.lean`:

```text
(d⁰ m) g       = g • m - m,
(d¹ f) (g, h)  = g • f h - f (g * h) + f g,
(d² f) (g, h, j) = g • f (h, j) - f (g * h, j) + f (g, h * j) - f (g, h).
```

The cocycle conditions are spelled by Mathlib's unbundled predicates
`groupCohomology.IsCocycle₁` and `groupCohomology.IsCocycle₂`, and
`TauCeti.ContCohomology.d1_apply_eq_zero_iff` and `d2_apply_eq_zero_iff` identify them with the
vanishing of the differentials, so that `Zⁱ = Cⁱ ⊓ ker dⁱ` — which is how `Z1` and `Z2` are
*defined*, taking their closure under the group operations from `AddMonoidHom.ker` — is stated in
that spelling by `mem_Z1_iff` and `mem_Z2_iff`.

Mathlib's bundled `groupCohomology.cocycles₁` and `cocycles₂` are *not* reused here: Mathlib's
low-degree group cohomology API states them for `Rep k G` with `k` and `G` in a single universe
(its binders are `{k G : Type u}`), and the coefficient modules of a profinite group have to be
allowed to live in the group's universe with a small coefficient ring such as `ℤ`. The unbundled
`IsCocycle₁`/`IsCocycle₂` predicates, which Mathlib provides for exactly this purpose, carry no
such constraint and are consumed directly. The cochain groups themselves are Mathlib's
`continuousAddSubgroup`.

The trivial-action results are the continuous analogues of Mathlib's
`groupCohomology.cocycles₁IsoOfIsTrivial`, `groupCohomology.coboundaries₁_eq_bot_of_isTrivial` and
`groupCohomology.H1IsoOfIsTrivial`, in the same order and with the same proof plan; they are
restated for the unbundled classes because the Mathlib versions are stated for `Rep k G`.

Cochains are not normalised. The identities at the unit, `f 1 = 0` in degree `1` and
`f (1, g) = f (1, 1)`, `f (g, 1) = g • f (1, 1)` in degree `2`, are the lemmas
`map_one_of_mem_Z1`, `map_one_fst_of_mem_Z2` and `map_one_snd_of_mem_Z2`, never definitional
conditions.

`H1` and `H2` divide `Z¹` and `Z²` by the coboundaries *viewed inside the cocycles*, in the
`AddSubgroup.addSubgroupOf` spelling, so that no proof term enters either quotient subgroup. Each
carrier retains a continuous unital monoid action through `TauCeti.ContCohomology.B1_le_Z1`,
respectively `B2_le_Z2`, so the subgroup divided out is always the whole of
`B¹`, respectively `B²`, and never the intersection `B ⊓ Z` that `addSubgroupOf` would cut out at a
weaker generality; `AddSubgroup.map_addSubgroupOf_eq_of_le` turns those inclusions into that
identity whenever a consumer needs it spelled out. The two carriers therefore sit in separate
sections:
`H¹` needs `G` to be a monoid acting continuously, and `H²` needs a continuous multiplication on
`G` besides, because `d¹` has to preserve continuity for `B² = d¹(C¹)` to consist of cocycles.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Ch. I, §2: the
  cohomology of a profinite group computed by the inhomogeneous complex of continuous cochains,
  which is the complex built here in degrees `≤ 2`.
-/

public section

namespace TauCeti.ContCohomology

universe u v w

section Cochains

variable (G : Type u) [TopologicalSpace G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]

/-- The continuous `1`-cochains: the additive subgroup of continuous elements of `G → M`.

Continuity is a predicate on a plain function rather than a bundled `C(G, M)`, matching the shape
of Mathlib's `groupCohomology.cocycles₁ : Submodule k (G → A)`. -/
def C1 : AddSubgroup (G → M) := continuousAddSubgroup G M

/-- The continuous `2`-cochains: the continuous `1`-cochains of the domain `G × G`. -/
def C2 : AddSubgroup (G × G → M) := C1 (G × G) M

variable {G M}

/-- Membership in `C¹` is continuity. -/
@[simp]
theorem mem_C1_iff {f : G → M} : f ∈ C1 G M ↔ Continuous f := (Iff.rfl)

/-- Membership in `C²` is continuity. -/
@[simp]
theorem mem_C2_iff {f : G × G → M} : f ∈ C2 G M ↔ Continuous f := mem_C1_iff

/-- The degree-`2` cochains are the degree-`1` cochains of `G × G`. This is how `C²` is defined,
but the definition is not exposed outside this file, so the identity is recorded as a theorem for
consumers that have to move between the two spellings. -/
theorem C2_eq_C1 : C2 G M = C1 (G × G) M := (rfl)

/-- Over a discrete group every `1`-cochain is continuous. -/
@[simp]
theorem C1_eq_top [DiscreteTopology G] : C1 G M = ⊤ :=
  (AddSubgroup.eq_top_iff' _).2 fun _ => mem_C1_iff.2 continuous_of_discreteTopology

/-- Over a discrete group every `2`-cochain is continuous: `G × G` is discrete too. -/
@[simp]
theorem C2_eq_top [DiscreteTopology G] : C2 G M = ⊤ := C1_eq_top (G := G × G) (M := M)

end Cochains

section Differentials

section Degree0

/-! Degree `0` needs nothing of `G` but a distributive scalar action. -/

variable (G : Type u) (M : Type v) [AddCommGroup M] [DistribSMul G M]

/-- The degree-`0` differential `(d⁰ m) g = g • m - m`. -/
def d0 : M →+ (G → M) where
  toFun m := fun g => g • m - m
  map_zero' := by ext g; simp
  map_add' m m' := by ext g; simp only [Pi.add_apply, smul_add]; abel

/-- The `1`-coboundaries `B¹ = range d⁰`, defined as an algebraic range. Under a continuous
action, `TauCeti.ContCohomology.B1_le_C1` shows that these cochains are continuous. -/
def B1 : AddSubgroup (G → M) := (d0 G M).range

/-- The image of `d⁰` is `B¹`. -/
theorem range_d0 : (d0 G M).range = B1 G M := (rfl)

variable {G M}

/-- The defining formula for `d⁰`. -/
@[simp]
theorem d0_apply (m : M) (g : G) : d0 G M m g = g • m - m := (rfl)

/-- An equivariant additive map commutes with the degree-`0` differential. -/
theorem map_d0_apply {N : Type w} [AddCommGroup N] [DistribSMul G N] (φ : M →+ N)
    (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) (m : M) (g : G) :
    φ (d0 G M m g) = d0 G N (φ m) g := by
  simp only [d0_apply, map_sub, hφ]

/-- Membership in `B¹` is Mathlib's unbundled `1`-coboundary condition. -/
@[simp]
theorem mem_B1_iff {f : G → M} : f ∈ B1 G M ↔ groupCohomology.IsCoboundary₁ f := by
  simp only [B1, AddMonoidHom.mem_range, groupCohomology.IsCoboundary₁, funext_iff, d0_apply]

/-- The introduction rule for `B¹`: every `d⁰`-image is a `1`-coboundary.

This is deliberately not `@[simp]`: `mem_B1_iff` already rewrites the left-hand side to
`groupCohomology.IsCoboundary₁ (d0 G M m)`. -/
theorem d0_mem_B1 (m : M) : d0 G M m ∈ B1 G M :=
  AddMonoidHom.mem_range.2 ⟨m, rfl⟩

/-- **A continuous family of `1`-coboundaries has continuous primitives.** Let `G` be compact and
`M` discrete. If `φ x` is a `1`-coboundary for every `x` in a space `X`, and `φ x g` is continuous
in `(x, g)`, then `φ x = d⁰ (F x)` for a continuous `F : X → M`: the cochain `φ x` is locally
constant in `x`, and `F x` can be chosen as a function of it. -/
theorem exists_continuous_d0_eq [TopologicalSpace G] [CompactSpace G] [TopologicalSpace M]
    [DiscreteTopology M] {X : Type*} [TopologicalSpace X] {φ : X → G → M}
    (hφ : Continuous (Function.uncurry φ)) (h : ∀ x, φ x ∈ B1 G M) :
    ∃ F : X → M, Continuous F ∧ ∀ x, d0 G M (F x) = φ x := by
  choose A hA using fun ψ : B1 G M => AddMonoidHom.mem_range.1 ψ.property
  have hloc : IsLocallyConstant fun x => (⟨φ x, h x⟩ : B1 G M) := .desc _ Subtype.val
    (.of_uncurry ((IsLocallyConstant.iff_continuous _).2 hφ)) Subtype.val_injective
  exact ⟨_, (hloc.comp A).continuous, fun x => hA ⟨φ x, h x⟩⟩

section TrivialAction

variable (htriv : ∀ (g : G) (m : M), g • m = m)
include htriv

/-- For a trivial action `d⁰` vanishes. -/
theorem d0_eq_zero_of_smul_eq_self : d0 G M = 0 :=
  AddMonoidHom.ext fun m => funext fun g => by simp [htriv g m]

/-- For a trivial action there are no nonzero `1`-coboundaries. -/
theorem B1_eq_bot_of_smul_eq_self : B1 G M = ⊥ :=
  AddMonoidHom.range_eq_bot_iff.2 (d0_eq_zero_of_smul_eq_self htriv)

end TrivialAction

end Degree0

section CocycleConditions

/-! The higher differentials and the cocycle conditions they cut out need a multiplication on `G`
and no more, which is the level at which Mathlib states `groupCohomology.IsCocycle₁` and
`IsCocycle₂`. -/

variable (G : Type u) [Mul G] (M : Type v) [AddCommGroup M] [DistribSMul G M]

/-- The degree-`1` differential `(d¹ f) (g, h) = g • f h - f (g * h) + f g`. -/
def d1 : (G → M) →+ (G × G → M) where
  toFun f := fun q => q.1 • f q.2 - f (q.1 * q.2) + f q.1
  map_zero' := by ext q; simp
  map_add' f f' := by ext q; simp only [Pi.add_apply, smul_add]; abel

/-- The degree-`2` differential
`(d² f) (g, h, j) = g • f (h, j) - f (g * h, j) + f (g, h * j) - f (g, h)`. -/
def d2 : (G × G → M) →+ (G × G × G → M) where
  toFun f := fun q => q.1 • f (q.2.1, q.2.2) - f (q.1 * q.2.1, q.2.2) + f (q.1, q.2.1 * q.2.2)
    - f (q.1, q.2.1)
  map_zero' := by ext q; simp
  map_add' f f' := by ext q; simp only [Pi.add_apply, smul_add]; abel

variable {G M}

/-- The defining formula for `d¹`. -/
@[simp]
theorem d1_apply (f : G → M) (g h : G) : d1 G M f (g, h) = g • f h - f (g * h) + f g := (rfl)

/-- An equivariant additive map commutes with the degree-`1` differential. -/
theorem map_d1_apply {N : Type w} [AddCommGroup N] [DistribSMul G N] (φ : M →+ N)
    (hφ : ∀ (g : G) (m : M), φ (g • m) = g • φ m) (f : G → M) (g h : G) :
    φ (d1 G M f (g, h)) = d1 G N (fun x => φ (f x)) (g, h) := by
  simp only [d1_apply, map_add, map_sub, hφ]

/-- The defining formula for `d²`. -/
@[simp]
theorem d2_apply (f : G × G → M) (g h j : G) :
    d2 G M f (g, h, j) = g • f (h, j) - f (g * h, j) + f (g, h * j) - f (g, h) := (rfl)

/-- A `1`-cochain is killed by `d¹` exactly when it is a `1`-cocycle. Together with Mathlib's
`AddMonoidHom.mem_ker` this is the description of `ker d¹` that `Z¹` is built from. -/
@[simp]
theorem d1_apply_eq_zero_iff {f : G → M} :
    d1 G M f = 0 ↔ groupCohomology.IsCocycle₁ f := by
  simp only [funext_iff, Prod.forall, groupCohomology.IsCocycle₁, d1_apply, Pi.zero_apply]
  exact forall₂_congr fun g h => by rw [sub_add_eq_add_sub, sub_eq_zero, eq_comm]

/-- A `2`-cochain is killed by `d²` exactly when it is a `2`-cocycle. -/
@[simp]
theorem d2_apply_eq_zero_iff {f : G × G → M} :
    d2 G M f = 0 ↔ groupCohomology.IsCocycle₂ f := by
  simp only [funext_iff, Prod.forall, groupCohomology.IsCocycle₂, d2_apply, Pi.zero_apply]
  refine forall₃_congr fun g h j => ?_
  rw [← sub_eq_zero (a := f (g * h, j) + f (g, h)), ← neg_eq_zero]
  exact Eq.congr_left (by abel)

end CocycleConditions

section ComplexDegreeZero

/-! `d¹ ∘ d⁰ = 0` needs only an associative scalar action, without a unit or associativity
of the multiplication on `G`. -/

variable (G : Type u) [Mul G] (M : Type v) [AddCommGroup M] [DistribSMul G M]
  [IsScalarTower G G M]

/-- `d¹ ∘ d⁰ = 0`. -/
theorem d1_comp_d0 : (d1 G M).comp (d0 G M) = 0 := by
  refine AddMonoidHom.ext fun m => funext fun q => ?_
  obtain ⟨g, h⟩ := q
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, d1_apply, d0_apply,
    zero_apply, Pi.zero_apply, smul_sub, ← smul_assoc, smul_eq_mul]
  abel

variable {G M}

/-- `d¹ ∘ d⁰ = 0`, evaluated at a `0`-cochain. -/
@[simp]
theorem d1_comp_d0_apply (m : M) : d1 G M (d0 G M m) = 0 :=
  DFunLike.congr_fun (d1_comp_d0 G M) m

end ComplexDegreeZero

section ComplexDegreeOne

/-! `d² ∘ d¹ = 0` additionally needs associativity of the multiplication on `G`. -/

variable (G : Type u) [Semigroup G] (M : Type v) [AddCommGroup M] [DistribSMul G M]
  [IsScalarTower G G M]

/-- `d² ∘ d¹ = 0`. -/
theorem d2_comp_d1 : (d2 G M).comp (d1 G M) = 0 := by
  refine AddMonoidHom.ext fun f => funext fun q => ?_
  obtain ⟨g, h, j⟩ := q
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, d2_apply, d1_apply,
    zero_apply, Pi.zero_apply, smul_sub, smul_add, ← smul_assoc, smul_eq_mul,
    mul_assoc]
  abel

variable {G M}

/-- `d² ∘ d¹ = 0`, evaluated at a `1`-cochain. -/
@[simp]
theorem d2_comp_d1_apply (f : G → M) : d2 G M (d1 G M f) = 0 :=
  DFunLike.congr_fun (d2_comp_d1 G M) f

end ComplexDegreeOne

section Invariants

variable (G : Type u) [Monoid G] (M : Type v) [AddCommGroup M] [DistribMulAction G M]

/-- Degree `0` of the explicit complex: the invariants `M^G`. Unlike `H¹` and `H²` this is a
subgroup and not a quotient. It is named because the low-degree corestriction, the connecting
maps and the `(0, q)` and `(q, 0)` cup shapes all need a degree-`0` carrier to be stated
against. Membership is exposed by Mathlib's `FixedPoints.mem_addSubgroup`, which applies directly
to this abbreviation. -/
abbrev H0 : AddSubgroup M := FixedPoints.addSubgroup G M

/-- The kernel of `d⁰` is the group of invariants `H⁰(G, M)`. -/
theorem ker_d0 : (d0 G M).ker = H0 G M := by
  ext m
  simp only [AddMonoidHom.mem_ker, FixedPoints.mem_addSubgroup, funext_iff, d0_apply,
    Pi.zero_apply, sub_eq_zero]

variable {G M}

/-- If the difference `m ↦ g • m - m` is injective for some element `g`, the degree-zero
invariant subgroup is trivial. -/
theorem H0_eq_bot_of_injective_smul_sub (g : G)
    (hg : Function.Injective fun m : M ↦ g • m - m) : H0 G M = ⊥ := by
  rw [AddSubgroup.eq_bot_iff_forall]
  intro m hm
  have h := (FixedPoints.mem_addSubgroup G M m).mp hm g
  apply hg
  simp [h]


/-- For a trivial action `H⁰(G, M) = M`. -/
theorem H0_eq_top_of_smul_eq_self (htriv : ∀ (g : G) (m : M), g • m = m) : H0 G M = ⊤ :=
  eq_top_iff.2 fun m _ => (FixedPoints.mem_addSubgroup G M m).2 fun g => htriv g m

/-- If the action of `G` on `M` factors through `G ⧸ U`, a vector is killed by `d⁰` exactly when
it is fixed by `G ⧸ U`. -/
theorem mem_ker_d0_iff_of_mk_smul_eq {G : Type*} [Group G] {M : Type*} [AddCommGroup M]
    [DistribMulAction G M] {U : Subgroup G} [U.Normal] [MulAction (G ⧸ U) M]
    (hW : ∀ (g : G) (a : M), (g : G ⧸ U) • a = g • a) {c : M} :
    c ∈ (d0 G M).ker ↔ ∀ δ : G ⧸ U, δ • c = c := by
  rw [ker_d0, FixedPoints.mem_addSubgroup, QuotientGroup.mk_surjective.forall]
  simp only [hW]

end Invariants

section CompatiblePairDegreeZero

/-! Degree zero is a subgroup of the coefficients rather than a quotient, so the pullback along a
compatible pair needs neither inverses in the acting monoids nor a topology anywhere. -/

variable (G : Type u) [Monoid G] (M : Type v) [AddCommGroup M] [DistribMulAction G M]

/-- **The compatible-pair pullback in degree zero.** A monoid homomorphism `φ : H →* G` together
with an additive map `f : M →+ N` satisfying `f (φ h • m) = h • f m` carries the `G`-invariants of
`M` into the `H`-invariants of `N`. This is the degree-zero counterpart of
`TauCeti.ContCohomology.explicitMap1` and `explicitMap2`; unlike them it needs no topology at all,
a degree-zero cochain being a single element rather than a function. Restriction and coefficient
maps are its two named instances, by `TauCeti.ContCohomology.explicitRes0_eq_explicitMap0` and
`TauCeti.ContCohomology.explicitCoeff0_eq_explicitMap0`. -/
def explicitMap0 {H : Type*} [Monoid H] {N : Type*} [AddCommGroup N] [DistribMulAction H N]
    (φ : H →* G) (f : M →+ N) (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) :
    H0 G M →+ H0 H N where
  toFun m := ⟨f (m : M), (FixedPoints.mem_addSubgroup H N (f (m : M))).2 fun h => by
    rw [← hequiv h (m : M), (FixedPoints.mem_addSubgroup G M (m : M)).1 m.property (φ h)]⟩
  map_zero' := Subtype.ext (map_zero f)
  map_add' _ _ := Subtype.ext (map_add f _ _)

/-- The degree-zero compatible-pair pullback applies the coefficient map. -/
@[simp]
theorem coe_explicitMap0 {H : Type*} [Monoid H] {N : Type*} [AddCommGroup N]
    [DistribMulAction H N] (φ : H →* G) (f : M →+ N)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (m : H0 G M) :
    (explicitMap0 G M φ f hequiv m : N) = f (m : M) :=
  (rfl)

/-- **The degree-zero pullback is bijective** when the monoid homomorphism is surjective and
the coefficient map is bijective: for `φ : H →* G` and `f : M →+ N` satisfying
`f (φ h • m) = h • f m`, the `H`-invariants of `N` are exactly the images of the
`G`-invariants of `M`. -/
theorem explicitMap0_bijective {H : Type*} [Monoid H] {N : Type*} [AddCommGroup N]
    [DistribMulAction H N] (φ : H →* G) (hφ : Function.Surjective φ) (f : M →+ N)
    (hf : Function.Bijective f) (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) :
    Function.Bijective (explicitMap0 G M φ f hequiv) := by
  refine ⟨fun x y hxy => Subtype.ext (hf.1 ?_), fun n => ?_⟩
  · simpa only [coe_explicitMap0] using congrArg Subtype.val hxy
  · obtain ⟨m, hm⟩ := hf.2 (n : N)
    refine ⟨⟨m, (FixedPoints.mem_addSubgroup G M m).2 fun g => hf.1 ?_⟩, Subtype.ext ?_⟩
    · obtain ⟨h, rfl⟩ := hφ g
      rw [hequiv, hm, (FixedPoints.mem_addSubgroup H N n).1 n.property]
    · simpa only [coe_explicitMap0] using hm

/-- Pullback along the identity compatible pair is the identity on degree-zero cohomology. -/
@[simp]
theorem explicitMap0_id :
    explicitMap0 G M (MonoidHom.id G) (AddMonoidHom.id M) (fun _ _ => rfl) =
      AddMonoidHom.id (H0 G M) :=
  AddMonoidHom.ext fun _ => Subtype.ext (rfl)

/-- Pullback in degree zero respects composition of compatible pairs: it is contravariant in the
group homomorphism and covariant in the coefficient map. Compatibility of the composite pair is
not a hypothesis: it is `hequiv` at `ψ k` followed by `hequivq`. -/
theorem explicitMap0_comp {H : Type*} [Monoid H] {N : Type*} [AddCommGroup N]
    [DistribMulAction H N] {K : Type*} [Monoid K] {P : Type*} [AddCommGroup P]
    [DistribMulAction K P] (φ : H →* G) (f : M →+ N)
    (hequiv : ∀ (h : H) (m : M), f (φ h • m) = h • f m) (ψ : K →* H) (q : N →+ P)
    (hequivq : ∀ (k : K) (n : N), q (ψ k • n) = k • q n) :
    explicitMap0 G M (φ.comp ψ) (q.comp f)
        (fun k m => (congrArg (q : N → P) (hequiv (ψ k) m)).trans (hequivq k (f m))) =
      (explicitMap0 H N ψ q hequivq).comp (explicitMap0 G M φ f hequiv) :=
  AddMonoidHom.ext fun _ => Subtype.ext (rfl)

/-- A coefficient homomorphism induces an additive map on degree-zero cohomology: the
compatible-pair pullback along the identity of the acting monoid. -/
def explicitCoeff0 {N : Type*} [AddCommGroup N] [DistribMulAction G N] (f : M →+[G] N) :
    H0 G M →+ H0 G N :=
  explicitMap0 G M (MonoidHom.id G) f.toAddMonoidHom (fun g m => f.map_smul g m)

/-- The degree-zero coefficient map applies the underlying coefficient homomorphism. -/
@[simp]
theorem coe_explicitCoeff0 {N : Type*} [AddCommGroup N] [DistribMulAction G N]
    (f : M →+[G] N) (m : H0 G M) : (explicitCoeff0 G M f m : N) = f (m : M) :=
  coe_explicitMap0 G M (MonoidHom.id G) f.toAddMonoidHom (fun g m => f.map_smul g m) m

/-- A coefficient map in degree zero is the compatible-pair pullback along the identity of the
acting monoid. -/
theorem explicitCoeff0_eq_explicitMap0 {N : Type*} [AddCommGroup N] [DistribMulAction G N]
    (f : M →+[G] N) :
    explicitCoeff0 G M f =
      explicitMap0 G M (MonoidHom.id G) f.toAddMonoidHom (fun g m => f.map_smul g m) :=
  (rfl)

/-- The identity coefficient map induces the identity on degree-zero cohomology. -/
@[simp]
theorem explicitCoeff0_id : explicitCoeff0 G M (DistribMulActionHom.id G) = AddMonoidHom.id _ :=
  AddMonoidHom.ext fun m => Subtype.ext (coe_explicitCoeff0 G M _ m)

/-- Coefficient maps on degree-zero cohomology respect composition. -/
theorem explicitCoeff0_comp {N : Type*} [AddCommGroup N] [DistribMulAction G N]
    {P : Type*} [AddCommGroup P] [DistribMulAction G P] (f : M →+[G] N) (q : N →+[G] P) :
    explicitCoeff0 G M (q.comp f) = (explicitCoeff0 G N q).comp (explicitCoeff0 G M f) :=
  AddMonoidHom.ext fun _ => Subtype.ext (rfl)

/-- A bijective equivariant homomorphism of coefficients induces a bijection on degree-zero
cohomology. -/
theorem explicitCoeff0_bijective {N : Type*} [AddCommGroup N] [DistribMulAction G N]
    {f : M →+[G] N} (hf : Function.Bijective f) : Function.Bijective (explicitCoeff0 G M f) := by
  rw [explicitCoeff0_eq_explicitMap0]
  exact explicitMap0_bijective G M (MonoidHom.id G) Function.surjective_id f.toAddMonoidHom hf
    (fun g m => f.map_smul g m)

end CompatiblePairDegreeZero

section RestrictionDegreeZero

variable (G : Type u) [Group G] (M : Type v) [AddCommGroup M] [DistribMulAction G M]
  (U : Subgroup G)

/-- **Restriction in degree zero**, the inclusion `H⁰(G, M) → H⁰(U, M)`: the compatible-pair
pullback along the inclusion of the subgroup, with the identity on the coefficients. -/
def explicitRes0 : H0 G M →+ H0 U M :=
  explicitMap0 G M U.subtype (AddMonoidHom.id M) (fun _ _ => rfl)

/-- Restriction in degree zero does not change the underlying coefficient. -/
@[simp]
theorem coe_explicitRes0 (m : H0 G M) : (explicitRes0 G M U m : M) = m :=
  coe_explicitMap0 G M U.subtype (AddMonoidHom.id M) (fun _ _ => rfl) m

/-- Restriction in degree zero is natural in equivariant coefficient homomorphisms. -/
theorem map_explicitRes0 {N : Type*} [AddCommGroup N] [DistribMulAction G N]
    (f : M →+[G] N) (m : H0 G M) :
    f.fixedPointsMap U (explicitRes0 G M U m) =
      explicitRes0 G N U (explicitCoeff0 G M f m) := by
  ext
  rw [coe_explicitRes0, coe_explicitCoeff0, ← coe_explicitRes0 G M U m]
  exact f.coe_fixedPointsMap U _

/-- Restriction in degree zero is the compatible-pair pullback along the inclusion of the subgroup
with the identity on the coefficients. -/
theorem explicitRes0_eq_explicitMap0 :
    explicitRes0 G M U =
      explicitMap0 G M U.subtype (AddMonoidHom.id M) (fun _ _ => rfl) :=
  (rfl)

end RestrictionDegreeZero

end Differentials

section Cocycles

variable (G : Type u) [Mul G] [TopologicalSpace G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribSMul G M]

/-- The continuous `1`-cocycles `Z¹ = C¹ ⊓ ker d¹`; the closure of the cocycle condition under
the group operations is the one `AddMonoidHom.ker` already carries.
`TauCeti.ContCohomology.mem_Z1_iff` restates membership with the kernel spelled by Mathlib's
`groupCohomology.IsCocycle₁`. -/
def Z1 : AddSubgroup (G → M) := C1 G M ⊓ (d1 G M).ker

/-- The continuous `2`-cocycles `Z² = C² ⊓ ker d²`. -/
def Z2 : AddSubgroup (G × G → M) := C2 G M ⊓ (d2 G M).ker

/-- The `2`-coboundaries `B² = d¹(C¹)`, the image of the **continuous** `1`-cochains. The
restriction to `C¹` is what the complex asks for: `B²` has to be the image of the cochains the
complex is built from for `Z²/B²` to be the cohomology of the *continuous* complex, whereas the
image of all of `G → M` is the coboundaries of the abstract complex. -/
def B2 : AddSubgroup (G × G → M) := AddSubgroup.map (d1 G M) (C1 G M)

variable {G M}

/-- A cochain is a continuous `1`-cocycle exactly when it is continuous and satisfies the
`1`-cocycle identity. -/
@[simp]
theorem mem_Z1_iff {f : G → M} :
    f ∈ Z1 G M ↔ Continuous f ∧ groupCohomology.IsCocycle₁ f :=
  AddSubgroup.mem_inf.trans
    (and_congr mem_C1_iff (AddMonoidHom.mem_ker.trans d1_apply_eq_zero_iff))

/-- A cochain is a continuous `2`-cocycle exactly when it is continuous and satisfies the
`2`-cocycle identity. -/
@[simp]
theorem mem_Z2_iff {f : G × G → M} :
    f ∈ Z2 G M ↔ Continuous f ∧ groupCohomology.IsCocycle₂ f :=
  AddSubgroup.mem_inf.trans
    (and_congr mem_C2_iff (AddMonoidHom.mem_ker.trans d2_apply_eq_zero_iff))

/-- Membership in `B²` exhibits a *continuous* primitive. -/
@[simp]
theorem mem_B2_iff {f : G × G → M} :
    f ∈ B2 G M ↔ ∃ c : G → M, Continuous c ∧ d1 G M c = f := by
  simp only [B2, AddSubgroup.mem_map, mem_C1_iff]

/-- Membership in `B²`, with the primitive spelled out pointwise as in Mathlib's unbundled
`2`-coboundary condition. This is the degree-`2` counterpart of
`TauCeti.ContCohomology.mem_B1_iff`, which can be stated with `groupCohomology.IsCoboundary₁`
itself because `B¹` carries no continuity restriction on the primitive. -/
theorem mem_B2_iff' {f : G × G → M} :
    f ∈ B2 G M ↔ ∃ c : G → M, Continuous c ∧ ∀ g h : G, g • c h - c (g * h) + c g = f (g, h) := by
  simp only [mem_B2_iff, funext_iff, Prod.forall, d1_apply]

/-- A continuous `2`-coboundary satisfies Mathlib's unbundled `2`-coboundary condition. -/
theorem isCoboundary₂_of_mem_B2 {f : G × G → M} (hf : f ∈ B2 G M) :
    groupCohomology.IsCoboundary₂ f := by
  obtain ⟨c, -, hc⟩ := mem_B2_iff'.1 hf
  exact ⟨c, hc⟩

variable (G M)

/-- Continuous `1`-cocycles are continuous `1`-cochains. -/
theorem Z1_le_C1 : Z1 G M ≤ C1 G M := inf_le_left

/-- Continuous `2`-cocycles are continuous `2`-cochains. -/
theorem Z2_le_C2 : Z2 G M ≤ C2 G M := inf_le_left

end Cocycles

section FiniteGroup

variable {G : Type u} [Group G] [TopologicalSpace G] [Fintype G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M]

/-- The additive map sending a finite-group `2`-cocycle `f` to the invariant
`∑ x, f (x, g)` obtained by summing it over its first argument. -/
def sumCocycle (g : G) : Z2 G M →+ H0 G M where
  toFun f := ⟨∑ x : G, (f : G × G → M) (x, g), by
    rw [FixedPoints.mem_addSubgroup]
    intro y
    have hf := (mem_Z2_iff.mp f.property).2
    calc
      y • ∑ x : G, (f : G × G → M) (x, g) =
          ∑ x : G, y • (f : G × G → M) (x, g) := by rw [Finset.smul_sum]
      _ = ∑ x : G, ((f : G × G → M) (y * x, g) +
          (f : G × G → M) (y, x) - (f : G × G → M) (y, x * g)) := by
        apply Finset.sum_congr rfl
        intro x _
        have h := hf y x g
        rw [eq_sub_iff_add_eq]
        exact h.symm
      _ = (∑ x : G, (f : G × G → M) (y * x, g)) +
          ∑ x : G, (f : G × G → M) (y, x) -
            ∑ x : G, (f : G × G → M) (y, x * g) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ x : G, (f : G × G → M) (x, g) := by
        have hleft : (∑ x : G, (f : G × G → M) (y * x, g)) =
            ∑ x : G, (f : G × G → M) (x, g) :=
          Fintype.sum_bijective _ (Group.mulLeft_bijective y) _ _ (fun _ ↦ rfl)
        have hright : (∑ x : G, (f : G × G → M) (y, x * g)) =
            ∑ x : G, (f : G × G → M) (y, x) :=
          Fintype.sum_bijective _ (Group.mulRight_bijective g) _ _ (fun _ ↦ rfl)
        rw [hleft, hright, add_sub_cancel_right]⟩
  map_zero' := Subtype.ext (by simp)
  map_add' f f' := Subtype.ext (by simp [Finset.sum_add_distrib])

/-- The value of `sumCocycle` is the sum of the cocycle over its first argument. -/
@[simp]
theorem sumCocycle_val (g : G) (f : Z2 G M) :
    (sumCocycle g f : M) = ∑ x : G, (f : G × G → M) (x, g) :=
  (rfl)

end FiniteGroup

section Normalizations

variable {G : Type u} [Monoid G] [TopologicalSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M]

/-- A continuous `1`-cocycle vanishes at `1`. This is a lemma and not part of the definition of
`Z¹`: cochains here are not normalised. -/
theorem map_one_of_mem_Z1 {f : G → M} (hf : f ∈ Z1 G M) : f 1 = 0 :=
  groupCohomology.map_one_of_isCocycle₁ (mem_Z1_iff.1 hf).2

/-- A continuous `2`-cocycle takes the same value at `(1, g)` as at `(1, 1)`. -/
theorem map_one_fst_of_mem_Z2 {f : G × G → M} (hf : f ∈ Z2 G M) (g : G) : f (1, g) = f (1, 1) :=
  groupCohomology.map_one_fst_of_isCocycle₂ (mem_Z2_iff.1 hf).2 g

/-- A continuous `2`-cocycle satisfies `f (g, 1) = g • f (1, 1)`. -/
theorem map_one_snd_of_mem_Z2 {f : G × G → M} (hf : f ∈ Z2 G M) (g : G) :
    f (g, 1) = g • f (1, 1) :=
  groupCohomology.map_one_snd_of_isCocycle₂ (mem_Z2_iff.1 hf).2 g

end Normalizations

section Inverse

variable {G : Type u} [Group G] [TopologicalSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M]

/-- The inverse formula for a continuous `1`-cocycle. -/
@[scoped simp]
theorem map_inv_of_mem_Z1 {f : G → M} (hf : f ∈ Z1 G M) (g : G) : g • f g⁻¹ = -f g :=
  groupCohomology.map_inv_of_isCocycle₁ (mem_Z1_iff.1 hf).2 g

/-- **Continuous `1`-cocycles are determined by their values on a topological generating set.**
Two continuous `1`-cocycles with values in a `T1` module that agree on a set `s` whose generated
subgroup is dense agree everywhere. -/
theorem eq_of_mem_Z1_of_eqOn_of_topologicalClosure_closure_eq_top [IsTopologicalGroup G]
    [T1Space M] {c₁ c₂ : G → M} (h₁ : c₁ ∈ Z1 G M) (h₂ : c₂ ∈ Z1 G M) {s : Set G}
    (hs : (Subgroup.closure s).topologicalClosure = ⊤) (h : Set.EqOn c₁ c₂ s) : c₁ = c₂ := by
  obtain ⟨hcont, hcoc⟩ := mem_Z1_iff.1 ((Z1 G M).sub_mem h₁ h₂)
  exact sub_eq_zero.1 (groupCohomology.eq_zero_of_eqOn_zero_of_topologicalClosure_closure_eq_top
    hcoc hcont hs fun g hg ↦ sub_eq_zero.2 (h hg))

end Inverse

section OpenSubgroup

/-- The coboundary of a vector fixed by an open subgroup is continuous. No continuity of the
action is needed, and `M` may have any topology. -/
theorem continuous_d0_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {M : Type*} [AddCommGroup M] [TopologicalSpace M]
    [DistribMulAction G M] {U : Subgroup G} (hU : IsOpen (U : Set G)) {a : M}
    (hUa : ∀ u ∈ U, u • a = a) : Continuous (d0 G M a) := by
  have h : IsOpen (MulAction.stabilizer G a : Set G) := Subgroup.isOpen_mono hUa hU
  simpa only [Function.comp_def, ← d0_apply] using
    ((isLocallyConstant_smul_of_isOpen_stabilizer h).comp (· - a)).continuous

end OpenSubgroup

section Continuity

variable {G : Type u} [TopologicalSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DistribSMul G M] [ContinuousSMul G M]

/-- Every `1`-coboundary is continuous. -/
theorem continuous_d0_apply [ContinuousSub M] (m : M) : Continuous (d0 G M m) :=
  (continuous_id.smul continuous_const).sub continuous_const

variable [IsTopologicalAddGroup M] (G M)

/-- `1`-coboundaries are continuous `1`-cochains. -/
theorem B1_le_C1 : B1 G M ≤ C1 G M := by
  intro f hf
  obtain ⟨m, rfl⟩ := AddMonoidHom.mem_range.1 hf
  exact continuous_d0_apply m

end Continuity

section ContinuityMul

/-! `d¹` preserves continuity already at the level at which `d¹` itself is defined: a
multiplication on `G` and a distributive scalar action, with no unit and no associativity. -/

variable {G : Type u} [Mul G] [TopologicalSpace G] [ContinuousMul G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [DistribSMul G M] [ContinuousSMul G M]

/-- `d¹` preserves continuity. -/
theorem continuous_d1_apply [ContinuousSub M] {f : G → M} (hf : Continuous f) :
    Continuous (d1 G M f) :=
  have : ContinuousAdd M := ⟨by
    have h : Continuous fun p : M × M => p.1 - (0 - p.2) :=
      continuous_fst.sub (continuous_const.sub continuous_snd)
    simpa using h⟩
  ((continuous_fst.smul (hf.comp continuous_snd)).sub
    (hf.comp (continuous_fst.mul continuous_snd))).add (hf.comp continuous_fst)

variable [IsTopologicalAddGroup M] (G M)

/-- `2`-coboundaries are continuous `2`-cochains. -/
theorem B2_le_C2 : B2 G M ≤ C2 G M := by
  intro f hf
  obtain ⟨c, hc, rfl⟩ := mem_B2_iff.1 hf
  exact continuous_d1_apply hc

end ContinuityMul

section ContinuityAction

variable {G : Type u} [Mul G] [TopologicalSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribSMul G M] [IsScalarTower G G M]

/-- `1`-coboundaries are continuous `1`-cocycles when every orbit map `g ↦ g • m` is continuous;
the action need not be jointly continuous. -/
theorem B1_le_Z1_of_continuous_smul (h : ∀ m : M, Continuous fun g : G ↦ g • m) :
    B1 G M ≤ Z1 G M := by
  intro f hf
  obtain ⟨m, rfl⟩ := AddMonoidHom.mem_range.1 hf
  exact mem_Z1_iff.2 ⟨(h m).sub continuous_const, d1_apply_eq_zero_iff.1 (d1_comp_d0_apply m)⟩

variable (G M) [ContinuousSMul G M]

/-- `d ∘ d = 0` in the form the degree-`1` quotient needs. -/
theorem B1_le_Z1 : B1 G M ≤ Z1 G M :=
  B1_le_Z1_of_continuous_smul fun _ ↦ continuous_id.smul continuous_const

end ContinuityAction

section OpenStabilizers

variable {G : Type u} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M]

/-- `1`-coboundaries are continuous `1`-cocycles when the stabilizer of every point of `M` is open:
they are then locally constant, so the action need not be continuous for the topology of `M`. -/
theorem B1_le_Z1_of_isOpen_stabilizer
    (h : ∀ m : M, IsOpen (MulAction.stabilizer G m : Set G)) : B1 G M ≤ Z1 G M :=
  B1_le_Z1_of_continuous_smul fun m ↦ (isLocallyConstant_smul_of_isOpen_stabilizer (h m)).continuous

end OpenStabilizers

section ContinuityMulAction

variable (G : Type u) [Semigroup G] [TopologicalSpace G] [ContinuousMul G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribSMul G M] [IsScalarTower G G M] [ContinuousSMul G M]

/-- `d ∘ d = 0` in the form the degree-`2` quotient needs. -/
theorem B2_le_Z2 : B2 G M ≤ Z2 G M := by
  intro f hf
  obtain ⟨c, hc, rfl⟩ := mem_B2_iff.1 hf
  exact mem_Z2_iff.2 ⟨continuous_d1_apply hc, d2_apply_eq_zero_iff.1 (d2_comp_d1_apply c)⟩

end ContinuityMulAction

/-- **A continuous `2`-cochain on `A` lying over a `2`-cocycle on `B` along an injective equivariant
map is a cocycle.** If `B` is discrete, the continuity of the cochain is automatic
(`TauCeti.ContCohomology.mem_Z2_of_injective_comp_mem_Z2`). -/
theorem mem_Z2_of_continuous_of_injective_comp_mem_Z2 {G : Type u} [TopologicalSpace G] [Mul G]
    {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribSMul G A]
    {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B] [DistribSMul G B]
    {φ : A →+ B} (hφ : Function.Injective φ) (heq : ∀ (g : G) (a : A), φ (g • a) = g • φ a)
    {a : G × G → A} (ha : Continuous a) {z : G × G → B} (haz : ∀ p : G × G, φ (a p) = z p)
    (hz : z ∈ Z2 G B) : a ∈ Z2 G A :=
  mem_Z2_iff.2 ⟨ha, fun g h j => hφ <| by
    simpa only [map_add, heq, haz] using (mem_Z2_iff.1 hz).2 g h j⟩

section InjectiveDescent

/-! An injection into a discrete space reflects continuity, whatever the topology of its source
(`TauCeti.continuous_of_injective_comp`), and an injective equivariant map reflects the cocycle
identities, so continuous cocycles descend along such a map. -/

variable {G : Type u} [TopologicalSpace G]
  {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
  {φ : A →+ B}

section Mul

variable [Mul G] [DistribSMul G A] [DistribSMul G B]

/-- **A `1`-cochain on `A` lying over a continuous `1`-cocycle on `B` along an injective
equivariant map is one.** Both halves of membership in `Z¹` descend: continuity because an
injection into the discrete `B` reflects it, whatever the topology of `A`, and the cocycle identity
because the map is injective. -/
theorem mem_Z1_of_injective_comp_mem_Z1 (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (a : A), φ (g • a) = g • φ a) {a : G → A} {e : G → B}
    (hae : ∀ g : G, φ (a g) = e g) (he : e ∈ Z1 G B) : a ∈ Z1 G A := by
  obtain ⟨hcont, hcocycle⟩ := mem_Z1_iff.1 he
  refine mem_Z1_iff.2 ⟨continuous_of_injective_comp hφ ?_, fun g h => ?_⟩
  · simpa only [hae] using hcont
  · refine hφ ?_
    simp only [map_add, heq, hae]
    exact hcocycle g h

/-- **A `2`-cochain on `A` lying over a continuous `2`-cocycle on `B` along an injective
equivariant map is one**, the degree-`2` counterpart of
`TauCeti.ContCohomology.mem_Z1_of_injective_comp_mem_Z1`. -/
theorem mem_Z2_of_injective_comp_mem_Z2 (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (a : A), φ (g • a) = g • φ a) {a : G × G → A} {z : G × G → B}
    (haz : ∀ p : G × G, φ (a p) = z p) (hz : z ∈ Z2 G B) : a ∈ Z2 G A :=
  mem_Z2_of_continuous_of_injective_comp_mem_Z2 hφ heq
    (continuous_of_injective_comp hφ (by simpa only [haz] using (mem_Z2_iff.1 hz).1)) haz hz

end Mul

variable [DistribSMul G A] [DistribSMul G B] [ContinuousSMul G B]

section DegreeOne

variable [Mul G] [IsScalarTower G G B]

/-- **A cochain on `A` lying over a coboundary of `B` along an injective equivariant map is a
continuous `1`-cocycle**: the case `e = d⁰ b` of
`TauCeti.ContCohomology.mem_Z1_of_injective_comp_mem_Z1`, a coboundary being a continuous cocycle
already. -/
theorem mem_Z1_of_injective_comp_eq_d0 (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (a : A), φ (g • a) = g • φ a) {b : B} {a : G → A}
    (hab : ∀ g : G, φ (a g) = g • b - b) : a ∈ Z1 G A :=
  mem_Z1_of_injective_comp_mem_Z1 hφ heq (e := d0 G B b)
    (fun g => (hab g).trans (d0_apply b g).symm) (B1_le_Z1 G B (d0_mem_B1 b))

end DegreeOne

section DegreeTwo

variable [Semigroup G] [IsScalarTower G G B]

/-- **A `2`-cochain on `A` lying over the coboundary of a continuous `1`-cochain on `B` along an
injective equivariant map is a continuous `2`-cocycle**: the case `z = d¹ e` of
`TauCeti.ContCohomology.mem_Z2_of_injective_comp_mem_Z2`. -/
theorem mem_Z2_of_injective_comp_eq_d1 [ContinuousMul G] (hφ : Function.Injective φ)
    (heq : ∀ (g : G) (a : A), φ (g • a) = g • φ a) {e : G → B} (hc : Continuous e)
    {a : G × G → A} (hae : ∀ g h : G, φ (a (g, h)) = g • e h - e (g * h) + e g) :
    a ∈ Z2 G A :=
  mem_Z2_of_injective_comp_mem_Z2 hφ heq (z := d1 G B e)
    (fun p => (hae p.1 p.2).trans (d1_apply e p.1 p.2).symm)
    (B2_le_Z2 G B (mem_B2_iff.2 ⟨e, hc, rfl⟩))

end DegreeTwo

end InjectiveDescent

section CohomologyDegree1

/-! Degree `1` of the cohomology is formed for a continuous unital monoid action. The inclusion
`TauCeti.ContCohomology.B1_le_Z1` ensures that the quotient is by all of `B¹`. -/

variable (G : Type u) [Monoid G] [TopologicalSpace G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [hcont : ContinuousSMul G M]

/-- The first continuous cohomology group `H¹(G, M) = Z¹/B¹`.

The denominator is `B¹` viewed inside `Z¹`, in Mathlib's `AddSubgroup.addSubgroupOf` spelling,
so that no proof term enters the quotient subgroup. The hypotheses in force imply
`TauCeti.ContCohomology.B1_le_Z1`, so the subgroup divided out really is the whole of `B¹`:
`AddSubgroup.map_addSubgroupOf_eq_of_le (B1_le_Z1 G M)` says its image in `G → M` is `B¹` itself.

`H¹` is used as a bare additive group. It does inherit a quotient topology from the *pointwise*
topology on `G → M`, and that topology is not the intended one: it need not be discrete. For
trivial `ZMod 2` coefficients on a product of infinitely many copies of `C₂`, no finite set of
evaluations isolates the zero character. The comparison with canonical continuous cohomology is
therefore stated against `DiscreteH1`. -/
abbrev H1 :=
  let _h := B1_le_Z1 G M
  (Z1 G M) ⧸ ((B1 G M).addSubgroupOf (Z1 G M))

/-- The class map in degree `1`. -/
abbrev H1pi : (Z1 G M) →+ H1 G M := QuotientAddGroup.mk' _

/-- `H¹(G, M)` equipped with the discrete topology used by the comparison with canonical
continuous cohomology. -/
def DiscreteH1 : Type _ := H1 G M

/-- `DiscreteH1 G M` has the additive group structure of `H¹(G, M)`. -/
instance : AddCommGroup (DiscreteH1 G M) :=
  inferInstanceAs (AddCommGroup (H1 G M))

/-- `DiscreteH1 G M` carries the discrete topology. -/
instance : TopologicalSpace (DiscreteH1 G M) := ⊥

/-- The topology on `DiscreteH1 G M` is discrete. -/
instance : DiscreteTopology (DiscreteH1 G M) := ⟨rfl⟩

/-- The identity as an additive equivalence, so that the quotient-class computations on
representatives stay available after passing to the discrete object. -/
def discreteH1Equiv : DiscreteH1 G M ≃+ H1 G M :=
  AddEquiv.refl _

variable {G M}

/-- **The class of a continuous family of cocycles is locally constant.** Let `G` be compact and `M`
discrete. If `F x` is a `1`-cocycle on `G` for every `x` in a space `X`, and `F x g` is continuous
in `(x, g)`, then the class of `F x` in the discrete group `H¹(G, M)` is continuous in `x`. -/
theorem continuous_mk_discreteH1 [CompactSpace G] [DiscreteTopology M] {X : Type*}
    [TopologicalSpace X] {F : X → Z1 G M} (hF : Continuous fun p : X × G => (F p.1 : G → M) p.2) :
    Continuous fun x => (discreteH1Equiv G M).symm (F x : H1 G M) := by
  have hF' : IsLocallyConstant F := .desc F Subtype.val
    (.of_uncurry ((IsLocallyConstant.iff_continuous _).2 hF)) Subtype.val_injective
  exact (hF'.comp fun z : Z1 G M => (discreteH1Equiv G M).symm (z : H1 G M)).continuous

omit hcont in
/-- A continuous `1`-cocycle has trivial class exactly when it is a coboundary. -/
theorem H1pi_eq_zero_iff {f : Z1 G M} :
    (f : H1 G M) = 0 ↔ (f : G → M) ∈ B1 G M := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

omit hcont in
/-- Two continuous `1`-cocycles have the same class exactly when they differ by a coboundary. -/
@[simp]
theorem H1pi_eq_iff {f f' : Z1 G M} :
    (f : H1 G M) = (f' : H1 G M) ↔ (f : G → M) - f' ∈ B1 G M := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub]

/-- The kernel of the class map in degree `1` is the group of `1`-coboundaries. -/
theorem ker_H1pi : (H1pi G M).ker = (B1 G M).addSubgroupOf (Z1 G M) :=
  QuotientAddGroup.ker_mk' _

/-- **`H¹` inherits the exponent of its coefficients.** If `n` kills the coefficient module `M`,
then it kills every class in `H¹(G, M)`. -/
theorem nsmul_H1_eq_zero {n : ℕ} (h : ∀ m : M, n • m = 0) (x : H1 G M) : n • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    have hc : n • c = 0 := Subtype.ext (funext fun _ ↦ by simp [h])
    rw [← QuotientAddGroup.mk_nsmul, hc, QuotientAddGroup.mk_zero]

end CohomologyDegree1

section CohomologyDegree2

/-! Degree `2` needs a continuous multiplication on `G` besides, this being what makes `d¹`
preserve continuity and hence what
`TauCeti.ContCohomology.B2_le_Z2` — the inclusion the quotient below divides by — asks for. -/

variable (G : Type u) [Monoid G] [TopologicalSpace G] [hcontMul : ContinuousMul G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [hcontSmul : ContinuousSMul G M]

/-- The second continuous cohomology group `H²(G, M) = Z²/B²`.

As for `H¹` the denominator is `B²` viewed inside `Z²`, and the hypotheses in force imply
`TauCeti.ContCohomology.B2_le_Z2`, so the subgroup divided out really is the whole of `B²`. The
inherited quotient topology is again not the intended one, and `H²` is used as a bare additive
group. -/
abbrev H2 :=
  let _h := B2_le_Z2 G M
  (Z2 G M) ⧸ ((B2 G M).addSubgroupOf (Z2 G M))

/-- The class map in degree `2`. -/
abbrev H2pi : (Z2 G M) →+ H2 G M := QuotientAddGroup.mk' _

/-- `H²(G, M)` equipped with the discrete topology used by the comparison with canonical
continuous cohomology. -/
def DiscreteH2 : Type _ := H2 G M

/-- `DiscreteH2 G M` has the additive group structure of `H²(G, M)`. -/
instance : AddCommGroup (DiscreteH2 G M) :=
  inferInstanceAs (AddCommGroup (H2 G M))

/-- `DiscreteH2 G M` carries the discrete topology. -/
instance : TopologicalSpace (DiscreteH2 G M) := ⊥

/-- The topology on `DiscreteH2 G M` is discrete. -/
instance : DiscreteTopology (DiscreteH2 G M) := ⟨rfl⟩

/-- The degree-`2` counterpart of `TauCeti.ContCohomology.discreteH1Equiv`. -/
def discreteH2Equiv : DiscreteH2 G M ≃+ H2 G M :=
  AddEquiv.refl _

variable {G M}

omit hcontMul hcontSmul in
/-- A continuous `2`-cocycle has trivial class exactly when it is a coboundary. -/
theorem H2pi_eq_zero_iff {f : Z2 G M} :
    (f : H2 G M) = 0 ↔ (f : G × G → M) ∈ B2 G M := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

omit hcontMul hcontSmul in
/-- Two continuous `2`-cocycles have the same class exactly when they differ by a coboundary. -/
@[simp]
theorem H2pi_eq_iff {f f' : Z2 G M} :
    (f : H2 G M) = (f' : H2 G M) ↔ (f : G × G → M) - f' ∈ B2 G M := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub]

/-- Subtracting the coboundary of a continuous `1`-cochain `a` from a continuous `2`-cocycle gives a
continuous `2`-cocycle of the same class. -/
theorem exists_coe_eq_sub_d1_and_mk_eq (f : Z2 G M) {a : G → M} (ha : Continuous a) :
    ∃ f' : Z2 G M, (f' : G × G → M) = f - d1 G M a ∧ (f' : H2 G M) = f := by
  have hB : d1 G M a ∈ B2 G M := mem_B2_iff.2 ⟨a, ha, rfl⟩
  refine ⟨f - ⟨_, B2_le_Z2 G M hB⟩, AddSubgroup.coe_sub _ _ _, H2pi_eq_iff.2 ?_⟩
  simpa using hB

/-- **`H²` inherits the exponent of its coefficients.** If `n` kills the coefficient module `M`,
then it kills every class in `H²(G, M)`. -/
theorem nsmul_H2_eq_zero {n : ℕ} (h : ∀ m : M, n • m = 0) (x : H2 G M) : n • x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | _ c =>
    have hc : n • c = 0 := Subtype.ext (funext fun _ ↦ by simp [h])
    rw [← QuotientAddGroup.mk_nsmul, hc, QuotientAddGroup.mk_zero]

end CohomologyDegree2

section GroupExponent

variable {G : Type u} [Group G] [TopologicalSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- **`H¹(G, M)` is killed by `Nat.card G`.** When `G` is finite, summing the `1`-cocycle identity
over `G` exhibits `Nat.card G • f` as a `1`-coboundary; when `G` is infinite, `Nat.card G = 0`. -/
theorem natCard_nsmul_H1_eq_zero (x : H1 G M) : Nat.card G • x = 0 := by
  cases finite_or_infinite G with
  | inl _ =>
    cases nonempty_fintype G
    induction x using QuotientAddGroup.induction_on with
    | _ f =>
      rw [← QuotientAddGroup.mk_nsmul, H1pi_eq_zero_iff, mem_B1_iff]
      refine ⟨-∑ h : G, (f : G → M) h, fun g ↦ ?_⟩
      have hf := (mem_Z1_iff.mp f.property).2
      have hshift : (∑ h : G, (f : G → M) (g * h)) = ∑ h : G, (f : G → M) h :=
        Fintype.sum_bijective _ (Group.mulLeft_bijective g) _ _ fun _ ↦ rfl
      have hsum : (∑ h : G, (f : G → M) (g * h)) =
          g • (∑ h : G, (f : G → M) h) + Nat.card G • (f : G → M) g := by
        simp [hf g, Finset.sum_add_distrib, Finset.smul_sum, Nat.card_eq_fintype_card]
      have heq := hshift.symm.trans hsum
      rw [smul_neg, sub_neg_eq_add, AddSubgroup.coe_nsmul, Pi.smul_apply]
      nth_rw 2 [heq]
      abel
  | inr _ => rw [Nat.card_eq_zero_of_infinite, zero_nsmul]

/-- **`H²(G, M)` is killed by `Nat.card G`.** When `G` is finite, summing the `2`-cocycle identity
over its third argument exhibits `Nat.card G • f` as the `2`-coboundary of a continuous `1`-cochain;
when `G` is infinite, `Nat.card G = 0`. -/
theorem natCard_nsmul_H2_eq_zero [ContinuousMul G] (x : H2 G M) : Nat.card G • x = 0 := by
  cases finite_or_infinite G with
  | inl _ =>
    cases nonempty_fintype G
    induction x using QuotientAddGroup.induction_on with
    | _ f =>
      rw [← QuotientAddGroup.mk_nsmul, H2pi_eq_zero_iff, mem_B2_iff']
      refine ⟨∑ k : G, fun u ↦ (f : G × G → M) (u, k), mem_C1_iff.mp <|
        sum_mem (t := (Finset.univ : Finset G)) fun k _ ↦
          mem_C1_iff.mpr ((mem_Z2_iff.mp f.property).1.comp (Continuous.prodMk_left k)),
              fun g h ↦ ?_⟩
      have hshift : (∑ k : G, (f : G × G → M) (g, h * k)) = ∑ k : G, (f : G × G → M) (g, k) :=
        Fintype.sum_bijective _ (Group.mulLeft_bijective h) _ _ fun _ ↦ rfl
      have hsum : (∑ k : G, (f : G × G → M) (g * h, k)) + Nat.card G • (f : G × G → M) (g, h) =
          g • (∑ k : G, (f : G × G → M) (h, k)) + ∑ k : G, (f : G × G → M) (g, h * k) := by
        simpa [Finset.sum_add_distrib, Finset.smul_sum, Nat.card_eq_fintype_card] using
          Finset.sum_congr (s₁ := Finset.univ) rfl fun k _ ↦ (mem_Z2_iff.mp f.property).2 g h k
      rw [hshift, add_comm] at hsum
      simp only [Finset.sum_apply, AddSubgroup.coe_nsmul, Pi.smul_apply,
        eq_sub_iff_add_eq.mpr hsum]
      abel
  | inr _ => rw [Nat.card_eq_zero_of_infinite, zero_nsmul]

end GroupExponent

section TrivialGroup

variable (G : Type u) [Monoid G] [TopologicalSpace G] [Subsingleton G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

/-- **A trivial group has vanishing `H¹`.** -/
instance subsingleton_H1_of_subsingleton : Subsingleton (H1 G M) :=
  have : Subsingleton (Z1 G M) := ⟨fun f f' => Subtype.ext <| funext fun g => by
    rw [Subsingleton.elim g 1, map_one_of_mem_Z1 f.property, map_one_of_mem_Z1 f'.property]⟩
  QuotientAddGroup.mk_surjective.subsingleton

/-- **A trivial group has vanishing `H²`.** -/
instance subsingleton_H2_of_subsingleton [ContinuousMul G] : Subsingleton (H2 G M) :=
  subsingleton_of_forall_eq 0 fun x => QuotientAddGroup.induction_on x fun f =>
    H2pi_eq_zero_iff.2 <| mem_B2_iff'.2 ⟨fun _ => (f : G × G → M) (1, 1), continuous_const,
      fun g h => by rw [Subsingleton.elim g 1, Subsingleton.elim h 1, one_smul, sub_add_cancel]⟩

end TrivialGroup

section TrivialCoefficients

variable (G : Type u) [Monoid G] [TopologicalSpace G]
  (M : Type v) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] [Subsingleton M]

/-- **A zero coefficient group has vanishing `H¹`.** -/
instance subsingleton_H1_of_subsingleton_coefficients : Subsingleton (H1 G M) :=
  QuotientAddGroup.mk_surjective.subsingleton

/-- **A zero coefficient group has vanishing `H²`.** -/
instance subsingleton_H2_of_subsingleton_coefficients [ContinuousMul G] : Subsingleton (H2 G M) :=
  QuotientAddGroup.mk_surjective.subsingleton

end TrivialCoefficients

section TrivialAction

/-! Identifying the cocycles with homomorphisms uses only that `G` acts trivially by a
distributive scalar action; associativity of the action is needed only to form `H¹`. -/

variable {G : Type u} [TopologicalSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribSMul G M]

/-- A continuous `1`-cocycle is additive on `a * b` whenever `a` acts trivially on `M`. -/
theorem map_mul_of_smul_eq_self_of_mem_Z1 [Mul G] {f : G → M} (hf : f ∈ Z1 G M) {a : G}
    (ha : ∀ m : M, a • m = m) (b : G) :
    f (a * b) = f a + f b := by
  have h := (mem_Z1_iff.1 hf).2 a b
  rw [ha (f b)] at h
  exact h.trans (add_comm _ _)

/-- A continuous `1`-cocycle that vanishes at `n` satisfies `f (g * n) = f g` for every `g`. -/
theorem apply_mul_eq_of_mem_Z1 [Mul G] {f : G → M} (hf : f ∈ Z1 G M) (g : G) {n : G}
    (hn : f n = 0) : f (g * n) = f g := by
  rw [(mem_Z1_iff.1 hf).2 g n, hn, smul_zero, zero_add]

/-- A continuous `1`-cocycle satisfies `f (a ^ k) = k • f a` whenever `a` acts trivially on `M`. -/
theorem map_pow_of_smul_eq_self_of_mem_Z1 {G : Type u} [Monoid G] [TopologicalSpace G]
    {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] {f : G → M} (hf : f ∈ Z1 G M) {a : G} (ha : ∀ m : M, a • m = m)
    (k : ℕ) :
    f (a ^ k) = k • f a := by
  have hpow (j : ℕ) (m : M) : a ^ j • m = m := by
    induction j with
    | zero => simp
    | succ j ihj => rw [pow_succ', mul_smul, ihj, ha]
  induction k with
  | zero => simp [map_one_of_mem_Z1 hf]
  | succ k ih => rw [pow_succ, map_mul_of_smul_eq_self_of_mem_Z1 hf (hpow k) a, ih, succ_nsmul]

variable (htriv : ∀ (g : G) (m : M), g • m = m)

include htriv

variable [Monoid G]

/-- For a trivial action the pointwise `Multiplicative.toAdd` of a continuous homomorphism
`G → Multiplicative M` is a continuous `1`-cocycle. -/
theorem mem_Z1_of_smul_eq_self_of_continuousMonoidHom
    (φ : ContinuousMonoidHom G (Multiplicative M)) :
    (fun g => Multiplicative.toAdd (φ g)) ∈ Z1 G M :=
  mem_Z1_iff.2 ⟨map_continuous φ, fun a b => by
    simp only [htriv a (Multiplicative.toAdd (φ b)), map_mul φ a b, toAdd_mul]
    exact add_comm _ _⟩

/-- For a trivial action the continuous `1`-cocycles are exactly the continuous homomorphisms
`G → Multiplicative M`. This is the continuous analogue of Mathlib's
`groupCohomology.cocycles₁IsoOfIsTrivial`. -/
def Z1EquivOfSmulEqSelf : Z1 G M ≃+ Additive (ContinuousMonoidHom G (Multiplicative M)) where
  toFun f := Additive.ofMul
    { toMonoidHom :=
        MonoidHom.mk' (fun g => Multiplicative.ofAdd ((f : G → M) g)) fun a b => by
          rw [map_mul_of_smul_eq_self_of_mem_Z1 f.property (htriv a) b, ofAdd_add]
      continuous_toFun := (mem_Z1_iff.1 f.property).1 }
  invFun φ :=
    ⟨fun g => Multiplicative.toAdd ((Additive.toMul φ) g),
      mem_Z1_of_smul_eq_self_of_continuousMonoidHom htriv (Additive.toMul φ)⟩
  left_inv f := Subtype.ext rfl
  right_inv φ := Additive.toMul.injective (DFunLike.ext _ _ fun _ => rfl)
  map_add' f g := Additive.toMul.injective (DFunLike.ext _ _ fun _ => rfl)

/-- The homomorphism attached to a continuous `1`-cocycle by `Z1EquivOfSmulEqSelf` is the cocycle
itself. -/
@[simp]
theorem Z1EquivOfSmulEqSelf_apply (f : Z1 G M) (g : G) :
    Additive.toMul (Z1EquivOfSmulEqSelf htriv f) g = Multiplicative.ofAdd ((f : G → M) g) := (rfl)

/-- The continuous `1`-cocycle attached to a continuous homomorphism by `Z1EquivOfSmulEqSelf` is
the homomorphism itself. -/
@[simp]
theorem Z1EquivOfSmulEqSelf_symm_apply
    (φ : Additive (ContinuousMonoidHom G (Multiplicative M))) (g : G) :
    (((Z1EquivOfSmulEqSelf htriv).symm φ : Z1 G M) : G → M) g =
      Multiplicative.toAdd ((Additive.toMul φ) g) := (rfl)

end TrivialAction

section TrivialCohomology

variable {G : Type u} [Monoid G] [TopologicalSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M] (htriv : ∀ (g : G) (m : M), g • m = m)

include htriv

/-- For a trivial action `H¹(G, M)` is the group of continuous homomorphisms
`G →ₜ* Multiplicative M`. This is the continuous analogue of Mathlib's
`groupCohomology.H1IsoOfIsTrivial`.

Continuity is what makes this useful rather than decorative: without it the right-hand side is the
group of abstract homomorphisms, which for a profinite group is enormous. -/
def H1EquivOfSmulEqSelf :
    H1 G M ≃+ Additive (ContinuousMonoidHom G (Multiplicative M)) :=
  (QuotientAddGroup.quotientAddEquivOfEq
      (M := (B1 G M).addSubgroupOf (Z1 G M)) (N := ⊥) (by
        rw [B1_eq_bot_of_smul_eq_self htriv]
        exact AddSubgroup.bot_addSubgroupOf _)).trans
    (QuotientAddGroup.quotientBot.trans (Z1EquivOfSmulEqSelf htriv))

/-- `H1EquivOfSmulEqSelf` sends the class of a continuous `1`-cocycle to the homomorphism it
is. -/
@[simp]
theorem H1EquivOfSmulEqSelf_mk (f : Z1 G M) :
    H1EquivOfSmulEqSelf htriv (f : H1 G M) = Z1EquivOfSmulEqSelf htriv f := by
  simp only [H1EquivOfSmulEqSelf, AddEquiv.trans_apply,
    QuotientAddGroup.quotientAddEquivOfEq_mk]
  rw [← QuotientAddGroup.quotientBot_symm_apply f, AddEquiv.apply_symm_apply]

/-- The class of the continuous `1`-cocycle attached to a continuous homomorphism by
`H1EquivOfSmulEqSelf`. -/
@[simp]
theorem H1EquivOfSmulEqSelf_symm_apply
    (φ : Additive (ContinuousMonoidHom G (Multiplicative M))) :
    (H1EquivOfSmulEqSelf htriv).symm φ = ((Z1EquivOfSmulEqSelf htriv).symm φ : H1 G M) :=
  (H1EquivOfSmulEqSelf htriv).symm_apply_eq.2
    (((Z1EquivOfSmulEqSelf htriv).apply_symm_apply φ).symm.trans
      (H1EquivOfSmulEqSelf_mk htriv _).symm)

/-- A compact monoid has vanishing first continuous cohomology with trivial, discrete,
torsion-free coefficients. In particular, this applies to trivial integer coefficients. -/
theorem subsingleton_H1_of_isAddTorsionFree [CompactSpace G] [DiscreteTopology M]
    [IsAddTorsionFree M] : Subsingleton (H1 G M) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ (H1EquivOfSmulEqSelf htriv).injective ?_
  apply Additive.toMul.injective
  exact (Additive.toMul ((H1EquivOfSmulEqSelf htriv) x)).eq_one_of_isMulTorsionFree

/-- A finite monoid has vanishing first continuous cohomology with trivial torsion-free
coefficients. In contrast to `subsingleton_H1_of_isAddTorsionFree`, the topology on the
coefficients is arbitrary. -/
theorem subsingleton_H1_of_finite_of_isAddTorsionFree [Finite G] [IsAddTorsionFree M] :
    Subsingleton (H1 G M) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ (H1EquivOfSmulEqSelf htriv).injective <|
    Additive.toMul.injective <| ContinuousMonoidHom.ext fun g ↦ ?_
  let φ := Additive.toMul (H1EquivOfSmulEqSelf htriv x)
  -- the powers of `φ g` lie in the finite range of `φ`
  have hφ : IsOfFinOrder (φ g) := finite_powers.1 <| (Set.finite_range φ).subset <| by
    rintro _ ⟨n, rfl⟩
    exact ⟨g ^ n, map_pow φ g n⟩
  simpa using hφ.eq_one'

end TrivialCohomology

end TauCeti.ContCohomology
