/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Bundles of topological groups

A **bundle of groups** over a topological space `X` is a topological space `E` with a continuous
projection `π : E → X` and a group structure on each fibre `π⁻¹(x)`, such that the fibrewise
unit `X → E`, the fibrewise multiplication `E ×_X E → E` and the fibrewise inversion `E → E` are
continuous. When `X` and `E` are profinite spaces and the fibres are pro-`C` groups, this is a
bundle of pro-`C` groups in the sense of Neukirch–Schmidt–Wingberg, the indexing object of a free
pro-`C` product over a profinite space. Such free products arise for Galois groups with
restricted ramification, because the primes of an infinite algebraic extension of a number field
form a profinite space rather than a discrete set.

The group structure is carried by the fibres themselves, as the family of groups
`TauCeti.GroupBundle.Fiber`, so each fibre is an ordinary group and no junk value is attached to
pairs of points in different fibres. Each fibre is a topological group in the subspace topology;
when `E` is compact and `X` is `T₁`, each fibre is compact, so over a profinite total space the
fibres are profinite groups.

## Main definitions

* `TauCeti.GroupBundle X E`: a bundle of groups over `X` with total space `E`.
* `TauCeti.GroupBundle.Fiber`: the fibre over a point, a group.

## Main results

* `TauCeti.GroupBundle.continuous_coe_one`, `TauCeti.GroupBundle.continuous_coe_mul`,
  `TauCeti.GroupBundle.continuous_coe_inv`: the fibrewise operations are continuous, along any
  continuous families of points in varying fibres.
* `TauCeti.GroupBundle.instIsTopologicalGroupFiber`: each fibre is a topological group.
* `TauCeti.GroupBundle.instCompactSpaceFiber`: over a compact total space and a `T₁` base, each
  fibre is compact.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
  Definition (4.3.1).
-/

public section

namespace TauCeti

universe u v w

/-- A **bundle of groups** over a topological space `X` with total space `E`: a continuous
projection `proj : E → X` together with a group structure on each fibre `{g // proj g = x}`, such
that the fibrewise unit, multiplication and inversion are continuous. Multiplication is a map on
the fibre product `{p : E × E // proj p.fst = proj p.snd}`, and inversion is a map on `E`.

When `X` and `E` are profinite, this is a bundle of profinite groups in the sense of
Neukirch–Schmidt–Wingberg, Definition (4.3.1). -/
structure GroupBundle (X : Type u) (E : Type v) [TopologicalSpace X] [TopologicalSpace E] where
  /-- The projection of the total space to the base. -/
  proj : E → X
  /-- The projection is continuous. -/
  continuous_proj : Continuous proj
  /-- The group structure of the fibre over each point. -/
  group (x : X) : Group {g : E // proj g = x}
  /-- The unit section `x ↦ 1_x` is continuous. -/
  continuous_one : Continuous fun x ↦ ((@One.one _ (group x).toOne : {g : E // proj g = x}) : E)
  /-- The fibrewise multiplication `E ×_X E → E` is continuous. -/
  continuous_mul : Continuous fun p : {p : E × E // proj p.fst = proj p.snd} ↦
    ((@Mul.mul _ (group (proj p.val.fst)).toMul ⟨p.val.fst, rfl⟩ ⟨p.val.snd, p.property.symm⟩ :
      {g : E // proj g = proj p.val.fst}) : E)
  /-- The fibrewise inversion `E → E` is continuous. -/
  continuous_inv : Continuous fun g : E ↦
    ((@Inv.inv _ (group (proj g)).toInv ⟨g, rfl⟩ : {g' : E // proj g' = proj g}) : E)

namespace GroupBundle

variable {X : Type u} {E : Type v} [TopologicalSpace X] [TopologicalSpace E]
  (B : GroupBundle X E)

/-- The **fibre** of a bundle of groups over a point `x`: the points of the total space lying
over `x`, a group. -/
abbrev Fiber (x : X) : Type v := {g : E // B.proj g = x}

instance (x : X) : Group (B.Fiber x) := B.group x

@[simp]
theorem proj_coe {x : X} (g : B.Fiber x) : B.proj g = x :=
  g.property

/-- The unit of a fibre does not depend on which base point names the fibre. -/
theorem coe_one_of_eq {x y : X} (h : x = y) : ((1 : B.Fiber x) : E) = ((1 : B.Fiber y) : E) := by
  subst h
  rfl

/-- The multiplication of two points of the same fibre does not depend on which fibre the two
points are regarded as lying in: transporting both factors along an equality of base points
transports the product. -/
theorem coe_mul_of_eq {x y : X} (h : x = y) (a b : B.Fiber x) :
    ((a * b : B.Fiber x) : E) =
      ((⟨a, (B.proj_coe a).trans h⟩ * ⟨b, (B.proj_coe b).trans h⟩ : B.Fiber y) : E) := by
  subst h
  rfl

/-- Inversion does not depend on which fibre the point is regarded as lying in. -/
theorem coe_inv_of_eq {x y : X} (h : x = y) (a : B.Fiber x) :
    ((a⁻¹ : B.Fiber x) : E) = (((⟨a, (B.proj_coe a).trans h⟩ : B.Fiber y)⁻¹ : B.Fiber y) : E) := by
  subst h
  rfl

variable {Y : Type w} [TopologicalSpace Y]

/-- The unit section is continuous along any continuous map to the base. -/
theorem continuous_coe_one {k : Y → X} (hk : Continuous k) :
    Continuous fun y ↦ ((1 : B.Fiber (k y)) : E) :=
  B.continuous_one.comp hk

/-- **The fibrewise multiplication is continuous.** For continuous families `a y` and `b y` of
points in the fibres over `k y`, the family of products `a y * b y` is continuous. -/
theorem continuous_coe_mul {k : Y → X} {a b : ∀ y, B.Fiber (k y)}
    (ha : Continuous fun y ↦ (a y : E)) (hb : Continuous fun y ↦ (b y : E)) :
    Continuous fun y ↦ ((a y * b y : B.Fiber (k y)) : E) := by
  have hp : Continuous fun y ↦
      (⟨((a y : E), (b y : E)), ((B.proj_coe (a y)).trans (B.proj_coe (b y)).symm)⟩ :
        {p : E × E // B.proj p.fst = B.proj p.snd}) :=
    (ha.prodMk hb).subtype_mk _
  refine (B.continuous_mul.comp hp).congr fun y ↦ ?_
  exact (B.coe_mul_of_eq (B.proj_coe (a y)).symm (a y) (b y)).symm

/-- **The fibrewise inversion is continuous.** For a continuous family `a y` of points in the
fibres over `k y`, the family of inverses is continuous. -/
theorem continuous_coe_inv {k : Y → X} {a : ∀ y, B.Fiber (k y)}
    (ha : Continuous fun y ↦ (a y : E)) :
    Continuous fun y ↦ (((a y)⁻¹ : B.Fiber (k y)) : E) := by
  refine (B.continuous_inv.comp ha).congr fun y ↦ ?_
  exact (B.coe_inv_of_eq (B.proj_coe (a y)).symm (a y)).symm

/-- Each fibre of a bundle of groups is a topological group in the subspace topology. -/
instance instIsTopologicalGroupFiber (x : X) : IsTopologicalGroup (B.Fiber x) where
  continuous_mul := (B.continuous_coe_mul (k := fun _ : B.Fiber x × B.Fiber x ↦ x)
    (continuous_subtypeVal.comp continuous_fst)
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  continuous_inv := (B.continuous_coe_inv (k := fun _ : B.Fiber x ↦ x)
    continuous_subtypeVal).subtype_mk _

/-- Over a compact total space and a `T₁` base, each fibre is compact. Together with the subspace
instances for separation and total disconnectedness, the fibres of a bundle of groups with
profinite total space over a `T₁` base are profinite groups. -/
instance instCompactSpaceFiber [CompactSpace E] [T1Space X] (x : X) : CompactSpace (B.Fiber x) :=
  isCompact_iff_compactSpace.mp (isClosed_singleton.preimage B.continuous_proj).isCompact

end GroupBundle

end TauCeti
