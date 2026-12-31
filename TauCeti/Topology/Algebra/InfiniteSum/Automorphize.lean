/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Module
import TauCeti.GroupTheory.Coset.Basic

/-!
# Evaluating an automorphized function

`MulAction.automorphize f` sums `f` over the orbits of a group action: at the class of a point
`a` it is the sum `∑' g, f (g • a)` over the group, in which a point of the orbit occurs once for
each group element that carries `a` to it. Similarly `QuotientGroup.automorphize f` sums `f` over
the orbits of a subgroup `Γ`. At the class of a point `g` it is the orbit sum `∑' γ, f (γ • g)`,
where `γ` ranges over the opposite subgroup `Γ.op` acting on `G` by right multiplication.
Inversion turns this into a sum over the right coset `Γ g`
(`QuotientGroup.automorphize_quotientRightRelEquivQuotientLeftRel`).
-/

public section

variable {M : Type*} [TopologicalSpace M] [AddCommMonoid M]

/-- The automorphization of `f`, evaluated at the orbit of `a`, is the sum of `f (g • a)` over the
group elements `g`. A point of the orbit is counted once for each `g` carrying `a` to it. -/
@[to_additive /-- The automorphization of `f`, evaluated at the orbit of `a`, is the sum of
`f (g +ᵥ a)` over the group elements `g`. A point of the orbit is counted once for each `g` carrying
`a` to it. -/]
theorem MulAction.automorphize_mk {G α : Type*} [Group G] [MulAction G α] (f : α → M) (a : α) :
    automorphize f (Quotient.mk (orbitRel G α) a) = ∑' g : G, f (g • a) :=
  rfl

variable {G : Type*} [Group G] {Γ : Subgroup G}

/-- The automorphization of `f`, evaluated at the class of `g`, is the sum of `f` over the orbit
of `g` under right multiplication by `Γ`. -/
@[to_additive /-- The automorphization of `f`, evaluated at the class of `g`, is the sum of `f`
over the orbit of `g` under right addition by `Γ`. -/]
theorem QuotientGroup.automorphize_mk (f : G → M) (g : G) :
    QuotientGroup.automorphize f (g : G ⧸ Γ) = ∑' γ : Γ.op, f (γ • g) :=
  rfl

variable (Γ) in
/-- Under `Γ g ↦ g⁻¹ Γ`, Mathlib's sum `∑_γ f(x γ)` over a left coset `x Γ` becomes the sum of
`f((γ g)⁻¹)` over the right coset `Γ g`. -/
@[to_additive /-- Under `Γ + g ↦ -g + Γ`, Mathlib's sum `∑_γ f(x + γ)` over a left coset `x + Γ`
becomes the sum of `f(-(γ + g))` over the right coset `Γ + g`. -/]
theorem QuotientGroup.automorphize_quotientRightRelEquivQuotientLeftRel (f : G → M) (g : G) :
    automorphize f (quotientRightRelEquivQuotientLeftRel Γ (Quotient.mk _ g)) =
      ∑' γ : Γ, f (γ * g)⁻¹ := by
  rw [← Quotient.mk''_eq_mk, quotientRightRelEquivQuotientLeftRel_mk, automorphize_mk,
    ← ((Equiv.inv Γ).trans Γ.equivOp).tsum_eq]
  refine tsum_congr fun γ ↦ congrArg f ?_
  simp [Subgroup.smul_def]
