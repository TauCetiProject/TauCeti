/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Divisible
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.LocallyConstant.Basic
import TauCeti.GroupTheory.GroupExtension.Of.Symmetric
import TauCeti.Topology.Algebra.Group.LocallyConstant.Prod

/-!
# Locally constant symmetric `2`-cocycles with divisible coefficients

Let `A` be a compact commutative topological group and let `D` be a divisible abelian group with
the trivial action of `A`. A locally constant `2`-cocycle `c : A × A → D` with `c (x, y) = c (y, x)`
is the coboundary of a locally constant function. In other words, the classes in the continuous
cohomology group `H²(A, D)`, for `D` discrete, are detected by the alternating pairing
`(x, y) ↦ c (x, y) - c (y, x)`.

The cocycle comes from a finite quotient of `A`, where the statement is
`TauCeti.isCoboundary₂_of_isCocycle₂_of_symm`.

## Main results

* `TauCeti.exists_isLocallyConstant_eq_add_sub_of_symm`: a locally constant symmetric `2`-cocycle
  of a compact commutative group with divisible coefficients is a locally constant coboundary.
-/

public section

namespace TauCeti

variable {A D : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]

/-- **A locally constant symmetric `2`-cocycle with divisible coefficients is a coboundary.** Let
`A` be a compact commutative topological group and `D` a divisible abelian group. Every locally
constant `c : A → A → D` satisfying the `2`-cocycle identity for the trivial action, and symmetric
in its two arguments, is `(x, y) ↦ φ x + φ y - φ (x * y)` for a locally constant `φ : A → D`. -/
theorem exists_isLocallyConstant_eq_add_sub_of_symm [AddCommGroup D] [IsDivisibleBy D ℕ]
    {c : A → A → D} (hc : IsLocallyConstant (Function.uncurry c))
    (hcoc : ∀ x y z, c x y + c (x * y) z = c x (y * z) + c y z) (hsymm : ∀ x y, c x y = c y x) :
    ∃ φ : A → D, IsLocallyConstant φ ∧ ∀ x y, c x y = φ x + φ y - φ (x * y) := by
  obtain ⟨V, hV⟩ := exists_openSubgroup_apply_mul_mul_eq hc
  -- The cocycle descends to the discrete quotient `Q = A ⧸ V`.
  let Q := A ⧸ V.toSubgroup
  have : DiscreteTopology Q := QuotientGroup.discreteTopology V.isOpen
  let f : Q × Q → D := fun p ↦ c p.1.out p.2.out
  have hf (x y : A) : f (x, y) = c x y := by
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul V.toSubgroup x
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul V.toSubgroup y
    simp only [f, hu, hv, hV x y u u.property v v.property]
  let _ : SMul Q D := ⟨fun _ d ↦ d⟩
  have hfcoc : groupCohomology.IsCocycle₂ f := fun x y z ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    -- The trivial action of `Q` was introduced above as `fun _ d ↦ d`, and `mk` is multiplicative.
    change f (((x * y : A) : Q), z) + f (x, y) = f (y, z) + f (x, ((y * z : A) : Q))
    rw [hf, hf, hf, hf, add_comm, hcoc, add_comm]
  obtain ⟨φ, hφ⟩ := isCoboundary₂_of_isCocycle₂_of_symm (fun _ _ ↦ rfl) hfcoc
    fun x y ↦ hsymm x.out y.out
  refine ⟨φ ∘ (↑), (IsLocallyConstant.of_discrete φ).comp_continuous QuotientGroup.continuous_mk,
    fun x y ↦ ?_⟩
  have h : φ y - φ (x * y) + φ x = f (x, y) := hφ x y
  rw [← hf, ← h, Function.comp_apply, Function.comp_apply, Function.comp_apply,
    QuotientGroup.mk_mul]
  abel

end TauCeti
