/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.FreeGradedCommutative
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import TauCeti.RingTheory.GradedAlgebra.Generators
import TauCeti.Algebra.GradedFunLike

/-!
# Graded comparisons of free presentations

Over a commutative coefficient ring on which two acts injectively, two free presentations
with the same indexed generator degrees admit the canonical comparison
`IsFreeGradedCommutative.algEquiv`. It transports standard-monomial calculations from one
presentation to the other.

The comparison preserves homogeneous membership when the source is a graded algebra and
the target pieces are multiplicatively graded.
When both families are graded algebras it also reflects homogeneous membership. The bundled
graded algebra map allows graded constructions to use the comparison directly; exchanging
the presentations gives its inverse direction.

## Main definitions

* `IsFreeGradedCommutative.algEquivGradedAlgHom`: the canonical comparison as a graded map.

## Main results

* `IsFreeGradedCommutative.algEquiv_map_mem`: the comparison preserves homogeneous membership.
* `IsFreeGradedCommutative.algEquiv_mem_iff`: the comparison also reflects membership when both
  families are graded algebras.
* `IsFreeGradedCommutative.coe_algEquivGradedAlgHom`: the bundled map evaluates as the canonical
  algebra equivalence.
-/

public section

namespace TauCeti.IsFreeGradedCommutative

variable {K A B ι : Type*} [CommRing K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
  [LinearOrder ι] {𝒜 : ℤ → Submodule K A} {ℬ : ℤ → Submodule K B}
  {x : ι → A} {y : ι → B} {deg : ι → ℕ} [GradedAlgebra 𝒜]

section Preservation
variable [SetLike.GradedMonoid ℬ]

/-- The presentation comparison preserves homogeneous degrees. -/
theorem algEquiv_map_mem (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hy : IsFreeGradedCommutative ℬ y deg) (h₂ : IsSMulRegular K (2 : K))
    {p : ℤ} {a : A} (ha : a ∈ 𝒜 p) : hx.algEquiv hy h₂ a ∈ ℬ p :=
  (hx.algEquiv hy h₂).toAlgHom.map_mem_of_adjoin_range_eq_top hx.adjoin_range_eq_top hx.mem
    (fun i => (hx.algEquiv_x hy h₂ i).symm ▸ hy.mem i) ha

end Preservation

variable [GradedAlgebra ℬ]

/-- The presentation comparison as a graded algebra map. -/
noncomputable def algEquivGradedAlgHom (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hy : IsFreeGradedCommutative ℬ y deg) (h₂ : IsSMulRegular K (2 : K)) : 𝒜 →ₐᵍ[K] ℬ :=
  GradedAlgHom.ofAdjoinRangeEqTop (hx.algEquiv hy h₂).toAlgHom
    hx.adjoin_range_eq_top hx.mem (fun i ↦ (hx.algEquiv_x hy h₂ i).symm ▸ hy.mem i)

/-- The graded comparison evaluates as the canonical algebra equivalence. -/
@[simp]
theorem coe_algEquivGradedAlgHom (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hy : IsFreeGradedCommutative ℬ y deg) (h₂ : IsSMulRegular K (2 : K)) :
    ⇑(hx.algEquivGradedAlgHom hy h₂) = hx.algEquiv hy h₂ :=
  GradedAlgHom.coe_ofAdjoinRangeEqTop _ _ _ _

/-- The graded comparison has the canonical comparison as its underlying algebra map. -/
@[simp]
theorem algEquivGradedAlgHom_toAlgHom (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hy : IsFreeGradedCommutative ℬ y deg) (h₂ : IsSMulRegular K (2 : K)) :
    (hx.algEquivGradedAlgHom hy h₂).toAlgHom = (hx.algEquiv hy h₂).toAlgHom := by
  ext a
  exact congrFun (hx.coe_algEquivGradedAlgHom hy h₂) a

/-- Homogeneous membership under the comparison simplifies to membership in the source. -/
@[simp]
theorem algEquiv_mem_iff (hx : IsFreeGradedCommutative 𝒜 x deg)
    (hy : IsFreeGradedCommutative ℬ y deg) (h₂ : IsSMulRegular K (2 : K)) {p : ℤ} {a : A} :
    hx.algEquiv hy h₂ a ∈ ℬ p ↔ a ∈ 𝒜 p := by
  have hinj : Function.Injective (hx.algEquivGradedAlgHom hy h₂) := by
    intro b c hbc
    apply (hx.algEquiv hy h₂).injective
    simpa only [coe_algEquivGradedAlgHom] using hbc
  rw [← congrFun (hx.coe_algEquivGradedAlgHom hy h₂) a]
  exact Graded.map_mem_iff_of_injective (hx.algEquivGradedAlgHom hy h₂) hinj

end TauCeti.IsFreeGradedCommutative
