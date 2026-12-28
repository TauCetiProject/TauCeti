/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Star.SelfAdjoint

/-!
# The skew-adjoint elements of a topological star group

In a Hausdorff additive group with continuous negation and continuous star operation, the
skew-adjoint elements `{x | star x = -x}` form a closed subgroup
(`TauCeti.isClosed_skewAdjoint`). In particular they form a locally compact group when the
ambient group is locally compact, which is what a Haar measure on them needs.

In a commutative topological ring with an element `τ` of trace one and a skew unit `δ`, an element
is determined by its trace and a skew element: `(a, b) ↦ τδ⁻¹a + b` identifies pairs of skew
elements with elements of the ring (`skewAdjoint.prodEquiv`).

## Main definitions

* `skewAdjoint.prodEquiv`: the topological additive equivalence `(a, b) ↦ τδ⁻¹a + b`.

## Main results

* `TauCeti.isClosed_skewAdjoint`: the skew-adjoint elements form a closed set.
* `skewAdjoint.instLocallyCompactSpace`, `skewAdjoint.instSecondCountableTopology`: they form a
  locally compact (resp. second countable) space when the ambient space does.

## References

`skewAdjoint.prodEquiv` follows the skew splitting of `New.Floors.Place` in the Lean project
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/General/Measure/QuadricDisintegration.lean`.
-/

public section

variable {R : Type*} [AddCommGroup R] [StarAddMonoid R] [TopologicalSpace R] [ContinuousStar R]
  [ContinuousNeg R] [T2Space R]

namespace TauCeti

/-- The skew-adjoint elements of a Hausdorff topological star group form a closed set. -/
theorem isClosed_skewAdjoint : IsClosed (skewAdjoint R : Set R) :=
  isClosed_eq continuous_star continuous_neg

end TauCeti

/-- The skew-adjoint elements of a locally compact Hausdorff topological star group form a locally
compact space. -/
instance skewAdjoint.instLocallyCompactSpace [LocallyCompactSpace R] :
    LocallyCompactSpace (skewAdjoint R) :=
  TauCeti.isClosed_skewAdjoint.locallyCompactSpace

/-- The skew-adjoint elements of a second countable topological star group form a second
countable space. Mathlib's subtype instance is stated for sets, so typeclass search does not find
it for the additive subgroup `skewAdjoint R` directly. -/
instance skewAdjoint.instSecondCountableTopology {R : Type*} [AddCommGroup R] [StarAddMonoid R]
    [TopologicalSpace R] [SecondCountableTopology R] : SecondCountableTopology (skewAdjoint R) :=
  TopologicalSpace.Subtype.secondCountableTopology _

section ProdEquiv

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [ContinuousStar A] {τ : A} (hτ : τ + star τ = 1) {δ : Aˣ} (hδ : star (δ : A) = -δ)

/-- Let `τ + star τ = 1`, and let `δ` be a skew unit. Then `(a, b) ↦ τδ⁻¹a + b` is a topological
additive equivalence from pairs of skew elements to `A`. The inverse sends `x` to
`(δ (x + star x), x - τ (x + star x))`. -/
noncomputable def skewAdjoint.prodEquiv : skewAdjoint A × skewAdjoint A ≃ₜ+ A where
  toFun p := τ * ↑δ⁻¹ * (p.1 : A) + (p.2 : A)
  invFun x :=
    (⟨δ * (x + star x),
      (IsSelfAdjoint.add_star_self x).smul_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hδ)⟩,
     ⟨x - τ * (x + star x), by
      rw [skewAdjoint.mem_iff, star_sub, star_mul', star_add, star_star]
      linear_combination -(x + star x) * hτ⟩)
  left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ by
    rw [skewAdjoint.mem_iff] at ha hb
    have h_inv := skewAdjoint.mem_iff.1 (Units.inv_mem_skewAdjoint (skewAdjoint.mem_iff.2 hδ))
    have hsum : (τ * ↑δ⁻¹ * a + b) + star (τ * ↑δ⁻¹ * a + b) = ↑δ⁻¹ * a := by
      rw [star_add, star_mul', star_mul', ha, hb, h_inv]
      linear_combination ↑δ⁻¹ * a * hτ
    exact Prod.ext (Subtype.ext <| by dsimp only; rw [hsum, ← mul_assoc, Units.mul_inv, one_mul])
      (Subtype.ext <| by dsimp only; rw [hsum]; ring)
  right_inv x := by
    dsimp only; rw [mul_assoc τ, ← mul_assoc (↑δ⁻¹ : A), Units.inv_mul, one_mul]; ring
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem skewAdjoint.prodEquiv_apply {τ : A} (hτ : τ + star τ = 1) {δ : Aˣ}
    (hδ : star (δ : A) = -δ) (p : skewAdjoint A × skewAdjoint A) :
    skewAdjoint.prodEquiv hτ hδ p = τ * ↑δ⁻¹ * (p.1 : A) + (p.2 : A) :=
  (rfl)

/-- The first component of the inverse of `skewAdjoint.prodEquiv` is `δ (x + star x)`. -/
@[simp]
theorem skewAdjoint.coe_prodEquiv_symm_fst (x : A) :
    (((skewAdjoint.prodEquiv hτ hδ).symm x).1 : A) = δ * (x + star x) :=
  (rfl)

/-- The second component of the inverse of `skewAdjoint.prodEquiv` is `x - τ (x + star x)`. -/
@[simp]
theorem skewAdjoint.coe_prodEquiv_symm_snd (x : A) :
    (((skewAdjoint.prodEquiv hτ hδ).symm x).2 : A) = x - τ * (x + star x) :=
  (rfl)

end ProdEquiv
