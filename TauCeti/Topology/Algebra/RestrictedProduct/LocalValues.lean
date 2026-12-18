/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.RestrictedProduct.ProductLevel

/-!
# Local values of continuous homomorphisms on restricted products

A continuous homomorphism on a restricted product of commutative groups, with values in a
T₁ commutative group, evaluates at an element as the product of its local values whenever
only finitely many of them differ from one. The closed-kernel criterion for the restricted
product proves the formula for a given finite support.

This applies to characters with p-adic values as well as complex-valued characters.

## Main results

* `ContinuousMonoidHom.restrictedProduct_apply_eq_prod` computes the value on a given finite
  support.
* `ContinuousMonoidHom.restrictedProduct_apply_eq_finprod` gives the finite-product formulation.
-/

public section

open scoped RestrictedProduct

namespace ContinuousMonoidHom

variable {ι : Type*} [DecidableEq ι] {G : ι → Type*}
  [∀ i, CommGroup (G i)] [∀ i, TopologicalSpace (G i)] {B : ∀ i, Subgroup (G i)}
  {H : Type*} [CommGroup H] [TopologicalSpace H] [T1Space H]

/-- A continuous homomorphism on a restricted product evaluates as the product of its
single-coordinate values if those outside the given finite set equal one. -/
theorem restrictedProduct_apply_eq_prod (χ : (Πʳ i, [G i, B i]) →ₜ* H)
    (x : Πʳ i, [G i, B i]) (S : Finset ι)
    (h : ∀ i ∉ S, χ (RestrictedProduct.mulSingle B i (x i)) = 1) :
    χ x = ∏ i ∈ S, χ (RestrictedProduct.mulSingle B i (x i)) := by
  have hk : x / (∏ i ∈ S, RestrictedProduct.mulSingle B i (x i)) ∈ χ.ker := by
    refine χ.ker.mem_of_forall_mulSingle_mem χ.isClosed_ker fun i ↦ ?_
    refine MonoidHom.mem_ker.mpr ?_
    -- Forgetting continuity leaves the same underlying function.
    change χ (RestrictedProduct.mulSingle B i
      ((x / ∏ j ∈ S, RestrictedProduct.mulSingle B j (x j)) i)) = 1
    rw [RestrictedProduct.div_prod_mulSingle_apply]
    by_cases hi : i ∈ S
    · simp [hi]
    · simpa only [hi, ite_false] using h i hi
  have he := MonoidHom.mem_ker.mp hk
  rw [map_div, map_prod] at he
  exact div_eq_one.mp he

/-- If the local values have finite multiplicative support, the value of the homomorphism is
their finite product. -/
theorem restrictedProduct_apply_eq_finprod (χ : (Πʳ i, [G i, B i]) →ₜ* H)
    (x : Πʳ i, [G i, B i])
    (h : (Function.mulSupport fun i ↦ χ (RestrictedProduct.mulSingle B i (x i))).Finite) :
    χ x = ∏ᶠ i, χ (RestrictedProduct.mulSingle B i (x i)) := by
  classical
  refine (χ.restrictedProduct_apply_eq_prod x h.toFinset fun i hi ↦ ?_).trans ?_
  · by_contra hn
    exact hi (h.mem_toFinset.mpr hn)
  · symm
    exact finprod_eq_prod_of_mulSupport_subset _ fun i hi ↦ h.mem_toFinset.mpr hi

end ContinuousMonoidHom
