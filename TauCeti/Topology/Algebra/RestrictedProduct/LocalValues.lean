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

A continuous homomorphism on a restricted product of groups, with values in a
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
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] {B : ∀ i, Subgroup (G i)}
  {H : Type*} [CommGroup H] [TopologicalSpace H] [T1Space H]

/-- A continuous homomorphism on a restricted product evaluates as the product of its
single-coordinate values if those outside the given finite set equal one. -/
theorem restrictedProduct_apply_eq_prod (χ : (Πʳ i, [G i, B i]) →ₜ* H)
    (x : Πʳ i, [G i, B i]) (S : Finset ι)
    (h : ∀ i ∉ S, χ (RestrictedProduct.mulSingle B i (x i)) = 1) :
    χ x = ∏ i ∈ S, χ (RestrictedProduct.mulSingle B i (x i)) := by
  let f (T : Finset ι) : Πʳ i, [G i, B i] :=
    ⟨fun i ↦ if i ∈ T then x i else 1,
      Filter.Eventually.mono T.finite_toSet.compl_mem_cofinite fun i hi ↦ by
        dsimp only
        split_ifs with hiS
        · exact (hi hiS).elim
        · exact (B i).one_mem⟩
  have hf (T : Finset ι) : χ (f T) = ∏ i ∈ T, χ (RestrictedProduct.mulSingle B i (x i)) := by
    induction T using Finset.induction_on with
    | empty =>
      have heq : f ∅ = 1 := by ext i; simp [f]
      simp [heq]
    | @insert i T hi ih =>
      have heq : f (insert i T) = RestrictedProduct.mulSingle B i (x i) * f T := by
        ext j
        rw [RestrictedProduct.mul_apply]
        by_cases hji : j = i
        · subst j
          simp [f, hi]
        · simp [f, hji, RestrictedProduct.mulSingle_eq_of_ne _ _ hji]
      rw [heq, map_mul, ih, Finset.prod_insert hi]
  have hk : x / f S ∈ χ.ker := by
    refine χ.ker.mem_of_forall_mulSingle_mem χ.isClosed_ker fun i ↦ ?_
    refine MonoidHom.mem_ker.mpr ?_
    change χ (RestrictedProduct.mulSingle B i (x i / (if i ∈ S then x i else 1))) = 1
    by_cases hi : i ∈ S
    · simp [hi]
    · simpa only [hi, ite_false, div_one] using h i hi
  have he := MonoidHom.mem_ker.mp hk
  rw [map_div] at he
  change χ x / χ (f S) = 1 at he
  rw [hf] at he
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
