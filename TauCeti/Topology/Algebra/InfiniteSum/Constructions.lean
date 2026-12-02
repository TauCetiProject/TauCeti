/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Grouping infinite products over finite fibers

This file supplements Mathlib's results on infinite products and sums with the grouping of a
product or sum indexed by `β × γ`, for a finite type `γ`, into the products or sums over its
finite fibers, with no hypothesis on the topology of the target, as well as invariance and finite
fiber decompositions for infinite products and sums restricted to preimages `χ ⁻¹' S`.

## Main results

* `HasProd.prod_fiberwise_of_fintype`, `HasSum.sum_fiberwise_of_fintype`: a family on `β × γ` for
  a finite type `γ` has the same product (sum) as the products (sums) of its finite fibers.
* `tprod_preimage_eq_of_equiv`, `tsum_preimage_eq_of_equiv`: invariance of a preimage-restricted
  infinite product (sum) under a `χ`-preserving bijection.
* `tprod_preimage_coe_finset`, `tsum_preimage_coe_finset`: decomposition of an infinite product
  (sum) over `χ ⁻¹' F` for `F : Finset α` into the finite product (sum) over fibers `a ∈ F`.
-/

public section

/-- **Summing over the finite fibers of a product**: if a family `f` on `β × γ`, for a finite type
`γ`, has product `a`, then so does the family of products `b ↦ ∏_c f (b, c)` over the fibers. No
continuity of the multiplication and no separation axiom is needed, since the fibers are finite. -/
@[to_additive /-- **Summing over the finite fibers of a product**: if a family `f` on `β × γ`, for
a finite type `γ`, has sum `a`, then so does the family of sums `b ↦ ∑_c f (b, c)` over the fibers.
No continuity of the addition and no separation axiom is needed, since the fibers are finite. -/]
theorem HasProd.prod_fiberwise_of_fintype {β γ E : Type*} [CommMonoid E] [TopologicalSpace E]
    [Fintype γ] {f : β × γ → E} {a : E} (hf : HasProd f a) :
    HasProd (fun b ↦ ∏ c, f (b, c)) a := by
  classical
  have h : Filter.Tendsto (fun T : Finset β ↦ T ×ˢ (Finset.univ : Finset γ)) Filter.atTop
      Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.2 fun S ↦ ⟨S.image Prod.fst, fun T hT x hx ↦ ?_⟩
    exact Finset.mem_product.2 ⟨hT (Finset.mem_image_of_mem _ hx), Finset.mem_univ _⟩
  rw [HasProd, SummationFilter.unconditional_filter] at hf ⊢
  exact (hf.comp h).congr fun T ↦ by simp [Finset.prod_product]

/-- A bijection `e : ι ≃ ι` preserving a classifying map `χ : ι → α` and transporting `f` to `g`
on `χ ⁻¹' S` preserves the fiber-restricted infinite product. -/
@[to_additive /-- A bijection `e : ι ≃ ι` preserving a classifying map `χ : ι → α` and transporting
`f` to `g` on `χ ⁻¹' S` preserves the fiber-restricted infinite sum. -/]
theorem tprod_preimage_eq_of_equiv {ι α E : Type*} [CommMonoid E] [TopologicalSpace E]
    {χ : ι → α} {f g : ι → E} (S : Set α) (e : ι ≃ ι) (hχ : ∀ i, χ (e i) = χ i)
    (hfg : ∀ i, χ i ∈ S → f (e i) = g i) :
    ∏' i : χ ⁻¹' S, f i = ∏' i : χ ⁻¹' S, g i := by
  let e' : χ ⁻¹' S ≃ χ ⁻¹' S := e.subtypeEquiv fun i ↦ by simp [hχ]
  rw [← e'.tprod_eq]
  exact tprod_congr fun i ↦ hfg i i.property

/-- For a finite subset `F : Finset α`, when each fiber `i : χ ⁻¹' {a} ↦ f i` is multipliable for
`a ∈ F`, the infinite product over `χ ⁻¹' F` decomposes as the finite product over `a ∈ F` of the
fiber products. -/
@[to_additive /-- For a finite subset `F : Finset α`, when each fiber `i : χ ⁻¹' {a} ↦ f i` is
summable for `a ∈ F`, the infinite sum over `χ ⁻¹' F` decomposes as the finite sum over `a ∈ F` of
the fiber sums. -/]
theorem tprod_preimage_coe_finset {ι α E : Type*} [CommMonoid E] [TopologicalSpace E]
    [ContinuousMul E] [T2Space E] {χ : ι → α} {f : ι → E} (F : Finset α)
    (hm : ∀ a ∈ F, Multipliable fun i : χ ⁻¹' {a} ↦ f i) :
    ∏' i : χ ⁻¹' (F : Set α), f i = ∏ a ∈ F, ∏' i : χ ⁻¹' {a}, f i := by
  rw [← Finset.set_biUnion_preimage_singleton χ F]
  exact Multipliable.tprod_finset_bUnion_disjoint
    (fun _ _ _ _ h ↦ Disjoint.preimage χ (Set.disjoint_singleton.mpr h)) hm
