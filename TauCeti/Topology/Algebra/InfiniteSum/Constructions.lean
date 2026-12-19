/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Grouping infinite products over finite fibers

This file supplements Mathlib's results on infinite products and sums with the grouping of a
product or sum indexed by `β × γ`, for a finite type `γ`, into the products or sums over its
finite fibers, with no hypothesis on the topology of the target, and with the reduction of a
product or sum over `β × γ` to the single fiber outside which the family is trivial. It also
computes the sum of a family along a zero-padded enumeration of its index type.

## Main results

* `HasProd.prod_fiberwise_of_fintype`, `HasSum.sum_fiberwise_of_fintype`: a family on `β × γ` for
  a finite type `γ` has the same product (sum) as the products (sums) of its finite fibers.
* `TauCeti.tprod_prod_eq_tprod_of_forall_snd_ne`, `TauCeti.tsum_prod_eq_tsum_of_forall_snd_ne`:
  a product (sum)
  over `β × γ` of a family equal to one (zero) off the fiber `β × {c}` is the product (sum) over
  that fiber.
* `TauCeti.hasSum_sumElim_zero_comp_of_forall_inl_mem_range`,
  `TauCeti.hasSum_sumElim_zero_comp_subtype`: a family padded with zeros indexed by another type,
  listed by an injection that meets every index of the family, has the same sum.

The last two are adapted from B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>),
`CKMA/Analysis/IntegralEquation/Mercer.lean`.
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

namespace TauCeti

/-- **A product over a product type with one nontrivial fiber**: if a family `f` on `β × γ` is one
off the fiber `β × {c}`, its product is the product of `b ↦ f (b, c)`. Nothing is assumed about
convergence or the topology. -/
@[to_additive tsum_prod_eq_tsum_of_forall_snd_ne /-- **A sum over a product type with one
nontrivial fiber**: if a family `f` on `β × γ` is zero off the fiber `β × {c}`, its sum is the sum
of `b ↦ f (b, c)`. Nothing is assumed about convergence or the topology. -/]
theorem tprod_prod_eq_tprod_of_forall_snd_ne {β γ E : Type*} [CommMonoid E] [TopologicalSpace E]
    {f : β × γ → E} (c : γ) (h : ∀ b c', c' ≠ c → f (b, c') = 1) :
    ∏' p, f p = ∏' b, f (b, c) := by
  refine ((Prod.mk_left_injective c).tprod_eq fun p hp ↦ ⟨p.1, Prod.ext rfl ?_⟩).symm
  by_contra hne
  exact hp (h p.1 p.2 (Ne.symm hne))

/-- Along an injection `c : κ → ι ⊕ β` meeting every `Sum.inl i`, the family `f` padded with
zeros indexed by `β` has the same sum as `f`. -/
theorem hasSum_sumElim_zero_comp_of_forall_inl_mem_range {ι κ β E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] {c : κ → ι ⊕ β} (hcinj : Function.Injective c)
    (hc : ∀ i, Sum.inl i ∈ Set.range c) {f : ι → E} {a : E} (hf : HasSum f a) :
    HasSum (Sum.elim f (fun _ : β ↦ 0) ∘ c) a := by
  have hs : HasSum (Sum.elim f (fun _ : β ↦ 0)) a := by
    rw [← Sum.inl_injective.hasSum_iff (by rintro (i | n) h <;> simp_all), Sum.elim_comp_inl]
    exact hf
  refine (hcinj.hasSum_iff ?_).2 hs
  rintro (i | n) h
  · exact (h (hc i)).elim
  · rfl

/-- A family vanishing off `P` has the same sum along an injection `c : κ → P ⊕ β` that meets
every `Sum.inl i`, when its restriction to `P` is padded with zeros indexed by `β`. -/
theorem hasSum_sumElim_zero_comp_subtype {ι κ β E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] {P : Set ι} {c : κ → P ⊕ β} (hcinj : Function.Injective c)
    (hc : ∀ i, Sum.inl i ∈ Set.range c) {f : ι → E} {a : E} (hf : ∀ i ∉ P, f i = 0)
    (h : HasSum f a) : HasSum (Sum.elim (fun i : P ↦ f i) (fun _ : β ↦ 0) ∘ c) a :=
  hasSum_sumElim_zero_comp_of_forall_inl_mem_range hcinj hc
    ((hasSum_subtype_iff_of_support_subset fun i hi ↦ by_contra fun h' ↦ hi (hf i h')).mpr h)

end TauCeti
