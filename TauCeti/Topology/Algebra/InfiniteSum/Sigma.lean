/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import TauCeti.Order.Filter.AtTopBot.Finset

/-!
# Regrouping a series along finite fibres

Mathlib's `HasSum.sigma` regroups a series over a sigma type into the sums of its fibres, which
needs a regular topology and continuous addition to take the fibre sums. When every fibre is
finite the fibre sums are finite sums, and the regrouping holds in any topological additive monoid.
In particular a series over `A × A` can be regrouped along the antidiagonals `i + j = n`.

## Main results

* `HasSum.sigma_of_finite`: a series over `Σ b, γ b` with finite fibres sums to the same value
  when grouped by `b`.
* `HasSum.sum_antidiagonal`: a series over `A × A` sums to the same value when grouped along the
  antidiagonals.
* `HasProd.pow_natCard_fiber`: a product of factors `F (g c)` depending only on `g c`, for a map
  `g` with finite fibres, is the product of the powers `F r ^ Nat.card (g ⁻¹' {r})`.
-/

public section

open Finset Filter

/-- **Regrouping along finite fibres.** If a family over a sigma type with finite fibres sums to
`a`, then so does the family of its fibre sums. No regularity of the topology is needed. -/
@[to_additive]
theorem HasProd.sigma_of_finite {α β : Type*} {γ : β → Type*} [CommMonoid α] [TopologicalSpace α]
    [∀ b, Fintype (γ b)] {f : (Σ b, γ b) → α} {a : α} (ha : HasProd f a) :
    HasProd (fun b ↦ ∏ c, f ⟨b, c⟩) a := by
  classical
  -- the partial products over finite sets of `b` are partial products of `ha`
  exact (ha.comp TauCeti.tendsto_finset_sigma_univ_atTop).congr fun s ↦ by
    simp [Finset.prod_sigma]

/-- **Regrouping along antidiagonals.** If a family over `A × A` has product `a`, then so does
the family of its products `∏_{i + j = n} f (i, j)` along the antidiagonals. -/
@[to_additive /-- **Regrouping along antidiagonals.** If a family over `A × A` sums to `a`, then
so does the family of its sums `∑_{i + j = n} f (i, j)` along the antidiagonals. -/]
theorem HasProd.prod_antidiagonal {α A : Type*} [CommMonoid α] [TopologicalSpace α] [AddMonoid A]
    [HasAntidiagonal A] {f : A × A → α} {a : α} (ha : HasProd f a) :
    HasProd (fun n ↦ ∏ q ∈ antidiagonal n, f q) a := by
  simpa [prod_attach] using
    (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasProd_iff.2 ha).sigma_of_finite

/-- **Regrouping along the finite fibres of a map.** If every fibre of `g : ι → κ` is finite and
the factors `F (g c)` have product `a`, then so do the powers `F r ^ Nat.card (g ⁻¹' {r})`. -/
@[to_additive /-- **Regrouping along the finite fibres of a map.** If every fibre of `g : ι → κ`
is finite and the terms `F (g c)` sum to `a`, then so do the multiples
`Nat.card (g ⁻¹' {r}) • F r`. -/]
theorem HasProd.pow_natCard_fiber {α ι κ : Type*} [CommMonoid α] [TopologicalSpace α]
    {g : ι → κ} (hg : ∀ r, (g ⁻¹' {r}).Finite) {F : κ → α} {a : α}
    (ha : HasProd (fun c ↦ F (g c)) a) : HasProd (fun r ↦ F r ^ Nat.card (g ⁻¹' {r})) a := by
  classical
  -- the fibre `g ⁻¹' {r}` as the subtype `{c // g c = r}` used by `Equiv.sigmaFiberEquiv`
  let e (r : κ) : g ⁻¹' {r} ≃ {c // g c = r} :=
    Equiv.subtypeEquivRight fun _ ↦ Set.mem_preimage.trans Set.mem_singleton_iff
  have (r : κ) : Finite {c // g c = r} := (e r).finite_iff.mp (hg r).to_subtype
  let (r : κ) : Fintype {c // g c = r} := Fintype.ofFinite _
  refine ((Equiv.sigmaFiberEquiv g).hasProd_iff.mpr ha).sigma_of_finite.congr_fun fun r ↦ ?_
  calc F r ^ Nat.card (g ⁻¹' {r}) = ∏ _c : {c // g c = r}, F r := by
        rw [prod_const, card_univ, ← Nat.card_eq_fintype_card, Nat.card_congr (e r)]
    _ = _ := prod_congr rfl fun c _ ↦ (congrArg F c.property).symm
