/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import TauCeti.Algebra.Order.Antidiag.Prod
import TauCeti.Data.Nat.DiffMin
import TauCeti.Order.Filter.AtTopBot.Finset

/-!
# Regrouping a series along finite fibres

Mathlib's `HasSum.sigma` regroups a series over a sigma type into the sums of its fibres, which
needs a regular topology and continuous addition to take the fibre sums. When every fibre is
finite the fibre sums are finite sums, and the regrouping holds in any topological additive monoid.
In particular a series over `A × A` can be regrouped along the antidiagonals `i + j = n`, or by the
total over the pairs `(m, N - m)` with `m ≤ N`.

## Main results

* `HasSum.sigma_of_finite`: a series over `Σ b, γ b` with finite fibres sums to the same value
  when grouped by `b`.
* `HasSum.sum_antidiagonal`: a series over `A × A` sums to the same value when grouped along the
  antidiagonals.
* `HasSum.sum_Iic`: a series over `A × A` sums to the same value when grouped by the total, along
  the pairs `(m, N - m)` with `m ≤ N`.
* `tsum_tsum_eq_tsum_sum_Iic`: a double sum in a complete lattice such as `[0, ∞]` is the sum over
  the totals `N` of the sums over the pairs `(N - m, m)` with `m ≤ N`.
* `HasSum.sum_fiberwise_of_finite`: regroup along the finite fibres of a map.
* `HasSum.sum_fiberwise_nat_pair_gap`: regroup a double series by the gap and smaller index.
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

/-- **Regrouping by the total.** If a family over `A × A` has product `a`, for a canonically ordered
`A` with ordered subtraction, then so does the family of its products `∏_{m ≤ N} f (m, N - m)` over
the pairs with total `N`. This applies to `A = ι → ℕ`, which has no `Finset.HasAntidiagonal`
instance. -/
@[to_additive /-- **Regrouping by the total.** If a family over `A × A` sums to `a`, for a
canonically ordered `A` with ordered subtraction, then so does the family of its sums
`∑_{m ≤ N} f (m, N - m)` over the pairs with total `N`. This applies to `A = ι → ℕ`, which has no
`Finset.HasAntidiagonal` instance. -/]
theorem HasProd.prod_Iic {α A : Type*} [CommMonoid α] [TopologicalSpace α] [AddCommSemigroup A]
    [PartialOrder A] [CanonicallyOrderedAdd A] [Sub A] [OrderedSub A] [AddLeftReflectLE A]
    [LocallyFiniteOrderBot A] {f : A × A → α} {a : α} (ha : HasProd f a) :
    HasProd (fun N ↦ ∏ m ∈ Iic N, f (m, N - m)) a := by
  refine (sigmaIicEquivProd.hasProd_iff.2 ha).sigma_of_finite.congr_fun fun N ↦ ?_
  simp only [Function.comp_apply, sigmaIicEquivProd_apply]
  exact (prod_coe_sort (Iic N) fun m ↦ f (m, N - m)).symm

/-- **Regrouping a double sum by the total.** In a complete lattice such as `[0, ∞]`, where every
sum exists, a double sum is the sum over the totals `N` of the finite sums over the pairs
`(N - m, m)` with `m ≤ N`. -/
theorem tsum_tsum_eq_tsum_sum_Iic {α A : Type*} [AddCommMonoid α] [CompleteLattice α]
    [CanonicallyOrderedAdd α] [TopologicalSpace α] [SupConvergenceClass α] [ContinuousAdd α]
    [T3Space α] [AddCommSemigroup A] [PartialOrder A] [CanonicallyOrderedAdd A] [Sub A]
    [OrderedSub A] [AddLeftReflectLE A] [LocallyFiniteOrderBot A] (f : A → A → α) :
    ∑' (a : A) (b : A), f a b = ∑' N : A, ∑ m ∈ Iic N, f (N - m) m := by
  rw [tsum_comm, ← tsum_prod (f := fun m n ↦ f n m)]
  exact (HasSum.sum_Iic CompleteLattice.summable.hasSum).tsum_eq.symm

/-- Regroup a convergent product along the finite fibres of a map, without separation or
continuity assumptions on multiplication. -/
@[to_additive /-- Regroup a convergent sum along the finite fibres of a map, without separation or
continuity assumptions on addition. -/]
theorem HasProd.prod_fiberwise_of_finite {A ι κ : Type*} [CommMonoid A] [TopologicalSpace A]
    {f : ι → A} {a : A} (h : HasProd f a) (g : ι → κ)
    (hg : ∀ k, {i | g i = k}.Finite) :
    HasProd (fun k ↦ ∏ i ∈ (hg k).toFinset, f i) a := by
  classical
  let (k : κ) : Fintype {i // g i = k} := (hg k).fintype
  refine ((Equiv.sigmaFiberEquiv g).hasProd_iff.mpr h).sigma_of_finite.congr_fun fun k ↦ ?_
  exact prod_subtype (hg k).toFinset (fun _ ↦ (hg k).mem_toFinset) f

/-- Regroup an unconditionally convergent double series by the gap `e` and smaller index `j`.
On the diagonal (`e = 0`) take `f (j,j)` once; elsewhere add the two orders of the pair. -/
theorem HasSum.sum_fiberwise_nat_pair_gap {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    {f : ℕ × ℕ → A} {a : A} (h : HasSum f a) :
    HasSum (fun (ej : ℕ × ℕ) ↦ if ej.1 = 0 then f (ej.2, ej.2)
      else f (ej.2, ej.2 + ej.1) + f (ej.2 + ej.1, ej.2)) a := by
  let g (v : ℕ × ℕ) := (max v.1 v.2 - min v.1 v.2, min v.1 v.2)
  have hset (ej : ℕ × ℕ) : {v | g v = ej} = ↑(Nat.gapFiber ej.1 ej.2) := by
    rcases ej with ⟨e, j⟩
    ext v
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Nat.mem_gapFiber, g]
  have hg (ej : ℕ × ℕ) : {v | g v = ej}.Finite :=
    hset ej ▸ (Nat.gapFiber ej.1 ej.2).finite_toSet
  refine (h.sum_fiberwise_of_finite g hg).congr_fun fun ⟨e, j⟩ ↦ ?_
  have hf : (hg (e, j)).toFinset = Nat.gapFiber e j :=
    Finset.coe_injective ((hg (e, j)).coe_toFinset.trans (hset (e, j)))
  rw [hf, Nat.gapFiber_def]
  by_cases he : e = 0
  · simp [he]
  · have hne : (j, j + e) ≠ (j + e, j) := by
      intro hpair
      have hfst : j = j + e := congrArg Prod.fst hpair
      omega
    simp [he, hne]

/-- **Regrouping along the finite fibres of a map.** If every fibre of `g : ι → κ` is finite and
the factors `F (g c)` have product `a`, then so do the powers `F r ^ Nat.card (g ⁻¹' {r})`. -/
@[to_additive /-- **Regrouping along the finite fibres of a map.** If every fibre of `g : ι → κ`
is finite and the terms `F (g c)` sum to `a`, then so do the multiples
`Nat.card (g ⁻¹' {r}) • F r`. -/]
theorem HasProd.pow_natCard_fiber {α ι κ : Type*} [CommMonoid α] [TopologicalSpace α]
    {g : ι → κ} (hg : ∀ r, (g ⁻¹' {r}).Finite) {F : κ → α} {a : α}
    (ha : HasProd (fun c ↦ F (g c)) a) : HasProd (fun r ↦ F r ^ Nat.card (g ⁻¹' {r})) a := by
  classical
  refine (ha.prod_fiberwise_of_finite g hg).congr_fun fun r ↦ ?_
  rw [Nat.card_eq_card_finite_toFinset (hg r), ← prod_const]
  exact prod_congr rfl fun c hc ↦ congrArg F (((hg r).mem_toFinset.mp hc).symm)
