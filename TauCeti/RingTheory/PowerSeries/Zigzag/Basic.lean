/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.End.SquareZero
import TauCeti.RingTheory.PowerSeries.XPowRecursion

/-!
# Weighted zigzags over power series

A *weighted zigzag* is a path with nodes and edges indexed by `ℤ`, where the edge `k` joins the
nodes `k - 1` and `k`, together with an integer `d k` for every edge, read as the increment
`w k - w (k - 1)` of a weight `w` along the path. It gives an `R⟦X⟧`-linear map from families on the
edges to families on the nodes,

`(zigzagMap d a) k = X ^ max(-d k, 0) * a k + X ^ max(d (k + 1), 0) * a (k + 1)`:

each edge goes to its two ends, with the smallest powers of `X` whose exponents differ by `d k`.
The families are arbitrary, so this is a map of direct products. Modulo its range, neighbouring
nodes are related by `X ^ max(-d k, 0) [k] = -X ^ max(d k, 0) [k - 1]`, so of two neighbours the one
of larger weight is a multiple of the other.

If the weight does not decrease from some node on, and increases infinitely often, the zigzag map is
injective (`PowerSeries.zigzagMap_injective`): from that node on, the homogeneous equations are a
recursion running to the right with only the zero solution, and before it each equation shows
that a coordinate times a power of `X` vanishes.

Suppose the weight is **unimodal**, and `j` is a node of minimal weight
(`PowerSeries.IsZigzagMinimum d j`): the weight does not increase up to `j` (`d k ≤ 0` for `k ≤ j`),
does not decrease afterwards (`0 ≤ d k` for `j < k`), and it is unbounded in both directions. The
node `j` need not be the only one of minimal weight: the others are joined to it by edges of
increment `0`, and have the same class as `j` in the cokernel up to sign. Then even the equations
off the node `j` have only the zero solution
(`PowerSeries.eq_zero_of_forall_ne_zigzagMap_apply_eq_zero`), and the cokernel is free of rank one
on the class of the node `j`. Off the node `j` the equations are
recursions running away from `j`, with infinitely many nonzero exponents, and are solved by
`X`-adically convergent series (`PowerSeries.existsUnique_forall_add_X_pow_mul_eq`).

**Isolated peaks.** The weight can also have several local minima, separated by nodes of larger
weight, and then the cokernel has torsion. Suppose that `j` is a node of minimal weight and that,
running away from `j`, every step down is preceded by a step up which is at least as large. Suppose
also that in both directions there are infinitely many nodes such that the next two nodes, running
away from `j`, both have strictly larger weight (`PowerSeries.IsZigzagBasin d j`). Every step down
leaves a **peak**, a node of larger weight than its two neighbours, and of these two the one nearer
to `j` has the smaller weight or the same. If `[p]` is a peak with neighbours `[i]`, nearer to `j`,
and `[o]`, of weights `w i ≤ w o`, then `[p]` is a multiple of each of them: it is
`-X ^ (w p - w i) [i]` and also `-X ^ (w p - w o) [o]`. So `[o] - X ^ (w o - w i) [i]` is killed by
`X ^ (w p - w o)`, whose exponent is the size of the step down. Changing each `[p]` by a multiple of
`[i]` turns the zigzag into the one where the peak is lowered to the weight of `i`, with the edge
from `p` to `o` multiplied by `X ^ (w p - w o)`. By the growth condition the lowered weight is
unbounded in both directions, so it is unimodal. Its zigzag map is injective, so the cokernel is
`R⟦X⟧ × ∏ k, R⟦X⟧ ⧸ (X ^ e k)`, where `e k` is the size of the step down along the edge `k`, and `0`
if there is none (`PowerSeries.zigzagTorsionExponent`).

For a map which splits as a product of such zigzags indexed by a type `I`, the cokernel is the
product of these modules (`PowerSeries.zigzagQuotientRangeEquiv`). If `I` is finite and all the
exponents vanish, for example if all the zigzags are unimodal, it is free on the classes of the
chosen minima.

Two examples are used in this library. The completed lattice complex of the one-vertex plumbing with
framing `-1` is a single unimodal zigzag. For `m ≥ 1`, the completed `(-m)`-surgery mapping cone of
the Borromean knot of genus `g` is a product of zigzags with isolated peaks, indexed by a finite
type.

## Main definitions

* `PowerSeries.zigzagMap d`: the map of a weighted zigzag with increments `d`.
* `PowerSeries.IsZigzagMinimum d j`: the weight with increments `d` does not increase up to the
  node `j`, does not decrease afterwards, and is unbounded in both directions. So `j` is a node of
  minimal weight, not necessarily the only one.
* `PowerSeries.IsZigzagBasin d j`: the node `j` has minimal weight, running away from `j` every
  step down is preceded by a step up which is at least as large, and in both directions there are
  infinitely many nodes such that the next two nodes, running away from `j`, both have strictly
  larger weight.
* `PowerSeries.zigzagTorsionExponent d j k`: the size of the step down along the edge `k`, running
  away from `j`.
* `PowerSeries.zigzagQuotientRangeEquiv`: the cokernel of a product of zigzags with isolated peaks
  is the product of one copy of `R⟦X⟧` for each path and of the modules `R⟦X⟧ ⧸ (X ^ e k)` for all
  edges of all paths.

## Main results

* `PowerSeries.zigzagMap_injective`: the map of a zigzag whose weight eventually does not decrease,
  and increases infinitely often, is injective.
* `PowerSeries.eq_zero_of_forall_ne_zigzagMap_apply_eq_zero` and
  `PowerSeries.exists_forall_ne_zigzagMap_apply_eq`: off a node of minimal weight, the equations
  of a unimodal zigzag have exactly one solution.
* `PowerSeries.injective_of_zigzag`: the map of a product of zigzags whose weights eventually do
  not decrease, and increase infinitely often, is injective.
* `PowerSeries.IsZigzagMinimum.zigzagTorsionExponent_eq_zero`: a unimodal zigzag has no torsion.
* `PowerSeries.zigzagQuotientRangeEquiv_symm_mk_zero` and
  `PowerSeries.zigzagQuotientRangeEquiv_symm_single_zero`: the inverse equivalence sends the
  coordinate vector of the path `i` to the class of the chosen node of minimal weight of the path.
* `PowerSeries.zigzagQuotientRangeEquiv_symm_zero_single_of_lt` and
  `PowerSeries.zigzagQuotientRangeEquiv_symm_zero_single_of_gt`: it sends the generator of
  `R⟦X⟧ ⧸ (X ^ e k)` to the class `[o] - X ^ (w o - w i) [i]` of the peak which the edge `k` leaves.
-/

public section

open Filter

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- The map of the weighted zigzag with increments `d : ℤ → ℤ`: the edge `k` goes to
`X ^ max(-d k, 0)` times the node `k` plus `X ^ max(d k, 0)` times the node `k - 1`. So the
component at the node `k` is `X ^ max(-d k, 0) * a k + X ^ max(d (k + 1), 0) * a (k + 1)`. -/
noncomputable def zigzagMap (d : ℤ → ℤ) : (ℤ → R⟦X⟧) →ₗ[R⟦X⟧] ℤ → R⟦X⟧ :=
  LinearMap.pi fun k => (X : R⟦X⟧) ^ (-d k).toNat • LinearMap.proj k +
    (X : R⟦X⟧) ^ (d (k + 1)).toNat • LinearMap.proj (k + 1)

@[simp]
theorem zigzagMap_apply (d : ℤ → ℤ) (a : ℤ → R⟦X⟧) (k : ℤ) :
    zigzagMap d a k = X ^ (-d k).toNat * a k + X ^ (d (k + 1)).toNat * a (k + 1) := by
  simp [zigzagMap]

/-- The zigzag map sends a family supported on the edge `k` to one supported on its two ends. -/
theorem zigzagMap_single (d : ℤ → ℤ) (k : ℤ) (c : R⟦X⟧) :
    zigzagMap d (Pi.single k c) =
      Pi.single k (X ^ (-d k).toNat * c) + Pi.single (k - 1) (X ^ (d k).toNat * c) := by
  funext l
  simp only [zigzagMap_apply, Pi.add_apply, Pi.single_apply, eq_sub_iff_add_eq]
  congr 1
  · rcases eq_or_ne l k with rfl | hl <;> simp [*]
  · rcases eq_or_ne (l + 1) k with rfl | hl <;> simp [*]

/-- If `d k` is positive for arbitrarily large `k`, then the natural numbers `(d (N + k + 1)).toNat`
are nonzero infinitely often. For the increments `d` of a zigzag, these are the exponents of the
recursion running to the right from the node `N`. -/
theorem _root_.Filter.Frequently.toNat_add_ne_zero {d : ℤ → ℤ}
    (hpos : ∃ᶠ k in atTop, 0 < d k) (N : ℤ) :
    ∃ᶠ k : ℕ in atTop, (d (N + k + 1)).toNat ≠ 0 := by
  refine frequently_atTop.2 fun M => ?_
  obtain ⟨k, hk, hdk⟩ := frequently_atTop.1 hpos (N + 1 + M)
  refine ⟨(k - N - 1).toNat, by omega, ?_⟩
  rw [show N + ((k - N - 1).toNat : ℤ) + 1 = k by omega]
  omega

/-- If the weight does not decrease along the edge `N + k`, the component of the zigzag map at the
node `N + k` is the left hand side of a recursion running to the right from `N`. -/
private theorem zigzagMap_apply_add {d : ℤ → ℤ} {N : ℤ} (a : ℤ → R⟦X⟧) (k : ℕ)
    (hd : 0 ≤ d (N + k)) :
    zigzagMap d a (N + k) = a (N + k) + X ^ (d (N + k + 1)).toNat * a (N + (k + 1 : ℕ)) := by
  rw [zigzagMap_apply, show (-d (N + k)).toNat = 0 by omega, pow_zero, one_mul]
  push_cast
  rw [add_assoc N]

/-- If the weight does not decrease from the edge `N` on and increases infinitely often, the
homogeneous equations at the nodes from `N` on have only the zero solution on the edges from `N`
on. -/
private theorem apply_add_eq_zero_of_forall_zigzagMap_apply_eq_zero {d : ℤ → ℤ} {N : ℤ}
    (hN : ∀ k, N ≤ k → 0 ≤ d k) (hpos : ∃ᶠ k in atTop, 0 < d k) {a : ℤ → R⟦X⟧}
    (ha : ∀ k, N ≤ k → zigzagMap d a k = 0) (k : ℕ) : a (N + k) = 0 :=
  congrFun ((existsUnique_forall_add_X_pow_mul_eq (R := R) 0
    (hpos.toNat_add_ne_zero N)).unique (y₁ := fun k : ℕ => a (N + k)) (y₂ := 0)
      (fun k => (zigzagMap_apply_add a k (hN _ (by omega))).symm.trans (ha _ (by omega)))
      (by simp)) k

/-- **The map of a zigzag is injective** if its weight does not decrease from some node on and
increases infinitely often. From that node `N` on, the homogeneous equations are a recursion running
to the right, with only the zero solution; before `N`, each equation shows that a coordinate times
a power of `X` vanishes. -/
theorem zigzagMap_injective {d : ℤ → ℤ} (h0 : ∀ᶠ k in atTop, 0 ≤ d k)
    (hpos : ∃ᶠ k in atTop, 0 < d k) : Function.Injective (zigzagMap (R := R) d) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h0
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  have hr := apply_add_eq_zero_of_forall_zigzagMap_apply_eq_zero hN hpos fun k _ => congrFun ha k
  have hl (n : ℕ) : a (N - n) = 0 := by
    induction n with
    | zero => simpa using hr 0
    | succ n ih =>
      have h := congrFun ha (N - (n + 1 : ℕ))
      rw [zigzagMap_apply, show N - ((n + 1 : ℕ) : ℤ) + 1 = N - n by push_cast; ring, ih, mul_zero,
        add_zero, Pi.zero_apply] at h
      exact X_pow_mul_cancel (h.trans (mul_zero _).symm)
  funext k
  rcases le_or_gt k N with hk | hk
  · simpa only [show N - ((N - k).toNat : ℤ) = k by omega, Pi.zero_apply] using hl (N - k).toNat
  · simpa only [show N + ((k - N).toNat : ℤ) = k by omega, Pi.zero_apply] using
      hr (k - N).toNat

/-- The node `j` is a **minimum of the weight of the zigzag** with increments `d`, and the weight
is unimodal: it does not increase up to `j`, does not decrease after `j`, and is unbounded in both
directions. The minimum may be attained at other nodes too, joined to `j` by edges of
increment `0`. -/
structure IsZigzagMinimum (d : ℤ → ℤ) (j : ℤ) : Prop where
  /-- The weight does not increase up to the node `j`. -/
  nonpos : ∀ k ≤ j, d k ≤ 0
  /-- The weight does not decrease after the node `j`. -/
  nonneg : ∀ k, j < k → 0 ≤ d k
  /-- The weight increases infinitely often after `j`. -/
  frequently_pos : ∃ᶠ k in atTop, 0 < d k
  /-- The weight decreases infinitely often before `j`. -/
  frequently_neg : ∃ᶠ k in atBot, d k < 0

namespace IsZigzagMinimum

variable {d : ℤ → ℤ} {j : ℤ} (h : IsZigzagMinimum d j)

include h

/-- The exponents of the recursion to the left of the minimum `j` are nonzero infinitely often. -/
private theorem frequently_left : ∃ᶠ k : ℕ in atTop, (-d (j - k - 1)).toNat ≠ 0 := by
  refine frequently_atTop.2 fun N => ?_
  obtain ⟨k, hk, hdk⟩ := frequently_atBot.1 h.frequently_neg (j - 1 - N)
  refine ⟨(j - 1 - k).toNat, by omega, ?_⟩
  rw [show j - ((j - 1 - k).toNat : ℤ) - 1 = k by omega]
  omega

/-- To the left of the minimum `j`, the component of the zigzag map at a node is the left hand side
of a recursion running to the left. -/
private theorem zigzagMap_apply_left (a : ℤ → R⟦X⟧) (k : ℕ) :
    zigzagMap d a (j - k - 1) =
      a (j - k) + X ^ (-d (j - k - 1)).toNat * a (j - (k + 1 : ℕ)) := by
  have := h.nonpos (j - k) (by omega)
  rw [zigzagMap_apply, sub_add_cancel, show (d (j - k)).toNat = 0 by omega, pow_zero, one_mul,
    add_comm]
  push_cast
  rw [sub_sub]

end IsZigzagMinimum

/-- **Off a node `j` of minimal weight, the homogeneous equations of a unimodal zigzag have only the
zero solution.** In particular the zigzag map is injective. -/
theorem eq_zero_of_forall_ne_zigzagMap_apply_eq_zero {d : ℤ → ℤ} {j : ℤ} (h : IsZigzagMinimum d j)
    {a : ℤ → R⟦X⟧} (ha : ∀ k ≠ j, zigzagMap d a k = 0) : a = 0 := by
  have hr := apply_add_eq_zero_of_forall_zigzagMap_apply_eq_zero (N := j + 1)
    (fun k hk => h.nonneg k (by omega)) h.frequently_pos fun k hk => ha k (by omega)
  have hl := (existsUnique_forall_add_X_pow_mul_eq (R := R) 0 h.frequently_left).unique
    (y₁ := fun k : ℕ => a (j - k)) (y₂ := 0)
    (fun k => (h.zigzagMap_apply_left a k).symm.trans (ha _ (by omega))) (by simp)
  funext k
  rcases le_or_gt k j with hk | hk
  · simpa only [show j - ((j - k).toNat : ℤ) = k by omega, Pi.zero_apply] using
      congrFun hl (j - k).toNat
  · simpa only [show j + 1 + ((k - j - 1).toNat : ℤ) = k by omega, Pi.zero_apply] using
      hr (k - j - 1).toNat

/-- **Off a node `j` of minimal weight, the equations of a unimodal zigzag are solvable** for every
right hand side. -/
theorem exists_forall_ne_zigzagMap_apply_eq {d : ℤ → ℤ} {j : ℤ} (h : IsZigzagMinimum d j)
    (b : ℤ → R⟦X⟧) : ∃ a : ℤ → R⟦X⟧, ∀ k ≠ j, zigzagMap d a k = b k := by
  obtain ⟨r, hr, -⟩ := existsUnique_forall_add_X_pow_mul_eq (fun k : ℕ => b (j + 1 + k))
    (h.frequently_pos.toNat_add_ne_zero (j + 1))
  obtain ⟨l, hl, -⟩ := existsUnique_forall_add_X_pow_mul_eq (fun k : ℕ => b (j - k - 1))
    h.frequently_left
  let a : ℤ → R⟦X⟧ := fun k => if j < k then r (k - j - 1).toNat else l (j - k).toNat
  have har (k : ℕ) : a (j + 1 + k) = r k := by
    simp only [a, show j < j + 1 + (k : ℤ) by omega, ite_true,
      show (j + 1 + (k : ℤ) - j - 1).toNat = k by omega]
  have hal (k : ℕ) : a (j - k) = l k := by
    simp only [a, show ¬ j < j - (k : ℤ) by omega, ite_false,
      show (j - (j - (k : ℤ))).toNat = k by omega]
  refine ⟨a, fun k hk => ?_⟩
  rcases lt_or_gt_of_ne hk with hk | hk
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = j - m - 1 := ⟨(j - k - 1).toNat, by omega⟩
    rw [h.zigzagMap_apply_left, hal, hal, hl]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = j + 1 + m := ⟨(k - j - 1).toNat, by omega⟩
    rw [zigzagMap_apply_add a m (h.nonneg _ (by omega)), har, har, hr]

/-! ### Isolated peaks -/

/-- The node `j` is the bottom of a **basin with isolated peaks**: it is a node of minimal weight of
the zigzag with increments `d`, and running away from `j`, every step down is preceded by a step up
which is at least as large. Moreover, in both directions there are infinitely many nodes such that
the next two nodes, running away from `j`, both have strictly larger weight. A unimodal weight is
the case without steps down (`PowerSeries.IsZigzagMinimum.isZigzagBasin`). -/
structure IsZigzagBasin (d : ℤ → ℤ) (j : ℤ) : Prop where
  /-- The weight of `j` is at most that of the node before it. -/
  nonpos_self : d j ≤ 0
  /-- The weight of `j` is at most that of the node after it. -/
  nonneg_add_one : 0 ≤ d (j + 1)
  /-- To the left of `j`, a peak is at least as high over its right neighbour as over its left
  neighbour. -/
  add_nonpos : ∀ k < j, 0 < d k → d k + d (k + 1) ≤ 0
  /-- To the right of `j`, a peak is at least as high over its left neighbour as over its right
  neighbour. -/
  add_nonneg : ∀ k, j + 1 < k → d k < 0 → 0 ≤ d (k - 1) + d k
  /-- Infinitely often after `j`, the next two nodes have strictly larger weight. -/
  frequently_pos : ∃ᶠ k in atTop, 0 < d k ∧ 0 < d k + d (k + 1)
  /-- Infinitely often before `j`, the previous two nodes have strictly larger weight. -/
  frequently_neg : ∃ᶠ k in atBot, d k < 0 ∧ d (k - 1) + d k < 0

/-- A unimodal weight has no peaks, so its minimum is the bottom of a basin. -/
theorem IsZigzagMinimum.isZigzagBasin {d : ℤ → ℤ} {j : ℤ} (h : IsZigzagMinimum d j) :
    IsZigzagBasin d j where
  nonpos_self := h.nonpos j le_rfl
  nonneg_add_one := h.nonneg _ (by omega)
  add_nonpos k hk hd := by have := h.nonpos k hk.le; omega
  add_nonneg k hk hd := by have := h.nonneg k (by omega); omega
  frequently_pos := (h.frequently_pos.and_eventually (eventually_gt_atTop j)).mono
    fun k hk => ⟨hk.1, by have := h.nonneg (k + 1) (by omega); omega⟩
  frequently_neg := (h.frequently_neg.and_eventually (eventually_le_atBot j)).mono
    fun k hk => ⟨hk.1, by have := h.nonpos (k - 1) (by omega); omega⟩

/-- The exponent of the torsion which the edge `k` contributes to the cokernel of a zigzag with a
minimum at the node `j`: the amount by which the weight steps down along the edge `k`, running away
from `j`, and `0` if it does not. -/
def zigzagTorsionExponent (d : ℤ → ℤ) (j k : ℤ) : ℕ :=
  if k ≤ j then (d k).toNat else (-d k).toNat

theorem zigzagTorsionExponent_of_le (d : ℤ → ℤ) {j k : ℤ} (hk : k ≤ j) :
    zigzagTorsionExponent d j k = (d k).toNat :=
  ite_eq_left hk

theorem zigzagTorsionExponent_of_lt (d : ℤ → ℤ) {j k : ℤ} (hk : j < k) :
    zigzagTorsionExponent d j k = (-d k).toNat :=
  ite_eq_right hk.not_ge

/-- The torsion exponents of a unimodal zigzag vanish, so its cokernel is free. -/
theorem IsZigzagMinimum.zigzagTorsionExponent_eq_zero {d : ℤ → ℤ} {j : ℤ}
    (h : IsZigzagMinimum d j) (k : ℤ) : zigzagTorsionExponent d j k = 0 := by
  rcases le_or_gt k j with hk | hk
  · rw [zigzagTorsionExponent_of_le d hk, Int.toNat_eq_zero]
    exact h.nonpos k hk
  · rw [zigzagTorsionExponent_of_lt d hk, Int.toNat_eq_zero, neg_nonpos]
    exact h.nonneg k hk

/-- The map `b ↦ u * b (· - 1) + v * b (· + 1)`, which sends a family to the family of combinations
of the two neighbours of each coordinate. -/
private noncomputable def shearDisplacement (u v : ℤ → R⟦X⟧) :
    (ℤ → R⟦X⟧) →ₗ[R⟦X⟧] ℤ → R⟦X⟧ :=
  LinearMap.pi fun l => u l • LinearMap.proj (l - 1) + v l • LinearMap.proj (l + 1)

private theorem shearDisplacement_apply (u v : ℤ → R⟦X⟧) (b : ℤ → R⟦X⟧) (l : ℤ) :
    shearDisplacement u v b l = u l * b (l - 1) + v l * b (l + 1) := by
  simp [shearDisplacement]

/-- The automorphism `b ↦ b + u * b (· - 1) + v * b (· + 1)`, which adds to each coordinate
multiples of its two neighbours, if the coordinates which are changed are not among those which are
added. -/
private noncomputable def shearEquiv (u v : ℤ → R⟦X⟧) (huu : ∀ l, u l * u (l - 1) = 0)
    (huv : ∀ l, u l * v (l - 1) = 0) (hvu : ∀ l, v l * u (l + 1) = 0)
    (hvv : ∀ l, v l * v (l + 1) = 0) : (ℤ → R⟦X⟧) ≃ₗ[R⟦X⟧] ℤ → R⟦X⟧ :=
  (shearDisplacement u v).idAddEquiv <| LinearMap.ext fun b => funext fun l => by
    simp only [LinearMap.comp_apply, shearDisplacement_apply, sub_add_cancel, add_sub_cancel_right,
      LinearMap.zero_apply, Pi.zero_apply]
    linear_combination b (l - 1 - 1) * huu l + b l * huv l + b l * hvu l + b (l + 1 + 1) * hvv l

section shearEquiv

variable {u v : ℤ → R⟦X⟧} (huu : ∀ l, u l * u (l - 1) = 0) (huv : ∀ l, u l * v (l - 1) = 0)
  (hvu : ∀ l, v l * u (l + 1) = 0) (hvv : ∀ l, v l * v (l + 1) = 0)

private theorem shearEquiv_apply (b : ℤ → R⟦X⟧) (l : ℤ) :
    shearEquiv u v huu huv hvu hvv b l = b l + (u l * b (l - 1) + v l * b (l + 1)) := by
  rw [shearEquiv, LinearMap.idAddEquiv_apply, Pi.add_apply, shearDisplacement_apply]

private theorem shearEquiv_symm_apply (b : ℤ → R⟦X⟧) (l : ℤ) :
    (shearEquiv u v huu huv hvu hvv).symm b l = b l - (u l * b (l - 1) + v l * b (l + 1)) := by
  rw [shearEquiv, LinearMap.idAddEquiv_symm_apply, Pi.sub_apply, shearDisplacement_apply]

private theorem shearEquiv_single (k : ℤ) (c : R⟦X⟧) :
    shearEquiv u v huu huv hvu hvv (Pi.single k c) =
      Pi.single k c + Pi.single (k + 1) (u (k + 1) * c) + Pi.single (k - 1) (v (k - 1) * c) := by
  funext l
  simp only [shearEquiv_apply, Pi.add_apply, Pi.single_apply, sub_eq_iff_eq_add,
    eq_sub_iff_add_eq, ← add_assoc]
  congr 1
  · congr 1
    rcases eq_or_ne l (k + 1) with rfl | hl <;> simp [*]
  · rcases eq_or_ne (l + 1) k with rfl | hl <;> simp [*]

end shearEquiv

/-- The increments of the unimodal weight obtained by lowering each peak to the weight of its
neighbour nearer to `j`. -/
private def loweredIncrement (d : ℤ → ℤ) (j k : ℤ) : ℤ :=
  if k ≤ j then if 0 < d k then d k + d (k + 1) else if 0 < d (k - 1) then 0 else d k
  else if d k < 0 then d (k - 1) + d k else if d (k + 1) < 0 then 0 else d k

/-- The multiple of the peak `l - 1` to the left of `j` which is added to the node `l`. -/
private noncomputable def leftShear (R : Type*) [CommRing R] (d : ℤ → ℤ) (j l : ℤ) : R⟦X⟧ :=
  if l ≤ j ∧ 0 < d (l - 1) then X ^ (-d l).toNat - 1 else 0

/-- The multiple of the peak `l + 1` to the right of `j` which is added to the node `l`. -/
private noncomputable def rightShear (R : Type*) [CommRing R] (d : ℤ → ℤ) (j l : ℤ) : R⟦X⟧ :=
  if j ≤ l ∧ d (l + 2) < 0 then X ^ (d (l + 1)).toNat - 1 else 0

/-- The increments of the zigzag reflected at the node `j`: the node `l` goes to `2 * j - l`, so the
edge `k` goes to `2 * j + 1 - k` and is run through in the opposite direction. -/
private def reflect (d : ℤ → ℤ) (j k : ℤ) : ℤ :=
  -d (2 * j + 1 - k)

private theorem reflect_apply (d : ℤ → ℤ) (j k : ℤ) : reflect d j k = -d (2 * j + 1 - k) := by
  rw [reflect]

private theorem loweredIncrement_reflect (d : ℤ → ℤ) (j k : ℤ) :
    loweredIncrement (reflect d j) j k = -loweredIncrement d j (2 * j + 1 - k) := by
  simp only [loweredIncrement, reflect_apply, show 2 * j + 1 - (k + 1) = 2 * j + 1 - k - 1 by ring,
    show 2 * j + 1 - (k - 1) = 2 * j + 1 - k + 1 by ring]
  split_ifs <;> omega

private theorem zigzagTorsionExponent_reflect (d : ℤ → ℤ) (j k : ℤ) :
    zigzagTorsionExponent (reflect d j) j k = zigzagTorsionExponent d j (2 * j + 1 - k) := by
  simp only [zigzagTorsionExponent, reflect_apply]
  split_ifs <;> omega

private theorem leftShear_reflect (d : ℤ → ℤ) (j l : ℤ) :
    leftShear R (reflect d j) j l = rightShear R d j (2 * j - l) := by
  simp only [leftShear, rightShear, reflect_apply, neg_neg, neg_pos,
    show 2 * j + 1 - (l - 1) = 2 * j - l + 2 by ring, show 2 * j + 1 - l = 2 * j - l + 1 by ring,
    show j ≤ 2 * j - l ↔ l ≤ j by omega]

namespace IsZigzagBasin

variable {d : ℤ → ℤ} {j : ℤ} (h : IsZigzagBasin d j)

include h

/-- The reflection of a basin at its bottom is a basin, so statements about the edges to the right
of `j` follow from those about the edges to the left. -/
private theorem reflect : IsZigzagBasin (reflect d j) j where
  nonpos_self := by
    have := h.nonneg_add_one
    rw [reflect_apply, show 2 * j + 1 - j = j + 1 by ring]
    omega
  nonneg_add_one := by
    have := h.nonpos_self
    rw [reflect_apply, show 2 * j + 1 - (j + 1) = j by ring]
    omega
  add_nonpos k hk hd := by
    have := h.add_nonneg (2 * j + 1 - k) (by omega)
    rw [reflect_apply] at hd
    rw [reflect_apply, reflect_apply, show 2 * j + 1 - (k + 1) = 2 * j + 1 - k - 1 by ring]
    omega
  add_nonneg k hk hd := by
    have := h.add_nonpos (2 * j + 1 - k) (by omega)
    rw [reflect_apply] at hd
    rw [reflect_apply, reflect_apply, show 2 * j + 1 - (k - 1) = 2 * j + 1 - k + 1 by ring]
    omega
  frequently_pos := by
    refine frequently_atTop.2 fun N => ?_
    obtain ⟨k, hk, hd, hd'⟩ := frequently_atBot.1 h.frequently_neg (2 * j + 1 - N)
    refine ⟨2 * j + 1 - k, by omega, ?_⟩
    rw [reflect_apply, reflect_apply, sub_sub_cancel,
      show 2 * j + 1 - (2 * j + 1 - k + 1) = k - 1 by ring]
    omega
  frequently_neg := by
    refine frequently_atBot.2 fun N => ?_
    obtain ⟨k, hk, hd, hd'⟩ := frequently_atTop.1 h.frequently_pos (2 * j + 1 - N)
    refine ⟨2 * j + 1 - k, by omega, ?_⟩
    rw [reflect_apply, reflect_apply, sub_sub_cancel,
      show 2 * j + 1 - (2 * j + 1 - k - 1) = k + 1 by ring]
    omega

private theorem loweredIncrement_nonpos {k : ℤ} (hk : k ≤ j) : loweredIncrement d j k ≤ 0 := by
  have h0 := h.nonpos_self
  have h1 := h.add_nonpos k
  unfold loweredIncrement
  rcases hk.lt_or_eq with hk' | rfl <;> split_ifs <;> omega

private theorem frequently_loweredIncrement_neg : ∃ᶠ k in atBot, loweredIncrement d j k < 0 := by
  refine frequently_atBot.2 fun N => ?_
  obtain ⟨k, hk, hd, hd'⟩ := frequently_atBot.1 h.frequently_neg (min N j)
  by_cases hk' : 0 < d (k - 1)
  · refine ⟨k - 1, by omega, ?_⟩
    simp only [loweredIncrement, sub_add_cancel]
    split_ifs <;> omega
  · refine ⟨k, by omega, ?_⟩
    unfold loweredIncrement
    split_ifs <;> omega

/-- Lowering the peaks gives a unimodal weight with a minimum at `j`. -/
private theorem isZigzagMinimum_loweredIncrement :
    IsZigzagMinimum (loweredIncrement d j) j where
  nonpos _ hk := h.loweredIncrement_nonpos hk
  nonneg k hk := by
    have := h.reflect.loweredIncrement_nonpos (k := 2 * j + 1 - k) (by omega)
    rwa [loweredIncrement_reflect, sub_sub_cancel, neg_nonpos] at this
  frequently_pos := by
    refine frequently_atTop.2 fun N => ?_
    obtain ⟨k, hk, hd⟩ :=
      frequently_atBot.1 h.reflect.frequently_loweredIncrement_neg (2 * j + 1 - N)
    rw [loweredIncrement_reflect, neg_lt_zero] at hd
    exact ⟨2 * j + 1 - k, by omega, hd⟩
  frequently_neg := h.frequently_loweredIncrement_neg

private theorem leftShear_mul_leftShear (l : ℤ) :
    leftShear R d j l * leftShear R d j (l - 1) = 0 := by
  have := h.add_nonpos (l - 1 - 1)
  rw [sub_add_cancel] at this
  unfold leftShear
  split_ifs <;> first | omega | simp

omit h in
private theorem leftShear_mul_rightShear {l l' : ℤ} (hl : l' < l) :
    leftShear R d j l * rightShear R d j l' = 0 := by
  unfold leftShear rightShear
  split_ifs <;> first | omega | simp

private theorem rightShear_mul_rightShear (l : ℤ) :
    rightShear R d j l * rightShear R d j (l + 1) = 0 := by
  simpa only [leftShear_reflect, sub_sub_cancel, show 2 * j - (2 * j - l - 1) = l + 1 by ring] using
    h.reflect.leftShear_mul_leftShear (R := R) (2 * j - l)

/-- Next to a peak `l - 1` to the left of `j`, the exponent of the lowered zigzag at the node `l`
for the edge `l` and the torsion exponent of this edge both vanish. -/
private theorem loweredIncrement_add_torsionExponent_left {l : ℤ} (hl : l ≤ j)
    (hd : 0 < d (l - 1)) :
    (-loweredIncrement d j l).toNat + zigzagTorsionExponent d j l = 0 := by
  have h2 := h.add_nonpos (l - 1)
  rw [sub_add_cancel] at h2
  unfold loweredIncrement zigzagTorsionExponent
  split_ifs <;> omega

/-- The coefficient identity at a node `l` for the edge `l`, comparing the zigzag with its lowering
after the shears. -/
private theorem leftShear_coeff (l : ℤ) :
    (X : R⟦X⟧) ^ (-d l).toNat - leftShear R d j l * X ^ (d l).toNat =
      X ^ (-loweredIncrement d j l).toNat * X ^ zigzagTorsionExponent d j l -
        X ^ (loweredIncrement d j (l + 1)).toNat * X ^ zigzagTorsionExponent d j (l + 1) *
          leftShear R d j (l + 1) := by
  have h0 : l = j → d l ≤ 0 := by rintro rfl; exact h.nonpos_self
  have h0' : l = j + 1 → 0 ≤ d l := by rintro rfl; exact h.nonneg_add_one
  have h1 := h.add_nonpos l
  have h2 := h.add_nonpos (l - 1)
  have h3 := h.add_nonneg l
  have h4 := h.add_nonneg (l + 1)
  rw [sub_add_cancel] at h2
  rw [add_sub_cancel_right] at h4
  rw [← pow_add, ← pow_add]
  by_cases hl : l + 1 ≤ j ∧ 0 < d l
  · -- `l` is a peak to the left of `j`.
    have hu : leftShear R d j l = 0 := ite_eq_right (by omega)
    have hu' : leftShear R d j (l + 1) = X ^ (-d (l + 1)).toNat - 1 :=
      ite_eq_left (by rwa [add_sub_cancel_right])
    have e1 : (-loweredIncrement d j l).toNat + zigzagTorsionExponent d j l =
        (-d (l + 1)).toNat := by
      unfold loweredIncrement zigzagTorsionExponent
      split_ifs <;> omega
    have e2 : (loweredIncrement d j (l + 1)).toNat + zigzagTorsionExponent d j (l + 1) = 0 := by
      simp only [loweredIncrement, zigzagTorsionExponent, add_sub_cancel_right]
      split_ifs <;> omega
    rw [hu, hu', e1, e2, show (-d l).toNat = 0 by omega]
    ring
  have hu' : leftShear R d j (l + 1) = 0 := ite_eq_right (by rwa [add_sub_cancel_right])
  by_cases hl' : l ≤ j ∧ 0 < d (l - 1)
  · -- `l - 1` is a peak to the left of `j`.
    have hu : leftShear R d j l = X ^ (-d l).toNat - 1 := ite_eq_left hl'
    rw [hu, hu', h.loweredIncrement_add_torsionExponent_left hl'.1 hl'.2,
      show (d l).toNat = 0 by omega]
    ring
  · have hu : leftShear R d j l = 0 := ite_eq_right hl'
    have e1 : (-loweredIncrement d j l).toNat + zigzagTorsionExponent d j l = (-d l).toNat := by
      unfold loweredIncrement zigzagTorsionExponent
      split_ifs <;> omega
    rw [hu, hu', e1]
    ring

/-- The coefficient identity at a node `l` for the edge `l + 1`, comparing the zigzag with its
lowering after the shears. -/
private theorem rightShear_coeff (l : ℤ) :
    (X : R⟦X⟧) ^ (d (l + 1)).toNat - rightShear R d j l * X ^ (-d (l + 1)).toNat =
      X ^ (loweredIncrement d j (l + 1)).toNat * X ^ zigzagTorsionExponent d j (l + 1) -
        X ^ (-loweredIncrement d j l).toNat * X ^ zigzagTorsionExponent d j l *
          rightShear R d j (l - 1) := by
  simpa only [leftShear_reflect, loweredIncrement_reflect, zigzagTorsionExponent_reflect,
    reflect_apply, neg_neg, sub_sub_cancel, show 2 * j + 1 - (2 * j - l) = l + 1 by ring,
    show 2 * j + 1 - (2 * j - l + 1) = l by ring,
    show 2 * j - (2 * j - l + 1) = l - 1 by ring] using
    h.reflect.leftShear_coeff (R := R) (2 * j - l)

/-- The coefficient identity at a node `l` for the edge `l - 1`, comparing the zigzag with its
lowering after the shears. -/
private theorem leftShear_mul_X_pow (l : ℤ) :
    leftShear R d j l * X ^ (-d (l - 1)).toNat =
      X ^ (-loweredIncrement d j l).toNat * X ^ zigzagTorsionExponent d j l *
        leftShear R d j l := by
  by_cases hl : l ≤ j ∧ 0 < d (l - 1)
  · have h2 := h.add_nonpos (l - 1)
    rw [sub_add_cancel] at h2
    rw [← pow_add, h.loweredIncrement_add_torsionExponent_left hl.1 hl.2,
      show (-d (l - 1)).toNat = 0 by omega]
    ring
  · rw [show leftShear R d j l = 0 from ite_eq_right hl, zero_mul, mul_zero]

/-- The coefficient identity at a node `l` for the edge `l + 2`, comparing the zigzag with its
lowering after the shears. -/
private theorem rightShear_mul_X_pow (l : ℤ) :
    rightShear R d j l * X ^ (d (l + 2)).toNat =
      X ^ (loweredIncrement d j (l + 1)).toNat * X ^ zigzagTorsionExponent d j (l + 1) *
        rightShear R d j l := by
  simpa only [leftShear_reflect, loweredIncrement_reflect, zigzagTorsionExponent_reflect,
    reflect_apply, neg_neg, sub_sub_cancel, show 2 * j + 1 - (2 * j - l) = l + 1 by ring,
    show 2 * j + 1 - (2 * j - l - 1) = l + 2 by ring] using
    h.reflect.leftShear_mul_X_pow (R := R) (2 * j - l)

/-- The automorphism of the families on the nodes which adds to the neighbours of the peaks nearer
to `j` multiples of the peaks. -/
private noncomputable def nodeShear (R : Type*) [CommRing R] :
    (ℤ → R⟦X⟧) ≃ₗ[R⟦X⟧] ℤ → R⟦X⟧ :=
  shearEquiv (leftShear R d j) (rightShear R d j) h.leftShear_mul_leftShear
    (fun _ => leftShear_mul_rightShear (by omega))
    (fun _ => (mul_comm _ _).trans (leftShear_mul_rightShear (by omega)))
    h.rightShear_mul_rightShear

/-- The automorphism of the families on the edges which corresponds to `nodeShear`. -/
private noncomputable def edgeShear (R : Type*) [CommRing R] :
    (ℤ → R⟦X⟧) ≃ₗ[R⟦X⟧] ℤ → R⟦X⟧ :=
  shearEquiv (-leftShear R d j) (fun l => -rightShear R d j (l - 1))
    (fun l => by simpa using h.leftShear_mul_leftShear l)
    (fun _ => by simpa using leftShear_mul_rightShear (by omega))
    (fun _ => by
      simpa using (mul_comm _ _).trans (leftShear_mul_rightShear (by omega)))
    (fun l => by simpa using h.rightShear_mul_rightShear (l - 1))

/-- **Lowering the peaks**: after automorphisms of the families on the edges and on the nodes, a
zigzag with isolated peaks is the unimodal zigzag with lowered peaks after multiplication by the
powers of `X` given by the torsion exponents. -/
private theorem zigzagMap_eq_nodeShear (a : ℤ → R⟦X⟧) :
    zigzagMap d a = h.nodeShear R (zigzagMap (loweredIncrement d j)
      fun k => X ^ zigzagTorsionExponent d j k * h.edgeShear R a k) := by
  rw [← LinearEquiv.symm_apply_eq]
  funext l
  simp only [nodeShear, edgeShear, shearEquiv_symm_apply, shearEquiv_apply, zigzagMap_apply,
    Pi.neg_apply, sub_add_cancel, add_sub_cancel_right,
    show l + 1 + 1 = l + 2 by ring]
  linear_combination a l * h.leftShear_coeff (R := R) l +
    a (l + 1) * h.rightShear_coeff (R := R) l - a (l - 1) * h.leftShear_mul_X_pow (R := R) l -
      a (l + 2) * h.rightShear_mul_X_pow (R := R) l

/-- Every family on the nodes is, in exactly one way, the sum of a family supported on the minimum
`j` and of one in the image of the zigzag with lowered peaks. -/
private theorem bijective_single_coprod_zigzagMap :
    Function.Bijective ((LinearMap.single R⟦X⟧ (fun _ => R⟦X⟧) j).coprod
      (zigzagMap (loweredIncrement d j))) := by
  have hm := h.isZigzagMinimum_loweredIncrement
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun ⟨c, φ⟩ hc => ?_
    rw [LinearMap.coprod_apply, LinearMap.single_apply] at hc
    have hφ : φ = 0 := eq_zero_of_forall_ne_zigzagMap_apply_eq_zero hm fun k hk => by
      simpa [hk] using congrFun hc k
    subst hφ
    simpa using congrFun hc j
  · intro b
    obtain ⟨φ, hφ⟩ := exists_forall_ne_zigzagMap_apply_eq hm b
    refine ⟨(b j - zigzagMap (loweredIncrement d j) φ j, φ), funext fun k => ?_⟩
    rw [LinearMap.coprod_apply, LinearMap.single_apply, Pi.add_apply]
    rcases eq_or_ne k j with rfl | hk
    · simp
    · rw [Pi.single_eq_of_ne hk, zero_add, hφ k hk]

/-- The coordinates on the families on the nodes given by `bijective_single_coprod_zigzagMap`,
after the automorphism `nodeShear`. -/
private noncomputable def nodeEquiv (R : Type*) [CommRing R] :
    (R⟦X⟧ × (ℤ → R⟦X⟧)) ≃ₗ[R⟦X⟧] ℤ → R⟦X⟧ :=
  LinearEquiv.ofBijective _ h.bijective_single_coprod_zigzagMap ≪≫ₗ h.nodeShear R

private theorem nodeEquiv_apply (x : R⟦X⟧ × (ℤ → R⟦X⟧)) :
    h.nodeEquiv R x =
      h.nodeShear R (Pi.single j x.1 + zigzagMap (loweredIncrement d j) x.2) := by
  rw [nodeEquiv, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply, LinearMap.coprod_apply,
    LinearMap.single_apply]

private theorem zigzagMap_eq_nodeEquiv (a : ℤ → R⟦X⟧) :
    zigzagMap d a =
      h.nodeEquiv R (0, fun k => X ^ zigzagTorsionExponent d j k * h.edgeShear R a k) := by
  rw [nodeEquiv_apply, h.zigzagMap_eq_nodeShear, Pi.single_zero, zero_add]

/-- In the coordinates `nodeEquiv`, the range of the zigzag map consists of the families whose
coordinate at each edge is divisible by the power of `X` given by the torsion exponent, and whose
coordinate at the minimum vanishes. -/
private theorem mem_range_zigzagMap_iff (b : ℤ → R⟦X⟧) :
    b ∈ LinearMap.range (zigzagMap (R := R) d) ↔ ((h.nodeEquiv R).symm b).1 = 0 ∧
      ∀ k, X ^ zigzagTorsionExponent d j k ∣ ((h.nodeEquiv R).symm b).2 k := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [h.zigzagMap_eq_nodeEquiv, LinearEquiv.symm_apply_apply]
    exact ⟨rfl, fun k => dvd_mul_right _ _⟩
  · rintro ⟨h1, h2⟩
    choose φ hφ using h2
    refine ⟨(h.edgeShear R).symm φ, ?_⟩
    rw [h.zigzagMap_eq_nodeEquiv, LinearEquiv.apply_symm_apply, ← LinearEquiv.eq_symm_apply]
    exact Prod.ext h1.symm (funext fun k => (hφ k).symm)

private theorem nodeShear_single (k : ℤ) (c : R⟦X⟧) :
    h.nodeShear R (Pi.single k c) =
      Pi.single k c + Pi.single (k + 1) (leftShear R d j (k + 1) * c) +
        Pi.single (k - 1) (rightShear R d j (k - 1) * c) := by
  rw [nodeShear, shearEquiv_single]

private theorem nodeEquiv_symm_single_self (c : R⟦X⟧) :
    (h.nodeEquiv R).symm (Pi.single j c) = (c, 0) := by
  rw [LinearEquiv.symm_apply_eq, nodeEquiv_apply, map_zero, add_zero, nodeShear_single,
    show leftShear R d j (j + 1) = 0 from ite_eq_right (by omega),
    show rightShear R d j (j - 1) = 0 from ite_eq_right (by omega)]
  simp

/-- To the left of `j`, the coordinate vector of an edge `k` ending at a peak corresponds, up to a
boundary, to the difference of the two neighbours of the peak, scaled to the same weight. -/
private theorem nodeEquiv_single_of_lt {k : ℤ} (hk : k < j) (hd : 0 < d k) (c : R⟦X⟧) :
    h.nodeEquiv R (0, Pi.single k c) =
      Pi.single (k - 1) c - Pi.single (k + 1) (X ^ (-(d k + d (k + 1))).toNat * c) +
        zigzagMap d (Pi.single (k + 1) (X ^ (-(d k + d (k + 1))).toNat * c)) := by
  have h1 := h.add_nonpos k hk hd
  have hinc : loweredIncrement d j k = d k + d (k + 1) := by
    rw [loweredIncrement, ite_eq_left hk.le, ite_eq_left hd]
  have hu : leftShear R d j (k + 1) = X ^ (-d (k + 1)).toNat - 1 :=
    ite_eq_left (by rw [add_sub_cancel_right]; omega)
  have hu' : leftShear R d j k = 0 := ite_eq_right fun hk' => by
    have := h.add_nonpos (k - 1) (by omega) hk'.2
    rw [sub_add_cancel] at this
    omega
  have hv (l : ℤ) (hl : l < j) : rightShear R d j l = 0 := ite_eq_right (by omega)
  rw [nodeEquiv_apply, Pi.single_zero, zero_add, zigzagMap_single, zigzagMap_single, hinc, map_add,
    nodeShear_single, nodeShear_single, sub_add_cancel, hu, hu', hv _ (by omega), hv _ (by omega),
    show (d k + d (k + 1)).toNat = 0 by omega, show (d (k + 1)).toNat = 0 by omega,
    add_sub_cancel_right, sub_mul, Pi.single_sub]
  simp only [pow_zero, one_mul, zero_mul, Pi.single_zero]
  abel

/-- To the right of `j`, the coordinate vector of an edge `k` starting at a peak corresponds, up to
a boundary, to the difference of the two neighbours of the peak, scaled to the same weight. -/
private theorem nodeEquiv_single_of_gt {k : ℤ} (hk : j + 1 < k) (hd : d k < 0) (c : R⟦X⟧) :
    h.nodeEquiv R (0, Pi.single k c) =
      Pi.single k c - Pi.single (k - 2) (X ^ (d (k - 1) + d k).toNat * c) +
        zigzagMap d (Pi.single (k - 1) (X ^ (d (k - 1) + d k).toNat * c)) := by
  have h1 := h.add_nonneg k hk hd
  have hinc : loweredIncrement d j k = d (k - 1) + d k := by
    rw [loweredIncrement, ite_eq_right (by omega), ite_eq_left hd]
  have hv : rightShear R d j (k - 2) = X ^ (d (k - 1)).toNat - 1 := by
    rw [rightShear, sub_add_cancel, show k - 2 + 1 = k - 1 by ring, ite_eq_left (by omega)]
  have hv' : rightShear R d j (k - 1) = 0 := ite_eq_right fun hk' => by
    rw [show k - 1 + 2 = k + 1 by ring] at hk'
    have := h.add_nonneg (k + 1) (by omega) hk'.2
    rw [add_sub_cancel_right] at this
    omega
  have hu (l : ℤ) (hl : j < l) : leftShear R d j l = 0 := ite_eq_right (by omega)
  rw [nodeEquiv_apply, Pi.single_zero, zero_add, zigzagMap_single, zigzagMap_single, hinc, map_add,
    nodeShear_single, nodeShear_single, sub_add_cancel, show k - 1 - 1 = k - 2 by ring, hv, hv',
    hu _ (by omega), hu _ (by omega), show (-(d (k - 1) + d k)).toNat = 0 by omega,
    show (-d (k - 1)).toNat = 0 by omega, sub_mul, Pi.single_sub]
  simp only [pow_zero, one_mul, zero_mul, Pi.single_zero]
  abel

end IsZigzagBasin

section Family

variable {I E N : Type*} {T : (E → R⟦X⟧) →ₗ[R⟦X⟧] N → R⟦X⟧} {d : I → ℤ → ℤ} {j : I → ℤ}
  (edge : I × ℤ ≃ E) (node : I × ℤ ≃ N)

/-- **A product of zigzags is injective** if the weight of each of them does not decrease from
some node on and increases infinitely often. Here `T` is a linear map which, after the edges and the
nodes are labelled by `I × ℤ`, is the zigzag map with increments `d i` on the path `i`. -/
theorem injective_of_zigzag (h0 : ∀ i, ∀ᶠ k in atTop, 0 ≤ d i k)
    (hpos : ∀ i, ∃ᶠ k in atTop, 0 < d i k)
    (hT : ∀ a i k, T a (node (i, k)) = zigzagMap (d i) (fun l => a (edge (i, l))) k) :
    Function.Injective T := by
  refine (injective_iff_map_eq_zero T).2 fun a ha => funext fun x => ?_
  obtain ⟨⟨i, k⟩, rfl⟩ := edge.surjective x
  have h := zigzagMap_injective (R := R) (h0 i) (hpos i) (a₁ := fun l => a (edge (i, l)))
    (a₂ := 0) (funext fun l => by rw [← hT, ha, map_zero, Pi.zero_apply, Pi.zero_apply])
  exact congrFun h k

/-- A family on the nodes is in the range of a product of zigzags if and only if its restriction to
every path is in the range of the zigzag map of the path. -/
private theorem mem_range_iff_of_zigzag
    (hT : ∀ a i k, T a (node (i, k)) = zigzagMap (d i) (fun l => a (edge (i, l))) k)
    (b : N → R⟦X⟧) :
    b ∈ LinearMap.range T ↔
      ∀ i, (fun k => b (node (i, k))) ∈ LinearMap.range (zigzagMap (R := R) (d i)) := by
  constructor
  · rintro ⟨a, rfl⟩ i
    exact ⟨_, funext fun k => (hT a i k).symm⟩
  · intro hb
    choose a ha using hb
    refine ⟨fun x => a (edge.symm x).1 (edge.symm x).2, funext fun x => ?_⟩
    obtain ⟨⟨i, k⟩, rfl⟩ := node.surjective x
    simpa [hT] using congrFun (ha i) k

/-- The coordinates in the cokernel of a product of zigzags with isolated peaks: the coefficients of
the chosen minima, and the coefficients of the edges modulo the powers of `X` with exponents `e`. -/
private noncomputable def zigzagReading (h : ∀ i, IsZigzagBasin (d i) (j i)) (e : E → ℕ) :
    (N → R⟦X⟧) →ₗ[R⟦X⟧]
      (I → R⟦X⟧) × ((x : E) → R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ e x}) :=
  let c (i : I) : (N → R⟦X⟧) →ₗ[R⟦X⟧] R⟦X⟧ × (ℤ → R⟦X⟧) :=
    ((h i).nodeEquiv R).symm.toLinearMap ∘ₗ LinearMap.funLeft R⟦X⟧ R⟦X⟧ fun k => node (i, k)
  (LinearMap.pi fun i => LinearMap.fst _ _ _ ∘ₗ c i).prod
    (LinearMap.pi fun x => Submodule.mkQ _ ∘ₗ LinearMap.proj (edge.symm x).2 ∘ₗ
      LinearMap.snd _ _ _ ∘ₗ c (edge.symm x).1)

private theorem zigzagReading_fst (h : ∀ i, IsZigzagBasin (d i) (j i)) (e : E → ℕ)
    (b : N → R⟦X⟧) (i : I) :
    (zigzagReading edge node h e b).1 i =
      (((h i).nodeEquiv R).symm fun k => b (node (i, k))).1 := by
  rfl

private theorem zigzagReading_snd (h : ∀ i, IsZigzagBasin (d i) (j i)) (e : E → ℕ)
    (b : N → R⟦X⟧) (x : E) :
    (zigzagReading edge node h e b).2 x = Submodule.Quotient.mk
      ((((h (edge.symm x).1).nodeEquiv R).symm fun k => b (node ((edge.symm x).1, k))).2
        (edge.symm x).2) := by
  rfl

private theorem ker_zigzagReading (h : ∀ i, IsZigzagBasin (d i) (j i))
    {e : E → ℕ} (he : ∀ i k, e (edge (i, k)) = zigzagTorsionExponent (d i) (j i) k)
    (hT : ∀ a i k, T a (node (i, k)) = zigzagMap (d i) (fun l => a (edge (i, l))) k) :
    LinearMap.ker (zigzagReading (R := R) edge node h e) = LinearMap.range T := by
  ext b
  have h2 : (zigzagReading edge node h e b).2 = 0 ↔ ∀ i k, X ^ zigzagTorsionExponent (d i) (j i) k ∣
      (((h i).nodeEquiv R).symm fun k => b (node (i, k))).2 k := by
    rw [funext_iff, ← edge.forall_congr_right, Prod.forall]
    refine forall₂_congr fun i k => ?_
    rw [zigzagReading_snd, Pi.zero_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton,
      he, Equiv.symm_apply_apply]
  rw [LinearMap.mem_ker, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, h2, funext_iff,
    mem_range_iff_of_zigzag edge node hT, ← forall_and]
  exact forall_congr' fun i => ((h i).mem_range_zigzagMap_iff _).symm

private theorem surjective_zigzagReading (h : ∀ i, IsZigzagBasin (d i) (j i)) (e : E → ℕ) :
    Function.Surjective (zigzagReading (R := R) edge node h e) := by
  rintro ⟨φ, ψ⟩
  choose g hg using fun x => Submodule.Quotient.mk_surjective _ (ψ x)
  let y (i : I) : ℤ → R⟦X⟧ := (h i).nodeEquiv R (φ i, fun k => g (edge (i, k)))
  have hy (i : I) : ((h i).nodeEquiv R).symm (fun k => y (node.symm (node (i, k))).1
      (node.symm (node (i, k))).2) = (φ i, fun k => g (edge (i, k))) := by
    simp only [Equiv.symm_apply_apply]
    exact LinearEquiv.symm_apply_apply _ _
  refine ⟨fun x => y (node.symm x).1 (node.symm x).2, Prod.ext (funext fun i => ?_)
    (funext fun x => ?_)⟩
  · rw [zigzagReading_fst, hy]
  · rw [zigzagReading_snd, hy]
    exact (congrArg (fun z => Submodule.Quotient.mk (g z)) (edge.apply_symm_apply x)).trans (hg x)

/-- **The cokernel of a product of zigzags with isolated peaks** is the product of one copy of
`R⟦X⟧` for each path and one copy of `R⟦X⟧ ⧸ (X ^ e x)` for each edge `x`, where `e x` is the amount
by which the weight steps down along `x`, running away from the chosen minimum `j i` of the path
(`PowerSeries.zigzagTorsionExponent`). Here `T` is a linear map which, after the edges and the nodes
are labelled by `I × ℤ`, is the zigzag map with increments `d i` on the path `i`. The generators are
given in `PowerSeries.zigzagQuotientRangeEquiv_symm_single_zero`,
`PowerSeries.zigzagQuotientRangeEquiv_symm_zero_single_of_lt` and
`PowerSeries.zigzagQuotientRangeEquiv_symm_zero_single_of_gt`. -/
noncomputable def zigzagQuotientRangeEquiv (h : ∀ i, IsZigzagBasin (d i) (j i))
    {e : E → ℕ} (he : ∀ i k, e (edge (i, k)) = zigzagTorsionExponent (d i) (j i) k)
    (hT : ∀ a i k, T a (node (i, k)) = zigzagMap (d i) (fun l => a (edge (i, l))) k) :
    ((N → R⟦X⟧) ⧸ LinearMap.range T) ≃ₗ[R⟦X⟧]
      (I → R⟦X⟧) × ((x : E) → R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ e x}) :=
  Submodule.quotEquivOfEq _ _ (ker_zigzagReading edge node h he hT).symm ≪≫ₗ
    (zigzagReading (R := R) edge node h e).quotKerEquivOfSurjective
      (surjective_zigzagReading edge node h e)

private theorem zigzagQuotientRangeEquiv_mk (h : ∀ i, IsZigzagBasin (d i) (j i))
    {e : E → ℕ} (he : ∀ i k, e (edge (i, k)) = zigzagTorsionExponent (d i) (j i) k)
    (hT : ∀ a i k, T a (node (i, k)) = zigzagMap (d i) (fun l => a (edge (i, l))) k)
    (b : N → R⟦X⟧) :
    zigzagQuotientRangeEquiv edge node h he hT (Submodule.Quotient.mk b) =
      zigzagReading edge node h e b := by
  rw [zigzagQuotientRangeEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The inverse of the equivalence `PowerSeries.zigzagQuotientRangeEquiv` sends `(φ, 0)` to the
class of the extension of `φ` by zero along the chosen minima: the family with value `φ i` at
`node (i, j i)`, and zero elsewhere. -/
theorem zigzagQuotientRangeEquiv_symm_mk_zero (h : ∀ i, IsZigzagBasin (d i) (j i))
    {e : E → ℕ} (he : ∀ i k, e (edge (i, k)) = zigzagTorsionExponent (d i) (j i) k)
    (hT : ∀ a i k, T a (node (i, k)) = zigzagMap (d i) (fun l => a (edge (i, l))) k)
    (φ : I → R⟦X⟧) :
    (zigzagQuotientRangeEquiv edge node h he hT).symm (φ, 0) =
      Submodule.Quotient.mk (Function.extend (fun i => node (i, j i)) φ 0) := by
  have hn : Function.Injective fun i => node (i, j i) :=
    fun _ _ h => congrArg Prod.fst (node.injective h)
  have hφ (i : I) : (fun k => Function.extend (fun i => node (i, j i)) φ 0 (node (i, k))) =
      Pi.single (j i) (φ i) := by
    funext k
    rcases eq_or_ne k (j i) with rfl | hk
    · rw [Pi.single_eq_same]
      exact hn.extend_apply φ 0 i
    · rw [Pi.single_eq_of_ne hk, Function.extend_apply', Pi.zero_apply]
      rintro ⟨i', h⟩
      simp only [node.injective.eq_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hk rfl
  rw [LinearEquiv.symm_apply_eq, zigzagQuotientRangeEquiv_mk]
  refine Prod.ext (funext fun i => ?_) (funext fun x => ?_)
  · rw [zigzagReading_fst, hφ, (h i).nodeEquiv_symm_single_self]
  · rw [zigzagReading_snd, hφ, (h _).nodeEquiv_symm_single_self]
    rfl

variable [DecidableEq I] [DecidableEq N]

/-- **The coordinate vector of the path `i`** goes, under the inverse of
`PowerSeries.zigzagQuotientRangeEquiv`, to the class of the chosen minimum `node (i, j i)` of the
path. -/
@[simp]
theorem zigzagQuotientRangeEquiv_symm_single_zero (h : ∀ i, IsZigzagBasin (d i) (j i))
    {e : E → ℕ} (he : ∀ i k, e (edge (i, k)) = zigzagTorsionExponent (d i) (j i) k)
    (hT : ∀ a i k, T a (node (i, k)) = zigzagMap (d i) (fun l => a (edge (i, l))) k)
    (i : I) (c : R⟦X⟧) :
    (zigzagQuotientRangeEquiv edge node h he hT).symm (Pi.single i c, 0) =
      Submodule.Quotient.mk (Pi.single (node (i, j i)) c) := by
  have hn : Function.Injective fun i => node (i, j i) :=
    fun _ _ h => congrArg Prod.fst (node.injective h)
  rw [zigzagQuotientRangeEquiv_symm_mk_zero, hn.extend_single]

private theorem single_node_apply (i i' : I) (k : ℤ) (c : R⟦X⟧) :
    (fun l => (Pi.single (node (i, k)) c : N → R⟦X⟧) (node (i', l))) =
      if i' = i then Pi.single k c else 0 := by
  funext l
  by_cases hi : i' = i <;> simp [Pi.single_apply, hi]

variable [DecidableEq E]

omit [DecidableEq N] in
/-- A family supported on the path `i` whose coordinates are, up to a boundary, those of the edge
`k`, represents the coordinate vector of the edge in the cokernel. -/
private theorem zigzagQuotientRangeEquiv_symm_zero_single_edge (h : ∀ i, IsZigzagBasin (d i) (j i))
    {e : E → ℕ} (he : ∀ i k, e (edge (i, k)) = zigzagTorsionExponent (d i) (j i) k)
    (hT : ∀ a i k, T a (node (i, k)) = zigzagMap (d i) (fun l => a (edge (i, l))) k)
    {i : I} {k : ℤ} {c : R⟦X⟧} {y a : ℤ → R⟦X⟧} {b : N → R⟦X⟧}
    (hb : ∀ i', (fun l => b (node (i', l))) = if i' = i then y else 0)
    (hy : (h i).nodeEquiv R (0, Pi.single k c) = y + zigzagMap (d i) a) :
    (zigzagQuotientRangeEquiv edge node h he hT).symm
        (0, Pi.single (edge (i, k)) (Submodule.Quotient.mk c)) = Submodule.Quotient.mk b := by
  have hy' : ((h i).nodeEquiv R).symm y = (0, Pi.single k c) -
      (0, fun l => X ^ zigzagTorsionExponent (d i) (j i) l * (h i).edgeShear R a l) := by
    rw [LinearEquiv.symm_apply_eq, map_sub, ← (h i).zigzagMap_eq_nodeEquiv, hy,
      add_sub_cancel_right]
  rw [LinearEquiv.symm_apply_eq, zigzagQuotientRangeEquiv_mk]
  refine Prod.ext (funext fun i' => ?_) (funext fun x => ?_)
  · rw [zigzagReading_fst, hb]
    split_ifs with hi
    · subst hi
      simp [hy']
    · simp
  · obtain ⟨⟨i', l⟩, rfl⟩ := edge.surjective x
    rw [zigzagReading_snd]
    simp only [Equiv.symm_apply_apply, hb]
    split_ifs with hi
    · subst hi
      have h0 : (Submodule.Quotient.mk (X ^ zigzagTorsionExponent (d i') (j i') l *
          (h i').edgeShear R a l) : R⟦X⟧ ⧸ Ideal.span {(X : R⟦X⟧) ^ e (edge (i', l))}) = 0 := by
        rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton, he]
        exact dvd_mul_right _ _
      rw [hy', Prod.snd_sub, Pi.sub_apply, Submodule.Quotient.mk_sub, h0, sub_zero]
      rcases eq_or_ne l k with rfl | hl
      · simp
      · simp [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne
          (show edge (i', l) ≠ edge (i', k) by simpa using hl)]
    · rw [Pi.single_eq_of_ne (show edge (i', l) ≠ edge (i, k) by simp [hi])]
      simp

omit [DecidableEq I] in
/-- **The torsion generators to the left of the minimum**: if the edge `k < j i` of the path `i`
steps up to the peak `k`, its coordinate vector goes, under the inverse of
`PowerSeries.zigzagQuotientRangeEquiv`, to the class of the difference of the two neighbours of the
peak, the one of smaller weight being scaled to the weight of the other. -/
theorem zigzagQuotientRangeEquiv_symm_zero_single_of_lt (h : ∀ i, IsZigzagBasin (d i) (j i))
    {e : E → ℕ} (he : ∀ i k, e (edge (i, k)) = zigzagTorsionExponent (d i) (j i) k)
    (hT : ∀ a i k, T a (node (i, k)) = zigzagMap (d i) (fun l => a (edge (i, l))) k)
    {i : I} {k : ℤ} (hk : k < j i) (hd : 0 < d i k) (c : R⟦X⟧) :
    (zigzagQuotientRangeEquiv edge node h he hT).symm
        (0, Pi.single (edge (i, k)) (Submodule.Quotient.mk c)) =
      Submodule.Quotient.mk (Pi.single (node (i, k - 1)) c -
        Pi.single (node (i, k + 1)) (X ^ (-(d i k + d i (k + 1))).toNat * c)) := by
  classical
  refine zigzagQuotientRangeEquiv_symm_zero_single_edge edge node h he hT (fun i' => ?_)
    ((h i).nodeEquiv_single_of_lt hk hd c)
  have h1 := single_node_apply node i i' (k - 1) c
  have h2 := single_node_apply node i i' (k + 1) (X ^ (-(d i k + d i (k + 1))).toNat * c)
  refine (congrArg₂ (· - ·) h1 h2).trans ?_
  split_ifs <;> simp

omit [DecidableEq I] in
/-- **The torsion generators to the right of the minimum**: if the edge `k > j i + 1` of the path
`i` steps down from the peak `k - 1`, its coordinate vector goes, under the inverse of
`PowerSeries.zigzagQuotientRangeEquiv`, to the class of the difference of the two neighbours of the
peak, the one of smaller weight being scaled to the weight of the other. -/
theorem zigzagQuotientRangeEquiv_symm_zero_single_of_gt (h : ∀ i, IsZigzagBasin (d i) (j i))
    {e : E → ℕ} (he : ∀ i k, e (edge (i, k)) = zigzagTorsionExponent (d i) (j i) k)
    (hT : ∀ a i k, T a (node (i, k)) = zigzagMap (d i) (fun l => a (edge (i, l))) k)
    {i : I} {k : ℤ} (hk : j i + 1 < k) (hd : d i k < 0) (c : R⟦X⟧) :
    (zigzagQuotientRangeEquiv edge node h he hT).symm
        (0, Pi.single (edge (i, k)) (Submodule.Quotient.mk c)) =
      Submodule.Quotient.mk (Pi.single (node (i, k)) c -
        Pi.single (node (i, k - 2)) (X ^ (d i (k - 1) + d i k).toNat * c)) := by
  classical
  refine zigzagQuotientRangeEquiv_symm_zero_single_edge edge node h he hT (fun i' => ?_)
    ((h i).nodeEquiv_single_of_gt hk hd c)
  have h1 := single_node_apply node i i' k c
  have h2 := single_node_apply node i i' (k - 2) (X ^ (d i (k - 1) + d i k).toNat * c)
  refine (congrArg₂ (· - ·) h1 h2).trans ?_
  split_ifs <;> simp

end Family

end PowerSeries
