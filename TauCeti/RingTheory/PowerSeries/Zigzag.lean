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
import Mathlib.Order.Filter.AtTopBot.Basic
import TauCeti.LinearAlgebra.ExtendByZero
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

For a map which splits as a product of unimodal zigzags indexed by a type `I`, the cokernel is the
product `I → R⟦X⟧` of one copy of `R⟦X⟧` for each path, the class of the chosen node of minimal
weight of the path `i` going to its coordinate vector (`PowerSeries.zigzagQuotientRangeEquiv`). If
`I` is finite, the cokernel is free on these classes.

Two examples are used in this library. The completed lattice complex of the one-vertex plumbing with
framing `-1` is a single unimodal zigzag. For `m ≥ 1`, the completed `(-m)`-surgery mapping cone of
the Borromean knot of genus `g` is a product of zigzags indexed by a finite type, and these are
unimodal when `2 g ≤ m + 1`; for larger genus the weight can have several local minima on a
path, separated by nodes of larger weight.

## Main definitions

* `PowerSeries.zigzagMap d`: the map of a weighted zigzag with increments `d`.
* `PowerSeries.IsZigzagMinimum d j`: the weight with increments `d` does not increase up to the
  node `j`, does not decrease afterwards, and is unbounded in both directions. So `j` is a node of
  minimal weight, not necessarily the only one.
* `PowerSeries.zigzagQuotientRangeEquiv`: the cokernel of a product of unimodal zigzags is the
  product of one copy of `R⟦X⟧` for each path, and is free on the classes of the chosen minima if
  there are finitely many paths.

## Main results

* `PowerSeries.zigzagMap_injective`: the map of a zigzag whose weight eventually does not decrease,
  and increases infinitely often, is injective.
* `PowerSeries.eq_zero_of_forall_ne_zigzagMap_apply_eq_zero` and
  `PowerSeries.exists_forall_ne_zigzagMap_apply_eq`: off a node of minimal weight, the equations
  of a unimodal zigzag have exactly one solution.
* `PowerSeries.injective_of_zigzag`: the map of a product of zigzags whose weights eventually do
  not decrease, and increase infinitely often, is injective.
* `PowerSeries.zigzagQuotientRangeEquiv_symm_single`: the inverse equivalence sends the coordinate
  vector of the path `i` to the class of the chosen node of minimal weight of the path.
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

/-- If the weight increases infinitely often, the exponents of the recursion running to the right
from the node `N` are nonzero infinitely often. -/
private theorem frequently_toNat_add_ne_zero {d : ℤ → ℤ} (hpos : ∃ᶠ k in atTop, 0 < d k) (N : ℤ) :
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
    (frequently_toNat_add_ne_zero hpos N)).unique (y₁ := fun k : ℕ => a (N + k)) (y₂ := 0)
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
    (frequently_toNat_add_ne_zero h.frequently_pos (j + 1))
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

/-- The chosen minima `node (i, j i)` of distinct paths are distinct. -/
private theorem injective_node_minimum (node : I × ℤ ≃ N) (j : I → ℤ) :
    Function.Injective fun i => node (i, j i) :=
  fun _ _ h => congrArg Prod.fst (node.injective h)

/-- The extension by zero along the chosen minima `node (i, j i)` takes the value `φ i` at the
chosen minimum of the path `i`, and vanishes elsewhere. -/
private theorem extendByZero_minimum_apply_node (φ : I → R⟦X⟧) (i : I) (k : ℤ) :
    Function.ExtendByZero.linearMap R⟦X⟧ R⟦X⟧ (fun i => node (i, j i)) φ (node (i, k)) =
      if k = j i then φ i else 0 := by
  split_ifs with hk
  · subst hk
    exact Function.ExtendByZero.linearMap_apply_of_injective _ (injective_node_minimum node j) φ i
  · refine Function.ExtendByZero.linearMap_apply_of_notMem_range _ φ ?_
    rintro ⟨i', h⟩
    simp only [node.injective.eq_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hk rfl

/-- Every class in the cokernel of a product of unimodal zigzags is represented by exactly one
family supported on the chosen minima `node (i, j i)`. So the cokernel is the product `I → R⟦X⟧`,
and it is free on the classes of these minima if `I` is finite. -/
private theorem bijective_mkQ_comp_extendByZero_minimum (h : ∀ i, IsZigzagMinimum (d i) (j i))
    (hT : ∀ a i k, T a (node (i, k)) = zigzagMap (d i) (fun l => a (edge (i, l))) k) :
    Function.Bijective ((LinearMap.range T).mkQ ∘ₗ
      Function.ExtendByZero.linearMap R⟦X⟧ R⟦X⟧ (fun i => node (i, j i))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun φ hφ => funext fun i => ?_, fun y => ?_⟩
  · -- A boundary supported on the minima is the image of zero.
    obtain ⟨a, ha⟩ : Function.ExtendByZero.linearMap R⟦X⟧ R⟦X⟧ (fun i => node (i, j i)) φ ∈
        LinearMap.range T := by
      simpa using hφ
    have h0 := eq_zero_of_forall_ne_zigzagMap_apply_eq_zero (h i)
      (a := fun l => a (edge (i, l))) fun k hk => by
        rw [← hT, ha, extendByZero_minimum_apply_node, ite_eq_right hk]
    have h1 := extendByZero_minimum_apply_node (j := j) node φ i (j i)
    rw [ite_eq_left rfl, ← ha, hT, h0, map_zero, Pi.zero_apply] at h1
    exact h1.symm
  · -- Solve the equations off the minima; the remaining ones fix the coefficients.
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
    choose a ha using fun i => exists_forall_ne_zigzagMap_apply_eq (h i) fun k => b (node (i, k))
    let a' : E → R⟦X⟧ := fun x => a (edge.symm x).1 (edge.symm x).2
    have hTa (i : I) (k : ℤ) : T a' (node (i, k)) = zigzagMap (d i) (a i) k := by simp [hT, a']
    refine ⟨fun i => b (node (i, j i)) - T a' (node (i, j i)), ?_⟩
    rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    refine ⟨-a', funext fun x => ?_⟩
    obtain ⟨⟨i, k⟩, rfl⟩ := node.surjective x
    rw [map_neg, Pi.neg_apply, Pi.sub_apply, extendByZero_minimum_apply_node]
    split_ifs with hk
    · subst hk
      ring
    · rw [hTa, ha i k hk, zero_sub]

/-- **The cokernel of a product of unimodal zigzags** is the product `I → R⟦X⟧` of one copy of
`R⟦X⟧` for each path, the class of `node (i, j i)` going to the coordinate vector of the path `i`
(`PowerSeries.zigzagQuotientRangeEquiv_symm_single`). If `I` is finite, the cokernel is free on
these classes. Here `T` is a linear map which, after the edges and the nodes are labelled by
`I × ℤ`, is the zigzag map with increments `d i` on the path `i`, whose weight has a minimum at the
node `j i`; if there are several, `j i` is any one of them. -/
noncomputable def zigzagQuotientRangeEquiv (h : ∀ i, IsZigzagMinimum (d i) (j i))
    (hT : ∀ a i k, T a (node (i, k)) = zigzagMap (d i) (fun l => a (edge (i, l))) k) :
    ((N → R⟦X⟧) ⧸ LinearMap.range T) ≃ₗ[R⟦X⟧] (I → R⟦X⟧) :=
  (LinearEquiv.ofBijective _ (bijective_mkQ_comp_extendByZero_minimum edge node h hT)).symm

/-- The inverse of the equivalence `PowerSeries.zigzagQuotientRangeEquiv` sends `φ` to the class of
its extension by zero along the chosen minima: the family with value `φ i` at `node (i, j i)`, and
zero elsewhere. -/
theorem zigzagQuotientRangeEquiv_symm_apply (h : ∀ i, IsZigzagMinimum (d i) (j i))
    (hT : ∀ a i k, T a (node (i, k)) = zigzagMap (d i) (fun l => a (edge (i, l))) k)
    (φ : I → R⟦X⟧) :
    (zigzagQuotientRangeEquiv edge node h hT).symm φ =
      Submodule.Quotient.mk (Function.extend (fun i => node (i, j i)) φ 0) := by
  rw [zigzagQuotientRangeEquiv, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply,
    LinearMap.comp_apply, Submodule.mkQ_apply]
  exact congrArg _ (funext (Function.ExtendByZero.linearMap_apply _ _ _ φ))

/-- **The coordinate vector of the path `i`** goes, under the inverse of
`PowerSeries.zigzagQuotientRangeEquiv`, to the class of the chosen minimum `node (i, j i)` of the
path in the cokernel of a product of unimodal zigzags. -/
@[simp]
theorem zigzagQuotientRangeEquiv_symm_single [DecidableEq I] [DecidableEq N]
    (h : ∀ i, IsZigzagMinimum (d i) (j i))
    (hT : ∀ a i k, T a (node (i, k)) = zigzagMap (d i) (fun l => a (edge (i, l))) k)
    (i : I) (c : R⟦X⟧) :
    (zigzagQuotientRangeEquiv edge node h hT).symm (Pi.single i c) =
      Submodule.Quotient.mk (Pi.single (node (i, j i)) c) := by
  rw [zigzagQuotientRangeEquiv, LinearEquiv.symm_symm, LinearEquiv.ofBijective_apply,
    LinearMap.comp_apply, Submodule.mkQ_apply,
    Function.ExtendByZero.linearMap_single _ (injective_node_minimum node j)]

end Family

end PowerSeries
