/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.Valuation.RigidElement.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The valuation subring of a rigid pair

Let `S` and `H` be subgroups of `Kˣ`. A valuation subring `O` of `K` is *compatible* with `(S, H)`
when its principal units lie in `S` and its units lie in `H`. Through the ultrametric inequality,
such a valuation forces two conditions for `S ≤ H`: every element outside `H` is rigid for `S`, and
the set `O⁻(S, H)` of the `x` with `1 - x ∈ S` and `x ∉ H` lies in the maximal ideal of `O`, so that
`O⁻(S, H) O⁻(S, H) ⊆ 1 - S`.

These conditions are also sufficient. When they hold, `O(S, H) = O⁻(S, H) ∪ O⁺(S, H)`, where
`O⁺(S, H)` is the set of `x ∈ H` with `x O⁻(S, H) ⊆ O⁻(S, H)`, is a valuation subring
(`ValuationSubring.ofRigid`). It is compatible with `(S, H)`, and it is the coarsest compatible
valuation subring. The ring axioms follow Efrat: they reduce to closure properties of `O⁻` and `O⁺`,
all derived from the identity `1 - x y = (1 - (1 - x) y') (1 - y)` with `y' = y / (y - 1)`.

`O⁻(S, H)` need not be the maximal ideal of `O(S, H)`. For the `q`-adic numbers with `S = 1 + 𝔪` and
`H` the elements of even valuation, `O⁻(S, H)` consists of `0` and the elements of odd positive
valuation, while `O(S, H)` is the ring of `q`-adic integers.

## Main definitions

* `Subgroup.rigidNonunits S H`: the set `O⁻(S, H)`; it shrinks as `H` grows
  (`Subgroup.rigidNonunits_subset_rigidNonunits`).
* `ValuationSubring.ofRigid`: the valuation subring `O(S, H)`.

## Main results

* `ValuationSubring.unitGroup_ofRigid_le`, `ValuationSubring.principalUnitGroup_ofRigid_le`:
  `O(S, H)` is compatible with `(S, H)`.
* `ValuationSubring.le_ofRigid`: it is the coarsest compatible valuation subring.
* `ValuationSubring.isPRigid_two_of_unitGroup_le`,
  `ValuationSubring.one_sub_mul_mem_of_unitGroup_le`: the two necessary conditions.
* `ValuationSubring.exists_principalUnitGroup_le_and_unitGroup_le_iff`: a compatible valuation
  subring exists exactly when they hold.

## References

* L. Gitin, J. Koenigsmann, B. Stock, *The Galois characterisation of p-adically closed fields —
  a modern perspective*, arXiv:2602.08095, Definitions 2.57 and 2.59, Propositions 2.60 and 2.62.
* I. Efrat, *Construction of valuations from K-theory*, Math. Res. Lett. 6 (1999), 335–343,
  Propositions 1.4 and 2.1–2.3.
-/

public section

open TauCeti

namespace Subgroup

variable {K : Type*} [Field K]

/-- **`O⁻(S, H)`** (Gitin–Koenigsmann–Stock, Definition 2.59): the elements `x` of `K` with
`1 - x ∈ S` and `x ∉ H`. When `S` and `H` come from a valuation, as `1 + 𝔪` and the units, this is
the maximal ideal. -/
def rigidNonunits (S H : Subgroup Kˣ) : Set K :=
  {x | 1 - x ∈ S.ofUnits ∧ x ∉ H.ofUnits}

variable {S H : Subgroup Kˣ} {x : K}

/-- Membership in `O⁻(S, H)`: `1 - x ∈ S` and `x ∉ H`. -/
@[simp]
theorem mem_rigidNonunits : x ∈ S.rigidNonunits H ↔ 1 - x ∈ S.ofUnits ∧ x ∉ H.ofUnits :=
  Iff.rfl

/-- `0 ∈ O⁻(S, H)`, since `1 - 0 ∈ S` while `0` is not a unit. -/
theorem zero_mem_rigidNonunits : (0 : K) ∈ S.rigidNonunits H :=
  ⟨by simp, fun h ↦ ne_zero_of_mem_ofUnits h rfl⟩

/-- `O⁻(S, H)` shrinks as `H` grows. -/
theorem rigidNonunits_subset_rigidNonunits {H' : Subgroup Kˣ} (h : H ≤ H') :
    S.rigidNonunits H' ⊆ S.rigidNonunits H :=
  fun _ hx ↦ ⟨hx.1, fun h' ↦ hx.2 (ofUnits_mono h h')⟩

end Subgroup

namespace ValuationSubring

open Subgroup

variable {K : Type*} [Field K] {S H : Subgroup Kˣ}

/-! ### The calculus of `O⁻(S, H)` and `O⁺(S, H)` (Efrat 1999, Proposition 1.4) -/

/-- `O⁺(S, H)`: the `x ∈ H` with `x O⁻(S, H) ⊆ O⁻(S, H)`. -/
private def rigidPlus (S H : Subgroup Kˣ) : Set K :=
  {x | x ∈ H.ofUnits ∧ ∀ y ∈ S.rigidNonunits H, x * y ∈ S.rigidNonunits H}

/-- `1 ∈ O⁺(S, H)`. -/
private theorem one_mem_rigidPlus : (1 : K) ∈ rigidPlus S H :=
  ⟨H.ofUnits.one_mem, fun y hy ↦ by rwa [one_mul]⟩

/-- `O⁺(S, H) O⁺(S, H) ⊆ O⁺(S, H)`. -/
private theorem mul_mem_rigidPlus {x x' : K} (hx : x ∈ rigidPlus S H)
    (hx' : x' ∈ rigidPlus S H) : x * x' ∈ rigidPlus S H :=
  ⟨H.ofUnits.mul_mem hx.1 hx'.1, fun y hy ↦ by rw [mul_assoc]; exact hx.2 _ (hx'.2 y hy)⟩

/-- If `-1 ∈ H` and `1 - x, 1 - x⁻¹ ∈ H`, then `x = -(1 - x) / (1 - x⁻¹) ∈ H`. -/
private theorem mem_ofUnits_of_one_sub_mem (hneg : (-1 : Kˣ) ∈ H) {x : K} (hx : x ≠ 0)
    (h : 1 - x ∈ H.ofUnits) (h' : 1 - x⁻¹ ∈ H.ofUnits) : x ∈ H.ofUnits := by
  have h1 : x - 1 ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 (ne_zero_of_mem_ofUnits h)).symm
  rw [show x = -((1 - x) / (1 - x⁻¹)) by field_simp; ring, neg_mem_ofUnits_iff hneg]
  exact div_mem_ofUnits h h'

/-- An element outside of `H`, or its inverse, lies in `O⁻(S, H)`: the rigidity of `-x` places
`1 - x` in `S ∪ (-x) S`. -/
private theorem mem_or_inv_mem_rigidNonunits (hrig : ∀ x : Kˣ, x ∉ H → IsPRigid 2 S x) {x : K}
    (hx0 : x ≠ 0) (hx : x ∉ H.ofUnits) : x ∈ S.rigidNonunits H ∨ x⁻¹ ∈ S.rigidNonunits H := by
  obtain ⟨u, rfl⟩ : ∃ u : Kˣ, (u : K) = x := ⟨Units.mk0 x hx0, rfl⟩
  rcases one_sub_mem_or_one_sub_inv_mem hrig fun h ↦ hx ((val_mem_ofUnits_iff u).2 h) with h | h
  · exact .inl ⟨h, hx⟩
  · exact .inr ⟨h, fun h' ↦ hx (by simpa using inv_mem_ofUnits h')⟩

/-- Efrat's identity `(∗)`: `1 - x y = (1 - (1 - x) y') (1 - y)`, where `y' = y / (y - 1)`. -/
private theorem one_sub_mul_eq {x y : K} (hy : 1 - y ≠ 0) :
    1 - x * y = (1 - (1 - x) * (y / (y - 1))) * (1 - y) := by
  have : y - 1 ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 hy).symm
  field_simp
  ring

/-- `O⁻(S, H)` is stable under `y ↦ y' = y / (y - 1)`: `1 - y' = (1 - y)⁻¹` and
`y' (1 - y) = -y`. -/
private theorem div_sub_one_mem_rigidNonunits (hSH : S ≤ H) (hneg : (-1 : Kˣ) ∈ H) {y : K}
    (hy : y ∈ S.rigidNonunits H) : y / (y - 1) ∈ S.rigidNonunits H := by
  have h0 : 1 - y ≠ 0 := ne_zero_of_mem_ofUnits hy.1
  have h1 : y - 1 ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 h0).symm
  refine ⟨?_, fun h ↦ hy.2 ?_⟩
  · rw [show 1 - y / (y - 1) = (1 - y)⁻¹ by field_simp; ring]
    exact inv_mem_ofUnits hy.1
  · rw [show y = -(y / (y - 1) * (1 - y)) by field_simp; ring, neg_mem_ofUnits_iff hneg]
    exact H.ofUnits.mul_mem h (ofUnits_mono hSH hy.1)

/-- By `(∗)`, `x y ∈ O⁻(S, H)` for `x ∈ H` and `y ∈ O⁻(S, H)` as soon as `1 - (1 - x) y' ∈ S`. -/
private theorem mul_mem_rigidNonunits {x y : K} (hx : x ∈ H.ofUnits)
    (hy : y ∈ S.rigidNonunits H) (h : 1 - (1 - x) * (y / (y - 1)) ∈ S.ofUnits) :
    x * y ∈ S.rigidNonunits H := by
  refine ⟨?_, (mul_mem_ofUnits_iff_left hx).not.2 hy.2⟩
  rw [one_sub_mul_eq (ne_zero_of_mem_ofUnits hy.1)]
  exact S.ofUnits.mul_mem h hy.1

/-- Efrat 1999, Proposition 1.4 (b): `1 - O⁻(S, H) ⊆ O⁺(S, H)`. -/
private theorem one_sub_mem_rigidPlus (hSH : S ≤ H) (hneg : (-1 : Kˣ) ∈ H)
    (hpre : ∀ a ∈ S.rigidNonunits H, ∀ b ∈ S.rigidNonunits H, 1 - a * b ∈ S.ofUnits) {z : K}
    (hz : z ∈ S.rigidNonunits H) : 1 - z ∈ rigidPlus S H := by
  refine ⟨ofUnits_mono hSH hz.1, fun y hy ↦ mul_mem_rigidNonunits (ofUnits_mono hSH hz.1) hy ?_⟩
  rw [sub_sub_cancel]
  exact hpre z hz _ (div_sub_one_mem_rigidNonunits hSH hneg hy)

/-- Efrat 1999, Proposition 1.4 (c): `O⁻(S, H) O⁻(S, H) ⊆ 1 - O⁺(S, H)`, by `(∗)` and (b). -/
private theorem one_sub_mul_mem_rigidPlus (hSH : S ≤ H) (hneg : (-1 : Kˣ) ∈ H)
    (hpre : ∀ a ∈ S.rigidNonunits H, ∀ b ∈ S.rigidNonunits H, 1 - a * b ∈ S.ofUnits) {x y : K}
    (hx : x ∈ S.rigidNonunits H) (hy : y ∈ S.rigidNonunits H) : 1 - x * y ∈ rigidPlus S H := by
  rw [one_sub_mul_eq (ne_zero_of_mem_ofUnits hy.1)]
  refine mul_mem_rigidPlus (one_sub_mem_rigidPlus hSH hneg hpre ?_)
    (one_sub_mem_rigidPlus hSH hneg hpre hy)
  exact (one_sub_mem_rigidPlus hSH hneg hpre hx).2 _ (div_sub_one_mem_rigidNonunits hSH hneg hy)

/-- Efrat 1999, Proposition 1.4 (d): `(1 - O⁺(S, H)) ∩ H ⊆ O⁺(S, H)`, by `(∗)`. -/
private theorem mem_rigidPlus_of_one_sub_mem (hSH : S ≤ H) (hneg : (-1 : Kˣ) ∈ H) {x : K}
    (hx : x ∈ H.ofUnits) (h : 1 - x ∈ rigidPlus S H) : x ∈ rigidPlus S H :=
  ⟨hx, fun _ hy ↦ mul_mem_rigidNonunits hx hy (h.2 _ (div_sub_one_mem_rigidNonunits hSH hneg hy)).1⟩

/-- Efrat 1999, Proposition 1.4 (e): `(1 - O⁺(S, H)) ∖ H ⊆ O⁻(S, H)`. -/
private theorem mem_rigidNonunits_of_one_sub_mem (hrig : ∀ x : Kˣ, x ∉ H → IsPRigid 2 S x)
    {x : K} (hx : x ∉ H.ofUnits) (h : 1 - x ∈ rigidPlus S H) : x ∈ S.rigidNonunits H := by
  have hSH := le_of_forall_isPRigid hrig
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem_rigidNonunits
  refine (mem_or_inv_mem_rigidNonunits hrig hx0 hx).resolve_right fun h' ↦ hx ?_
  exact mem_ofUnits_of_one_sub_mem (neg_one_mem_of_forall_isPRigid hrig) hx0 h.1
    (ofUnits_mono hSH h'.1)

/-! ### `O⁻(S, H) ∪ O⁺(S, H)` is a valuation subring (Efrat 1999, Proposition 2.1) -/

/-- `O(S, H)` is closed under multiplication: `O⁻ O⁻ ⊆ O`, using (c) and (d) on `H`. -/
private theorem ofRigid_mul_mem (hrig : ∀ x : Kˣ, x ∉ H → IsPRigid 2 S x)
    (hpre : ∀ a ∈ S.rigidNonunits H, ∀ b ∈ S.rigidNonunits H, 1 - a * b ∈ S.ofUnits) {a b : K}
    (ha : a ∈ S.rigidNonunits H ∨ a ∈ rigidPlus S H)
    (hb : b ∈ S.rigidNonunits H ∨ b ∈ rigidPlus S H) :
    a * b ∈ S.rigidNonunits H ∨ a * b ∈ rigidPlus S H := by
  have hSH := le_of_forall_isPRigid hrig
  have hneg := neg_one_mem_of_forall_isPRigid hrig
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · by_cases hab : a * b ∈ H.ofUnits
    · exact .inr (mem_rigidPlus_of_one_sub_mem hSH hneg hab
        (one_sub_mul_mem_rigidPlus hSH hneg hpre ha hb))
    · exact .inl ⟨hpre a ha b hb, hab⟩
  · rw [mul_comm]
    exact .inl (hb.2 a ha)
  · exact .inl (ha.2 b hb)
  · exact .inr (mul_mem_rigidPlus ha hb)

/-- For `x ∈ H ∖ O⁺(S, H)`, some `y ∈ O⁻(S, H)` has `x y ∉ O⁻(S, H)`, and then
`x⁻¹ = (x y)⁻¹ y ∈ O⁻(S, H) O⁻(S, H)`. -/
private theorem ofRigid_mem_or_inv_mem (hrig : ∀ x : Kˣ, x ∉ H → IsPRigid 2 S x)
    (hpre : ∀ a ∈ S.rigidNonunits H, ∀ b ∈ S.rigidNonunits H, 1 - a * b ∈ S.ofUnits) (x : K) :
    (x ∈ S.rigidNonunits H ∨ x ∈ rigidPlus S H) ∨
      (x⁻¹ ∈ S.rigidNonunits H ∨ x⁻¹ ∈ rigidPlus S H) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact .inl (.inl zero_mem_rigidNonunits)
  by_cases hx : x ∈ H.ofUnits
  · by_cases hx' : ∀ y ∈ S.rigidNonunits H, x * y ∈ S.rigidNonunits H
    · exact .inl (.inr ⟨hx, hx'⟩)
    obtain ⟨y, hy, hxy⟩ := not_forall₂.1 hx'
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hxy (by rw [mul_zero]; exact zero_mem_rigidNonunits)
    have h := (mem_or_inv_mem_rigidNonunits hrig (mul_ne_zero hx0 hy0)
      ((mul_mem_ofUnits_iff_left hx).not.2 hy.2)).resolve_left hxy
    rw [show x⁻¹ = (x * y)⁻¹ * y by field_simp]
    exact .inr (ofRigid_mul_mem hrig hpre (.inl h) (.inl hy))
  · exact (mem_or_inv_mem_rigidNonunits hrig hx0 hx).imp Or.inl Or.inl

/-- `1 - O(S, H) ⊆ O(S, H)`, by (b), (d) and (e). -/
private theorem ofRigid_one_sub_mem (hrig : ∀ x : Kˣ, x ∉ H → IsPRigid 2 S x)
    (hpre : ∀ a ∈ S.rigidNonunits H, ∀ b ∈ S.rigidNonunits H, 1 - a * b ∈ S.ofUnits) {x : K}
    (hx : x ∈ S.rigidNonunits H ∨ x ∈ rigidPlus S H) :
    1 - x ∈ S.rigidNonunits H ∨ 1 - x ∈ rigidPlus S H := by
  have hSH := le_of_forall_isPRigid hrig
  have hneg := neg_one_mem_of_forall_isPRigid hrig
  rcases hx with hx | hx
  · exact .inr (one_sub_mem_rigidPlus hSH hneg hpre hx)
  have hx' : 1 - (1 - x) ∈ rigidPlus S H := by rwa [sub_sub_cancel]
  by_cases h : 1 - x ∈ H.ofUnits
  · exact .inr (mem_rigidPlus_of_one_sub_mem hSH hneg h hx')
  · exact .inl (mem_rigidNonunits_of_one_sub_mem hrig h hx')

/-- `x + y = x (1 - (-y / x))`, and either `-y / x` or its inverse `-x / y` lies in `O(S, H)`. -/
private theorem ofRigid_add_mem (hrig : ∀ x : Kˣ, x ∉ H → IsPRigid 2 S x)
    (hpre : ∀ a ∈ S.rigidNonunits H, ∀ b ∈ S.rigidNonunits H, 1 - a * b ∈ S.ofUnits) {x y : K}
    (hx : x ∈ S.rigidNonunits H ∨ x ∈ rigidPlus S H)
    (hy : y ∈ S.rigidNonunits H ∨ y ∈ rigidPlus S H) :
    x + y ∈ S.rigidNonunits H ∨ x + y ∈ rigidPlus S H := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rwa [zero_add]
  rcases eq_or_ne y 0 with rfl | hy0
  · rwa [add_zero]
  rcases ofRigid_mem_or_inv_mem hrig hpre (-y / x) with h | h
  · rw [show x + y = x * (1 - -y / x) by field_simp; ring]
    exact ofRigid_mul_mem hrig hpre hx (ofRigid_one_sub_mem hrig hpre h)
  · rw [show x + y = y * (1 - (-y / x)⁻¹) by field_simp; ring]
    exact ofRigid_mul_mem hrig hpre hy (ofRigid_one_sub_mem hrig hpre h)

/-- `-x = (-1) x`, where `-1 ∈ O(S, H)` since it is its own inverse. -/
private theorem ofRigid_neg_mem (hrig : ∀ x : Kˣ, x ∉ H → IsPRigid 2 S x)
    (hpre : ∀ a ∈ S.rigidNonunits H, ∀ b ∈ S.rigidNonunits H, 1 - a * b ∈ S.ofUnits) {x : K}
    (hx : x ∈ S.rigidNonunits H ∨ x ∈ rigidPlus S H) :
    -x ∈ S.rigidNonunits H ∨ -x ∈ rigidPlus S H := by
  have h := ofRigid_mem_or_inv_mem hrig hpre (-1)
  rw [inv_neg, inv_one, or_self] at h
  rw [neg_eq_neg_one_mul]
  exact ofRigid_mul_mem hrig hpre h hx

/-- **The valuation subring `O(S, H)`** (Gitin–Koenigsmann–Stock, Definition 2.59 and
Proposition 2.62; Efrat 1999, Proposition 2.1): `O⁻(S, H) ∪ O⁺(S, H)`, where `O⁺(S, H)` is the set
of `x ∈ H` with `x O⁻(S, H) ⊆ O⁻(S, H)`. It is a valuation subring as soon as every element outside
`H` is rigid for `S` (which forces `S ≤ H`) and `O⁻(S, H) O⁻(S, H) ⊆ 1 - S`. -/
def ofRigid (S H : Subgroup Kˣ) (hrig : ∀ x : Kˣ, x ∉ H → IsPRigid 2 S x)
    (hpre : ∀ a ∈ S.rigidNonunits H, ∀ b ∈ S.rigidNonunits H, 1 - a * b ∈ S.ofUnits) :
    ValuationSubring K where
  carrier := {x | x ∈ S.rigidNonunits H ∨
    (x ∈ H.ofUnits ∧ ∀ y ∈ S.rigidNonunits H, x * y ∈ S.rigidNonunits H)}
  -- the second disjunct of the carrier is `x ∈ rigidPlus S H`, unfolded
  mul_mem' := ofRigid_mul_mem hrig hpre
  one_mem' := .inr one_mem_rigidPlus
  add_mem' := ofRigid_add_mem hrig hpre
  zero_mem' := .inl zero_mem_rigidNonunits
  neg_mem' := ofRigid_neg_mem hrig hpre
  mem_or_inv_mem' := ofRigid_mem_or_inv_mem hrig hpre

variable (hrig : ∀ x : Kˣ, x ∉ H → IsPRigid 2 S x)
  (hpre : ∀ a ∈ S.rigidNonunits H, ∀ b ∈ S.rigidNonunits H, 1 - a * b ∈ S.ofUnits)

/-- Membership in `O(S, H)`: `x ∈ O⁻(S, H)`, or `x ∈ H` with `x O⁻(S, H) ⊆ O⁻(S, H)`. -/
@[simp]
theorem mem_ofRigid_iff {x : K} : x ∈ ofRigid S H hrig hpre ↔
    x ∈ S.rigidNonunits H ∨
      (x ∈ H.ofUnits ∧ ∀ y ∈ S.rigidNonunits H, x * y ∈ S.rigidNonunits H) :=
  Iff.rfl

/-- An element of `O(S, H)` outside of `H` lies in `O⁻(S, H)`. -/
private theorem mem_rigidNonunits_of_mem_ofRigid {x : K} (hx : x ∈ ofRigid S H hrig hpre)
    (hxH : x ∉ H.ofUnits) : x ∈ S.rigidNonunits H :=
  ((mem_ofRigid_iff hrig hpre).1 hx).resolve_right fun h ↦ hxH h.1

/-- The units of `O(S, H)` lie in `H` (Efrat 1999, Proposition 2.2). -/
theorem unitGroup_ofRigid_le : (ofRigid S H hrig hpre).unitGroup ≤ H := by
  have hSH := le_of_forall_isPRigid hrig
  intro u hu
  rw [mem_unitGroup_iff] at hu
  rw [← val_mem_ofUnits_iff]
  by_contra huH
  have h1 := mem_rigidNonunits_of_mem_ofRigid hrig hpre
    ((valuation_le_one_iff _ _).1 hu.le) huH
  have h2 := mem_rigidNonunits_of_mem_ofRigid hrig hpre
    ((valuation_le_one_iff _ (u : K)⁻¹).1 (by rw [map_inv₀, hu, inv_one]))
    fun h ↦ huH (by simpa using inv_mem_ofUnits h)
  exact huH (mem_ofUnits_of_one_sub_mem (neg_one_mem_of_forall_isPRigid hrig) u.ne_zero
    (ofUnits_mono hSH h1.1) (ofUnits_mono hSH h2.1))

/-- The principal units of `O(S, H)` lie in `S`: the valuation is `S`-compatible
(Efrat 1999, Proposition 2.3). -/
theorem principalUnitGroup_ofRigid_le : (ofRigid S H hrig hpre).principalUnitGroup ≤ S := by
  set O := ofRigid S H hrig hpre
  intro u hu
  rw [mem_principalUnitGroup_iff, ← Valuation.map_neg, neg_sub] at hu
  rw [← val_mem_ofUnits_iff, ← sub_sub_cancel 1 (u : K)]
  -- `x = 1 - u` lies in the maximal ideal of `O`
  rcases (mem_ofRigid_iff hrig hpre).1 ((O.valuation_le_one_iff _).1 hu.le) with hx | ⟨hxH, -⟩
  · exact hx.1
  have hx0 : 1 - (u : K) ≠ 0 := ne_zero_of_mem_ofUnits hxH
  have hxinv : (1 - (u : K))⁻¹ ∉ O :=
    (O.mem_nonunits_iff_or.1 (O.mem_nonunits_iff.2 hu)).resolve_left hx0
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ S.rigidNonunits H, (1 - (u : K))⁻¹ * y ∉ S.rigidNonunits H := by
    by_contra! h
    exact hxinv ((mem_ofRigid_iff hrig hpre).2 (.inr ⟨inv_mem_ofUnits hxH, h⟩))
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hxy (by rw [mul_zero]; exact zero_mem_rigidNonunits)
  have hxyH : (1 - (u : K))⁻¹ * y ∉ H.ofUnits :=
    (mul_mem_ofUnits_iff_left (inv_mem_ofUnits hxH)).not.2 hy.2
  have h1 : (1 - (u : K))⁻¹ * y ∉ O :=
    fun h ↦ hxy (mem_rigidNonunits_of_mem_ofRigid hrig hpre h hxyH)
  -- so its inverse `x y⁻¹` lies in `O`, outside of `H`, hence in `O⁻(S, H)`
  have h2 := mem_rigidNonunits_of_mem_ofRigid hrig hpre ((O.mem_or_inv_mem _).resolve_left h1)
    fun h ↦ hxyH (by simpa using inv_mem_ofUnits h)
  rw [show 1 - (u : K) = ((1 - (u : K))⁻¹ * y)⁻¹ * y by field_simp]
  exact hpre _ h2 y hy

/-! ### Valuation subrings compatible with `S` and `H` -/

/-- If the principal units of `O` lie in `S`, then `1 + z ∈ S` whenever `v(z) < 1`. -/
private theorem one_add_mem_ofUnits {O : ValuationSubring K} (hS : O.principalUnitGroup ≤ S)
    {z : K} (hz : O.valuation z < 1) : 1 + z ∈ S.ofUnits := by
  have h0 : 1 + z ≠ 0 := fun h ↦ by simpa [h] using O.valuation.map_one_add_of_lt hz
  refine (val_mem_ofUnits_iff (Units.mk0 _ h0)).2 (hS ?_)
  rw [mem_principalUnitGroup_iff, Units.val_mk0, add_sub_cancel_left]
  exact hz

/-- If the principal units of `O` lie in `S`, then `1 - z ∈ S` whenever `v(z) < 1`. -/
private theorem one_sub_mem_ofUnits {O : ValuationSubring K} (hS : O.principalUnitGroup ≤ S)
    {z : K} (hz : O.valuation z < 1) : 1 - z ∈ S.ofUnits := by
  rw [sub_eq_add_neg]
  exact one_add_mem_ofUnits hS (by rwa [Valuation.map_neg])

/-- If the units of `O` lie in `H`, then a nonzero element outside of `H` is not a unit of `O`. -/
private theorem valuation_ne_one_of_notMem {O : ValuationSubring K} (hH : O.unitGroup ≤ H) {x : K}
    (hx0 : x ≠ 0) (hx : x ∉ H.ofUnits) : O.valuation x ≠ 1 :=
  fun h ↦ hx ((val_mem_ofUnits_iff (Units.mk0 x hx0)).2 (hH ((O.mem_unitGroup_iff _).2 h)))

/-- If `O` has its principal units in `S` and its units in `H ⊇ S`, then `O⁻(S, H)` lies in the
maximal ideal of `O`: an element `y` with `v(y) > 1` would have `1 - y⁻¹ ∈ S` as well as
`1 - y ∈ S`, forcing `y ∈ H`. -/
private theorem valuation_lt_one_of_mem_rigidNonunits (hSH : S ≤ H) {O : ValuationSubring K}
    (hS : O.principalUnitGroup ≤ S) (hH : O.unitGroup ≤ H) {y : K} (hy : y ∈ S.rigidNonunits H) :
    O.valuation y < 1 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hneg : (-1 : Kˣ) ∈ H := hH (by simp)
  refine lt_of_le_of_ne (not_lt.1 fun h ↦ hy.2 ?_) (valuation_ne_one_of_notMem hH hy0 hy.2)
  exact mem_ofUnits_of_one_sub_mem hneg hy0 (ofUnits_mono hSH hy.1)
    (ofUnits_mono hSH (one_sub_mem_ofUnits hS ((O.valuation.one_lt_val_iff hy0).1 h)))

/-- `O(S, H)` is the coarsest valuation subring whose principal units lie in `S` and whose units
lie in `H` (Gitin–Koenigsmann–Stock, Proposition 2.60). -/
theorem le_ofRigid {O : ValuationSubring K} (hS : O.principalUnitGroup ≤ S)
    (hH : O.unitGroup ≤ H) : O ≤ ofRigid S H hrig hpre := by
  have hSH := le_of_forall_isPRigid hrig
  intro x hx
  have hx1 : O.valuation x ≤ 1 := (O.valuation_le_one_iff x).2 hx
  rw [mem_ofRigid_iff]
  by_cases hxH : x ∈ H.ofUnits
  · refine .inr ⟨hxH, fun y hy ↦
      ⟨one_sub_mem_ofUnits hS ?_, (mul_mem_ofUnits_iff_left hxH).not.2 hy.2⟩⟩
    rw [Valuation.map_mul]
    exact mul_lt_of_le_one_of_lt hx1 (valuation_lt_one_of_mem_rigidNonunits hSH hS hH hy)
  · refine .inl ⟨?_, hxH⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    exact one_sub_mem_ofUnits hS (lt_of_le_of_ne hx1 (valuation_ne_one_of_notMem hH hx0 hxH))

/-- If a valuation subring has its principal units in `S` and its units in `H ⊇ S`, then every
element outside `H` is rigid for `S`. -/
theorem isPRigid_two_of_unitGroup_le (hSH : S ≤ H) {O : ValuationSubring K}
    (hS : O.principalUnitGroup ≤ S) (hH : O.unitGroup ≤ H) {x : Kˣ} (hx : x ∉ H) :
    IsPRigid 2 S x := by
  refine isPRigid_two_iff.2 fun s hs t ht ↦ ?_
  have hy0 : (x : K) * t / s ≠ 0 := by simp
  have hyH : (x : K) * t / s ∉ H.ofUnits := by
    rw [mul_div_assoc, mul_mem_ofUnits_iff_right (div_mem_ofUnits
      ((val_mem_ofUnits_iff t).2 (hSH ht)) ((val_mem_ofUnits_iff s).2 (hSH hs)))]
    exact fun h ↦ hx ((val_mem_ofUnits_iff x).1 h)
  rcases lt_or_gt_of_ne (valuation_ne_one_of_notMem hH hy0 hyH) with h | h
  · obtain ⟨w, hw, hw'⟩ := S.exists_mem_ofUnits_val_eq (one_add_mem_ofUnits hS h)
    exact ⟨s * w, S.mul_mem hs hw, .inl (by rw [Units.val_mul, hw']; field_simp)⟩
  · obtain ⟨w, hw, hw'⟩ :=
      S.exists_mem_ofUnits_val_eq (one_add_mem_ofUnits hS ((O.valuation.one_lt_val_iff hy0).1 h))
    exact ⟨t * w, S.mul_mem ht hw, .inr (by rw [Units.val_mul, hw']; field_simp; ring)⟩

/-- If a valuation subring has its principal units in `S` and its units in `H ⊇ S`, then
`O⁻(S, H) O⁻(S, H) ⊆ 1 - S`: the elements of `O⁻(S, H)` lie in its maximal ideal. -/
theorem one_sub_mul_mem_of_unitGroup_le (hSH : S ≤ H) {O : ValuationSubring K}
    (hS : O.principalUnitGroup ≤ S) (hH : O.unitGroup ≤ H) {a b : K} (ha : a ∈ S.rigidNonunits H)
    (hb : b ∈ S.rigidNonunits H) : 1 - a * b ∈ S.ofUnits := by
  refine one_sub_mem_ofUnits hS ?_
  rw [Valuation.map_mul]
  exact mul_lt_of_le_one_of_lt (valuation_lt_one_of_mem_rigidNonunits hSH hS hH ha).le
    (valuation_lt_one_of_mem_rigidNonunits hSH hS hH hb)

/-- **Valuations compatible with a pair of subgroups** (Gitin–Koenigsmann–Stock,
Proposition 2.62): for `S ≤ H`, some valuation subring has its principal units in `S` and its units
in `H` exactly when every element outside `H` is rigid for `S` and `O⁻(S, H) O⁻(S, H) ⊆ 1 - S`. -/
theorem exists_principalUnitGroup_le_and_unitGroup_le_iff (hSH : S ≤ H) :
    (∃ O : ValuationSubring K, O.principalUnitGroup ≤ S ∧ O.unitGroup ≤ H) ↔
      (∀ x : Kˣ, x ∉ H → IsPRigid 2 S x) ∧
        ∀ a ∈ S.rigidNonunits H, ∀ b ∈ S.rigidNonunits H, 1 - a * b ∈ S.ofUnits :=
  ⟨fun ⟨_, hS, hH⟩ ↦ ⟨fun _ hx ↦ isPRigid_two_of_unitGroup_le hSH hS hH hx,
    fun _ ha _ hb ↦ one_sub_mul_mem_of_unitGroup_le hSH hS hH ha hb⟩,
    fun ⟨hrig, hpre⟩ ↦ ⟨ofRigid S H hrig hpre, principalUnitGroup_ofRigid_le hrig hpre,
      unitGroup_ofRigid_le hrig hpre⟩⟩

end ValuationSubring
