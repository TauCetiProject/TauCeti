/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import TauCeti.RingTheory.PowerSeries.Subst.Subring
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# The order modulo the maximal ideal in `𝒪⟦y⟧`

Let `𝒪` be a local subring of a commutative ring `K` without zero divisors and `y ∈ K⟦X⟧` a
nonzero power series with `constantCoeff y = 0`. Every element of the substitution subring
`𝒪⟦y⟧ = PowerSeries.substSubring 𝒪 y` is `g (y)` for exactly one `g ∈ 𝒪⟦X⟧`
(`PowerSeries.subst_map_subtype_injective`). Its **reduced order**
`PowerSeries.substReducedOrder 𝒪 y f` is the order of the reduction of `g` to the residue field of
`𝒪`.

## Main results

* `PowerSeries.substReducedOrder_map_subtype_subst`: the reduced order of `g (y)` is the order of
  the reduction of `g`.
* `PowerSeries.substReducedOrder_mul`: reduced orders add under products.
* `PowerSeries.substReducedOrder_subst`: for `T ∈ 𝒪⟦y⟧` with `T(0) = 0`, the reduced order of
  `g (T)` is the reduced order of `T` times the order of the reduction of `g`.
* `PowerSeries.substReducedOrder_aeval_le`: for a polynomial `P` over `𝒪` whose coefficient of
  degree `i` is a unit, the reduced order of `P (T)` is at most that of `T` times `i`.
* `PowerSeries.substReducedOrder_rescale`: if `y (a X) ∈ 𝒪⟦y⟧`, the reduced order of `f (a X)` is
  that of `f` times that of `y (a X)`.
* `PowerSeries.substReducedOrder_eq_of_coeff_eq_unit`: if `coeff 1 y` is a unit of `𝒪`, `f ∈ 𝒪⟦y⟧`
  has order at least `n` and its coefficient of `X ^ n` is a unit of `𝒪`, its reduced order is `n`.

## Provenance

Adapted from `New.CMLattice.reducedOrder`, `New.CMLattice.reducedOrder_subst_translatedY`,
`New.CMLattice.reducedOrder_mul`, `New.CMLattice.reducedOrder_subst`,
`New.CMLattice.reducedOrder_aeval_translatedX_le`,
`New.CMLattice.reducedOrder_eq_of_norm_coeff_eq_one` and `New.CMLattice.reducedOrder_rescale` in
`src/Lib/CM/FormalGroup/InseparableDegree.lean` of leanprover-community/riemann-hypothesis
(commit `bc0e48a9c6`, Apache 2.0, Copyright 2026 Anthropic, PBC), which descends from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0). They are generalized here from the valuation ring
of `ℂ_[p]` and the series `y` of a CM lattice to any local subring of a ring without zero divisors
and any nonzero series without constant term.
-/

public section

namespace PowerSeries

variable {K : Type*} [CommRing K] {𝒪 : Subring K} [IsLocalRing 𝒪] {y : K⟦X⟧}

variable (𝒪 y) in
/-- The **reduced order** of `f = g (y)` in `𝒪⟦y⟧`, for a local subring `𝒪`: the order of the
reduction of `g ∈ 𝒪⟦X⟧` to the residue field of `𝒪`. The representative `g` is unique when `K`
has no zero divisors, `constantCoeff y = 0` and `y ≠ 0` (`PowerSeries.subst_map_subtype_injective`),
and `PowerSeries.substReducedOrder_map_subtype_subst` computes the value on `g (y)`; for `f` outside
`𝒪⟦y⟧` the value is not specified. -/
noncomputable def substReducedOrder (f : K⟦X⟧) : ℕ∞ :=
  (PowerSeries.map (IsLocalRing.residue 𝒪)
    (Function.invFun (fun g : 𝒪⟦X⟧ ↦ (g.map 𝒪.subtype).subst y) f)).order

variable [NoZeroDivisors K]

/-- The reduced order of `g (y)` is the order of the reduction of `g` to the residue field. -/
@[simp]
theorem substReducedOrder_map_subtype_subst (hy₀ : constantCoeff y = 0) (hy : y ≠ 0)
    (g : 𝒪⟦X⟧) :
    substReducedOrder 𝒪 y ((g.map 𝒪.subtype).subst y) =
      (g.map (IsLocalRing.residue 𝒪)).order := by
  rw [substReducedOrder, Function.leftInverse_invFun (subst_map_subtype_injective hy₀ hy) g]

/-- Reduced orders add under products in `𝒪⟦y⟧`. -/
theorem substReducedOrder_mul (hy₀ : constantCoeff y = 0) (hy : y ≠ 0) {f g : K⟦X⟧}
    (hf : f ∈ substSubring 𝒪 y hy₀) (hg : g ∈ substSubring 𝒪 y hy₀) :
    substReducedOrder 𝒪 y (f * g) = substReducedOrder 𝒪 y f + substReducedOrder 𝒪 y g := by
  obtain ⟨u, rfl⟩ := mem_substSubring_iff.1 hf
  obtain ⟨v, rfl⟩ := mem_substSubring_iff.1 hg
  rw [← subst_mul (HasSubst.of_constantCoeff_zero' hy₀), ← map_mul,
    substReducedOrder_map_subtype_subst hy₀ hy, substReducedOrder_map_subtype_subst hy₀ hy,
    substReducedOrder_map_subtype_subst hy₀ hy, map_mul, order_mul]

/-- For `T ∈ 𝒪⟦y⟧` without constant term and `g ∈ 𝒪⟦X⟧`, the reduced order of `g (T)` is the
reduced order of `T` times the order of the reduction of `g`. -/
theorem substReducedOrder_subst (hy₀ : constantCoeff y = 0) (hy : y ≠ 0) {T : K⟦X⟧}
    (hT : T ∈ substSubring 𝒪 y hy₀) (hT₀ : constantCoeff T = 0) (g : 𝒪⟦X⟧) :
    substReducedOrder 𝒪 y ((g.map 𝒪.subtype).subst T) =
      substReducedOrder 𝒪 y T * (g.map (IsLocalRing.residue 𝒪)).order := by
  obtain ⟨u, rfl⟩ := mem_substSubring_iff.1 hT
  have hu₀ : constantCoeff u = 0 :=
    Subtype.val_injective ((constantCoeff_map_subtype_subst hy₀ u).symm.trans hT₀)
  have hu : HasSubst u := .of_constantCoeff_zero' hu₀
  have huK : HasSubst (u.map 𝒪.subtype) :=
    .of_constantCoeff_zero' (by rw [constantCoeff_map, hu₀, map_zero])
  -- `g (u (y)) = (g (u)) (y)`, and reduction commutes with substitution.
  have hmap : PowerSeries.map 𝒪.subtype (g.subst u) =
      (g.map 𝒪.subtype).subst (u.map 𝒪.subtype) :=
    map_subst hu g
  have hres : PowerSeries.map (IsLocalRing.residue 𝒪) (g.subst u) =
      (g.map (IsLocalRing.residue 𝒪)).subst (u.map (IsLocalRing.residue 𝒪)) :=
    map_subst hu g
  rw [← subst_comp_subst_apply huK (HasSubst.of_constantCoeff_zero' hy₀), ← hmap,
    substReducedOrder_map_subtype_subst hy₀ hy, substReducedOrder_map_subtype_subst hy₀ hy, hres,
    order_subst (by rw [constantCoeff_map, hu₀, map_zero])]

/-- For `T ∈ 𝒪⟦y⟧` without constant term and a polynomial `P` with coefficients in `𝒪` whose
coefficient of degree `i` is a unit of `𝒪`, the reduced order of `P (T)` is at most the reduced
order of `T` times `i`. -/
theorem substReducedOrder_aeval_le (hy₀ : constantCoeff y = 0) (hy : y ≠ 0) {T : K⟦X⟧}
    (hT : T ∈ substSubring 𝒪 y hy₀) (hT₀ : constantCoeff T = 0) {P : Polynomial K}
    (hP : ∀ j, P.coeff j ∈ 𝒪) {i : ℕ} (hi : IsUnit (⟨P.coeff i, hP i⟩ : 𝒪)) :
    substReducedOrder 𝒪 y (Polynomial.aeval T P) ≤ substReducedOrder 𝒪 y T * i := by
  have hP' (j : ℕ) : coeff j (P : K⟦X⟧) ∈ 𝒪 := by simpa using hP j
  rw [← subst_coe (HasSubst.of_constantCoeff_zero' hT₀), ← map_toSubring (P : K⟦X⟧) 𝒪 hP',
    substReducedOrder_subst hy₀ hy hT hT₀]
  gcongr
  refine order_le i ?_
  have h_coeff : coeff i ((P : K⟦X⟧).toSubring 𝒪 hP') = ⟨P.coeff i, hP i⟩ :=
    Subtype.ext (by simp)
  rw [coeff_map, h_coeff]
  exact (hi.map (IsLocalRing.residue 𝒪)).ne_zero

/-- If `y (a X) ∈ 𝒪⟦y⟧`, then for `f ∈ 𝒪⟦y⟧` the reduced order of `f (a X)` is the reduced order
of `f` times that of `y (a X)`. -/
theorem substReducedOrder_rescale (hy₀ : constantCoeff y = 0) (hy : y ≠ 0) {a : K}
    (ha : y.rescale a ∈ substSubring 𝒪 y hy₀) {f : K⟦X⟧} (hf : f ∈ substSubring 𝒪 y hy₀) :
    substReducedOrder 𝒪 y (f.rescale a) =
      substReducedOrder 𝒪 y f * substReducedOrder 𝒪 y (y.rescale a) := by
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  rw [rescale_subst (HasSubst.of_constantCoeff_zero' hy₀),
    substReducedOrder_subst hy₀ hy ha (by rw [constantCoeff_rescale, hy₀]) g,
    substReducedOrder_map_subtype_subst hy₀ hy, mul_comm]

/-- If `coeff 1 y` is a unit of `𝒪` and `f ∈ 𝒪⟦y⟧` has order at least `n` with coefficient of
`X ^ n` a unit of `𝒪`, then the reduced order of `f` is `n`. -/
theorem substReducedOrder_eq_of_coeff_eq_unit (hy₀ : constantCoeff y = 0) {v : 𝒪ˣ}
    (hy₁ : coeff 1 y = (v : 𝒪)) {f : K⟦X⟧} (hf : f ∈ substSubring 𝒪 y hy₀) {n : ℕ}
    (hn : (n : ℕ∞) ≤ f.order) {u : 𝒪ˣ} (hu : (u : K) = coeff n f) :
    substReducedOrder 𝒪 y f = n := by
  have hv : ((v : 𝒪) : K) ≠ 0 := by simp
  have hy : y ≠ 0 := fun h ↦ hv (by simp [← hy₁, h])
  have hy_order : y.order = 1 := order_eq_one_iff.2 ⟨hy₁ ▸ hv, hy₀⟩
  obtain ⟨g, rfl⟩ := mem_substSubring_iff.1 hf
  -- Substituting `y = v X + ⋯` keeps the order and scales the coefficient of `X ^ n` by `v ^ n`.
  rw [order_subst hy₀, hy_order, one_mul] at hn
  have hcoeff := coeff_subst_eq_mul_pow hy₀ hn
  rw [hy₁, coeff_map, Algebra.algebraMap_self_apply, Subring.coe_subtype] at hcoeff
  have hgu : coeff n g * (v : 𝒪) ^ n = u :=
    Subtype.val_injective (by rw [Subring.coe_mul, SubmonoidClass.coe_pow, ← hcoeff, hu])
  have hg : IsUnit (coeff n g) := isUnit_of_mul_isUnit_left (hgu ▸ u.isUnit)
  rw [substReducedOrder_map_subtype_subst hy₀ hy]
  refine le_antisymm (order_le n ?_) ?_
  · rw [coeff_map]
    exact (hg.map (IsLocalRing.residue 𝒪)).ne_zero
  · exact (hn.trans_eq (order_map_of_injective (φ := 𝒪.subtype) Subtype.val_injective g)).trans
      (le_order_map _)

end PowerSeries
