/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Valuation.Integers

/-!
# Congruence-class indicator idempotents in valuation-integer subalgebras

Let `v : Valuation K Γ₀` be a valuation on a field `K` with ring of integers `v.integer`, let `X`
be a finite type, and let `𝕋 : Subalgebra v.integer (X → K)` be a `v.integer`-subalgebra of
`K`-valued functions on `X`. Given a family of functions `f : ι → X → K` lying in `𝕋` whose values
are all integral (`v (f i x) ≤ 1`), and any target tuple `c : ι → K`, there exists an idempotent
element `A : 𝕋` that equals `1` on the congruence class `{x | ∀ i, v (f i x - c i) < 1}` and `0`
outside it.

This is an explicit construction of the idempotent attached to a congruence class (a concrete
instance of the decomposition of a finite algebra over a henselian local ring into a product of
local rings): for each non-congruent `x'`, one picks an index `i` with `1 ≤ v (f i x' - c i)` and
forms `f i x' - f i ∈ 𝕋`; their product `sepProd` vanishes outside the congruence class and has
valuation `≥ 1` on it, so `1 - ∏ y, (1 - (sepProd y)⁻¹ • sepProd)` is the desired indicator
idempotent in `𝕋`.

## Main results

* `TauCeti.Valuation.exists_indicator_of_forall_mem_subalgebra`: existence of the congruence-class
  indicator idempotent in `𝕋`.

## Provenance

Adapted from `New.Patching.BaseLevel.exists_indicator_isCongruent` in
`grh/src/New/Congruences/FirstOrder/TiedTraces.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `PadicAlgCl ℓ` and characteristic
polynomial coefficients of Galois representations to an arbitrary field valuation `v : Valuation K
Γ₀` and an arbitrary family of integral functions in a `v.integer`-subalgebra of `X → K`.
-/

public section

namespace TauCeti.Valuation

/-- **Congruence-class indicator idempotent.** Let `v : Valuation K Γ₀` be a valuation on a field
`K`, let `X` be a finite type, and let `𝕋 : Subalgebra v.integer (X → K)`. Given a family
`f : ι → X → K` in `𝕋` taking values in `v.integer` and a target `c : ι → K`, there exists an
idempotent `A : 𝕋` that evaluates to `1` on every `x : X` satisfying `∀ i, v (f i x - c i) < 1`
and to `0` on all other `x : X`. -/
theorem exists_indicator_of_forall_mem_subalgebra
    {K Γ₀ X ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Finite X]
    (v : Valuation K Γ₀) (𝕋 : Subalgebra v.integer (X → K))
    {f : ι → X → K} (hf : ∀ i, f i ∈ 𝕋) (hint : ∀ i x, v (f i x) ≤ 1) (c : ι → K) :
    ∃ A : 𝕋, IsIdempotentElem A ∧
      (∀ x : X, (∀ i, v (f i x - c i) < 1) → A.val x = 1) ∧
      (∀ x : X, ¬(∀ i, v (f i x - c i) < 1) → A.val x = 0) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  let Cong := {x : X // ∀ i, v (f i x - c i) < 1}
  let NonCong := {x : X // ¬∀ i, v (f i x - c i) < 1}
  -- For each non-congruent `x'`, build an element of `𝕋` vanishing at `x'` with valuation `≥ 1`
  -- on the entire congruence class.
  have hsep (x' : NonCong) :
      ∃ u : 𝕋, u.val x'.val = 0 ∧ ∀ x : X, (∀ i, v (f i x - c i) < 1) → 1 ≤ v (u.val x) := by
    obtain ⟨i, hfar⟩ : ∃ i, 1 ≤ v (f i x'.val - c i) := by
      simpa only [not_forall, not_lt] using x'.property
    let b : v.integer := ⟨f i x'.val, hint i x'.val⟩
    let u : 𝕋 := algebraMap v.integer 𝕋 b - ⟨f i, hf i⟩
    refine ⟨u, sub_self _, fun x hx ↦ ?_⟩
    by_contra! hlt
    refine (not_lt_of_ge hfar) ?_
    have hsplit : f i x'.val - c i = (f i x'.val - f i x) + (f i x - c i) := by ring
    rw [hsplit]
    exact (v.map_add _ _).trans_lt (max_lt hlt (hx i))
  choose u hu_zero hu_unit using hsep
  let sepProd : 𝕋 := ∏ x' : NonCong, u x'
  have hsep_apply (x : X) : sepProd.val x = ∏ x' : NonCong, (u x').val x := by
    simp [sepProd, Finset.prod_apply]
  have hzero (x : X) (hx : ¬∀ i, v (f i x - c i) < 1) : sepProd.val x = 0 := by
    rw [hsep_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨x, hx⟩ : NonCong)) (hu_zero ⟨x, hx⟩)
  have hunit (x : X) (hx : ∀ i, v (f i x - c i) < 1) : 1 ≤ v (sepProd.val x) := by
    rw [hsep_apply, map_prod]
    exact Finset.one_le_prod fun x' _ ↦ hu_unit x' x hx
  let inv (y : Cong) : v.integer :=
    ⟨(sepProd.val y.val)⁻¹, (Valuation.mem_integer_iff v _).2 (by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (hunit y.val y.property))⟩
  let A : 𝕋 := 1 - ∏ y : Cong, (1 - inv y • sepProd)
  have hA_apply (x : X) :
      A.val x = 1 - ∏ y : Cong, (1 - (sepProd.val y.val)⁻¹ * sepProd.val x) := by
    simp [A, inv, Finset.prod_apply, Algebra.smul_def]
    rfl
  have hA_one (x : X) (hx : ∀ i, v (f i x - c i) < 1) : A.val x = 1 := by
    have hne : sepProd.val x ≠ 0 := by
      intro h0
      have h1 : (1 : Γ₀) ≤ 0 := by simpa [h0] using hunit x hx
      exact not_lt_of_ge h1 zero_lt_one
    rw [hA_apply, Finset.prod_eq_zero (Finset.mem_univ (⟨x, hx⟩ : Cong)), sub_zero]
    simp [inv_mul_cancel₀ hne]
  have hA_zero (x : X) (hx : ¬∀ i, v (f i x - c i) < 1) : A.val x = 0 := by
    simp [hA_apply, hzero x hx]
  refine ⟨A, ?_, hA_one, hA_zero⟩
  apply Subtype.ext
  funext x
  by_cases hx : ∀ i, v (f i x - c i) < 1
  · simp [hA_one x hx]
  · simp [hA_zero x hx]

end TauCeti.Valuation
