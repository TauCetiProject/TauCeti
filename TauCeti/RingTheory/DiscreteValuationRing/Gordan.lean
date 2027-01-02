/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Algebra.Group.Submonoid.Finiteness
import TauCeti.RingTheory.DiscreteValuationRing.Valuation

/-!
# Gordan's lemma for homomorphisms to the units of a discretely valued field

Let `K` be the fraction field of a discrete valuation ring `R`, and let `Z` be a group, which need
not be commutative. Finitely many homomorphisms `χ i : Z → Kˣ` define the submonoid of the elements
`z` of `Z` with `χ i z ∈ R` for all `i`. It is described by integral linear inequalities on the
valuations of the values `χ i z`. So Gordan's lemma (`MonoidHom.exists_fg_forall_nonneg`) shows that
it is finitely generated up to elements on which finitely many given homomorphisms to `Kˣ`, for
instance the `χ i`, have values in `Rˣ`.

An example is a group `Z` of points of a split torus over `K`, with characters of the torus.

## Main results

* `TauCeti.IsDiscreteValuationRing.exists_fg_forall_mem_range_algebraMap`: Gordan's lemma for
  finitely many homomorphisms to `Kˣ`.
-/

public section

namespace TauCeti.IsDiscreteValuationRing

open _root_.IsDiscreteValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Gordan's lemma for homomorphisms to `Kˣ`.** Let `K` be the fraction field of a discrete
valuation ring `R`, and let `χ i` and `ψ j` be finitely many homomorphisms from a group `Z` to `Kˣ`.
The monoid of the elements `z` with `χ i z ∈ R` for all `i` is finitely generated modulo the
subgroup of the elements on which every `ψ j` has values in `Rˣ`. -/
theorem exists_fg_forall_mem_range_algebraMap {Z ι κ : Type*} [Group Z] [Finite ι] [Finite κ]
    (χ : ι → Z →* Kˣ) (ψ : κ → Z →* Kˣ) :
    ∃ T : Submonoid Z, T.FG ∧ (∀ t ∈ T, ∀ i, (χ i t : K) ∈ (algebraMap R K).range) ∧
      ∀ z, (∀ i, (χ i z : K) ∈ (algebraMap R K).range) → ∃ t ∈ T, ∀ j, ∃ r : Rˣ,
        Units.map (algebraMap R K : R →* K) r = ψ j (t⁻¹ * z) := by
  let v := (maximalIdeal R).valuationOfNeZero (K := K)
  -- The logarithms of the valuations of all `χ i z` and `ψ j z`.
  let V : Z →* Multiplicative (ι ⊕ κ → ℤ) := (MulEquiv.piMultiplicative _).symm.toMonoidHom.comp
    (MonoidHom.pi (Sum.elim (fun i ↦ v.comp (χ i)) fun j ↦ v.comp (ψ j)))
  have hχ (i z) : (V z).toAdd (.inl i) = (v (χ i z)).toAdd := rfl
  have hψ (j z) : (V z).toAdd (.inr j) = (v (ψ j z)).toAdd := rfl
  obtain ⟨T, hT, hTχ, hχT⟩ := V.exists_fg_forall_nonneg
    fun i : ι ↦ -Pi.evalAddMonoidHom (fun _ ↦ ℤ) (Sum.inl i)
  simp only [neg_apply, Pi.evalAddMonoidHom_apply, hχ, neg_nonneg, v,
    toAdd_valuationOfNeZero_nonpos_iff] at hTχ hχT
  refine ⟨T, hT, hTχ, fun z hz ↦ ?_⟩
  obtain ⟨t, ht, htz⟩ := hχT z hz
  refine ⟨t, ht, fun j ↦ valuationOfNeZero_eq_one_iff_exists_units_map.1 ?_⟩
  rw [← toAdd_eq_zero, ← hψ, map_mul, map_inv, htz, inv_mul_cancel, toAdd_one, Pi.zero_apply]

end TauCeti.IsDiscreteValuationRing
