/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Diagonal.Frame
public import TauCeti.RingTheory.DiscreteValuationRing.AlgebraicRatio

/-!
# Divisibility through a diagonal frame over a discrete valuation ring

Let `i : B →+* D` map a semiring `B` to a discrete valuation ring `D` with uniformizer `ξ`, let
`K` be a faithful `D`-algebra, and let `f : B →+ B` be linear over a submonoid `T` and preserve
`ξ ^ m`-divisibility of `i`-images. If `U : Matrix ι ι B` has a frame `i(U) * Y = W * diag d` over
`K` with `W` invertible over `D` and `Y⁻¹` with entries in `D`, each approximated by `i '' T` modulo
every power of `ξ`, then `e ∣ i (U y)` implies `e ∣ i (U (f ∘ y))` for every `e : D`
(`Matrix.dvd_map_mulVec_comp_of_mul_eq_mul_diagonal`).

For `B = B⁺_max`, `D = B_dR⁺`, `f` the extension to `B⁺_max` of a linear map of a chart and the
frame the Hodge frame of an invariant period matrix, this is the stability of `E ^ n`-divisibility
used to build period matrices of crystalline representations.

## Provenance

Adapted from `New.Lift.Chart.IsChartOf.exists_mulVec_extendToBPlus_eq_smul` in
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from https://github.com/lsernau/grh-lean, with the
chart, Galois group and period rings replaced by the properties the proof uses.
-/

public section

open Matrix

namespace Matrix

variable {ι B D K : Type*} [Fintype ι] [DecidableEq ι] [Semiring B]
  [CommRing D] [IsDomain D] [IsDiscreteValuationRing D] [CommRing K] [Algebra D K]

/-- **Divisibility is stable through a frame under `T`-linear maps preserving `ξ`-power
divisibility.** Let `i : B →+* D` map into a discrete valuation ring with uniformizer `ξ`, let
`D → K` be injective, and let `f : B →+ B` be linear over a submonoid `T` and preserve
`ξ ^ m`-divisibility of `i`-images for every `m`. If `i(U) * Y = W * diag d` over `K` with `W`
invertible over `D` and `Y⁻¹ = Z` over `D`, whose entries are approximated by `i '' T` modulo every
power of `ξ`, then for every `e : D`, `e ∣ i (U y)` entrywise implies `e ∣ i (U (f ∘ y))`. -/
theorem dvd_map_mulVec_comp_of_mul_eq_mul_diagonal
    (hK : Function.Injective (algebraMap D K)) (i : B →+* D) {ξ : D}
    (hξ : Irreducible ξ) (T : Submonoid B) (f : B →+ B)
    (hf : ∀ t ∈ T, ∀ x : B, f (t * x) = t * f x)
    (hf_dvd : ∀ (m : ℕ) (x : B), ξ ^ m ∣ i x → ξ ^ m ∣ i (f x))
    {U : Matrix ι ι B} {W : GeneralLinearGroup ι D} {Y : GeneralLinearGroup ι K} {d : ι → K}
    (hU : (U.map i).map (algebraMap D K) * Y.val = W.val.map (algebraMap D K) * diagonal d)
    {Z : Matrix ι ι D} (hZ : Z.map (algebraMap D K) = Y⁻¹.val)
    (ha : ∀ (m : ℕ) (l j : ι), ∃ t ∈ T, ξ ^ m ∣ i t - Z l j)
    {e : D} {y : ι → B} (hy : ∀ l, e ∣ i ((U *ᵥ y) l)) (l : ι) :
    e ∣ i ((U *ᵥ (f ∘ y)) l) := by
  have hdiv (l : ι) : ∑ j, Z l j * i (y j) ∣ ∑ j, Z l j * i (f (y j)) :=
    RingHom.sum_mul_dvd_sum_mul_of_forall_pow_dvd i hξ T f hf hf_dvd Finset.univ (Z l)
      (fun m j _ ↦ ha m l j) y
  choose s hs using hdiv
  have hrow (w : ι → D) (l : ι) :
      (Y⁻¹.val *ᵥ (algebraMap D K ∘ w)) l = algebraMap D K (∑ j, Z l j * w j) := by
    rw [← hZ, ← RingHom.map_mulVec, mulVec_apply_eq_sum]
  have key := dvd_mulVec_apply_of_mul_eq_mul_diagonal hK hU
    (v := i ∘ y) (v' := i ∘ (f ∘ y)) (s := s) (fun l ↦ ?_) (e := e) (fun l ↦ ?_) l
  · rwa [RingHom.map_mulVec]
  · rw [hrow, hrow, Function.comp_def]
    simp only [Function.comp_apply]
    rw [hs l, map_mul, mul_comm]
  · rw [← RingHom.map_mulVec]
    exact hy l

end Matrix
