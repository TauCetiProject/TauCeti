/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Tactic.Algebraize
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.KrullDimension.PowerSeries
import TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
import TauCeti.RingTheory.RegularLocalRing.MvPowerSeries

/-!
# Extending the coefficient field of a power series ring

For a field extension `K` of `k` and finitely many variables, the coefficientwise map
`k⟦X₁, …, Xₙ⟧ → K⟦X₁, …, Xₙ⟧` is faithfully flat (`RingHom.faithfullyFlat_mvPowerSeries_map`).
It is a local homomorphism of regular local rings that sends the variables, which generate the
maximal ideal of `k⟦X₁, …, Xₙ⟧`, to the variables of `K⟦X₁, …, Xₙ⟧`. These form a regular system
of parameters of `K⟦X₁, …, Xₙ⟧`, hence a regular sequence, and the local criterion for flatness
along a regular sequence (`Module.Flat.of_isWeaklyRegular_map_algebraMap`) gives flatness.

When `K` is infinite over `k`, the ring `K⟦X₁, …, Xₙ⟧` is not the base change
`K ⊗[k] k⟦X₁, …, Xₙ⟧`, so flatness does not follow from base change. Through the Cohen
structure theorem, this map lets one enlarge the residue field of a complete regular local ring
containing a field, for instance to a perfect field, while staying faithfully flat, complete and
regular.

## Main results

* `RingHom.faithfullyFlat_mvPowerSeries_map`: for a field homomorphism `f : k →+* K` and finitely
  many variables, `MvPowerSeries.map f` is faithfully flat.

## References

* [Stacks Project, Lemma 10.99.3](https://stacks.math.columbia.edu/tag/00MF), flatness along a
  regular sequence.
-/

public section

open IsLocalRing RingTheory.Sequence

namespace RingHom

open MvPowerSeries

variable {σ k K : Type*} [_root_.Finite σ] [Field k] [Field K]

/-- **Extending the coefficient field of a power series ring is faithfully flat.** For a field
homomorphism `f : k →+* K` and finitely many variables, the coefficientwise map
`k⟦X₁, …, Xₙ⟧ → K⟦X₁, …, Xₙ⟧` is faithfully flat. -/
theorem faithfullyFlat_mvPowerSeries_map (f : k →+* K) : (map (σ := σ) f).FaithfullyFlat := by
  algebraize [map (σ := σ) f]
  cases nonempty_fintype σ
  -- The variables generate the maximal ideal of `k⟦X⟧` and map to the variables of `K⟦X⟧`.
  let l : List σ := Finset.univ.toList
  have hl : ∀ i, i ∈ l := fun i ↦ Finset.mem_toList.mpr (Finset.mem_univ i)
  have hspan : Ideal.ofList (l.map X) = maximalIdeal (MvPowerSeries σ k) := by
    rw [maximalIdeal_eq_span_range_X, Ideal.ofList]
    congr 1
    ext
    simp [hl]
  -- In the regular local ring `K⟦X⟧` of dimension `n`, the `n` variables form a regular sequence.
  have hcard : Nat.card σ ≤ (maximalIdeal (MvPowerSeries σ K)).spanFinrank := by
    have h := IsRegularLocalRing.spanFinrank_maximalIdeal (R := MvPowerSeries σ K)
    rw [TauCeti.MvPowerSeries.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add] at h
    exact_mod_cast h.ge
  have hreg : IsWeaklyRegular (MvPowerSeries σ K)
      ((l.map X).map (algebraMap (MvPowerSeries σ k) (MvPowerSeries σ K))) := by
    rw [List.map_map]
    convert (TauCeti.IsRegularLocalRing.isRegular_map_of_span_range_eq_maximalIdeal
      maximalIdeal_eq_span_range_X.symm hcard (Finset.nodup_toList _)).toIsWeaklyRegular using 2
    funext i
    exact map_X f i
  have : IsLocalHom (algebraMap (MvPowerSeries σ k) (MvPowerSeries σ K)) := map.isLocalHom f
  have := Module.Flat.of_isWeaklyRegular_map_algebraMap hspan hreg
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr .of_flat_of_isLocalHom

end RingHom
