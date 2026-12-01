/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.PeriodicPts.PeriodicPair
public import TauCeti.RingTheory.NovikovSeries.OrbitZeta.Basic

/-!
# The orbit logarithm as a sum over fixed points

Let `f : α → α` be a map and let `x i` be points of least periods `d i > 0`, one on each periodic
orbit of `f`. A *fixed-point labelling* assigns to every pair `(n, y)` with `n > 0` and
`f^[n] y = y` an exponent `c (n, y)` and an integer sign `s (n, y)`. Suppose that the labelling is
compatible with the orbits: the `k`-fold iterate of the orbit of `x i`, read at any of its points
`f^[j] (x i)`, has exponent `k • γ i` and sign `ε i k`. Then the orbit logarithm
(`TauCeti.NovikovSeries.orbitLog`) of the classes `γ i` with the signs `ε` is the fixed-point sum

`∑_{n > 0} ∑_{f^[n] y = y} s (n, y) / n · e^(c (n, y))`

(`TauCeti.NovikovSeries.hasSum_single_div_orbitLog`). Indeed the pairs `(n, y)` are the pairs
`(d i * k, f^[j] (x i))` with `k ≥ 1` and `j < d i`, each exactly once
(`Function.periodicPairEquiv`), and the `d i` points of the `i`-th orbit together contribute
`d i / (d i * k) = 1 / k` (`TauCeti.NovikovSeries.hasSum_orbitLog_sigma_fin`).

The exponents may be the homology classes of the closed orbits of a suspension flow, as for the
mapping tori of `TauCeti.SmoothMappingTorus.hasSum_single_sign_det_div_orbitLog`, or any finer or
coarser labels of the periodic points that multiply along covers, such as the torsion labels of
the periodic points of a linear map of a torus (`Matrix.torsionLabel`).

## Main results

* `TauCeti.NovikovSeries.hasSum_single_div_orbitLog`: the fixed-point terms of an orbit-compatible
  labelling sum to the orbit logarithm.

## References

* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), Section 2.
-/

public section

noncomputable section

open Filter Function

namespace TauCeti.NovikovSeries

variable {α ι H : Type*} [AddCommMonoid H] {N : H →+ ℝ} {f : α → α} {x : ι → α} {d : ι → ℕ}
  {γ : ι → H} (K : Type*) [CommRing K] [Algebra ℚ K]

/-- **The fixed points of the iterates sum to the orbit logarithm.** Let `x i` be points of least
periods `d i > 0` such that every periodic point of `f` lies on the orbit of exactly one `x i`, and
let `γ i` be exponents of positive period, only finitely many below each cutoff. Label each pair
`(n, y)` with `n > 0` and `f^[n] y = y` by an exponent `c (n, y)` and a sign `s (n, y)`, such that
the pair `(d i * k, f^[j] (x i))` has exponent `k • γ i` and sign `ε i k` for `k ≥ 1`. Then the
terms `s (n, y) / n · e^(c (n, y))` sum to the orbit logarithm of the classes `γ i` with the signs
`ε`. -/
theorem hasSum_single_div_orbitLog (hmin : ∀ i, minimalPeriod f (x i) = d i) (hd : ∀ i, 0 < d i)
    (hrep : ∀ y ∈ periodicPts f, ∃! i, ∃ j, f^[j] (x i) = y) (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i ↦ N (γ i)) cofinite atTop)
    (c : {q : ℕ × α // 0 < q.1 ∧ IsPeriodicPt f q.1 q.2} → H)
    (s : {q : ℕ × α // 0 < q.1 ∧ IsPeriodicPt f q.1 q.2} → ℤ) (ε : ι → ℕ → ℤ)
    (hc : ∀ i k j h, c ⟨(d i * (k + 1), f^[j] (x i)), h⟩ = (k + 1) • γ i)
    (hs : ∀ i k j h, s ⟨(d i * (k + 1), f^[j] (x i)), h⟩ = ε i (k + 1)) :
    HasSum (fun q ↦ single (c q) (algebraMap ℚ K ((s q : ℚ) / q.val.1)) :
        {q : ℕ × α // 0 < q.1 ∧ IsPeriodicPt f q.1 q.2} → NovikovSeries K H N)
      (orbitLog K N γ ε) := by
  rw [← (periodicPairEquiv hmin hd hrep).hasSum_iff]
  convert hasSum_orbitLog_sigma_fin (K := K) hpos hfin ε fun i ↦ (hd i).ne' using 2 with q
  obtain ⟨⟨i, k⟩, j⟩ := q
  -- The pair `(n, y)` is `(d i * (k + 1), f^[j] (x i))`, with exponent `(k + 1) • γ i` and sign
  -- `ε i (k + 1)`.
  have hcoe := coe_periodicPairEquiv_apply hmin hd hrep ⟨(i, k), j⟩
  have hq : periodicPairEquiv hmin hd hrep ⟨(i, k), j⟩ = ⟨(d i * (k + 1), f^[j] (x i)),
      hcoe ▸ (periodicPairEquiv hmin hd hrep ⟨(i, k), j⟩).property⟩ :=
    Subtype.ext hcoe
  rw [comp_apply, hq, hc, hs, Nat.cast_mul]

end TauCeti.NovikovSeries
