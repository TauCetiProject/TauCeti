/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.NovikovSeries.Topology

/-!
# Invariance up to sign of Novikov series over a connected parameter space

Let `X` be a preconnected space of parameters, `S ⊆ X` a dense set of regular parameters, and
`f : X → ∏ᵢ Nov(Kᵢ, H, N)` a quantity defined at the regular parameters with values in a product
of Novikov rings with the period topology, such as the torsion of a Floer–Novikov complex times
its zeta function, read in the Novikov field components of its total ring of fractions
(`TauCeti.NovikovSeries.splitFractionReduction`). Suppose that near every parameter the regular
parameters fall into finitely many pieces along each of which `f` converges, and that any two of
these limits differ by a factor `ε` with `ε * ε = 1`. At a regular parameter there is a single
piece, and convergence is the cutoff continuity of the torsion
(`TauCeti.NovikovSeries.tendsto_splitFractionReduction_componentwiseParityTorsion`); at an event
the pieces are the two sides, and the factor is the sign of the event identity, as at the death of
a pair of generators
(`TauCeti.NovikovSeries.exists_parityComplexTorsion_mul_orbitZeta_eq_of_cancel_odd`).
Then `f` takes the same value at any two regular parameters, up to such a factor
(`TauCeti.NovikovSeries.exists_mul_self_eq_one_and_eq_mul_of_tendsto_nhdsWithin`).

The events may accumulate, as they do in a generic family of Floer–Novikov complexes, where
finitely many occur below each period cutoff. The argument is therefore not an induction over
the events. Below each cutoff, agreement up to sign spreads along the connected parameter space
(`TauCeti.eq_or_eq_neg_of_forall_exists_mem_nhds`), and a series whose coefficients vanish below
every cutoff is `0`. Nothing about completeness of the coefficients or of a total ring of fractions
is used.

When the components are domains, a factor `ε` with `ε * ε = 1` is a sign in each component, which
may differ from one component to another; the factor relating the values at two regular
parameters is of the same kind. Each component is treated separately by
`TauCeti.IsEnergyFiltration.eq_or_eq_neg_of_tendsto_nhdsWithin`, for the period filtration
(`TauCeti.NovikovSeries.isEnergyFiltration_periodFiltration`).

## Main results

* `TauCeti.NovikovSeries.exists_mul_self_eq_one_and_eq_mul_of_tendsto_nhdsWithin`: a family of
  Novikov series whose limits near every parameter agree up to a factor squaring to `1` takes
  values at any two regular parameters that agree up to such a factor.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  209–244, §3 (invariance of the torsion times the zeta function below each period cutoff).
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311.
-/

public section

open Filter Topology

namespace TauCeti

namespace NovikovSeries

variable {ι : Type*} {K : ι → Type*} [∀ i, Ring (K i)] {H : Type*} [AddMonoid H] {N : H →+ ℝ}
  [∀ i, NoZeroDivisors (NovikovSeries (K i) H N)] {X : Type*} [TopologicalSpace X]

/-- **Invariance up to a square root of `1` over a connected parameter space.** Let `S` be dense
in a preconnected space `X` and `f : X → ∏ᵢ Nov(Kᵢ, H, N)`, each component a domain. Suppose
that near every parameter the points of `S` lie in finitely many pieces `P j`, along each of which
`f` tends to a limit `v j` in the period topology, and that any two limits satisfy
`v j = ε * v k` for some `ε` with `ε * ε = 1`. Then `f b = ε * f a` for some `ε` with
`ε * ε = 1`, for all `a, b ∈ S`. -/
theorem exists_mul_self_eq_one_and_eq_mul_of_tendsto_nhdsWithin [PreconnectedSpace X]
    {S : Set X} (hS : Dense S) {f : X → ∀ i, NovikovSeries (K i) H N}
    (h : ∀ x, ∃ (n : ℕ) (P : Fin n → Set X) (v : Fin n → ∀ i, NovikovSeries (K i) H N),
      (∀ᶠ y in 𝓝 x, y ∈ S → ∃ j, y ∈ P j) ∧ (∀ j, Tendsto f (𝓝[P j] x) (𝓝 (v j))) ∧
        ∀ j k, ∃ ε, ε * ε = 1 ∧ v j = ε * v k)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : ∃ ε, ε * ε = 1 ∧ f b = ε * f a := by
  -- Componentwise, a square root of `1` in a domain is `±1`, so the limits agree up to sign and
  -- the values at `a` and `b` agree up to sign.
  have hi (i : ι) : f b i = f a i ∨ f b i = -f a i := by
    refine isEnergyFiltration_periodFiltration.eq_or_eq_neg_of_tendsto_nhdsWithin hS
      (f := fun x ↦ f x i) (fun x ↦ ?_) ha hb
    obtain ⟨n, P, v, hP, hv, hsign⟩ := h x
    refine ⟨n, P, fun j ↦ v j i, hP, fun j ↦ tendsto_pi_nhds.1 (hv j) i, fun j k ↦ ?_⟩
    obtain ⟨ε, hε, hjk⟩ := hsign j k
    have hjk' : v j i = ε i * v k i := congr_fun hjk i
    beta_reduce
    rw [hjk']
    rcases mul_self_eq_one_iff.1 (congr_fun hε i : ε i * ε i = 1) with hε₁ | hε₁
    · exact Or.inl (by rw [hε₁, one_mul])
    · exact Or.inr (by rw [hε₁, neg_one_mul])
  classical
  refine ⟨fun i ↦ if f b i = f a i then 1 else -1, funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · dsimp only [Pi.mul_apply, Pi.one_apply]
    split_ifs <;> simp
  · dsimp only [Pi.mul_apply]
    split_ifs with hab
    · rw [hab, one_mul]
    · rw [(hi i).resolve_left hab, neg_one_mul]

end NovikovSeries

end TauCeti
