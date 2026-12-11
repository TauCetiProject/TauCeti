/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.DecentBasis.Realization
public import TauCeti.RingTheory.WittVector.FractionRing

/-!
# Newton slopes of isocrystals over Witt vectors

Over the fraction field `K(p, k)` of the Witt vectors of a perfect field `k`, the Frobenius `φ`
preserves the valuation attached to the discrete valuation ring `W(k)`, and `p` is a uniformizer
of it. So the general results on Newton slopes of `TauCeti.RingTheory.Isocrystal.DecentBasis` and
`TauCeti.RingTheory.Isocrystal.DecentBasis.Realization` apply to isocrystals over `K(p, k)`.

## Main results

* `WittVector.hasNewtonSlopes_standardOneDimIsocrystal_iff`: the rank-one isocrystal
  `WittVector.StandardOneDimIsocrystal p k m` has the single Newton slope `m` and no other.
* `WittVector.isNewtonVector_iff_antitone_and_exists_bijective_hasNewtonSlopes`: the Newton
  vectors of height `n` are exactly the decreasing tuples of Newton slopes, with respect to `p`,
  of bijective Frobenius-semilinear maps on `K(p, k) ^ n`.
-/

public section

open scoped Isocrystal

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

/-- Over the fraction field of the Witt vectors of a perfect field, the rank-one isocrystal
`StandardOneDimIsocrystal p k m`, with Frobenius `p ^ m • φ`, has the single Newton slope `m`, and
no other Newton slope. In particular `StandardOneDimIsocrystal p k m` does not have the slope
`1 / 2`. -/
theorem hasNewtonSlopes_standardOneDimIsocrystal_iff (m : ℤ) (s : ℚ) :
    (Isocrystal.frobenius p k (V := StandardOneDimIsocrystal p k m)).toLinearMap.HasNewtonSlopes
      (p : K(p, k)) (fun _ : Fin 1 => s) ↔ s = m := by
  -- Transport the slope `m / 1` of the standard block `D(m, 1)`, which is identified with
  -- `StandardOneDimIsocrystal p k m` by its only coordinate.
  have hm : (Isocrystal.frobenius p k
      (V := StandardOneDimIsocrystal p k m)).toLinearMap.HasNewtonSlopes (p : K(p, k))
        (fun _ : Fin 1 => (m : ℚ)) := by
    have h := TauCeti.hasNewtonSlopes_standardBlockFrobenius
      (σ := FractionRing.frobenius p k) (map_natCast _ p) m 1
    simp only [Nat.cast_one, div_one] at h
    exact h.of_linearEquiv (LinearEquiv.funUnique (Fin 1) K(p, k) K(p, k))
      fun x => TauCeti.standardBlockFrobenius_one_apply_zero_eq_frobenius p k m x
  refine ⟨fun h => ?_, fun h => h ▸ hm⟩
  have hπ := FractionRing.isUniformizer_natCast p k
  have := h.card_filter_eq (FractionRing.valuation_frobenius p k) hπ.ne_zero hπ.val_lt_one.ne
    (map_natCast _ p) hm s
  by_contra hs
  simp [Ne.symm hs] at this

/-- **Newton vectors of isocrystals over Witt vectors.** Over the fraction field `K(p, k)` of the
Witt vectors of a perfect field, a tuple `ν` of rationals of length `n` is a Newton vector exactly
when it is decreasing and is the tuple of Newton slopes, with respect to `p`, of a bijective
Frobenius-semilinear map on `K(p, k) ^ n`, that is, of an isocrystal of height `n`. -/
theorem isNewtonVector_iff_antitone_and_exists_bijective_hasNewtonSlopes {n : ℕ} {ν : Fin n → ℚ} :
    TauCeti.IsNewtonVector ν ↔ Antitone ν ∧
      ∃ Φ : (Fin n → K(p, k)) →ₛₗ[(FractionRing.frobenius p k : K(p, k) →+* K(p, k))]
        (Fin n → K(p, k)), Function.Bijective Φ ∧ Φ.HasNewtonSlopes (p : K(p, k)) ν :=
  TauCeti.isNewtonVector_iff_antitone_and_exists_bijective_hasNewtonSlopes
    (FractionRing.valuation_frobenius p k) (FractionRing.isUniformizer_natCast p k)
    (map_natCast _ p)

end WittVector
