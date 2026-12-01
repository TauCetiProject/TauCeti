/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.RingTheory.MvPowerSeries.Frobenius
public import TauCeti.RingTheory.Splinter.Basic

import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.LinearAlgebra.Dual.DoubleDual
import TauCeti.RingTheory.LocalRing.CoefficientField
import TauCeti.RingTheory.LocalRing.Frobenius
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Frobenius
import TauCeti.RingTheory.RegularLocalRing.Kunz
import TauCeti.RingTheory.RegularLocalRing.MvPowerSeries
import TauCeti.RingTheory.SplitAlgebra.Endomorphism

/-!
# Splinters in characteristic `p` through Frobenius

Let `R` be a Noetherian local ring of prime characteristic `p` which is free over its Frobenius
`x ↦ x ^ p`. Then `R` is a splinter (`TauCeti.Splinter.of_free_frobenius`): every finite
`R`-algebra `S` with injective structure map has an `R`-linear retraction `S → R` of its unit
map. This is the direct summand theorem in characteristic `p` for such rings, and the proof is
Hochster's.

* A finite algebra `S` with injective structure map over a domain has an `R`-linear functional
  `S → R` that is nonzero at `1` (`TauCeti.exists_linearMap_map_one_ne_zero_of_injective`).
* By Krull's intersection theorem the Frobenius powers `𝔪^[pʲ]` of the maximal ideal meet in `0`
  (`TauCeti.iInf_map_iterateFrobenius_maximalIdeal_eq_bot`).
* With these two inputs, Hochster's Frobenius criterion
  (`TauCeti.SplitAlgebra.of_ne_zero_of_frobenius`) splits `S`. Freeness of Frobenius implies its
  flatness, so `R` is regular by Kunz's theorem, in particular a reduced Noetherian domain.

Kunz's theorem in the other direction makes Frobenius flat on a regular local ring; it is free
as soon as it is also finite. So every regular local ring of characteristic `p` whose Frobenius is
finite is a splinter (`TauCeti.Splinter.of_finite_frobenius`). Power series in finitely many
variables over a perfect field are free over their Frobenius, with the monomials of exponents
below `p` as a basis, so they are splinters (`TauCeti.MvPowerSeries.splinter`). By the Cohen
structure theorem a complete regular local ring of characteristic `p` with perfect residue field
is such a power series ring, hence a splinter
(`TauCeti.Splinter.of_isAdicComplete_of_perfectRing`).

## Main results

* `TauCeti.Splinter.of_free_frobenius`: a Noetherian local ring of characteristic `p` that is free
  over its Frobenius is a splinter.
* `TauCeti.Splinter.of_finite_frobenius`: a regular local ring of characteristic `p` with finite
  Frobenius is a splinter.
* `TauCeti.MvPowerSeries.splinter`: `k⟦X₁, …, X_n⟧` is a splinter for a perfect field `k` of
  characteristic `p`.
* `TauCeti.Splinter.of_isAdicComplete_of_perfectRing`: a complete regular local ring of
  characteristic `p` with perfect residue field is a splinter.

## References

* M. Hochster, *Contracted ideals from integral extensions of regular rings*, Nagoya Math. J. 51
  (1973), 25–43, §1, Theorem 2.
* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), Annexe A.3,
  Applications.
* B. Bhatt, *Derived splinters in positive characteristic*, Compos. Math. 148 (2012), Example 1.3.
* E. Kunz, *Characterizations of regular local rings of characteristic `p`*, Amer. J. Math. 91
  (1969), 772–784.
-/

public section

open IsLocalRing

namespace TauCeti

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- **The direct summand theorem for rings free over their Frobenius** (Hochster). A Noetherian
local ring of prime characteristic `p` which is free over its Frobenius is a splinter. -/
theorem Splinter.of_free_frobenius [IsLocalRing R] [IsNoetherianRing R]
    (h : (frobenius R p).Free) : Splinter R := by
  have := IsRegularLocalRing.of_flat_frobenius p h.flat
  refine ⟨inferInstance, inferInstance, fun S _ _ _ hinj ↦ ?_⟩
  obtain ⟨l, hl⟩ := exists_linearMap_map_one_ne_zero_of_injective hinj
  have : CharP S p := charP_of_injective_algebraMap hinj p
  exact SplitAlgebra.of_ne_zero_of_frobenius p h
    (iInf_map_iterateFrobenius_maximalIdeal_eq_bot p) (l := l) fun h0 ↦ hl (by simp [h0])

/-- **The direct summand theorem for F-finite regular local rings.** A regular local ring of prime
characteristic `p` whose Frobenius is finite is a splinter. -/
theorem Splinter.of_finite_frobenius [IsRegularLocalRing R] (h : (frobenius R p).Finite) :
    Splinter R :=
  of_free_frobenius p (.of_flat_of_finite (IsRegularLocalRing.flat_frobenius p) h)

/-- **Power series over a perfect field are splinters.** For a perfect field `k` of prime
characteristic `p` and finitely many variables, `k⟦X₁, …, X_n⟧` is a splinter. -/
theorem MvPowerSeries.splinter (k σ : Type*) [Field k] [CharP k p] [PerfectRing k p]
    [Finite σ] : Splinter (MvPowerSeries σ k) :=
  Splinter.of_free_frobenius p (_root_.MvPowerSeries.free_frobenius p)

/-- **The direct summand theorem for complete regular local rings with perfect residue field.** A
complete regular local ring of prime characteristic `p` whose residue field is perfect is a
splinter. By the Cohen structure theorem it is a power series ring over its residue field. -/
theorem Splinter.of_isAdicComplete_of_perfectRing [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [PerfectRing (ResidueField R) p] : Splinter R := by
  let := ZMod.algebra R p
  obtain ⟨-, -, φ, hφ, -, -⟩ := exists_surjective_mvPowerSeries_spanFinrank (ZMod p) R
    (maximalIdeal R).fg_of_isNoetherianRing
  have : CharP (ResidueField R) p := charP_of_ringHom_of_prime (residue R) p
  -- The Cohen presentation `φ` is injective: a nonzero kernel would make the dimension of `R`
  -- smaller than that of the power series ring, which is at most `spanFinrank 𝔪 = dim R`.
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hlt := ringKrullDim_succ_le_of_surjective φ hφ (mem_nonZeroDivisors_of_ne_zero hx0) hx
    have hle := MvPowerSeries.ringKrullDim_le_natCard (ResidueField R)
      (Fin (maximalIdeal R).spanFinrank)
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at hlt
    rw [Nat.card_fin] at hle
    have := hlt.trans hle
    norm_cast at this
    omega
  exact (MvPowerSeries.splinter p _ _).of_ringEquiv (RingEquiv.ofBijective φ ⟨hinj, hφ⟩)

end TauCeti
