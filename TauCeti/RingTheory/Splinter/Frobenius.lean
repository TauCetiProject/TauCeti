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
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Algebraize
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.LinearAlgebra.Dual.DoubleDual
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.KrullDimension.PowerSeries
import TauCeti.RingTheory.LocalRing.CoefficientField
import TauCeti.RingTheory.LocalRing.Frobenius.Basic
import TauCeti.RingTheory.MvPowerSeries.FaithfullyFlat
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.Kunz
import TauCeti.RingTheory.RegularLocalRing.MvPowerSeries
import TauCeti.RingTheory.Splinter.Descent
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

Power series in finitely many variables over a perfect field are free over their Frobenius, with
the monomials of exponents below `p` as a basis, so they are splinters. Over an arbitrary field `k`
of characteristic `p`, extending the coefficients to an algebraic closure `K` of `k` is faithfully
flat (`RingHom.faithfullyFlat_mvPowerSeries_map`), and being a splinter descends along faithfully
flat maps (`TauCeti.Splinter.of_faithfullyFlat`). So `k⟦X₁, …, X_n⟧` is a splinter
(`TauCeti.MvPowerSeries.splinter`). By the Cohen structure theorem every complete regular local
ring of characteristic `p` is such a power series ring, hence a splinter.

A regular local ring is faithfully flat under its completion, which is again regular, so every
regular local ring of characteristic `p` is a splinter (`TauCeti.Splinter.of_isRegularLocalRing`).
Being a splinter is detected at maximal ideals (`TauCeti.Splinter.of_localization_maximal`), which
gives the **direct summand theorem in characteristic `p`**: every noetherian regular ring of
characteristic `p` is a splinter (`TauCeti.Splinter.of_isRegularRing`). The perfect residue field
needed by Frobenius is reached by a faithfully flat extension of the complete ring, which is the
completion and residue field reduction of André and Bhatt in this case.

## Main results

* `TauCeti.Splinter.of_free_frobenius`: a Noetherian local ring of characteristic `p` that is free
  over its Frobenius is a splinter.
* `TauCeti.MvPowerSeries.splinter`: `k⟦X₁, …, X_n⟧` is a splinter for a field `k` of
  characteristic `p`.
* `TauCeti.Splinter.of_isRegularLocalRing`: a regular local ring of characteristic `p` is a
  splinter.
* `TauCeti.Splinter.of_isRegularRing`: **the direct summand theorem in characteristic `p`**, every
  noetherian regular ring of characteristic `p` is a splinter.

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

/-- **Power series over a field of characteristic `p` are splinters.** For a field `k` of prime
characteristic `p` and finitely many variables, `k⟦X₁, …, X_n⟧` is a splinter. Over an algebraic
closure `K` of `k` the power series ring is free over its Frobenius, and `k⟦X₁, …, X_n⟧` is
faithfully flat under it. -/
theorem MvPowerSeries.splinter (k σ : Type*) [Field k] [CharP k p] [Finite σ] :
    Splinter (MvPowerSeries σ k) := by
  let K := AlgebraicClosure k
  have hK : Splinter (MvPowerSeries σ K) :=
    Splinter.of_free_frobenius p (_root_.MvPowerSeries.free_frobenius p)
  have hf := RingHom.faithfullyFlat_mvPowerSeries_map (σ := σ) (algebraMap k K)
  algebraize [_root_.MvPowerSeries.map (σ := σ) (algebraMap k K)]
  exact Splinter.of_faithfullyFlat _ hK

include p in
/-- A complete regular local ring of prime characteristic `p` is a splinter. By the Cohen structure
theorem it is a power series ring over its residue field. -/
private theorem Splinter.of_isAdicComplete [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] : Splinter R := by
  let := ZMod.algebra R p
  obtain ⟨-, -, φ, hφ, -, -⟩ := exists_surjective_mvPowerSeries_spanFinrank (ZMod p) R
    (maximalIdeal R).fg_of_isNoetherianRing
  have : CharP (ResidueField R) p := charP_of_ringHom_of_prime (residue R) p
  -- The Cohen presentation `φ` is injective: a nonzero kernel would make the dimension of `R`
  -- smaller than that of the power series ring, which is `spanFinrank 𝔪 = dim R`.
  have hinj : Function.Injective φ :=
    (RingHom.injective_iff_ringKrullDim_le_of_surjective φ hφ).2 <| by
      simp [MvPowerSeries.ringKrullDim_of_isNoetherianRing_of_finite,
        IsRegularLocalRing.spanFinrank_maximalIdeal]
  exact (MvPowerSeries.splinter p _ _).of_ringEquiv (RingEquiv.ofBijective φ ⟨hinj, hφ⟩)

include p in
/-- **The direct summand theorem for regular local rings of characteristic `p`.** A regular local
ring of prime characteristic `p` is a splinter: its completion is a complete regular local ring,
and faithfully flat over it. -/
theorem Splinter.of_isRegularLocalRing [IsRegularLocalRing R] : Splinter R := by
  let Rc := AdicCompletion (maximalIdeal R) R
  have : Module.FaithfullyFlat R Rc := .of_flat_of_isLocalHom
  have : CharP Rc p := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R Rc) p
  exact of_faithfullyFlat Rc (of_isAdicComplete p)

include p in
/-- **The direct summand theorem in characteristic `p`.** Every noetherian regular ring of prime
characteristic `p` is a splinter: every finite algebra with injective structure map has a linear
retraction of its unit map. -/
theorem Splinter.of_isRegularRing [IsRegularRing R] : Splinter R :=
  of_localization_maximal fun m _ ↦
    have : CharP (Localization.AtPrime m) p :=
      charP_of_ringHom_of_prime (algebraMap R (Localization.AtPrime m)) p
    of_isRegularLocalRing p

end TauCeti
