/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.Iwasawa.Char.Ideal

import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.RingTheory.Localization.Ideal
-- Proof-only: the instance `IsNoetherianRing O⟦X⟧` for noetherian `O`.
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.Support.Fiber

/-!
# Coinvariants of positive rank and the characteristic ideal

Let `M` be a finitely generated module over a noetherian domain `A`, and `𝔭` a prime of height one.
The reduction `M ⧸ 𝔭 M` has positive rank over `A ⧸ 𝔭` exactly when either `M` has positive rank
over `A`, or `M` is torsion with characteristic ideal contained in `𝔭`
(`TauCeti.Iwasawa.rank_quotient_smul_top_pos_iff`). Both conditions say that `𝔭` lies in the
support of `M`; the containment may be checked after inverting elements outside `𝔭`
(`TauCeti.Iwasawa.rank_quotient_smul_top_pos_of_map_charIdeal_le`).

For the Iwasawa algebra `Λ = O⟦X⟧`, read in the coordinate `γ = 1 + X`, the prime `(X)` is the
augmentation ideal `(γ - 1)`, the reduction `M ⧸ X M` is the module of coinvariants of `Γ`, and
`Λ ⧸ (X)` is `O`. So the coinvariants of `M` have positive `O`-rank exactly when `M` has positive
`Λ`-rank or `char_Λ(M) ⊆ (X)` (`TauCeti.Iwasawa.rank_quotSMulTop_X_pos_iff`); the containment may
be checked after inverting a nonzero `p ∈ O`
(`TauCeti.Iwasawa.rank_quotSMulTop_X_pos_of_map_charIdeal_le`). So if the characteristic
ideal of a module is divisible by a power series vanishing at `X = 0`, such as a `p`-adic
`L`-function vanishing at the trivial character, its coinvariants have positive `O`-rank.

For instance, let `O` be a discrete valuation ring with uniformizer `p`. Then `Λ ⧸ (X ^ 2)` has
characteristic ideal `(X ^ 2) ⊆ (X)` and coinvariants `O`, and `Λ` itself has positive rank and
coinvariants `O`, while `Λ ⧸ (X - p)` and the finite module `Λ ⧸ (p, X)` have characteristic ideals
`(X - p)` and `Λ`, not contained in `(X)`, and coinvariants `O ⧸ (p)` of rank zero.

## Main results

* `TauCeti.Iwasawa.rank_quotient_smul_top_pos_iff`: `M ⧸ 𝔭 M` has positive rank over `A ⧸ 𝔭` iff
  `M` has positive rank or `char_A(M) ≤ 𝔭`.
* `TauCeti.Iwasawa.rank_quotient_smul_top_pos_of_map_charIdeal_le`: it suffices that `char_A(M)`
  lies in `𝔭` after localizing at a submonoid disjoint from `𝔭`.
* `TauCeti.Iwasawa.rank_quotSMulTop_X_pos_iff`: for `O⟦X⟧`-modules, `M ⧸ X M` has positive
  `O`-rank iff `M` has positive `O⟦X⟧`-rank or `char(M) ≤ (X)`.
* `TauCeti.Iwasawa.rank_quotSMulTop_X_pos_of_map_charIdeal_le`: it suffices that `char(M)` lies in
  `(X)` after inverting a nonzero `p ∈ O`.

## References

* C. Skinner, *A converse to a theorem of Gross, Zagier, and Kolyvagin*, Ann. of Math. 191 (2020),
  329–354, proof of Proposition 2.7.3.
-/

public section

open PowerSeries
open scoped PowerSeries

namespace TauCeti.Iwasawa

section General

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- Let `M` be a finitely generated module over a noetherian domain `A` and `𝔭` a prime of height
one. The reduction `M ⧸ 𝔭 M` has positive rank over `A ⧸ 𝔭` exactly when `M` has positive rank
over `A` or the characteristic ideal of `M` lies in `𝔭`. -/
theorem rank_quotient_smul_top_pos_iff [IsDomain A] [IsNoetherianRing A] [Module.Finite A M]
    {𝔭 : PrimeSpectrum A} (h : 𝔭.asIdeal.height = 1) :
    0 < Module.rank (A ⧸ 𝔭.asIdeal) (M ⧸ 𝔭.asIdeal • (⊤ : Submodule A M)) ↔
      0 < Module.rank A M ∨ charIdeal A M ≤ 𝔭.asIdeal := by
  rw [← Module.mem_support_iff_rank_quotient_smul_top_pos, pos_iff_ne_zero, Ne,
    Module.rank_eq_zero_iff_isTorsion]
  by_cases hM : Module.IsTorsion A M
  · simp [hM, charIdeal_le_iff_mem_support hM h]
  · simp [hM, Module.mem_support_of_not_isTorsion hM]

/-- Let `M` be a finitely generated module over a noetherian domain `A`, `𝔭` a prime of height one
and `B` the localization of `A` at a submonoid disjoint from `𝔭`. If the characteristic ideal of
`M` lies in `𝔭` after extension to `B`, then `M ⧸ 𝔭 M` has positive rank over `A ⧸ 𝔭`. -/
theorem rank_quotient_smul_top_pos_of_map_charIdeal_le [IsDomain A] [IsNoetherianRing A]
    [Module.Finite A M] {𝔭 : PrimeSpectrum A} (h : 𝔭.asIdeal.height = 1) {S : Submonoid A}
    {B : Type*} [CommRing B] [Algebra A B] [IsLocalization S B]
    (hS : Disjoint (S : Set A) 𝔭.asIdeal)
    (hle : (charIdeal A M).map (algebraMap A B) ≤ 𝔭.asIdeal.map (algebraMap A B)) :
    0 < Module.rank (A ⧸ 𝔭.asIdeal) (M ⧸ 𝔭.asIdeal • (⊤ : Submodule A M)) :=
  (rank_quotient_smul_top_pos_iff h).mpr <| .inr <| Ideal.le_comap_map.trans <|
    (Ideal.comap_mono hle).trans (IsLocalization.under_map_of_isPrime_disjoint S B 𝔭.isPrime hS).le

end General

section PowerSeries

variable {O M : Type*} [CommRing O] [AddCommGroup M] [Module O⟦X⟧ M] [Module O M]
  [IsScalarTower O O⟦X⟧ M]

variable [IsDomain O] [IsNoetherianRing O] [Module.Finite O⟦X⟧ M]

/-- Let `O` be a noetherian domain and `M` a finitely generated `O⟦X⟧`-module. The quotient
`M ⧸ X M` has positive `O`-rank exactly when `M` has positive `O⟦X⟧`-rank or the characteristic
ideal of `M` lies in `(X)`. -/
theorem rank_quotSMulTop_X_pos_iff :
    0 < Module.rank O (QuotSMulTop (X : O⟦X⟧) M) ↔
      0 < Module.rank O⟦X⟧ M ∨ charIdeal O⟦X⟧ M ≤ Ideal.span {X} := by
  rw [rank_quotSMulTop_X_eq_rank_quotient]
  exact rank_quotient_smul_top_pos_iff
    (𝔭 := ⟨_, (Ideal.span_singleton_prime X_ne_zero).mpr prime_X⟩) height_span_X

/-- Let `O` be a noetherian domain, `M` a finitely generated `O⟦X⟧`-module and `p ∈ O` nonzero. If
the characteristic ideal of `M` lies in `(X)` after inverting `p`, then `M ⧸ X M` has positive
`O`-rank. -/
theorem rank_quotSMulTop_X_pos_of_map_charIdeal_le {p : O} (hp : p ≠ 0) {B : Type*} [CommRing B]
    [Algebra O⟦X⟧ B] [IsLocalization.Away (C p : O⟦X⟧) B]
    (hle : (charIdeal O⟦X⟧ M).map (algebraMap O⟦X⟧ B) ≤
      (Ideal.span {X}).map (algebraMap O⟦X⟧ B)) :
    0 < Module.rank O (QuotSMulTop (X : O⟦X⟧) M) := by
  rw [rank_quotSMulTop_X_eq_rank_quotient]
  -- No power `C (p ^ n)` of `C p` is divisible by `X`, since its constant coefficient is `p ^ n`.
  have hS : Disjoint (Submonoid.powers (C p) : Set O⟦X⟧) (Ideal.span {(X : O⟦X⟧)} : Set O⟦X⟧) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, X_dvd_iff] at hmem
    simp [hp] at hmem
  exact rank_quotient_smul_top_pos_of_map_charIdeal_le
    (𝔭 := ⟨_, (Ideal.span_singleton_prime X_ne_zero).mpr prime_X⟩) height_span_X hS hle

end PowerSeries

end TauCeti.Iwasawa
