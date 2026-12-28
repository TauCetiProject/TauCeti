/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RingTheory.Iwasawa.Char.Ideal

import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Ideal
-- Proof-only: the instance `IsNoetherianRing O⟦X⟧` for noetherian `O`.
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.RingTheory.Iwasawa.Char.BaseChange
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

The divisibility may also be checked over a larger coefficient ring `O'`, such as the completed
maximal unramified extension of `O` in which `p`-adic `L`-functions take their coefficients:
either for the characteristic ideal of `M` extended to `O'⟦X⟧[1 / p]`
(`TauCeti.Iwasawa.rank_quotSMulTop_X_pos_of_map_charIdeal_le_of_injective`), or, when `O'⟦X⟧` is
flat over `O⟦X⟧` (`PowerSeries.flat_powerSeries`), for the characteristic ideal of the
coefficient extension `O'⟦X⟧ ⊗ M`
(`TauCeti.Iwasawa.rank_quotSMulTop_X_pos_of_map_charIdeal_baseChange_le`).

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
* `TauCeti.Iwasawa.rank_quotSMulTop_X_pos_of_map_charIdeal_le_of_injective`: it suffices that
  `char(M)` lies in `(X)` after extension to `O'⟦X⟧[1 / p]`, for an injective map `O → O'` of
  domains and a nonzero `p ∈ O'`.
* `TauCeti.Iwasawa.rank_quotSMulTop_X_pos_of_map_charIdeal_baseChange_le`: if `O'⟦X⟧` is flat
  over `O⟦X⟧`, it suffices that `char(O'⟦X⟧ ⊗ M)` lies in `(X)` after inverting `p`.

## References

* C. Skinner, *A converse to a theorem of Gross, Zagier, and Kolyvagin*, Ann. of Math. 191 (2020),
  329–354, proof of Proposition 2.7.3.
-/

public section

open PowerSeries
open scoped PowerSeries TensorProduct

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

/-- Let `O` be a noetherian domain, `M` a finitely generated `O⟦X⟧`-module, `f : O → O'` an
injective map to a domain and `p ∈ O'` nonzero. If the characteristic ideal of `M`, extended along
`O⟦X⟧ → O'⟦X⟧ → O'⟦X⟧[1 / p]`, lies in `(X)`, then `M ⧸ X M` has positive `O`-rank. For instance
`O'` may be the completed maximal unramified extension of `O`, where `p`-adic `L`-functions take
their coefficients. -/
theorem rank_quotSMulTop_X_pos_of_map_charIdeal_le_of_injective {O' : Type*} [CommRing O']
    [IsDomain O'] {f : O →+* O'} (hf : Function.Injective f) {p : O'} (hp : p ≠ 0)
    {B : Type*} [CommRing B] [Algebra O'⟦X⟧ B] [IsLocalization.Away (C p : O'⟦X⟧) B]
    (hle : (charIdeal O⟦X⟧ M).map ((algebraMap O'⟦X⟧ B).comp (map f)) ≤
      (Ideal.span {X}).map (algebraMap O'⟦X⟧ B)) :
    0 < Module.rank O (QuotSMulTop (X : O⟦X⟧) M) := by
  refine rank_quotSMulTop_X_pos_iff.mpr (.inr ?_)
  -- No power `C (p ^ n)` of `C p` is divisible by `X`, since its constant coefficient is `p ^ n`.
  have hS : Disjoint (Submonoid.powers (C p) : Set O'⟦X⟧)
      (Ideal.span {(X : O'⟦X⟧)} : Set O'⟦X⟧) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, X_dvd_iff] at hmem
    simp [hp] at hmem
  have hloc := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (C p)) B
    ((Ideal.span_singleton_prime X_ne_zero).mpr prime_X) hS
  -- A series over `O` is divisible by `X` once its image over `O'` is, as `f` is injective.
  have hcomap : (Ideal.span {(X : O'⟦X⟧)}).comap (map f) = Ideal.span {X} := by
    ext g
    simp [Ideal.mem_span_singleton, X_dvd_iff, map_eq_zero_iff f hf]
  rw [← hcomap, ← hloc, Ideal.under, Ideal.comap_comap]
  exact Ideal.le_comap_map.trans (Ideal.comap_mono hle)

/-- Let `O` be a noetherian domain, `M` a finitely generated `O⟦X⟧`-module and `p ∈ O` nonzero. If
the characteristic ideal of `M` lies in `(X)` after inverting `p`, then `M ⧸ X M` has positive
`O`-rank. -/
theorem rank_quotSMulTop_X_pos_of_map_charIdeal_le {p : O} (hp : p ≠ 0) {B : Type*} [CommRing B]
    [Algebra O⟦X⟧ B] [IsLocalization.Away (C p : O⟦X⟧) B]
    (hle : (charIdeal O⟦X⟧ M).map (algebraMap O⟦X⟧ B) ≤
      (Ideal.span {X}).map (algebraMap O⟦X⟧ B)) :
    0 < Module.rank O (QuotSMulTop (X : O⟦X⟧) M) :=
  rank_quotSMulTop_X_pos_of_map_charIdeal_le_of_injective (f := RingHom.id O) (B := B)
    Function.injective_id hp (by rwa [show map (RingHom.id O) = RingHom.id O⟦X⟧ from
      RingHom.ext (congrFun map_id), RingHom.comp_id])

/-- Let `O → O'` be a map of noetherian domains along which `O'⟦X⟧` is flat over `O⟦X⟧`, both power
series rings being factorial, let `M` be a finitely generated `O⟦X⟧`-module and `p ∈ O'` nonzero.
If the characteristic ideal of the coefficient extension `O'⟦X⟧ ⊗ M` lies in `(X)` after
inverting `p`, then `M ⧸ X M` has positive `O`-rank.

This applies to an extension of discrete valuation rings `O → O'`, such as the completed maximal
unramified extension, through `PowerSeries.flat_powerSeries`. -/
theorem rank_quotSMulTop_X_pos_of_map_charIdeal_baseChange_le {O' : Type*} [CommRing O']
    [IsDomain O'] [IsNoetherianRing O'] [Algebra O O'] [UniqueFactorizationMonoid O⟦X⟧]
    [UniqueFactorizationMonoid O'⟦X⟧] [Module.Flat O⟦X⟧ O'⟦X⟧] {p : O'} (hp : p ≠ 0)
    {B : Type*} [CommRing B] [Algebra O'⟦X⟧ B] [IsLocalization.Away (C p : O'⟦X⟧) B]
    (hle : (charIdeal O'⟦X⟧ (O'⟦X⟧ ⊗[O⟦X⟧] M)).map (algebraMap O'⟦X⟧ B) ≤
      (Ideal.span {X}).map (algebraMap O'⟦X⟧ B)) :
    0 < Module.rank O (QuotSMulTop (X : O⟦X⟧) M) := by
  by_cases hM : Module.IsTorsion O⟦X⟧ M
  · -- `O → O'` is injective on constants, since `O⟦X⟧ → O'⟦X⟧` is.
    have hinj : Function.Injective (algebraMap O O') := fun a b h ↦ C_injective <|
      FaithfulSMul.algebraMap_injective O⟦X⟧ O'⟦X⟧ <| by simp [algebraMap_apply'', h]
    rw [charIdeal_baseChange O'⟦X⟧ hM, Ideal.map_map] at hle
    exact rank_quotSMulTop_X_pos_of_map_charIdeal_le_of_injective hinj hp hle
  · exact rank_quotSMulTop_X_pos_iff.mpr <| .inl <| pos_iff_ne_zero.mpr <|
      mt Module.rank_eq_zero_iff_isTorsion.mp hM

end PowerSeries

end TauCeti.Iwasawa
