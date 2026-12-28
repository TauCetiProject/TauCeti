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
import TauCeti.RingTheory.Support.BaseChange
import TauCeti.RingTheory.Support.Fiber

/-!
# Coinvariants of positive rank and the characteristic ideal

Let `M` be a finitely generated module over a noetherian domain `A`, and `𝔭` a prime of height one.
The reduction `M ⧸ 𝔭 M` has positive rank over `A ⧸ 𝔭` exactly when either `M` has positive rank
over `A`, or `M` is torsion with characteristic ideal contained in `𝔭`
(`TauCeti.Iwasawa.rank_quotient_smul_top_pos_iff`). Both conditions say that `𝔭` lies in the
support of `M`. For a finitely generated module over any commutative ring and any prime `𝔭`, the
containment implies that the rank is positive, and it may be checked after a ring map `A → A'` and
inverting elements outside a prime `𝔓` of `A'` over `𝔭`, either for the extension of `char_A(M)`
(`TauCeti.Iwasawa.rank_quotient_smul_top_pos_of_map_charIdeal_le`) or for the characteristic ideal
of `A' ⊗ M` (`TauCeti.Iwasawa.rank_quotient_smul_top_pos_of_map_charIdeal_baseChange_le`).

For the Iwasawa algebra `Λ = O⟦X⟧`, read in the coordinate `γ = 1 + X`, the prime `(X)` is the
augmentation ideal `(γ - 1)`, the reduction `M ⧸ X M` is the module of coinvariants of `Γ`, and
`Λ ⧸ (X)` is `O`. So the coinvariants of `M` have positive `O`-rank exactly when `M` has positive
`Λ`-rank or `char_Λ(M) ⊆ (X)` (`TauCeti.Iwasawa.rank_quotSMulTop_X_pos_iff`); the containment may
be checked after inverting a nonzero `p ∈ O`
(`TauCeti.Iwasawa.rank_quotSMulTop_X_pos_of_map_charIdeal_le`). So if the characteristic
ideal of a module is divisible by a power series vanishing at `X = 0`, such as a `p`-adic
`L`-function vanishing at the trivial character, its coinvariants have positive `O`-rank.

The divisibility may also be checked over a larger coefficient domain `O'`, such as the completed
maximal unramified extension of `O` in which `p`-adic `L`-functions take their coefficients:
either for the characteristic ideal of `M` extended to `O'⟦X⟧[1 / p]`
(`TauCeti.Iwasawa.rank_quotSMulTop_X_pos_of_map_charIdeal_le_of_injective`), or for the
characteristic ideal of the coefficient extension `O'⟦X⟧ ⊗ M`
(`TauCeti.Iwasawa.rank_quotSMulTop_X_pos_of_map_charIdeal_baseChange_le`).

For instance, let `O` be a discrete valuation ring with uniformizer `p`. Then `Λ ⧸ (X ^ 2)` has
characteristic ideal `(X ^ 2) ⊆ (X)` and coinvariants `O`, and `Λ` itself has positive rank and
coinvariants `O`, while `Λ ⧸ (X - p)` and the finite module `Λ ⧸ (p, X)` have characteristic ideals
`(X - p)` and `Λ`, not contained in `(X)`, and coinvariants `O ⧸ (p)` of rank zero.

## Main results

* `TauCeti.Iwasawa.rank_quotient_smul_top_pos_iff`: `M ⧸ 𝔭 M` has positive rank over `A ⧸ 𝔭` iff
  `M` has positive rank or `char_A(M) ≤ 𝔭`.
* `TauCeti.Iwasawa.rank_quotient_smul_top_pos_of_map_charIdeal_le`: for a prime `𝔓` of `A'` over
  `𝔭`, it suffices that `char_A(M)` lies in `𝔓` after extension to a localization of `A'` at a
  submonoid disjoint from `𝔓`.
* `TauCeti.Iwasawa.rank_quotient_smul_top_pos_of_map_charIdeal_baseChange_le`: likewise it suffices
  that `char_{A'}(A' ⊗ M)` lies in `𝔓` after such a localization.
* `TauCeti.Iwasawa.rank_quotSMulTop_X_pos_iff`: for `O⟦X⟧`-modules, `M ⧸ X M` has positive
  `O`-rank iff `M` has positive `O⟦X⟧`-rank or `char(M) ≤ (X)`.
* `TauCeti.Iwasawa.rank_quotSMulTop_X_pos_of_map_charIdeal_le`: it suffices that `char(M)` lies in
  `(X)` after inverting a nonzero `p ∈ O`.
* `TauCeti.Iwasawa.rank_quotSMulTop_X_pos_of_map_charIdeal_le_of_injective`: it suffices that
  `char(M)` lies in `(X)` after extension to `O'⟦X⟧[1 / p]`, for an injective map `O → O'` of
  domains and a nonzero `p ∈ O'`.
* `TauCeti.Iwasawa.rank_quotSMulTop_X_pos_of_map_charIdeal_baseChange_le`: likewise it suffices
  that `char(O'⟦X⟧ ⊗ M)` lies in `(X)` after inverting `p`.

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

/-- Let `M` be a finitely generated `A`-module, `g : A → A'` a ring map, `𝔓` a prime of `A'` over
the prime `𝔭` of `A`, and `B` the localization of `A'` at a submonoid disjoint from `𝔓`. If the
characteristic ideal of `M`, extended along `A → A' → B`, lies in `𝔓`, then `M ⧸ 𝔭 M` has positive
rank over `A ⧸ 𝔭`. For `g` the identity this is the case of a localization of `A`. -/
theorem rank_quotient_smul_top_pos_of_map_charIdeal_le [Module.Finite A M] {𝔭 : PrimeSpectrum A}
    {A' : Type*} [CommRing A'] {g : A →+* A'} {𝔓 : Ideal A'} [h𝔓 : 𝔓.IsPrime]
    (hcomap : 𝔓.comap g = 𝔭.asIdeal) {S : Submonoid A'} {B : Type*} [CommRing B] [Algebra A' B]
    [IsLocalization S B] (hS : Disjoint (S : Set A') 𝔓)
    (hle : (charIdeal A M).map ((algebraMap A' B).comp g) ≤ 𝔓.map (algebraMap A' B)) :
    0 < Module.rank (A ⧸ 𝔭.asIdeal) (M ⧸ 𝔭.asIdeal • (⊤ : Submodule A M)) := by
  refine (Module.mem_support_iff_rank_quotient_smul_top_pos 𝔭).mp (mem_support_of_charIdeal_le ?_)
  rw [← hcomap, ← IsLocalization.under_map_of_isPrime_disjoint S B h𝔓 hS, Ideal.under,
    Ideal.comap_comap]
  exact Ideal.map_le_iff_le_comap.mp hle

/-- Let `M` be a finitely generated `A`-module, `A'` an `A`-algebra, `𝔓` a prime of `A'` over the
prime `𝔭` of `A`, and `B` the localization of `A'` at a submonoid disjoint from `𝔓`. If the
characteristic ideal of the base change `A' ⊗ M`, extended to `B`, lies in `𝔓`, then `M ⧸ 𝔭 M` has
positive rank over `A ⧸ 𝔭`. No flatness is needed, although the characteristic ideal of `A' ⊗ M`
need not be the extension of that of `M`. -/
theorem rank_quotient_smul_top_pos_of_map_charIdeal_baseChange_le [Module.Finite A M]
    {𝔭 : PrimeSpectrum A} {A' : Type*} [CommRing A'] [Algebra A A'] {𝔓 : Ideal A'}
    [h𝔓 : 𝔓.IsPrime] (hcomap : 𝔓.comap (algebraMap A A') = 𝔭.asIdeal) {S : Submonoid A'}
    {B : Type*} [CommRing B] [Algebra A' B] [IsLocalization S B] (hS : Disjoint (S : Set A') 𝔓)
    (hle : (charIdeal A' (A' ⊗[A] M)).map (algebraMap A' B) ≤ 𝔓.map (algebraMap A' B)) :
    0 < Module.rank (A ⧸ 𝔭.asIdeal) (M ⧸ 𝔭.asIdeal • (⊤ : Submodule A M)) := by
  -- `𝔓` lies in the support of `A' ⊗ M`, by the previous theorem for the identity of `A'`.
  have hmem : ⟨𝔓, h𝔓⟩ ∈ Module.support A' (A' ⊗[A] M) :=
    (Module.mem_support_iff_rank_quotient_smul_top_pos _).mpr <|
      rank_quotient_smul_top_pos_of_map_charIdeal_le (𝔭 := ⟨𝔓, h𝔓⟩) (g := RingHom.id A')
        (Ideal.comap_id 𝔓) hS (by rwa [RingHom.comp_id])
  rw [← Module.mem_support_iff_rank_quotient_smul_top_pos]
  convert Module.comap_mem_support_of_mem_support_baseChange hmem
  exact PrimeSpectrum.ext hcomap.symm

end General

section PowerSeries

variable {O M : Type*} [CommRing O] [AddCommGroup M] [Module O⟦X⟧ M] [Module O M]
  [IsScalarTower O O⟦X⟧ M]

/-- Over a domain, the ideal `(X)` of the power series ring is prime. -/
private theorem isPrime_span_X [IsDomain O] : (Ideal.span {(X : O⟦X⟧)}).IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).mpr prime_X

variable [Module.Finite O⟦X⟧ M]

/-- Let `O` be a noetherian domain and `M` a finitely generated `O⟦X⟧`-module. The quotient
`M ⧸ X M` has positive `O`-rank exactly when `M` has positive `O⟦X⟧`-rank or the characteristic
ideal of `M` lies in `(X)`. -/
theorem rank_quotSMulTop_X_pos_iff [IsDomain O] [IsNoetherianRing O] :
    0 < Module.rank O (QuotSMulTop (X : O⟦X⟧) M) ↔
      0 < Module.rank O⟦X⟧ M ∨ charIdeal O⟦X⟧ M ≤ Ideal.span {X} := by
  rw [rank_quotSMulTop_X_eq_rank_quotient]
  exact rank_quotient_smul_top_pos_iff (𝔭 := ⟨_, isPrime_span_X⟩) height_span_X

/-- For `p ≠ 0` in a domain, no power of `C p` lies in `(X)`: the constant coefficient of
`C p ^ n` is `p ^ n`. -/
private theorem disjoint_powers_C_span_X [IsDomain O] {p : O} (hp : p ≠ 0) :
    Disjoint (Submonoid.powers (C p) : Set O⟦X⟧) (Ideal.span {(X : O⟦X⟧)} : Set O⟦X⟧) := by
  rw [Set.disjoint_left]
  rintro _ ⟨n, rfl⟩ hmem
  rw [SetLike.mem_coe, Ideal.mem_span_singleton, X_dvd_iff] at hmem
  simp [hp] at hmem

/-- Let `M` be a finitely generated `O⟦X⟧`-module, `f : O → O'` an injective map to a domain and
`p ∈ O'` nonzero. If the characteristic ideal of `M`, extended along
`O⟦X⟧ → O'⟦X⟧ → O'⟦X⟧[1 / p]`, lies in `(X)`, then `M ⧸ X M` has positive `O`-rank. For instance
`O'` may be the completed maximal unramified extension of `O`, where `p`-adic `L`-functions take
their coefficients. -/
theorem rank_quotSMulTop_X_pos_of_map_charIdeal_le_of_injective {O' : Type*} [CommRing O']
    [IsDomain O'] {f : O →+* O'} (hf : Function.Injective f) {p : O'} (hp : p ≠ 0)
    {B : Type*} [CommRing B] [Algebra O'⟦X⟧ B] [IsLocalization.Away (C p : O'⟦X⟧) B]
    (hle : (charIdeal O⟦X⟧ M).map ((algebraMap O'⟦X⟧ B).comp (map f)) ≤
      (Ideal.span {X}).map (algebraMap O'⟦X⟧ B)) :
    0 < Module.rank O (QuotSMulTop (X : O⟦X⟧) M) := by
  have : IsDomain O := hf.isDomain f
  rw [rank_quotSMulTop_X_eq_rank_quotient]
  exact rank_quotient_smul_top_pos_of_map_charIdeal_le (𝔭 := ⟨_, isPrime_span_X⟩)
    (h𝔓 := isPrime_span_X) (comap_map_span_X hf) (disjoint_powers_C_span_X hp) hle

/-- Let `O` be a domain, `M` a finitely generated `O⟦X⟧`-module and `p ∈ O` nonzero. If the
characteristic ideal of `M` lies in `(X)` after inverting `p`, then `M ⧸ X M` has positive
`O`-rank. -/
theorem rank_quotSMulTop_X_pos_of_map_charIdeal_le [IsDomain O] {p : O} (hp : p ≠ 0)
    {B : Type*} [CommRing B] [Algebra O⟦X⟧ B] [IsLocalization.Away (C p : O⟦X⟧) B]
    (hle : (charIdeal O⟦X⟧ M).map (algebraMap O⟦X⟧ B) ≤
      (Ideal.span {X}).map (algebraMap O⟦X⟧ B)) :
    0 < Module.rank O (QuotSMulTop (X : O⟦X⟧) M) :=
  rank_quotSMulTop_X_pos_of_map_charIdeal_le_of_injective (f := RingHom.id O) (B := B)
    Function.injective_id hp (by rwa [show map (RingHom.id O) = RingHom.id O⟦X⟧ from
      RingHom.ext (congrFun map_id), RingHom.comp_id])

/-- Let `O → O'` be an injective map to a domain, `M` a finitely generated `O⟦X⟧`-module and
`p ∈ O'` nonzero. If the characteristic ideal of the coefficient extension `O'⟦X⟧ ⊗ M` lies in
`(X)` after inverting `p`, then `M ⧸ X M` has positive `O`-rank. For instance `O'` may be the
completed maximal unramified extension of `O`. -/
theorem rank_quotSMulTop_X_pos_of_map_charIdeal_baseChange_le {O' : Type*} [CommRing O']
    [IsDomain O'] [Algebra O O'] [FaithfulSMul O O'] {p : O'} (hp : p ≠ 0)
    {B : Type*} [CommRing B] [Algebra O'⟦X⟧ B] [IsLocalization.Away (C p : O'⟦X⟧) B]
    (hle : (charIdeal O'⟦X⟧ (O'⟦X⟧ ⊗[O⟦X⟧] M)).map (algebraMap O'⟦X⟧ B) ≤
      (Ideal.span {X}).map (algebraMap O'⟦X⟧ B)) :
    0 < Module.rank O (QuotSMulTop (X : O⟦X⟧) M) := by
  have hinj := FaithfulSMul.algebraMap_injective O O'
  have : IsDomain O := hinj.isDomain _
  rw [rank_quotSMulTop_X_eq_rank_quotient]
  exact rank_quotient_smul_top_pos_of_map_charIdeal_baseChange_le (𝔭 := ⟨_, isPrime_span_X⟩)
    (h𝔓 := isPrime_span_X) (comap_map_span_X hinj) (disjoint_powers_C_span_X hp) hle

end PowerSeries

end TauCeti.Iwasawa
