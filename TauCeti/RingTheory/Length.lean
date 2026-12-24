/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.LinearAlgebra.Pi.Detection
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Data.ENat.BigOperators
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Support
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.LinearAlgebra.Pi
import TauCeti.RingTheory.KrullDimension.Regular

/-!
# General facts about the length of a module

Mathlib defines `Module.length R M` as the Krull dimension of the lattice of submodules and
proves that it is additive in short exact sequences. This file adds the facts about it that a
length-counting argument needs but Mathlib does not yet have: monotonicity in the submodule
quotiented by, additivity along a filtration, the length of an image, the fact that finitely
generated submodules already see the whole length, the ascent of finite length and the growth of
length along a scalar tower, the length of `R ⧸ 𝔪` for a maximal ideal `𝔪`, the finite length of a
quotient of a noetherian ring by an ideal whose radical is maximal, and the infinite length of a
ring of positive Krull dimension over itself.

The finite-generation reduction is the load-bearing one. `Module.length` is a supremum over
strictly increasing chains, and any *finite* chain — in particular any one witnessing a finite
lower bound on the length — is realised inside a finitely generated submodule, spanned by one
element taken from each of its steps. So a uniform bound on finitely generated submodules is a
bound on the module.

Multiplication by a ring element `a` on a module `M` is written throughout as
`LinearMap.range (LinearMap.lsmul A M a)`, which is the submodule `aM`. Mathlib spells the same
submodule pointwise, as `a • ⊤`, and quotients by it in `QuotSMulTop`. `TauCeti.map_lsmul_eq_smul`
is the single bridge between the two readings: `TauCeti.range_lsmul_eq_smul_top` and hence
`TauCeti.length_quotient_lsmul_congr` are derived from it, so that Mathlib's `QuotSMulTop` API
applies to the quotients appearing here without any further appeal to defeq.

## Main results

* `TauCeti.finrank_eq_length_mul_finrank_residueField`: for a local `k`-algebra `B`,
  `dim_k M = ℓ_B(M) · [κ(B) : k]`.

* `IsFiniteLength.prod`, `IsFiniteLength.pi`: finite products of modules of finite length have
  finite length.
* `TauCeti.length_quotient_anti`: `M ⧸ Q` is no longer than `M ⧸ P` when `P ≤ Q`.
* `LinearMap.length_eq_length_ker_add_length_range`: rank-nullity for length, and
  `LinearMap.length_toNat_eq_length_ker_toNat_add_length_range_toNat`, its form with natural-number
  lengths for a module of finite length.
* `LinearMap.length_quotient_range_eq_length_ker`: an endomorphism of a module of finite length
  has a cokernel and a kernel of the same length.
* `TauCeti.length_le_add_of_exact`: the middle term of an exact sequence `N ⟶ M ⟶ P` is no longer
  than `N` and `P` together.
* `TauCeti.length_quotient_smul_ideal_le_add`: `A ⧸ a • I` is no longer than `A ⧸ I` and
  `A ⧸ (a)` together.
* `TauCeti.length_add_length_add_length_eq_of_cyclic_exact`: along a cyclic exact sequence
  `A₀ ⟶ B₀ ⟶ C₀ ⟶ A₁ ⟶ B₁ ⟶ C₁ ⟶ A₀`, `ℓ(A₀) + ℓ(C₀) + ℓ(B₁) = ℓ(B₀) + ℓ(A₁) + ℓ(C₁)`.
* `TauCeti.length_quotient_eq_length_map_add_length_quotient_sup`: additivity along a filtration.
* `TauCeti.length_map_mkQ`: the length of the image of `N` in `M ⧸ P`.
* `TauCeti.length_quotient_comap_subtype_mono`: `N ⧸ (N ⊓ P)` grows with `N`.
* `Submodule.length_quotient_sup_comap_subtype_le`: `(B + C) ⧸ B` is no longer than `C`.
* `Submodule.length_quotient_comap_subtype_restrictScalars`: restriction of scalars along a local
  homomorphism multiplies the length of `A ⧸ (A ⊓ B)` by the residue degree.
* `TauCeti.length_quotient_comap_subtype_top`: `⊤ ⧸ P` has the length of `M ⧸ P`.
* `TauCeti.length_range_le_length_quotient`: the range of `f` is no longer than `M ⧸ K` when
  `K ≤ ker f`.
* `TauCeti.length_quotient_eq_length_quotient_comap_subtype_add`: for `P ≤ N`, `M ⧸ P` is filtered
  by `N ⧸ P` and `M ⧸ N`.
* `TauCeti.length_quotient_comap_subtype_range_map`: an injective `φ` gives `φ(M) ⧸ φ(N) ≃ M ⧸ N`.
* `TauCeti.length_map_mkQ_eq_add_length_quotient`: for `S ≤ X`, the image of `X` in `M ⧸ P` is
  filtered by the image of `S` and by `X ⧸ (S + X ⊓ P)`.
* `TauCeti.length_map_mkQ_le_add_length_quotient`: the image of `X` in `M ⧸ P` is no longer than
  the image of `S` together with `X ⧸ (X ⊓ S)`.
* `TauCeti.length_map_mkQ_le_length_quotient`: for `Y ≤ P` and `S ≤ N`, the image of `S` in
  `M ⧸ P` is no longer than `N ⧸ (N ⊓ Y)`.
* `TauCeti.length_map_mkQ_add_one_le`: for `N ≤ N'`, the image of `P` in `M ⧸ N'` is shorter by
  at least one than its image in `M ⧸ N` as soon as `P ⊓ N'` is not contained in `N`.
* `TauCeti.length_quotient_sup_le`: enlarging `Z` to `Z'` in `N ⧸ (N₁ + Z)` costs at most
  `length (Z' ⧸ Z)`.
* `TauCeti.length_quotient_sup_le_of_ker_le`: a map `ρ` on `N` with kernel in `Z'` and image in
  `T'` bounds `N ⧸ (N₁ + Z')` by `T' ⧸ T` and `T ⧸ ρ(N₁)`.
* `TauCeti.length_le_of_forall_fg`: a bound on all finitely generated submodules bounds the
  length.
* `TauCeti.isFiniteLength_of_tower`: finite length over `R` gives finite length over any `A`
  acting compatibly.
* `TauCeti.length_add_length_eq_length_add_length_of_exact`: in a four-term exact sequence the
  terms in odd and in even positions have the same total length.
* `TauCeti.surjective_of_injective_of_length_eq` and
  `TauCeti.injective_of_surjective_of_length_eq`: an injective map between modules of the same
  finite length is surjective, and a surjective one is injective.
* `TauCeti.length_quotient_comap_subtype_map`: an injective `f` identifies `N ⧸ (N ⊓ P)` with
  `f(N) ⧸ (f(N) ⊓ f(P))`.
* `TauCeti.length_quotient_comap_subtype_eq_add`: for `P ≤ Q ≤ N`, `N ⧸ P` is filtered by `Q ⧸ P`
  and `N ⧸ Q`.
* `TauCeti.natCast_length_toNat_of_finite`: the length of a finite module is finite, so it is the
  cast of its `ENat.toNat`.
* `TauCeti.map_lsmul_eq_smul` and `TauCeti.range_lsmul_eq_smul_top`: `aN` and `aM` as Mathlib's
  pointwise `a • N` and `a • ⊤`.
* `TauCeti.comap_subtype_map_lsmul`: `aN` computed inside `N` agrees with `aN` computed in the
  ambient module.
* `TauCeti.length_quotient_lsmul_congr`: the length of `M ⧸ aM` is a linear-equivalence invariant.
* `TauCeti.length_quotient_smul_le`: multiplication by `c` maps `N ⧸ (N ⊓ U + N ⊓ Θ)` onto
  `cN ⧸ (cN ⊓ U + cN ⊓ Θ)`.
* `TauCeti.length_quotient_lsmul_le_of_forall_fg`: the finite-generation reduction for `M ⧸ aM`.
* `TauCeti.isFiniteLength_quotient_span_singleton_of_notMem_minimalPrimes`,
  `TauCeti.isFiniteLength_quotient_of_mem_of_notMem_minimalPrimes` and
  `TauCeti.isFiniteLength_of_mem_annihilator_of_notMem_minimalPrimes`: over a noetherian ring of
  dimension at most one, `A ⧸ (x)`, `A ⧸ I` for an ideal `I ∋ x`, and a finitely generated module
  killed by `x` have finite length when `x` lies outside every minimal prime.
* `TauCeti.isFiniteLength_quotient_of_nonZeroDivisor_mem`: over a noetherian ring `A` of dimension
  at most one, `A ⧸ I` has finite length when `I` contains a non-zero-divisor.
* `TauCeti.isFiniteLength_torsionBy_of_notMem_minimalPrimes` and
  `TauCeti.isFiniteLength_quotSMulTop_of_notMem_minimalPrimes`: in that situation, the `x`-torsion
  `M[x]` and the quotient `M ⧸ xM` of a finitely generated module `M` have finite length.
* `TauCeti.isFiniteLength_of_nonZeroDivisor_mem_annihilator`: over a noetherian ring of dimension
  at most one, a finitely generated module killed by a non-zero-divisor has finite length; in
  particular a finitely generated torsion module does (`Module.IsTorsion.isFiniteLength`), such as
  the kernel of a localization at the non-zero-divisors (`IsLocalizedModule.isFiniteLength_ker`).
* `TauCeti.length_quotient_span_pow_eq`: `A ⧸ (x ^ n)` has `n` times the length of `A ⧸ (x)` when
  `x` is not a right zero divisor; `A` need not be commutative.
* `LinearMap.ker_mkQ_comp_codRestrict` and `LinearMap.length_quotient_sup_comap_ker`: for a
  linear map `e`, the kernel of the induced map `M → eM ⧸ a·eM`, and the length of the quotient
  of `M` by it.
* `TauCeti.length_residueField_eq_one`: the residue field of a local ring `A` has length one
  over `A`.
* `TauCeti.natCard_eq_pow_of_length_eq` and `TauCeti.natCard_eq_pow_length_toNat`: a module of
  finite length `ℓ` over a local ring whose residue field has `q` elements has `q ^ ℓ` elements;
  conversely, by `TauCeti.length_eq_iff_natCard_eq_pow`, it has length `n` iff it has `q ^ n`
  elements. If the residue field is finite, so is the module (`TauCeti.finite_of_length_eq`).
  Hence `#M ≤ #N · #P` gives `length M ≤ length N + length P` for finite modules
  (`TauCeti.length_le_length_add_length_of_natCard_le_mul`), and `#M ≤ #N` gives
  `length M ≤ length N` (`TauCeti.length_le_of_natCard_le`). With a finite residue field, infinite
  modules have length `⊤` (`TauCeti.length_eq_top_of_infinite`), so `#M ∣ #N` also gives
  `length M ≤ length N` (`TauCeti.length_le_of_natCard_dvd`).
* `TauCeti.length_self_eq_top_of_ringKrullDim_pos`: a ring of positive Krull dimension has infinite
  length over itself.
* `Ideal.length_quotient_eq_one`: `length (A ⧸ 𝔪) = 1` for a maximal (left) ideal `𝔪` of a ring
  `A`, the quotient being a simple module.
* `Ideal.length_quotient_eq_top_of_le`: `A ⧸ I` has infinite length when `I` lies in a prime that
  is not maximal.
* `Ideal.isFiniteLength_quotient_of_isMaximal_radical`: `A ⧸ I` has finite length when `A` is
  noetherian and the radical of `I` is maximal. It is in the namespace of `Ideal` rather than that
  of `TauCeti` because its first explicit argument is an ideal, so that a consumer reads it as
  `I.isFiniteLength_quotient_of_isMaximal_radical`.
* `Ideal.isFiniteLength_quotient_smul_top_of_isMaximal_radical`: `M ⧸ I M` has finite length for
  a finite module `M` over a noetherian ring when the radical of `I` is maximal.
* `Ideal.length_localizedModule_quotient_eq_one`: for a prime `𝔭`, the localization of `A ⧸ 𝔭`
  at `𝔭` has length one over `A_𝔭`, being its residue field.
* `Ideal.length_localizedModule_quotient_eq_zero`: the localization of `A ⧸ I` at a prime not
  containing `I` vanishes.
* `MaximalSpectrum.length_quotient_eq_length_residueField` and
  `MaximalSpectrum.toNat_length_quotient_eq_finrank_residueField`: for `A` local and a maximal
  ideal `m` of an `A`-algebra `B`, the `A`-length of `B ⧸ m` is the residue degree
  `[κ(B_m) : κ(A)]`, for any chosen localization `B_m`.
* `Ideal.isFiniteLength_quotient_pow_of_fg`: `A ⧸ 𝔪 ⁿ` has finite length for every `n` when `𝔪` is
  a finitely generated maximal ideal, with no noetherian hypothesis.
* `TauCeti.isFiniteLength_quotient_maximalIdeal_pow`: `A ⧸ 𝔪 ⁿ` has finite length for every `n`
  over a noetherian local ring, so it is an Artinian ring
  (`TauCeti.isArtinianRing_quotient_maximalIdeal_pow`).
* `Submodule.length_mono`: length is monotone on submodules.
* `Submodule.eq_of_le_of_length_eq`: a submodule contained in another of the same finite length
  is equal to it.
* `Submodule.length_torsionBy_prod`, `Submodule.length_torsionBy_pi` and
  `LinearEquiv.length_torsionBy_eq`: the length of the `a`-torsion is additive over finite
  products and invariant under linear equivalences.
* `Submodule.length_torsionBy_algebraMap_of_surjective`: along a surjective ring homomorphism
  `A → S`, the torsion of an `S`-module has the same length over `S` and over `A`.
* `Module.isTorsionBy_iff_length_torsionBy_eq`: a module of finite length is killed by `a`
  exactly when its `a`-torsion has its full length.
* `Submodule.IsDetectedBy.length_le`: a module `Z` of functions `G → B` detected by a finite set
  `s` has length at most that of `Z` modulo its `C`-torsion plus `#s` times that of the
  `C`-torsion of `B`.
* `LinearMap.length_eq_of_bijective`: a bijective semilinear map along a surjective ring
  homomorphism preserves length.
* `LinearMap.injective_iff_surjective_of_length_eq`: along a surjective ring homomorphism, a
  semilinear map between modules of the same finite length is injective iff it is surjective.
* `Ideal.length_quotient_map_of_surjective`: along a surjective ring homomorphism `ψ : A → B`, the
  length of `B ⧸ ψ(I)` over `B` is the length of `A ⧸ (I + ker ψ)` over `A`.
* `LinearMap.length_quotient_comap_of_surjective`: along a surjective `R`-linear map
  `π : M →ₗ[R] N`, the length of `M ⧸ P.comap π` equals the length of `N ⧸ P` for every submodule
  `P ≤ N`.
* `LinearEquiv.length_localizedModule_comap`: for a ring isomorphism `σ : A → B` and a
  `σ`-semilinear equivalence `N ≃ M`, the localizations `N_{σ⁻¹ 𝔮}` and `M_𝔮` have the same length,
  for every prime `𝔮` of `B`.

## Provenance

`TauCeti.length_eq_top_of_infinite`, `TauCeti.length_le_of_natCard_le` and
`TauCeti.length_le_of_natCard_dvd` are adapted from leanprover-community/riemann-hypothesis at
bc0e48a9c6 (Apache 2.0; descends from lsernau/grh-lean, Copyright 2026 Anthropic, PBC),
`src/Lib/General/NumberTheory/CoefficientRings.lean`: `New.length_eq_top_of_infinite`,
`New.length_le_of_card_le` and `New.length_le_of_card_dvd`.
-/

public section

namespace LinearMap

variable {A M N : Type*} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- **Rank-nullity for length.** The length of `M` is the length of the kernel of a linear map
out of `M` plus the length of its image. -/
theorem length_eq_length_ker_add_length_range (f : M →ₗ[A] N) :
    Module.length A M = Module.length A (ker f) + Module.length A (range f) :=
  Module.length_eq_add_of_exact _ _ (ker f).injective_subtype f.surjective_rangeRestrict
    (exact_iff.mpr (by rw [ker_rangeRestrict, Submodule.range_subtype]))

/-- **Rank-nullity for length**, with natural-number lengths: for `M` of finite length, the
length of `M` is the length of the kernel of a linear map out of `M` plus the length of its
image. -/
theorem length_toNat_eq_length_ker_toNat_add_length_range_toNat (f : M →ₗ[A] N)
    (hM : Module.length A M ≠ ⊤) :
    (Module.length A M).toNat =
      (Module.length A (ker f)).toNat + (Module.length A (range f)).toNat := by
  rw [f.length_eq_length_ker_add_length_range] at hM ⊢
  exact ENat.toNat_add (WithTop.add_ne_top.1 hM).1 (WithTop.add_ne_top.1 hM).2

/-- An endomorphism of a module of finite length has a cokernel and a kernel of the same length. -/
theorem length_quotient_range_eq_length_ker (f : M →ₗ[A] M) (hM : Module.length A M ≠ ⊤) :
    Module.length A (M ⧸ range f) = Module.length A (ker f) := by
  have h := Module.length_eq_add_of_exact _ _ (range f).injective_subtype
    (range f).mkQ_surjective (exact_subtype_mkQ (range f))
  rw [f.length_eq_length_ker_add_length_range, add_comm] at h
  refine (WithTop.add_left_cancel ?_ h).symm
  exact ne_top_of_le_ne_top hM (Module.length_le_of_injective _ (range f).injective_subtype)

end LinearMap

namespace IsFiniteLength

variable {A M N : Type*} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- The product of two modules of finite length has finite length. -/
theorem prod (hM : IsFiniteLength A M) (hN : IsFiniteLength A N) : IsFiniteLength A (M × N) := by
  rw [← Module.length_ne_top_iff] at hM hN ⊢
  rw [Module.length_prod]
  exact WithTop.add_ne_top.2 ⟨hM, hN⟩

/-- A finite product of modules of finite length has finite length. -/
theorem pi {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module A (M i)] (h : ∀ i, IsFiniteLength A (M i)) : IsFiniteLength A (∀ i, M i) := by
  cases nonempty_fintype ι
  simp_rw [← Module.length_ne_top_iff] at h ⊢
  rw [Module.length_pi_of_fintype]
  exact ENat.sum_ne_top.2 fun i _ ↦ h i

end IsFiniteLength

namespace Submodule

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- The length of a module is the sum of the lengths of a submodule and its quotient. -/
theorem length_eq_length_add_length_quotient (U : Submodule A M) :
    Module.length A M = Module.length A U + Module.length A (M ⧸ U) :=
  Module.length_eq_add_of_exact U.subtype U.mkQ U.injective_subtype U.mkQ_surjective
    (LinearMap.exact_subtype_mkQ U)

/-- The natural-number lengths of a submodule and its quotient add to the length
of a finite-length module. -/
theorem length_toNat_eq_length_toNat_add_length_quotient_toNat
    [IsNoetherian A M] [IsArtinian A M] (U : Submodule A M) :
    (Module.length A M).toNat =
      (Module.length A U).toNat + (Module.length A (M ⧸ U)).toNat := by
  rw [length_eq_length_add_length_quotient U,
    ENat.toNat_add Module.length_ne_top Module.length_ne_top]

end Submodule

namespace TauCeti

section Ring

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- Quotienting by a larger submodule cannot increase length. -/
theorem length_quotient_anti {P Q : Submodule A M} (h : P ≤ Q) :
    Module.length A (M ⧸ Q) ≤ Module.length A (M ⧸ P) := by
  rw [Module.length_quotient, Module.length_quotient]
  exact Order.coheight_anti h

/-- **Filtration additivity.** The image of `N` in `M ⧸ P` and the further quotient
`M ⧸ (P ⊔ N)` account between them for the whole of `M ⧸ P`. -/
theorem length_quotient_eq_length_map_add_length_quotient_sup (N P : Submodule A M) :
    Module.length A (M ⧸ P) = Module.length A (N.map P.mkQ) + Module.length A (M ⧸ (P ⊔ N)) := by
  rw [← (Submodule.quotientQuotientEquivQuotientSup P N).length_eq]
  exact Module.length_eq_add_of_exact (N.map P.mkQ).subtype (N.map P.mkQ).mkQ
    (Submodule.subtype_injective _) (Submodule.mkQ_surjective _)
    (LinearMap.exact_subtype_mkQ _)

/-- The image of `N` in `M ⧸ P` has the length of `N ⧸ (N ⊓ P)`, for any `P`; in particular no
`P ≤ N` is needed. -/
theorem length_map_mkQ (N P : Submodule A M) :
    Module.length A (N.map P.mkQ) = Module.length A (↥N ⧸ Submodule.comap N.subtype P) := by
  have hker : LinearMap.ker (P.mkQ ∘ₗ N.subtype) = Submodule.comap N.subtype P := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hran : LinearMap.range (P.mkQ ∘ₗ N.subtype) = N.map P.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [← hran, ← hker]
  exact ((LinearMap.quotKerEquivRange (P.mkQ ∘ₗ N.subtype)).length_eq).symm

/-- Shrinking `N` cannot increase the length of `N ⧸ (N ⊓ P)`. -/
theorem length_quotient_comap_subtype_mono {W N : Submodule A M} (h : W ≤ N) (P : Submodule A M) :
    Module.length A (↥W ⧸ P.comap W.subtype) ≤ Module.length A (↥N ⧸ P.comap N.subtype) := by
  rw [← length_map_mkQ, ← length_map_mkQ]
  exact Module.length_le_of_injective _ (Submodule.inclusion_injective (Submodule.map_mono h))

/-- The length of `(B + C) ⧸ B` is at most that of `C`. -/
theorem _root_.Submodule.length_quotient_sup_comap_subtype_le (B C : Submodule A M) :
    Module.length A (↥(B ⊔ C) ⧸ B.comap (B ⊔ C).subtype) ≤ Module.length A C := by
  rw [sup_comm, ← (LinearMap.quotientInfEquivSupQuotient C B).length_eq]
  exact Module.length_le_of_surjective _ (Submodule.mkQ_surjective _)

/-- For `P` as a submodule of `⊤`, the quotient `⊤ ⧸ P` has the length of `M ⧸ P`. -/
theorem length_quotient_comap_subtype_top (P : Submodule A M) :
    Module.length A (↥(⊤ : Submodule A M) ⧸ P.comap (⊤ : Submodule A M).subtype) =
      Module.length A (M ⧸ P) := by
  rw [← length_map_mkQ, Submodule.map_top, Submodule.range_mkQ]
  exact Submodule.topEquiv.length_eq

/-- The range of a linear map whose kernel contains `K` is no longer than `M ⧸ K`. -/
theorem length_range_le_length_quotient {M' : Type*} [AddCommGroup M'] [Module A M']
    (f : M →ₗ[A] M') {K : Submodule A M} (h : K ≤ LinearMap.ker f) :
    Module.length A (LinearMap.range f) ≤ Module.length A (M ⧸ K) :=
  f.quotKerEquivRange.length_eq.symm.trans_le (length_quotient_anti h)

/-- For submodules `P ≤ N`, the quotient `M ⧸ P` is filtered by `N ⧸ P` and `M ⧸ N`. -/
theorem length_quotient_eq_length_quotient_comap_subtype_add {P N : Submodule A M} (h : P ≤ N) :
    Module.length A (M ⧸ P) =
      Module.length A (↥N ⧸ P.comap N.subtype) + Module.length A (M ⧸ N) := by
  rw [length_quotient_eq_length_map_add_length_quotient_sup N P, length_map_mkQ, sup_eq_right.2 h]

/-- An injective linear map `φ` induces `φ(M) ⧸ φ(N) ≃ M ⧸ N`, so these have the same length. -/
theorem length_quotient_comap_subtype_range_map {M' : Type*} [AddCommGroup M'] [Module A M']
    {φ : M →ₗ[A] M'} (hφ : Function.Injective φ) (N : Submodule A M) :
    Module.length A (↥(LinearMap.range φ) ⧸ (N.map φ).comap (LinearMap.range φ).subtype) =
      Module.length A (M ⧸ N) := by
  refine (Submodule.Quotient.equiv N _ (LinearEquiv.ofInjective φ hφ) ?_).length_eq.symm
  ext ⟨x, hx⟩
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply,
    LinearEquiv.coe_toLinearMap, Subtype.ext_iff, LinearEquiv.ofInjective_apply]

/-- **The colength identity.** For submodules `S ≤ X` and `P`, the image of `X` in `M ⧸ P` is
filtered by the image of `S` and by `X ⧸ (S ⊔ X ⊓ P)`: in `ℕ∞`,
`length ((X + P) ⧸ P) = length ((S + P) ⧸ P) + length (X ⧸ (S + X ⊓ P))`. -/
theorem length_map_mkQ_eq_add_length_quotient {S X : Submodule A M} (P : Submodule A M)
    (h : S ≤ X) :
    Module.length A (X.map P.mkQ) = Module.length A (S.map P.mkQ) +
      Module.length A (↥X ⧸ (S ⊔ X ⊓ P).comap X.subtype) := by
  have hsup : P.comap X.subtype ⊔ S.comap X.subtype = (S ⊔ X ⊓ P).comap X.subtype := by
    refine Submodule.map_injective_of_injective X.injective_subtype ?_
    simp [Submodule.map_sup, Submodule.map_comap_subtype, inf_eq_right.2 h,
      inf_eq_right.2 (sup_le h inf_le_left), sup_comm]
  rw [length_map_mkQ X P, length_quotient_eq_length_map_add_length_quotient_sup
    (S.comap X.subtype) (P.comap X.subtype), length_map_mkQ, length_map_mkQ S P, hsup]
  congr 1
  refine (Submodule.Quotient.equiv _ _ (Submodule.comapSubtypeEquivOfLe h) ?_).length_eq
  ext x
  simp [Submodule.mem_map_equiv, Submodule.comapSubtypeEquivOfLe_symm_apply]

/-- **Subadditivity of colength.** For any submodules `X, S, P`, in `ℕ∞`,
`length ((X + P) ⧸ P) ≤ length ((S + P) ⧸ P) + length (X ⧸ (X ⊓ S))`. This is
`TauCeti.length_map_mkQ_eq_add_length_quotient` applied to `X ⊓ S ≤ X`. -/
theorem length_map_mkQ_le_add_length_quotient (X S P : Submodule A M) :
    Module.length A (X.map P.mkQ) ≤
      Module.length A (S.map P.mkQ) + Module.length A (↥X ⧸ S.comap X.subtype) := by
  rw [length_map_mkQ_eq_add_length_quotient P (inf_le_left : X ⊓ S ≤ X)]
  gcongr
  · exact Module.length_le_of_injective _
      (Submodule.inclusion_injective (Submodule.map_mono inf_le_right))
  · exact length_quotient_anti fun x hx ↦ Submodule.mem_sup_left ⟨x.property, hx⟩

/-- **The colength inequality.** If `Y ≤ P` and `S ≤ N`, then
`length ((S + P) ⧸ P) ≤ length (N ⧸ (N ⊓ Y))`: the image of `S` in `M ⧸ P` lies in that of `N`,
which is a quotient of `N ⧸ (N ⊓ Y)`. -/
theorem length_map_mkQ_le_length_quotient {S P Y N : Submodule A M} (hY : Y ≤ P) (hS : S ≤ N) :
    Module.length A (S.map P.mkQ) ≤ Module.length A (↥N ⧸ Y.comap N.subtype) :=
  (length_map_mkQ S P).trans_le ((length_quotient_comap_subtype_mono hS P).trans
    (length_quotient_anti (Submodule.comap_mono hY)))

/-- **Enlarging the submodule quotiented by.** For `N ≤ N'`, if some `u ∈ P` lies in `N'` but not
in `N`, the image of `P` in `M ⧸ N'` is shorter by at least one than its image in `M ⧸ N`. -/
theorem length_map_mkQ_add_one_le {N N' P : Submodule A M} (hN : N ≤ N') {u : M} (huP : u ∈ P)
    (huN' : u ∈ N') (huN : u ∉ N) :
    Module.length A (P.map N'.mkQ) + 1 ≤ Module.length A (P.map N.mkQ) := by
  rw [length_map_mkQ, length_map_mkQ,
    length_quotient_eq_length_quotient_comap_subtype_add (Submodule.comap_mono hN), add_comm]
  gcongr
  -- The class of `u` is a nonzero element of the first factor.
  rw [Order.one_le_iff_ne_zero, ← pos_iff_ne_zero, Module.length_pos_iff]
  refine nontrivial_of_ne (Submodule.Quotient.mk ⟨⟨u, huP⟩, huN'⟩) 0 ?_
  rw [ne_eq, Submodule.Quotient.mk_eq_zero]
  simpa using huN

/-- For submodules `N, N₁, Z, Z'`, enlarging `Z` to `Z'` in the quotient `N ⧸ (N₁ + Z)` costs at
most `length (Z' ⧸ Z)`: `length (N ⧸ (N₁ + Z)) ≤ length (Z' ⧸ Z) + length (N ⧸ (N₁ + Z'))`, each
quotient `X ⧸ Y` being `X ⧸ (X ⊓ Y)`. -/
theorem length_quotient_sup_le (N N₁ Z Z' : Submodule A M) :
    Module.length A (↥N ⧸ (N₁ ⊔ Z).comap N.subtype) ≤
      Module.length A (↥Z' ⧸ Z.comap Z'.subtype) +
        Module.length A (↥N ⧸ (N₁ ⊔ Z').comap N.subtype) := by
  have hmap : (N₁ ⊔ Z').map (N₁ ⊔ Z).mkQ ≤ Z'.map (N₁ ⊔ Z).mkQ := by
    rw [Submodule.map_sup]
    refine sup_le (Submodule.map_le_iff_le_comap.2 ?_) le_rfl
    rw [Submodule.comap_map_mkQ]
    exact le_sup_left.trans le_sup_left
  rw [← length_map_mkQ]
  refine (length_map_mkQ_le_add_length_quotient N (N₁ ⊔ Z') (N₁ ⊔ Z)).trans (add_le_add ?_ le_rfl)
  calc Module.length A ((N₁ ⊔ Z').map (N₁ ⊔ Z).mkQ)
      ≤ Module.length A (Z'.map (N₁ ⊔ Z).mkQ) :=
        Module.length_le_of_injective _ (Submodule.inclusion_injective hmap)
    _ ≤ _ := by
        rw [length_map_mkQ]
        exact length_quotient_anti (Submodule.comap_mono le_sup_right)

/-- If `ρ : N → W` has kernel in `Z'` and image in `T'`, then for any submodules `N₁` of `M` and
`T` of `W`, `length (N ⧸ (N₁ + Z')) ≤ length (T' ⧸ T) + length (T ⧸ ρ(N₁))`, where `ρ(N₁)` is the
image of `N ⊓ N₁` and each quotient `X ⧸ Y` is `X ⧸ (X ⊓ Y)`. -/
theorem length_quotient_sup_le_of_ker_le {W : Type*} [AddCommGroup W] [Module A W]
    {N N₁ Z' : Submodule A M} {ρ : ↥N →ₗ[A] W} {T T' : Submodule A W}
    (hker : LinearMap.ker ρ ≤ Z'.comap N.subtype) (hρ : LinearMap.range ρ ≤ T') :
    Module.length A (↥N ⧸ (N₁ ⊔ Z').comap N.subtype) ≤
      Module.length A (↥T' ⧸ T.comap T'.subtype) +
        Module.length A (↥T ⧸ ((N₁.comap N.subtype).map ρ).comap T.subtype) := by
  set B := (N₁.comap N.subtype).map ρ
  have hk : LinearMap.ker (B.mkQ ∘ₗ ρ) ≤ (N₁ ⊔ Z').comap N.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.comap_map_eq]
    exact sup_le (Submodule.comap_mono le_sup_left)
      (hker.trans (Submodule.comap_mono le_sup_right))
  have hr : LinearMap.range (B.mkQ ∘ₗ ρ) ≤ T'.map B.mkQ := by
    rw [LinearMap.range_comp]
    exact Submodule.map_mono hρ
  calc Module.length A (↥N ⧸ (N₁ ⊔ Z').comap N.subtype)
      ≤ Module.length A (↥N ⧸ LinearMap.ker (B.mkQ ∘ₗ ρ)) := length_quotient_anti hk
    _ = Module.length A (LinearMap.range (B.mkQ ∘ₗ ρ)) :=
        (LinearMap.quotKerEquivRange _).length_eq
    _ ≤ Module.length A (T'.map B.mkQ) :=
        Module.length_le_of_injective _ (Submodule.inclusion_injective hr)
    _ ≤ Module.length A (T.map B.mkQ) + Module.length A (↥T' ⧸ T.comap T'.subtype) :=
        length_map_mkQ_le_add_length_quotient T' T B
    _ = _ := by rw [length_map_mkQ, add_comm]

/-- **Length is detected by finitely generated submodules.** -/
theorem length_le_of_forall_fg {c : ℕ∞} (h : ∀ N : Submodule A M, N.FG → Module.length A N ≤ c) :
    Module.length A M ≤ c := by
  rw [Module.length_eq_height, Order.height_le_iff]
  intro l _
  -- Pick a witness for each strict step of `l`, and span them: the chain survives inside that span.
  have hx : ∀ i : Fin l.length, ∃ x : M, x ∈ l i.succ ∧ x ∉ l i.castSucc := fun i =>
    exists_mem_notMem_of_lt (l.strictMono i.castSucc_lt_succ)
  choose x hx1 hx2 using hx
  set N : Submodule A M := Submodule.span A (Set.range x)
  have hxN : ∀ i, x i ∈ N := fun i => Submodule.subset_span ⟨i, rfl⟩
  have hmono : StrictMono (fun i => Submodule.comap N.subtype (l i)) :=
    Fin.strictMono_iff_lt_succ.mpr fun i => lt_iff_le_and_exists_mem_notMem.mpr
      ⟨Submodule.comap_mono (l.strictMono i.castSucc_lt_succ).le, ⟨x i, hxN i⟩, hx1 i, hx2 i⟩
  refine le_trans ?_ (h N (Submodule.fg_span (Set.finite_range x)))
  rw [Module.length_eq_height]
  exact Order.length_le_height (p := .mk l.length _ hmono) le_top

/-- **Finite length ascends along a scalar tower.** A module of finite length over `R` has finite
length over any `S` acting compatibly, since its `S`-submodules are among its `R`-submodules. -/
theorem isFiniteLength_of_tower (R : Type*) [Ring R] [SMul R A] [Module R M]
    [IsScalarTower R A M] (h : IsFiniteLength R M) : IsFiniteLength A M := by
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp h
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower R inferInstance, isArtinian_of_tower R inferInstance⟩

/-- **Length grows along a scalar tower.** An `A`-module on which `R` acts compatibly has at least
as large a length over `R` as over `A`. -/
theorem length_le_length_of_tower (R : Type*) [Ring R] [SMul R A] [Module R M]
    [IsScalarTower R A M] : Module.length A M ≤ Module.length R M := by
  -- The `A`-submodules of `M` are among its `R`-submodules.
  rw [← WithBot.coe_le_coe, Module.coe_length, Module.coe_length]
  exact Order.krullDim_le_of_strictMono _ (Submodule.restrictScalarsEmbedding R A M).strictMono

/-- **Four-term additivity.** In an exact sequence `0 → N₁ → N₂ → N₃ → N₄ → 0` the terms in odd
and in even positions have the same total length. -/
theorem length_add_length_eq_length_add_length_of_exact {N₁ N₂ N₃ N₄ : Type*}
    [AddCommGroup N₁] [Module A N₁] [AddCommGroup N₂] [Module A N₂]
    [AddCommGroup N₃] [Module A N₃] [AddCommGroup N₄] [Module A N₄]
    {f₁ : N₁ →ₗ[A] N₂} {f₂ : N₂ →ₗ[A] N₃} {f₃ : N₃ →ₗ[A] N₄} (hf₁ : Function.Injective f₁)
    (h₁₂ : Function.Exact f₁ f₂) (h₂₃ : Function.Exact f₂ f₃) (hf₃ : Function.Surjective f₃) :
    Module.length A N₁ + Module.length A N₃ = Module.length A N₂ + Module.length A N₄ := by
  -- Split the sequence at the image of `f₂`.
  have h₂ := Module.length_eq_add_of_exact f₁ f₂.rangeRestrict hf₁ f₂.surjective_rangeRestrict
    fun y ↦ by rw [← h₁₂ y, ← Subtype.coe_inj]; simp
  have h₃ := Module.length_eq_add_of_exact (LinearMap.range f₂).subtype f₃
    (Submodule.subtype_injective _) hf₃ fun y ↦ by
      rw [h₂₃ y]; simp
  rw [h₂, h₃, ← add_assoc, add_comm (Module.length A N₁)]

/-- An injective linear map between modules of the same finite length is surjective: its
cokernel has length zero. -/
theorem surjective_of_injective_of_length_eq {N : Type*} [AddCommGroup N] [Module A N]
    {f : M →ₗ[A] N} (hf : Function.Injective f) (hM : Module.length A M ≠ ⊤)
    (h : Module.length A M = Module.length A N) : Function.Surjective f := by
  have hlen := Module.length_eq_add_of_exact _ _ hf (Submodule.mkQ_surjective _)
    (LinearMap.exact_map_mkQ_range f)
  rw [← h] at hlen
  rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff,
    ← Module.length_eq_zero_iff (R := A)]
  exact WithTop.add_left_cancel hM (hlen.symm.trans (add_zero _).symm)

/-- A surjective linear map between modules of the same finite length is injective: its kernel
has length zero. -/
theorem injective_of_surjective_of_length_eq {N : Type*} [AddCommGroup N] [Module A N]
    {f : M →ₗ[A] N} (hf : Function.Surjective f) (hN : Module.length A N ≠ ⊤)
    (h : Module.length A M = Module.length A N) : Function.Injective f := by
  have hlen := Module.length_eq_add_of_exact _ _ (LinearMap.ker f).injective_subtype hf
    (LinearMap.exact_subtype_ker_map f)
  rw [h] at hlen
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot,
    ← Module.length_eq_zero_iff (R := A)]
  exact WithTop.add_right_cancel hN (hlen.symm.trans (zero_add _).symm)

/-- The middle term of an exact sequence `N ⟶ M ⟶ P` is no longer than the two outer terms
together. -/
theorem length_le_add_of_exact {N P : Type*} [AddCommGroup N] [Module A N] [AddCommGroup P]
    [Module A P] {f : N →ₗ[A] M} {g : M →ₗ[A] P} (h : Function.Exact f g) :
    Module.length A M ≤ Module.length A N + Module.length A P := by
  rw [g.length_eq_length_ker_add_length_range, h.linearMap_ker_eq]
  exact add_le_add (Module.length_le_of_surjective _ f.surjective_rangeRestrict)
    (Module.length_le_of_injective _ (LinearMap.range g).injective_subtype)

/-- In an exact pair, finite length of both outer modules implies finite length of the middle. -/
theorem length_ne_top_of_exact {N P : Type*} [AddCommGroup N] [Module A N] [AddCommGroup P]
    [Module A P] {f : N →ₗ[A] M} {g : M →ₗ[A] P} (h : Function.Exact f g)
    (hn : Module.length A N ≠ ⊤) (hp : Module.length A P ≠ ⊤) :
    Module.length A M ≠ ⊤ :=
  ne_top_of_le_ne_top (by simpa [ENat.add_eq_top] using And.intro hn hp)
    (length_le_add_of_exact h)

/-- **Lengths along a cyclic six-term exact sequence.** The sum of the lengths at alternate
positions equals that at the remaining positions, without a finite-length hypothesis. Adapted from
GromovWitten, `GromovWitten/Algebra/Herbrand.lean` (Apache 2.0). -/
theorem length_add_length_add_length_eq_of_cyclic_exact {A₀ B₀ C₀ A₁ B₁ C₁ : Type*}
    [AddCommGroup A₀] [Module A A₀] [AddCommGroup B₀] [Module A B₀] [AddCommGroup C₀]
    [Module A C₀] [AddCommGroup A₁] [Module A A₁] [AddCommGroup B₁] [Module A B₁]
    [AddCommGroup C₁] [Module A C₁] {f₀ : A₀ →ₗ[A] B₀} {g₀ : B₀ →ₗ[A] C₀}
    {δ₀ : C₀ →ₗ[A] A₁} {f₁ : A₁ →ₗ[A] B₁} {g₁ : B₁ →ₗ[A] C₁}
    {δ₁ : C₁ →ₗ[A] A₀}
    (h₀ : Function.Exact f₀ g₀) (h₁ : Function.Exact g₀ δ₀) (h₂ : Function.Exact δ₀ f₁)
    (h₃ : Function.Exact f₁ g₁) (h₄ : Function.Exact g₁ δ₁) (h₅ : Function.Exact δ₁ f₀) :
    Module.length A A₀ + Module.length A C₀ + Module.length A B₁ =
      Module.length A B₀ + Module.length A A₁ + Module.length A C₁ := by
  rw [f₀.length_eq_length_ker_add_length_range, g₀.length_eq_length_ker_add_length_range,
    δ₀.length_eq_length_ker_add_length_range, f₁.length_eq_length_ker_add_length_range,
    g₁.length_eq_length_ker_add_length_range, δ₁.length_eq_length_ker_add_length_range,
    h₀.linearMap_ker_eq, h₁.linearMap_ker_eq, h₂.linearMap_ker_eq,
    h₃.linearMap_ker_eq, h₄.linearMap_ker_eq, h₅.linearMap_ker_eq]
  ac_rfl

/-- An injective linear map `f` identifies `N ⧸ (N ⊓ P)` with `f(N) ⧸ (f(N) ⊓ f(P))`, so these
have the same length. -/
theorem length_quotient_comap_subtype_map {M' : Type*} [AddCommGroup M'] [Module A M']
    {f : M →ₗ[A] M'} (hf : Function.Injective f) (N P : Submodule A M) :
    Module.length A (↥(N.map f) ⧸ (P.map f).comap (N.map f).subtype) =
      Module.length A (↥N ⧸ P.comap N.subtype) := by
  have hr : LinearMap.range (f ∘ₗ N.subtype) = N.map f := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hc : ((P.comap N.subtype).map (f ∘ₗ N.subtype)).comap (N.map f).subtype =
      (P.map f).comap (N.map f).subtype := by
    rw [Submodule.map_comp, Submodule.map_comap_subtype, Submodule.map_inf f hf,
      Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
  have hφ : Function.Injective (f ∘ₗ N.subtype) := hf.comp N.injective_subtype
  rw [← length_quotient_comap_subtype_range_map hφ, hr, hc]

/-- For submodules `P ≤ Q ≤ N`, the quotient `N ⧸ P` is filtered by `Q ⧸ P` and `N ⧸ Q`. -/
theorem length_quotient_comap_subtype_eq_add {P Q N : Submodule A M} (hPQ : P ≤ Q) (hQN : Q ≤ N) :
    Module.length A (↥N ⧸ P.comap N.subtype) =
      Module.length A (↥Q ⧸ P.comap Q.subtype) + Module.length A (↥N ⧸ Q.comap N.subtype) := by
  rw [length_quotient_eq_length_quotient_comap_subtype_add (Submodule.comap_mono hPQ),
    ← length_quotient_comap_subtype_map N.injective_subtype, Submodule.map_comap_subtype,
    Submodule.map_comap_subtype, inf_eq_right.2 hQN, inf_eq_right.2 (hPQ.trans hQN)]

/-- A finite module has finite length, so its length is the cast of a natural number. -/
@[simp]
theorem natCast_length_toNat_of_finite [Finite M] :
    ((Module.length A M).toNat : ℕ∞) = Module.length A M :=
  have : IsArtinian A M := isArtinian_of_finite
  have : IsNoetherian A M := isNoetherian_of_finite A M
  ENat.natCast_toNat Module.length_ne_top

/-- If `x` is not a right zero divisor, that is, `a * x = 0` only for `a = 0`, then the quotient of
`A` by the left ideal `(x ^ n)` has `n` times the length of `A ⧸ (x)`. For commutative `A` this is
`Ring.ord_pow` read through the definition of `Ring.ord`. -/
theorem length_quotient_span_pow_eq {x : A} (hx : x ∈ nonZeroDivisorsRight A) (n : ℕ) :
    Module.length A (A ⧸ Ideal.span {x ^ n}) = n * Module.length A (A ⧸ Ideal.span {x}) := by
  induction n with
  | zero => simp [Submodule.Quotient.subsingleton_iff]
  | succ n ih =>
    -- Right multiplication by `x ^ n` identifies `A ⧸ (x)` with `(x ^ n) ⧸ (x ^ (n + 1))`.
    let f := LinearMap.toSpanSingleton A A (x ^ n)
    have hf : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun a ha =>
      (mem_nonZeroDivisorsRight_iff A).mp (pow_mem hx n) a
        (by simpa only [f, LinearMap.toSpanSingleton_apply, smul_eq_mul] using ha)
    have hrange : LinearMap.range f = Ideal.span {x ^ n} := LinearMap.range_toSpanSingleton _
    have hmap : Submodule.map f (Ideal.span {x}) = Ideal.span {x ^ (n + 1)} := by
      rw [← Ideal.submodule_span_eq, Submodule.map_span, Set.image_singleton,
        LinearMap.toSpanSingleton_apply, smul_eq_mul, ← pow_succ', Ideal.submodule_span_eq]
    have hle : Ideal.span {x ^ (n + 1)} ≤ Ideal.span {x ^ n} := by
      rw [← hmap, ← hrange]
      exact LinearMap.map_le_range
    rw [length_quotient_eq_length_quotient_comap_subtype_add hle, ih, ← hrange, ← hmap,
      length_quotient_comap_subtype_range_map hf, Nat.cast_succ, add_mul, one_mul, add_comm]

end Ring

section CommSemiring

open scoped Pointwise

variable {A M : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M]

/-- `aN`, written as the image of the submodule `N` under multiplication by `a`, is the pointwise
scalar multiple `a • N`. This is the only bridge between the two readings of `aN`; the rest of
this file meets Mathlib's pointwise API through it. -/
theorem map_lsmul_eq_smul (N : Submodule A M) (a : A) :
    N.map (LinearMap.lsmul A M a) = a • N := by
  rw [Submodule.pointwise_smul_def]
  exact congrArg (fun f : M →ₗ[A] M => Submodule.map f N) (LinearMap.ext fun _ => rfl)

/-- `aM`, written as the range of multiplication by `a`, is the pointwise scalar multiple
`a • ⊤` that Mathlib's `QuotSMulTop` quotients by. -/
theorem range_lsmul_eq_smul_top (a : A) :
    LinearMap.range (LinearMap.lsmul A M a) = a • (⊤ : Submodule A M) := by
  rw [← map_lsmul_eq_smul, Submodule.map_top]

/-- For a submodule `N`, the elements of `N` lying in `aN` computed in the ambient module are
exactly the elements of `aN` computed in `N`. -/
@[simp]
theorem comap_subtype_map_lsmul (N : Submodule A M) (a : A) :
    Submodule.comap N.subtype (N.map (LinearMap.lsmul A M a))
      = LinearMap.range (LinearMap.lsmul A ↥N a) := by
  ext y
  simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map,
    LinearMap.mem_range, LinearMap.lsmul_apply]
  constructor
  · rintro ⟨z, hz, hzy⟩
    exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z : M), z.property, rfl⟩

end CommSemiring

section CommRing

open scoped Pointwise

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- The length of `M ⧸ aM` depends on `M` only through its linear equivalence class.

This proves nothing that Mathlib does not: it is `QuotSMulTop.congr` read through
`range_lsmul_eq_smul_top`, and exists only so that the change of spelling is not repeated at each
call site. It is stated forward-only, because rewriting back out of a `QuotSMulTop`-shaped goal is
not type-correct — the `AddCommGroup` instance on the quotient depends on the submodule being
rewritten. -/
theorem length_quotient_lsmul_congr {N : Type*} [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N)
    (a : A) :
    Module.length A (M ⧸ LinearMap.range (LinearMap.lsmul A M a))
      = Module.length A (N ⧸ LinearMap.range (LinearMap.lsmul A N a)) := by
  rw [range_lsmul_eq_smul_top, range_lsmul_eq_smul_top]
  exact (QuotSMulTop.congr a e).length_eq

/-- For submodules `N, U, Θ` and a scalar `c`, multiplication by `c` maps `N ⧸ (N ⊓ U + N ⊓ Θ)`
onto `cN ⧸ (cN ⊓ U + cN ⊓ Θ)`, so the latter is no longer. -/
theorem length_quotient_smul_le (c : A) (N U Θ : Submodule A M) :
    Module.length A (↥(c • N) ⧸ ((c • N) ⊓ U ⊔ (c • N) ⊓ Θ).comap (c • N).subtype) ≤
      Module.length A (↥N ⧸ (N ⊓ U ⊔ N ⊓ Θ).comap N.subtype) := by
  -- `c • N` is, by `Submodule.pointwise_smul_def`, the image of `N` under multiplication by `c`
  let g : ↥N →ₗ[A] ↥(c • N) := (DistribSMul.toLinearMap A M c).submoduleMap N
  have hgx (x : ↥N) : (g x : M) = c • (x : M) :=
    (LinearMap.submoduleMap_coe_apply _ x).trans (DistribSMul.toLinearMap_apply ..)
  have hg : Function.Surjective g := LinearMap.submoduleMap_surjective _ N
  have hle : (N ⊓ U ⊔ N ⊓ Θ).comap N.subtype ≤
      (((c • N) ⊓ U ⊔ (c • N) ⊓ Θ).comap (c • N).subtype).comap g := by
    intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hx
    rw [Submodule.mem_comap, Submodule.mem_comap, Submodule.subtype_apply, hgx,
      ← N.subtype_apply x, ← hab, smul_add]
    exact add_mem
      (Submodule.mem_sup_left (Submodule.mem_inf.2
        ⟨Submodule.smul_mem_pointwise_smul _ c N ha.1, U.smul_mem c ha.2⟩))
      (Submodule.mem_sup_right (Submodule.mem_inf.2
        ⟨Submodule.smul_mem_pointwise_smul _ c N hb.1, Θ.smul_mem c hb.2⟩))
  refine Module.length_le_of_surjective (Submodule.mapQ _ _ g hle) fun y ↦ ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨x, rfl⟩ := hg y
  exact ⟨Submodule.Quotient.mk x, Submodule.mapQ_apply _ _ _ x⟩

/-- **Reduction of the length of `M ⧸ aM` to finitely generated submodules.** -/
theorem length_quotient_lsmul_le_of_forall_fg {a : A} {c : ℕ∞} (h : ∀ N : Submodule A M, N.FG →
      Module.length A (↥N ⧸ LinearMap.range (LinearMap.lsmul A ↥N a)) ≤ c) :
    Module.length A (M ⧸ LinearMap.range (LinearMap.lsmul A M a)) ≤ c := by
  set P : Submodule A M := LinearMap.range (LinearMap.lsmul A M a)
  refine length_le_of_forall_fg fun Q hQ => ?_
  -- A finitely generated submodule of `M ⧸ aM` is the image of a finitely generated `N ≤ M`.
  obtain ⟨s, hs⟩ := hQ
  choose g hg using Submodule.mkQ_surjective P
  set N : Submodule A M := Submodule.span A (g '' (s : Set (M ⧸ P))) with hN
  have hNfg : N.FG := Submodule.fg_span (s.finite_toSet.image _)
  have hQeq : Q = N.map P.mkQ := by
    rw [hN, Submodule.map_span, ← hs, ← Set.image_comp]
    congr 1
    simp [hg]
  have hle : LinearMap.range (LinearMap.lsmul A ↥N a) ≤ Submodule.comap N.subtype P := by
    rintro y ⟨z, rfl⟩
    exact ⟨(z : M), rfl⟩
  calc Module.length A ↥Q = Module.length A ↥(N.map P.mkQ) := by rw [hQeq]
    _ = Module.length A (↥N ⧸ Submodule.comap N.subtype P) := length_map_mkQ N P
    _ ≤ Module.length A (↥N ⧸ LinearMap.range (LinearMap.lsmul A ↥N a)) :=
        length_quotient_anti hle
    _ ≤ c := h N hNfg

/-- In a Noetherian ring of Krull dimension at most one, the quotient by an element outside every
minimal prime has finite length. -/
theorem isFiniteLength_quotient_span_singleton_of_notMem_minimalPrimes [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] {x : A} (hx : ∀ p ∈ minimalPrimes A, x ∉ p) :
    IsFiniteLength A (A ⧸ Ideal.span {x}) := by
  rw [isFiniteLength_iff_isNoetherian_isArtinian]
  -- `A ⧸ (x)` has dimension at most zero, so it is an Artinian ring.
  suffices IsArtinianRing (A ⧸ Ideal.span {x}) from
    ⟨isNoetherian_quotient (Ideal.span {x}),
      isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := .span {x}))⟩
  rw [isArtinianRing_iff_krullDimLE_zero, Ring.KrullDimLE, Order.krullDimLE_iff,
    ← ENat.WithBot.add_le_add_one_right_iff, Nat.cast_zero, zero_add]
  exact (ringKrullDim_quotient_span_singleton_succ_le_of_notMem_minimalPrimes hx).trans
    Order.KrullDimLE.krullDim_le

/-- In a Noetherian ring of Krull dimension at most one, the quotient by an ideal containing an
element outside every minimal prime has finite length. -/
theorem isFiniteLength_quotient_of_mem_of_notMem_minimalPrimes [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] (I : Ideal A) {x : A} (hxI : x ∈ I)
    (hx : ∀ p ∈ minimalPrimes A, x ∉ p) : IsFiniteLength A (A ⧸ I) := by
  have hle : Ideal.span {x} ≤ I := (Ideal.span_singleton_le_iff_mem I).mpr hxI
  exact (isFiniteLength_quotient_span_singleton_of_notMem_minimalPrimes hx).of_surjective
    (f := Submodule.factor hle) (Submodule.factor_surjective hle)

/-- In a Noetherian ring of Krull dimension at most one, the quotient by an ideal containing a
non-zero-divisor has finite length. -/
theorem isFiniteLength_quotient_of_nonZeroDivisor_mem [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    (I : Ideal A) {x : A} (hxI : x ∈ I) (hx : x ∈ nonZeroDivisors A) :
    IsFiniteLength A (A ⧸ I) :=
  isFiniteLength_quotient_of_mem_of_notMem_minimalPrimes I hxI fun _ hp hxp ↦
    notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hxp hp hx

/-- In a Noetherian ring of Krull dimension at most one, a finitely generated module whose
annihilator contains an element outside every minimal prime has finite length. -/
theorem isFiniteLength_of_mem_annihilator_of_notMem_minimalPrimes [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] [Module.Finite A M] {x : A} (hxM : x ∈ Module.annihilator A M)
    (hx : ∀ p ∈ minimalPrimes A, x ∉ p) : IsFiniteLength A M := by
  -- `M` is a finitely generated module over the Artinian ring `A ⧸ Ann(M)`, a quotient of
  -- `A ⧸ (x)`.
  let _ := Module.quotientAnnihilator (R := A) (M := M)
  obtain ⟨-, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (isFiniteLength_quotient_of_mem_of_notMem_minimalPrimes _ hxM hx)
  have : IsArtinianRing (A ⧸ Module.annihilator A M) := isArtinian_of_tower A inferInstance
  have : Module.Finite (A ⧸ Module.annihilator A M) M :=
    Module.Finite.of_restrictScalars_finite A _ M
  have : IsArtinian A M :=
    isArtinian_of_surjective_algebraMap (R := A ⧸ Module.annihilator A M)
      Ideal.Quotient.mk_surjective
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, this⟩

/-- In a Noetherian ring of Krull dimension at most one, a finitely generated module whose
annihilator contains a non-zero-divisor has finite length. -/
theorem isFiniteLength_of_nonZeroDivisor_mem_annihilator [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] [Module.Finite A M] {x : A} (hxM : x ∈ Module.annihilator A M)
    (hx : x ∈ nonZeroDivisors A) : IsFiniteLength A M :=
  isFiniteLength_of_mem_annihilator_of_notMem_minimalPrimes hxM fun _ hp hxp ↦
    notMem_nonZeroDivisors_of_mem_mem_minimalPrimes hxp hp hx

/-- In a Noetherian ring of Krull dimension at most one, the `x`-torsion of a finitely generated
module has finite length when `x` lies outside every minimal prime. -/
theorem isFiniteLength_torsionBy_of_notMem_minimalPrimes [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] [Module.Finite A M] {x : A} (hx : ∀ p ∈ minimalPrimes A, x ∉ p) :
    IsFiniteLength A (Submodule.torsionBy A M x) :=
  isFiniteLength_of_mem_annihilator_of_notMem_minimalPrimes (Module.mem_annihilator.mpr fun m ↦
    Subtype.ext ((Submodule.mem_torsionBy_iff _ _).mp m.property)) hx

/-- In a Noetherian ring of Krull dimension at most one, the quotient `M ⧸ xM` of a finitely
generated module has finite length when `x` lies outside every minimal prime. -/
theorem isFiniteLength_quotSMulTop_of_notMem_minimalPrimes [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] [Module.Finite A M] {x : A} (hx : ∀ p ∈ minimalPrimes A, x ∉ p) :
    IsFiniteLength A (QuotSMulTop x M) :=
  isFiniteLength_of_mem_annihilator_of_notMem_minimalPrimes
    (QuotSMulTop.mem_annihilator (M := M) x) hx

/-- In a Noetherian ring of Krull dimension at most one, a finitely generated torsion module has
finite length. -/
theorem _root_.Module.IsTorsion.isFiniteLength [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [Module.Finite A M] (hM : Module.IsTorsion A M) : IsFiniteLength A M := by
  obtain ⟨x, hxM, hx⟩ := Submodule.annihilator_top_inter_nonZeroDivisors hM
  rw [SetLike.mem_coe, Submodule.annihilator_top] at hxM
  exact isFiniteLength_of_nonZeroDivisor_mem_annihilator hxM hx

/-- In a Noetherian ring of Krull dimension at most one, the kernel of a localization `ι : M → V`
of a finitely generated module at the non-zero-divisors has finite length: it is the torsion of
`M`. -/
theorem _root_.IsLocalizedModule.isFiniteLength_ker [IsNoetherianRing A] [Ring.KrullDimLE 1 A]
    [Module.Finite A M] {V : Type*} [AddCommGroup V] [Module A V] (ι : M →ₗ[A] V)
    [IsLocalizedModule (nonZeroDivisors A) ι] : IsFiniteLength A (LinearMap.ker ι) := by
  refine Module.IsTorsion.isFiniteLength fun x ↦ ?_
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors A) ι).1 x.property
  exact ⟨s, Subtype.ext hs⟩

/-- Multiplying an ideal `I` by `a` raises its colength by at most the colength of `(a)`:
`A ⧸ a • I` is an extension of `A ⧸ (a)` by the image of multiplication by `a` on `A ⧸ I`. Mathlib's
`Ring.ord_mul` proves the equality for a non-zero-divisor `a` and a principal ideal `I` from the
same exact sequence. -/
theorem length_quotient_smul_ideal_le_add (a : A) (I : Ideal A) :
    Module.length A (A ⧸ a • I) ≤
      Module.length A (A ⧸ I) + Module.length A (A ⧸ Ideal.span {a}) :=
  length_le_add_of_exact (Ideal.exact_mulQuot_quotOfMul I)

end CommRing

/-- For a domain `B` finite over a Noetherian domain `A` of dimension at most one, `B ⧸ bB` has
finite `A`-length for `b ≠ 0`. -/
theorem isFiniteLength_quotient_span_singleton {A B : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Ring.KrullDimLE 1 A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] {b : B} (hb : b ≠ 0) :
    IsFiniteLength A (B ⧸ Ideal.span {b}) := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.under_ne_bot_of_integral_mem hb (Ideal.mem_span_singleton_self b)
      (Algebra.IsIntegral.isIntegral (R := A) b))
  refine isFiniteLength_of_nonZeroDivisor_mem_annihilator (x := a) ?_
    (mem_nonZeroDivisors_of_ne_zero ha0)
  rw [Module.mem_annihilator]
  intro y
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ ha

/-- For a domain `B` finite over a Noetherian domain `A` of dimension at most one, the quotient
`B ⧸ bB` is Artinian for nonzero `b`. -/
theorem isArtinianRing_quotient_span_singleton (A : Type*) {B : Type*} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [Ring.KrullDimLE 1 A] [CommRing B] [IsDomain B] [Algebra A B]
    [Module.Finite A B] {b : B} (hb : b ≠ 0) : IsArtinianRing (B ⧸ Ideal.span {b}) := by
  have : IsArtinian A (B ⧸ Ideal.span {b}) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.1 (isFiniteLength_quotient_span_singleton hb)).2
  exact isArtinian_of_tower A inferInstance

section LocalRing

open _root_.IsLocalRing

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- The residue field of a local ring has length one over the ring. -/
@[simp]
theorem length_residueField_eq_one : Module.length A (ResidueField A) = 1 := by
  rw [Module.length_eq_one_iff, isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective
    (S := ResidueField A) residue_surjective]
  exact instIsSimpleModule _

variable {M : Type*} [AddCommGroup M] [Module A M]

/-- Over a local ring, a covering `N ⋖ P` of submodules multiplies the cardinality by that of the
residue field: `P ⧸ N` is a simple module, hence isomorphic to the residue field. This follows the
proof of Mathlib's `CovBy.length_restrictScalars` (`Mathlib/RingTheory/LocalRing/Length.lean`). -/
theorem _root_.CovBy.natCard_eq_mul_natCard_residueField {N P : Submodule A M} (h : N ⋖ P) :
    Nat.card P = Nat.card N * Nat.card (ResidueField A) := by
  let f : N →ₗ[A] P := Submodule.inclusion h.le
  have key : IsSimpleModule A (P ⧸ LinearMap.range f) := by
    rwa [Submodule.range_inclusion, ← covBy_iff_quot_is_simple h.le]
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp key
  rw [eq_maximalIdeal hm] at e
  rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.range f),
    ← Nat.card_congr (LinearEquiv.ofInjective f (Submodule.inclusion_injective h.le)).toEquiv,
    Nat.card_congr e.toEquiv]
  -- The residue field is by definition the quotient by the maximal ideal.
  rfl

/-- **The cardinality of a module of finite length over a local ring.** If `M` has length `n`
over a local ring `A`, then `M` has `q ^ n` elements, where `q` is the cardinality of the residue
field of `A`. The proof adapts the composition-series induction of Mathlib's
`IsLocalRing.length_restrictScalars`. -/
theorem natCard_eq_pow_of_length_eq {n : ℕ} (h : Module.length A M = n) :
    Nat.card M = Nat.card (ResidueField A) ^ n := by
  obtain ⟨s, hs_bot, hs_top⟩ := isFiniteLength_iff_exists_compositionSeries.mp
    (Module.length_ne_top_iff.mp (h ▸ ENat.natCast_ne_top n))
  have hlen : s.length = n := by
    exact_mod_cast (Module.length_compositionSeries s hs_bot hs_top).trans h
  suffices ∀ k, Nat.card (s k) = Nat.card (ResidueField A) ^ (k : ℕ) by
    rw [← hlen, ← Fin.val_last s.length, ← this, ← RelSeries.last, hs_top]
    exact Nat.card_congr (LinearEquiv.ofTop ⊤ rfl).toEquiv.symm
  intro k
  induction k using Fin.induction with
  | zero => rw [← RelSeries.head, hs_bot]; simp
  | succ i hi =>
    rw [Fin.val_succ, pow_succ, ← Fin.val_castSucc, ← hi]
    exact (s.step i).natCard_eq_mul_natCard_residueField

/-- Over a local ring with finite residue field, a module of length `n : ℕ` is a finite set. -/
theorem finite_of_length_eq [Finite (ResidueField A)] {n : ℕ} (h : Module.length A M = n) :
    Finite M :=
  Nat.finite_of_card_ne_zero <| by
    rw [natCard_eq_pow_of_length_eq h]
    exact pow_ne_zero _ Nat.card_pos.ne'

/-- A finite module over a local ring `A` has `q ^ ℓ` elements, where `q` is the cardinality of the
residue field and `ℓ` the (finite) length of the module. -/
theorem natCard_eq_pow_length_toNat [Finite M] :
    Nat.card M = Nat.card (ResidueField A) ^ (Module.length A M).toNat :=
  natCard_eq_pow_of_length_eq natCast_length_toNat_of_finite.symm

/-- Over a local ring whose residue field is finite with `q` elements, a module has length `n`
exactly when it has `q ^ n` elements. -/
theorem length_eq_iff_natCard_eq_pow [Finite (ResidueField A)] (n : ℕ) :
    Module.length A M = n ↔ Nat.card M = Nat.card (ResidueField A) ^ n := by
  refine ⟨natCard_eq_pow_of_length_eq, fun h ↦ ?_⟩
  have hq : 1 < Nat.card (ResidueField A) := Finite.one_lt_card
  have : Finite M := Nat.finite_of_card_ne_zero (by rw [h]; positivity)
  rw [natCard_eq_pow_length_toNat (A := A)] at h
  rw [← natCast_length_toNat_of_finite, Nat.pow_right_injective hq h]

/-- **Lengths are bounded through orders.** Over a local ring, a finite module `M` and modules
`N`, `P` with `#M ≤ #N · #P` satisfy `length M ≤ length N + length P`. (`N` and `P` are then
finite, as `Nat.card` vanishes on infinite types.) -/
theorem length_le_length_add_length_of_natCard_le_mul {N P : Type*} [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P] [Finite M] (h : Nat.card M ≤ Nat.card N * Nat.card P) :
    Module.length A M ≤ Module.length A N + Module.length A P := by
  have hNP : Nat.card N * Nat.card P ≠ 0 := (Nat.card_pos.trans_le h).ne'
  have : Finite N := Nat.finite_of_card_ne_zero (left_ne_zero_of_mul hNP)
  have : Finite P := Nat.finite_of_card_ne_zero (right_ne_zero_of_mul hNP)
  rw [← natCast_length_toNat_of_finite (M := M), ← natCast_length_toNat_of_finite (M := N),
    ← natCast_length_toNat_of_finite (M := P)]
  rw [natCard_eq_pow_length_toNat (A := A) (M := M), natCard_eq_pow_length_toNat (A := A) (M := N),
    natCard_eq_pow_length_toNat (A := A) (M := P), ← pow_add] at h
  by_cases hfin : Finite (ResidueField A)
  · exact_mod_cast (Nat.pow_le_pow_iff_right Finite.one_lt_card).mp h
  · -- With an infinite residue field, every finite module has length `0`.
    have : Infinite (ResidueField A) := not_finite_iff_infinite.mp hfin
    have hM := natCard_eq_pow_length_toNat (A := A) (M := M)
    rw [Nat.card_eq_zero_of_infinite (α := ResidueField A)] at hM
    have h0 : (Module.length A M).toNat = 0 := by
      by_contra hne
      exact Nat.card_pos.ne' (hM.trans (zero_pow hne))
    simp [h0]

/-- Over a local ring with finite residue field, an infinite module has infinite length. -/
@[simp]
theorem length_eq_top_of_infinite [Finite (ResidueField A)] [Infinite M] :
    Module.length A M = ⊤ := by
  by_contra h
  exact (ENat.ne_top_iff_exists.1 h).elim fun _ hn ↦
    not_finite_iff_infinite.2 ‹_› (finite_of_length_eq (A := A) hn.symm)

/-- Over a local ring, a finite module `M` with at most as many elements as `N` has length at
most that of `N`: the case `P = 0` of `TauCeti.length_le_length_add_length_of_natCard_le_mul`. -/
theorem length_le_of_natCard_le {N : Type*} [AddCommGroup N] [Module A N] [Finite M]
    (h : Nat.card M ≤ Nat.card N) : Module.length A M ≤ Module.length A N := by
  simpa using length_le_length_add_length_of_natCard_le_mul (A := A) (P := Unit) (by simpa using h)

/-- Over a local ring with finite residue field, `#M ∣ #N` gives `length M ≤ length N`: as
`Nat.card` vanishes on infinite types, either `N` is infinite or both are finite and `#M ≤ #N`. -/
theorem length_le_of_natCard_dvd [Finite (ResidueField A)] {N : Type*} [AddCommGroup N]
    [Module A N] (h : Nat.card M ∣ Nat.card N) : Module.length A M ≤ Module.length A N := by
  cases finite_or_infinite N
  · have : Finite M := Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero Nat.card_pos.ne' h)
    exact length_le_of_natCard_le (Nat.le_of_dvd Nat.card_pos h)
  · simp

end LocalRing

end TauCeti

namespace Ideal

section Ring

variable {A : Type*} [Ring A]

/-- The quotient of a ring by a maximal left ideal has length one over the ring, being a simple
module. -/
@[simp]
theorem length_quotient_eq_one (m : Ideal A) [m.IsMaximal] : Module.length A (A ⧸ m) = 1 :=
  Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr IsMaximal.out)

end Ring

section CommRing

variable {A : Type*} [CommRing A]

/-- **A quotient inside a non-maximal prime has infinite length.** If `I ≤ P` for a prime `P` that
is not maximal, then `A ⧸ I` has infinite length: it surjects onto the domain `A ⧸ P`, which is
not a field and hence not Artinian. -/
theorem length_quotient_eq_top_of_le {I : Ideal A} (P : Ideal A) [P.IsPrime]
    (hP : ¬ P.IsMaximal) (hIP : I ≤ P) : Module.length A (A ⧸ I) = ⊤ := by
  refine eq_top_iff.mpr (le_of_eq_of_le ?_
    (Module.length_le_of_surjective _ (Submodule.factor_surjective hIP)))
  by_contra h
  have : IsArtinianRing (A ⧸ P) :=
    isArtinian_of_tower A
      (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp (Ne.symm h))).2
  exact hP (Ideal.Quotient.maximal_of_isField P (IsArtinianRing.isField_of_isDomain _))

/-- **A quotient by a power of a finitely generated maximal ideal has finite length.** If `𝔪` is a
finitely generated maximal ideal of `A`, then `A ⧸ 𝔪 ⁿ` has finite length over `A` for every `n`,
with no noetherian hypothesis: each layer `𝔪 ⁿ ⧸ 𝔪 ⁿ⁺¹` is a quotient of `𝔪 ⁿ ⧸ 𝔪 𝔪 ⁿ`, a finite
vector space over the field `A ⧸ 𝔪`. -/
theorem isFiniteLength_quotient_pow_of_fg (m : Ideal A) [m.IsMaximal] (hm : m.FG) (n : ℕ) :
    IsFiniteLength A (A ⧸ m ^ n) := by
  induction n with
  | zero =>
    have : Subsingleton (A ⧸ m ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      infer_instance
    exact .of_subsingleton
  | succ n ih =>
    let := Ideal.Quotient.field m
    set N := (m • ⊤ : Submodule A (m ^ n : Ideal A))
    -- `𝔪ⁿ ⧸ 𝔪 𝔪ⁿ` is a finite-dimensional vector space over `A ⧸ 𝔪`.
    have : Module.Finite A (m ^ n : Ideal A) := Module.Finite.iff_fg.mpr (hm.pow (n := n))
    have : Module.Finite (A ⧸ m) ((m ^ n : Ideal A) ⧸ N) :=
      Module.Finite.of_restrictScalars_finite A _ _
    have hQ : Module.length A ((m ^ n : Ideal A) ⧸ N) ≠ ⊤ := by
      rw [Module.length_eq_of_surjective (R := A ⧸ m) Ideal.Quotient.mk_surjective,
        Module.length_ne_top_iff]
      exact ((IsArtinianRing.tfae _ _).out 1 4).mp ‹_›
    have hle : N ≤ Submodule.comap (m ^ n : Ideal A).subtype (m ^ (n + 1)) :=
      Submodule.smul_le.mpr fun r hr x _ ↦ by
        simpa [pow_succ'] using Ideal.mul_mem_mul hr x.property
    rw [← Module.length_ne_top_iff] at ih ⊢
    rw [TauCeti.length_quotient_eq_length_quotient_comap_subtype_add
      (Ideal.pow_le_pow_right (I := m) n.le_succ)]
    refine WithTop.add_ne_top.mpr ⟨ne_top_of_le_ne_top hQ ?_, ih⟩
    exact Module.length_le_of_surjective (Submodule.factor hle) (Submodule.factor_surjective hle)

end CommRing

section NoetherianRing

variable {A : Type*} [CommRing A] [IsNoetherianRing A]

/-- **A quotient by an ideal with maximal radical has finite length.** Let `A` be a noetherian ring
and `I` an ideal whose radical is a maximal ideal `𝔪`, so that `I` is `𝔪`-primary. Then `A ⧸ I`
has finite length over `A`. -/
theorem isFiniteLength_quotient_of_isMaximal_radical (I : Ideal A) (hI : I.radical.IsMaximal) :
    IsFiniteLength A (A ⧸ I) := by
  -- `𝔪` is the only prime over `I`, so `A ⧸ I` is a noetherian ring of dimension zero.
  have : Ring.KrullDimLE 0 (A ⧸ I) :=
    krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr fun J hJ ↦ by
      have := hI.isPrime
      rw [← radical_minimalPrimes, minimalPrimes_eq_subsingleton_self] at hJ
      exact Set.mem_singleton_iff.mp hJ ▸ hI
  have : IsArtinianRing (A ⧸ I) := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, isArtinian_of_surjective_algebraMap (Ideal.Quotient.mk_surjective (I := I))⟩

/-- **A finite module modulo an ideal with maximal radical has finite length.** Let `A` be a
noetherian ring, `I` an ideal whose radical is a maximal ideal and `M` a finite `A`-module. Then
`M ⧸ I M` is a finite module over the Artinian ring `A ⧸ I`, so it has finite length over `A`. -/
theorem isFiniteLength_quotient_smul_top_of_isMaximal_radical (I : Ideal A)
    (hI : I.radical.IsMaximal) (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    IsFiniteLength A (M ⧸ (I • ⊤ : Submodule A M)) := by
  have hA := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (isFiniteLength_quotient_of_isMaximal_radical I hI)
  have : IsArtinianRing (A ⧸ I) := isArtinian_of_tower A hA.2
  have : Module.Finite (A ⧸ I) (M ⧸ (I • ⊤ : Submodule A M)) :=
    Module.Finite.of_restrictScalars_finite A _ _
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, isArtinian_of_surjective_algebraMap (R := A ⧸ I) Ideal.Quotient.mk_surjective⟩

end NoetherianRing

section NoetherianLocalRing

open _root_.IsLocalRing

variable {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- Every quotient of a noetherian local ring by a power of its maximal ideal has finite length,
as the maximal ideal is finitely generated. -/
theorem _root_.TauCeti.isFiniteLength_quotient_maximalIdeal_pow (n : ℕ) :
    IsFiniteLength A (A ⧸ maximalIdeal A ^ n) :=
  isFiniteLength_quotient_pow_of_fg _ (IsNoetherian.noetherian _) n

/-- The quotient of a noetherian local ring by a power of its maximal ideal is an Artinian ring,
being of finite length over the ring. -/
instance _root_.TauCeti.isArtinianRing_quotient_maximalIdeal_pow (n : ℕ) :
    IsArtinianRing (A ⧸ maximalIdeal A ^ n) :=
  isArtinian_of_tower A
    (isFiniteLength_iff_isNoetherian_isArtinian.mp
      (TauCeti.isFiniteLength_quotient_maximalIdeal_pow n)).2

end NoetherianLocalRing

section Localization

variable {A : Type*} [CommRing A]

/-- **The localization of `A ⧸ 𝔭` at `𝔭` has length one.** For a prime `𝔭` of a commutative ring
`A`, the localization `(A ⧸ 𝔭)_𝔭` is the quotient of `A_𝔭` by `𝔭 A_𝔭`, its maximal ideal, so it is
the residue field of `A_𝔭` and a simple `A_𝔭`-module. -/
@[simp]
theorem length_localizedModule_quotient_eq_one (𝔭 : Ideal A) [𝔭.IsPrime] :
    Module.length (Localization.AtPrime 𝔭) (LocalizedModule 𝔭.primeCompl (A ⧸ 𝔭)) = 1 := by
  have := IsLocalization.linearMap_compatibleSMul 𝔭.primeCompl (Localization.AtPrime 𝔭)
  let e := (IsLocalizedModule.linearEquiv 𝔭.primeCompl
    (𝔭.toLocalizedQuotient' (Localization.AtPrime 𝔭) 𝔭.primeCompl
      (Algebra.linearMap A (Localization.AtPrime 𝔭)))
    (LocalizedModule.mkLinearMap 𝔭.primeCompl (A ⧸ 𝔭))).restrictScalars (Localization.AtPrime 𝔭)
  rw [← e.length_eq, Ideal.localized'_eq_map, Localization.AtPrime.map_eq_maximalIdeal,
    length_quotient_eq_one]

/-- **The localization of `A ⧸ I` away from `V(I)` vanishes.** For an ideal `I` and a prime `𝔮`
not containing `I`, the localization `(A ⧸ I)_𝔮` has length zero over `A_𝔮`: `𝔮` lies outside the
support `V(I)` of `A ⧸ I`. -/
theorem length_localizedModule_quotient_eq_zero (I : Ideal A) {𝔮 : Ideal A} [𝔮.IsPrime]
    (h : ¬ I ≤ 𝔮) :
    Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl (A ⧸ I)) = 0 :=
  Module.length_eq_zero_iff.mpr <| (Module.notMem_support_iff (p := ⟨𝔮, ‹_›⟩)).mp <| by
    rwa [Module.support_eq_zeroLocus, Ideal.annihilator_quotient, PrimeSpectrum.mem_zeroLocus,
      SetLike.coe_subset_coe]

/-- For an ideal `I` of an `A`-algebra `R` and a prime `q` of `R ⧸ I` over `m`, the residue
fields of `(R ⧸ I)_q` and `R_m` have the same `A`-length. -/
theorem length_residueField_localization_quotient {A R : Type*} [CommRing A]
    [CommRing R] [Algebra A R] (I : Ideal R) (q : Ideal (R ⧸ I)) [q.IsPrime] :
    Module.length A (IsLocalRing.ResidueField (Localization.AtPrime q)) =
      Module.length A (IsLocalRing.ResidueField
        (Localization.AtPrime (q.comap (Ideal.Quotient.mk I)))) := by
  let e := AlgEquiv.ofBijective (Ideal.ResidueField.mapₐ _ q (Ideal.Quotient.mkₐ A I) rfl)
    (RingHom.SurjectiveOnStalks.residueFieldMap_bijective
      (RingHom.surjectiveOnStalks_of_surjective Ideal.Quotient.mk_surjective) _ q rfl)
  exact e.toLinearEquiv.length_eq.symm

/-- For an `A`-algebra `B` and a maximal ideal `m` of `B`, the residue field of `B_m` and
`B ⧸ m` have the same `A`-length. -/
theorem _root_.MaximalSpectrum.length_residueField_localization_eq {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] (m : MaximalSpectrum B) :
    Module.length A (IsLocalRing.ResidueField (Localization.AtPrime m.asIdeal)) =
      Module.length A (B ⧸ m.asIdeal) := by
  exact ((AlgEquiv.ofBijective (IsScalarTower.toAlgHom A (B ⧸ m.asIdeal) m.asIdeal.ResidueField)
    m.asIdeal.bijective_algebraMap_quotient_residueField).toLinearEquiv).length_eq.symm

/-- **The residue degree as a length.** For a local ring `A`, an `A`-algebra `B`, a maximal
ideal `m` of `B` and a localization `S` of `B` at `m` with a local `A`-algebra structure compatible
with `B`, the `A`-length of `B ⧸ m` is the length of `κ(S)` over `κ(A)`, that is the residue degree
`[κ(S) : κ(A)]` as an extended natural number. -/
theorem _root_.MaximalSpectrum.length_quotient_eq_length_residueField {A B S : Type*}
    [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B] (m : MaximalSpectrum B) [CommRing S]
    [IsLocalRing S] [Algebra B S] [IsLocalization.AtPrime S m.asIdeal] [Algebra A S]
    [IsScalarTower A B S] [IsLocalHom (algebraMap A S)] :
    Module.length A (B ⧸ m.asIdeal) =
      Module.length (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField S) := by
  let e := IsLocalization.algEquiv m.asIdeal.primeCompl (Localization.AtPrime m.asIdeal) S
  let f := IsLocalRing.ResidueField.mapAlgEquiv (e.restrictScalars A)
  rw [← m.length_residueField_localization_eq, f.toLinearEquiv.length_eq,
    Module.length_eq_of_surjective (M := IsLocalRing.ResidueField S)
      (IsLocalRing.residue_surjective (R := A))]

/-- **The residue degree as a natural number.** Under the hypotheses of
`MaximalSpectrum.length_quotient_eq_length_residueField`, the natural-number truncation of the
`A`-length of `B ⧸ m` is `Module.finrank κ(A) κ(S)`. Both sides are zero when `κ(S)` is infinite
over `κ(A)`. -/
theorem _root_.MaximalSpectrum.toNat_length_quotient_eq_finrank_residueField {A B S : Type*}
    [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B] (m : MaximalSpectrum B) [CommRing S]
    [IsLocalRing S] [Algebra B S] [IsLocalization.AtPrime S m.asIdeal] [Algebra A S]
    [IsScalarTower A B S] [IsLocalHom (algebraMap A S)] :
    (Module.length A (B ⧸ m.asIdeal)).toNat =
      Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField S) := by
  rw [m.length_quotient_eq_length_residueField (S := S), Module.length_eq_rank,
    Cardinal.toNat_toENat, Module.finrank]

end Localization

end Ideal

namespace TauCeti

section PositiveKrullDimension

variable {A : Type*} [CommRing A]

/-- **A ring of positive Krull dimension has infinite length over itself**, since a ring of finite
length over itself is Artinian, hence of Krull dimension zero. Positivity cannot be weakened to
`ringKrullDim A ≠ 0`: the trivial ring, whose `ringKrullDim` is `⊥`, has length zero over itself.

In particular the length of a one-dimensional local domain over itself is infinite, which is what
a length read along such a domain, the order of vanishing of an element of it, has to be measured
against. -/
@[simp]
theorem length_self_eq_top_of_ringKrullDim_pos (hpos : 0 < ringKrullDim A) :
    Module.length A A = ⊤ := by
  by_contra h
  have : IsArtinianRing A :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp h)).2
  exact hpos.not_ge (Ring.krullDimLE_iff.mp inferInstance)

end PositiveKrullDimension

end TauCeti

namespace Submodule

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- Length is monotone on submodules. -/
theorem length_mono {N P : Submodule A M} (h : N ≤ P) :
    Module.length A N ≤ Module.length A P :=
  Module.length_le_of_injective (inclusion h) (inclusion_injective h)

/-- A submodule contained in another of the same finite length is equal to it: the inclusion is
an injective map between modules of the same finite length, hence surjective. -/
theorem eq_of_le_of_length_eq {N P : Submodule A M} (h : N ≤ P) (hN : Module.length A N ≠ ⊤)
    (hlen : Module.length A N = Module.length A P) : N = P := by
  have hs := TauCeti.surjective_of_injective_of_length_eq (inclusion_injective h) hN hlen
  rw [← LinearMap.range_eq_top, range_inclusion, comap_subtype_eq_top] at hs
  exact le_antisymm h hs

section TorsionBy

variable {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- The `a`-torsion of `M × N` has the length of the `a`-torsion of `M` plus that of `N`. -/
@[simp]
theorem length_torsionBy_prod (a : A) :
    Module.length A (torsionBy A (M × N) a) =
      Module.length A (torsionBy A M a) + Module.length A (torsionBy A N a) := by
  rw [torsionBy_prod, (prodEquiv _ _).length_eq, Module.length_prod]

/-- The `a`-torsion of a finite product `∀ i, M i` has the length of the sum of the lengths of the
`a`-torsion of the factors. -/
@[simp]
theorem length_torsionBy_pi {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module A (M i)] (a : A) :
    Module.length A (torsionBy A (∀ i, M i) a) = ∑ i, Module.length A (torsionBy A (M i) a) := by
  rw [torsionBy_pi, (piEquiv _).length_eq, Module.length_pi_of_fintype]

/-- A module of finite length is killed by `a` exactly when its `a`-torsion has the length of the
whole module. -/
theorem _root_.Module.isTorsionBy_iff_length_torsionBy_eq {a : A} (hM : Module.length A M ≠ ⊤) :
    Module.IsTorsionBy A M a ↔ Module.length A (torsionBy A M a) = Module.length A M := by
  rw [Module.isTorsionBy_iff_torsionBy_eq_top, ← Module.length_top (R := A) (M := M)]
  refine ⟨fun h ↦ by rw [h], fun h ↦ eq_of_le_of_length_eq le_top ?_ h⟩
  rw [h, Module.length_top]
  exact hM

/-- A linear equivalence preserves the length of the `a`-torsion. -/
theorem _root_.LinearEquiv.length_torsionBy_eq (e : M ≃ₗ[A] N) (a : A) :
    Module.length A (torsionBy A M a) = Module.length A (torsionBy A N a) := by
  have h : (torsionBy A M a).map (e : M →ₗ[A] N) = torsionBy A N a := by
    ext y
    simp [map_equiv_eq_comap_symm, ← map_smul]
  rw [(e.submoduleMap _).length_eq, h]

/-- Along a surjective ring homomorphism `A → S`, the torsion of an `S`-module by the image of `a`
has the same length over `S` as the `a`-torsion has over `A`. -/
theorem length_torsionBy_algebraMap_of_surjective {S : Type*} [CommRing S] [Algebra A S]
    [Module S M] [IsScalarTower A S M] (hS : Function.Surjective (algebraMap A S)) (a : A) :
    Module.length S (torsionBy S M (algebraMap A S a)) = Module.length A (torsionBy A M a) := by
  have h : (torsionBy S M (algebraMap A S a)).restrictScalars A = torsionBy A M a := by
    ext m
    rw [restrictScalars_mem, mem_torsionBy_iff, mem_torsionBy_iff, algebraMap_smul]
  rw [← Module.length_eq_of_surjective (S := A) (R := S) hS, ← h]
  exact ((restrictScalarsEquiv A S M _).restrictScalars A).length_eq.symm

end TorsionBy

section IsDetectedBy

variable {O G B : Type*} [CommRing O] [AddCommGroup B] [Module O B]

/-- A module `Z` of functions detected by a finite set `s` has length at most that of its quotient
by its `C`-torsion plus `#s` times the length of the `C`-torsion of the values. -/
theorem IsDetectedBy.length_le {Z : Submodule O (G → B)} {s : Finset G}
    (hZ : Z.IsDetectedBy s) (C : O) :
    Module.length O Z ≤
      Module.length O (Z ⧸ torsionBy O Z C) + s.card • Module.length O (torsionBy O B C) := by
  rw [Module.length_eq_add_of_exact _ _ (torsionBy O Z C).injective_subtype
    (torsionBy O Z C).mkQ_surjective (LinearMap.exact_subtype_mkQ _), add_comm]
  gcongr
  -- Restriction to `s` embeds the `C`-torsion of `Z` in the functions from `s` to that of `B`.
  let ρ : torsionBy O Z C →ₗ[O] (s → torsionBy O B C) := LinearMap.pi fun g ↦
    LinearMap.codRestrict _ (LinearMap.proj (g : G) ∘ₗ Z.subtype ∘ₗ (torsionBy O Z C).subtype)
      fun x ↦ by
        rw [mem_torsionBy_iff]
        exact congr_fun (congrArg Subtype.val ((mem_torsionBy_iff _ _).1 x.property)) g
  have hρ : Function.Injective ρ := fun x y hxy ↦ by
    have h0 := isDetectedBy_iff.1 hZ _ (sub_mem (x : Z).property (y : Z).property) fun g hg ↦
      sub_eq_zero.2 (congrArg Subtype.val (congr_fun hxy ⟨g, hg⟩))
    exact Subtype.ext (Subtype.ext (sub_eq_zero.1 h0))
  calc Module.length O (torsionBy O Z C) ≤ Module.length O (s → torsionBy O B C) :=
        Module.length_le_of_injective ρ hρ
    _ = s.card • Module.length O (torsionBy O B C) := by simp [nsmul_eq_mul]

end IsDetectedBy

section RestrictScalars

variable (S : Type*) {O M : Type*} [CommRing S] [CommRing O] [IsLocalRing S] [IsLocalRing O]
  [Algebra S O] [IsLocalHom (algebraMap S O)] [AddCommGroup M] [Module S M] [Module O M]
  [IsScalarTower S O M]

/-- Restricting scalars along a local homomorphism `S → O` multiplies the length of
`A ⧸ (A ⊓ B)` by the residue degree. -/
theorem length_quotient_comap_subtype_restrictScalars (A B : Submodule O M) :
    Module.length S
        (A.restrictScalars S ⧸ (B.restrictScalars S).comap (A.restrictScalars S).subtype) =
      Module.length O (A ⧸ B.comap A.subtype) *
        Module.length (IsLocalRing.ResidueField S) (IsLocalRing.ResidueField O) := by
  rw [← IsLocalRing.length_restrictScalars S O]
  -- `A.restrictScalars S` and `A` have the same elements, so the submodule `A ⊓ B` of the first is
  -- by definition the restriction of scalars of the submodule `A ⊓ B` of the second. This is an
  -- identification of types, which Mathlib's `Submodule.restrictScalarsEquiv` also makes by
  -- definitional equality, so there is no lemma to rewrite with.
  exact (Quotient.restrictScalarsEquiv S (B.comap A.subtype)).length_eq

end RestrictScalars

end Submodule

namespace LinearMap

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module S N] {σ : R →+* S} [RingHomSurjective σ]

/-- **A bijective semilinear map preserves length.** Along a surjective ring homomorphism `σ`, a
bijective `σ`-semilinear map identifies the lattices of submodules of its source and target, so
the two modules have the same length. -/
theorem length_eq_of_bijective (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    Module.length R M = Module.length S N := by
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f hf)]

/-- Along a surjective ring homomorphism `σ`, a `σ`-semilinear map between modules of the same
finite length is injective if and only if it is surjective. -/
theorem injective_iff_surjective_of_length_eq (f : M →ₛₗ[σ] N) (hM : Module.length R M ≠ ⊤)
    (h : Module.length R M = Module.length S N) :
    Function.Injective f ↔ Function.Surjective f := by
  refine ⟨fun hf => ?_, fun hf => ?_⟩
  · -- the range has the length of `M`, hence of `N`, so it is everything
    have hr : Module.length R M = Module.length S (range f) :=
      f.rangeRestrict.length_eq_of_bijective
        ⟨fun x y hxy => hf (congrArg Subtype.val hxy), f.surjective_rangeRestrict⟩
    rw [← range_eq_top]
    exact Submodule.eq_of_le_of_length_eq le_top (hr ▸ hM) (by rw [← hr, h, Module.length_top])
  · -- `M ⧸ ker f` has the length of `N`, hence of `M`, so the quotient map is injective
    have hq : Module.length R (M ⧸ ker f) = Module.length S N :=
      ((ker f).liftQ f le_rfl).length_eq_of_bijective
        ⟨ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
          range_eq_top.1 ((Submodule.range_liftQ _ _ _).trans (range_eq_top.2 hf))⟩
    have hmkQ := TauCeti.injective_of_surjective_of_length_eq (ker f).mkQ_surjective
      (by rwa [hq, ← h]) (h.trans hq.symm)
    rw [← ker_eq_bot, ← Submodule.ker_mkQ (ker f)]
    exact ker_eq_bot.2 hmkQ

end LinearMap

namespace LinearMap

section CommRing

open scoped Pointwise

variable {A V W : Type*} [CommRing A] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]

/-- The kernel of the map `M → eM ⧸ a·eM` induced by a linear map `e` is
`aM ⊔ (M ⊓ ker e)`. -/
theorem ker_mkQ_comp_codRestrict (e : V →ₗ[A] W) (M : Submodule A V) (a : A) :
    LinearMap.ker ((LinearMap.range (LinearMap.lsmul A ↥(M.map e) a)).mkQ ∘ₗ
        LinearMap.codRestrict (M.map e) (e ∘ₗ M.subtype) (fun y => Submodule.mem_map_of_mem
            y.property))
      = LinearMap.range (LinearMap.lsmul A ↥M a) ⊔ Submodule.comap M.subtype (LinearMap.ker e) := by
  set g : ↥M →ₗ[A] ↥(M.map e) :=
    LinearMap.codRestrict (M.map e) (e ∘ₗ M.subtype) (fun y => Submodule.mem_map_of_mem y.property)
  have hg : Function.Surjective g := LinearMap.submoduleMap_surjective e M
  have hmap : LinearMap.range (LinearMap.lsmul A ↥(M.map e) a) =
      (LinearMap.range (LinearMap.lsmul A ↥M a)).map g := by
    rw [TauCeti.range_lsmul_eq_smul_top, TauCeti.range_lsmul_eq_smul_top,
      Submodule.map_pointwise_smul, Submodule.map_top, LinearMap.range_eq_top.mpr hg]
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, hmap, Submodule.comap_map_eq,
    LinearMap.ker_codRestrict, LinearMap.ker_comp]

/-- **The length of the quotient by the kernel of the projected map.** For `e : V → W`, the
quotient of `M` by `aM ⊔ (M ⊓ ker e)` has the length of `e M ⧸ a·e M`. -/
theorem length_quotient_sup_comap_ker (e : V →ₗ[A] W) (M : Submodule A V) (a : A) :
    Module.length A (↥M ⧸ (LinearMap.range (LinearMap.lsmul A ↥M a) ⊔
        Submodule.comap M.subtype (LinearMap.ker e))) =
      Module.length A (↥(M.map e) ⧸ LinearMap.range (LinearMap.lsmul A ↥(M.map e) a)) := by
  set g : ↥M →ₗ[A] ↥(M.map e) :=
    LinearMap.codRestrict (M.map e) (e ∘ₗ M.subtype) (fun y => Submodule.mem_map_of_mem y.property)
  set Q : Submodule A ↥(M.map e) := LinearMap.range (LinearMap.lsmul A ↥(M.map e) a)
  have hgsurj : Function.Surjective g := LinearMap.submoduleMap_surjective e M
  have hker : LinearMap.ker (Q.mkQ ∘ₗ g) = LinearMap.range (LinearMap.lsmul A ↥M a) ⊔
      Submodule.comap M.subtype (LinearMap.ker e) := e.ker_mkQ_comp_codRestrict M a
  rw [← hker]
  exact (LinearMap.quotKerEquivOfSurjective (Q.mkQ ∘ₗ g)
    ((Submodule.mkQ_surjective Q).comp hgsurj)).length_eq

end CommRing

end LinearMap

namespace LinearEquiv

variable {A B N M : Type*} [CommRing A] [CommRing B] [AddCommGroup N] [Module A N]
  [AddCommGroup M] [Module B M] {σ : A →+* B} {σ' : B →+* A} [RingHomInvPair σ σ']
  [RingHomInvPair σ' σ]

/-- The localization `n / s ↦ e n / σ s` of a `σ`-semilinear equivalence at a prime `𝔮` of `B`
and its preimage `σ⁻¹ 𝔮`, semilinear along the induced map of local rings. It serves only to
compare the lengths of the two localizations in `length_localizedModule_comap`. -/
private noncomputable def localizedModuleComap (e : N ≃ₛₗ[σ] M) (𝔮 : Ideal B) [𝔮.IsPrime] :
    LocalizedModule (𝔮.comap σ).primeCompl N →ₛₗ[Localization.localRingHom (𝔮.comap σ) 𝔮 σ rfl]
      LocalizedModule 𝔮.primeCompl M where
  toFun x := x.liftOn (fun p ↦ LocalizedModule.mk (e p.1) ⟨σ p.2, p.2.property⟩) fun ⟨n, s⟩ ⟨n', s'⟩
      ⟨u, hu⟩ ↦ LocalizedModule.mk_eq.mpr ⟨⟨σ u, u.property⟩, by
        simpa [Submonoid.smul_def, map_smulₛₗ] using congrArg e hu⟩
  map_add' x y := by
    induction x using LocalizedModule.induction_on with | h n s => ?_
    induction y using LocalizedModule.induction_on with | h n' s' => ?_
    simp [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, Submonoid.smul_def, map_smulₛₗ]
    -- The denominators `⟨σ s * σ s', _⟩` and `⟨σ s, _⟩ * ⟨σ s', _⟩` agree in the submonoid.
    rfl
  map_smul' c x := by
    induction c using Localization.induction_on with | H p => ?_
    induction x using LocalizedModule.induction_on with | h n t => ?_
    simp [LocalizedModule.mk_smul_mk, LocalizedModule.liftOn_mk, Localization.localRingHom_mk,
      map_smulₛₗ]
    -- As in `map_add'`, the two denominators agree in the submonoid.
    rfl

private theorem localizedModuleComap_mk (e : N ≃ₛₗ[σ] M) (𝔮 : Ideal B) [𝔮.IsPrime] (n : N)
    (s : (𝔮.comap σ).primeCompl) :
    localizedModuleComap e 𝔮 (LocalizedModule.mk n s) = LocalizedModule.mk (e n) ⟨σ s, s.property⟩
        :=
  rfl

/-- **Transport of local lengths along a ring isomorphism.** Let `σ : A → B` be a ring isomorphism
and `e : N ≃ M` a `σ`-semilinear equivalence from an `A`-module to a `B`-module. For every prime
`𝔮` of `B`, the localization of `N` at `σ⁻¹ 𝔮` has the same length over `A_{σ⁻¹ 𝔮}` as the
localization of `M` at `𝔮` over `B_𝔮`. -/
theorem length_localizedModule_comap (e : N ≃ₛₗ[σ] M) (𝔮 : Ideal B) [𝔮.IsPrime] :
    Module.length (Localization.AtPrime (𝔮.comap σ)) (LocalizedModule (𝔮.comap σ).primeCompl N) =
      Module.length (Localization.AtPrime 𝔮) (LocalizedModule 𝔮.primeCompl M) := by
  have hσ (b : B) : σ (σ' b) = b := RingHomInvPair.comp_apply_eq₂
  have hmem (t : 𝔮.primeCompl) : σ' t ∈ (𝔮.comap σ).primeCompl := by
    rw [Ideal.mem_primeCompl_iff, Ideal.mem_comap, hσ]
    exact t.property
  have : RingHomSurjective (Localization.localRingHom (𝔮.comap σ) 𝔮 σ rfl) :=
    ⟨(Localization.localRingEquiv (𝔮.comap σ) 𝔮 (RingHomInvPair.toRingEquiv σ σ') rfl).surjective⟩
  refine LinearMap.length_eq_of_bijective (localizedModuleComap e 𝔮) ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · induction x using LocalizedModule.induction_on with | h n s => ?_
    induction y using LocalizedModule.induction_on with | h n' s' => ?_
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp (by simpa [localizedModuleComap_mk] using hxy)
    refine LocalizedModule.mk_eq.mpr ⟨⟨σ' u, hmem u⟩, e.injective ?_⟩
    simpa [Submonoid.smul_def, map_smulₛₗ, hσ] using hu
  · induction y using LocalizedModule.induction_on with | h m t => ?_
    exact ⟨LocalizedModule.mk (e.symm m) ⟨σ' t, hmem t⟩, by simp [localizedModuleComap_mk, hσ]⟩

end LinearEquiv

namespace Ideal

/-- **Length of a quotient along a surjection.** For a surjective ring homomorphism `ψ : A → B`
and an ideal `I` of `A`, the quotient `B ⧸ ψ(I)` has the same length over `B` as `A ⧸ (I + ker ψ)`
over `A`, the two being identified by the semilinear bijection induced by `ψ`. -/
theorem length_quotient_map_of_surjective {A B F : Type*} [Ring A] [Ring B]
    [FunLike F A B] [RingHomClass F A B] (I : Ideal A) {ψ : F} (hψ : Function.Surjective ψ) :
    Module.length B (B ⧸ I.map (ψ : A →+* B)) =
      Module.length A (A ⧸ (I ⊔ RingHom.ker (ψ : A →+* B))) := by
  rw [Module.length_quotient, Module.length_quotient,
    ← coheight_comap_of_surjective (ψ : A →+* B) hψ, comap_map_of_surjective' (ψ : A →+* B) hψ I]

end Ideal

namespace LinearMap

/-- **Length of a quotient along a surjection.** For a surjective linear map `π : M →ₗ[R] N` and
a submodule `P` of `N`, `M ⧸ P.comap π` has the same length over `R` as `N ⧸ P`. -/
theorem length_quotient_comap_of_surjective {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (π : M →ₗ[R] N) (hπ : Function.Surjective π)
    (P : Submodule R N) :
    Module.length R (M ⧸ Submodule.comap π P) = Module.length R (N ⧸ P) := by
  let q : M →ₗ[R] N ⧸ P := P.mkQ.comp π
  have hq : Function.Surjective q := P.mkQ_surjective.comp hπ
  have hker : LinearMap.ker q = Submodule.comap π P := by
    ext x; simp [q, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
  exact ((Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective q hq)).length_eq

end LinearMap

namespace TauCeti

/-- **Dimension is length times residue degree.** For a local algebra `B` over a field `k`
and a `B`-module `M`, `dim_k M = ℓ_B(M) · [κ(B) : k]`, with infinite lengths and dimensions
interpreted as zero by `toNat` and `finrank`. This follows from
`IsLocalRing.length_restrictScalars`. -/
theorem finrank_eq_length_mul_finrank_residueField (k B M : Type*) [Field k] [CommRing B]
    [IsLocalRing B] [Algebra k B] [AddCommGroup M] [Module B M] [Module k M]
    [IsScalarTower k B M] :
    Module.finrank k M = (Module.length B M).toNat *
      Module.finrank k (IsLocalRing.ResidueField B) := by
  have h := IsLocalRing.length_restrictScalars k B M
  rw [← Module.length_eq_of_surjective (R := IsLocalRing.ResidueField k)
    (M := IsLocalRing.ResidueField B) IsLocalRing.residue_surjective] at h
  simpa [Module.length_eq_rank, Module.finrank] using congr($(h).toNat)

end TauCeti
