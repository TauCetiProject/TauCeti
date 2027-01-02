/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import TauCeti.LinearAlgebra.Pi.Telescope
public import TauCeti.RingTheory.AdicCompletion.Principal
import Mathlib.Algebra.FiveLemma
import Mathlib.LinearAlgebra.Finsupp.Span
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Exact.Pi
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.Ideal.TensorProduct

/-!
# Derived completeness of modules

Let `I` be an ideal of a commutative ring `R`. For `f ∈ R`, the *telescope* map
`(xₙ) ↦ (xₙ - f • xₙ₊₁)` on sequences `ℕ → M` is the shift map `TauCeti.ModuleTower.shift` of the
tower `M ←f M ←f ⋯` (`TauCeti.ModuleTower.shift_smulTower`), so its kernel and cokernel are the
`lim` and `lim¹` of this tower. A module `M` is *derived `I`-complete* when the telescope map is
bijective for every `f ∈ I`, that is, when `lim` and `lim¹` of every tower `M ←f M ←f ⋯` with
`f ∈ I` vanish (`TauCeti.isDerivedComplete_iff_lim_eq_bot_and_subsingleton_limOne`). Since the
derived limit of this tower is `RHom_R(R[1/f], M)`, this is the condition `RHom_R(R[1/f], M) = 0`
for all `f ∈ I` (Stacks, Tag 091P), stated without derived categories.

Derived completeness is a homological replacement for classical completeness that behaves well
in exact sequences. Derived complete modules are closed under kernels, cokernels, extensions and
arbitrary products, although not under submodules (`ℤ ⊆ ℤ_[p]`). A classically `I`-adically
complete module is derived `I`-complete. Conversely, for a finitely generated ideal `I`, a
derived complete module is `I`-adically precomplete, so it is classically complete exactly when
it is `I`-adically Hausdorff; Bhatt and Scholze give a derived complete module which is not
Hausdorff. Derived completeness is not closed under direct sums: if `f` is a non-zero-divisor and
not a unit, the free module `⊕_ℕ R` is not derived `f`-complete, although `R` is when it is
`f`-adically complete.

The telescope map of `f` is the telescope map of the constant sequence `f`
(`TauCeti.seqTelescope_const`), and its basic properties are special cases of those of
`TauCeti.seqTelescope`.

The elements `f` whose telescope map is bijective on `M` form an ideal: a multiple `r * f` and a
sum `f + g` reduce to the invertibility of `1 - f • W` for endomorphisms `W` of `ℕ → M`
(`Function.Bijective.seqTelescope_const_mul`, `Function.Bijective.seqTelescope_const_add`). Hence
derived completeness for `Ideal.span s` may be tested on the generators in `s` (Stacks, Tag 091Q).

## Main definitions

* `TauCeti.telescope M f`: the map `(xₙ) ↦ (xₙ - f • xₙ₊₁)` on `ℕ → M`.
* `TauCeti.IsDerivedComplete I M`: `M` is derived `I`-complete.

## Main results

* `TauCeti.isDerivedComplete_iff_lim_eq_bot_and_subsingleton_limOne`: `M` is derived
  `I`-complete if and only if every tower `M ←f M ←f ⋯` with `f ∈ I` has vanishing `lim` and
  `lim¹`.
* `TauCeti.isDerivedComplete_span_iff`, `TauCeti.isDerivedComplete_span_singleton_iff`: `M` is
  derived `(Ideal.span s)`-complete if and only if the telescope map of every `f ∈ s` is bijective.
* `TauCeti.isDerivedComplete_map_iff`, `TauCeti.isDerivedComplete_span_algebraMap_iff`,
  `TauCeti.isDerivedComplete_span_natCast_sup_map_iff`: derived completeness for an extended ideal
  `I S`, for a principal ideal `(f) S`, or for `(n, I S)` with `n : ℕ`, may be tested over the base
  ring.
* `TauCeti.IsDerivedComplete.ker`, `TauCeti.IsDerivedComplete.quotient_range`,
  `TauCeti.IsDerivedComplete.range`, `TauCeti.IsDerivedComplete.of_exact`: kernels, cokernels,
  images and extensions of derived complete modules are derived complete;
  `TauCeti.IsDerivedComplete.span_singleton`: so are cyclic submodules when `R` is.
* `TauCeti.IsDerivedComplete.of_isHausdorff_quotient`: submodules of a derived complete module with
  Hausdorff quotient are derived complete.
* `TauCeti.IsDerivedComplete.of_exact_of_exact_of_exact`: the middle term of a five-term exact
  sequence is derived complete if the other four are.
* `TauCeti.IsDerivedComplete.prod`, `TauCeti.IsDerivedComplete.pi`: products of derived complete
  modules are derived complete.
* `TauCeti.telescope_injective_of_isHausdorff`: injectivity of `telescope M f` on an
  `(f)`-adically Hausdorff module.
* `TauCeti.mem_range_of_telescope_approx`, `TauCeti.IsDerivedComplete.mem_range_of_approx`:
  cross-ring successive approximation via the telescope map.
* `TauCeti.IsDerivedComplete.of_isAdicComplete`: an `I`-adically complete module is derived
  `I`-complete.
* `LinearMap.isAdicComplete_ker`: for a finitely generated ideal, the kernel of a linear map from
  an adically complete module to a separated one is complete.
* `TauCeti.IsDerivedComplete.subset_range_of_subset_range_add_smul`: successive approximation.
  For `u : M → N` between derived `I`-complete modules and `f ∈ I`, a set `S` with
  `S ⊆ range u + f • S` lies in the range of `u`.
* `TauCeti.IsDerivedComplete.surjective_of_le_range_sup_smul`: derived Nakayama surjectivity — a
  linear map between derived `I`-complete modules that is surjective modulo `f • N` (`f ∈ I`) is
  surjective.
* `TauCeti.IsDerivedComplete.eq_bot_of_le_pointwise_smul`: Nakayama's lemma, a submodule `K` of
  a derived `I`-complete module with `K ≤ f • K` for some `f ∈ I` is zero.
* `TauCeti.IsDerivedComplete.subsingleton_of_smul_top_eq_top`: a derived `I`-complete module
  with `I • M = M` is zero when `I` is finitely generated.
* `TauCeti.IsDerivedComplete.isLeftRegular_of_quotient`: if `I` is flat and finitely generated
  and `R` is derived `I`-complete, regularity modulo `I` lifts to `R`.
* `TauCeti.IsDerivedComplete.finite_of_le_span_sup_smul`: derived Nakayama finiteness lifting — if
  `R` and `M` are derived `I`-complete, `f ∈ I`, and `M` is generated modulo `f • M` by a finite
  set `s`, then `M` is finitely generated over `R`.
* `TauCeti.IsDerivedComplete.finite_of_finite_quotient_smul`: derived Nakayama finiteness lifting
  from the quotient — if `R` and `M` are derived `I`-complete, `f ∈ I`, and `M ⧸ f • M` is
  finitely generated over `R`, then `M` is finitely generated over `R`.
* `TauCeti.IsDerivedComplete.of_comp_eq_smul`: derived completeness passes along maps
  `a : M → N`, `b : N → M` with `a ∘ b = c` whenever every element of `I` has a power divisible
  by `c`; in particular to retracts.
* `TauCeti.IsDerivedComplete.isPrecomplete`: for a finitely generated ideal, a derived complete
  module is `I`-adically precomplete.
* `TauCeti.isAdicComplete_iff_isDerivedComplete_and_isHausdorff`: for a finitely generated ideal,
  a module is `I`-adically complete if and only if it is derived complete and `I`-adically
  Hausdorff.
* `TauCeti.not_isDerivedComplete_finsupp`: `⊕_ℕ R` is not derived `f`-complete when `f` is a
  non-zero-divisor and not a unit.

## References

* ShortProof, `grh/src/Lib/PadicComparison/Completion.lean` in
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207>,
  Apache 2.0, Copyright 2026 Anthropic, PBC. The statements and proof plans of successive
  approximation, Nakayama and scalar retracts follow `New.Variety.IsDerivedComplete`'s
  `exists_apply_eq_of_approx`, `eq_zero_of_mem_of_isSMulDivisible` and `of_retract`.
  The cross-ring telescope successive approximation (`mem_range_of_telescope_approx`,
  `IsDerivedComplete.mem_range_of_approx`) is adapted and generalized from
  `src/Lib/General/Algebra/AdicCompletion.lean` (`New.mem_range_of_approx`) at the same commit.
  `IsDerivedComplete.finite_of_le_span_sup_smul` is adapted and generalized from the successive
  approximation argument in `New.Variety.finite_H_ellAdicCoeff`
  (`src/Lib/Cohomology/Etale/EllAdicCohomology.lean`) at the same commit.
* `src/Lib/PadicComparison/Completion.lean` (`New.Variety.IsDerivedComplete.toTauCeti` and
  `New.Variety.IsDerivedComplete.ofTauCeti`) in
  <https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5>,
  Apache 2.0, Copyright 2026 Anthropic, PBC, which descends from
  <https://github.com/lsernau/grh-lean>. `TauCeti.isDerivedComplete_span_singleton_iff` follows
  these two lemmas.
* B. Bhatt and P. Scholze, *The pro-étale topology for schemes*, Astérisque 369 (2015),
  Section 3.4, Definition 3.4.1, Proposition 3.4.2, Remark 3.4.3 and Lemma 3.4.14.
* [Stacks Project, Section 15.94, Tag 091N](https://stacks.math.columbia.edu/tag/091N), in
  particular Lemma 15.94.1 (Tag 091P) for the telescope description and Lemma 15.94.2
  (Tag 091Q) for testing on generators.
-/

public section

open Finset Function
open scoped Pointwise

namespace TauCeti

variable {R : Type*} [CommRing R] {I J : Ideal R}
  {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N]

section Telescope

variable (M) in
/-- The telescope map `(xₙ) ↦ (xₙ - f • xₙ₊₁)` on sequences in `M`. It is the shift map of the
tower `M ←f M ←f ⋯` (`TauCeti.ModuleTower.shift_smulTower`), so its kernel and cokernel are the
`lim` and `lim¹` of this tower. -/
def telescope (f : R) : (ℕ → M) →ₗ[R] (ℕ → M) :=
  LinearMap.id - f • LinearMap.funLeft R M Nat.succ

/-- The `n`-th term of the telescope of `x` is `xₙ - f • xₙ₊₁`. -/
@[simp]
theorem telescope_apply (f : R) (x : ℕ → M) (n : ℕ) :
    telescope M f x n = x n - f • x (n + 1) :=
  (rfl)

/-- The telescope map of `f` is the telescope map of the constant sequence `f`. -/
theorem seqTelescope_const (f : R) : seqTelescope M (fun _ ↦ f) = telescope M f := by
  ext x k
  simp

/-- The telescope map of `0` is the identity. -/
@[simp]
theorem telescope_zero : telescope M (0 : R) = LinearMap.id := by
  ext x n
  simp

/-- The telescope map commutes with a linear map applied termwise. -/
theorem compLeft_comp_telescope (f : R) (g : M →ₗ[R] N) :
    g.compLeft ℕ ∘ₗ telescope M f = telescope N f ∘ₗ g.compLeft ℕ := by
  simpa only [seqTelescope_const] using compLeft_comp_seqTelescope (fun _ ↦ f) g

/-- Applying a linear map termwise commutes with each term of the telescope map. -/
theorem telescope_apply_compLeft (f : R) (g : M →ₗ[R] N) (x : ℕ → M) (n : ℕ) :
    telescope N f (fun k ↦ g (x k)) n = g (telescope M f x n) := by
  simpa only [LinearMap.comp_apply, telescope_apply, LinearMap.compLeft_apply,
    Function.comp_apply] using
    (congrFun (DFunLike.congr_fun (compLeft_comp_telescope f g) x) n).symm

/-- The inverse of the telescope map commutes with postcomposition by a linear map. -/
theorem telescope_symm_compLeft {f : R} (hM : Function.Bijective (telescope M f))
    (hN : Function.Bijective (telescope N f)) (u : M →ₗ[R] N) (s : ℕ → M) :
    (LinearEquiv.ofBijective (telescope N f) hN).symm (fun j ↦ u (s j)) =
      fun j ↦ u ((LinearEquiv.ofBijective (telescope M f) hM).symm s j) := by
  apply (LinearEquiv.ofBijective (telescope N f) hN).injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  -- `change` unfolds the application of `LinearEquiv.ofBijective (telescope N f)` to the
  -- telescope map itself; no rewrite lemma states this definitional equality.
  change u (s j) = telescope N f
    (fun j ↦ u ((LinearEquiv.ofBijective (telescope M f) hM).symm s j)) j
  rw [telescope_apply_compLeft]
  congr 1
  exact (congrFun ((LinearEquiv.ofBijective (telescope M f) hM).apply_symm_apply s) j).symm

/-- The telescope map of `f` is bijective on `M` if and only if it is bijective on a module
linearly equivalent to `M`. -/
theorem bijective_telescope_iff_of_linearEquiv (e : M ≃ₗ[R] N) (f : R) :
    Bijective (telescope M f) ↔ Bijective (telescope N f) := by
  simpa only [seqTelescope_const] using bijective_seqTelescope_iff_of_linearEquiv e fun _ ↦ f

/-- A sequence `z` with `zₖ - f • zₖ₊₁ = cₖ` is determined by its later terms through the partial
sums `zₖ = ∑_{j < n} fʲ • cₖ₊ⱼ + fⁿ • zₖ₊ₙ`. -/
theorem eq_sum_range_add_pow_smul_of_telescope_eq {f : R} {z c : ℕ → M}
    (h : telescope M f z = c) (k n : ℕ) :
    z k = ∑ j ∈ range n, f ^ j • c (k + j) + f ^ n • z (k + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : z (k + n) = c (k + n) + f • z (k + n + 1) := by
      rw [← h, telescope_apply, sub_add_cancel]
    rw [ih, hn, smul_add, smul_smul, ← pow_succ, sum_range_succ, add_assoc, add_assoc]

/-- The telescope map sends the partial sums `∑_{j < n} fʲ • yₖ₊ⱼ` to `yₖ - fⁿ • yₖ₊ₙ`. -/
theorem telescope_sum_range_pow_smul (f : R) (y : ℕ → M) (n : ℕ) :
    telescope M f (fun k ↦ ∑ j ∈ range n, f ^ j • y (k + j)) = fun k ↦ y k - f ^ n • y (k + n) := by
  induction n with
  | zero => ext k; simp
  | succ n ih =>
    ext k
    have hk := congrFun ih k
    simp only [telescope_apply] at hk ⊢
    rw [sum_range_succ, sum_range_succ, smul_add, smul_smul f (f ^ n), ← pow_succ',
      show k + 1 + n = k + (n + 1) by omega]
    calc
      _ = (∑ j ∈ range n, f ^ j • y (k + j) -
          f • ∑ j ∈ range n, f ^ j • y (k + 1 + j)) +
          f ^ n • y (k + n) - f ^ (n + 1) • y (k + (n + 1)) := by abel
      _ = _ := by rw [hk]; abel

/-- The telescope map of `f` is the shift map of the tower `M ←f M ←f ⋯`. -/
theorem ModuleTower.shift_smulTower (f : R) :
    (ModuleTower.smulTower M f).shift = telescope M f := by
  ext x n
  rw [ModuleTower.shift_apply, ModuleTower.smulTower_transition]
  -- `x` is a sequence in the carrier of `ModuleCat.of R M`, which is `M` by definition; the
  -- `LinearMap.smul_apply` and `telescope_apply` rewrites do not fire across this identification
  rfl

/-- On an `(f)`-adically Hausdorff module, `telescope M f` is injective. -/
theorem telescope_injective_of_isHausdorff {f : R} [IsHausdorff (Ideal.span {f}) M] :
    Function.Injective (telescope M f) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ funext fun k ↦ ?_
  refine IsHausdorff.haus ‹_› (z k) fun n ↦ ?_
  rw [eq_sum_range_add_pow_smul_of_telescope_eq hz k n]
  simpa [SModEq.sub_mem] using
    Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self f) n)
      (trivial : z (k + n) ∈ (⊤ : Submodule R M))

/-- **Successive approximation via the telescope map.** If `φ : M →+ M'` intertwines `f : R` with
`f' : S`, `telescope M f` is surjective, `telescope M' f'` is injective, and every `g x` has the
form `φ m + f' • g y`, then `g x ∈ Set.range φ`. -/
theorem mem_range_of_telescope_approx {S M' X : Type*} [CommRing S] [AddCommGroup M']
    [Module S M'] {f : R} {f' : S}
    (hM : Function.Surjective (telescope M f)) (hM' : Function.Injective (telescope M' f'))
    (φ : M →+ M') (hφ : ∀ m : M, φ (f • m) = f' • φ m) (g : X → M')
    (h : ∀ x : X, ∃ (m : M) (y : X), g x = φ m + f' • g y) (x : X) :
    g x ∈ Set.range φ := by
  choose m next hstep using h
  obtain ⟨u, hu⟩ := hM fun j ↦ m (next^[j] x)
  have htel : telescope M' f' (φ ∘ u) = telescope M' f' fun j ↦ g (next^[j] x) := by
    ext j
    have huj : u j - f • u (j + 1) = m (next^[j] x) := by simpa using congrFun hu j
    simpa [hφ, Function.iterate_succ_apply', hstep (next^[j] x)] using congrArg φ huj
  exact ⟨u 0, by simpa using congrFun (hM' htel) 0⟩

end Telescope

variable (I M) in
/-- A module `M` is *derived `I`-complete* when for every `f ∈ I` the telescope map
`(xₙ) ↦ (xₙ - f • xₙ₊₁)` on `ℕ → M` is bijective, that is, when the tower `M ←f M ←f ⋯` has
vanishing `lim` and `lim¹`. By Stacks, Tag 091P, this says that `RHom_R(R[1/f], M) = 0` for
every `f ∈ I`. -/
def IsDerivedComplete : Prop :=
  ∀ f ∈ I, Bijective (telescope M f)

/-- The defining property of derived completeness. -/
theorem isDerivedComplete_iff :
    IsDerivedComplete I M ↔ ∀ f ∈ I, Bijective (telescope M f) :=
  Iff.rfl

/-- A module `M` is derived `(Ideal.span s)`-complete if and only if the telescope map
`(xₙ) ↦ (xₙ - f • xₙ₊₁)` is bijective on `M` for every `f ∈ s`. -/
theorem isDerivedComplete_span_iff {s : Set R} :
    IsDerivedComplete (Ideal.span s) M ↔ ∀ f ∈ s, Bijective (telescope M f) := by
  simp only [isDerivedComplete_iff, ← seqTelescope_const]
  refine ⟨fun h f hf ↦ h f (Ideal.subset_span hf), fun h f hf ↦ ?_⟩
  induction hf using Submodule.span_induction with
  | mem f hf => exact h f hf
  | zero => simpa [seqTelescope_const] using bijective_id
  | add f g _ _ hf hg => exact hf.seqTelescope_const_add hg
  | smul r f _ hf => exact hf.seqTelescope_const_mul r

/-- A module `M` is derived `(f)`-complete if and only if the telescope map
`(xₙ) ↦ (xₙ - f • xₙ₊₁)` is bijective on `M`. -/
theorem isDerivedComplete_span_singleton_iff {f : R} :
    IsDerivedComplete (Ideal.span {f}) M ↔ Bijective (telescope M f) := by
  simp [isDerivedComplete_span_iff]

/-- A module `M` is derived `I`-complete exactly when for every `f ∈ I` the tower
`M ←f M ←f ⋯` has vanishing `lim` and `lim¹`. -/
theorem isDerivedComplete_iff_lim_eq_bot_and_subsingleton_limOne :
    IsDerivedComplete I M ↔ ∀ f ∈ I, (ModuleTower.smulTower M f).lim = ⊥ ∧
      Subsingleton (ModuleTower.smulTower M f).limOne := by
  refine forall₂_congr fun f _ ↦ ?_
  rw [ModuleTower.lim_eq_ker, LinearMap.ker_eq_bot, ModuleTower.subsingleton_limOne_iff,
    ModuleTower.shift_smulTower]
  rfl

/-- Derived completeness of an `S`-module `M` for `I.map (algebraMap W S)` is derived completeness
for `I` as a `W`-module. -/
theorem isDerivedComplete_map_iff {W S M' : Type*} [CommRing W] [CommRing S] [Algebra W S]
    [AddCommGroup M'] [Module W M'] [Module S M'] [IsScalarTower W S M'] {I : Ideal W} :
    IsDerivedComplete (I.map (algebraMap W S)) M' ↔ IsDerivedComplete I M' := by
  have htel (f : W) : (telescope M' (algebraMap W S f) : (ℕ → M') → (ℕ → M')) =
      telescope M' f := by
    ext x n
    simp only [telescope_apply, algebraMap_smul]
  rw [Ideal.map, isDerivedComplete_span_iff, Set.forall_mem_image, isDerivedComplete_iff]
  simp only [htel, SetLike.mem_coe]

/-- Derived completeness of an `S`-module `M` for the ideal of `S` generated by the image of `f : W`
is derived completeness for `(f)` as a `W`-module. -/
theorem isDerivedComplete_span_algebraMap_iff {W S M' : Type*} [CommRing W] [CommRing S]
    [Algebra W S] [AddCommGroup M'] [Module W M'] [Module S M'] [IsScalarTower W S M'] {f : W} :
    IsDerivedComplete (Ideal.span {algebraMap W S f}) M' ↔
      IsDerivedComplete (Ideal.span {f}) M' := by
  rw [← isDerivedComplete_map_iff (W := W) (S := S), Ideal.map_span, Set.image_singleton]

/-- For a natural number `n`, derived completeness of an `S`-module `M` for `(n, I S)` is derived
completeness for `(n, I)` as a `W`-module. -/
theorem isDerivedComplete_span_natCast_sup_map_iff {W S M' : Type*} [CommRing W] [CommRing S]
    [Algebra W S] [AddCommGroup M'] [Module W M'] [Module S M'] [IsScalarTower W S M'] {I : Ideal W}
    (n : ℕ) :
    IsDerivedComplete (Ideal.span {(n : S)} ⊔ I.map (algebraMap W S)) M' ↔
      IsDerivedComplete (Ideal.span {(n : W)} ⊔ I) M' := by
  rw [← isDerivedComplete_map_iff (W := W) (S := S), Ideal.map_sup, Ideal.map_span_natCast]

namespace IsDerivedComplete

/-- For `f ∈ I`, the telescope map of `f` on a derived `I`-complete module is bijective. -/
theorem bijective (h : IsDerivedComplete I M) {f : R} (hf : f ∈ I) :
    Bijective (telescope M f) :=
  h f hf

/-- Derived completeness for an ideal implies derived completeness for every smaller ideal. -/
theorem of_le (h : IsDerivedComplete I M) (hJ : J ≤ I) : IsDerivedComplete J M :=
  fun f hf ↦ h f (hJ hf)

/-- Derived completeness is invariant under linear isomorphisms. -/
theorem of_linearEquiv (h : IsDerivedComplete I M) (e : M ≃ₗ[R] N) : IsDerivedComplete I N :=
  fun f hf ↦ (bijective_telescope_iff_of_linearEquiv e f).1 (h.bijective hf)

/-- The kernel of a map from a derived complete module to a module on which the telescope maps are
injective is derived complete. -/
theorem ker_of_telescope_injective (hM : IsDerivedComplete I M)
    (hN : ∀ f ∈ I, Injective (telescope N f)) (g : M →ₗ[R] N) :
    IsDerivedComplete I (LinearMap.ker g) := fun f hf ↦
  LinearMap.bijective_of_bijective_of_injective_of_left_exact
    ((LinearMap.ker g).subtype.compLeft ℕ) (g.compLeft ℕ)
    ((LinearMap.ker g).subtype.compLeft ℕ) (g.compLeft ℕ)
    (telescope _ f) (telescope M f) (telescope N f)
    (compLeft_comp_telescope f _) (compLeft_comp_telescope f g)
    (Exact.piMap fun _ ↦ LinearMap.exact_subtype_ker_map g)
    (Exact.piMap fun _ ↦ LinearMap.exact_subtype_ker_map g)
    (hM.bijective hf) (hN f hf)
    (Subtype.val_injective.comp_left) (Subtype.val_injective.comp_left)

/-- Kernels of maps between derived complete modules are derived complete. -/
theorem ker (hM : IsDerivedComplete I M) (hN : IsDerivedComplete I N) (g : M →ₗ[R] N) :
    IsDerivedComplete I (LinearMap.ker g) :=
  hM.ker_of_telescope_injective (fun _ hf ↦ (hN.bijective hf).1) g

/-- A submodule of a derived `I`-complete module is derived `I`-complete if the quotient by it is
`I`-adically Hausdorff. -/
theorem of_isHausdorff_quotient (hM : IsDerivedComplete I M) (P : Submodule R M)
    [IsHausdorff I (M ⧸ P)] : IsDerivedComplete I P := by
  have h := hM.ker_of_telescope_injective (fun f hf ↦
    have : IsHausdorff (Ideal.span {f}) (M ⧸ P) := .of_le (I.span_singleton_le_iff_mem.2 hf)
    telescope_injective_of_isHausdorff) P.mkQ
  rwa [P.ker_mkQ] at h

/-- Cokernels of maps between derived complete modules are derived complete. -/
theorem quotient_range (hM : IsDerivedComplete I M) (hN : IsDerivedComplete I N)
    (g : M →ₗ[R] N) : IsDerivedComplete I (N ⧸ LinearMap.range g) := fun f hf ↦
  have hex : Exact (g.compLeft ℕ) ((LinearMap.range g).mkQ.compLeft ℕ) :=
    Exact.piMap (Z := fun _ : ℕ ↦ N ⧸ LinearMap.range g) fun _ ↦
      LinearMap.exact_map_mkQ_range g
  LinearMap.bijective_of_surjective_of_bijective_of_right_exact
    (g.compLeft ℕ) ((LinearMap.range g).mkQ.compLeft ℕ)
    (g.compLeft ℕ) ((LinearMap.range g).mkQ.compLeft ℕ)
    (telescope M f) (telescope N f) (telescope _ f)
    (compLeft_comp_telescope f g) (compLeft_comp_telescope f _) hex hex
    (hM.bijective hf).2 (hN.bijective hf)
    (Submodule.mkQ_surjective _).comp_left (Submodule.mkQ_surjective _).comp_left

/-- Images of maps between derived complete modules are derived complete. -/
protected theorem range (hM : IsDerivedComplete I M) (hN : IsDerivedComplete I N) (g : M →ₗ[R] N) :
    IsDerivedComplete I (LinearMap.range g) := by
  -- The range of `g` is the cokernel `M ⧸ ker g` of the inclusion of the derived complete kernel.
  have h := (hM.ker hN g).quotient_range hM (LinearMap.ker g).subtype
  rw [Submodule.range_subtype] at h
  exact h.of_linearEquiv g.quotKerEquivRange

/-- If `R` and `M` are derived complete, then so is the submodule of `M` spanned by any `x : M`. -/
theorem span_singleton (hR : IsDerivedComplete I R) (hM : IsDerivedComplete I M) (x : M) :
    IsDerivedComplete I (Submodule.span R {x}) :=
  (hR.range hM (LinearMap.toSpanSingleton R M x)).of_linearEquiv
    (LinearEquiv.ofEq _ _ (LinearMap.range_toSpanSingleton x))

/-- **The five lemma for derived completeness.** In an exact sequence `M₁ → M₂ → M₃ → M₄ → M₅`, if
the other four modules are derived `I`-complete, so is `M₃`. -/
theorem of_exact_of_exact_of_exact {M₁ M₂ M₃ M₄ M₅ : Type*}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup M₄] [Module R M₄] [AddCommGroup M₅] [Module R M₅]
    {f₁ : M₁ →ₗ[R] M₂} {f₂ : M₂ →ₗ[R] M₃} {f₃ : M₃ →ₗ[R] M₄} {f₄ : M₄ →ₗ[R] M₅}
    (h₂ : Function.Exact f₁ f₂) (h₃ : Function.Exact f₂ f₃) (h₄ : Function.Exact f₃ f₄)
    (hM₁ : IsDerivedComplete I M₁) (hM₂ : IsDerivedComplete I M₂)
    (hM₄ : IsDerivedComplete I M₄) (hM₅ : IsDerivedComplete I M₅) : IsDerivedComplete I M₃ :=
  fun f hf ↦ LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (f₁.compLeft ℕ) (f₂.compLeft ℕ) (f₃.compLeft ℕ) (f₄.compLeft ℕ)
    (f₁.compLeft ℕ) (f₂.compLeft ℕ) (f₃.compLeft ℕ) (f₄.compLeft ℕ)
    (telescope M₁ f) (telescope M₂ f) (telescope M₃ f) (telescope M₄ f) (telescope M₅ f)
    (compLeft_comp_telescope f f₁) (compLeft_comp_telescope f f₂)
    (compLeft_comp_telescope f f₃) (compLeft_comp_telescope f f₄)
    (.piMap fun _ ↦ h₂) (.piMap fun _ ↦ h₃) (.piMap fun _ ↦ h₄)
    (.piMap fun _ ↦ h₂) (.piMap fun _ ↦ h₃) (.piMap fun _ ↦ h₄)
    (hM₁.bijective hf).2 (hM₂.bijective hf) (hM₄.bijective hf) (hM₅.bijective hf).1

/-- Extensions of derived complete modules are derived complete: in a short exact sequence
`0 → M₁ → M → M₂ → 0`, if `M₁` and `M₂` are derived complete then so is `M`. -/
theorem of_exact {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] {g : M₁ →ₗ[R] M} {g' : M →ₗ[R] M₂} (hg : Injective g) (hgg' : Exact g g')
    (hg' : Surjective g') (h₁ : IsDerivedComplete I M₁) (h₂ : IsDerivedComplete I M₂) :
    IsDerivedComplete I M :=
  -- The five lemma, for the sequence `0 → M₁ → M → M₂ → 0`.
  have h₀ : IsDerivedComplete I Unit := fun _ _ ↦
    ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  of_exact_of_exact_of_exact ((LinearMap.exact_zero_iff_injective Unit g).2 hg) hgg'
    ((LinearMap.exact_zero_iff_surjective Unit g').2 hg') h₀ h₁ h₂ h₀

/-- The product `M × N` of two derived complete modules is derived complete. -/
protected theorem prod (hM : IsDerivedComplete I M) (hN : IsDerivedComplete I N) :
    IsDerivedComplete I (M × N) :=
  .of_exact LinearMap.inl_injective Function.Exact.inl_snd LinearMap.snd_surjective hM hN

/-- Products of derived complete modules are derived complete. -/
theorem pi {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, IsDerivedComplete I (M i)) : IsDerivedComplete I (∀ i, M i) :=
  fun f hf ↦ by
    rw [← seqTelescope_const]
    exact bijective_seqTelescope_pi fun i ↦ by
      rw [seqTelescope_const]
      exact (h i).bijective hf

/-- In a derived `I`-complete module, every series `∑ fʲ • cⱼ` with `f ∈ I` has a sum `L` whose
remainder after `n` terms lies in `(f)ⁿ M`. -/
theorem exists_smodEq_sum_range (h : IsDerivedComplete I M) {f : R} (hf : f ∈ I) (c : ℕ → M) :
    ∃ L : M, ∀ n,
      (∑ j ∈ range n, f ^ j • c j) ≡ L [SMOD (Ideal.span {f} ^ n • ⊤ : Submodule R M)] := by
  obtain ⟨z, hz⟩ := (h.bijective hf).2 c
  refine ⟨z 0, fun n ↦ ?_⟩
  rw [eq_sum_range_add_pow_smul_of_telescope_eq hz 0 n]
  simp only [zero_add]
  rw [SModEq.sub_mem, sub_add_cancel_left]
  exact Submodule.neg_mem _ (Submodule.smul_mem_smul
    (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self f) n) trivial)

/-- An `I`-adically complete module is derived `I`-complete. -/
theorem of_isAdicComplete [IsAdicComplete I M] : IsDerivedComplete I M := by
  intro f hf
  have : IsHausdorff (Ideal.span {f}) M := IsHausdorff.of_le (I.span_singleton_le_iff_mem.2 hf)
  refine ⟨telescope_injective_of_isHausdorff, fun c ↦ ?_⟩
  -- Sum the tails `∑ⱼ fʲ • cₖ₊ⱼ` and compare `Lₖ` with `cₖ + f • Lₖ₊₁` modulo every `(f)ⁿ`.
  choose L hL using fun k ↦ IsAdicComplete.exists_smodEq_sum_range hf fun j ↦ c (k + j)
  refine ⟨L, funext fun k ↦ (IsHausdorff.eq_iff_smodEq (I := Ideal.span {f})).2 fun n ↦ ?_⟩
  have h₁ := (hL k (n + 1)).mono
    (Submodule.smul_mono_left (Ideal.pow_le_pow_right n.le_succ))
  have h₂ := (hL (k + 1) n).smul f
  rw [sum_range_succ'] at h₁
  have hsum : ∑ j ∈ range n, f ^ (j + 1) • c (k + (j + 1)) =
      f • ∑ j ∈ range n, f ^ j • c (k + 1 + j) := by
    simp only [smul_sum, smul_smul, pow_succ', add_assoc, add_comm 1]
  rw [hsum, pow_zero, one_smul, add_zero] at h₁
  rw [telescope_apply]
  have h := h₁.symm.sub h₂.symm
  rwa [add_sub_cancel_left] at h

/-- A module annihilated by a power of `I` is derived `I`-complete. -/
theorem of_pow_smul_eq_bot {k : ℕ} (hk : I ^ k • (⊤ : Submodule R M) = ⊥) :
    IsDerivedComplete I M :=
  have := isAdicComplete_of_pow_smul_eq_bot hk
  of_isAdicComplete

/-- Successive approximation from a derived `I`-complete source (`f ∈ I`) to an `(f')`-adically
Hausdorff target over a possibly different ring `S`. -/
theorem mem_range_of_approx {S M' X : Type*} [CommRing S] [AddCommGroup M'] [Module S M']
    {f : R} {f' : S} (hM : IsDerivedComplete I M) (hf : f ∈ I)
    [IsHausdorff (Ideal.span {f'}) M'] (φ : M →+ M') (hφ : ∀ m : M, φ (f • m) = f' • φ m)
    (g : X → M') (h : ∀ x : X, ∃ (m : M) (y : X), g x = φ m + f' • g y) (x : X) :
    g x ∈ Set.range φ :=
  mem_range_of_telescope_approx (hM.bijective hf).surjective telescope_injective_of_isHausdorff
    φ hφ g h x

/-- **Successive approximation.** Let `u : M → N` be a linear map between derived `I`-complete
modules and `f ∈ I`. If every point of a set `S ⊆ N` is the sum of a point of the range of `u` and
of `f` times a point of `S`, then `S` lies in the range of `u`. -/
theorem subset_range_of_subset_range_add_smul (hM : IsDerivedComplete I M)
    (hN : IsDerivedComplete I N) {f : R} (hf : f ∈ I) (u : M →ₗ[R] N) {S : Set N}
    (hS : S ⊆ (LinearMap.range u : Set N) + f • S) : S ⊆ LinearMap.range u := by
  intro x hx
  have key (y : S) : ∃ e : M, ∃ y' : S, (y : N) = u e + f • (y' : N) := by
    obtain ⟨_, ⟨e, rfl⟩, _, ⟨y', hy', rfl⟩, h⟩ := hS y.property
    exact ⟨e, ⟨y', hy'⟩, h.symm⟩
  exact mem_range_of_telescope_approx (hM.bijective hf).2 (hN.bijective hf).1
    u.toAddMonoidHom (map_smul u f) Subtype.val key ⟨x, hx⟩

/-- **Derived Nakayama surjectivity.** If `u : M →ₗ[R] N` is a linear map between derived
`I`-complete modules, `f ∈ I`, and `u` is surjective modulo `f • N`
(`⊤ ≤ LinearMap.range u ⊔ f • ⊤`), then `u` is surjective. -/
theorem surjective_of_le_range_sup_smul (hM : IsDerivedComplete I M) (hN : IsDerivedComplete I N)
    {f : R} (hf : f ∈ I) (u : M →ₗ[R] N)
    (h : (⊤ : Submodule R N) ≤ LinearMap.range u ⊔ f • (⊤ : Submodule R N)) :
    Function.Surjective u := fun x ↦
  LinearMap.mem_range.mp <|
    hM.subset_range_of_subset_range_add_smul hN hf u (S := Set.univ) (by
      simpa only [Submodule.top_coe, Submodule.coe_sup, Submodule.coe_pointwise_smul]
        using SetLike.coe_subset_coe.mpr h) (Set.mem_univ x)

/-- **Nakayama's lemma for derived complete modules.** A submodule `K` of a derived `I`-complete
module with `K ≤ f • K` for some `f ∈ I` is zero. No finiteness of `K` is needed. -/
theorem eq_bot_of_le_pointwise_smul (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I)
    {K : Submodule R M} (hK : K ≤ f • K) : K = ⊥ := by
  have h := hM.subset_range_of_subset_range_add_smul hM hf (0 : M →ₗ[R] M) (S := K) fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x f K).1 (hK hx)
    exact ⟨0, (LinearMap.range _).zero_mem, f • y, Set.smul_mem_smul_set hy, zero_add _⟩
  rw [LinearMap.range_zero] at h
  exact (Submodule.eq_bot_iff K).2 fun x hx ↦ h hx

/-- An `R`-linear map into a derived `I`-complete module annihilates every `f`-divisible submodule
(`f ∈ I`). -/
theorem map_eq_bot_of_le_pointwise_smul (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I)
    {E : Type*} [AddCommGroup E] [Module R E] (ω : E →ₗ[R] M)
    {K : Submodule R E} (hK : K ≤ f • K) : K.map ω = ⊥ := by
  refine hM.eq_bot_of_le_pointwise_smul hf ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists x f K).mp (hK hx)
  exact (Submodule.mem_smul_pointwise_iff_exists _ f _).mpr
    ⟨ω y, ⟨y, hy, rfl⟩, (map_smul ω f y).symm⟩

/-- Elementwise form of `TauCeti.IsDerivedComplete.map_eq_bot_of_le_pointwise_smul`: an `R`-linear
map into a derived `I`-complete module vanishes on every element of an `f`-divisible submodule. -/
theorem apply_eq_zero_of_le_pointwise_smul (hM : IsDerivedComplete I M) {f : R} (hf : f ∈ I)
    {E : Type*} [AddCommGroup E] [Module R E] (ω : E →ₗ[R] M)
    {K : Submodule R E} (hK : K ≤ f • K) {x : E} (hx : x ∈ K) : ω x = 0 :=
  (Submodule.eq_bot_iff _).mp (hM.map_eq_bot_of_le_pointwise_smul hf ω hK) _
    (Submodule.mem_map_of_mem hx)

/-- **Derived Nakayama for a finitely generated ideal.** If `M` is derived `I`-complete
and `I • M = M`, then `M` is zero (cf. Stacks, Tag 0G1U). -/
theorem subsingleton_of_smul_top_eq_top (hM : IsDerivedComplete I M) (hI : I.FG)
    (h : I • (⊤ : Submodule R M) = ⊤) : Subsingleton M := by
  classical
  obtain ⟨s, rfl⟩ := hI
  have ht := h.ge
  clear h
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Ideal.span_empty, Submodule.bot_smul] at ht
    have hz (x : M) : x = 0 := (Submodule.mem_bot (R := R)).mp (ht Submodule.mem_top)
    exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩
  | insert f t _ ih =>
    have hf : f ∈ Ideal.span (↑(insert f t) : Set R) := Ideal.subset_span (by simp)
    -- The range of the sum map is the span of the remaining generators acting on the module.
    let g : (↥(t : Set R) → M) →ₗ[R] M :=
      (Finsupp.lsum (S := R) fun i : (t : Set R) ↦ i.val • (LinearMap.id : M →ₗ[R] M)).comp
        (Finsupp.linearEquivFunOnFinite R M (t : Set R)).symm.toLinearMap
    have hg : LinearMap.range g = Ideal.span (t : Set R) • (⊤ : Submodule R M) := by
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _), Submodule.span_smul_eq]
      exact (Submodule.smul_top_eq_range_lsum (t : Set R)).symm
    have ht : (⊤ : Submodule R M) ≤ LinearMap.range g ⊔ f • (⊤ : Submodule R M) := by
      simpa only [Finset.coe_insert, Ideal.span_insert, Submodule.sup_smul,
        Submodule.ideal_span_singleton_smul, ← hg, sup_comm] using ht
    apply ih (hM.of_le (Ideal.span_mono (by simp)))
    rw [← hg, top_le_iff, LinearMap.range_eq_top]
    exact (IsDerivedComplete.pi fun _ ↦ hM).surjective_of_le_range_sup_smul hM hf g ht

/-- **Derived Nakayama finiteness lifting.** If `R` and `M` are derived `I`-complete, `f ∈ I`,
and `M` is generated modulo `f • M` by a finite set `s`, then `M` is a finitely generated
`R`-module. -/
theorem finite_of_le_span_sup_smul (hR : IsDerivedComplete I R) (hM : IsDerivedComplete I M)
    {f : R} (hf : f ∈ I) {s : Set M} (hs : s.Finite)
    (h : (⊤ : Submodule R M) ≤ Submodule.span R s ⊔ f • (⊤ : Submodule R M)) :
    Module.Finite R M := by
  have : Finite s := hs.to_subtype
  let _ : Fintype s := Fintype.ofFinite s
  let u : (s → R) →ₗ[R] M := (Pi.basisFun R s).constr R Subtype.val
  have hu : LinearMap.range u = Submodule.span R s := by
    rw [Module.Basis.constr_range, Subtype.range_coe]
  rw [← hu] at h
  exact Module.Finite.of_surjective u
    ((IsDerivedComplete.pi fun _ ↦ hR).surjective_of_le_range_sup_smul hM hf u h)

/-- **Derived Nakayama finiteness lifting from the quotient modulo `f`.** If `R` and `M` are
derived `I`-complete, `f ∈ I`, and `M ⧸ f • M` is a finitely generated `R`-module, then `M` is a
finitely generated `R`-module. -/
theorem finite_of_finite_quotient_smul (hR : IsDerivedComplete I R) (hM : IsDerivedComplete I M)
    {f : R} (hf : f ∈ I) (h : Module.Finite R (M ⧸ f • (⊤ : Submodule R M))) :
    Module.Finite R M := by
  obtain ⟨s, hs⟩ := h.fg_top
  let t : Set M := Quotient.out '' (s : Set (M ⧸ f • (⊤ : Submodule R M)))
  refine hR.finite_of_le_span_sup_smul hM hf (s.finite_toSet.image Quotient.out) ?_
  have hmk : Submodule.mkQ (f • (⊤ : Submodule R M)) '' t = s := by
    ext y
    simp [t]
  rw [top_le_iff, sup_comm, ← Submodule.map_mkQ_eq_top, Submodule.map_span, hmk, hs]

/-- If `I` is a finitely generated flat ideal and `R` is derived `I`-complete, an element
that is regular in `R ⧸ I` is regular in `R`. -/
theorem isLeftRegular_of_quotient [Module.Flat R I] (hc : IsDerivedComplete I R)
    (hfg : I.FG) {a : R} (h : IsLeftRegular (Ideal.Quotient.mk I a)) : IsLeftRegular a := by
  let K := LinearMap.ker (LinearMap.mulLeft R a)
  have hKI : K ≤ I := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply h.mul_left_eq_zero_iff.mp
    have hx₀ : a * x = 0 := LinearMap.mem_ker.mp hx
    rw [← map_mul, hx₀, map_zero]
  have hIK : I * K = K :=
    (I.inf_ker_mulLeft_eq_mul_of_flat a).symm.trans (inf_eq_right.mpr hKI)
  have htop : I • (⊤ : Submodule R K) = ⊤ := by
    rw [Ideal.smul_top_eq_comap_mul K I, mul_comm K I, hIK]
    exact Submodule.comap_subtype_self K
  have hcK : IsDerivedComplete I K := hc.ker hc _
  have hzero : Subsingleton K := hcK.subsingleton_of_smul_top_eq_top hfg htop
  exact (injective_iff_map_eq_zero (LinearMap.mulLeft R a)).mpr fun x hx ↦
    congrArg Subtype.val (hzero.elim (⟨x, hx⟩ : K) 0)

/-- **Retracts up to a scalar.** Let `a : M → N` and `b : N → M` be linear maps with
`a (b x) = c • x` for all `x`, where every element of `I` has a power divisible by `c`. If `M` is
derived `I`-complete, so is `N`. For `c = 1` this says that a retract of a derived complete module
is derived complete; for `I = (π)` and `c = πᵐ` it says that derived `π`-completeness passes along
maps which are inverse to each other up to `πᵐ`. -/
theorem of_comp_eq_smul (hM : IsDerivedComplete I M) (a : M →ₗ[R] N) (b : N →ₗ[R] M) {c : R}
    (hab : ∀ x, a (b x) = c • x) (hI : I ≤ (Ideal.span {c}).radical) : IsDerivedComplete I N := by
  intro f hf
  obtain ⟨n, hn⟩ := hI hf
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hn
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun y ↦ ?_⟩
  · -- `b ∘ z` is killed by the telescope map on `M`, so `c • z = 0`, and `z = fⁿ • z(· + n)`.
    have hb : (fun k ↦ b (z k)) = 0 := (map_eq_zero_iff _ (hM.bijective hf).1).1 <| by
      ext k
      rw [telescope_apply_compLeft, hz]
      simp
    funext k
    rw [eq_sum_range_add_pow_smul_of_telescope_eq hz k n, ← hr, mul_smul, ← hab,
      congrFun hb (k + n)]
    simp
  · -- The cokernel is killed by `c`, and every sequence is congruent to `fⁿ` times a sequence.
    have hc (w : ℕ → N) : c • w ∈ LinearMap.range (telescope N f) := by
      obtain ⟨e, he⟩ := (hM.bijective hf).2 fun k ↦ b (w k)
      refine ⟨fun k ↦ a (e k), funext fun k ↦ ?_⟩
      rw [telescope_apply_compLeft, he, Pi.smul_apply, hab]
    obtain ⟨w, hw⟩ := hc fun k ↦ r • y (k + n)
    refine ⟨(fun k ↦ ∑ j ∈ range n, f ^ j • y (k + j)) + w, ?_⟩
    rw [map_add, telescope_sum_range_pow_smul, hw]
    ext k
    simp [← hr, mul_comm r c, mul_smul]

end IsDerivedComplete

/-- Every module is derived complete for the zero ideal. -/
@[simp]
theorem isDerivedComplete_bot : IsDerivedComplete (⊥ : Ideal R) M := by
  intro f hf
  rw [Ideal.mem_bot.1 hf, telescope_zero]
  exact bijective_id

/-- Only the zero module is derived complete for the unit ideal: a constant sequence is killed by
the telescope map of `1`. -/
@[simp]
theorem isDerivedComplete_top_iff : IsDerivedComplete (⊤ : Ideal R) M ↔ Subsingleton M := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ f _ ↦ ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
    fun y ↦ ⟨y, Subsingleton.elim _ _⟩⟩⟩
  have := (h.bijective (Submodule.mem_top (x := 1))).1 (a₁ := fun _ ↦ x) (a₂ := fun _ ↦ y)
    (by ext; simp)
  exact congr_fun this 0

/-- For a finitely generated ideal `I`, a derived `I`-complete module is `I`-adically
precomplete: every `I`-adic Cauchy sequence has a limit. -/
theorem IsDerivedComplete.isPrecomplete (h : IsDerivedComplete I M) (hI : I.FG) :
    IsPrecomplete I M := by
  classical
  obtain ⟨s, hs⟩ := hI
  set v : s → R := Subtype.val
  have hv (i : s) : v i ∈ I := hs ▸ Ideal.subset_span i.property
  -- Some power `I ^ b k` lies in the ideal generated by the `k`-th powers of the generators.
  have hpow (k : ℕ) : ∃ b, I ^ b ≤ Ideal.span (Set.range fun i ↦ v i ^ k) := by
    refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ ⟨s, hs⟩
    rw [← hs, Ideal.span_le]
    exact fun g hg ↦ ⟨k, Ideal.subset_span ⟨⟨g, hg⟩, rfl⟩⟩
  choose b hb using hpow
  -- A monotone reindexing `a` with `I ^ a k ≤ span {vᵢᵏ}` and `k ≤ a k`.
  let a (n : ℕ) : ℕ := ∑ k ∈ range (n + 1), (b k + 1)
  have ha_mono : Monotone a := fun m n hmn ↦
    sum_le_sum_of_subset (range_subset_range.2 (Nat.succ_le_succ hmn))
  have hb_le (n : ℕ) : b n ≤ a n :=
    (Nat.le_succ _).trans (single_le_sum (f := fun k ↦ b k + 1) (fun _ _ ↦ Nat.zero_le _)
      (self_mem_range_succ n))
  have hn_le (n : ℕ) : n ≤ a n := le_of_lt <| by
    simpa using card_nsmul_le_sum (range (n + 1)) (fun k ↦ b k + 1) 1 fun _ _ ↦ Nat.le_add_left _ _
  refine ⟨fun x hx ↦ ?_⟩
  -- Write the successive differences of `x ∘ a` as combinations of `k`-th powers of generators.
  have hd (k : ℕ) : ∃ m : s → M, ∑ i, v i ^ k • m i = x (a (k + 1)) - x (a k) :=
    Submodule.mem_span_range_smul_top_iff_exists_fun.1 <| Submodule.smul_mono_left
      ((Ideal.pow_le_pow_right (hb_le k)).trans (hb k))
      (SModEq.sub_mem.1 (hx (ha_mono k.le_succ)).symm)
  choose m hm using hd
  -- Sum the resulting series separately for each generator.
  choose y hy using fun i ↦ h.exists_smodEq_sum_range (hv i) fun k ↦ m k i
  refine ⟨x (a 0) + ∑ i, y i, fun n ↦ (hx (hn_le n)).trans ?_⟩
  have htel : x (a n) = x (a 0) + ∑ i, ∑ k ∈ range n, v i ^ k • m k i := by
    rw [sum_comm, sum_congr rfl fun k _ ↦ hm k, sum_range_sub (fun k ↦ x (a k)),
      add_sub_cancel]
  rw [htel]
  refine (SModEq.refl _).add (SModEq.sum fun i _ ↦ (hy i n).mono ?_)
  exact Submodule.smul_mono_left (Ideal.pow_right_mono (I.span_singleton_le_iff_mem.2 (hv i)) n)

/-- **Classical and derived completeness.** For a finitely generated ideal `I`, a module is
`I`-adically complete if and only if it is derived `I`-complete and `I`-adically Hausdorff. -/
theorem isAdicComplete_iff_isDerivedComplete_and_isHausdorff (hI : I.FG) :
    IsAdicComplete I M ↔ IsDerivedComplete I M ∧ IsHausdorff I M :=
  ⟨fun _ ↦ ⟨.of_isAdicComplete, inferInstance⟩, fun ⟨h, hH⟩ ↦
    { toIsHausdorff := hH, toIsPrecomplete := h.isPrecomplete hI }⟩

/-- **The kernel of a linear map from a complete module to a separated one is complete**, for a
finitely generated ideal. -/
theorem _root_.LinearMap.isAdicComplete_ker {N : Type*} [AddCommGroup N] [Module R N]
    {u : M →ₗ[R] N} (hI : I.FG) [IsAdicComplete I M] [IsHausdorff I N] :
    IsAdicComplete I (LinearMap.ker u) :=
  (isAdicComplete_iff_isDerivedComplete_and_isHausdorff hI).mpr
    ⟨IsDerivedComplete.of_isAdicComplete.ker_of_telescope_injective (fun _ hf ↦
      have := IsHausdorff.of_le (M := N) (I.span_singleton_le_iff_mem.mpr hf)
      telescope_injective_of_isHausdorff) u, inferInstance⟩

/-- Derived completeness is not closed under direct sums: if `f` is a non-zero-divisor and not a
unit, the free module `⊕_ℕ R` is not derived `f`-complete. The sequence of basis vectors is not
a telescope difference, since the series `∑ₙ fⁿ • eₙ` would have to converge. -/
theorem not_isDerivedComplete_finsupp {f : R} (hf : f ∈ nonZeroDivisors R) (hu : ¬IsUnit f) :
    ¬IsDerivedComplete (Ideal.span {f}) (ℕ →₀ R) := by
  intro h
  obtain ⟨x, hx⟩ := (h.bijective (Ideal.mem_span_singleton_self f)).2
    fun n ↦ Finsupp.single n 1
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (x 0).support
  -- The `k`-th coordinate of `x₀ = ∑_{j ≤ k} fʲ • eⱼ + fᵏ⁺¹ • xₖ₊₁` is `fᵏ (1 + f rₖ)`.
  have h₀ := congr($(eq_sum_range_add_pow_smul_of_telescope_eq hx 0 (k + 1)) k)
  rw [Finsupp.notMem_support_iff.1 hk, add_apply, sum_apply,
    sum_eq_single_of_mem k (self_mem_range_succ k) fun j _ hj ↦ by
      simp [hj]] at h₀
  simp only [zero_add, smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h₀
  have h₁ : (1 + f * x (k + 1) k) * f ^ k = 0 := by rw [h₀]; ring
  rw [mul_right_mem_nonZeroDivisors_eq_zero_iff (pow_mem hf k)] at h₁
  exact hu (.of_mul_eq_one (-x (k + 1) k) (by linear_combination -h₁))

end TauCeti
