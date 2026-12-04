/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis

import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Passing `A`-spans to the limit along an `I`-adic topological basis

Let `A` be a commutative `R`-algebra with an `I`-adic topological basis
`c : TauCeti.AdicBasis ι I A`. This file establishes the abstract passage-to-the-limit principle
for `A`-spans of decreasing preimages of `R`-submodules:

* `TauCeti.AdicBasis.sum_coord_smul_eq_of_injective_liftBaseChange`: under injective base change
  `A ⊗_R D' → P`, two finite `A`-linear combinations in `D'` with the same sum in `P` have
  equal `c.coord s`-weighted `R`-linear combinations.
* `TauCeti.AdicBasis.sum_b_smul_sum_coord_smul`: double-sum rearrangement exchanging basis
  vectors `c.b s` and coordinate coefficients `c.coord s (b i)`.
* `TauCeti.AdicBasis.mem_span_of_forall_mem_span_preimage`: passage to the limit for `A`-spans of
  decreasing preimages `Q' k ⁻¹' D' k` along `c`.
* `TauCeti.AdicBasis.mem_span_of_forall_mem_span_preimage_span_singleton`: specialization to a
  principal ideal `I = Ideal.span {r}` under `r`-saturation (`r • v ∈ D → v ∈ D`).

## Provenance

Adapted and generalized from `New.Period.mem_span_of_forall_mem_span_preimage` in
`src/Lib/PadicHodge/Limit/CrystallineLimit.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Submodule TensorProduct

namespace TauCeti.AdicBasis

section SpanLimit

variable {ι R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {I : Ideal R}

/-- If the base-change map `A ⊗_R D' → P` is injective, then two finite `A`-linear combinations
of elements of `D'` with the same sum in `P` have the same `c.coord s`-weighted `R`-linear
combination in `P`. -/
theorem sum_coord_smul_eq_of_injective_liftBaseChange {P : Type*} [AddCommGroup P]
    [Module A P] [Module R P] [IsScalarTower R A P] {D' : Submodule R P}
    (c : AdicBasis ι I A) (hinj : Function.Injective (D'.subtype.liftBaseChange A))
    {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂]
    {a₁ : κ₁ → A} {d₁ : κ₁ → D'} {a₂ : κ₂ → A} {d₂ : κ₂ → D'}
    (h : ∑ i, a₁ i • (d₁ i : P) = ∑ j, a₂ j • (d₂ j : P)) (s : ι) :
    ∑ i, c.coord s (a₁ i) • (d₁ i : P) = ∑ j, c.coord s (a₂ j) • (d₂ j : P) := by
  have ht : (∑ i, a₁ i ⊗ₜ[R] d₁ i : A ⊗[R] D') = ∑ j, a₂ j ⊗ₜ[R] d₂ j := by
    apply hinj
    simpa [map_sum] using h
  have hlift := congrArg (fun t : A ⊗[R] D' ↦
    (TensorProduct.lift (LinearMap.lsmul R D' ∘ₗ c.coord s) t : P)) ht
  simpa [map_sum] using hlift

/-- For any finite support `S : Finset ι` and finite family `(b i, v i)`, the `c.b`-weighted sum
of the coordinate sums `∑ i, c.coord s (b i) • v i` equals the sum of the truncated coordinate
approximations `(∑ s ∈ S, c.coord s (b i) • c.b s) • v i`. -/
theorem sum_b_smul_sum_coord_smul {P : Type*} [AddCommMonoid P] [Module A P] [Module R P]
    [IsScalarTower R A P] (c : AdicBasis ι I A) {κ : Type*} [Fintype κ]
    (S : Finset ι) (b : κ → A) (v : κ → P) :
    ∑ s ∈ S, c.b s • ∑ i, c.coord s (b i) • v i =
      ∑ i, (∑ s ∈ S, c.coord s (b i) • c.b s) • v i := by
  simp only [Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ by
    rw [smul_comm, smul_assoc]

variable {M N : Type*} {N' : ℕ → Type*}
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [AddCommGroup N] [Module A N] [Module R N] [IsScalarTower R A N]
  [∀ k : ℕ, AddCommGroup (N' k)] [∀ k : ℕ, Module A (N' k)]
  [∀ k : ℕ, Module R (N' k)] [∀ k : ℕ, IsScalarTower R A (N' k)]

/-- Passage to the limit for `A`-spans along an `I`-adic topological basis `c : AdicBasis ι I A`.
Let `Q : M →ₗ[A] N` and `Q' k : M →ₗ[A] N' k` be `A`-linear maps such that `Q` sends `ker (Q' k)`
into `I ^ k • N`, and let `D ⊆ N` and `D' k ⊆ N' k` be `R`-submodules such that
`A ⊗_R D' k → N' k` is injective, the preimages `Q' k ⁻¹' D' k` decrease, `D` contains all
`I`-adic limits of sequences in `Q (Q' k ⁻¹' D' k)`, and `D` is `I`-adically pure in `N`. If `N`
is `I`-adically complete and `A ⊗_R D` is `I`-adically precomplete, then any `x : M` in the
`A`-span of `Q' k ⁻¹' D' k` for every `k` satisfies `Q x ∈ Submodule.span A (D : Set N)`. -/
theorem mem_span_of_forall_mem_span_preimage (c : AdicBasis ι I A) [IsAdicComplete I N]
    {Q : M →ₗ[A] N} {Q' : ∀ k : ℕ, M →ₗ[A] N' k}
    {D : Submodule R N} [IsPrecomplete I (A ⊗[R] D)]
    {D' : ∀ k : ℕ, Submodule R (N' k)}
    (hker : ∀ (k : ℕ) (v : M), Q' k v = 0 → Q v ∈ I ^ k • (⊤ : Submodule R N))
    (hinj : ∀ k : ℕ, Function.Injective ((D' k).subtype.liftBaseChange A))
    (hanti : ∀ ⦃k m : ℕ⦄ (v : M), k ≤ m → Q' m v ∈ D' m → Q' k v ∈ D' k)
    (hclosed : ∀ z : N,
      (∀ k : ℕ, ∃ v : M, Q' k v ∈ D' k ∧ Q v - z ∈ I ^ k • (⊤ : Submodule R N)) → z ∈ D)
    (hsat : ∀ (k : ℕ) (z : D), (z : N) ∈ I ^ k • (⊤ : Submodule R N) →
      z ∈ I ^ k • (⊤ : Submodule R D))
    {x : M} (hx : ∀ k : ℕ, x ∈ Submodule.span A (Q' k ⁻¹' (D' k : Set (N' k)))) :
    Q x ∈ Submodule.span A (D : Set N) := by
  classical
  -- Step 1: Extract finite `A`-span presentations of `x` and form coordinate sequences `U s k`.
  choose n b y hy using fun k ↦ Submodule.mem_span_set'.mp (hx k)
  let U (s : ι) (k : ℕ) : M := ∑ i, c.coord s (b k i) • (y k i).val
  have hU (s : ι) (k : ℕ) : Q' k (U s k) ∈ D' k := by
    simpa [U] using sum_mem fun i _ ↦ (D' k).smul_mem (c.coord s (b k i)) (y k i).property
  have hU_compat (s : ι) {k m : ℕ} (hkm : k ≤ m) : Q' k (U s k - U s m) = 0 := by
    simpa [U, sub_eq_zero, map_sub, map_sum, LinearMap.map_smul_of_tower] using
      c.sum_coord_smul_eq_of_injective_liftBaseChange (hinj k) (d₁ := fun i ↦ ⟨_, (y k i).property⟩)
        (d₂ := fun j ↦ ⟨_, hanti _ hkm (y m j).property⟩)
        (by simpa [map_sum, map_smul] using congrArg (Q' k) ((hy k).trans (hy m).symm)) s
  -- Step 2: Take `I`-adic limits `z s ∈ D` of `Q (U s k)` for each basis index `s`.
  choose z hz using fun s ↦ IsPrecomplete.prec' (I := I) (f := fun k ↦ Q (U s k))
    fun {k m} hkm ↦ SModEq.sub_mem.mpr (by simpa using hker _ _ (hU_compat s hkm))
  replace hz (s : ι) (k : ℕ) := SModEq.sub_mem.mp (hz s k)
  lift z to ι → D using fun s ↦ hclosed _ fun k ↦ ⟨U s k, hU s k, hz s k⟩
  -- Step 3: Assemble the convergent tensor sum `ω ∈ A ⊗_R D` along monotone supports `S k`.
  obtain ⟨S, hS_mono, hS, hcoord⟩ := c.exists_monotone_coord_support b
  have hz_small (k : ℕ) (s : ι) (hs : s ∉ S k) : z s ∈ I ^ k • (⊤ : Submodule R D) := by
    have hQ : Q (U s k) ∈ I ^ k • (⊤ : Submodule R N) := smul_top_le_comap_smul_top (I ^ k)
      (Q.restrictScalars R) (sum_mem fun i _ ↦ smul_mem_smul (hcoord k i s hs) mem_top)
    exact hsat k (z s) (by simpa using sub_mem hQ (hz s k))
  obtain ⟨ω, hω⟩ := IsPrecomplete.prec' (I := I) (f := fun k ↦ ∑ s ∈ S k, c.b s ⊗ₜ[R] z s)
    fun {k m} hkm ↦ by
      rw [SModEq.sub_mem, sub_mem_comm_iff, ← Finset.sum_sdiff_eq_sub (hS_mono hkm)]
      exact sum_mem fun s hs ↦ mem_comap.mp <| smul_top_le_comap_smul_top (I ^ k)
        (TensorProduct.mk R A D (c.b s)) (hz_small k s (Finset.mem_sdiff.mp hs).right)
  -- Step 4: Identify `Q x` with the image of `ω` in `N` using `I`-adic Hausdorffness.
  suffices hω_eq : Q x = D.subtype.liftBaseChange A ω by
    simpa using (D.subtype.range_liftBaseChange A).le ⟨ω, hω_eq.symm⟩
  refine eq_of_sub_eq_zero (IsHausdorff.haus' (I := I) _ fun k ↦ SModEq.zero.mpr ?_)
  have hb_close := sum_mem (t := Finset.univ) fun i _ ↦ mem_comap.mp <| smul_top_le_comap_smul_top
    (I ^ k) ((LinearMap.toSpanSingleton A N (Q (y k i))).restrictScalars R) (hS k i)
  have hz_close := sum_mem (t := S k) fun s _ ↦ mem_comap.mp <| smul_top_le_comap_smul_top
    (I ^ k) ((LinearMap.lsmul A N (c.b s)).restrictScalars R) (hz s k)
  have hω_close := mem_comap.mp <| smul_top_le_comap_smul_top (I ^ k)
    ((D.subtype.liftBaseChange A).restrictScalars R) (SModEq.sub_mem.mp (hω k))
  have h_eq : Q x - D.subtype.liftBaseChange A ω =
      (∑ i, (b k i - ∑ s ∈ S k, c.coord s (b k i) • c.b s) • Q (y k i)) +
      (∑ s ∈ S k, c.b s • (Q (U s k) - z s)) +
      D.subtype.liftBaseChange A (∑ s ∈ S k, c.b s ⊗ₜ[R] z s - ω) := by
    rw [← hy k, map_sub, map_sum, map_sum]; simp only [U, map_sum, map_smul, sub_smul, smul_sub,
      LinearMap.map_smul_of_tower, Finset.sum_sub_distrib, c.sum_b_smul_sum_coord_smul,
      LinearMap.liftBaseChange_tmul, Submodule.coe_subtype]; abel
  exact h_eq ▸ add_mem (add_mem hb_close hz_close) hω_close

/-- Specialization of `mem_span_of_forall_mem_span_preimage` to a principal ideal
`I = Ideal.span {r}`: `I`-adic purity of `D` in `N` follows from `r`-saturation
(`r • v ∈ D → v ∈ D`). -/
theorem mem_span_of_forall_mem_span_preimage_span_singleton {r : R}
    (c : AdicBasis ι (Ideal.span {r}) A) [IsAdicComplete (Ideal.span {r}) N]
    {Q : M →ₗ[A] N} {Q' : ∀ k : ℕ, M →ₗ[A] N' k}
    {D : Submodule R N} [IsPrecomplete (Ideal.span {r}) (A ⊗[R] D)]
    {D' : ∀ k : ℕ, Submodule R (N' k)}
    (hker : ∀ (k : ℕ) (v : M), Q' k v = 0 → Q v ∈ Ideal.span {r} ^ k • (⊤ : Submodule R N))
    (hinj : ∀ k : ℕ, Function.Injective ((D' k).subtype.liftBaseChange A))
    (hanti : ∀ ⦃k m : ℕ⦄ (v : M), k ≤ m → Q' m v ∈ D' m → Q' k v ∈ D' k)
    (hclosed : ∀ z : N,
      (∀ k : ℕ, ∃ v : M, Q' k v ∈ D' k ∧ Q v - z ∈ Ideal.span {r} ^ k • (⊤ : Submodule R N)) →
        z ∈ D)
    (hsat : ∀ v : N, r • v ∈ D → v ∈ D)
    {x : M} (hx : ∀ k : ℕ, x ∈ Submodule.span A (Q' k ⁻¹' (D' k : Set (N' k)))) :
    Q x ∈ Submodule.span A (D : Set N) := by
  refine c.mem_span_of_forall_mem_span_preimage hker hinj hanti hclosed (fun k z hz ↦ ?_) hx
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at hz ⊢
  obtain ⟨v, -, hv⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
  have hvD : v ∈ D := by
    clear hz
    induction k generalizing v with
    | zero => simpa [← hv] using z.property
    | succ k ih => exact hsat v (ih (r • v) (by simpa [pow_succ, mul_smul] using hv))
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨⟨v, hvD⟩, Submodule.mem_top, Subtype.ext hv⟩

end SpanLimit

end TauCeti.AdicBasis
