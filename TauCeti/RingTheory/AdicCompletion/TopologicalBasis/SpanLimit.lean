/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis

import Mathlib.Order.PartialSups
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Passing `A`-spans to the limit along an `I`-adic topological basis

Let `A` be a commutative `R`-algebra with an `I`-adic topological basis
`c : TauCeti.AdicBasis ι I A`. This file establishes the abstract passage-to-the-limit principle
for `A`-spans of decreasing preimages of `R`-submodules:

* `TauCeti.AdicBasis.exists_monotone_coord_support`: monotone finite index supports approximating
  a sequence of finite families in `A` modulo `I ^ k • A`.
* `TauCeti.AdicBasis.mem_span_of_forall_mem_span_preimage`: passage to the limit for `A`-spans of
  decreasing preimages `Q' k ⁻¹' D' k` along `c`.
* `TauCeti.AdicBasis.mem_span_of_forall_mem_span_preimage_span_singleton`: specialization to a
  principal ideal `I = Ideal.span {r}` under `r`-saturation (`r • v ∈ D → v ∈ D`).

## Provenance

Adapted and generalized from `New.Period.exists_monotone_coord_support` and
`New.Period.mem_span_of_forall_mem_span_preimage` in
`src/Lib/PadicHodge/Limit/CrystallineLimit.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Submodule TensorProduct

namespace TauCeti.AdicBasis

section Support

variable {ι R A : Type*} [CommRing R] [AddCommGroup A] [Module R A] {I : Ideal R}

/-- For a sequence of finite families `b k` in a module with an `I`-adic topological basis `c`,
there are increasing finite sets `S k` of basis indices such that every `b k i` is approximated
modulo `I ^ k • A` by its coordinate sum over `S k`, and every coordinate outside `S k` lies in
`I ^ k`. -/
theorem exists_monotone_coord_support (c : AdicBasis ι I A) {κ : ℕ → Type*} [∀ k, Finite (κ k)]
    (b : ∀ k : ℕ, κ k → A) :
    ∃ S : ℕ → Finset ι, Monotone S ∧
      (∀ (k : ℕ) (i : κ k),
        b k i - ∑ s ∈ S k, c.coord s (b k i) • c.b s ∈ I ^ k • (⊤ : Submodule R A)) ∧
      ∀ (k : ℕ) (i : κ k) (s : ι), s ∉ S k → c.coord s (b k i) ∈ I ^ k := by
  classical
  choose S hS using fun k : ℕ ↦
    (Filter.eventually_all.mpr fun i : κ k ↦
      c.eventually_sub_sum_mem (b k i) k).exists_forall_of_atTop
  refine ⟨partialSups S, (partialSups S).mono, fun k ↦ hS k _ (le_partialSups S k), ?_⟩
  intro k i s hs
  have h_approx : b k i - Finsupp.linearCombination R c.b
      (∑ s' ∈ partialSups S k, Finsupp.single s' (c.coord s' (b k i))) ∈
        I ^ k • (⊤ : Submodule R A) := by
    simpa only [map_sum, Finsupp.linearCombination_single] using hS k _ (le_partialSups S k) i
  simpa [Finsupp.single_apply, hs] using c.coord_sub_mem_pow h_approx s

end Support

section SpanLimit

variable {ι R A M N : Type*} {N' : ℕ → Type*}
  [CommRing R] [CommRing A] [Algebra R A] {I : Ideal R}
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
  choose n b y hy using fun k ↦ Submodule.mem_span_set'.mp (hx k)
  let U (s : ι) (k : ℕ) : M := ∑ i, c.coord s (b k i) • (y k i).val
  have hU (s : ι) (k : ℕ) : Q' k (U s k) ∈ D' k := by
    simpa [U] using sum_mem fun i _ ↦ (D' k).smul_mem (c.coord s (b k i)) (y k i).property
  have hU_compat (s : ι) {k m : ℕ} (hkm : k ≤ m) : Q' k (U s k - U s m) = 0 := by
    let v (m : ℕ) (hkm : k ≤ m) : A ⊗[R] D' k :=
      ∑ i, b m i ⊗ₜ[R] (⟨_, hanti _ hkm (y m i).property⟩ : D' k)
    have hv : v k le_rfl = v m hkm := hinj k (by simpa [v, ← hy m] using congrArg (Q' k) (hy k))
    have h_eq := congrArg (fun t : A ⊗[R] D' k ↦
      (TensorProduct.lift (LinearMap.lsmul R (D' k) ∘ₗ c.coord s) t).val) hv
    simpa only [U, v, sub_eq_zero, map_sub, map_sum, LinearMap.map_smul_of_tower,
      TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lsmul_apply, Submodule.coe_sum,
      Submodule.coe_smul_of_tower] using h_eq
  choose z hz using fun s ↦ IsPrecomplete.prec' (I := I) (f := fun k ↦ Q (U s k))
    fun {k m} hkm ↦ SModEq.sub_mem.mpr (by simpa using hker _ _ (hU_compat s hkm))
  replace hz (s : ι) (k : ℕ) : Q (U s k) - z s ∈ I ^ k • (⊤ : Submodule R N) :=
    SModEq.sub_mem.mp (hz s k)
  lift z to ι → D using fun s ↦ hclosed _ fun k ↦ ⟨U s k, hU s k, hz s k⟩
  obtain ⟨S, hS_mono, hS, hcoord⟩ := c.exists_monotone_coord_support b
  have hz_small (k : ℕ) (s : ι) (hs : s ∉ S k) : z s ∈ I ^ k • (⊤ : Submodule R D) := by
    have hQ_small : Q (U s k) ∈ I ^ k • (⊤ : Submodule R N) :=
      Submodule.smul_top_le_comap_smul_top (I ^ k) (Q.restrictScalars R)
        (sum_mem fun i _ ↦ Submodule.smul_mem_smul (hcoord k i s hs) Submodule.mem_top)
    exact hsat k (z s) (by simpa using sub_mem hQ_small (hz s k))
  have h_cauchy {k m : ℕ} (hkm : k ≤ m) : SModEq (I ^ k • (⊤ : Submodule R (A ⊗[R] D)))
      (∑ s ∈ S k, c.b s ⊗ₜ[R] z s) (∑ s ∈ S m, c.b s ⊗ₜ[R] z s) := by
    rw [SModEq.sub_mem, sub_mem_comm_iff, ← Finset.sum_sdiff_eq_sub (hS_mono hkm)]
    exact sum_mem fun s hs ↦ Submodule.mem_comap.mp <| Submodule.smul_top_le_comap_smul_top (I ^ k)
      (TensorProduct.mk R A D (c.b s)) (hz_small k s (Finset.mem_sdiff.mp hs).right)
  obtain ⟨ω, hω⟩ := IsPrecomplete.prec' (I := I) (f := fun k ↦ ∑ s ∈ S k, c.b s ⊗ₜ[R] z s) h_cauchy
  suffices hω_eq : Q x = D.subtype.liftBaseChange A ω by
    simpa using (D.subtype.range_liftBaseChange A).le ⟨ω, hω_eq.symm⟩
  refine eq_of_sub_eq_zero (IsHausdorff.haus' (I := I) _ fun k ↦ SModEq.zero.mpr ?_)
  have hb_close := sum_mem (t := Finset.univ) fun i _ ↦ Submodule.mem_comap.mp <|
    Submodule.smul_top_le_comap_smul_top (I ^ k)
      ((LinearMap.toSpanSingleton A N (Q (y k i))).restrictScalars R) (hS k i)
  have hz_close := sum_mem (t := S k) fun s _ ↦ Submodule.mem_comap.mp <|
    Submodule.smul_top_le_comap_smul_top (I ^ k)
      ((LinearMap.lsmul A N (c.b s)).restrictScalars R) (hz s k)
  have hω_close := Submodule.mem_comap.mp <| Submodule.smul_top_le_comap_smul_top (I ^ k)
    ((D.subtype.liftBaseChange A).restrictScalars R) (SModEq.sub_mem.mp (hω k))
  simpa [U, ← hy k, sub_smul, Finset.sum_smul, Finset.smul_sum, smul_sub, Finset.univ.sum_comm,
    smul_comm (c.b _)] using add_mem (add_mem hb_close hz_close) hω_close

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
  obtain ⟨v, -, hv⟩ := (Submodule.mem_map).mp hz
  have hv' : r ^ k • v = z := hv
  have hvD : v ∈ D := by
    clear hz hv
    induction k generalizing v with
    | zero => simpa [← hv'] using z.property
    | succ k ih => exact hsat v (ih (r • v) (by simpa [pow_succ, mul_smul] using hv'))
  exact (Submodule.mem_map).mpr ⟨⟨v, hvD⟩, Submodule.mem_top, Subtype.ext hv'⟩

end SpanLimit

end TauCeti.AdicBasis
