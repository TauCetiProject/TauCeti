/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.OpenMapping

import TauCeti.RingTheory.Huber.Matrix
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Small perturbations of surjections over a Tate ring

Surjective linear maps of complete modules over a Tate ring stay surjective under small
perturbations, and finite generating families of a module stay generating. These are the
statements of Kiehl's Lemma 1.3.

## Main results

* `LinearMap.surjective_sub_of_forall_exists`: `f - ε` is surjective when `ε` is smaller than `f`
  on a set `S` whose elements become small under powers of a unit `ϖ`.
* `LinearMap.exists_mem_nhds_forall_surjective_sub`: over a Tate ring, the maps `ε` which send `S`
  into a suitable neighbourhood of `0` satisfy this.
* `TauCeti.Huber.IsTateRing.eventually_span_range_eq_top`: a family close to a finite generating
  family generates.

## References

* R. Kiehl, *Theorem A und Theorem B in der nichtarchimedischen Funktionentheorie*, Lemma 1.3.
-/

public section

open Filter Set Pointwise TauCeti.Huber
open scoped Topology

namespace LinearMap

section Series

variable {A M N : Type*} [CommRing A] [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M]
  [CompleteSpace M] [NonarchimedeanAddGroup M] [Module A M]
  [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [T2Space N] [Module A N]

/-- **A small perturbation of a surjection is surjective.** Let `ϖ` be a unit and `S` a set of
elements with `ϖ ^ k • S → 0`, such that each element of `N` has a multiple by a power of `ϖ` in
`f '' S`. If `ε` sends `S` into `ϖ • f '' S`, then `f - ε` is surjective. -/
theorem surjective_sub_of_forall_exists (f ε : M →ₗ[A] N) (hf : Continuous f) (hε : Continuous ε)
    {ϖ : A} (hϖ : IsUnit ϖ) {S : Set M}
    (hS : ∀ U ∈ 𝓝 (0 : M), ∀ᶠ k in atTop, ∀ m ∈ S, ϖ ^ k • m ∈ U)
    (hεS : ∀ m ∈ S, ∃ m' ∈ S, ε m = f (ϖ • m'))
    (hgen : ∀ y : N, ∃ k : ℕ, ∃ m ∈ S, f m = ϖ ^ k • y) : Function.Surjective (f - ε) := by
  intro y
  obtain ⟨k, m, hm, hfm⟩ := hgen y
  choose g hgS hg using hεS
  let next : S → S := fun m ↦ ⟨g m m.property, hgS m m.property⟩
  let x (n : ℕ) : M := ϖ ^ n • (next^[n] ⟨m, hm⟩ : M)
  have hεx (n : ℕ) : ε (x n) = f (x (n + 1)) := by
    simp only [x, Function.iterate_succ_apply', map_smul, pow_succ, mul_smul]
    exact congrArg _ ((hg _ _).trans (map_smul _ _ _))
  have hx : Summable x := by
    refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
    rw [Nat.cofinite_eq_atTop]
    exact fun U hU ↦ (hS U hU).mono fun n hn ↦ hn _ (Subtype.coe_prop _)
  have hfx := hx.hasSum.map f hf
  have hsum := hfx.sub ((hasSum_nat_add_iff' 1).mpr hfx)
  have hεsum : HasSum (fun n ↦ f (x n) - f (x (n + 1))) ((f - ε) (∑' n, x n)) := by
    have h := hfx.sub (hx.hasSum.map ε hε)
    rw [LinearMap.sub_apply]
    simpa only [Function.comp_def, hεx] using h
  have h0 : (f - ε) (∑' n, x n) = ϖ ^ k • y := by
    refine hεsum.unique ?_
    simpa [Function.comp_def, x, hfm] using hsum
  obtain ⟨u, hu⟩ := hϖ.pow k
  refine ⟨(↑u⁻¹ : A) • ∑' n, x n, ?_⟩
  rw [map_smul, h0, ← hu, smul_smul, Units.inv_mul, one_smul]

end Series

variable {A M N : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M] [CompleteSpace M]
  [NonarchimedeanAddGroup M] [(𝓝 (0 : M)).IsCountablyGenerated] [Module A M] [ContinuousSMul A M]
  [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N] [T2Space N] [BaireSpace N]
  [Module A N] [ContinuousSMul A N]

/-- **Surjectivity is stable under small perturbations over a Tate ring**: let `f : M → N` be a
continuous surjective linear map, `ϖ` a pseudouniformiser and `S` a neighbourhood of `0` in `M`
with `ϖ ^ k • S → 0`. There is a neighbourhood `U` of `0` in `N` such that `f - ε` is surjective
for each continuous linear `ε` with `ε '' S ⊆ U`. -/
theorem exists_mem_nhds_forall_surjective_sub (f : M →ₗ[A] N) (hf : Continuous f)
    (hsurj : Function.Surjective f) {ϖ : A} (hϖ : IsPseudoUniformizer ϖ) {S : Set M}
    (hS₀ : S ∈ 𝓝 0) (hS : ∀ U ∈ 𝓝 (0 : M), ∀ᶠ k in atTop, ∀ m ∈ S, ϖ ^ k • m ∈ U) :
    ∃ U ∈ 𝓝 (0 : N), ∀ ε : M →ₗ[A] N, Continuous ε → MapsTo ε S U →
      Function.Surjective (f - ε) := by
  have hopen := f.isOpenMap_of_isTateRing hsurj hf.continuousAt
  have hfS : f '' S ∈ 𝓝 (0 : N) := map_zero f ▸ hopen.image_mem_nhds hS₀
  obtain ⟨u, hu⟩ := hϖ.isUnit
  refine ⟨u • f '' S, ?_, fun ε hε hεS ↦
    surjective_sub_of_forall_exists f ε hf hε hϖ.isUnit hS (fun m hm ↦ ?_) fun y ↦ ?_⟩
  · simpa using smul_mem_nhds_smul u hfS
  · obtain ⟨_, ⟨m', hm', rfl⟩, h⟩ := hεS hm
    exact ⟨m', hm', by
      rw [← h, map_smul]
      exact congrArg (· • f m') hu⟩
  · have h : Tendsto (fun k ↦ ϖ ^ k • y) atTop (𝓝 0) := by
      simpa using hϖ.isTopologicallyNilpotent.smul_const y
    obtain ⟨k, m, hm, hfm⟩ := (h.eventually_mem hfS).exists
    exact ⟨k, m, hm, hfm⟩

end LinearMap

namespace TauCeti.Huber

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
  [T2Space A] [IsTopologicalRing A] [IsTateRing A]
  {N : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [T0Space N] [BaireSpace N] [Module A N] [ContinuousSMul A N]
  {ι : Type*} [Finite ι]

/-- **A family close to a finite generating family generates.** -/
theorem IsTateRing.eventually_span_range_eq_top (g : ι → N)
    (hg : Submodule.span A (range g) = ⊤) :
    ∀ᶠ g' in 𝓝 g, Submodule.span A (range g') = ⊤ := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  have hnil : ∀ a ∈ P.idealImage 1, IsTopologicallyNilpotent a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := (P.mem_idealImage _).mp ha
    refine P.hasBasis_nhds_zero.tendsto_right_iff.mpr fun n _ ↦ ?_
    filter_upwards [eventually_ge_atTop n] with k hk
    exact (P.mem_idealImage _).mpr ⟨i ^ k,
      Ideal.pow_le_pow_right hk (Ideal.pow_mem_pow (by simpa using hi) k), by simp⟩
  set V : Set (ι → A) := univ.pi fun _ ↦ (P.idealImage 1 : Set A)
  have hV : V ∈ 𝓝 0 :=
    set_pi_mem_nhds finite_univ fun _ _ ↦ P.hasBasis_nhds_zero.mem_of_mem trivial
  have hW : Fintype.linearCombination A g '' V ∈ 𝓝 (0 : N) :=
    map_zero (Fintype.linearCombination A g) ▸
      (IsTateRing.isOpenMap_linearCombination g hg).image_mem_nhds hV
  have hev : ∀ᶠ g' in 𝓝 g, ∀ i, g' i - g i ∈ Fintype.linearCombination A g '' V := by
    refine eventually_all.mpr fun i ↦ ?_
    have h : Tendsto (fun g' : ι → N ↦ g' i - g i) (𝓝 g) (𝓝 0) := by
      simpa using ((continuous_apply i).tendsto g).sub_const (g i)
    exact h.eventually_mem hW
  filter_upwards [hev] with g' hg'
  choose B hBV hB using hg'
  have hunit : IsUnit (1 + Matrix.of B) := by
    rw [← sub_neg_eq_add]
    exact isUnit_one_sub_of_isTopologicallyNilpotent_entries fun i j ↦
      (hnil _ (hBV i j (mem_univ _))).neg
  have hg'B (i : ι) : g' i = ∑ j, (1 + Matrix.of B) i j • g j := by
    simp only [Matrix.add_apply, Matrix.of_apply, add_smul, Finset.sum_add_distrib,
      Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [← Fintype.linearCombination_apply, hB, add_sub_cancel]
  rw [eq_top_iff, ← hg, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  obtain ⟨C, hC⟩ := hunit.exists_left_inv
  have hk : g k = ∑ i, C k i • g' i := by
    simp_rw [hg'B, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, hC, Matrix.one_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hk]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

end TauCeti.Huber
