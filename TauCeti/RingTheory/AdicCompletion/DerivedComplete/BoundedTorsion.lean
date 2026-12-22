/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Module
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Derived complete modules with bounded torsion

A derived `(r)`-complete module need not be separated. If the `r`-power torsion of its
classical completion is bounded, however, the kernel of completion is `r`-divisible and
therefore zero. This is the last step of Lue Pan, *On locally analytic vectors of the
completed cohomology of modular curves*, Lemma 4.4.4. We give the argument for maps out of
derived complete modules using `TauCeti.IsDerivedComplete.eq_bot_of_le_pointwise_smul`.

The same argument applies when the `r`-power torsion of the module itself is bounded
(`TauCeti.IsDerivedComplete.isAdicComplete_span_singleton_of_bounded_torsion`).
-/

public section

open Pointwise

namespace TauCeti.IsDerivedComplete

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {r : R} {k : ℕ}

/-- A map from a derived complete module is injective if its kernel is contained in
`r^(k+1) M` and the `r`-power torsion of its target stabilizes at exponent `k`. -/
theorem injective_of_ker_le_of_bounded_torsion {I : Ideal R} (hM : IsDerivedComplete I M)
    (hr : r ∈ I) (g : M →ₗ[R] N) (hg : g.ker ≤ r ^ (k + 1) • (⊤ : Submodule R M))
    (ht : ∀ x : N, r ^ (k + 1) • x = 0 → r ^ k • x = 0) : Function.Injective g := by
  refine LinearMap.ker_eq_bot.mp (hM.eq_bot_of_le_pointwise_smul hr ?_)
  intro x hx
  obtain ⟨y, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hg hx)
  rw [LinearMap.mem_ker, map_smul] at hx
  exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨r ^ k • y, by rw [LinearMap.mem_ker, map_smul]; exact ht _ hx,
      by rw [← mul_smul, pow_succ']⟩

/-- A derived `(r)`-complete module is classically complete if its completion has bounded
`r`-power torsion. There is no torsion hypothesis on the module itself. -/
theorem isAdicComplete_of_bounded_torsion (hM : IsDerivedComplete (Ideal.span {r}) M)
    (ht : ∀ x : AdicCompletion (Ideal.span {r}) M, r ^ (k + 1) • x = 0 → r ^ k • x = 0) :
    IsAdicComplete (Ideal.span {r}) M := by
  have := hM.isPrecomplete (Submodule.fg_span_singleton r)
  refine AdicCompletion.of_bijective_iff.mp
    ⟨hM.injective_of_ker_le_of_bounded_torsion (Ideal.mem_span_singleton_self r) _ ?_ ht,
      AdicCompletion.of_surjective _ _⟩
  rw [AdicCompletion.ker_of_span_singleton]
  exact iInf_le _ (k + 1)

/-- A derived `(r)`-complete module whose `r`-power torsion stabilizes at exponent `k` is
`(r)`-adically Hausdorff. -/
theorem isHausdorff_span_singleton_of_bounded_torsion
    (hM : IsDerivedComplete (Ideal.span {r}) M)
    (ht : ∀ x : M, r ^ (k + 1) • x = 0 → r ^ k • x = 0) : IsHausdorff (Ideal.span {r}) M := by
  let K : Submodule R M := ⨅ n : ℕ, r ^ n • ⊤
  have hK : K ≤ r • K := fun x hx ↦ by
    have hdiv (n : ℕ) : ∃ y : M, r ^ n • y = x := by
      simpa [Submodule.mem_smul_pointwise_iff_exists] using (Submodule.mem_iInf _).1 hx n
    -- If `x = r ^ (k + 1) y`, then `r ^ k y` is again divisible by all powers of `r`.
    obtain ⟨y, hy⟩ := hdiv (k + 1)
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
      ⟨r ^ k • y, (Submodule.mem_iInf _).2 fun n ↦ ?_, by rw [← hy, ← mul_smul, pow_succ']⟩
    obtain ⟨z, hz⟩ := hdiv (k + 1 + n)
    have h := ht (y - r ^ n • z) (by rw [smul_sub, hy, ← mul_smul, ← pow_add, hz, sub_self])
    rw [smul_sub, sub_eq_zero, smul_comm] at h
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2 ⟨_, Submodule.mem_top, h.symm⟩
  refine ⟨fun x hx ↦ ?_⟩
  rw [← Submodule.mem_bot R, ← hM.eq_bot_of_le_pointwise_smul (Ideal.mem_span_singleton_self r) hK]
  refine (Submodule.mem_iInf _).2 fun n ↦ ?_
  simpa only [SModEq.zero, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] using hx n

/-- A derived `(r)`-complete module whose `r`-power torsion stabilizes at exponent `k` is
classically `(r)`-adically complete. -/
theorem isAdicComplete_span_singleton_of_bounded_torsion
    (hM : IsDerivedComplete (Ideal.span {r}) M)
    (ht : ∀ x : M, r ^ (k + 1) • x = 0 → r ^ k • x = 0) : IsAdicComplete (Ideal.span {r}) M :=
  (isAdicComplete_iff_isDerivedComplete_and_isHausdorff (Submodule.fg_span_singleton r)).2
    ⟨hM, hM.isHausdorff_span_singleton_of_bounded_torsion ht⟩

end TauCeti.IsDerivedComplete
