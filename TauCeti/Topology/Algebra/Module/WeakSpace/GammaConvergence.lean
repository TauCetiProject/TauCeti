/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Topology.Semicontinuity.GammaConvergence

/-!
# Γ-convergence of conforming discretizations in the weak topology

A conforming discretization of the minimization of a functional `I` on a space `E` minimizes `I`
over sets `s n ⊆ E`, typically finite-dimensional subspaces. In the language of Γ-convergence the
discrete problem minimizes the functional equal to `I` on `s n` and to `⊤` off it, which is
`(s n).piecewise I ⊤`.

If every point of `E` of finite energy `I x ≠ ⊤` is the limit, in the original topology, of points
`y n` that eventually lie in `s n`, and `I` is upper semicontinuous for the original topology and
sequentially lower semicontinuous for the weak topology, then these functionals sequentially
Γ-converge to `I` in the weak topology (`TauCeti.tendstoGamma_piecewise_top_toWeakSpace`). This is
Γ-convergence in the sense of `TauCeti.TendstoGamma` (liminf inequality along sequences and
recovery sequences), which can differ from neighbourhood Γ-convergence when the weak topology is
not first-countable. Together with
`TauCeti.TendstoGamma.isMinOn_and_tendsto_of_almostMinimizer` this shows that weak limits of
almost minimizers of the discrete problems minimize `I`.

## References

* S. Bartels, *Numerical Methods for Nonlinear Partial Differential Equations*, Springer Series
  in Computational Mathematics 47, Springer, 2015, Definition 4.1 and Theorem 4.1, p. 87.
-/

public section

open Filter Set Topology

namespace TauCeti

variable {𝕜 E : Type*} [CommSemiring 𝕜] [TopologicalSpace 𝕜] [ContinuousAdd 𝕜]
  [ContinuousConstSMul 𝕜 𝕜] [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]

/-- **Γ-convergence of conforming discretizations.** Let every point `x` of `E` with `I x ≠ ⊤` be a
limit of points `y n` that eventually lie in `s n`, and let `I : E → EReal` be upper semicontinuous
and sequentially weakly lower semicontinuous. Then the functionals equal to `I` on `s n` and to `⊤`
off `s n` sequentially Γ-converge (`TauCeti.TendstoGamma`) to `I` in the weak topology. -/
theorem tendstoGamma_piecewise_top_toWeakSpace {I : E → EReal} {s : ℕ → Set E}
    [∀ n x, Decidable (x ∈ s n)]
    (hdense : ∀ x, I x ≠ ⊤ → ∃ y : ℕ → E, (∀ᶠ n in atTop, y n ∈ s n) ∧ Tendsto y atTop (𝓝 x))
    (hlsc : SeqLowerSemicontinuous fun x : WeakSpace 𝕜 E ↦ I ((toWeakSpace 𝕜 E).symm x))
    (husc : UpperSemicontinuous I) :
    TendstoGamma (fun n (x : WeakSpace 𝕜 E) ↦ (s n).piecewise I ⊤ ((toWeakSpace 𝕜 E).symm x))
      fun x ↦ I ((toWeakSpace 𝕜 E).symm x) := by
  refine hlsc.tendstoGamma_of_le
    (.of_forall fun n x ↦ Set.le_piecewise (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_top) _) fun x ↦ ?_
  -- At a point of infinite energy the constant sequence is a recovery sequence.
  by_cases hx : I ((toWeakSpace 𝕜 E).symm x) = ⊤
  · exact ⟨fun _ ↦ x, tendsto_const_nhds, hx ▸ le_top⟩
  -- A recovery sequence: points of `s n` converging to `x` in the original topology.
  obtain ⟨y, hys, hy⟩ := hdense ((toWeakSpace 𝕜 E).symm x) hx
  have hyw := ((WeakSpace.continuous_toWeakSpace (𝕜 := 𝕜)).tendsto _).comp hy
  rw [LinearEquiv.apply_symm_apply] at hyw
  refine ⟨_, hyw, ?_⟩
  calc limsup (fun n ↦ (s n).piecewise I ⊤ ((toWeakSpace 𝕜 E).symm (toWeakSpace 𝕜 E (y n)))) atTop
      = limsup (I ∘ y) atTop := limsup_congr <| hys.mono fun n hn ↦ by
        rw [LinearEquiv.symm_apply_apply]
        exact Set.piecewise_eq_of_mem _ _ _ hn
    _ ≤ limsup I (𝓝 ((toWeakSpace 𝕜 E).symm x)) := hy.limsup_comp_le_limsup
    _ ≤ I ((toWeakSpace 𝕜 E).symm x) := husc.limsup_le _

end TauCeti
