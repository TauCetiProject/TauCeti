/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Compact
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectrumParts

/-!
# Resolvents of a nonzero scalar multiple of a partial linear map

Multiplying a partial linear map `A` by a nonzero scalar `c` keeps its domain and kernel, and
`c z • I - c • A = c • (z • I - A)` on that domain. So the spectral data of `c • A` are those of
`A` rescaled by `c`:

* its eigenvalues are the `c z` for the eigenvalues `z` of `A`
  (`LinearPMap.mem_pointSpectrum_smul_iff`);
* its resolvent set and spectrum are those of `A` multiplied by `c`
  (`LinearPMap.mem_continuousResolventSet_smul_iff`, `LinearPMap.mem_spectrum_smul_iff`), with
  resolvent `R(c z, c • A) = c⁻¹ R(z, A)` (`LinearPMap.resolvent_smul`);
* it has compact resolvent exactly when `A` does (`LinearPMap.hasCompactResolvent_smul_iff`).

For instance an elliptic operator whose principal symbol is `c |ξ|²` with `c > 0`, such as the
Dolbeault Laplacian of a Kähler metric with `c = 1/2`, is `c` times one normalized to `|ξ|²`, and
these identities move its spectral theory between the two normalizations. The case `c = -1` is
`LinearPMap.resolvent_neg` and `LinearPMap.hasCompactResolvent_neg_iff`.

## Main results

* `LinearPMap.ker_smul`: `ker (c • A) = ker A` for `c ≠ 0`.
* `LinearPMap.mem_pointSpectrum_smul_iff`: `c z` is an eigenvalue of `c • A` iff `z` is one of
  `A`.
* `LinearPMap.isResolventAt_smul_iff`: `R` inverts `c z • I - c • A` iff `c • R` inverts
  `z • I - A`, for every `c`.
* `LinearPMap.mem_continuousResolventSet_smul_iff` and `LinearPMap.mem_spectrum_smul_iff`: the
  resolvent set and the spectrum are rescaled by `c`.
* `LinearPMap.resolvent_smul`: `R(c z, c • A) = c⁻¹ R(z, A)`.
* `LinearPMap.hasCompactResolvent_smul_iff`: compact resolvent is invariant under nonzero scaling.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Chapter III, §6.
-/

public section

namespace LinearPMap

/-! ### The kernel and the point spectrum -/

section Kernel

variable {R S E F : Type*} [Ring R] [Ring S] {σ : R →+* S} [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module S F]

/-- Multiplying a partial linear map by a nonzero scalar does not change its kernel. -/
@[simp]
theorem ker_smul {M : Type*} [Semiring M] [IsCancelMulZero M] [Module M F]
    [Module.IsTorsionFree M F] [SMulCommClass S M F] (f : E →ₛₗ.[σ] F) (c : M) (hc : c ≠ 0) :
    (c • f).ker = f.ker := by
  ext x
  simp only [mem_ker_iff]
  exact exists_congr fun y ↦ and_congr_right fun _ ↦ smul_eq_zero_iff_right hc

end Kernel

variable {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X] {A : X →ₗ.[𝕜] X} {c z : 𝕜}

/-- On the domain, the shift of `c • A` at `c z` is `c` times the shift of `A` at `z`. -/
private theorem smul_smul_sub_smul_apply (x : A.domain) :
    (c * z) • (x : X) - (c • A) x = c • (z • (x : X) - A x) := by
  rw [smul_apply, smul_sub, mul_smul]

/-- `c z` is an eigenvalue of `c • A` exactly when `z` is an eigenvalue of `A`, for `c ≠ 0`. -/
@[simp]
theorem mem_pointSpectrum_smul_iff (hc : c ≠ 0) :
    c * z ∈ (c • A).pointSpectrum ↔ z ∈ A.pointSpectrum := by
  have h : (fun x : (c • A).domain ↦ (c * z) • (x : X) - (c • A) x) =
      (c • · : X → X) ∘ fun x : A.domain ↦ z • (x : X) - A x :=
    funext fun x ↦ smul_smul_sub_smul_apply (A := A) x
  rw [mem_pointSpectrum_iff, mem_pointSpectrum_iff, h,
    (smul_right_injective X hc).of_comp_iff]

/-! ### The resolvent -/

variable [TopologicalSpace X] [ContinuousConstSMul 𝕜 X] {R : X →L[𝕜] X}

/-- If `R` inverts the shift of `c • A` at `c z`, then `c • R` inverts the shift of `A` at `z`. -/
private theorem IsResolventAt.smul_of_smul (h : IsResolventAt (c • A) (c * z) R) :
    IsResolventAt A z (c • R) := by
  have hdom (y : X) : (c • R) y ∈ A.domain := A.domain.smul_mem c (h.mem_domain y)
  refine ⟨hdom, fun y ↦ ?_, fun x ↦ ?_⟩
  · have hA : A ⟨(c • R) y, hdom y⟩ = c • A ⟨R y, h.mem_domain y⟩ := by
      rw [← map_smul]
      congr 1
    rw [hA, FunLike.coe_smul, Pi.smul_apply, smul_comm z c, ← smul_sub,
      ← smul_smul_sub_smul_apply (A := A) ⟨R y, h.mem_domain y⟩]
    exact h.smul_sub_apply y
  · rw [FunLike.coe_smul, Pi.smul_apply, ← R.map_smul, ← smul_smul_sub_smul_apply]
    exact h.apply_smul_sub x

omit [ContinuousConstSMul 𝕜 X] in
/-- Over the zero module, every continuous linear map inverts every shift. -/
private theorem isResolventAt_of_subsingleton [Subsingleton X] : IsResolventAt A z R :=
  ⟨fun y ↦ by rw [Subsingleton.elim (R y) 0]; exact zero_mem _, fun _ ↦ Subsingleton.elim _ _,
    fun _ ↦ Subsingleton.elim _ _⟩

/-- **Scaling the resolvent.** `R` inverts `c z • I - c • A` exactly when `c • R` inverts
`z • I - A`. For `c = 0` both sides say that the module is zero. -/
@[simp]
theorem isResolventAt_smul_iff :
    IsResolventAt (c • A) (c * z) R ↔ IsResolventAt A z (c • R) := by
  rcases eq_or_ne c 0 with rfl | hc
  · -- For `c = 0`, the right-inverse identity of either side says that every vector vanishes.
    constructor <;> intro h <;>
    · have : Subsingleton X :=
        ⟨fun a b ↦ by rw [← h.smul_sub_apply a, ← h.smul_sub_apply b]; simp⟩
      exact isResolventAt_of_subsingleton
  refine ⟨IsResolventAt.smul_of_smul, fun h ↦ ?_⟩
  have h' : IsResolventAt (c⁻¹ • c • A) (c⁻¹ * (c * z)) (c • R) := by
    rwa [inv_smul_smul₀ hc, inv_mul_cancel_left₀ hc]
  simpa only [inv_smul_smul₀ hc] using h'.smul_of_smul

/-- **Scaling the resolvent set.** For `c ≠ 0`, `c z` lies in the resolvent set of `c • A`
exactly when `z` lies in the resolvent set of `A`. -/
@[simp]
theorem mem_continuousResolventSet_smul_iff (hc : c ≠ 0) :
    c * z ∈ (c • A).continuousResolventSet ↔ z ∈ A.continuousResolventSet := by
  simp only [mem_continuousResolventSet_iff, isResolventAt_smul_iff]
  refine ⟨fun ⟨R, hR⟩ ↦ ⟨c • R, hR⟩, fun ⟨R, hR⟩ ↦ ⟨c⁻¹ • R, ?_⟩⟩
  rwa [smul_inv_smul₀ hc]

/-- **Scaling the spectrum.** For `c ≠ 0`, `c z` lies in the spectrum of `c • A` exactly when `z`
lies in the spectrum of `A`. -/
theorem mem_spectrum_smul_iff (hc : c ≠ 0) :
    c * z ∈ (c • A).spectrum ↔ z ∈ A.spectrum := by
  rw [mem_spectrum_iff, mem_spectrum_iff, mem_continuousResolventSet_smul_iff hc]

/-- **The resolvent of a scalar multiple.** For `c ≠ 0` and `z` in the resolvent set of `A`,
`R(c z, c • A) = c⁻¹ R(z, A)`. -/
@[simp]
theorem resolvent_smul (hc : c ≠ 0) (hz : z ∈ A.continuousResolventSet) :
    (c • A).resolvent (c * z) = c⁻¹ • A.resolvent z := by
  apply resolvent_eq_of_isResolventAt
  rw [isResolventAt_smul_iff, smul_inv_smul₀ hc]
  exact isResolventAt_resolvent hz

/-- **Compact resolvent under scaling.** For `c ≠ 0`, `c • A` has compact resolvent exactly when
`A` does. -/
@[simp]
theorem hasCompactResolvent_smul_iff (hc : c ≠ 0) :
    (c • A).HasCompactResolvent ↔ A.HasCompactResolvent := by
  suffices h : ∀ {c : 𝕜} {B : X →ₗ.[𝕜] X}, c ≠ 0 → B.HasCompactResolvent →
      (c • B).HasCompactResolvent from
    ⟨fun h' ↦ by simpa only [inv_smul_smul₀ hc] using h (inv_ne_zero hc) h', h hc⟩
  intro c B hc hB
  obtain ⟨z, hz, hcomp⟩ := hasCompactResolvent_def.1 hB
  refine .of_isCompactOperator_resolvent ((mem_continuousResolventSet_smul_iff hc).2 hz) ?_
  rw [resolvent_smul hc hz, FunLike.coe_smul]
  exact hcomp.smul c⁻¹

end LinearPMap

end
