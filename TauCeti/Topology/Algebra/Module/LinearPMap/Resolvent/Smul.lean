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

Multiplying a partial linear map `A` by a nonzero scalar `c` keeps its domain and kernel
(`LinearPMap.ker_smul`), and `c z • I - c • A = c • (z • I - A)` on that domain. So the spectral
data of `c • A` are those of `A` rescaled by `c`:

* its eigenvalues are the `c z` for the eigenvalues `z` of `A`
  (`LinearPMap.mem_pointSpectrum_smul_iff`, `LinearPMap.pointSpectrum_smul`);
* its resolvent set and spectrum are those of `A` multiplied by `c`
  (`LinearPMap.continuousResolventSet_smul`, `LinearPMap.spectrum_smul`), with
  resolvent `R(c z, c • A) = c⁻¹ R(z, A)` (`LinearPMap.resolvent_smul`);
* it has compact resolvent exactly when `A` does (`LinearPMap.hasCompactResolvent_smul_iff`).

For instance an elliptic operator whose principal symbol is `c |ξ|²` with `c > 0`, such as the
Dolbeault Laplacian of a Kähler metric with `c = 1/2`, is `c` times one normalized to `|ξ|²`, and
these identities move its spectral theory between the two normalizations. The case `c = -1` is
`LinearPMap.resolvent_neg` and `LinearPMap.hasCompactResolvent_neg_iff`.

## Main results

* `LinearPMap.mem_pointSpectrum_smul_iff`: `c z` is an eigenvalue of `c • A` iff `z` is one of
  `A`; as sets, `LinearPMap.pointSpectrum_smul`.
* `LinearPMap.pointSpectrum_zero_smul_subset`: `0 • A` has no nonzero eigenvalue.
* `LinearPMap.isResolventAt_smul_iff`: `R` inverts `c z • I - c • A` iff `c • R` inverts
  `z • I - A`, for every `c`.
* `LinearPMap.mem_continuousResolventSet_smul_iff` and `LinearPMap.mem_spectrum_smul_iff`: the
  resolvent set and the spectrum are rescaled by `c`; as sets,
  `LinearPMap.continuousResolventSet_smul` and `LinearPMap.spectrum_smul`.
* `LinearPMap.resolvent_smul`: `R(c z, c • A) = c⁻¹ R(z, A)`, for every `c`.
* `LinearPMap.hasCompactResolvent_smul_iff`: compact resolvent is invariant under nonzero scaling.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Chapter III, §6.
-/

public section

open scoped Pointwise

namespace LinearPMap

/-! ### The point spectrum -/

variable {𝕜 X : Type*} [Field 𝕜] [AddCommGroup X] [Module 𝕜 X] {A : X →ₗ.[𝕜] X} {c z : 𝕜}

/-- On the domain, the shift of `c • A` at `c z` is `c` times the shift of `A` at `z`. -/
private theorem smul_smul_sub_smul_apply (x : A.domain) :
    (c * z) • (x : X) - (c • A) x = c • (z • (x : X) - A x) := by
  rw [smul_apply, smul_sub, mul_smul]

/-- `c z` is an eigenvalue of `c • A` exactly when `z` is an eigenvalue of `A`, for `c ≠ 0`. -/
@[simp]
theorem mem_pointSpectrum_smul_iff (hc : c ≠ 0) :
    c * z ∈ (c • A).pointSpectrum ↔ z ∈ A.pointSpectrum := by
  -- `(c • A).domain` is `A.domain` by definition (`LinearPMap.smul_domain` is `rfl`), so both
  -- sides of `h` are functions on the same type.
  have h : (fun x : (c • A).domain ↦ (c * z) • (x : X) - (c • A) x) =
      (c • · : X → X) ∘ fun x : A.domain ↦ z • (x : X) - A x :=
    funext fun x ↦ smul_smul_sub_smul_apply (A := A) x
  rw [mem_pointSpectrum_iff, mem_pointSpectrum_iff, h,
    (smul_right_injective X hc).of_comp_iff]

/-- **Scaling the point spectrum.** For `c ≠ 0`, the eigenvalues of `c • A` are those of `A`
multiplied by `c`. -/
theorem pointSpectrum_smul (hc : c ≠ 0) : (c • A).pointSpectrum = c • A.pointSpectrum := by
  ext μ
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc, smul_eq_mul,
    ← mem_pointSpectrum_smul_iff (A := A) (z := c⁻¹ * μ) hc, mul_inv_cancel_left₀ hc]

/-- The zero multiple `0 • A` has no nonzero eigenvalue: for `μ ≠ 0`, its shift
`μ • I - 0 • A` is `μ • I`, which is injective. This is the `c = 0` counterpart of
`LinearPMap.pointSpectrum_smul`. -/
theorem pointSpectrum_zero_smul_subset : ((0 : 𝕜) • A).pointSpectrum ⊆ {0} := by
  intro μ hμ
  rw [Set.mem_singleton_iff]
  by_contra h
  refine (mem_pointSpectrum_iff.1 hμ) fun x y hxy ↦ ?_
  simp only [smul_apply, zero_smul, sub_zero] at hxy
  exact Subtype.ext (smul_right_injective X h hxy)

/-! ### The resolvent -/

variable [TopologicalSpace X] [ContinuousConstSMul 𝕜 X] {R : X →L[𝕜] X}

/-- If `R` inverts the shift of `c • A` at `c z`, then `c • R` inverts the shift of `A` at `z`. -/
private theorem IsResolventAt.smul_of_smul (h : IsResolventAt (c • A) (c * z) R) :
    IsResolventAt A z (c • R) := by
  have hdom (y : X) : (c • R) y ∈ A.domain := A.domain.smul_mem c (h.mem_domain y)
  refine ⟨hdom, fun y ↦ ?_, fun x ↦ ?_⟩
  · have hA : A ⟨(c • R) y, hdom y⟩ = c • A ⟨R y, h.mem_domain y⟩ := by
      rw [← map_smul]
      exact congrArg A (Subtype.ext (by
        simp only [FunLike.coe_smul, Pi.smul_apply, Submodule.coe_smul]))
    rw [hA, FunLike.coe_smul, Pi.smul_apply, smul_comm z c, ← smul_sub,
      ← smul_smul_sub_smul_apply (A := A) ⟨R y, h.mem_domain y⟩]
    exact h.smul_sub_apply y
  · rw [FunLike.coe_smul, Pi.smul_apply, ← R.map_smul, ← smul_smul_sub_smul_apply]
    exact h.apply_smul_sub x

/-- **Scaling the resolvent.** `R` inverts `c z • I - c • A` exactly when `c • R` inverts
`z • I - A`. For `c = 0` both sides say that the module is zero. -/
@[simp]
theorem isResolventAt_smul_iff :
    IsResolventAt (c • A) (c * z) R ↔ IsResolventAt A z (c • R) := by
  rcases eq_or_ne c 0 with rfl | hc
  · -- For `c = 0`, the right-inverse identity of either side says that every vector vanishes.
    constructor <;> intro h
    · have : Subsingleton X := subsingleton_of_forall_eq 0 fun y ↦ by
        rw [← h.smul_sub_apply y]
        simp only [smul_apply, zero_mul, zero_smul, sub_zero]
      exact .of_subsingleton
    · have : Subsingleton X := subsingleton_of_forall_eq 0 fun y ↦ by
        have h0 : (⟨(0 • R : X →L[𝕜] X) y, h.mem_domain y⟩ : A.domain) = 0 :=
          Subtype.ext (by
            simp only [FunLike.coe_smul, Pi.smul_apply, zero_smul, ZeroMemClass.coe_zero])
        rw [← h.smul_sub_apply y, h0, map_zero, FunLike.coe_smul, Pi.smul_apply, zero_smul,
          smul_zero, sub_zero]
      exact .of_subsingleton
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

/-- **Scaling the resolvent set**, as an equality of sets: for `c ≠ 0`, the resolvent set of
`c • A` is that of `A` multiplied by `c`. -/
theorem continuousResolventSet_smul (hc : c ≠ 0) :
    (c • A).continuousResolventSet = c • A.continuousResolventSet := by
  ext μ
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc, smul_eq_mul,
    ← mem_continuousResolventSet_smul_iff (A := A) (z := c⁻¹ * μ) hc, mul_inv_cancel_left₀ hc]

/-- **Scaling the spectrum**, as an equality of sets: for `c ≠ 0`, the spectrum of `c • A` is
that of `A` multiplied by `c`. -/
theorem spectrum_smul (hc : c ≠ 0) : (c • A).spectrum = c • A.spectrum := by
  ext μ
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc, smul_eq_mul,
    ← mem_spectrum_smul_iff (A := A) (z := c⁻¹ * μ) hc, mul_inv_cancel_left₀ hc]

/-- **The resolvent of a scalar multiple.** `R(c z, c • A) = c⁻¹ R(z, A)`. This holds at every `c`
and `z`: off the resolvent set of `A`, and for `c = 0`, both sides are `0`. -/
@[simp]
theorem resolvent_smul (c : 𝕜) (A : X →ₗ.[𝕜] X) (z : 𝕜) :
    (c • A).resolvent (c * z) = c⁻¹ • A.resolvent z := by
  rcases eq_or_ne c 0 with rfl | hc
  · -- `0` inverts `0 • I - 0 • A = 0` only on the zero space.
    ext x
    by_cases h : 0 * z ∈ ((0 : 𝕜) • A).continuousResolventSet
    · have hx := smul_sub_apply_resolvent h x
      simp only [zero_mul, zero_smul, smul_apply, sub_zero] at hx
      simp [← hx]
    · rw [resolvent_of_notMem_continuousResolventSet h]
      simp
  by_cases hz : z ∈ A.continuousResolventSet
  · apply resolvent_eq_of_isResolventAt
    rw [isResolventAt_smul_iff, smul_inv_smul₀ hc]
    exact isResolventAt_resolvent hz
  · rw [resolvent_of_notMem_continuousResolventSet hz, resolvent_of_notMem_continuousResolventSet
      (mt (mem_continuousResolventSet_smul_iff hc).mp hz)]
    exact ContinuousLinearMap.ext fun _ ↦ (smul_zero _).symm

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
  rw [resolvent_smul, FunLike.coe_smul]
  exact hcomp.smul c⁻¹

end LinearPMap

end
