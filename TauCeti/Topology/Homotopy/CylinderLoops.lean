/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.CompactConvergence.Postcomp
public import TauCeti.Topology.Homotopy.OfPath

/-!
# The free homotopy of loops swept out by a cylinder

The loops `t ↦ u(s, t)` of a continuous map `u` of `ℝ × ℝ` (`TauCeti.cylinderLoops`), with
`u(s, 0) = u(s, 1)`, which converge in `C(I, M)` to loops `γ₀` as `s → -∞` and `γ₁` as `s → ∞`,
sweep out a free homotopy of loops from `γ₁` to `γ₀` (`TauCeti.cylinderLoopHomotopy`): from the
positive end, the input of a Floer cylinder, to the negative end, its output. A stationary
cylinder `u(s, t) = γ(t)` sweeps out the constant homotopy
(`TauCeti.cylinderLoopHomotopy_eq_refl`).

On a compact `M`, convergence of the loops in `C(I, M)` is uniform convergence after an injective
continuous map `e : M → F` into a Hausdorff uniform space
(`TauCeti.tendsto_cylinderLoops_of_tendstoUniformly`).

## Main definitions

* `TauCeti.cylinderLoops`: the loops of a map of the cylinder.
* `TauCeti.cylinderLoopHomotopy`: the free homotopy of loops a cylinder sweeps out between its two
  asymptotic loops.

## Main results

* `TauCeti.tendsto_cylinderLoops_of_tendstoUniformly`: on a compact space, uniform convergence of
  the loops after an injective continuous map is convergence in `C(I, M)`.
* `TauCeti.cylinderLoopHomotopy_eq_refl`: a stationary cylinder sweeps out the constant homotopy.
-/

public section

noncomputable section

open ContinuousMap Filter Set Topology

namespace TauCeti

variable {M : Type*} [TopologicalSpace M]

/-- The **loops of a map of the cylinder**: for a continuous `u : ℝ × ℝ → M`, the continuous family
of maps `t ↦ u(s, t)` of the unit interval, `s ∈ ℝ`. -/
def cylinderLoops (u : ℝ × ℝ → M) (hu : Continuous u) : C(ℝ, C(unitInterval, M)) :=
  ContinuousMap.curry ⟨fun q : ℝ × unitInterval => u (q.1, q.2), by fun_prop⟩

@[simp]
theorem cylinderLoops_apply (u : ℝ × ℝ → M) (hu : Continuous u) (s : ℝ) (t : unitInterval) :
    cylinderLoops u hu s t = u (s, t) :=
  (rfl)

variable {u : ℝ × ℝ → M} {a b : M} {γ₀ : Path a a} {γ₁ : Path b b}

/-- The loops of a map of the cylinder with `u(s, 0) = u(s, 1)` are closed. -/
theorem cylinderLoops_apply_zero_eq_apply_one (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1)) (s : ℝ) :
    cylinderLoops u hu s 0 = cylinderLoops u hu s 1 := by
  simpa using hper s

/-- **Convergence of the loops of a cylinder on a compact space.** On a compact space `M`, if the
loops `t ↦ u(s, t)` converge along a filter `l` to a curve `x` uniformly after an injective
continuous map `e` into a Hausdorff uniform space, then they converge along `l` in `C(I, M)` to
every loop `γ` that agrees with `x` on the unit interval. -/
theorem tendsto_cylinderLoops_of_tendstoUniformly [CompactSpace M] {F : Type*} [UniformSpace F]
    [T2Space F] {e : M → F} (he : Continuous e) (he_inj : Function.Injective e)
    (hu : Continuous u) {l : Filter ℝ} {x : ℝ → M} {γ : C(unitInterval, M)}
    (hγ : ∀ t : unitInterval, γ t = x t)
    (hconv : TendstoUniformly (fun s (t : ℝ) => e (u (s, t))) (e ∘ x) l) :
    Tendsto (cylinderLoops u hu) l (𝓝 γ) := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly_comp he he_inj]
  have hγe : e ∘ γ = (e ∘ x) ∘ fun t : unitInterval => (t : ℝ) :=
    funext fun t => by simp [hγ]
  rw [hγe]
  exact hconv.comp fun t : unitInterval => (t : ℝ)

/-- **The free homotopy of loops swept out by a cylinder.** Let `u : ℝ × ℝ → M` be continuous with
`u(s, 0) = u(s, 1)` for every `s`, whose loops `t ↦ u(s, t)` converge in `C(I, M)` to a loop `γ₀` as
`s → -∞` and to a loop `γ₁` as `s → ∞`. Then the loops of `u` form a free homotopy of loops from
`γ₁` to `γ₀`: from the positive end, the input of a Floer cylinder, to its negative end, the output.
It is the reverse of the homotopy `ContinuousMap.HomotopyWith.ofTendstoAtBotAtTop` swept out by the
loops in increasing `s`. -/
def cylinderLoopHomotopy (hu : Continuous u) (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 (γ₀ : C(unitInterval, M))))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 (γ₁ : C(unitInterval, M)))) :
    HomotopyWith (γ₁ : C(unitInterval, M)) γ₀ fun g => g 0 = g 1 :=
  (HomotopyWith.ofTendstoAtBotAtTop (cylinderLoops u hu).continuous h₀ h₁
    (cylinderLoops_apply_zero_eq_apply_one hu hper) (by simp) (by simp)).symm

/-- The free homotopy of loops swept out by a cylinder passes through the loop of `u` at height `s`
at the parameter `1 - sigmoid s`. -/
@[simp]
theorem cylinderLoopHomotopy_apply_symm_sigmoid (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 (γ₀ : C(unitInterval, M))))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 (γ₁ : C(unitInterval, M)))) (s : ℝ)
    (t : unitInterval) :
    cylinderLoopHomotopy hu hper h₀ h₁ (unitInterval.symm (unitInterval.sigmoid s), t) =
      u (s, t) := by
  rw [cylinderLoopHomotopy, HomotopyWith.symm_apply, unitInterval.symm_symm,
    HomotopyWith.ofTendstoAtBotAtTop_apply_sigmoid, cylinderLoops_apply]

/-- **A stationary cylinder sweeps out the constant homotopy.** If every loop of `u` is the loop
`γ`, the free homotopy of loops swept out by `u` from `γ` to itself is constant. -/
theorem cylinderLoopHomotopy_eq_refl {γ : Path a a} (hu : Continuous u)
    (hper : ∀ s, u (s, 0) = u (s, 1))
    (h₀ : Tendsto (cylinderLoops u hu) atBot (𝓝 (γ : C(unitInterval, M))))
    (h₁ : Tendsto (cylinderLoops u hu) atTop (𝓝 (γ : C(unitInterval, M))))
    (hu_eq : ∀ s (t : unitInterval), u (s, t) = γ t) :
    cylinderLoopHomotopy hu hper h₀ h₁ =
      HomotopyWith.refl (P := fun g : C(unitInterval, M) => g 0 = g 1) (γ : C(unitInterval, M))
        (γ.source.trans γ.target.symm) := by
  rw [cylinderLoopHomotopy,
    HomotopyWith.ofTendstoAtBotAtTop_eq_refl _ _ _ _ _ _ fun s => ContinuousMap.ext (hu_eq s)]
  ext x
  simp

end TauCeti
