/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.BumpFunctions
public import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.Representation

/-!
# Smearings of an orbit and the derived action

Let `π` be a representation of `U(J) = Matrix.unitaryGroupOf J` by bounded operators on a normed
space `X`, let `μ` be a measure on `U(J)` that is finite on compact sets, and let `x : X` have a
continuous orbit map `g ↦ π g x`. The smearing `TauCeti.smear μ (fun y ↦ π y x)` of the orbit of
`x` by a bump function `β` is a function on `U(J)`, and `smear_orbit_apply` shows that it is
`π g` of its value at `1`.

Let `ρ` be a derived action of the Lie algebra on a module `M` along a linear map `ι : M → X`
(`TauCeti.DiscreteSeries.IsDerivedAction`). The vectors `v` with `ι v` equal to the value at `1`
of such a smearing form a submodule `TauCeti.DiscreteSeries.smearPreimage` of `M`. When `J` is a
Hermitian involution (`Jᴴ = J`, `J * J = 1`) and `μ` is left invariant, this submodule is stable
under `ρ`: the smearing by the right derivative of `β` along `Y` is `ι (ρ Y v)` at `1`.

## Main definitions

* `TauCeti.DiscreteSeries.smearPreimage μ π ι hx`: the `v : M` such that `ι v` is the value at
  `1` of a smearing of the orbit of `x` by a bump function.

## Main results

* `TauCeti.DiscreteSeries.smear_orbit_apply`: the smearing of an orbit at `g` is `π g` of the
  smearing at `1`.
* `TauCeti.DiscreteSeries.IsDerivedAction.smear_bumpDeriv_eq`: for `Jᴴ = J`, `J * J = 1` and `μ`
  left invariant, if the smearing by `β` is `ι v` at `1`, then the smearing by the right
  derivative `bumpDeriv hJ hJJ Y β` is `ι (ρ Y v)` at `1`.
* `TauCeti.DiscreteSeries.IsDerivedAction.map_mem_smearPreimage`: under the same hypotheses,
  `smearPreimage` is stable under `ρ`.

## Attribution

Adapted from the private `smear_bumpDeriv_eq_integratedRep_oscRows_swap` and the column step of
the stable space in `src/Lib/DiscreteSeries/Theta/LocalCorrespondence.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0), where
they are stated for an oscillator pair.
-/

public section

noncomputable section

open Matrix MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}
  {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [AddCommGroup M] [Module ℂ M]
  [MeasurableSpace (Matrix.unitaryGroupOf J)] [BorelSpace (Matrix.unitaryGroupOf J)]
  (μ : Measure (Matrix.unitaryGroupOf J)) [IsFiniteMeasureOnCompacts μ]
  {π : Matrix.unitaryGroupOf J →* X →L[ℂ] X}

/-- The smearing of an orbit at `g` is `π g` of the smearing at `1`. -/
theorem smear_orbit_apply {x : X} (hx : Continuous fun g ↦ π g x) (β : bumps J)
    (g : Matrix.unitaryGroupOf J) :
    smear μ (fun y ↦ π y x) hx β g = π g (smear μ (fun y ↦ π y x) hx β 1) := by
  -- `π g` is invertible, so it commutes with the Bochner integral on any normed space
  have h := (ContinuousLinearEquiv.unitsEquiv ℂ X (π.toHomUnits g)).integral_comp_comm
    (μ := μ) fun y ↦ β.val.val y⁻¹ • π y x
  simp only [ContinuousLinearEquiv.unitsEquiv_apply, MonoidHom.coe_toHomUnits, map_smul] at h
  simp only [smear_apply, one_mul, map_mul, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, h]

/-- **Right derivatives of bump functions follow the derived action.** If the smearing of the orbit
of `x` by `β` is `ι v` at `1`, then its smearing by the right derivative `bumpDeriv hJ hJJ Y β`
is `ι (ρ Y v)` at `1`. -/
theorem IsDerivedAction.smear_bumpDeriv_eq (hJ : Jᴴ = J) (hJJ : J * J = 1)
    [μ.IsMulLeftInvariant] {ι : M →ₗ[ℂ] X} {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M}
    (hd : IsDerivedAction π ι ρ) {x : X} (hx : Continuous fun g ↦ π g x) {v : M}
    {β : bumps J} (hβ : smear μ (fun y ↦ π y x) hx β 1 = ι v) (Y : Matrix n n ℂ) :
    smear μ (fun y ↦ π y x) hx (bumpDeriv hJ hJJ Y β) 1 = ι (ρ Y v) := by
  have hZ (Z : unitaryLieAlgebraOf J) :
      smear μ (fun y ↦ π y x) hx (bumpDeriv hJ hJJ (Z : Matrix n n ℂ) β) 1 = ι (ρ Z v) := by
    have h1 := hasDerivAt_smear μ hJ hJJ _ β hx (hasDerivAt_const_mul_expU_smul_const Z 1 0)
    have heq : (fun t : ℝ ↦ smear μ (fun y ↦ π y x) hx β (1 * expU (t • Z))) =
        fun t ↦ π (expU (t • Z)) (ι v) := by
      funext t
      rw [one_mul, smear_orbit_apply, hβ]
    rw [heq] at h1
    simpa using h1.unique (isDerivedAction_iff.1 hd Z v)
  rw [eq_unitaryLiePart_add_I_smul hJ hJJ Y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, hZ]

variable (π) in
/-- The vectors `v` with `ι v` the value at `1` of a smearing of the orbit of `x` by a bump
function. -/
def smearPreimage (ι : M →ₗ[ℂ] X) {x : X} (hx : Continuous fun g ↦ π g x) : Submodule ℂ M :=
  Submodule.comap ι (LinearMap.range
    ((LinearMap.proj (R := ℂ) (φ := fun _ : Matrix.unitaryGroupOf J ↦ X) 1) ∘ₗ
      smear μ (fun y ↦ π y x) hx))

@[simp]
theorem mem_smearPreimage {ι : M →ₗ[ℂ] X} {x : X} (hx : Continuous fun g ↦ π g x) {v : M} :
    v ∈ smearPreimage μ π ι hx ↔ ∃ β : bumps J, smear μ (fun y ↦ π y x) hx β 1 = ι v := by
  simp [smearPreimage]

/-- The kernel of `ι` lies in `smearPreimage`: its vectors are smearings by the zero bump
function. -/
theorem ker_le_smearPreimage (ι : M →ₗ[ℂ] X) {x : X} (hx : Continuous fun g ↦ π g x) :
    LinearMap.ker ι ≤ smearPreimage μ π ι hx :=
  fun _ hv ↦ (mem_smearPreimage μ hx).2 ⟨0, by simp [LinearMap.mem_ker.1 hv]⟩

/-- For `Jᴴ = J`, `J * J = 1` and `μ` left invariant, `smearPreimage` is stable under the derived
action. -/
theorem IsDerivedAction.map_mem_smearPreimage (hJ : Jᴴ = J) (hJJ : J * J = 1)
    [μ.IsMulLeftInvariant] {ι : M →ₗ[ℂ] X} {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M}
    (hd : IsDerivedAction π ι ρ) {x : X} (hx : Continuous fun g ↦ π g x) {v : M}
    (Y : Matrix n n ℂ) (hv : v ∈ smearPreimage μ π ι hx) : ρ Y v ∈ smearPreimage μ π ι hx := by
  obtain ⟨β, hβ⟩ := (mem_smearPreimage μ hx).1 hv
  exact (mem_smearPreimage μ hx).2 ⟨_, hd.smear_bumpDeriv_eq μ hJ hJJ hx hβ Y⟩

end TauCeti.DiscreteSeries
