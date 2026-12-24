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

Let `π` be a strongly continuous representation of `U(J) = Matrix.unitaryGroupOf J` on a Banach
space `X`, and let `ρ` be a derived action of the Lie algebra on a module `M` along a linear map
`ι : M → X` (`TauCeti.DiscreteSeries.IsDerivedAction`). For `x : X`, the smearing
`TauCeti.DiscreteSeries.smear μ (fun y ↦ π y x)` of the orbit of `x` by a bump function `β`
is a function on `U(J)`. This file shows that the vectors `v` with `ι v` equal to such a smearing
at `1` form a submodule of `M` that is stable under `ρ`: the right derivative of `β` along `Y`
smears the orbit to `ι (ρ Y v)`.

## Main definitions

* `TauCeti.DiscreteSeries.smearPreimage μ π hπ ι x`: the `v : M` such that `ι v` is the value at
  `1` of a smearing of the orbit of `x` by a bump function.

## Main results

* `TauCeti.DiscreteSeries.smear_orbit_apply`: the smearing of an orbit at `g` is `π g` of the
  smearing at `1`.
* `TauCeti.DiscreteSeries.smear_bumpDeriv_eq`: if the smearing by `β` at `1` is `ι v`, the
  smearing by the right derivative `bumpDeriv hJ hJJ Y β` at `1` is `ι (ρ Y v)`.
* `TauCeti.DiscreteSeries.map_mem_smearPreimage`: `smearPreimage` is stable under `ρ`.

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
  {X M : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] [AddCommGroup M]
  [Module ℂ M] [MeasurableSpace (Matrix.unitaryGroupOf J)] [BorelSpace (Matrix.unitaryGroupOf J)]
  (μ : Measure (Matrix.unitaryGroupOf J)) [IsFiniteMeasureOnCompacts μ]
  {π : Matrix.unitaryGroupOf J →* X →L[ℂ] X}

/-- The smearing of an orbit at `g` is `π g` of the smearing at `1`. -/
theorem smear_orbit_apply (hπ : ∀ x, Continuous fun g ↦ π g x) (x : X) (β : bumps J)
    (g : Matrix.unitaryGroupOf J) :
    smear μ (fun y ↦ π y x) (hπ x) β g = π g (smear μ (fun y ↦ π y x) (hπ x) β 1) := by
  simp only [smear_apply, one_mul, map_mul]
  rw [← (π g).integral_comp_comm (integrable_bump_inv_smul μ _ β (hπ x))]
  congr 1
  funext y
  rw [map_smul]
  rfl

/-- **Right derivatives of bump functions follow the derived action.** If the smearing of the orbit
of `x` by `β` is `ι v` at `1`, then its smearing by the right derivative `Y β` is `ι (ρ Y v)`. -/
theorem smear_bumpDeriv_eq (hJ : Jᴴ = J) (hJJ : J * J = 1) [μ.IsMulLeftInvariant]
    (hπ : ∀ x, Continuous fun g ↦ π g x) {ι : M →ₗ[ℂ] X}
    {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M} (hd : IsDerivedAction π ι ρ) (x : X) {v : M}
    {β : bumps J} (hβ : smear μ (fun y ↦ π y x) (hπ x) β 1 = ι v) (Y : Matrix n n ℂ) :
    smear μ (fun y ↦ π y x) (hπ x) (bumpDeriv hJ hJJ Y β) 1 = ι (ρ Y v) := by
  have hZ (Z : unitaryLieAlgebraOf J) :
      smear μ (fun y ↦ π y x) (hπ x) (bumpDeriv hJ hJJ (Z : Matrix n n ℂ) β) 1 =
        ι (ρ Z v) := by
    have h1 := hasDerivAt_smear μ hJ hJJ _ β (hπ x) (hasDerivAt_const_mul_expU_smul_const Z 1 0)
    have heq : (fun t : ℝ ↦ smear μ (fun y ↦ π y x) (hπ x) β (1 * expU (t • Z))) =
        fun t ↦ π (expU (t • Z)) (ι v) := by
      funext t
      rw [one_mul, smear_orbit_apply, hβ]
    rw [heq] at h1
    simpa using h1.unique (isDerivedAction_iff.1 hd Z v)
  rw [eq_unitaryLiePart_add_I_smul hJ hJJ Y]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, hZ]

variable (π) in
/-- The vectors `v` with `ι v` a smearing at `1` of the orbit of `x` by a bump function. -/
def smearPreimage (hπ : ∀ x, Continuous fun g ↦ π g x) (ι : M →ₗ[ℂ] X) (x : X) :
    Submodule ℂ M :=
  Submodule.comap ι (LinearMap.range
    ((LinearMap.proj (R := ℂ) (φ := fun _ : Matrix.unitaryGroupOf J ↦ X) 1) ∘ₗ
      smear μ (fun y ↦ π y x) (hπ x)))

omit [CompleteSpace X] in
theorem mem_smearPreimage (hπ : ∀ x, Continuous fun g ↦ π g x) {ι : M →ₗ[ℂ] X} {x : X}
    {v : M} : v ∈ smearPreimage μ π hπ ι x ↔
      ∃ β : bumps J, smear μ (fun y ↦ π y x) (hπ x) β 1 = ι v := by
  simp [smearPreimage]

omit [CompleteSpace X] in
/-- The vectors that `ι` sends to `0` are smearings, by the zero bump function. -/
theorem mem_smearPreimage_of_eq_zero (hπ : ∀ x, Continuous fun g ↦ π g x) {ι : M →ₗ[ℂ] X}
    {x : X} {v : M} (hv : ι v = 0) : v ∈ smearPreimage μ π hπ ι x :=
  (mem_smearPreimage μ hπ).2 ⟨0, by simp [hv]⟩

/-- The smearings are stable under the derived action. -/
theorem map_mem_smearPreimage (hJ : Jᴴ = J) (hJJ : J * J = 1) [μ.IsMulLeftInvariant]
    (hπ : ∀ x, Continuous fun g ↦ π g x) {ι : M →ₗ[ℂ] X}
    {ρ : Matrix n n ℂ →ₗ⁅ℂ⁆ Module.End ℂ M} (hd : IsDerivedAction π ι ρ) {x : X} {v : M}
    (Y : Matrix n n ℂ) (hv : v ∈ smearPreimage μ π hπ ι x) : ρ Y v ∈ smearPreimage μ π hπ ι x := by
  obtain ⟨β, hβ⟩ := (mem_smearPreimage μ hπ).1 hv
  exact (mem_smearPreimage μ hπ).2 ⟨_, smear_bumpDeriv_eq μ hJ hJJ hπ hd x hβ Y⟩

end TauCeti.DiscreteSeries
