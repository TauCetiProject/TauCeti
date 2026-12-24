/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Geometry.Symplectic.Standard.Compatible
public import TauCeti.Statistics.Bayes.Leapfrog
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.LinearAlgebra.Charpoly.Nilpotent

/-!
# The derivative of the leapfrog step

One leapfrog step `leapfrogStep g h` is the composition of a half kick `(x, p) ↦ (x, p - (h/2) g
x)`, a drift `(x, p) ↦ (x + h p, p)` and a second half kick. When `g` is differentiable at the two
positions where the step evaluates it, the chain rule writes the derivative of the step as a
composition of three linear shears. Each shear is unipotent, so the derivative has determinant `1`,
whether or not `g` is the gradient of a potential. When moreover the derivatives of `g` at these two
positions are symmetric, each shear preserves the standard symplectic form `ω₀((x₁, p₁), (x₂, p₂)) =
⟪x₁, p₂⟫ - ⟪p₁, x₂⟫` on phase space, and so does the derivative of the step: the leapfrog step is
**symplectic**. This is the case for the gradient of a `C²` potential.

## Main results

* `TauCeti.hasFDerivAt_leapfrogStep`: the derivative of the leapfrog step, as a composition of three
  shears.
* `TauCeti.det_fderiv_leapfrogStep`: the derivative of the leapfrog step has determinant `1`.
* `TauCeti.stdSymplecticForm_fderiv_leapfrogStep`: the leapfrog step is symplectic when the
  derivative of `g` is symmetric.
* `TauCeti.stdSymplecticForm_fderiv_leapfrogStep_gradient`: the leapfrog step for the gradient of a
  `C²` potential is symplectic.

## References

* N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo
  method*, Acta Numerica 27 (2018), Proposition 2.1 and Theorem 4.1.
-/

public section

open ContinuousLinearMap Topology
open scoped Gradient

namespace TauCeti

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → E} {h : ℝ} {z : E × E}

/-- The derivative of the leapfrog step at `z` is the composition of three shears: a half kick with
the derivative `A` of `g` at the initial position, a drift, and a half kick with the derivative `B`
of `g` at the final position. -/
theorem hasFDerivAt_leapfrogStep {A B : E →L[ℝ] E} (hA : HasFDerivAt g A z.1)
    (hB : HasFDerivAt g B (leapfrogStep g h z).1) :
    HasFDerivAt (leapfrogStep g h)
      (((fst ℝ E E).prod (snd ℝ E E - (h / 2) • B.comp (fst ℝ E E))).comp
        (((fst ℝ E E + h • snd ℝ E E).prod (snd ℝ E E)).comp
          ((fst ℝ E E).prod (snd ℝ E E - (h / 2) • A.comp (fst ℝ E E))))) z := by
  have kick {f : E → E} {D : E →L[ℝ] E} {w : E × E} (hf : HasFDerivAt f D w.1) :
      HasFDerivAt (fun w : E × E ↦ (w.1, w.2 - (h / 2) • f w.1))
        ((fst ℝ E E).prod (snd ℝ E E - (h / 2) • D.comp (fst ℝ E E))) w :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.fun_sub ((hf.comp w hasFDerivAt_fst).const_smul _))
  have drift (w : E × E) : HasFDerivAt (fun w : E × E ↦ (w.1 + h • w.2, w.2))
      ((fst ℝ E E + h • snd ℝ E E).prod (snd ℝ E E)) w :=
    (hasFDerivAt_fst.fun_add (hasFDerivAt_snd.const_smul h)).prodMk hasFDerivAt_snd
  rw [leapfrogStep_apply] at hB
  rw [funext (leapfrogStep_apply g h)]
  exact (kick (w := (z.1 + h • (z.2 - (h / 2) • g z.1), z.2 - (h / 2) • g z.1)) hB).comp z
    ((drift (z.1, z.2 - (h / 2) • g z.1)).comp z (kick hA))

/-- The leapfrog step is differentiable at `z` when `g` is differentiable at the initial and the
final position. -/
theorem differentiableAt_leapfrogStep (hg : DifferentiableAt ℝ g z.1)
    (hg' : DifferentiableAt ℝ g (leapfrogStep g h z).1) :
    DifferentiableAt ℝ (leapfrogStep g h) z :=
  (hasFDerivAt_leapfrogStep hg.hasFDerivAt hg'.hasFDerivAt).differentiableAt

/-- The derivative of the leapfrog step at `z`, evaluated at a tangent vector `u`. -/
theorem fderiv_leapfrogStep_apply (hg : DifferentiableAt ℝ g z.1)
    (hg' : DifferentiableAt ℝ g (leapfrogStep g h z).1) (u : E × E) :
    fderiv ℝ (leapfrogStep g h) z u =
      (u.1 + h • (u.2 - (h / 2) • fderiv ℝ g z.1 u.1),
        u.2 - (h / 2) • fderiv ℝ g z.1 u.1 - (h / 2) • fderiv ℝ g (leapfrogStep g h z).1
          (u.1 + h • (u.2 - (h / 2) • fderiv ℝ g z.1 u.1))) := by
  rw [(hasFDerivAt_leapfrogStep hg.hasFDerivAt hg'.hasFDerivAt).fderiv]
  simp

/-- **The leapfrog step has Jacobian determinant `1`** at every point `z` such that `g` is
differentiable at the initial and the final position. The vector field `g` need not be the gradient
of a potential. In infinite dimension the statement holds because the determinant is `1` by
convention. -/
theorem det_fderiv_leapfrogStep (hg : DifferentiableAt ℝ g z.1)
    (hg' : DifferentiableAt ℝ g (leapfrogStep g h z).1) :
    (fderiv ℝ (leapfrogStep g h) z).det = 1 := by
  have kick (D : E →L[ℝ] E) :
      ((fst ℝ E E).prod (snd ℝ E E - (h / 2) • D.comp (fst ℝ E E))).det = 1 :=
    LinearMap.det_eq_one_of_isNilpotent_sub_one ⟨2, by ext <;> simp [pow_two]⟩
  have drift : ((fst ℝ E E + h • snd ℝ E E).prod (snd ℝ E E)).det = 1 :=
    LinearMap.det_eq_one_of_isNilpotent_sub_one ⟨2, by ext <;> simp [pow_two]⟩
  rw [(hasFDerivAt_leapfrogStep hg.hasFDerivAt hg'.hasFDerivAt).fderiv]
  rw [ContinuousLinearMap.det] at drift ⊢
  simp only [ContinuousLinearMap.det] at kick
  rw [toLinearMap_comp, toLinearMap_comp, LinearMap.det_comp, LinearMap.det_comp, kick, kick,
    drift, one_mul, one_mul]

end NormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {h : ℝ} {z : E × E}

/-- **The leapfrog step is symplectic.** If `g` is differentiable with symmetric derivative at the
initial and the final position, the derivative of the leapfrog step preserves the standard
symplectic form of phase space. -/
theorem stdSymplecticForm_fderiv_leapfrogStep {g : E → E} (hg : DifferentiableAt ℝ g z.1)
    (hg' : DifferentiableAt ℝ g (leapfrogStep g h z).1)
    (hs : (fderiv ℝ g z.1 : E →ₗ[ℝ] E).IsSymmetric)
    (hs' : (fderiv ℝ g (leapfrogStep g h z).1 : E →ₗ[ℝ] E).IsSymmetric) (u v : E × E) :
    stdSymplecticForm (fderiv ℝ (leapfrogStep g h) z u) (fderiv ℝ (leapfrogStep g h) z v) =
      stdSymplecticForm u v := by
  have kick {D : E →L[ℝ] E} (hD : (D : E →ₗ[ℝ] E).IsSymmetric) (u v : E × E) :
      stdSymplecticForm (u.1, u.2 - (h / 2) • D u.1) (v.1, v.2 - (h / 2) • D v.1) =
        stdSymplecticForm u v := by
    simpa [sub_eq_add_neg] using
      stdSymplecticForm_shear_snd (hD.smul (c := -(h / 2)) (by simp)) u v
  have drift (u v : E × E) :
      stdSymplecticForm (u.1 + h • u.2, u.2) (v.1 + h • v.2, v.2) = stdSymplecticForm u v := by
    simpa using stdSymplecticForm_shear_fst (LinearMap.IsSymmetric.id.smul (c := h) (by simp)) u v
  rw [fderiv_leapfrogStep_apply hg hg', fderiv_leapfrogStep_apply hg hg']
  exact (kick hs' (_, _) (_, _)).trans ((drift (_, _) (_, _)).trans (kick hs u v))

/-- **The leapfrog step of a potential is symplectic.** If the potential `U` is `C²` at the initial
and the final position, the derivative of the leapfrog step with the gradient of `U` preserves the
standard symplectic form of phase space. -/
theorem stdSymplecticForm_fderiv_leapfrogStep_gradient [CompleteSpace E] {U : E → ℝ}
    (hU : ContDiffAt ℝ 2 U z.1) (hU' : ContDiffAt ℝ 2 U (leapfrogStep (∇ U) h z).1)
    (u v : E × E) :
    stdSymplecticForm (fderiv ℝ (leapfrogStep (∇ U) h) z u)
      (fderiv ℝ (leapfrogStep (∇ U) h) z v) = stdSymplecticForm u v := by
  have hd {x : E} (hx : ContDiffAt ℝ 2 U x) : DifferentiableAt ℝ (∇ U) x :=
    (hx.eventually_differentiableAt_gradient le_rfl).self_of_nhds
  have hs {x : E} (hx : ContDiffAt ℝ 2 U x) : (fderiv ℝ (∇ U) x : E →ₗ[ℝ] E).IsSymmetric :=
    isSymmetric_of_hasFDerivAt_gradient
      ((hx.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt two_ne_zero)
      (hd hx).hasFDerivAt
  exact stdSymplecticForm_fderiv_leapfrogStep (hd hU) (hd hU') (hs hU) (hs hU') u v

end InnerProductSpace

end TauCeti
