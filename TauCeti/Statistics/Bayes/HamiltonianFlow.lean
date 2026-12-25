/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.ODE.GlobalSolution
public import TauCeti.Analysis.PDE.HamiltonJacobi.Characteristics
public import TauCeti.Statistics.Bayes.Leapfrog
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Hamilton's equations for a separable Hamiltonian

On the phase space `E × E` of positions and momenta, Hamilton's equations for the Hamiltonian
`H (q, p) = U q + ‖p‖² / 2` are `q' = p`, `p' = -∇U q`. This file studies the vector field
`(q, p) ↦ (p, -g q)` for any `g : E → E`, and its flow, which the leapfrog method discretizes.

If `g` is the gradient of `U`, this is the Hamiltonian vector field `TauCeti.hamiltonianField` of
`H`. If `g` is the gradient of `U` along a solution, then the Hamiltonian is constant along the
solution; the space `E` need not be complete. If the field is Lipschitz, its flow is
`Φ t z = ODE.globalSolution (separableHamiltonianField g) hv z t`. It is reversible for every such
`g`: with the momentum flip `S (q, p) = (q, -p)`, `Φ t (S z) = S (Φ (-t) z)`, and so `S ∘ Φ t` is an
involution.

The Lipschitz constants are for the maximum norm of `E × E`: the field is `max 1 K`-Lipschitz if `g`
is `K`-Lipschitz, and conversely every Lipschitz constant of the field is one of `g`.

## Main definitions

* `TauCeti.separableHamiltonianField g`: the vector field `(q, p) ↦ (p, -g q)` on phase space.

## Main results

* `TauCeti.hamiltonianField_hamiltonian`: the field is the Hamiltonian vector field of
  `U q + ‖p‖² / 2` where `g` is the gradient of `U`.
* `LipschitzWith.separableHamiltonianField`, `LipschitzWith.of_separableHamiltonianField`: the
  Lipschitz constants of the field and of `g`.
* `TauCeti.hasFDerivAt_hamiltonian`: the derivative of the Hamiltonian.
* `TauCeti.hamiltonian_eq_of_hasDerivAt`: conservation of the Hamiltonian along solutions, and
  `TauCeti.hamiltonian_globalSolution` for the flow.
* `TauCeti.globalSolution_separableHamiltonianField_momentumFlip`: reversibility of the flow, and
  `TauCeti.involutive_momentumFlip_comp_globalSolution`: the flow for time `t` followed by the
  momentum flip is an involution.

## References

* N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo
  method*, Acta Numerica 27 (2018), Theorems 2.2 and 2.4 and Proposition 2.6.
* R. M. Neal, *MCMC using Hamiltonian dynamics*, in *Handbook of Markov Chain Monte Carlo*,
  Chapman & Hall/CRC (2011), §2.2.
-/

public section

noncomputable section

open scoped NNReal

namespace TauCeti

variable {E : Type*}

/-- The **vector field of Hamilton's equations** `(q, p) ↦ (p, -g q)` on phase space, for the
Hamiltonian `U q + ‖p‖² / 2` of a potential `U` with gradient `g`. -/
def separableHamiltonianField [Neg E] (g : E → E) (z : E × E) : E × E := (z.2, -g z.1)

@[simp]
theorem separableHamiltonianField_apply [Neg E] (g : E → E) (z : E × E) :
    separableHamiltonianField g z = (z.2, -g z.1) := (rfl)

/-- The momentum flip conjugates the field to its negative: this is the reversibility of Hamilton's
equations. -/
theorem separableHamiltonianField_momentumFlip [SubtractionMonoid E] (g : E → E) (z : E × E) :
    separableHamiltonianField g (momentumFlip z) =
      -momentumFlip (separableHamiltonianField g z) := by
  simp

section Lipschitz

variable [SeminormedAddCommGroup E] {g : E → E} {K : ℝ≥0}

/-- If `g` is `K`-Lipschitz, then the field `(q, p) ↦ (p, -g q)` is `max 1 K`-Lipschitz. -/
theorem _root_.LipschitzWith.separableHamiltonianField (hg : LipschitzWith K g) :
    LipschitzWith (max 1 K) (TauCeti.separableHamiltonianField g) := by
  have h : TauCeti.separableHamiltonianField g = fun z ↦ (z.2, -g z.1) :=
    funext (TauCeti.separableHamiltonianField_apply g)
  rw [h]
  simpa [Function.comp_def] using
    LipschitzWith.prod_snd.prodMk (hg.neg.comp LipschitzWith.prod_fst)

/-- Every Lipschitz constant of the field `(q, p) ↦ (p, -g q)` is a Lipschitz constant of `g`. -/
theorem _root_.LipschitzWith.of_separableHamiltonianField
    (h : LipschitzWith K (TauCeti.separableHamiltonianField g)) : LipschitzWith K g := fun x y ↦ by
  simpa [Prod.edist_eq, edist_neg_neg] using h (x, 0) (y, 0)

end Lipschitz

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : E → ℝ} {g : E → E} {K : ℝ≥0}

/-- If `U` has derivative `U'` at `q`, then the Hamiltonian `U q + ‖p‖² / 2` has derivative
`(u, v) ↦ U' u + ⟪p, v⟫` at `(q, p)`. -/
theorem hasFDerivAt_hamiltonian {U' : E →L[ℝ] ℝ} {z : E × E} (hU : HasFDerivAt U U' z.1) :
    HasFDerivAt (hamiltonian U) (U'.coprod (innerSL ℝ z.2)) z := by
  have h := (hU.comp z hasFDerivAt_fst).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).norm_sq.const_mul (2⁻¹ : ℝ))
  refine (h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · simp [hamiltonian_apply, div_eq_inv_mul]
  · ext <;> simp

/-- Along a curve that solves Hamilton's equations at time `t`, the Hamiltonian has derivative `0`
at `t`, if `g` is the gradient of `U` at the position reached. -/
theorem hasDerivAt_hamiltonian_comp {γ : ℝ → E × E} {t : ℝ}
    (hγ : HasDerivAt γ (separableHamiltonianField g (γ t)) t)
    (hU : HasFDerivAt U (innerSL ℝ (g (γ t).1)) (γ t).1) :
    HasDerivAt (fun s ↦ hamiltonian U (γ s)) 0 t :=
  ((hasFDerivAt_hamiltonian hU).comp_hasDerivAt t hγ).congr_deriv (by simp [real_inner_comm])

/-- **Conservation of energy.** The Hamiltonian is constant along every solution of Hamilton's
equations, if `g` is the gradient of `U` along the solution. The space need not be complete. -/
theorem hamiltonian_eq_of_hasDerivAt {γ : ℝ → E × E}
    (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField g (γ t)) t)
    (hU : ∀ t, HasFDerivAt U (innerSL ℝ (g (γ t).1)) (γ t).1) (t : ℝ) :
    hamiltonian U (γ t) = hamiltonian U (γ 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_hamiltonian_comp (hγ s) (hU s)).differentiableAt)
    (fun s ↦ (hasDerivAt_hamiltonian_comp (hγ s) (hU s)).deriv) t 0

section Complete

variable [CompleteSpace E]

/-- Where `g` is the gradient of `U`, the field `(q, p) ↦ (p, -g q)` is the Hamiltonian vector field
of `U q + ‖p‖² / 2`. -/
theorem hamiltonianField_hamiltonian {z : E × E} (hU : HasGradientAt U (g z.1) z.1) (t : ℝ) :
    hamiltonianField (fun _ ↦ hamiltonian U) t z = separableHamiltonianField g z := by
  have h := (hasFDerivAt_hamiltonian hU.hasFDerivAt).fderiv
  rw [hamiltonianField_def, h]
  refine Prod.ext (ext_inner_right ℝ fun w ↦ ?_) (ext_inner_right ℝ fun w ↦ ?_) <;> simp

/-- The flow of Hamilton's equations conserves the Hamiltonian of a potential with gradient `g`. -/
theorem hamiltonian_globalSolution (hU : ∀ q, HasFDerivAt U (innerSL ℝ (g q)) q)
    (hv : LipschitzWith K (separableHamiltonianField g)) (z : E × E) (t : ℝ) :
    hamiltonian U (ODE.globalSolution (separableHamiltonianField g) hv z t) = hamiltonian U z := by
  simpa using hamiltonian_eq_of_hasDerivAt (ODE.hasDerivAt_globalSolution _ hv z) (fun _ ↦ hU _) t

end Complete

section Reversible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : E → E}

/-- **Reversibility of the flow of Hamilton's equations.** Following the flow for time `t` from the
state with flipped momentum gives the flip of the state at time `-t`. -/
theorem globalSolution_separableHamiltonianField_momentumFlip
    (hv : LipschitzWith K (separableHamiltonianField g)) (z : E × E) (t : ℝ) :
    ODE.globalSolution (separableHamiltonianField g) hv (momentumFlip z) t =
      momentumFlip (ODE.globalSolution (separableHamiltonianField g) hv z (-t)) := by
  have hγ (s : ℝ) : HasDerivAt
      (fun s ↦ momentumFlip (ODE.globalSolution (separableHamiltonianField g) hv z (-s)))
      (separableHamiltonianField g
        (momentumFlip (ODE.globalSolution (separableHamiltonianField g) hv z (-s))))
      s := by
    have h := (ODE.hasDerivAt_globalSolution _ hv z (-s)).scomp s (hasDerivAt_neg s)
    simpa [Function.comp_def] using
      HasDerivAt.prodMk (hasFDerivAt_fst.comp_hasDerivAt s h)
        (hasFDerivAt_snd.comp_hasDerivAt s h).neg
  simpa using (congrFun (ODE.eq_globalSolution _ hv hγ) t).symm

/-- The flow of Hamilton's equations for time `t`, followed by the momentum flip, is an
involution. -/
theorem involutive_momentumFlip_comp_globalSolution
    (hv : LipschitzWith K (separableHamiltonianField g)) (t : ℝ) : Function.Involutive
      fun z ↦ momentumFlip (ODE.globalSolution (separableHamiltonianField g) hv z t) := fun z ↦ by
  beta_reduce
  rw [globalSolution_separableHamiltonianField_momentumFlip, momentumFlip_momentumFlip,
    ← ODE.globalSolution_add, add_neg_cancel, ODE.globalSolution_zero]

end Reversible

end TauCeti
