/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.ODE.GlobalSolution
public import TauCeti.Analysis.PDE.HamiltonJacobi.Characteristics
public import TauCeti.Statistics.Bayes.Leapfrog.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Optimization.LipschitzSmooth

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
* `TauCeti.norm_apply_fst_le_of_hamiltonian_le`, `TauCeti.abs_hamiltonian_sub_hamiltonian_le`: for a
  potential that is bounded below and has a Lipschitz gradient, the energy bounds the force, and is
  locally Lipschitz.
* `TauCeti.lipschitzWith_fst_of_hamiltonian_le`,
  `TauCeti.lipschitzWith_neg_apply_snd_of_hamiltonian_le`: the energy gives Lipschitz constants, in
  time, of the position and of the second derivative of the momentum along a solution.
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

open scoped InnerProductSpace NNReal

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

section Components

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → E} {γ : ℝ → E × E} {t : ℝ}

/-- Along a solution of Hamilton's equations the derivative of the position is the momentum. -/
theorem _root_.HasDerivAt.fst_of_separableHamiltonianField
    (hγ : HasDerivAt γ (TauCeti.separableHamiltonianField g (γ t)) t) :
    HasDerivAt (fun s ↦ (γ s).1) (γ t).2 t := by
  simpa using hγ.hasFDerivAt.fst.hasDerivAt

/-- Along a solution of Hamilton's equations the derivative of the momentum is the force `-g q`. -/
theorem _root_.HasDerivAt.snd_of_separableHamiltonianField
    (hγ : HasDerivAt γ (TauCeti.separableHamiltonianField g (γ t)) t) :
    HasDerivAt (fun s ↦ (γ s).2) (-g (γ t).1) t := by
  simpa using hγ.hasFDerivAt.snd.hasDerivAt

end Components

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U : E → ℝ} {g : E → E} {K : ℝ≥0}

/-- If `U` has derivative `U'` at `q`, then the Hamiltonian `U q + ‖p‖² / 2` has derivative
`(u, v) ↦ U' u + ⟪p, v⟫` at `(q, p)`. -/
theorem hasFDerivAt_hamiltonian {U' : E →L[ℝ] ℝ} {z : E × E} (hU : HasFDerivAt U U' z.1) :
    HasFDerivAt (hamiltonian U) (U'.coprod (innerSL ℝ z.2)) z := by
  have h := (hU.comp z hasFDerivAt_fst).add
    ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt_norm_sq_div_two z)
  exact (h.congr_of_eventuallyEq (.of_forall (hamiltonian_apply U))).congr_fderiv
    (by ext <;> simp)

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
  is_const_of_hasDerivAt_zero (fun s ↦ hasDerivAt_hamiltonian_comp (hγ s) (hU s)) t 0

section Bounds

variable {L : ℝ≥0} {m V : ℝ}

/-- **The energy bounds the force.** If the gradient `g` of the potential is `L`-Lipschitz and the
potential is at least `m`, then in a state with energy at most `m + V ^ 2 / 2` the gradient has norm
at most `√L * V`. -/
theorem norm_apply_fst_le_of_hamiltonian_le (hU : ∀ q, HasFDerivAt U (innerSL ℝ (g q)) q)
    (hg : LipschitzWith L g) (hm : ∀ x, m ≤ U x) {z : E × E} (hV0 : 0 ≤ V)
    (hV : hamiltonian U z ≤ m + V ^ 2 / 2) : ‖g z.1‖ ≤ √L * V := by
  have h := (LipschitzSmoothWith.of_hasFDerivAt_innerSL hU hg).norm_fderiv_sq_le hm z.1
  rw [(hU z.1).fderiv, innerSL_apply_norm] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt L.coe_nonneg]
  rw [hamiltonian_apply] at hV
  refine h.trans ?_
  rw [mul_right_comm, mul_comm _ (L : ℝ)]
  refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
  linarith [sq_nonneg ‖z.2‖]

/-- **The energy is locally Lipschitz.** If the gradient of the potential `U ≥ m` is `L`-Lipschitz
and the state `z` has energy at most `m + V ^ 2 / 2`, where `0 ≤ V`, then the energy of a state `w`
differs from that of `z` by at most `V * (a + b) + (a ^ 2 + b ^ 2) / 2`, where `a` is `√L` times the
distance of the positions and `b` the distance of the momenta. -/
theorem abs_hamiltonian_sub_hamiltonian_le (hU : ∀ q, HasFDerivAt U (innerSL ℝ (g q)) q)
    (hg : LipschitzWith L g) (hm : ∀ x, m ≤ U x) {z w : E × E} (hV0 : 0 ≤ V)
    (hV : hamiltonian U z ≤ m + V ^ 2 / 2) :
    |hamiltonian U w - hamiltonian U z| ≤ V * (√L * ‖w.1 - z.1‖ + ‖w.2 - z.2‖) +
      ((√L * ‖w.1 - z.1‖) ^ 2 + ‖w.2 - z.2‖ ^ 2) / 2 := by
  have h₁ := (LipschitzSmoothWith.of_hasFDerivAt_innerSL hU hg).fderiv_norm_le z.1 w.1
  rw [(hU z.1).fderiv, innerSL_apply_apply, Real.norm_eq_abs, dist_comm, dist_eq_norm] at h₁
  have h₂ : |⟪g z.1, w.1 - z.1⟫_ℝ| ≤ √L * V * ‖w.1 - z.1‖ :=
    (abs_real_inner_le_norm _ _).trans
      (by gcongr; exact norm_apply_fst_le_of_hamiltonian_le hU hg hm hV0 hV)
  have h₃ : |⟪z.2, w.2 - z.2⟫_ℝ| ≤ V * ‖w.2 - z.2‖ :=
    (abs_real_inner_le_norm _ _).trans
      (by gcongr; exact norm_snd_le_of_hamiltonian_le (hm _) hV0 hV)
  have h₄ : ‖w.2‖ ^ 2 = ‖z.2‖ ^ 2 + 2 * ⟪z.2, w.2 - z.2⟫_ℝ + ‖w.2 - z.2‖ ^ 2 := by
    rw [← norm_add_sq_real, add_sub_cancel]
  have h₅ : (√L * ‖w.1 - z.1‖) ^ 2 = L * ‖w.1 - z.1‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt L.coe_nonneg]
  rw [hamiltonian_apply, hamiltonian_apply, h₄, h₅]
  rw [abs_le] at *
  constructor <;> nlinarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, sq_nonneg ‖w.2 - z.2‖]

/-- Along a solution of energy at most `m + V ^ 2 / 2` the position is `V`-Lipschitz in time.
The map `g` need be the gradient of `U`, and `m` a lower bound of `U`, only along the solution. -/
theorem lipschitzWith_fst_of_hamiltonian_le {γ : ℝ → E × E} {V : ℝ≥0}
    (hU : ∀ t, HasFDerivAt U (innerSL ℝ (g (γ t).1)) (γ t).1) (hm : ∀ t, m ≤ U (γ t).1)
    (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField g (γ t)) t)
    (hV : hamiltonian U (γ 0) ≤ m + (V : ℝ) ^ 2 / 2) : LipschitzWith V fun t ↦ (γ t).1 := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun t ↦ (hγ t).fst_of_separableHamiltonianField.differentiableAt) fun t ↦ ?_
  rw [(hγ t).fst_of_separableHamiltonianField.deriv, ← NNReal.coe_le_coe, coe_nnNorm]
  exact norm_snd_le_of_hamiltonian_le (hm _) V.coe_nonneg
    ((hamiltonian_eq_of_hasDerivAt hγ hU t).trans_le hV)

/-- Let `m ≤ U q` for every `q`. Along a solution of energy at most `m + V ^ 2 / 2` the second
derivative `-(g' q) p` of the momentum is Lipschitz in time, if the gradient `g` of the potential is
`L`-Lipschitz and has an `M`-Lipschitz derivative `g'`. -/
theorem lipschitzWith_neg_apply_snd_of_hamiltonian_le {γ : ℝ → E × E} {g' : E → E →L[ℝ] E}
    {M V : ℝ≥0}
    (hU : ∀ q, HasFDerivAt U (innerSL ℝ (g q)) q)
    (hg : LipschitzWith L g) (hg' : ∀ q, HasFDerivAt g (g' q) q) (hM : LipschitzWith M g')
    (hm : ∀ x, m ≤ U x) (hγ : ∀ t, HasDerivAt γ (separableHamiltonianField g (γ t)) t)
    (hV : hamiltonian U (γ 0) ≤ m + (V : ℝ) ^ 2 / 2) :
    LipschitzWith (M * V * V + L * (NNReal.sqrt L * V)) fun t ↦ -(g' (γ t).1) (γ t).2 := by
  have hp (t : ℝ) := (hγ t).snd_of_separableHamiltonianField
  have hqL := lipschitzWith_fst_of_hamiltonian_le (fun _ ↦ hU _) (fun _ ↦ hm _) hγ hV
  have hE (t : ℝ) : hamiltonian U (γ t) ≤ m + (V : ℝ) ^ 2 / 2 :=
    (hamiltonian_eq_of_hasDerivAt hγ (fun _ ↦ hU _) t).trans_le hV
  have hpL : LipschitzWith (NNReal.sqrt L * V) fun t ↦ (γ t).2 := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hp t).differentiableAt) fun t ↦ ?_
    rw [(hp t).deriv, nnNorm_neg, ← NNReal.coe_le_coe]
    simpa using norm_apply_fst_le_of_hamiltonian_le hU hg hm V.coe_nonneg (hE t)
  refine (LipschitzWith.of_dist_le_mul fun s t ↦ ?_).neg
  have h₁ : ‖g' (γ s).1 - g' (γ t).1‖ ≤ M * V * dist s t := by
    simpa [dist_eq_norm] using (hM.comp hqL).dist_le_mul s t
  have h₂ : ‖(γ s).2 - (γ t).2‖ ≤ √L * V * dist s t := by
    simpa [dist_eq_norm] using hpL.dist_le_mul s t
  have h₃ : ‖g' (γ t).1‖ ≤ L := (hg' _).le_of_lipschitz hg
  have h₄ : ‖(γ s).2‖ ≤ V := norm_snd_le_of_hamiltonian_le (hm _) V.coe_nonneg (hE s)
  calc dist (g' (γ s).1 (γ s).2) (g' (γ t).1 (γ t).2)
      = ‖(g' (γ s).1 - g' (γ t).1) (γ s).2 + g' (γ t).1 ((γ s).2 - (γ t).2)‖ := by
        rw [dist_eq_norm, map_sub]
        simp
    _ ≤ M * V * dist s t * V + L * (√L * V * dist s t) :=
        (norm_add_le _ _).trans <| add_le_add
          ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr))
          ((ContinuousLinearMap.le_opNorm _ _).trans (by gcongr))
    _ = _ := by push_cast; ring

end Bounds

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
theorem hamiltonian_globalSolution (hU : ∀ q, HasGradientAt U (g q) q)
    (hv : LipschitzWith K (separableHamiltonianField g)) (z : E × E) (t : ℝ) :
    hamiltonian U (ODE.globalSolution (separableHamiltonianField g) hv z t) = hamiltonian U z := by
  have hU' (q : E) : HasFDerivAt U (innerSL ℝ (g q)) q :=
    (hU q).hasFDerivAt.congr_fderiv (by ext; simp)
  simpa using hamiltonian_eq_of_hasDerivAt (ODE.hasDerivAt_globalSolution _ hv z) (fun _ ↦ hU' _) t

end Complete

section Reversible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {g : E → E}

/-- **Reversibility of the flow of Hamilton's equations.** Following the flow for time `t` from the
state with flipped momentum gives the flip of the state at time `-t`. -/
theorem globalSolution_separableHamiltonianField_momentumFlip
    (hv : LipschitzWith K (separableHamiltonianField g)) (z : E × E) (t : ℝ) :
    ODE.globalSolution (separableHamiltonianField g) hv (momentumFlip z) t =
      momentumFlip (ODE.globalSolution (separableHamiltonianField g) hv z (-t)) := by
  -- The momentum flip as a continuous linear map; it intertwines the field with its negative.
  let S : E × E →L[ℝ] E × E :=
    (ContinuousLinearMap.fst ℝ E E).prod (-ContinuousLinearMap.snd ℝ E E)
  have hS (y : E × E) : S y = momentumFlip y := by simp [S]
  have h := ODE.map_globalSolution S (w := fun y ↦ -separableHamiltonianField g y) hv hv.neg
    z (-t) (fun _ _ ↦ by rw [hS, hS, separableHamiltonianField_momentumFlip, neg_neg])
  rw [hS, hS, ← ODE.globalSolution_neg, neg_neg] at h
  exact h.symm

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
