/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The leapfrog step of Hamiltonian Monte Carlo

On the phase space `E × E` of positions and momenta of a real vector space `E`, one
**leapfrog step** with identity mass matrix, gradient `g` of the potential (the negative of
the force) and step size `h` is the composition of a half kick `p ↦ p - (h/2) g(x)`, a drift
`x ↦ x + h p` and a second half kick. The **momentum flip** is `(x, p) ↦ (x, -p)`. For a
potential `U` on a normed group, the separable **Hamiltonian** `U x + ‖p‖² / 2` is unchanged by
the flip.

The step is reversible: the flip, the step, the flip and the step compose to the identity, so
`momentumFlip ∘ leapfrogStep g h` is an involution and the step is injective. Each kick and the
drift are shears, so the step preserves every product `μ.prod μ` of a right-invariant measure
with itself, in particular Lebesgue measure on `ℝᵈ × ℝᵈ`, for measurable `g`.

Conjugating the step by the flip reverses the sign of the step size, so the step with step size
`-h` is the inverse of the step with step size `h`. The same holds for `n` steps, and
`momentumFlip ∘ (leapfrogStep g h)^[n]` is a measurable involution of phase space preserving
`μ.prod μ` when `μ` is also invariant under negation. This is the deterministic proposal of
Hamiltonian Monte Carlo, whose reversibility rests on exactly these two properties. For
continuous `g` the step is a homeomorphism.

## Main definitions

* `TauCeti.leapfrogStep g h`: one leapfrog step.
* `TauCeti.momentumFlip`: the momentum flip `(x, p) ↦ (x, -p)`.
* `TauCeti.hamiltonian U`: the separable Hamiltonian `U x + ‖p‖² / 2`.
* `TauCeti.leapfrogStepHomeomorph`: for continuous `g`, the step as a homeomorphism.

## Main results

* `TauCeti.hamiltonian_momentumFlip`: the momentum flip preserves the Hamiltonian.
* `TauCeti.leapfrogStep_zero`: the step with step size `0` is the identity.
* `TauCeti.leapfrogStep_momentumFlip_leapfrogStep`: stepping from the flipped end point returns
  to the flipped starting point.
* `TauCeti.involutive_momentumFlip_comp_leapfrogStep`, `TauCeti.leapfrogStep_injective`.
* `TauCeti.measurePreserving_leapfrogStep`: the step preserves `μ.prod μ`.
* `TauCeti.momentumFlip_leapfrogStep`: the flip conjugates the step with step size `h` to the
  step with step size `-h`; `TauCeti.leapfrogStep_neg_leapfrogStep` and
  `TauCeti.leapfrogStep_leapfrogStep_neg` show that these are mutually inverse, and
  `TauCeti.leapfrogStep_bijective` follows.
* `TauCeti.momentumFlip_iterate_leapfrogStep`,
  `TauCeti.iterate_leapfrogStep_neg_iterate_leapfrogStep`,
  `TauCeti.iterate_leapfrogStep_iterate_leapfrogStep_neg`: the same for `n` steps.
* `TauCeti.involutive_momentumFlip_comp_iterate_leapfrogStep`: `n` steps followed by the flip
  form an involution.
* `TauCeti.measurePreserving_momentumFlip_comp_iterate_leapfrogStep`: this involution preserves
  `μ.prod μ`.
* `LipschitzWith.norm_fst_leapfrogStep_sub_le`, `LipschitzWith.norm_snd_leapfrogStep_sub_le`: one
  step for a Lipschitz `g` increases the distances of the positions and of the momenta in a
  controlled way.

The definitions and proofs are adapted from the lean-CKSD project
(<https://github.com/bjbraams/lean-CKSD>), files `CKSD/Bayes/Basic.lean` and
`CKSD/Bayes/Langevin/Hamiltonian/Leapfrog.lean`, and generalized from `ℝᵈ` to a real vector
space with a right-invariant measure.

## References

* B. Leimkuhler and S. Reich, *Simulating Hamiltonian Dynamics*, Cambridge University Press
  (2004), §2.5 and §4.3.1.
* R. M. Neal, *MCMC using Hamiltonian dynamics*, in *Handbook of Markov Chain Monte Carlo*,
  Chapman & Hall/CRC (2011), §2.3.
* N. Bou-Rabee and J. M. Sanz-Serna, *Geometric integrators and the Hamiltonian Monte Carlo
  method*, Acta Numerica 27 (2018), Theorems 4.1 and 4.2.
-/

public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace TauCeti

variable {E : Type*}

/-- The **momentum flip** `(x, p) ↦ (x, -p)` on phase space. -/
def momentumFlip [Neg E] (z : E × E) : E × E := (z.1, -z.2)

@[simp]
theorem momentumFlip_apply [Neg E] (z : E × E) : momentumFlip z = (z.1, -z.2) := (rfl)

/-- Flipping the momentum twice gives back the state. -/
theorem momentumFlip_momentumFlip [InvolutiveNeg E] (z : E × E) :
    momentumFlip (momentumFlip z) = z := by
  simp

/-- The momentum flip is an involution. -/
theorem involutive_momentumFlip [InvolutiveNeg E] : Function.Involutive (momentumFlip (E := E)) :=
  momentumFlip_momentumFlip

/-- The momentum flip preserves `μ.prod μ` for a negation-invariant measure `μ`; in particular
it preserves Lebesgue measure on `ℝᵈ × ℝᵈ`. -/
theorem measurePreserving_momentumFlip [Neg E] [MeasurableSpace E] [MeasurableNeg E]
    {μ : Measure E} [SFinite μ] [μ.IsNegInvariant] :
    MeasurePreserving (momentumFlip (E := E)) (μ.prod μ) (μ.prod μ) := by
  have hS : (momentumFlip : E × E → E × E) = Prod.map id Neg.neg := by
    ext z <;> simp
  rw [hS]
  exact (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg μ)

section Hamiltonian

variable [SeminormedAddCommGroup E]

/-- The separable **Hamiltonian** `H (q, p) = U q + ‖p‖² / 2` on phase space, the potential
energy of the position plus the kinetic energy of the momentum. -/
def hamiltonian (U : E → ℝ) (z : E × E) : ℝ := U z.1 + ‖z.2‖ ^ 2 / 2

theorem hamiltonian_apply (U : E → ℝ) (z : E × E) :
    hamiltonian U z = U z.1 + ‖z.2‖ ^ 2 / 2 := (rfl)

/-- Negating the momentum does not change the Hamiltonian. -/
@[simp]
theorem hamiltonian_neg_snd (U : E → ℝ) (q p : E) :
    hamiltonian U (q, -p) = hamiltonian U (q, p) := by
  simp [hamiltonian_apply]

/-- Flipping the momentum does not change the Hamiltonian. -/
theorem hamiltonian_momentumFlip (U : E → ℝ) (z : E × E) :
    hamiltonian U (momentumFlip z) = hamiltonian U z := by
  simp [hamiltonian_apply]

/-- **The energy bounds the momentum.** If the potential is at least `m`, then a state with energy
at most `m + V ^ 2 / 2` has a momentum of norm at most `V`. -/
theorem norm_snd_le_of_hamiltonian_le {U : E → ℝ} {z : E × E} {m V : ℝ}
    (hm : m ≤ U z.1) (hV0 : 0 ≤ V) (hV : hamiltonian U z ≤ m + V ^ 2 / 2) : ‖z.2‖ ≤ V := by
  rw [hamiltonian_apply] at hV
  exact le_of_sq_le_sq (by linarith) hV0

/-- The Hamiltonian of a measurable potential is measurable. -/
theorem measurable_hamiltonian [MeasurableSpace E] [OpensMeasurableSpace E] {U : E → ℝ}
    (hU : Measurable U) : Measurable (hamiltonian U) := by
  rw [funext (hamiltonian_apply U)]
  fun_prop

end Hamiltonian

variable [AddCommGroup E] [Module ℝ E]

/-- One **leapfrog step** with identity mass matrix, gradient `g` of the potential (the
negative of the force) and step size `h`:
`p' = p - (h/2) g(x)`, `x' = x + h p'`, `p'' = p' - (h/2) g(x')`. -/
def leapfrogStep (g : E → E) (h : ℝ) (z : E × E) : E × E :=
  (z.1 + h • (z.2 - (h / 2) • g z.1),
    z.2 - (h / 2) • g z.1 - (h / 2) • g (z.1 + h • (z.2 - (h / 2) • g z.1)))

theorem leapfrogStep_apply (g : E → E) (h : ℝ) (z : E × E) :
    leapfrogStep g h z = (z.1 + h • (z.2 - (h / 2) • g z.1),
      z.2 - (h / 2) • g z.1 - (h / 2) • g (z.1 + h • (z.2 - (h / 2) • g z.1))) := (rfl)

/-- A leapfrog step with step size `0` is the identity. -/
@[simp]
theorem leapfrogStep_zero (g : E → E) : leapfrogStep g 0 = id := by
  ext z <;> simp [leapfrogStep_apply]

/-- **Reversibility** of the leapfrog step: stepping from the flipped end point returns to the
flipped starting point. -/
theorem leapfrogStep_momentumFlip_leapfrogStep (g : E → E) (h : ℝ) (z : E × E) :
    leapfrogStep g h (momentumFlip (leapfrogStep g h z)) = momentumFlip z := by
  have hx : z.1 + h • (z.2 - (h / 2) • g z.1) + h • (-(z.2 - (h / 2) • g z.1 -
      (h / 2) • g (z.1 + h • (z.2 - (h / 2) • g z.1))) -
      (h / 2) • g (z.1 + h • (z.2 - (h / 2) • g z.1))) = z.1 := by
    rw [neg_sub, sub_sub_cancel_left, smul_neg, add_neg_cancel_right]
  simp only [leapfrogStep_apply, momentumFlip_apply, hx, Prod.mk.injEq, true_and]
  abel

/-- The flip, the step, the flip and the step compose to the identity. -/
theorem involutive_momentumFlip_comp_leapfrogStep (g : E → E) (h : ℝ) :
    Function.Involutive (momentumFlip ∘ leapfrogStep g h) := fun z ↦ by
  simp only [Function.comp_apply, leapfrogStep_momentumFlip_leapfrogStep,
    momentumFlip_momentumFlip]

/-- The leapfrog step is injective. -/
theorem leapfrogStep_injective (g : E → E) (h : ℝ) : Function.Injective (leapfrogStep g h) :=
  (involutive_momentumFlip_comp_leapfrogStep g h).injective.of_comp

/-- Flipping the momentum after a leapfrog step with step size `h` is the same as a leapfrog
step with step size `-h` from the flipped state. -/
theorem momentumFlip_leapfrogStep (g : E → E) (h : ℝ) (z : E × E) :
    momentumFlip (leapfrogStep g h z) = leapfrogStep g (-h) (momentumFlip z) := by
  have hx : z.1 + -h • (-z.2 - (-h / 2) • g z.1) = z.1 + h • (z.2 - (h / 2) • g z.1) := by
    module
  simp only [leapfrogStep_apply, momentumFlip_apply, hx, Prod.mk.injEq, true_and]
  module

/-- A leapfrog step with step size `-h` undoes a leapfrog step with step size `h`. -/
@[simp]
theorem leapfrogStep_neg_leapfrogStep (g : E → E) (h : ℝ) (z : E × E) :
    leapfrogStep g (-h) (leapfrogStep g h z) = z := by
  rw [← momentumFlip_momentumFlip (leapfrogStep g h z), ← momentumFlip_leapfrogStep,
    leapfrogStep_momentumFlip_leapfrogStep, momentumFlip_momentumFlip]

/-- A leapfrog step with step size `h` undoes a leapfrog step with step size `-h`. -/
@[simp]
theorem leapfrogStep_leapfrogStep_neg (g : E → E) (h : ℝ) (z : E × E) :
    leapfrogStep g h (leapfrogStep g (-h) z) = z := by
  simpa only [neg_neg] using leapfrogStep_neg_leapfrogStep g (-h) z

/-- The leapfrog step is a bijection of phase space, with inverse the leapfrog step with the
opposite step size. -/
theorem leapfrogStep_bijective (g : E → E) (h : ℝ) : Function.Bijective (leapfrogStep g h) :=
  Function.bijective_iff_has_inverse.2
    ⟨_, leapfrogStep_neg_leapfrogStep g h, leapfrogStep_leapfrogStep_neg g h⟩

/-- Flipping the momentum after `n` leapfrog steps with step size `h` is the same as `n` leapfrog
steps with step size `-h` from the flipped state. -/
theorem momentumFlip_iterate_leapfrogStep (g : E → E) (h : ℝ) (n : ℕ) (z : E × E) :
    momentumFlip ((leapfrogStep g h)^[n] z) = (leapfrogStep g (-h))^[n] (momentumFlip z) :=
  Function.Semiconj.iterate_right (momentumFlip_leapfrogStep g h) n z

/-- `n` leapfrog steps with step size `-h` undo `n` leapfrog steps with step size `h`. -/
@[simp]
theorem iterate_leapfrogStep_neg_iterate_leapfrogStep (g : E → E) (h : ℝ) (n : ℕ) (z : E × E) :
    (leapfrogStep g (-h))^[n] ((leapfrogStep g h)^[n] z) = z :=
  (Function.LeftInverse.iterate (leapfrogStep_neg_leapfrogStep g h) n) z

/-- `n` leapfrog steps with step size `h` undo `n` leapfrog steps with step size `-h`. -/
@[simp]
theorem iterate_leapfrogStep_iterate_leapfrogStep_neg (g : E → E) (h : ℝ) (n : ℕ) (z : E × E) :
    (leapfrogStep g h)^[n] ((leapfrogStep g (-h))^[n] z) = z :=
  (Function.RightInverse.iterate (leapfrogStep_leapfrogStep_neg g h) n) z

/-- **Reversibility** of `n` leapfrog steps: `n` steps followed by the momentum flip form an
involution of phase space. Equivalently, the inverse of `n` leapfrog steps is the momentum flip,
`n` leapfrog steps with the same step size and the momentum flip again. -/
theorem involutive_momentumFlip_comp_iterate_leapfrogStep (g : E → E) (h : ℝ) (n : ℕ) :
    Function.Involutive (momentumFlip ∘ (leapfrogStep g h)^[n]) := fun z ↦ by
  simp only [Function.comp_apply, momentumFlip_iterate_leapfrogStep, momentumFlip_momentumFlip,
    iterate_leapfrogStep_iterate_leapfrogStep_neg]

/-- The **leapfrog step preserves** `μ.prod μ` for a right-invariant measure `μ` and a
measurable gradient `g` of the potential; in particular it preserves Lebesgue measure on
`ℝᵈ × ℝᵈ`. -/
theorem measurePreserving_leapfrogStep [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableConstSMul ℝ E] {μ : Measure E} [SFinite μ] [μ.IsAddRightInvariant]
    {g : E → E} (hg : Measurable g) (h : ℝ) :
    MeasurePreserving (leapfrogStep g h) (μ.prod μ) (μ.prod μ) := by
  -- A kick `(x, p) ↦ (x, p + f x)` is a translation in each fibre.
  have kick {f : E → E} (hf : Measurable f) :
      MeasurePreserving (fun z : E × E ↦ (z.1, z.2 + f z.1)) (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product (g := fun x p ↦ p + f x)
      (measurable_snd.add (hf.comp measurable_fst))
      (ae_of_all _ fun x ↦ (measurePreserving_add_right μ (f x)).map_eq)
  have hK := kick (hg.const_smul (-(h / 2)))
  have hD : MeasurePreserving (fun z : E × E ↦ (z.1 + h • z.2, z.2)) (μ.prod μ) (μ.prod μ) :=
    (Measure.measurePreserving_swap.comp
      (kick (measurable_id.const_smul h))).comp
      Measure.measurePreserving_swap
  convert hK.comp (hD.comp hK) using 1
  ext z <;> simp [leapfrogStep_apply, sub_eq_add_neg]

/-- For a measurable gradient `g` of the potential, `n` leapfrog steps followed by the momentum
flip preserve `μ.prod μ` for a right-invariant and negation-invariant measure `μ`, in particular
Lebesgue measure on `ℝᵈ × ℝᵈ`. This is the measurable, measure-preserving involution of phase
space that Hamiltonian Monte Carlo proposes. -/
theorem measurePreserving_momentumFlip_comp_iterate_leapfrogStep [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] [MeasurableConstSMul ℝ E] {μ : Measure E} [SFinite μ]
    [μ.IsAddRightInvariant] [μ.IsNegInvariant] {g : E → E} (hg : Measurable g) (h : ℝ) (n : ℕ) :
    MeasurePreserving (momentumFlip ∘ (leapfrogStep g h)^[n]) (μ.prod μ) (μ.prod μ) :=
  measurePreserving_momentumFlip.comp ((measurePreserving_leapfrogStep hg h).iterate n)

section Topology

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

/-- The leapfrog step is continuous when the gradient `g` of the potential is. -/
theorem continuous_leapfrogStep {g : E → E} (hg : Continuous g) (h : ℝ) :
    Continuous (leapfrogStep g h) := by
  rw [funext (leapfrogStep_apply g h)]
  fun_prop

/-- For a continuous gradient `g` of the potential, the leapfrog step with step size `h` as a
homeomorphism of phase space; its inverse is the leapfrog step with step size `-h`. -/
def leapfrogStepHomeomorph {g : E → E} (hg : Continuous g) (h : ℝ) : E × E ≃ₜ E × E where
  toFun := leapfrogStep g h
  invFun := leapfrogStep g (-h)
  left_inv := leapfrogStep_neg_leapfrogStep g h
  right_inv := leapfrogStep_leapfrogStep_neg g h
  continuous_toFun := continuous_leapfrogStep hg h
  continuous_invFun := continuous_leapfrogStep hg (-h)

/-- The underlying map of `leapfrogStepHomeomorph` is the leapfrog step. -/
@[simp]
theorem coe_leapfrogStepHomeomorph {g : E → E} (hg : Continuous g) (h : ℝ) :
    ⇑(leapfrogStepHomeomorph hg h) = leapfrogStep g h := (rfl)

/-- The inverse of the leapfrog step with step size `h` is the step with step size `-h`. -/
@[simp]
theorem leapfrogStepHomeomorph_symm {g : E → E} (hg : Continuous g) (h : ℝ) :
    (leapfrogStepHomeomorph hg h).symm = leapfrogStepHomeomorph hg (-h) :=
  Homeomorph.ext fun _ ↦ (rfl)

end Topology

section Stability

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {g : E → E} {L : ℝ≥0}

/-- **Stability of the leapfrog step**, the position part: if `g` is `L`-Lipschitz, one step
increases the distance of the positions to at most `(1 + L * h ^ 2 / 2) * a + |h| * b`, where `a`
and `b` are the distances of the positions and of the momenta before it. -/
theorem _root_.LipschitzWith.norm_fst_leapfrogStep_sub_le (hg : LipschitzWith L g) (h : ℝ)
    (z w : E × E) :
    ‖(leapfrogStep g h z).1 - (leapfrogStep g h w).1‖ ≤
      (1 + L * h ^ 2 / 2) * ‖z.1 - w.1‖ + |h| * ‖z.2 - w.2‖ := by
  have hsplit : (leapfrogStep g h z).1 - (leapfrogStep g h w).1 =
      (z.1 - w.1) + h • (z.2 - w.2) - (h ^ 2 / 2) • (g z.1 - g w.1) := by
    simp only [leapfrogStep_apply]
    module
  rw [hsplit]
  calc _ ≤ ‖z.1 - w.1‖ + |h| * ‖z.2 - w.2‖ + h ^ 2 / 2 * (L * ‖z.1 - w.1‖) := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans_eq ?_) ?_)
        · rw [norm_smul, Real.norm_eq_abs]
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          gcongr
          exact hg.norm_sub_le _ _
    _ = _ := by ring

/-- **Stability of the leapfrog step**, the momentum part: if `g` is `L`-Lipschitz, one step
increases the distance of the momenta to at most
`L * |h| * (1 + L * h ^ 2 / 4) * a + (1 + L * h ^ 2 / 2) * b`, where `a` and `b` are the distances
of the positions and of the momenta before it. -/
theorem _root_.LipschitzWith.norm_snd_leapfrogStep_sub_le (hg : LipschitzWith L g) (h : ℝ)
    (z w : E × E) :
    ‖(leapfrogStep g h z).2 - (leapfrogStep g h w).2‖ ≤
      L * |h| * (1 + L * h ^ 2 / 4) * ‖z.1 - w.1‖ + (1 + L * h ^ 2 / 2) * ‖z.2 - w.2‖ := by
  have hsplit : (leapfrogStep g h z).2 - (leapfrogStep g h w).2 =
      (z.2 - w.2) - ((h / 2) • (g z.1 - g w.1) +
        (h / 2) • (g (leapfrogStep g h z).1 - g (leapfrogStep g h w).1)) := by
    simp only [leapfrogStep_apply]
    module
  have hhalf : ‖h / 2‖ = |h| / 2 := by rw [Real.norm_eq_abs, abs_div, abs_two]
  rw [hsplit]
  calc _ ≤ ‖z.2 - w.2‖ + (|h| / 2 * (L * ‖z.1 - w.1‖) + |h| / 2 *
        (L * ((1 + L * h ^ 2 / 2) * ‖z.1 - w.1‖ + |h| * ‖z.2 - w.2‖))) := by
        refine (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans ?_) _)
        rw [norm_smul, norm_smul, hhalf]
        gcongr
        · exact hg.norm_sub_le _ _
        · exact (hg.norm_sub_le _ _).trans (by gcongr; exact hg.norm_fst_leapfrogStep_sub_le h z w)
    _ = _ := by linear_combination L * ‖z.2 - w.2‖ / 2 * sq_abs h

end Stability

end TauCeti
