/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.AmbientIsotopic.Basic
public import TauCeti.Topology.Homotopy.Isotopy.Alexander

/-!
# Relative Alexander isotopy of the punctured disc (`Mod(D₁) = 1`)

Alexander's trick (`Homeomorph.alexanderIsotopyClosedBall`) joins a homeomorphism of the closed
unit ball fixing the unit sphere to the identity through homeomorphisms fixing the sphere. For the
one-punctured disc `D₁` one marks the centre `0` as well: the relative mapping class group fixes
the boundary and the marked point, and Alexander's isotopy fixes the centre whenever the
homeomorphism does.

The pointwise formula of Alexander's isotopy is `x ↦ t • f (t⁻¹ • x)` for `t > 0`, and the
identity at `t = 0`; hence a homeomorphism with `f 0 = 0` is joined to the identity while `0` stays
fixed at every time (`alexanderIsotopyClosedBall_apply_zero`). Consequently any two
homeomorphisms of the closed unit ball fixing the unit sphere **and** the centre pointwise are
ambiently isotopic through isotopies fixing both the sphere and the centre. This is the
Alexander input for `Mod(D₁) = 1` in §1.4 of the surface-bundle roadmap.

## Main results

* `Homeomorph.alexanderIsotopyClosedBall_apply_zero`: if `f` fixes the unit sphere and the centre,
  then `f.alexanderIsotopyClosedBall hf` fixes the centre at every time.
* `Homeomorph.exists_ambientIsotopy_final_eq_of_fixes_sphere_and_zero`: for two such
  homeomorphisms `f, g`, there is a relative ambient isotopy (fixing the sphere and the centre at
  every time) whose final map is `g * f.symm` pointwise.
* `Homeomorph.ambientIsotopic_of_fixes_sphere_and_zero`: any two sphere-and-centre-fixing
  homeomorphisms of the closed unit ball are ambiently isotopic.
-/

public section

noncomputable section

open Metric
open unitInterval

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The centre of the closed unit ball, `0 : E`. -/
def ballCenter : closedBall (0 : E) 1 := ⟨0, by simp⟩

/-- **Alexander's ball isotopy fixes the centre when the homeomorphism does.** If `f` fixes the
unit sphere and the centre `0`, then the Alexander isotopy from the identity to `f` fixes `0` at
every time. -/
theorem alexanderIsotopyClosedBall_apply_zero
    (f : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (hf : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = x)
    (h0 : f ballCenter = ballCenter) (t : I) :
    (f.alexanderIsotopyClosedBall hf).toContinuousMap (t, ballCenter) = ballCenter := by
  by_cases ht : t = 0
  · subst ht
    exact TauCeti.AmbientIsotopy.map_zero_left _ ballCenter
  · apply Subtype.ext
    rw [coe_alexanderIsotopyClosedBall_apply]
    rw [alexanderIsotopy_apply_of_ne_zero (f.extendClosedBall hf) 2
      (f.norm_extendClosedBall_sub_le hf) ht]
    have hzero : (f.extendClosedBall hf) (0 : E) = 0 := by
      simpa [ballCenter] using (f.extendClosedBall_coe hf ballCenter).trans
        (congrArg Subtype.val h0)
    simp [hzero, ballCenter]

/-- **Relative Alexander isotopy of the one-punctured disc.** If `f` and `g` fix the unit sphere
and the centre pointwise, then there is an ambient isotopy of the closed unit ball which fixes the
sphere and the centre at every time and whose final map is `g * f.symm` pointwise. -/
theorem exists_ambientIsotopy_final_eq_of_fixes_sphere_and_zero
    (f g : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (hf : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = x)
    (hg : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → g x = x)
    (hf0 : f ballCenter = ballCenter) (hg0 : g ballCenter = ballCenter) :
    ∃ Φ : TauCeti.AmbientIsotopy (closedBall (0 : E) 1),
      (∀ (t : I) (x : closedBall (0 : E) 1), ‖(x : E)‖ = 1 → Φ.toContinuousMap (t, x) = x) ∧
        (∀ t : I, Φ.toContinuousMap (t, ballCenter) = ballCenter) ∧
          (∀ x, Φ.final x = (g * f.symm) x) := by
  have hh : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → (g * f.symm) x = x := by
    intro x hx
    have hfx : f x = x := hf x hx
    have hfinv : f.symm x = x := by
      apply f.injective
      rw [f.apply_symm_apply, hfx]
    change g (f.symm x) = x
    rw [hfinv, hg x hx]
  have h0 : (g * f.symm) ballCenter = ballCenter := by
    have hf0inv : f.symm ballCenter = ballCenter := by
      apply f.injective
      rw [f.apply_symm_apply, hf0]
    change g (f.symm ballCenter) = ballCenter
    rw [hf0inv, hg0]
  refine ⟨(g * f.symm).alexanderIsotopyClosedBall hh, ?_, ?_, ?_⟩
  · intro t x hx
    exact (g * f.symm).alexanderIsotopyClosedBall_apply_of_norm_eq_one hh t x hx
  · intro t
    exact alexanderIsotopyClosedBall_apply_zero (g * f.symm) hh h0 t
  · intro x
    exact (g * f.symm).alexanderIsotopyClosedBall_final hh x

/-- Any two sphere-and-centre-fixing homeomorphisms of the closed unit ball are ambiently
isotopic. This is the relative mapping class group statement for the one-punctured disc. -/
theorem ambientIsotopic_of_fixes_sphere_and_zero
    (f g : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (hf : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = x)
    (hg : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → g x = x)
    (hf0 : f ballCenter = ballCenter) (hg0 : g ballCenter = ballCenter) :
    TauCeti.AmbientIsotopic f.toContinuousMap g.toContinuousMap := by
  obtain ⟨Φ, -, -, hfinal⟩ :=
    exists_ambientIsotopy_final_eq_of_fixes_sphere_and_zero f g hf hg hf0 hg0
  rw [TauCeti.ambientIsotopic_def]
  refine ⟨Φ, ?_⟩
  apply ContinuousMap.ext
  intro x
  change Φ.final (f x) = g x
  rw [hfinal (f x)]
  change g (f.symm (f x)) = g x
  rw [f.symm_apply_apply]

end Homeomorph
