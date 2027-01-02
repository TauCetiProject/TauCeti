/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.AmbientIsotopic.Basic
public import TauCeti.Topology.Homotopy.Isotopy.Alexander

/-!
# Ambient isotopy of boundary-fixing homeomorphisms of the closed ball

Alexander's trick (`Homeomorph.alexanderIsotopyClosedBall`) joins a single homeomorphism of the
closed unit ball fixing the unit sphere to the identity. For the relative mapping class group of
the disc (`Mod(D₀)` in the surface-bundle roadmap) one needs the corresponding statement for two
such homeomorphisms: any two homeomorphisms of the closed unit ball which fix the unit sphere
pointwise are **ambiently isotopic**.

The proof applies Alexander's trick to `h = g * f.symm` (that is, `g * f⁻¹`), which again fixes
the unit sphere: if `x` lies on the sphere, then `f x = x`, hence `f.symm x = x`, and
`h x = g x = x`. The resulting ambient isotopy ends at `g * f.symm`, so its final homeomorphism
carries `f` to `g`.

## Main results

* `Homeomorph.exists_ambientIsotopy_final_eq_of_fixes_sphere`: for boundary-fixing (sphere-fixing)
  homeomorphisms `f, g` of the closed unit ball there is an ambient isotopy whose final map is
  `g * f.symm` (equivalently `g * f⁻¹`) pointwise.
* `Homeomorph.ambientIsotopic_of_fixes_sphere`: any two sphere-fixing homeomorphisms of the closed
  unit ball are ambiently isotopic.
-/

public section

noncomputable section

open Metric

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Alexander's trick for a pair of sphere-fixing ball homeomorphisms.** If `f` and `g` fix the
unit sphere pointwise, there is an ambient isotopy of the closed unit ball whose final
map is `g * f.symm = g * f⁻¹` pointwise. -/
theorem exists_ambientIsotopy_final_eq_of_fixes_sphere
    (f g : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (hf : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = x)
    (hg : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → g x = x) :
    ∃ Φ : TauCeti.AmbientIsotopy (closedBall (0 : E) 1),
      ∀ x, Φ.final x = (g * f.symm) x := by
  have hh : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → (g * f.symm) x = x := by
    intro x hx
    have hfx : f x = x := hf x hx
    have hfinv : f.symm x = x := by
      apply f.injective
      rw [f.apply_symm_apply, hfx]
    change g (f.symm x) = x
    rw [hfinv, hg x hx]
  exact ⟨(g * f.symm).alexanderIsotopyClosedBall hh,
    (g * f.symm).alexanderIsotopyClosedBall_final hh⟩

/-- Any two sphere-fixing homeomorphisms of the closed unit ball are ambiently isotopic. -/
theorem ambientIsotopic_of_fixes_sphere
    (f g : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (hf : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → f x = x)
    (hg : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → g x = x) :
    TauCeti.AmbientIsotopic f.toContinuousMap g.toContinuousMap := by
  obtain ⟨Φ, hΦ⟩ := exists_ambientIsotopy_final_eq_of_fixes_sphere f g hf hg
  rw [TauCeti.ambientIsotopic_def]
  refine ⟨Φ, ?_⟩
  apply ContinuousMap.ext
  intro x
  change Φ.final (f x) = g x
  rw [hΦ (f x)]
  change g (f.symm (f x)) = g x
  rw [f.symm_apply_apply]

end Homeomorph
