/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import TauCeti.Topology.Homeomorph.ClosedBall.Basic
import TauCeti.Topology.Homeomorph.Extend

/-!
# Extension of ambient isotopies

The level-preserving total homeomorphism extends by the identity through an open embedding
when the motion is contained in a closed set in the image.

An ambient isotopy of the closed unit ball that fixes the unit sphere also extends to an ambient
isotopy of the whole real normed space. It agrees with the input on the ball and fixes every point
of norm at least one. This construction needs neither an open embedding nor compact support.
-/

public section

open Set Topology Metric unitInterval TauCeti

namespace Topology.IsOpenEmbedding

/-- An ambient isotopy supported over a closed subset of the image of an open embedding
extends by the identity outside that subset. -/
theorem exists_ambientIsotopy_extend
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {j : X → Y}
    (hj : IsOpenEmbedding j) {C : Set Y} (hC : IsClosed C) (hCr : C ⊆ range j)
    (Φ : AmbientIsotopy X) (hΦ : ∀ t x, j x ∉ C → Φ.toContinuousMap (t, x) = x) :
    ∃ Ψ : AmbientIsotopy Y,
      (∀ t x, Ψ.toContinuousMap (t, j x) = j (Φ.toContinuousMap (t, x))) ∧
      ∀ t y, y ∉ C → Ψ.toContinuousMap (t, y) = y := by
  let k : I × X → I × Y := Prod.map id j
  have hk : IsOpenEmbedding k := IsOpenEmbedding.id.prodMap hj
  obtain ⟨F, hF, hfix⟩ := hk.exists_homeomorph_extend Φ.totalHomeomorph
    (C := Prod.snd ⁻¹' C) (hC.preimage continuous_snd) (by
      rintro ⟨t, y⟩ hy
      obtain ⟨x, rfl⟩ := hCr hy
      exact ⟨(t, x), rfl⟩) (by
      rintro ⟨t, x⟩ hx
      simpa only [AmbientIsotopy.totalHomeomorph_apply] using
        Prod.ext (rfl : t = t) (hΦ t x hx))
  have hFj (t : I) (x : X) : F (t, j x) = (t, j (Φ.toContinuousMap (t, x))) := by
    simpa only [k, Prod.map_apply, id_eq, AmbientIsotopy.totalHomeomorph_apply] using hF (t, x)
  have htime (t : I) (y : Y) : (F (t, y)).1 = t := by
    by_cases hy : y ∈ range j
    · obtain ⟨x, rfl⟩ := hy
      exact congrArg Prod.fst (hFj t x)
    · exact congrArg Prod.fst (hfix (t, y) (fun h ↦ hy (hCr h)))
  let Ψ : AmbientIsotopy Y :=
    { toFun := fun z ↦ (F z).2
      continuous_toFun := continuous_snd.comp F.continuous
      isHomeomorph_total' := by
        have he : (fun z : I × Y ↦ (z.1, (F z).2)) = F :=
          funext fun ⟨t, y⟩ ↦ Prod.ext (htime t y).symm rfl
        rw [he]
        exact F.isHomeomorph
      map_zero_left' := fun y ↦ by
        by_cases hy : y ∈ range j
        · obtain ⟨x, rfl⟩ := hy
          exact (congrArg Prod.snd (hFj 0 x)).trans (congrArg j (Φ.map_zero_left x))
        · exact congrArg Prod.snd (hfix (0, y) (fun h ↦ hy (hCr h))) }
  -- The second coordinate of the extended total map is the point moved by the new isotopy.
  have hΨ_apply (t : I) (y : Y) : Ψ.toContinuousMap (t, y) = (F (t, y)).2 := rfl
  exact ⟨Ψ, fun t x ↦ (hΨ_apply t (j x)).trans (congrArg Prod.snd (hFj t x)),
    fun t y hy ↦ (hΨ_apply t y).trans (congrArg Prod.snd (hfix (t, y) hy))⟩

end Topology.IsOpenEmbedding

namespace TauCeti.AmbientIsotopy

variable {Y : Type*} [TopologicalSpace Y]

variable {E : Type*} [NormedAddCommGroup E]

variable [NormedSpace ℝ E]

/-- Extend a sphere-fixed ambient isotopy of the closed unit ball by the identity
outside the ball. No finite-dimensionality or completeness is needed. -/
noncomputable def extendClosedBall
    (Φ : AmbientIsotopy (closedBall (0 : E) 1))
    (hΦ : ∀ t (x : closedBall (0 : E) 1), ‖(x : E)‖ = 1 →
      Φ.toContinuousMap (t, x) = x) : AmbientIsotopy E :=
  ofContinuousFamily
    (fun t => (Φ.homeomorph t).extendClosedBall
      (by simpa only [homeomorph_apply] using hΦ t))
    (Homeomorph.continuous_extendClosedBall Φ.homeomorph
      (by simpa only [homeomorph_apply] using hΦ)
      (by simpa only [homeomorph_apply] using Φ.toContinuousMap.continuous))
    (by
      have hΦs : ∀ t (x : closedBall (0 : E) 1), ‖(x : E)‖ = 1 →
          Φ.symm.toContinuousMap (t, x) = x :=
        fun t x hx => Φ.symm_apply_eq_self_iff.mpr (hΦ t x hx)
      simpa only [Homeomorph.symm_extendClosedBall, homeomorph_symm] using
        Homeomorph.continuous_extendClosedBall Φ.symm.homeomorph
          (by simpa only [homeomorph_apply] using hΦs)
          (by simpa only [homeomorph_apply] using Φ.symm.toContinuousMap.continuous))
    (by
      ext x
      simp [Homeomorph.extendClosedBall_apply])

/-- Each time slice of the ambient extension is the static closed-ball extension. -/
@[simp]
theorem homeomorph_extendClosedBall
    (Φ : AmbientIsotopy (closedBall (0 : E) 1))
    (hΦ : ∀ t (x : closedBall (0 : E) 1), ‖(x : E)‖ = 1 →
      Φ.toContinuousMap (t, x) = x) (t : I) :
    (Φ.extendClosedBall hΦ).homeomorph t =
      (Φ.homeomorph t).extendClosedBall
        (by simpa only [homeomorph_apply] using hΦ t) :=
  homeomorph_ofContinuousFamily _ _ _ _ t

/-- The final homeomorphism of the ambient extension is the static extension of the final slice. -/
@[simp]
theorem finalHomeomorph_extendClosedBall
    (Φ : AmbientIsotopy (closedBall (0 : E) 1))
    (hΦ : ∀ t (x : closedBall (0 : E) 1), ‖(x : E)‖ = 1 →
      Φ.toContinuousMap (t, x) = x) :
    (Φ.extendClosedBall hΦ).finalHomeomorph =
      Φ.finalHomeomorph.extendClosedBall
        (by simpa only [finalHomeomorph_apply, final_apply] using hΦ 1) := by
  simp only [extendClosedBall, finalHomeomorph_ofContinuousFamily, homeomorph_one]

/-- Extending the inverse ambient isotopy gives the inverse ambient extension. -/
@[simp]
theorem symm_extendClosedBall
    (Φ : AmbientIsotopy (closedBall (0 : E) 1))
    (hΦ : ∀ t (x : closedBall (0 : E) 1), ‖(x : E)‖ = 1 →
      Φ.toContinuousMap (t, x) = x) :
    (Φ.extendClosedBall hΦ).symm =
      Φ.symm.extendClosedBall
        (fun t x hx => Φ.symm_apply_eq_self_iff.mpr (hΦ t x hx)) := by
  simp only [extendClosedBall, symm_ofContinuousFamily,
    Homeomorph.symm_extendClosedBall, homeomorph_symm]

/-- On the closed ball the ambient extension recovers the given isotopy at every time. -/
@[simp]
theorem extendClosedBall_coe
    (Φ : AmbientIsotopy (closedBall (0 : E) 1))
    (hΦ : ∀ t (x : closedBall (0 : E) 1), ‖(x : E)‖ = 1 →
      Φ.toContinuousMap (t, x) = x) (t : I) (x : closedBall (0 : E) 1) :
    (Φ.extendClosedBall hΦ).toContinuousMap (t, (x : E)) =
      (Φ.toContinuousMap (t, x) : E) := by
  rw [← homeomorph_apply, homeomorph_extendClosedBall,
    Homeomorph.extendClosedBall_coe, homeomorph_apply]

/-- The extension fixes the sphere and the entire exterior, at every time. -/
theorem extendClosedBall_of_one_le
    (Φ : AmbientIsotopy (closedBall (0 : E) 1))
    (hΦ : ∀ t (x : closedBall (0 : E) 1), ‖(x : E)‖ = 1 →
      Φ.toContinuousMap (t, x) = x) (t : I) {x : E} (hx : 1 ≤ ‖x‖) :
    (Φ.extendClosedBall hΦ).toContinuousMap (t, x) = x := by
  rw [← homeomorph_apply, homeomorph_extendClosedBall]
  exact Homeomorph.extendClosedBall_of_one_le _ _ hx

end TauCeti.AmbientIsotopy
