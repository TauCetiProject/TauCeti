/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.Isotopy.Basic
import TauCeti.Topology.Homeomorph.Extend

/-!
# Extension of supported ambient isotopies

The level-preserving total homeomorphism extends by the identity through an open embedding
when the motion is contained in a closed set in the image.
-/

public section

open Set Topology unitInterval

namespace TauCeti.AmbientIsotopy

/-- An ambient isotopy supported over a closed subset of the image of an open embedding
extends by the identity outside that subset. -/
theorem exists_extend_of_isOpenEmbedding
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
      simpa only [totalHomeomorph_apply] using Prod.ext (rfl : t = t) (hΦ t x hx))
  have htime (t : I) (y : Y) : (F (t, y)).1 = t := by
    by_cases hy : y ∈ range j
    · obtain ⟨x, rfl⟩ := hy
      simpa only [k, Prod.map_apply, id_eq, totalHomeomorph_apply] using
        congrArg Prod.fst (hF (t, x))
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
          have he : (F (0, j x)).2 = j (Φ.toContinuousMap (0, x)) :=
            by simpa only [k, Prod.map_apply, id_eq, totalHomeomorph_apply] using
              congrArg Prod.snd (hF (0, x))
          exact he.trans (congrArg j (Φ.map_zero_left x))
        · exact congrArg Prod.snd (hfix (0, y) (fun h ↦ hy (hCr h))) }
  -- The second coordinate of the extended total map is the point moved by the new isotopy.
  have hΨ_apply (t : I) (y : Y) : Ψ.toContinuousMap (t, y) = (F (t, y)).2 := rfl
  refine ⟨Ψ, fun t x ↦ ?_, fun t y hy ↦
    (hΨ_apply t y).trans (congrArg Prod.snd (hfix (t, y) hy))⟩
  rw [hΨ_apply]
  simpa only [k, Prod.map_apply, id_eq, totalHomeomorph_apply] using
    congrArg Prod.snd (hF (t, x))

end TauCeti.AmbientIsotopy
