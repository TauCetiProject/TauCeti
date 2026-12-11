/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Quotients of coordinates in a bundle with model fibre `𝕜`

A linear trivialization of a vector bundle with model fibre the scalar field `𝕜` reads each vector
of a fibre as a scalar. Changing the trivialization multiplies these scalars in a fibre by one
nonzero factor, the scalar coordinate change
(`Bundle.Trivialization.apply_coordChangeL_eq_scalarCoordChange_mul`). So the quotient of the
coordinates of two vectors of a fibre does not depend on the trivialization
(`Bundle.Trivialization.snd_div_snd_eq`): it is a function on the bundle. For two sections `t` and
`s` this is `Bundle.sectionRatio 𝕜 t s`, read at each point in the trivialization there; near a
point it is the quotient of the coordinates in the trivialization at that point
(`Bundle.sectionRatio_eventuallyEq`), and where `s` does not vanish, `sectionRatio 𝕜 t s • s = t`
(`Bundle.sectionRatio_smul`).
-/

public section

open Bundle Filter Topology

namespace Bundle.Trivialization

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] {E : B → Type*}
  [TopologicalSpace (TotalSpace 𝕜 E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]

/-- In a bundle with model fibre `𝕜`, two linear trivializations give the same quotient of the
coordinates of two vectors of a fibre. -/
theorem snd_div_snd_eq (e e' : Trivialization 𝕜 (π 𝕜 E)) [e.IsLinear 𝕜] [e'.IsLinear 𝕜] {b : B}
    (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) (v w : E b) :
    (e ⟨b, v⟩).2 / (e ⟨b, w⟩).2 = (e' ⟨b, v⟩).2 / (e' ⟨b, w⟩).2 := by
  -- the coordinates in `e'` are those in `e` times the scalar coordinate change
  set q := ContinuousLinearEquiv.refl 𝕜 𝕜
  have h (u : E b) : (e' ⟨b, u⟩).2 = e.scalarCoordChange e' q q b * (e ⟨b, u⟩).2 := by
    rw [← e.coordChangeL_apply_snd 𝕜 e' (p := ⟨b, u⟩) hb hb']
    exact e.apply_coordChangeL_eq_scalarCoordChange_mul e' q q b _
  rw [h v, h w, mul_div_mul_left _ _ (e.scalarCoordChange_ne_zero e' q q b)]

end Bundle.Trivialization

namespace Bundle

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] {E : B → Type*}
  [TopologicalSpace (TotalSpace 𝕜 E)] [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle 𝕜 E] [VectorBundle 𝕜 𝕜 E]

variable (𝕜)

/-- The quotient `t b / s b` of two sections of a bundle with model fibre `𝕜`, read in the
trivialization at `b`. -/
def sectionRatio (t s : ∀ b, E b) (b : B) : 𝕜 :=
  (trivializationAt 𝕜 E b ⟨b, t b⟩).2 / (trivializationAt 𝕜 E b ⟨b, s b⟩).2

omit [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)] [VectorBundle 𝕜 𝕜 E] in
/-- `sectionRatio 𝕜 t s b` is the quotient of the coordinates of `t b` and `s b` in the
trivialization at `b`. -/
theorem sectionRatio_apply (t s : ∀ b, E b) (b : B) :
    sectionRatio 𝕜 t s b =
      (trivializationAt 𝕜 E b ⟨b, t b⟩).2 / (trivializationAt 𝕜 E b ⟨b, s b⟩).2 :=
  (rfl)

/-- Near `b`, `sectionRatio t s` is the quotient of the coordinates of `t` and `s` in the
trivialization at `b`. -/
theorem sectionRatio_eventuallyEq (t s : ∀ b, E b) (b : B) :
    sectionRatio 𝕜 t s =ᶠ[𝓝 b]
      fun z ↦ (trivializationAt 𝕜 E b ⟨z, t z⟩).2 / (trivializationAt 𝕜 E b ⟨z, s z⟩).2 := by
  filter_upwards [(trivializationAt 𝕜 E b).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt 𝕜 E b)] with z hz
  exact Trivialization.snd_div_snd_eq _ _ (mem_baseSet_trivializationAt 𝕜 E z) hz _ _

/-- Where `s` does not vanish, `sectionRatio t s b` is the coordinate of `t b` in the basis `s b`
of its fibre. -/
theorem sectionRatio_smul {t s : ∀ b, E b} {b : B} (hs : s b ≠ 0) :
    sectionRatio 𝕜 t s b • s b = t b := by
  have hb := mem_baseSet_trivializationAt 𝕜 E b
  have hne : (trivializationAt 𝕜 E b ⟨b, s b⟩).2 ≠ 0 :=
    (Trivialization.snd_apply_ne_zero_iff 𝕜 _ hb).2 hs
  apply ((trivializationAt 𝕜 E b).linearEquivAt 𝕜 b hb).injective
  rw [Trivialization.linearEquivAt_apply, Trivialization.linearEquivAt_apply,
    Trivialization.snd_apply_mk_smul _ hb, smul_eq_mul, sectionRatio, div_mul_cancel₀ _ hne]

end Bundle
