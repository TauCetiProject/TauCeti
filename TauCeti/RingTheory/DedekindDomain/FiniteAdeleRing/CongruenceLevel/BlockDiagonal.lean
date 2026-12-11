/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Block-diagonal principal levels

Restriction along the block-diagonal embedding of finite adelic general linear groups
pulls back a principal congruence level to the product of the levels on its blocks.
-/

public section

open Matrix TauCeti

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A block-diagonal matrix belongs to a principal level if and only if both blocks
belong to that level in their respective ranks. -/
@[simp] theorem fromBlocksGL_mem_principalLevel_iff (N : Ideal R)
    (g : GL ι 𝔸ᶠ[R, K]) (h : GL κ 𝔸ᶠ[R, K]) :
    fromBlocksGL (g, h) ∈ principalLevel K (ι ⊕ κ) N ↔
      g ∈ principalLevel K ι N ∧ h ∈ principalLevel K κ N := by
  simp only [principalLevel_eq_map_ker]
  have hmap (u : GL ι (integralAdeles R K)) (v : GL κ (integralAdeles R K)) :
      integralGL K (ι ⊕ κ) (fromBlocksGL (u, v)) =
        fromBlocksGL (integralGL K ι u, integralGL K κ v) := by
    simp only [integralGL_def, RingHom.map_fromBlocksGL]
  constructor
  · intro hm
    have hint : fromBlocksGL (g, h) ∈ (integralGL K (ι ⊕ κ)).range := by
      obtain ⟨w, -, hw⟩ := hm
      exact ⟨w, hw⟩
    have hblocks : fromBlocksGL (g, h) ∈ (integralGL K (ι ⊕ κ)).range ↔
        g ∈ (integralGL K ι).range ∧ h ∈ (integralGL K κ).range := by
      simpa only [mem_range_integralGL_iff, GeneralLinearGroup.mem_range_map_subtype_iff,
        Subalgebra.mem_toSubring] using
        (integralAdeles R K).toSubring.fromBlocksGL_mem_range_map_subtype_iff (x := g) (y := h)
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := hblocks.mp hint
    rw [← hmap, Subgroup.mem_map_iff_mem (integralGL_injective K (ι ⊕ κ)),
      fromBlocksGL_mem_ker_iff] at hm
    exact ⟨⟨u, hm.1, rfl⟩, ⟨v, hm.2, rfl⟩⟩
  · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    exact ⟨fromBlocksGL (u, v), fromBlocksGL_mem_ker_iff.mpr ⟨hu, hv⟩, hmap u v⟩

end IsDedekindDomain.FiniteAdeleRing
