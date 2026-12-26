/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Index
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Data.SetLike.Fintype
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Submodules between a module and an ideal multiple

For a finitely generated submodule `N` and an ideal `I` of finite index, the intermediate
submodules between `I • N` and `N` are the images of the submodules of the finite module `N / IN`.
In particular, a common denominator bounds the possible sublattices of a fixed integral lattice.

If `M ⧸ K` is noetherian, for instance finite, then `I • N` agrees with `J • N` modulo `K` for some
finitely generated ideal `J ≤ I`, even if `I` is not finitely generated.
-/

public section

/-- If `M ⧸ K` is noetherian, then modulo `K` the multiple `I • N` of a submodule `N` of `M` is the
multiple of `N` by a finitely generated ideal contained in `I`. -/
theorem Ideal.exists_fg_smul_le_smul_sup {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (I : Ideal R) (N K : Submodule R M) [IsNoetherian R (M ⧸ K)] :
    ∃ J : Ideal R, J.FG ∧ J ≤ I ∧ I • N ≤ J • N ⊔ K := by
  -- Take `J` such that the image of `J • N` in `M ⧸ K` is maximal.
  obtain ⟨J, ⟨hJ, hJI⟩, hmax⟩ := exists_maximalFor_of_wellFoundedGT
    (fun J : Ideal R ↦ J.FG ∧ J ≤ I) (fun J ↦ (J • N).map K.mkQ) ⟨⊥, Submodule.fg_bot, bot_le⟩
  refine ⟨J, hJ, hJI, Submodule.smul_le.2 fun r hr n hn ↦ ?_⟩
  have h := hmax ⟨Submodule.FG.sup hJ (Submodule.fg_span_singleton r),
    sup_le hJI ((span_singleton_le_iff_mem _).2 hr)⟩
    (Submodule.map_mono (Submodule.smul_mono_left le_sup_left))
  rw [Submodule.map_le_iff_le_comap, Submodule.comap_map_mkQ, sup_comm K] at h
  exact h (Submodule.smul_mem_smul (mem_sup_right (mem_span_singleton_self r)) hn)

namespace Submodule

/-- If `R / I` is finite and `N` is finitely generated, only finitely many submodules lie
between `I • N` and `N`. -/
theorem finite_Icc_smul {R V : Type*} [CommRing R] [AddCommMonoid V] [Module R V]
    (N : Submodule R V) (hN : N.FG) (I : Ideal R) [Finite (R ⧸ I)] :
    (Set.Icc (I • N) N).Finite := by
  let := Module.addCommMonoidToAddCommGroup R (M := V)
  let K := I • (⊤ : Submodule R N)
  have := Module.Finite.of_fg hN
  have : Finite (N ⧸ K) := finite_quotient_smul I Module.Finite.fg_top
  have hK : K.map N.subtype = I • N := by simp only [K, map_smul'', map_subtype_top]
  exact Set.finite_coe_iff.1 (Finite.of_equiv _ (iccOrderIsoQuotientOfMapEq K hK).symm.toEquiv)

end Submodule
