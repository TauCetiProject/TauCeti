/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.RingTheory.RingHom.Subintegral
public import TauCeti.RingTheory.Seminormal.Basic
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import TauCeti.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.RingTheory.TrivSqZeroExt

/-!
# Subintegrality of trivial square-zero extensions

The inclusion into a trivial square-zero extension is subintegral. The projection
induces inverse bijections on spectra and residue fields. The dual numbers over ℚ
show why subintegrality with seminormal source implies bijectivity only under a
reducedness assumption on the target.
-/

public section

namespace TrivSqZeroExt

/-- The inclusion into a trivial square-zero extension is subintegral. -/
@[simp] theorem isSubintegral_inlHom (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] :
    (inlHom R M).IsSubintegral := by
  let p := (fstHom R R M).toRingHom
  have hp : p.IsSubintegral := by
    refine .of_surjective_of_ker_le_nilradical fst_surjective ?_
    intro x hx
    rw [mem_nilradical]
    refine ⟨2, Ideal.mem_bot.mp ?_⟩
    rw [← kerIdeal_sq R M]
    -- The kernel ideal is defined as the kernel of the first projection.
    exact Ideal.pow_mem_pow (I := kerIdeal R M) hx 2
  have h : (p.comp (inlHom R M)).IsSubintegral := by
    apply RingHom.IsSubintegral.of_bijective
    -- The projection after the inclusion is definitionally the identity.
    exact Function.bijective_id
  refine ⟨?_, ?_, ?_⟩
  · rw [← algebraMap_eq_inlHom, algebraMap_isIntegral_iff]
    infer_instance
  · rw [← Function.Bijective.of_comp_iff _ hp.comap_bijective, ← PrimeSpectrum.comap_comp]
    exact h.comap_bijective
  · intro q
    obtain ⟨r, rfl⟩ := hp.comap_bijective.surjective q
    have hr := h.residueFieldMap_bijective r
    rw [← Ideal.ResidueField.map_comp_map _ (r.asIdeal.comap p) r.asIdeal (inlHom R M) p
      (by rw [Ideal.comap_comap]) rfl] at hr
    exact (Function.Bijective.of_comp_iff' (hp.residueFieldMap_bijective r) _).mp hr

/-- The inclusion is not surjective when the module is nontrivial. -/
theorem not_surjective_inlHom (R M : Type*) [Semiring R] [AddCommMonoid M]
    [Module R M] [Module Rᵐᵒᵖ M] [Nontrivial M] :
    ¬ Function.Surjective (inlHom R M) := by
  intro h
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨x, hx⟩ := h (inr m)
  have he := congrArg snd hx
  rw [inlHom_apply, snd_inl, snd_inr] at he
  exact hm he.symm

end TrivSqZeroExt

/-- The dual numbers over ℚ give a nonbijective subintegral map from a seminormal ring
to a nonreduced ring. -/
theorem TauCeti.subintegral_nonreduced_target :
    (TrivSqZeroExt.inlHom ℚ ℚ).IsSubintegral ∧ TauCeti.IsSeminormalRing ℚ ∧
      ¬ Function.Bijective (TrivSqZeroExt.inlHom ℚ ℚ) ∧ ¬ IsReduced (DualNumber ℚ) :=
  ⟨TrivSqZeroExt.isSubintegral_inlHom ℚ ℚ, inferInstance,
    fun h ↦ TrivSqZeroExt.not_surjective_inlHom ℚ ℚ h.surjective, DualNumber.not_isReduced⟩
