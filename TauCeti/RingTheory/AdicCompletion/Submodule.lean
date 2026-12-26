/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Module.Projective

/-!
# Completing finite submodules

When the completed ring is flat and the tensor comparison for a submodule is bijective,
its completion embeds into the scalar extension of the ambient module. This applies to
finite projective submodules and, over a Noetherian ring, to all finite submodules.
The ambient module need not be finite or separated.
-/

public section

open scoped TensorProduct

namespace AdicCompletion

/-- For a finite projective module, completion agrees with extension of scalars to the
completed ring. This follows by splitting a surjection from a finite free module. -/
theorem ofTensorProduct_bijective_of_finite_projective {R : Type*} [CommRing R] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    Function.Bijective (ofTensorProduct I M) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨g, hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  refine ⟨?_, ofTensorProduct_surjective_of_finite I M⟩
  have hs : Function.Injective (g.baseChange (AdicCompletion I R)) := by
    refine Function.LeftInverse.injective (g := f.baseChange (AdicCompletion I R)) ?_
    intro z
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg, LinearMap.baseChange_id,
      LinearMap.id_apply]
  intro a b hab
  apply hs
  apply (ofTensorProduct_bijective_of_pi_of_fintype I (Fin n)).injective
  have he := ofTensorProduct_naturality I g
  exact (LinearMap.congr_fun he a).symm.trans
    ((congrArg (map I g) hab).trans (LinearMap.congr_fun he b))

end AdicCompletion

namespace Submodule

universe u

variable {R : Type u} {M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (p : Submodule R M) (I : Ideal R)

section

variable [Module.Flat R (AdicCompletion I R)]
  (hp : Function.Bijective (AdicCompletion.ofTensorProduct I p))

/-- If completion is flat and the tensor comparison is bijective on a submodule,
identify its completion with its span after extending scalars. -/
noncomputable def adicCompletionEquivBaseChange
    (h : Function.Bijective (AdicCompletion.ofTensorProduct I p)) :
    AdicCompletion I p ≃ₗ[AdicCompletion I R] p.baseChange (AdicCompletion I R) :=
  (LinearEquiv.ofBijective _ h).symm.trans (toBaseChange.toLinearEquiv _ p)

/-- The comparison sends a completed tensor to its image in the extended submodule. -/
@[simp]
theorem adicCompletionEquivBaseChange_ofTensorProduct (w : AdicCompletion I R ⊗[R] p) :
    p.adicCompletionEquivBaseChange I hp (AdicCompletion.ofTensorProduct I p w) =
      p.toBaseChange (AdicCompletion I R) w := by
  rw [adicCompletionEquivBaseChange, LinearEquiv.trans_apply,
    ← LinearEquiv.ofBijective_apply (hf := hp), LinearEquiv.symm_apply_apply,
    toBaseChange.toLinearEquiv_apply]

@[simp]
theorem coe_adicCompletionEquivBaseChange_of (v : p) :
    (p.adicCompletionEquivBaseChange I hp (AdicCompletion.of I p v) :
      AdicCompletion I R ⊗[R] M) = 1 ⊗ₜ[R] (v : M) := by
  have he := adicCompletionEquivBaseChange_ofTensorProduct p I hp (1 ⊗ₜ[R] v)
  simpa only [AdicCompletion.ofTensorProduct_tmul, one_smul,
    coe_toBaseChange_tmul] using congrArg Subtype.val he

/-- Completing a restricted map agrees with extending the ambient map by scalars. -/
theorem coe_adicCompletionEquivBaseChange_map {q : Submodule R N}
    (hq : Function.Bijective (AdicCompletion.ofTensorProduct I q))
    (f : M →ₗ[R] N) (h : ∀ v ∈ p, f v ∈ q) (z : AdicCompletion I p) :
    (q.adicCompletionEquivBaseChange I hq (AdicCompletion.map I (f.restrict h) z) :
      AdicCompletion I R ⊗[R] N) =
      f.baseChange (AdicCompletion I R) (p.adicCompletionEquivBaseChange I hp z) := by
  obtain ⟨w, rfl⟩ := hp.surjective z
  have hn := LinearMap.congr_fun (AdicCompletion.ofTensorProduct_naturality I (f.restrict h)) w
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hn
  rw [hn,
    adicCompletionEquivBaseChange_ofTensorProduct, adicCompletionEquivBaseChange_ofTensorProduct]
  clear hn
  induction w with
  | add a b ha hb => simp [ha, hb]
  | tmul a b =>
    simp

end

/-- Over a Noetherian ring the comparison holds for every finite submodule. -/
noncomputable abbrev adicCompletionEquivBaseChangeOfFiniteNoetherian
    {P : Type u} [AddCommGroup P] [Module R P]
    (q : Submodule R P) (J : Ideal R) [IsNoetherianRing R] [Module.Finite R q] :=
  q.adicCompletionEquivBaseChange J
    (AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian J q)

end Submodule
