/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.Flat.Basic

/-!
# Completing finite submodules

Over a Noetherian ring, the adic completion of a finite submodule embeds into the scalar
extension of the ambient module to the completed ring. The ambient module need not be
finite or separated.
-/

public section

open scoped TensorProduct

namespace Submodule

universe u

variable {R M N : Type u} [CommRing R] [IsNoetherianRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (p : Submodule R M) [Module.Finite R p] (I : Ideal R)

/-- Identify the completed submodule with its span after extending scalars. -/
noncomputable def adicCompletionEquivBaseChange :
    AdicCompletion I p ≃ₗ[AdicCompletion I R] p.baseChange (AdicCompletion I R) :=
  (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I p).symm.trans
    (toBaseChange.toLinearEquiv _ p)

/-- The comparison sends a completed tensor to its image in the extended submodule. -/
@[simp]
theorem adicCompletionEquivBaseChange_ofTensorProduct (w : AdicCompletion I R ⊗[R] p) :
    p.adicCompletionEquivBaseChange I (AdicCompletion.ofTensorProduct I p w) =
      p.toBaseChange (AdicCompletion I R) w := by
  rw [← AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_apply,
    adicCompletionEquivBaseChange, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    toBaseChange.toLinearEquiv_apply]

@[simp]
theorem coe_adicCompletionEquivBaseChange_of (v : p) :
    (p.adicCompletionEquivBaseChange I (AdicCompletion.of I p v) :
      AdicCompletion I R ⊗[R] M) = 1 ⊗ₜ[R] (v : M) := by
  simp [adicCompletionEquivBaseChange]

/-- Completing a restricted map agrees with extending the ambient map by scalars. -/
theorem coe_adicCompletionEquivBaseChange_map {q : Submodule R N} [Module.Finite R q]
    (f : M →ₗ[R] N) (h : ∀ v ∈ p, f v ∈ q) (z : AdicCompletion I p) :
    (q.adicCompletionEquivBaseChange I (AdicCompletion.map I (f.restrict h) z) :
      AdicCompletion I R ⊗[R] N) =
      f.baseChange (AdicCompletion I R) (p.adicCompletionEquivBaseChange I z) := by
  obtain ⟨w, rfl⟩ :=
    (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I p).surjective z
  have hn := LinearMap.congr_fun (AdicCompletion.ofTensorProduct_naturality I (f.restrict h)) w
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hn
  rw [AdicCompletion.ofTensorProductEquivOfFiniteNoetherian_apply, hn,
    adicCompletionEquivBaseChange_ofTensorProduct, adicCompletionEquivBaseChange_ofTensorProduct]
  clear hn
  induction w with
  | add a b ha hb => simp [ha, hb]
  | tmul a b =>
    simp

end Submodule
