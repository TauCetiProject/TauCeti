/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.RingTheory.Localization.IntegerMultiple

/-!
# Principal-ideal separation in finite domain extensions

Using fraction-field base change and common denominators,
`exists_injective_linearMap_of_finiteExtension` embeds a finite domain extension in a finite
free module. The coordinate embedding gives `separated_of_finiteExtension`, the transfer of
principal-ideal separation used in Habiro, proof of Theorem 5.2.
-/

public section

namespace TauCeti.CycloCompletion

variable {R B : Type*} [CommRing R] [CommRing B] [IsDomain B] [Algebra R B]
  [Module.Finite R B]

/-- An injective finite extension of domains embeds linearly in a finite free module of positive
rank over the base ring. -/
theorem exists_injective_linearMap_of_finiteExtension
    (hinj : Function.Injective (algebraMap R B)) :
    ∃ r : ℕ, 0 < r ∧ ∃ f : B →ₗ[R] (Fin r → R), Function.Injective f := by
  classical
  have : IsDomain R := hinj.isDomain (algebraMap R B)
  have : Module.IsTorsionFree R B := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  let K := FractionRing R
  let V := TensorProduct R K B
  let j : B →ₗ[R] V := TensorProduct.mk R K B 1
  have hj : Function.Injective j := Module.IsTorsionFree.mk_one_injective_of_isFractionRing K
  have : Nontrivial V := hj.nontrivial
  let r := Module.finrank K V
  have hr : 0 < r := Module.finrank_pos
  let e : V ≃ₗ[K] (Fin r → K) := (Module.finBasis K V).equivFun
  let g : B →ₗ[R] (Fin r → K) := (e.toLinearMap.restrictScalars R).comp j
  have hg : Function.Injective g := e.injective.comp hj
  obtain ⟨d, φ, hφ⟩ :=
    LinearMap.exists_algebraMap_apply_eq_smul (P := nonZeroDivisors R)
      (fun i : Fin r ↦ (LinearMap.proj i).comp g) (IsFractionRing.injective R K)
  refine ⟨r, hr, LinearMap.pi φ, fun x y hxy ↦ hg (funext fun i ↦ ?_)⟩
  have heq : algebraMap R K (φ i x) = algebraMap R K (φ i y) :=
    congrArg (fun v : Fin r → R ↦ algebraMap R K (v i)) hxy
  rw [hφ i x, hφ i y] at heq
  apply (IsLocalization.map_units K d).mul_left_cancel
  simpa only [Algebra.smul_def, LinearMap.comp_apply, LinearMap.proj_apply] using heq

/-- If the only element of `R` divisible by every power of `c` is zero, the same holds
for the image of `c` in an injective finite domain extension `B`. -/
theorem separated_of_finiteExtension (hinj : Function.Injective (algebraMap R B)) {c : R}
    (hc : ∀ a : R, (∀ n : ℕ, c ^ n ∣ a) → a = 0) :
    ∀ b : B, (∀ n : ℕ, (algebraMap R B c) ^ n ∣ b) → b = 0 := by
  obtain ⟨r, -, f, hf⟩ := exists_injective_linearMap_of_finiteExtension hinj
  intro b hb
  apply hf
  rw [map_zero]
  ext i
  apply hc
  intro n
  obtain ⟨a, ha⟩ := hb n
  have hba : b = c ^ n • a := by
    simpa only [Algebra.smul_def, map_pow] using ha
  exact ⟨f a i, by rw [hba, map_smul]; rfl⟩

end TauCeti.CycloCompletion
