/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.TensorProduct.Pi
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.LinearAlgebra.Dimension.Localization
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.Ideal.Operations

/-!
# Principal-ideal separation in finite domain extensions

Using fraction-field base change and
`TauCeti.IsFractionRing.exists_injective_linearMap_of_injective`,
`exists_injective_linearMap_of_finiteExtension` embeds a finite domain extension in a finite
free module. With `IsHausdorff.of_injective`, this gives `separated_of_finiteExtension`, the
transfer of principal-ideal separation used in Habiro, proof of Theorem 5.2.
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
  let φ : TensorProduct R B K ≃ₗ[R] TensorProduct R (Fin r → R) K :=
    TensorProduct.comm R B K ≪≫ₗ e.restrictScalars R ≪≫ₗ
      (Algebra.TensorProduct.piScalarRight R R K (Fin r)).symm.toLinearEquiv ≪≫ₗ
      TensorProduct.comm R K (Fin r → R)
  obtain ⟨f, hf⟩ :=
    TauCeti.IsFractionRing.exists_injective_linearMap_of_injective K φ.toLinearMap φ.injective
  exact ⟨r, hr, f, hf⟩

/-- If the only element of `R` divisible by every power of `c` is zero, the same holds
for the image of `c` in an injective finite domain extension `B`. -/
theorem separated_of_finiteExtension (hinj : Function.Injective (algebraMap R B)) {c : R}
    (hc : ∀ a : R, (∀ n : ℕ, c ^ n ∣ a) → a = 0) :
    ∀ b : B, (∀ n : ℕ, (algebraMap R B c) ^ n ∣ b) → b = 0 := by
  obtain ⟨r, -, f, hf⟩ := exists_injective_linearMap_of_finiteExtension hinj
  have : IsHausdorff (Ideal.span {c}) R :=
    ⟨fun a ha ↦ hc a fun n ↦ (Ideal.mem_span_singleton_pow_smul_top_iff c a n).mp
      (SModEq.zero.mp (ha n))⟩
  have hB : IsHausdorff (Ideal.span {c}) B := IsHausdorff.of_injective _ f hf
  exact fun b hb ↦ hB.haus' b fun n ↦ SModEq.zero.mpr
    ((Ideal.mem_span_singleton_pow_smul_top_iff_algebraMap_pow_dvd c n b).mpr (hb n))

end TauCeti.CycloCompletion
