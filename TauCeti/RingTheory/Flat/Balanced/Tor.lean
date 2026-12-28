/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.RingTheory.Flat.Balanced.Lambek

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Shrink
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Tor
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.LongExact
import TauCeti.LinearAlgebra.TensorProduct.Balanced.SingleObj
import TauCeti.RingTheory.Flat.Balanced.Closure
import TauCeti.RingTheory.Flat.Balanced.SingleObj

/-!
# Tensor and `Tor` tests for flat modules over a ring

For a left module `M` over a ring `A`, the following are equivalent
(`TauCeti.Module.balancedFlat_tfae`):

1. `M` is flat (`TauCeti.Module.BalancedFlat A M`): `I ⊗_A M → A ⊗_A M` is injective for every
   finitely generated right ideal `I`;
2. `I ⊗_A M → A ⊗_A M` is injective for every right ideal `I`;
3. `- ⊗_A M` preserves injectivity of maps of right modules;
4. `Tor_1^A(N, M) = 0` for every right module `N`;
5. `Tor_1^A(A ⧸ I, M) = 0` for every finitely generated right ideal `I`;
6. (Lambek) the character module `Hom_ℤ(M, ℚ ⧸ ℤ)` is an injective right module.

A flat module also has `Tor_{n+1}^A(N, M) = 0` for all `n`
(`TauCeti.Module.BalancedFlat.isZero_balancedTor_succ`). The implication (1) ⇒ (3) holds for
modules in any universes (`TauCeti.Module.BalancedFlat.injective_rTensor`), as does its counterpart
for `M ⊗_A -` with `M` a flat right module (`TauCeti.Module.BalancedFlat.injective_lTensor`). The
cyclic test (5) ⇒ (1) holds in every module universe `v` with `A` small in `v`, testing against
`Shrink.{v} (A ⧸ I)` (`TauCeti.Module.balancedFlat_of_isZero_balancedTor_one_shrink_quotient`). The
`Tor` statements hold for `BalancedTor R A` over any commutative ring `R` with `A` an `R`-algebra,
since the vanishing of `BalancedTor R A` does not depend on `R`.

Everything is deduced from the corresponding statements for modules over the one-object category
`SingleObj Aᵐᵒᵖ` (`TauCeti.ModCat.flat_tfae`), through the identification of flatness
(`TauCeti.Module.balancedFlat_iff_flat_singleObj`), of tensor products
(`ModuleCat.mono_tensor_map_app_iff_injective_rTensor`), of `Tor`
(`TauCeti.isZero_balancedTor_obj_obj_iff`), and of character modules
(`TauCeti.Module.balancedFlat_iff_injective_characterModule`).

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  (4.9) and (4.12), pp. 125–126.
* J. Lambek, *A module is flat if and only if its character module is injective*, Canad. Math. Bull.
  7 (1964), 237–243, Theorem, p. 239.
-/

public section

open CategoryTheory Limits CharacterModule TauCeti BalancedTensorProduct
open scoped SmallModel

universe v v₁ v₂ v₃ u

namespace TauCeti.Module

variable {A : Type u} [Ring A]

/-- `TauCeti.Module.BalancedFlat.injective_rTensor` when `A` is small in the common universe of the
modules, where `Tor` over `A` is available. -/
private theorem injective_rTensor_of_small [Small.{v} A] {M P Q : Type v} [AddCommGroup M]
    [Module A M] [BalancedFlat A M] [AddCommGroup P] [Module Aᵐᵒᵖ P] [AddCommGroup Q]
    [Module Aᵐᵒᵖ Q] {i : P →ₗ[Aᵐᵒᵖ] Q} (hi : Function.Injective i) :
    Function.Injective (rTensor ℤ M i) := by
  have : Mono (ModuleCat.ofHom i) := (ModuleCat.mono_iff_injective _).mpr hi
  have := (balancedFlat_iff_flat_smallModel (.of A M)).mp ‹BalancedFlat A M›
  -- The cokernel of `i` has vanishing `Tor₁` against `M`.
  have hS := (ShortComplex.ShortExact.mk (S := ShortComplex.mk (ModuleCat.ofHom i)
    (cokernel.π (ModuleCat.ofHom i)) (by simp)) (ShortComplex.exact_cokernel _)).map_of_exact
      (moduleCatMulOppositeEquivModCatOp A).functor
  exact (ModuleCat.mono_tensor_map_app_iff_injective_rTensor (ModuleCat.ofHom i) (.of A M)).mp <|
    hS.mono_tensor_map_app_of_isZero_tor_one _ <|
      (isZero_balancedTor_obj_obj_iff ℤ A 1 _ (.of A M)).mp <|
        (isZero_balancedTor_obj_obj_iff_smallModel ℤ A 1 _ (.of A M)).mpr
          (ModCat.Flat.isZero_tor_one _)

/-- Tensoring with a flat left module preserves injectivity of maps of right modules. The modules
may lie in any universes. -/
theorem BalancedFlat.injective_rTensor {M : Type v₃} [AddCommGroup M] [Module A M]
    [BalancedFlat A M] {P : Type v₁} {Q : Type v₂} [AddCommGroup P] [Module Aᵐᵒᵖ P]
    [AddCommGroup Q] [Module Aᵐᵒᵖ Q] {i : P →ₗ[Aᵐᵒᵖ] Q} (hi : Function.Injective i) :
    Function.Injective (rTensor ℤ M i) := by
  -- Lift the modules to the universe `max u v₁ v₂ v₃`, in which `A` is small.
  have := small_max.{max v₁ v₂ v₃} A
  exact (rTensor_ulift_injective_iff.{max u v₁ v₂ v₃} i).mp <| injective_rTensor_of_small <|
    ULift.moduleEquiv.symm.injective.comp (hi.comp ULift.moduleEquiv.injective)

/-- Reversing the factors of a balanced tensor product, along a map `u : A → B` through which the
right and left actions of `A` on `M` and `P` are left and right actions of `B`. -/
private theorem exists_addMonoidHom_tmul_eq_tmul {B : Type*} [Ring B] {M : Type v₁} {P : Type v₂}
    [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module B M] [AddCommGroup P] [Module A P] [Module Bᵐᵒᵖ P]
    (u : A → B) (hM : ∀ (a : A) (m : M), MulOpposite.op a • m = u a • m)
    (hP : ∀ (a : A) (x : P), a • x = MulOpposite.op (u a) • x) :
    ∃ σ : BalancedTensorProduct ℤ A M P →+ BalancedTensorProduct ℤ B P M,
      ∀ m x, σ (tmul ℤ A m x) = tmul ℤ B x m :=
  let f : M →+ P →+ BalancedTensorProduct ℤ B P M :=
    .mk' (fun m ↦ .mk' (fun x ↦ tmul ℤ B x m) fun x y ↦ add_tmul ℤ B x y m) fun m m' ↦
      AddMonoidHom.ext fun x ↦ tmul_add ℤ B x m m'
  ⟨liftAddHom f fun a m x ↦ by
    change tmul ℤ B x (MulOpposite.op a • m) = tmul ℤ B (a • x) m
    rw [hM, hP, balance], fun m x ↦ liftAddHom_tmul f _ m x⟩

/-- Tensoring with a flat right module preserves injectivity of maps of left modules. The modules
may lie in any universes. -/
theorem BalancedFlat.injective_lTensor {M : Type v₃} [AddCommGroup M] [Module Aᵐᵒᵖ M]
    [BalancedFlat Aᵐᵒᵖ M] {P : Type v₁} {Q : Type v₂} [AddCommGroup P] [Module A P]
    [AddCommGroup Q] [Module A Q] {i : P →ₗ[A] Q} (hi : Function.Injective i) :
    Function.Injective (lTensor ℤ M i) := by
  -- Reversing the factors turns `M ⊗_A i` into `i ⊗_{Aᵐᵒᵖ} M`, for the right `Aᵐᵒᵖ`-modules
  -- `P` and `Q`.
  let : Module Aᵐᵒᵖᵐᵒᵖ P := Module.compHom P (RingEquiv.opOp A).symm.toRingHom
  let : Module Aᵐᵒᵖᵐᵒᵖ Q := Module.compHom Q (RingEquiv.opOp A).symm.toRingHom
  let i' : P →ₗ[Aᵐᵒᵖᵐᵒᵖ] Q := { i with map_smul' := fun a x ↦ i.map_smul a.unop.unop x }
  obtain ⟨σP, hσP⟩ := exists_addMonoidHom_tmul_eq_tmul (B := Aᵐᵒᵖ) (M := M) (P := P) .op
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  obtain ⟨σQ, hσQ⟩ := exists_addMonoidHom_tmul_eq_tmul (B := Aᵐᵒᵖ) (M := M) (P := Q) .op
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  obtain ⟨τ, hτ⟩ := exists_addMonoidHom_tmul_eq_tmul (A := Aᵐᵒᵖ) (B := A) (M := P) (P := M)
    MulOpposite.unop (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  have hσ (z) : σQ (lTensor ℤ M i z) = rTensor ℤ M i' (σP z) := by
    induction z using induction_on with
    | ht m x => rw [lTensor_tmul, hσP, hσQ, rTensor_tmul]; rfl
    | ha y z hy hz => simp only [map_add, hy, hz]
  have hτσ (z) : τ (σP z) = z := by
    induction z using induction_on with
    | ht m x => rw [hσP, hτ]
    | ha y z hy hz => simp only [map_add, hy, hz]
  have h : Function.Injective fun z ↦ rTensor ℤ M i' (σP z) :=
    (BalancedFlat.injective_rTensor (i := i') hi).comp (Function.LeftInverse.injective hτσ)
  exact .of_comp (f := σQ) (by simpa only [Function.comp_def, hσ] using h)

variable {M : Type u} [AddCommGroup M] [Module A M]

variable (R : Type*) [CommRing R] [Algebra R A]

/-- The higher `Tor` groups against a flat left module vanish. -/
theorem BalancedFlat.isZero_balancedTor_succ [BalancedFlat A M] (n : ℕ)
    (N : ModuleCat.{u} Aᵐᵒᵖ) : IsZero (((BalancedTor R A (n + 1)).obj N).obj (.of A M)) := by
  have := balancedFlat_iff_flat_singleObj.mp ‹BalancedFlat A M›
  exact (isZero_balancedTor_obj_obj_iff R A (n + 1) N _).mpr (ModCat.Flat.isZero_tor_succ n _)

/-- A left module `N` in any universe `v` in which `A` is small is flat as soon as
`Tor_1(A ⧸ I, N)` vanishes for every finitely generated right ideal `I`, the quotient being
shrunk to `v`. -/
theorem balancedFlat_of_isZero_balancedTor_one_shrink_quotient [Small.{v} A] {N : Type v}
    [AddCommGroup N] [Module A N]
    (h : ∀ I : Submodule Aᵐᵒᵖ A, I.FG →
      IsZero (((BalancedTor R A 1).obj (.of Aᵐᵒᵖ (Shrink.{v} (A ⧸ I)))).obj (.of A N))) :
    BalancedFlat A N := by
  refine ⟨fun I hI ↦ ?_⟩
  let eI := Shrink.linearEquiv.{v} Aᵐᵒᵖ I
  let eA := Shrink.linearEquiv.{v} Aᵐᵒᵖ A
  let eQ := Shrink.linearEquiv.{v} Aᵐᵒᵖ (A ⧸ I)
  -- The short exact sequence `I → A → A ⧸ I`, shrunk to the universe `v`.
  let f := eA.symm.toLinearMap ∘ₗ I.subtype ∘ₗ eI.toLinearMap
  let g := eQ.symm.toLinearMap ∘ₗ I.mkQ ∘ₗ eA.toLinearMap
  have hfg : Function.Exact f g := Function.Exact.of_ladder_linearEquiv_of_exact (e₁ := eI.symm)
    (e₂ := eA.symm) (e₃ := eQ.symm) (by ext; simp [f]) (by ext; simp [g])
    (LinearMap.exact_subtype_mkQ I)
  have hS := (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero f g (LinearMap.ext hfg.apply_apply_eq_zero)) hfg
    (eA.symm.injective.comp (I.injective_subtype.comp eI.injective))
    (eQ.symm.surjective.comp (I.mkQ_surjective.comp eA.surjective))).map_of_exact
      (moduleCatMulOppositeEquivModCatOp A).functor
  have hf := (ModuleCat.mono_tensor_map_app_iff_injective_rTensor (ModuleCat.ofHom f)
    (.of A N)).mp (hS.mono_tensor_map_app_of_isZero_tor_one _
      ((isZero_balancedTor_obj_obj_iff R A 1 _ _).mp (h I hI)))
  have hcomp : rTensor ℤ N I.subtype = rTensor ℤ N eA.toLinearMap ∘ₗ rTensor ℤ N f ∘ₗ
      rTensor ℤ N eI.symm.toLinearMap :=
    hom_ext fun _ _ ↦ by simp [f]
  rw [hcomp]
  exact (rTensor_injective eA).comp (hf.comp (rTensor_injective eI.symm))

/-- A left module `M` is flat as soon as `Tor_1(A ⧸ I, M)` vanishes for every finitely generated
right ideal `I`. -/
theorem balancedFlat_of_isZero_balancedTor_one_quotient
    (h : ∀ I : Submodule Aᵐᵒᵖ A, I.FG →
      IsZero (((BalancedTor R A 1).obj (.of Aᵐᵒᵖ (A ⧸ I))).obj (.of A M))) :
    BalancedFlat A M :=
  balancedFlat_of_isZero_balancedTor_one_shrink_quotient R fun I hI ↦ (h I hI).of_iso
    (((BalancedTor R A 1).mapIso (Shrink.linearEquiv.{u} Aᵐᵒᵖ (A ⧸ I)).toModuleIso).app _)

/-- A left module is flat if and only if `Tor_1` against it vanishes. -/
theorem balancedFlat_iff_forall_isZero_balancedTor_one :
    BalancedFlat A M ↔
      ∀ N : ModuleCat.{u} Aᵐᵒᵖ, IsZero (((BalancedTor R A 1).obj N).obj (.of A M)) :=
  ⟨fun _ N ↦ BalancedFlat.isZero_balancedTor_succ R 0 N,
    fun h ↦ balancedFlat_of_isZero_balancedTor_one_quotient R fun _ _ ↦ h _⟩

variable (M) in
/-- **Flatness tests over a ring.** A left `A`-module `M` is flat if and only if `- ⊗_A M` is
injective on all right ideals, if and only if it preserves injective maps, if and only if
`Tor_1(-, M)` vanishes, if and only if `Tor_1(A ⧸ I, M)` vanishes for finitely generated right
ideals `I`, if and only if (Lambek) its character module is injective. -/
theorem balancedFlat_tfae : List.TFAE
    [BalancedFlat A M,
      ∀ I : Submodule Aᵐᵒᵖ A, Function.Injective (rTensor ℤ M I.subtype),
      ∀ ⦃P Q : Type u⦄ [AddCommGroup P] [Module Aᵐᵒᵖ P] [AddCommGroup Q] [Module Aᵐᵒᵖ Q]
        (i : P →ₗ[Aᵐᵒᵖ] Q), Function.Injective i → Function.Injective (rTensor ℤ M i),
      ∀ N : ModuleCat.{u} Aᵐᵒᵖ, IsZero (((BalancedTor ℤ A 1).obj N).obj (.of A M)),
      ∀ I : Submodule Aᵐᵒᵖ A, I.FG →
        IsZero (((BalancedTor ℤ A 1).obj (.of Aᵐᵒᵖ (A ⧸ I))).obj (.of A M)),
      _root_.Module.Injective Aᵐᵒᵖ (CharacterModule M)] := by
  tfae_have 1 → 3 := fun _ _ _ _ _ _ _ _ hi ↦ BalancedFlat.injective_rTensor hi
  tfae_have 3 → 2 := fun h I ↦ h I.subtype I.injective_subtype
  tfae_have 2 → 1 := fun h ↦ ⟨fun I _ ↦ h I⟩
  tfae_have 1 ↔ 4 := balancedFlat_iff_forall_isZero_balancedTor_one ℤ
  tfae_have 4 → 5 := fun h _ _ ↦ h _
  tfae_have 5 → 1 := balancedFlat_of_isZero_balancedTor_one_quotient ℤ
  tfae_have 1 ↔ 6 := balancedFlat_iff_injective_characterModule M
  tfae_finish

end TauCeti.Module
