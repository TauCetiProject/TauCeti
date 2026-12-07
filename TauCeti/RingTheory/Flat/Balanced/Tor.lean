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
(`TauCeti.Module.BalancedFlat.isZero_balancedTor_succ`). The cyclic test (5) ⇒ (1) holds in
every module universe `v` with `A` small in `v`, testing against `Shrink.{v} (A ⧸ I)`
(`TauCeti.Module.balancedFlat_of_isZero_balancedTor_one_shrink_quotient`). The `Tor` statements
hold for `BalancedTor R A` over any commutative ring `R` with `A` an `R`-algebra, since the
vanishing of `BalancedTor R A` does not depend on `R`.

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

universe v u

namespace TauCeti.Module

variable {A : Type u} [Ring A] {M : Type u} [AddCommGroup M] [Module A M]

/-- Tensoring with a flat left module preserves injectivity of maps of right modules. -/
theorem BalancedFlat.injective_rTensor [BalancedFlat A M] {P Q : Type u} [AddCommGroup P]
    [Module Aᵐᵒᵖ P] [AddCommGroup Q] [Module Aᵐᵒᵖ Q] {i : P →ₗ[Aᵐᵒᵖ] Q}
    (hi : Function.Injective i) : Function.Injective (rTensor ℤ M i) := by
  have := ModCat.flat_iff_tensor_preservesMonomorphisms.mp
    (balancedFlat_iff_flat_singleObj.mp ‹BalancedFlat A M›)
  have : Mono (ModuleCat.ofHom i) := (ModuleCat.mono_iff_injective _).mpr hi
  exact (ModuleCat.mono_tensor_map_app_iff_injective_rTensor (ModuleCat.ofHom i) (.of A M)).mp
    ((ModCat.tensor.flip.obj _).map_mono
      ((moduleCatMulOppositeEquivModCatOp A).functor.map (ModuleCat.ofHom i)))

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
  have hA : Function.LeftInverse (rTensor ℤ N eA.symm.toLinearMap)
      (rTensor ℤ N eA.toLinearMap) :=
    LinearMap.congr_fun (hom_ext (f := _ ∘ₗ _) (g := LinearMap.id) fun _ _ ↦ by simp)
  have hI' : Function.LeftInverse (rTensor ℤ N eI.toLinearMap)
      (rTensor ℤ N eI.symm.toLinearMap) :=
    LinearMap.congr_fun (hom_ext (f := _ ∘ₗ _) (g := LinearMap.id) fun _ _ ↦ by simp)
  rw [hcomp]
  exact hA.injective.comp (hf.comp hI'.injective)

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
