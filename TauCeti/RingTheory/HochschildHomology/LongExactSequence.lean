/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.RingTheory.HochschildHomology.Functoriality
public import TauCeti.LinearAlgebra.PiTensorProduct.Flat
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The long exact sequence of Hochschild homology in the coefficients

Let `A` be an algebra over a commutative ring `k` and `0 → M₁ → M₂ → M₃ → 0` a short exact sequence
of `A`-bimodules, given by bimodule homomorphisms `f : M₁ →ₗ[k] M₂` and `g : M₂ →ₗ[k] M₃`. In
degree `n` the induced sequence of Hochschild chains is

`0 → M₁ ⊗[k] A^{⊗n} → M₂ ⊗[k] A^{⊗n} → M₃ ⊗[k] A^{⊗n} → 0`,

the given sequence tensored on the right with `A^{⊗n}`. It is always exact at the middle and on
the right, by right exactness of the tensor product, and it is exact on the left when `A` is flat
over `k` (then so is `A^{⊗n}`, `Module.Flat.piTensorProduct`) or when the sequence of coefficients
splits `k`-linearly. Under either hypothesis the sequence of Hochschild chain complexes
`0 → C•(A, M₁) → C•(A, M₂) → C•(A, M₃) → 0` is short exact, and the homology sequence of a short
exact sequence of complexes gives the long exact sequence

`⋯ → HHₙ₊₁(A, M₃) → HHₙ(A, M₁) → HHₙ(A, M₂) → HHₙ(A, M₃) → HHₙ₋₁(A, M₁) → ⋯`,

whose connecting maps are natural in morphisms of short exact sequences of bimodules.

Without either hypothesis the conclusion fails: over `k = ℤ`, for the non-flat algebra
`A = ℤ[ε]/(ε², 2ε)` and the sequence `0 → ℤ → ℤ → ℤ/2 → 0` (multiplication by `2`, with `ε` acting
by zero), the map `C₁(A, ℤ) → C₁(A, ℤ)` sends `1 ⊗ ε ≠ 0` to `1 ⊗ 2ε = 0`.

## Main definitions

* `TauCeti.hochschildChainComplexShortComplex`: the short complex
  `C•(A, M₁) ⟶ C•(A, M₂) ⟶ C•(A, M₃)` of Hochschild chain complexes.
* `TauCeti.hochschildHomologyδ`: the connecting map `HHₙ₊₁(A, M₃) → HHₙ(A, M₁)`.

## Main results

* `TauCeti.hochschildChainComplexShortComplex_shortExact_of_flat`,
  `TauCeti.hochschildChainComplexShortComplex_shortExact_of_comp_eq_id`: the sequence of chain
  complexes is short exact when `A` is flat over `k`, or when `f` has a `k`-linear retraction.
* `TauCeti.exact_hochschildHomologyMap_hochschildHomologyMap`,
  `TauCeti.exact_hochschildHomologyMap_hochschildHomologyδ`,
  `TauCeti.exact_hochschildHomologyδ_hochschildHomologyMap`: exactness of the long exact sequence
  at its three kinds of terms.
* `TauCeti.hochschildHomologyδ_naturality`: naturality of the connecting maps.
* `TauCeti.hochschildHomologyδ_def`: the connecting map is that of the homology sequence of the
  short exact sequence of chain complexes, so Mathlib's description of it applies.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Chapter IX.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.1.
-/

public section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

variable {k A M₁ M₂ M₃ : Type u} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M₁] [Module k M₁] [Module A M₁] [Module Aᵐᵒᵖ M₁] [IsScalarTower k A M₁]
  [IsScalarTower k Aᵐᵒᵖ M₁] [SMulCommClass A Aᵐᵒᵖ M₁]
  [AddCommGroup M₂] [Module k M₂] [Module A M₂] [Module Aᵐᵒᵖ M₂] [IsScalarTower k A M₂]
  [IsScalarTower k Aᵐᵒᵖ M₂] [SMulCommClass A Aᵐᵒᵖ M₂]
  [AddCommGroup M₃] [Module k M₃] [Module A M₃] [Module Aᵐᵒᵖ M₃] [IsScalarTower k A M₃]
  [IsScalarTower k Aᵐᵒᵖ M₃] [SMulCommClass A Aᵐᵒᵖ M₃]

/-! ### The short exact sequence of chain complexes -/

section ShortComplex

variable (f : M₁ →ₗ[k] M₂) (g : M₂ →ₗ[k] M₃)
  (hlf : ∀ (a : A) (m : M₁), f (a • m) = a • f m)
  (hrf : ∀ (a : A) (m : M₁), f (op a • m) = op a • f m)
  (hlg : ∀ (a : A) (m : M₂), g (a • m) = a • g m)
  (hrg : ∀ (a : A) (m : M₂), g (op a • m) = op a • g m)

/-- The short complex `C•(A, M₁) ⟶ C•(A, M₂) ⟶ C•(A, M₃)` of Hochschild chain complexes induced
by bimodule homomorphisms `f : M₁ →ₗ[k] M₂` and `g : M₂ →ₗ[k] M₃` with `g ∘ f = 0`. -/
-- Exposed so that the statements below can identify its terms and maps with the Hochschild chain
-- complexes and chain maps, which `simps` records as `rfl` lemmas.
@[expose, simps] noncomputable def hochschildChainComplexShortComplex (hfg : g ∘ₗ f = 0) :
    ShortComplex (ChainComplex (ModuleCat.{u} k) ℕ) :=
  ShortComplex.mk (hochschildChainComplexMap (AlgHom.id k A) f hlf hrf)
    (hochschildChainComplexMap (AlgHom.id k A) g hlg hrg) <|
    HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| by
      rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f, ModuleCat.hom_comp,
        ModuleCat.hom_zero, hochschildChainComplexMap_id_f_hom, hochschildChainComplexMap_id_f_hom]
      exact (LinearMap.rTensor_comp ..).symm.trans
        ((congrArg (LinearMap.rTensor _) hfg).trans (LinearMap.rTensor_zero ..))

variable {f g}

/-- The sequence of chain complexes is short exact as soon as `f ⊗ A^{⊗n}` is injective for every
`n`: right exactness of the tensor product gives the rest. -/
private theorem hochschildChainComplexShortComplex_shortExact_of_injective
    (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hf : ∀ n : ℕ, Function.Injective (f.rTensor (⨂[k]^n A))) :
    (hochschildChainComplexShortComplex f g hlf hrf hlg hrg
      hfg.linearMap_comp_eq_zero).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ by
    -- In degree `n` the two maps are `f ⊗ A^{⊗n}` and `g ⊗ A^{⊗n}`.
    have hf' := hochschildChainComplexMap_id_f_hom f hlf hrf n
    have hg' := hochschildChainComplexMap_id_f_hom g hlg hrg n
    refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
    · have h := rTensor_exact (⨂[k]^n A) hfg hg
      rw [← hf', ← hg'] at h
      exact h
    · have h := hf n
      rw [← hf'] at h
      exact h
    · have h := LinearMap.rTensor_surjective (⨂[k]^n A) hg
      rw [← hg'] at h
      exact h

/-- If `A` is flat over `k`, a short exact sequence `0 → M₁ → M₂ → M₃ → 0` of bimodules induces a
short exact sequence `0 → C•(A, M₁) → C•(A, M₂) → C•(A, M₃) → 0` of Hochschild chain complexes. -/
theorem hochschildChainComplexShortComplex_shortExact_of_flat [Module.Flat k A]
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (hochschildChainComplexShortComplex f g hlf hrf hlg hrg
      hfg.linearMap_comp_eq_zero).ShortExact :=
  hochschildChainComplexShortComplex_shortExact_of_injective hlf hrf hlg hrg hfg hg fun _ ↦
    Module.Flat.rTensor_preserves_injective_linearMap f hf

/-- A short exact sequence `0 → M₁ → M₂ → M₃ → 0` of bimodules that splits `k`-linearly, `f` having
a `k`-linear retraction `s`, induces a short exact sequence
`0 → C•(A, M₁) → C•(A, M₂) → C•(A, M₃) → 0` of Hochschild chain complexes, whatever `A` is. -/
theorem hochschildChainComplexShortComplex_shortExact_of_comp_eq_id (s : M₂ →ₗ[k] M₁)
    (hs : s ∘ₗ f = LinearMap.id) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (hochschildChainComplexShortComplex f g hlf hrf hlg hrg
      hfg.linearMap_comp_eq_zero).ShortExact :=
  hochschildChainComplexShortComplex_shortExact_of_injective hlf hrf hlg hrg hfg hg fun n ↦
    Function.LeftInverse.injective (g := s.rTensor (⨂[k]^n A)) fun x ↦ by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hs, LinearMap.rTensor_id,
        LinearMap.id_apply]

end ShortComplex

/-! ### The long exact sequence -/

section LongExactSequence

variable {f : M₁ →ₗ[k] M₂} {g : M₂ →ₗ[k] M₃}
  {hlf : ∀ (a : A) (m : M₁), f (a • m) = a • f m}
  {hrf : ∀ (a : A) (m : M₁), f (op a • m) = op a • f m}
  {hlg : ∀ (a : A) (m : M₂), g (a • m) = a • g m}
  {hrg : ∀ (a : A) (m : M₂), g (op a • m) = op a • g m} {hfg : g ∘ₗ f = 0}
  (hS : (hochschildChainComplexShortComplex f g hlf hrf hlg hrg hfg).ShortExact)

/-- The connecting map `HHₙ₊₁(A, M₃) → HHₙ(A, M₁)` of the long exact sequence of Hochschild
homology attached to a short exact sequence `0 → M₁ → M₂ → M₃ → 0` of bimodules whose sequence of
Hochschild chain complexes is short exact. -/
noncomputable def hochschildHomologyδ (n : ℕ) :
    hochschildHomology k A M₃ (n + 1) →ₗ[k] hochschildHomology k A M₁ n :=
  (hS.δ (n + 1) n rfl).hom

/-- The connecting map is the connecting map of the homology sequence of the short exact sequence
of chain complexes. -/
theorem hochschildHomologyδ_def (n : ℕ) : hochschildHomologyδ hS n = (hS.δ (n + 1) n rfl).hom :=
  (rfl)

include hS in
/-- Exactness of `HHₙ(A, M₁) → HHₙ(A, M₂) → HHₙ(A, M₃)`. -/
theorem exact_hochschildHomologyMap_hochschildHomologyMap (n : ℕ) :
    Function.Exact (hochschildHomologyMap (AlgHom.id k A) f hlf hrf n)
      (hochschildHomologyMap (AlgHom.id k A) g hlg hrg n) := by
  rw [hochschildHomologyMap_def (AlgHom.id k A) f hlf hrf n,
    hochschildHomologyMap_def (AlgHom.id k A) g hlg hrg n]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS.homology_exact₂ n)

/-- Exactness of `HHₙ₊₁(A, M₂) → HHₙ₊₁(A, M₃) → HHₙ(A, M₁)`. -/
theorem exact_hochschildHomologyMap_hochschildHomologyδ (n : ℕ) :
    Function.Exact (hochschildHomologyMap (AlgHom.id k A) g hlg hrg (n + 1))
      (hochschildHomologyδ hS n) := by
  rw [hochschildHomologyMap_def (AlgHom.id k A) g hlg hrg (n + 1)]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (hS.homology_exact₃ (n + 1) n rfl)

/-- Exactness of `HHₙ₊₁(A, M₃) → HHₙ(A, M₁) → HHₙ(A, M₂)`. -/
theorem exact_hochschildHomologyδ_hochschildHomologyMap (n : ℕ) :
    Function.Exact (hochschildHomologyδ hS n)
      (hochschildHomologyMap (AlgHom.id k A) f hlf hrf n) := by
  rw [hochschildHomologyMap_def (AlgHom.id k A) f hlf hrf n]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (hS.homology_exact₁ (n + 1) n rfl)

variable {N₁ N₂ N₃ : Type u}
  [AddCommGroup N₁] [Module k N₁] [Module A N₁] [Module Aᵐᵒᵖ N₁] [IsScalarTower k A N₁]
  [IsScalarTower k Aᵐᵒᵖ N₁] [SMulCommClass A Aᵐᵒᵖ N₁]
  [AddCommGroup N₂] [Module k N₂] [Module A N₂] [Module Aᵐᵒᵖ N₂] [IsScalarTower k A N₂]
  [IsScalarTower k Aᵐᵒᵖ N₂] [SMulCommClass A Aᵐᵒᵖ N₂]
  [AddCommGroup N₃] [Module k N₃] [Module A N₃] [Module Aᵐᵒᵖ N₃] [IsScalarTower k A N₃]
  [IsScalarTower k Aᵐᵒᵖ N₃] [SMulCommClass A Aᵐᵒᵖ N₃]
  {f' : N₁ →ₗ[k] N₂} {g' : N₂ →ₗ[k] N₃}
  {hlf' : ∀ (a : A) (m : N₁), f' (a • m) = a • f' m}
  {hrf' : ∀ (a : A) (m : N₁), f' (op a • m) = op a • f' m}
  {hlg' : ∀ (a : A) (m : N₂), g' (a • m) = a • g' m}
  {hrg' : ∀ (a : A) (m : N₂), g' (op a • m) = op a • g' m} {hfg' : g' ∘ₗ f' = 0}
  (hS' : (hochschildChainComplexShortComplex f' g' hlf' hrf' hlg' hrg' hfg').ShortExact)

/-- The connecting maps are natural: a morphism `(α₁, α₂, α₃)` from the short exact sequence
`0 → M₁ → M₂ → M₃ → 0` to `0 → N₁ → N₂ → N₃ → 0` of bimodules gives
`HH(α₁) ∘ δ = δ' ∘ HH(α₃)`. -/
theorem hochschildHomologyδ_naturality (α₁ : M₁ →ₗ[k] N₁) (α₂ : M₂ →ₗ[k] N₂)
    (α₃ : M₃ →ₗ[k] N₃) (hl₁ : ∀ (a : A) (m : M₁), α₁ (a • m) = a • α₁ m)
    (hr₁ : ∀ (a : A) (m : M₁), α₁ (op a • m) = op a • α₁ m)
    (hl₂ : ∀ (a : A) (m : M₂), α₂ (a • m) = a • α₂ m)
    (hr₂ : ∀ (a : A) (m : M₂), α₂ (op a • m) = op a • α₂ m)
    (hl₃ : ∀ (a : A) (m : M₃), α₃ (a • m) = a • α₃ m)
    (hr₃ : ∀ (a : A) (m : M₃), α₃ (op a • m) = op a • α₃ m)
    (h₁₂ : α₂ ∘ₗ f = f' ∘ₗ α₁) (h₂₃ : α₃ ∘ₗ g = g' ∘ₗ α₂) (n : ℕ) :
    hochschildHomologyMap (AlgHom.id k A) α₁ hl₁ hr₁ n ∘ₗ hochschildHomologyδ hS n =
      hochschildHomologyδ hS' n ∘ₗ hochschildHomologyMap (AlgHom.id k A) α₃ hl₃ hr₃ (n + 1) := by
  -- The three chain maps form a morphism of short complexes of chain complexes, whose
  -- connecting maps are natural.
  let φ : hochschildChainComplexShortComplex f g hlf hrf hlg hrg hfg ⟶
      hochschildChainComplexShortComplex f' g' hlf' hrf' hlg' hrg' hfg' :=
    { τ₁ := hochschildChainComplexMap (AlgHom.id k A) α₁ hl₁ hr₁
      τ₂ := hochschildChainComplexMap (AlgHom.id k A) α₂ hl₂ hr₂
      τ₃ := hochschildChainComplexMap (AlgHom.id k A) α₃ hl₃ hr₃
      comm₁₂ := by
        -- Both composites are the map induced by the common composite `α₂ ∘ f = f' ∘ α₁`.
        refine (hochschildChainComplexMap_comp _ _ f' α₁ hlf' hrf' hl₁ hr₁
          (fun a m ↦ by simp [hl₁, hlf']) (fun a m ↦ by simp [hr₁, hrf'])).symm.trans
          (Eq.trans ?_ (hochschildChainComplexMap_comp _ _ α₂ f hl₂ hr₂ hlf hrf
            (fun a m ↦ by simp [hl₂, hlf]) (fun a m ↦ by simp [hr₂, hrf])))
        congr 1
        exact h₁₂.symm
      comm₂₃ := by
        refine (hochschildChainComplexMap_comp _ _ g' α₂ hlg' hrg' hl₂ hr₂
          (fun a m ↦ by simp [hl₂, hlg']) (fun a m ↦ by simp [hr₂, hrg'])).symm.trans
          (Eq.trans ?_ (hochschildChainComplexMap_comp _ _ α₃ g hl₃ hr₃ hlg hrg
            (fun a m ↦ by simp [hl₃, hlg]) (fun a m ↦ by simp [hr₃, hrg])))
        congr 1
        exact h₂₃.symm }
  rw [hochschildHomologyMap_def (AlgHom.id k A) α₁ hl₁ hr₁ n,
    hochschildHomologyMap_def (AlgHom.id k A) α₃ hl₃ hr₃ (n + 1)]
  exact congrArg ModuleCat.Hom.hom
    (HomologicalComplex.HomologySequence.δ_naturality φ hS hS' (n + 1) n rfl)

end LongExactSequence

end TauCeti
