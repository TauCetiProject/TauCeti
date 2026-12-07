/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import TauCeti.RingTheory.HochschildCohomology.Functoriality
public import TauCeti.LinearAlgebra.PiTensorProduct.Projective
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.LinearAlgebra.Multilinear.Exact

/-!
# The long exact sequence of Hochschild cohomology in the coefficients

Let `A` be an algebra over a commutative ring `R` and `0 → M₁ → M₂ → M₃ → 0` a short exact sequence
of `A`-bimodules, given by bimodule homomorphisms `f : M₁ →ₗ[R] M₂` and `g : M₂ →ₗ[R] M₃`. In
degree `n` the induced sequence of Hochschild cochains is

`0 → (Aⁿ →ₘₗ[R] M₁) → (Aⁿ →ₘₗ[R] M₂) → (Aⁿ →ₘₗ[R] M₃) → 0`,

postcomposition with `f` and `g`. Since the cochains are the linear maps out of `A^{⊗n}`, it is
always exact on the left and at the middle (`LinearMap.exact_compMultilinearMap`), and it is exact
on the right when `A` is projective over `R` (then so is `A^{⊗n}`,
`Module.Projective.piTensorProduct`, and cochains lift along `g`,
`LinearMap.compMultilinearMap_surjective`) or when `g` has an `R`-linear section. Under either
hypothesis the sequence of Hochschild cochain complexes
`0 → C^•(A, M₁) → C^•(A, M₂) → C^•(A, M₃) → 0` is short exact, and the homology sequence of a short
exact sequence of complexes gives the long exact sequence

`⋯ → HHⁿ(A, M₁) → HHⁿ(A, M₂) → HHⁿ(A, M₃) → HHⁿ⁺¹(A, M₁) → ⋯`,

whose connecting maps are natural in morphisms of short exact sequences of bimodules.

Without either hypothesis the conclusion fails: over `R = ℤ`, for the non-projective algebra
`A = ℤ[ε]/(ε², 2ε)` and the sequence `0 → ℤ → ℤ → ℤ/2 → 0` (multiplication by `2`, with `ε` acting
by zero), the cochain in `C¹(A, ℤ/2)` sending `ε` to `1` and `1` to `0` does not lift to `C¹(A, ℤ)`,
because every `ℤ`-linear map `A → ℤ` kills the torsion element `ε`.

## Main definitions

* `TauCeti.hochschildBimoduleCochainComplexShortComplex`: the short complex
  `C^•(A, M₁) ⟶ C^•(A, M₂) ⟶ C^•(A, M₃)` of Hochschild cochain complexes.
* `TauCeti.hochschildBimoduleCohomologyδ`: the connecting map `HHⁿ(A, M₃) → HHⁿ⁺¹(A, M₁)`.

## Main results

* `TauCeti.hochschildBimoduleCochainComplexShortComplex_shortExact_of_projective`,
  `TauCeti.hochschildBimoduleCochainComplexShortComplex_shortExact_of_comp_eq_id`: the sequence of
  cochain complexes is short exact when `A` is projective over `R`, or when `g` has an `R`-linear
  section.
* `TauCeti.exact_hochschildBimoduleCohomologyMap_hochschildBimoduleCohomologyMap`,
  `TauCeti.exact_hochschildBimoduleCohomologyMap_hochschildBimoduleCohomologyδ`,
  `TauCeti.exact_hochschildBimoduleCohomologyδ_hochschildBimoduleCohomologyMap`: exactness of the
  long exact sequence at its three kinds of terms.
* `TauCeti.hochschildBimoduleCohomologyδ_naturality`: naturality of the connecting maps.
* `TauCeti.hochschildBimoduleCohomologyδ_def`: the connecting map is that of the homology sequence
  of the short exact sequence of cochain complexes, so Mathlib's description of it applies.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Chapter IX.
* C. A. Weibel, *An Introduction to Homological Algebra*, §9.1.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

namespace TauCeti

universe u v w

variable {R : Type u} {A : Type v} {M₁ M₂ M₃ : Type w} [CommRing R] [Semiring A] [Algebra R A]
  [AddCommGroup M₁] [Module R M₁] [Module A M₁] [Module Aᵐᵒᵖ M₁] [IsScalarTower R A M₁]
  [IsScalarTower R Aᵐᵒᵖ M₁] [SMulCommClass A Aᵐᵒᵖ M₁]
  [AddCommGroup M₂] [Module R M₂] [Module A M₂] [Module Aᵐᵒᵖ M₂] [IsScalarTower R A M₂]
  [IsScalarTower R Aᵐᵒᵖ M₂] [SMulCommClass A Aᵐᵒᵖ M₂]
  [AddCommGroup M₃] [Module R M₃] [Module A M₃] [Module Aᵐᵒᵖ M₃] [IsScalarTower R A M₃]
  [IsScalarTower R Aᵐᵒᵖ M₃] [SMulCommClass A Aᵐᵒᵖ M₃]

/-! ### The short exact sequence of cochain complexes -/

section ShortComplex

variable (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
  (hlf : ∀ (a : A) (x : M₁), f (a • x) = a • f x)
  (hrf : ∀ (a : A) (x : M₁), f (op a • x) = op a • f x)
  (hlg : ∀ (a : A) (x : M₂), g (a • x) = a • g x)
  (hrg : ∀ (a : A) (x : M₂), g (op a • x) = op a • g x)

/-- The short complex `C^•(A, M₁) ⟶ C^•(A, M₂) ⟶ C^•(A, M₃)` of Hochschild cochain complexes
induced by bimodule homomorphisms `f : M₁ →ₗ[R] M₂` and `g : M₂ →ₗ[R] M₃` with `g ∘ f = 0`. -/
-- Exposed so that the statements below can identify its terms and maps with the Hochschild
-- cochain complexes and cochain maps, which `simps` records as `rfl` lemmas.
@[expose, simps] def hochschildBimoduleCochainComplexShortComplex (hfg : g ∘ₗ f = 0) :
    ShortComplex (CochainComplex (ModuleCat.{max v w} R) ℕ) :=
  ShortComplex.mk (hochschildBimoduleCochainComplexMap (AlgHom.id R A) f hlf hrf)
    (hochschildBimoduleCochainComplexMap (AlgHom.id R A) g hlg hrg) <|
    HomologicalComplex.hom_ext _ _ fun n ↦ by
      rw [← cancel_mono (hochschildBimoduleCochainComplexXIso R A M₃ n).hom,
        HomologicalComplex.comp_f, Category.assoc,
        hochschildBimoduleCochainComplexMap_id_f g hlg hrg n, ← Category.assoc,
        hochschildBimoduleCochainComplexMap_id_f f hlf hrf n, Category.assoc,
        HomologicalComplex.zero_f, Limits.zero_comp, ← ModuleCat.ofHom_comp]
      have h : (g.compMultilinearMapₗ R : ((Fin n → A) →ₘₗ[R] M₂) →ₗ[R] _) ∘ₗ
          f.compMultilinearMapₗ R = 0 :=
        LinearMap.ext fun φ ↦ MultilinearMap.ext fun a ↦ LinearMap.congr_fun hfg (φ a)
      rw [h, ModuleCat.ofHom_zero, Limits.comp_zero]

variable {f g}

/-- The sequence of cochain complexes is short exact as soon as postcomposition with `g` is
surjective on `n`-cochains for every `n`: left exactness of postcomposition gives the rest. -/
private theorem hochschildBimoduleCochainComplexShortComplex_shortExact_of_surjective
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : ∀ n : ℕ, Function.Surjective
      (g.compMultilinearMap : ((Fin n → A) →ₘₗ[R] M₂) → (Fin n → A) →ₘₗ[R] M₃)) :
    (hochschildBimoduleCochainComplexShortComplex f g hlf hrf hlg hrg
      hfg.linearMap_comp_eq_zero).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ by
    -- In degree `n` the sequence is isomorphic to the sequence of `n`-cochains, whose maps are
    -- postcomposition with `f` and with `g`.
    let T := ModuleCat.shortComplexOfCompEqZero
      (f.compMultilinearMapₗ R : ((Fin n → A) →ₘₗ[R] M₁) →ₗ[R] _) (g.compMultilinearMapₗ R)
      (LinearMap.ext fun φ ↦ MultilinearMap.ext fun a ↦ LinearMap.congr_fun
        hfg.linearMap_comp_eq_zero (φ a))
    have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T
      (LinearMap.exact_compMultilinearMap hf hfg) (LinearMap.compMultilinearMap_injective hf)
      (hg n)
    exact ShortComplex.shortExact_of_iso (ShortComplex.isoMk
      (hochschildBimoduleCochainComplexXIso R A M₁ n)
      (hochschildBimoduleCochainComplexXIso R A M₂ n)
      (hochschildBimoduleCochainComplexXIso R A M₃ n)
      (hochschildBimoduleCochainComplexMap_id_f f hlf hrf n).symm
      (hochschildBimoduleCochainComplexMap_id_f g hlg hrg n).symm).symm hT

/-- If `A` is projective over `R`, a short exact sequence `0 → M₁ → M₂ → M₃ → 0` of bimodules
induces a short exact sequence `0 → C^•(A, M₁) → C^•(A, M₂) → C^•(A, M₃) → 0` of Hochschild
cochain complexes. -/
theorem hochschildBimoduleCochainComplexShortComplex_shortExact_of_projective
    [Module.Projective R A] (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    (hochschildBimoduleCochainComplexShortComplex f g hlf hrf hlg hrg
      hfg.linearMap_comp_eq_zero).ShortExact :=
  hochschildBimoduleCochainComplexShortComplex_shortExact_of_surjective hlf hrf hlg hrg hf hfg
    fun _ ↦ LinearMap.compMultilinearMap_surjective hg

/-- A short exact sequence `0 → M₁ → M₂ → M₃ → 0` of bimodules that splits `R`-linearly, `g`
having an `R`-linear section `s`, induces a short exact sequence
`0 → C^•(A, M₁) → C^•(A, M₂) → C^•(A, M₃) → 0` of Hochschild cochain complexes, whatever `A` is. -/
theorem hochschildBimoduleCochainComplexShortComplex_shortExact_of_comp_eq_id
    (s : M₃ →ₗ[R] M₂) (hs : g ∘ₗ s = LinearMap.id) (hf : Function.Injective f)
    (hfg : Function.Exact f g) :
    (hochschildBimoduleCochainComplexShortComplex f g hlf hrf hlg hrg
      hfg.linearMap_comp_eq_zero).ShortExact :=
  hochschildBimoduleCochainComplexShortComplex_shortExact_of_surjective hlf hrf hlg hrg hf hfg
    fun _ φ ↦ ⟨s.compMultilinearMap φ, MultilinearMap.ext fun a ↦ LinearMap.congr_fun hs (φ a)⟩

end ShortComplex

/-! ### The long exact sequence -/

section LongExactSequence

variable {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
  {hlf : ∀ (a : A) (x : M₁), f (a • x) = a • f x}
  {hrf : ∀ (a : A) (x : M₁), f (op a • x) = op a • f x}
  {hlg : ∀ (a : A) (x : M₂), g (a • x) = a • g x}
  {hrg : ∀ (a : A) (x : M₂), g (op a • x) = op a • g x} {hfg : g ∘ₗ f = 0}
  (hS : (hochschildBimoduleCochainComplexShortComplex f g hlf hrf hlg hrg hfg).ShortExact)

/-- The connecting map `HHⁿ(A, M₃) → HHⁿ⁺¹(A, M₁)` of the long exact sequence of Hochschild
cohomology attached to a short exact sequence `0 → M₁ → M₂ → M₃ → 0` of bimodules whose sequence
of Hochschild cochain complexes is short exact. -/
def hochschildBimoduleCohomologyδ (n : ℕ) :
    hochschildBimoduleCohomology R A M₃ n →ₗ[R] hochschildBimoduleCohomology R A M₁ (n + 1) :=
  (hS.δ n (n + 1) rfl).hom

/-- The connecting map is the connecting map of the homology sequence of the short exact sequence
of cochain complexes. -/
theorem hochschildBimoduleCohomologyδ_def (n : ℕ) :
    hochschildBimoduleCohomologyδ hS n = (hS.δ n (n + 1) rfl).hom :=
  (rfl)

include hS in
/-- Exactness of `HHⁿ(A, M₁) → HHⁿ(A, M₂) → HHⁿ(A, M₃)`. -/
theorem exact_hochschildBimoduleCohomologyMap_hochschildBimoduleCohomologyMap (n : ℕ) :
    Function.Exact (hochschildBimoduleCohomologyMap (AlgHom.id R A) f hlf hrf n)
      (hochschildBimoduleCohomologyMap (AlgHom.id R A) g hlg hrg n) := by
  rw [hochschildBimoduleCohomologyMap_def (AlgHom.id R A) f hlf hrf n,
    hochschildBimoduleCohomologyMap_def (AlgHom.id R A) g hlg hrg n]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp (hS.homology_exact₂ n)

/-- Exactness of `HHⁿ(A, M₂) → HHⁿ(A, M₃) → HHⁿ⁺¹(A, M₁)`. -/
theorem exact_hochschildBimoduleCohomologyMap_hochschildBimoduleCohomologyδ (n : ℕ) :
    Function.Exact (hochschildBimoduleCohomologyMap (AlgHom.id R A) g hlg hrg n)
      (hochschildBimoduleCohomologyδ hS n) := by
  rw [hochschildBimoduleCohomologyMap_def (AlgHom.id R A) g hlg hrg n]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (hS.homology_exact₃ n (n + 1) rfl)

/-- Exactness of `HHⁿ(A, M₃) → HHⁿ⁺¹(A, M₁) → HHⁿ⁺¹(A, M₂)`. -/
theorem exact_hochschildBimoduleCohomologyδ_hochschildBimoduleCohomologyMap (n : ℕ) :
    Function.Exact (hochschildBimoduleCohomologyδ hS n)
      (hochschildBimoduleCohomologyMap (AlgHom.id R A) f hlf hrf (n + 1)) := by
  rw [hochschildBimoduleCohomologyMap_def (AlgHom.id R A) f hlf hrf (n + 1)]
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (hS.homology_exact₁ n (n + 1) rfl)

variable {N₁ N₂ N₃ : Type w}
  [AddCommGroup N₁] [Module R N₁] [Module A N₁] [Module Aᵐᵒᵖ N₁] [IsScalarTower R A N₁]
  [IsScalarTower R Aᵐᵒᵖ N₁] [SMulCommClass A Aᵐᵒᵖ N₁]
  [AddCommGroup N₂] [Module R N₂] [Module A N₂] [Module Aᵐᵒᵖ N₂] [IsScalarTower R A N₂]
  [IsScalarTower R Aᵐᵒᵖ N₂] [SMulCommClass A Aᵐᵒᵖ N₂]
  [AddCommGroup N₃] [Module R N₃] [Module A N₃] [Module Aᵐᵒᵖ N₃] [IsScalarTower R A N₃]
  [IsScalarTower R Aᵐᵒᵖ N₃] [SMulCommClass A Aᵐᵒᵖ N₃]
  {f' : N₁ →ₗ[R] N₂} {g' : N₂ →ₗ[R] N₃}
  {hlf' : ∀ (a : A) (x : N₁), f' (a • x) = a • f' x}
  {hrf' : ∀ (a : A) (x : N₁), f' (op a • x) = op a • f' x}
  {hlg' : ∀ (a : A) (x : N₂), g' (a • x) = a • g' x}
  {hrg' : ∀ (a : A) (x : N₂), g' (op a • x) = op a • g' x} {hfg' : g' ∘ₗ f' = 0}
  (hS' : (hochschildBimoduleCochainComplexShortComplex f' g' hlf' hrf' hlg' hrg' hfg').ShortExact)

/-- The connecting maps are natural: a morphism `(α₁, α₂, α₃)` from the short exact sequence
`0 → M₁ → M₂ → M₃ → 0` to `0 → N₁ → N₂ → N₃ → 0` of bimodules gives
`HH(α₁) ∘ δ = δ' ∘ HH(α₃)`. -/
theorem hochschildBimoduleCohomologyδ_naturality (α₁ : M₁ →ₗ[R] N₁)
    (α₂ : M₂ →ₗ[R] N₂) (α₃ : M₃ →ₗ[R] N₃) (hl₁ : ∀ (a : A) (x : M₁), α₁ (a • x) = a • α₁ x)
    (hr₁ : ∀ (a : A) (x : M₁), α₁ (op a • x) = op a • α₁ x)
    (hl₂ : ∀ (a : A) (x : M₂), α₂ (a • x) = a • α₂ x)
    (hr₂ : ∀ (a : A) (x : M₂), α₂ (op a • x) = op a • α₂ x)
    (hl₃ : ∀ (a : A) (x : M₃), α₃ (a • x) = a • α₃ x)
    (hr₃ : ∀ (a : A) (x : M₃), α₃ (op a • x) = op a • α₃ x)
    (h₁₂ : α₂ ∘ₗ f = f' ∘ₗ α₁) (h₂₃ : α₃ ∘ₗ g = g' ∘ₗ α₂) (n : ℕ) :
    hochschildBimoduleCohomologyMap (AlgHom.id R A) α₁ hl₁ hr₁ (n + 1) ∘ₗ
        hochschildBimoduleCohomologyδ hS n =
      hochschildBimoduleCohomologyδ hS' n ∘ₗ
        hochschildBimoduleCohomologyMap (AlgHom.id R A) α₃ hl₃ hr₃ n := by
  -- The three cochain maps form a morphism of short complexes of cochain complexes, whose
  -- connecting maps are natural.
  let φ : hochschildBimoduleCochainComplexShortComplex f g hlf hrf hlg hrg hfg ⟶
      hochschildBimoduleCochainComplexShortComplex f' g' hlf' hrf' hlg' hrg' hfg' :=
    { τ₁ := hochschildBimoduleCochainComplexMap (AlgHom.id R A) α₁ hl₁ hr₁
      τ₂ := hochschildBimoduleCochainComplexMap (AlgHom.id R A) α₂ hl₂ hr₂
      τ₃ := hochschildBimoduleCochainComplexMap (AlgHom.id R A) α₃ hl₃ hr₃
      comm₁₂ := by
        -- Both composites are the map induced by the common composite `α₂ ∘ f = f' ∘ α₁`.
        refine (hochschildBimoduleCochainComplexMap_comp _ _ f' α₁ hlf' hrf' hl₁ hr₁
          (fun a x ↦ by simp [hl₁, hlf']) (fun a x ↦ by simp [hr₁, hrf'])).symm.trans
          (Eq.trans ?_ (hochschildBimoduleCochainComplexMap_comp _ _ α₂ f hl₂ hr₂ hlf hrf
            (fun a x ↦ by simp [hl₂, hlf]) (fun a x ↦ by simp [hr₂, hrf])))
        congr 1
        exact h₁₂.symm
      comm₂₃ := by
        refine (hochschildBimoduleCochainComplexMap_comp _ _ g' α₂ hlg' hrg' hl₂ hr₂
          (fun a x ↦ by simp [hl₂, hlg']) (fun a x ↦ by simp [hr₂, hrg'])).symm.trans
          (Eq.trans ?_ (hochschildBimoduleCochainComplexMap_comp _ _ α₃ g hl₃ hr₃ hlg hrg
            (fun a x ↦ by simp [hl₃, hlg]) (fun a x ↦ by simp [hr₃, hrg])))
        congr 1
        exact h₂₃.symm }
  rw [hochschildBimoduleCohomologyMap_def (AlgHom.id R A) α₁ hl₁ hr₁ (n + 1),
    hochschildBimoduleCohomologyMap_def (AlgHom.id R A) α₃ hl₃ hr₃ n]
  exact congrArg ModuleCat.Hom.hom
    (HomologicalComplex.HomologySequence.δ_naturality φ hS hS' n (n + 1) rfl)

end LongExactSequence

end TauCeti

end
