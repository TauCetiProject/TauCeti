/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.Homology.Kronecker
public import TauCeti.RingTheory.HochschildCohomology.Commutative
public import TauCeti.RingTheory.HochschildHomology.Antisymmetrization
import TauCeti.Algebra.Homology.UniversalCoefficient.Basic

/-!
# The evaluation pairing of Hochschild cohomology with Hochschild homology

Let `R` be a commutative `k`-algebra and `M` an `R`-module, viewed as a symmetric `R`-bimodule.
A Hochschild `n`-cochain `ψ : Rⁿ → M` determines the `R`-linear map
`r₀ ⊗ r₁ ⊗ ⋯ ⊗ rₙ ↦ r₀ ψ(r₁, …, rₙ)` out of the Hochschild `n`-chains `R ⊗[k] R^{⊗n}`, and every
`R`-linear map out of the chains arises from exactly one cochain. Under this identification the
Hochschild coboundary `δ` is precomposition with the Hochschild boundary `b`; this uses that `M`
is symmetric, through `ψ(r₁, …, rₙ) rₙ₊₁ = rₙ₊₁ ψ(r₁, …, rₙ)`. So the Hochschild cochain complex
`C^•(R, M)` is isomorphic, as a cochain complex of `R`-modules, to the complex
`Hom_R(C_•(R, R), M)` of `R`-linear maps out of the Hochschild chain complex.

Composing the induced isomorphism on cohomology with the Kronecker map of the chain complex
`C_•(R, R)` gives the **evaluation pairing** `HHⁿ(R, M) → Hom_R(HHₙ(R, R), M)`, which evaluates
the class of a cocycle `ψ` on the class of a cycle `∑ r₀ ⊗ r₁ ⊗ ⋯ ⊗ rₙ` as `∑ r₀ ψ(r₁, …, rₙ)`.
It is `R`-linear. By the universal coefficient theorem it is bijective in degree `n` whenever the
chains are projective `R`-modules and `HHⱼ(R, R)` is a projective `R`-module for every `j < n`;
the chains are projective `R`-modules for instance when `R` is a projective `k`-module. In degree
zero it is bijective for every `R`. This is the comparison through which the
Hochschild–Kostant–Rosenberg theorem passes from homology to cohomology.

## Main definitions

* `TauCeti.hochschildCochainsEquivLinearMap`: the `R`-linear equivalence between the Hochschild
  `n`-cochains of `R` with values in `M` and the `R`-linear maps from the Hochschild `n`-chains
  `R ⊗[k] R^{⊗n}` to `M`.
* `TauCeti.hochschildCommBimoduleCochainComplexIsoLinearYonedaObj`: the isomorphism of cochain
  complexes of `R`-modules `C^•(R, M) ≅ Hom_R(C_•(R, R), M)`.
* `TauCeti.hochschildEvaluationPairing`: the evaluation pairing
  `HHⁿ(R, M) →ₗ[R] Hom_R(HHₙ(R, R), M)`.

## Main results

* `TauCeti.hochschildCochainsEquivLinearMap_hochschildBimoduleCoboundary`: the identification
  carries the Hochschild coboundary to precomposition with the Hochschild boundary.
* `TauCeti.hochschildEvaluationPairing_homologyπ_homologyπ`: the value of the evaluation pairing
  on the class of a cocycle and the class of a cycle.
* `TauCeti.hochschildEvaluationPairing_mk_homologyπ`: the same value, for the class
  `TauCeti.hochschildCommBimoduleCohomology.mk` of a cocycle given as a cochain.
* `TauCeti.hochschildCochainsEquivLinearMap_antisymmetrizedHochschildChain`: on the antisymmetrized
  chain `∑_σ sgn(σ) r₀ ⊗ r_σ(1) ⊗ ⋯ ⊗ r_σ(n)`, a cochain `ψ` takes the value
  `r₀ ∑_σ sgn(σ) ψ(r_σ(1), …, r_σ(n))`.
* `TauCeti.hochschildEvaluationPairing_bijective_of_projective_homology_lt`: the evaluation
  pairing is bijective in degree `n` when the chains are projective and the homology is projective
  below degree `n`, and `TauCeti.hochschildEvaluationPairing_bijective_of_projective_homology` in
  every degree when all the homology is projective.
* `TauCeti.hochschildEvaluationPairing_zero_bijective`: in degree zero the evaluation pairing is
  bijective.
* `TauCeti.hochschildEvaluationPairing_hochschildCommCocycle_hochschildCommTmulCycle`: the class
  of a derivation `D` (`Derivation.hochschildCommCocycle`) evaluates to `r₀ D(r)` on the class of
  `r₀ ⊗ r` (`TauCeti.hochschildCommTmulCycle`).

## References

* G. Hochschild, B. Kostant, A. Rosenberg, *Differential forms on regular affine algebras*,
  Trans. Amer. Math. Soc. 102 (1962), §4 and Lemma 4.1.
* J.-L. Loday, *Cyclic Homology*, §1.5.
-/

public section

open CategoryTheory MulOpposite PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

section Cochains

variable (k R M : Type u) [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]
  [Module R M] [IsScalarTower k R M]

/-- The Hochschild `n`-cochains `Rⁿ → M` of a commutative `k`-algebra `R`, with values in an
`R`-module `M`, are the `R`-linear maps from the Hochschild `n`-chains `R ⊗[k] R^{⊗n}` to `M`: a
cochain `ψ` corresponds to `r₀ ⊗ r₁ ⊗ ⋯ ⊗ rₙ ↦ r₀ ψ(r₁, …, rₙ)`
(`TauCeti.hochschildCochainsEquivLinearMap_tmul_tprod`). The equivalence is `R`-linear for the
action of `R` on the values of both sides. -/
noncomputable def hochschildCochainsEquivLinearMap (n : ℕ) :
    ((Fin n → R) →ₘₗ[k] M) ≃ₗ[R] (hochschildChains k R R n →ₗ[R] M) :=
  -- `PiTensorProduct.lift` is `k`-linear; it is also `R`-linear for the action of `R` on values.
  LinearEquiv.trans
    { PiTensorProduct.lift with
      map_smul' := fun r ψ ↦ PiTensorProduct.ext (MultilinearMap.ext fun a ↦ by simp) }
    (LinearMap.liftBaseChangeEquiv R)

variable {k R M}

/-- The linear map attached to a cochain `ψ` sends `r₀ ⊗ r₁ ⊗ ⋯ ⊗ rₙ` to `r₀ ψ(r₁, …, rₙ)`. -/
@[simp]
theorem hochschildCochainsEquivLinearMap_tmul_tprod {n : ℕ} (ψ : (Fin n → R) →ₘₗ[k] M) (r : R)
    (a : Fin n → R) :
    hochschildCochainsEquivLinearMap k R M n ψ (r ⊗ₜ tprod k a) = r • ψ a := by
  simp [hochschildCochainsEquivLinearMap]

/-- The cochain attached to an `R`-linear map `f` out of the chains is
`(r₁, …, rₙ) ↦ f(1 ⊗ r₁ ⊗ ⋯ ⊗ rₙ)`. -/
@[simp]
theorem hochschildCochainsEquivLinearMap_symm_apply {n : ℕ} (f : hochschildChains k R R n →ₗ[R] M)
    (a : Fin n → R) :
    (hochschildCochainsEquivLinearMap k R M n).symm f a = f (1 ⊗ₜ tprod k a) := by
  simp [hochschildCochainsEquivLinearMap]

/-- The linear map attached to a cochain `ψ` sends the antisymmetrized chain of `r₀; r₁, …, rₙ` to
`r₀ ∑_σ sgn(σ) ψ(r_σ(1), …, r_σ(n))`, the multiple by `r₀` of the alternatization of `ψ`. -/
@[simp]
theorem hochschildCochainsEquivLinearMap_antisymmetrizedHochschildChain {n : ℕ}
    (ψ : (Fin n → R) →ₘₗ[k] M) (r₀ : R) (a : Fin n → R) :
    hochschildCochainsEquivLinearMap k R M n ψ (antisymmetrizedHochschildChain k R R n r₀ a) =
      r₀ • MultilinearMap.alternatization ψ a := by
  simp only [antisymmetrizedHochschildChain_apply, MultilinearMap.alternatization_apply, map_sum,
    Units.smul_def, map_zsmul, hochschildCochainsEquivLinearMap_tmul_tprod, Finset.smul_sum,
    smul_comm r₀, MultilinearMap.domDomCongr_apply, Function.comp_def]

variable [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [IsScalarTower k Rᵐᵒᵖ M]

/-- **Duality of the Hochschild boundary and coboundary**: for a symmetric bimodule `M`, the
`R`-linear map attached to the coboundary `δψ` of a cochain is the one attached to `ψ`, composed
with the Hochschild boundary `b` of the chains of `R` with coefficients in `R`. -/
theorem hochschildCochainsEquivLinearMap_hochschildBimoduleCoboundary {n : ℕ}
    (ψ : (Fin n → R) →ₘₗ[k] M) :
    hochschildCochainsEquivLinearMap k R M (n + 1) (hochschildBimoduleCoboundary k R M n ψ) =
      hochschildCochainsEquivLinearMap k R M n ψ ∘ₗ hochschildCommBoundary k R R n := by
  refine LinearMap.restrictScalars_injective k (hochschildChains_hom_ext fun r a ↦ ?_)
  simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, hochschildCommBoundary_apply,
    hochschildCochainsEquivLinearMap_tmul_tprod, hochschildBoundary_tmul_tprod,
    hochschildBimoduleCoboundary_apply_eq_add_sum_add, map_add, map_sum, map_zsmul,
    smul_add, Finset.smul_sum, op_smul_eq_mul, smul_eq_mul, op_smul_eq_smul, mul_smul]
  rw [smul_comm r ((-1 : ℤ) ^ (n + 1)), smul_comm r (a (Fin.last n))]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦ smul_comm r _ _

end Cochains

section Complex

variable (k R M : Type u) [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]
  [Module R M] [Module Rᵐᵒᵖ M] [IsScalarTower k R M] [IsScalarTower k Rᵐᵒᵖ M]
  [SMulCommClass R Rᵐᵒᵖ M]

/-- The degree-`n` component of
`TauCeti.hochschildCommBimoduleCochainComplexIsoLinearYonedaObj`, through the identification of
the terms of the cochain complex with the modules of cochains. -/
private noncomputable def cochainComplexXIso (n : ℕ) :
    (hochschildCommBimoduleCochainComplex k R M).X n ≅
      ((hochschildCommChainComplex k R R).linearYonedaObj R (ModuleCat.of R M)).X n :=
  hochschildCommBimoduleCochainComplexXIso k R M n ≪≫
    ((hochschildCochainsEquivLinearMap k R M n).trans
      (ModuleCat.homLinearEquiv (M := ModuleCat.of R (hochschildChains k R R n))
        (N := ModuleCat.of R M) (S := R)).symm).toModuleIso

variable {k R M} in
private theorem cochainComplexXIso_hom_apply (n : ℕ)
    (ψ : (hochschildCommBimoduleCochainComplex k R M).X n) :
    (cochainComplexXIso k R M n).hom ψ = ModuleCat.ofHom (hochschildCochainsEquivLinearMap k R M n
      ((hochschildCommBimoduleCochainComplexXIso k R M n).hom ψ)) :=
  (rfl)

variable [IsCentralScalar R M]

/-- **The Hochschild cochains of a commutative algebra are the dual of its chains**: for a
commutative `k`-algebra `R` and an `R`-module `M`, viewed as a symmetric bimodule, the Hochschild
cochain complex `C^•(R, M)` is isomorphic, as a cochain complex of `R`-modules, to the complex
`Hom_R(C_•(R, R), M)` of `R`-linear maps out of the Hochschild chain complex, whose differential is
precomposition with the Hochschild boundary. In degree `n` the isomorphism is
`TauCeti.hochschildCochainsEquivLinearMap`
(`TauCeti.hochschildCommBimoduleCochainComplexIsoLinearYonedaObj_hom_f_apply`,
`TauCeti.hochschildCommBimoduleCochainComplexIsoLinearYonedaObj_inv_f_apply`). -/
noncomputable def hochschildCommBimoduleCochainComplexIsoLinearYonedaObj :
    hochschildCommBimoduleCochainComplex k R M ≅
      (hochschildCommChainComplex k R R).linearYonedaObj R (ModuleCat.of R M) :=
  HomologicalComplex.Hom.isoOfComponents (cochainComplexXIso k R M) <| by
    rintro n _ rfl
    ext ψ : 2
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      cochainComplexXIso_hom_apply, cochainComplexXIso_hom_apply,
      hochschildCommBimoduleCochainComplex_d_apply,
      hochschildCochainsEquivLinearMap_hochschildBimoduleCoboundary, ModuleCat.ofHom_comp,
      ← hochschildCommChainComplex_d]
    exact ChainComplex.linearYonedaObj_d_apply n (n + 1) _

variable {k R M} in
-- Not `@[simp]`: `ChainComplex.linearYonedaObj_X` rewrites a type appearing in the coercion on
-- the left-hand side, so tagging this theorem is a `simpNF` violation.
/-- In degree `n`, the isomorphism `C^•(R, M) ≅ Hom_R(C_•(R, R), M)` sends a cochain `ψ` to the
`R`-linear map `r₀ ⊗ r₁ ⊗ ⋯ ⊗ rₙ ↦ r₀ ψ(r₁, …, rₙ)`. -/
theorem hochschildCommBimoduleCochainComplexIsoLinearYonedaObj_hom_f_apply (n : ℕ)
    (ψ : (hochschildCommBimoduleCochainComplex k R M).X n) :
    (hochschildCommBimoduleCochainComplexIsoLinearYonedaObj k R M).hom.f n ψ =
      ModuleCat.ofHom (hochschildCochainsEquivLinearMap k R M n
        ((hochschildCommBimoduleCochainComplexXIso k R M n).hom ψ)) :=
  (rfl)

variable {k R M} in
-- Not `@[simp]`, for the same reason as
-- `hochschildCommBimoduleCochainComplexIsoLinearYonedaObj_hom_f_apply`.
/-- In degree `n`, the inverse of the isomorphism `C^•(R, M) ≅ Hom_R(C_•(R, R), M)` sends an
`R`-linear map `f` out of the chains to the cochain `(r₁, …, rₙ) ↦ f(1 ⊗ r₁ ⊗ ⋯ ⊗ rₙ)`
(`TauCeti.hochschildCochainsEquivLinearMap_symm_apply`). -/
theorem hochschildCommBimoduleCochainComplexIsoLinearYonedaObj_inv_f_apply (n : ℕ)
    (f : ((hochschildCommChainComplex k R R).linearYonedaObj R (ModuleCat.of R M)).X n) :
    (hochschildCommBimoduleCochainComplexIsoLinearYonedaObj k R M).inv.f n f =
      (hochschildCommBimoduleCochainComplexXIso k R M n).inv
        ((hochschildCochainsEquivLinearMap k R M n).symm
          (f : ModuleCat.of R (hochschildChains k R R n) ⟶ ModuleCat.of R M).hom) := by
  refine hochschildCommBimoduleCochainComplex_X_ext_iff.2 ?_
  rw [Iso.inv_hom_id_apply]
  have h := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
    (hochschildCommBimoduleCochainComplexIsoLinearYonedaObj k R M).inv_hom_id n) f
  rw [HomologicalComplex.comp_f, ConcreteCategory.comp_apply,
    hochschildCommBimoduleCochainComplexIsoLinearYonedaObj_hom_f_apply] at h
  exact (LinearEquiv.eq_symm_apply _).2 (congrArg ModuleCat.Hom.hom h)

end Complex

section Pairing

variable (k R M : Type u) [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]
  [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [IsScalarTower k R M]
  [IsScalarTower k Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]

/-- **The evaluation pairing** `HHⁿ(R, M) →ₗ[R] Hom_R(HHₙ(R, R), M)` of a commutative `k`-algebra
`R` and an `R`-module `M`, viewed as a symmetric bimodule: the class of a cocycle `ψ` is sent to
the map evaluating `ψ` on cycles, `[∑ r₀ ⊗ r₁ ⊗ ⋯ ⊗ rₙ] ↦ ∑ r₀ ψ(r₁, …, rₙ)`
(`TauCeti.hochschildEvaluationPairing_homologyπ_homologyπ`). It is the isomorphism on cohomology
induced by `TauCeti.hochschildCommBimoduleCochainComplexIsoLinearYonedaObj`, followed by the
Kronecker map of the Hochschild chain complex `C_•(R, R)` of `R`-modules. -/
noncomputable def hochschildEvaluationPairing (n : ℕ) :
    hochschildCommBimoduleCohomology k R M n →ₗ[R]
      (hochschildCommHomology k R R n ⟶ ModuleCat.of R M) :=
  ChainComplex.kronecker R (hochschildCommChainComplex k R R) (ModuleCat.of R M) n ∘ₗ
    (HomologicalComplex.homologyMapIso
      (hochschildCommBimoduleCochainComplexIsoLinearYonedaObj k R M) n).toLinearEquiv.toLinearMap

variable {k R M}

/- The simp lemmas on values of the pairing state the coercion to functions for maps into `M`. With
the default coercion the codomain is the carrier of `ModuleCat.of R M`, and `simp` does not find the
lemma. -/

/-- **The evaluation pairing on classes**: the evaluation of the class of a cocycle `ψ` on the class
of a cycle `x` is the value on `x` of the `R`-linear map attached to `ψ`, so that
`[ψ]([∑ r₀ ⊗ r₁ ⊗ ⋯ ⊗ rₙ]) = ∑ r₀ ψ(r₁, …, rₙ)`
(`TauCeti.hochschildCochainsEquivLinearMap_tmul_tprod`). -/
@[simp]
theorem hochschildEvaluationPairing_homologyπ_homologyπ (n : ℕ)
    (z : (hochschildCommBimoduleCochainComplex k R M).cycles n)
    (x : (hochschildCommChainComplex k R R).cycles n) :
    DFunLike.coe (F := hochschildCommHomology k R R n →ₗ[R] M)
        (hochschildEvaluationPairing k R M n
          ((hochschildCommBimoduleCochainComplex k R M).homologyπ n z)).hom
        ((hochschildCommChainComplex k R R).homologyπ n x) =
      hochschildCochainsEquivLinearMap k R M n
        ((hochschildCommBimoduleCochainComplexXIso k R M n).hom
          ((hochschildCommBimoduleCochainComplex k R M).iCycles n z))
        ((hochschildCommChainComplex k R R).iCycles n x) := by
  let φ := (hochschildCommBimoduleCochainComplexIsoLinearYonedaObj k R M).hom
  have hπ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ n) z
  have hi := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ n) z
  simp only [ConcreteCategory.comp_apply] at hπ hi
  rw [hochschildEvaluationPairing, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Iso.toLinearEquiv_apply,
    HomologicalComplex.homologyMapIso_hom, hπ, ChainComplex.kronecker_homologyπ_homologyπ, hi,
    hochschildCommBimoduleCochainComplexIsoLinearYonedaObj_hom_f_apply]
  -- `rw` cannot see the source of `ModuleCat.ofHom` as the term of `C_•(R, R)` it is applied to.
  exact ModuleCat.ofHom_apply _ _

/-- **The evaluation pairing on the class of a cocycle** `ψ`, given as a cochain, and the class of a
cycle `x`: it is the value on `x` of the `R`-linear map attached to `ψ`. -/
@[simp]
theorem hochschildEvaluationPairing_mk_homologyπ (n : ℕ)
    (ψ : hochschildCommBimoduleCocycles k R M n)
    (x : (hochschildCommChainComplex k R R).cycles n) :
    DFunLike.coe (F := hochschildCommHomology k R R n →ₗ[R] M)
        (hochschildEvaluationPairing k R M n (hochschildCommBimoduleCohomology.mk k R M n ψ)).hom
        ((hochschildCommChainComplex k R R).homologyπ n x) =
      hochschildCochainsEquivLinearMap k R M n ψ
        ((hochschildCommChainComplex k R R).iCycles n x) := by
  obtain ⟨z, hz⟩ := exists_iCycles_hochschildCommBimoduleCochainComplex_eq ψ
  rw [hochschildCommBimoduleCohomology.mk_eq_homologyπ k R M ψ z hz,
    hochschildEvaluationPairing_homologyπ_homologyπ, hz]

/-- **The evaluation pairing in degree zero**, where every chain is a cycle, is bijective for every
commutative algebra `R`. -/
theorem hochschildEvaluationPairing_zero_bijective :
    Function.Bijective (hochschildEvaluationPairing k R M 0) :=
  (ChainComplex.kronecker_bijective_of_isIso 0).comp (LinearEquiv.bijective _)

/-- **The evaluation pairing below the first non-projective Hochschild homology**: if the
Hochschild chains `R ⊗[k] R^{⊗j}` are projective `R`-modules, as they are when `R` is a projective
`k`-module, and `HHⱼ(R, R)` is a projective `R`-module for every `j < n`, then the evaluation
pairing `HHⁿ(R, M) → Hom_R(HHₙ(R, R), M)` is bijective. -/
theorem hochschildEvaluationPairing_bijective_of_projective_homology_lt
    [∀ j, Module.Projective R (hochschildChains k R R j)] (n : ℕ)
    (h : ∀ j < n, Module.Projective R (hochschildCommHomology k R R j)) :
    Function.Bijective (hochschildEvaluationPairing k R M n) := by
  have : ∀ j, Projective ((hochschildCommChainComplex k R R).X j) := fun j ↦
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R (hochschildChains k R R j))
  refine (ChainComplex.kronecker_bijective_of_projective_homology_lt n fun j hj ↦ ?_).comp
    (LinearEquiv.bijective _)
  have := h j hj
  exact ModuleCat.projective_of_categoryTheory_projective _

/-- **The evaluation pairing for projective Hochschild homology**: if the Hochschild chains
`R ⊗[k] R^{⊗j}` and the Hochschild homology modules `HHⱼ(R, R)` are all projective `R`-modules,
then the evaluation pairing `HHⁿ(R, M) → Hom_R(HHₙ(R, R), M)` is bijective in every degree. -/
theorem hochschildEvaluationPairing_bijective_of_projective_homology
    [∀ j, Module.Projective R (hochschildChains k R R j)]
    [∀ j, Module.Projective R (hochschildCommHomology k R R j)] (n : ℕ) :
    Function.Bijective (hochschildEvaluationPairing k R M n) :=
  hochschildEvaluationPairing_bijective_of_projective_homology_lt n fun _ _ ↦ inferInstance

end Pairing

section Derivation

variable {k R M : Type u} [CommRing k] [CommRing R] [Algebra k R] [AddCommGroup M] [Module k M]
  [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [IsScalarTower k R M]
  [IsScalarTower k Rᵐᵒᵖ M] [SMulCommClass R Rᵐᵒᵖ M]

/-- **The evaluation pairing on derivations**: the class of a derivation `D` evaluates to
`r₀ D(r)` on the class of the cycle `r₀ ⊗ r`. -/
theorem hochschildEvaluationPairing_hochschildCommCocycle_hochschildCommTmulCycle
    (D : Derivation k R M) (r₀ r : R) :
    hochschildEvaluationPairing k R M 1
        ((hochschildCommBimoduleCochainComplex k R M).homologyπ 1 D.hochschildCommCocycle)
        ((hochschildCommChainComplex k R R).homologyπ 1 (hochschildCommTmulCycle k r₀ r)) =
      r₀ • D r := by
  rw [hochschildEvaluationPairing_homologyπ_homologyπ,
    hochschildCommBimoduleCochainComplexXIso_hom_iCycles_hochschildCommCocycle,
    iCycles_hochschildCommTmulCycle]
  exact (hochschildCochainsEquivLinearMap_tmul_tprod _ _ _).trans (by simp)

end Derivation

end TauCeti
