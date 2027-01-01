/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Multilinear.Comp.Basic
public import TauCeti.RingTheory.HochschildCohomology.CupProduct.Derivations
public import TauCeti.RingTheory.HochschildCohomology.EvaluationPairing
public import TauCeti.RingTheory.HochschildHomology.HKR
public import TauCeti.RingTheory.Kaehler.Polyvector
import TauCeti.LinearAlgebra.Alternating.RestrictScalars
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.RingTheory.Kaehler.AlternatingLift

/-!
# The Hochschild–Kostant–Rosenberg maps from polyvector fields to Hochschild cochains

Let `A` be a commutative `k`-algebra. An `A`-linear map `φ : ⋀ⁿ Ω[A⁄k] → M` gives the Hochschild
cochain `(a₁, …, aₙ) ↦ φ(da₁ ∧ ⋯ ∧ daₙ)` with values in the symmetric bimodule `M`. It satisfies
the Leibniz rule in each argument, so it is a normalized Hochschild cocycle, and it determines `φ`
since the forms `da₁ ∧ ⋯ ∧ daₙ` span `⋀ⁿ Ω[A⁄k]`.

For `M = A`, composing with the pairing `KaehlerDifferential.polyvectorPairing` of polyvector
fields and differential forms gives the unnormalized **Hochschild–Kostant–Rosenberg map**
`TauCeti.hkrMap` from `⋀ⁿ Der_k(A)` to the Hochschild `n`-cochains of `A`. It sends
`D₁ ∧ ⋯ ∧ Dₙ` to the determinant cocycle `(a₁, …, aₙ) ↦ det (Dⱼ aᵢ)`, which is
`TauCeti.detCochain` and is written `⟨D₁, …, Dₙ⟩` below. When `n!` is invertible in `k`, the
normalized map `TauCeti.normalizedHKRMap` is its multiple by `1 / n!`.

The factor `1 / n!` is the one for which the class of the image of `D₁ ∧ ⋯ ∧ Dₙ` in Hochschild
cohomology is the cup product of the classes of the `Dᵢ`: the determinant cocycle is cohomologous
to `n!` times the cup product `TauCeti.cupDerivations` of the `Dᵢ`.

The classes of these cocycles are evaluated on differential forms through the pairing `hₙ` of
Hochschild cohomology with Hochschild homology (`TauCeti.hochschildEvaluationPairing`) and the
antisymmetrization map `εₙ : ⋀ⁿ Ω[A⁄k] → HHₙ(A, A)` (`TauCeti.formsToHochschildCommHomology`). For
every commutative `k`-algebra `A`, flat or not,

* `hₙ[D₁ ∪ ⋯ ∪ Dₙ](εₙ(a₀ da₁ ∧ ⋯ ∧ daₙ)) = a₀ det (Dⱼ aᵢ)`;
* `hₙ[⟨D₁, …, Dₙ⟩](εₙ(a₀ da₁ ∧ ⋯ ∧ daₙ)) = n! a₀ det (Dⱼ aᵢ)`.

So the class of the cup product pairs with `εₙ ω` as the polyvector field `D₁ ∧ ⋯ ∧ Dₙ` pairs with
the differential form `ω`, and so does the class of the normalized map.

## Main definitions

* `TauCeti.formsToHochschildCochains`: the cochain `(a₁, …, aₙ) ↦ φ(da₁ ∧ ⋯ ∧ daₙ)`.
* `TauCeti.hkrMap`: the unnormalized Hochschild–Kostant–Rosenberg map.
* `TauCeti.normalizedHKRMap`: the normalized Hochschild–Kostant–Rosenberg map.

## Main results

* `TauCeti.hkrMap_ιMulti`: the map sends `D₁ ∧ ⋯ ∧ Dₙ` to the determinant cochain.
* `TauCeti.hkrMap_mem_cocycles`, `TauCeti.hkrMap_mem_normalized` and their analogues for
  `TauCeti.normalizedHKRMap`: the values are normalized Hochschild cocycles.
* `TauCeti.hkrMap_zero_apply`, `TauCeti.hkrMap_one_apply`: in degree zero the map is the identity
  of `A`, and in degree one it regards a derivation as a cochain.
* `TauCeti.hkrMap_injective`: the map is injective when `Ω[A⁄k]` is finite projective.
* `TauCeti.hkrMap_polyvectorMap`: the map is natural for isomorphisms of `k`-algebras.
* `TauCeti.normalizedHKRMap_ιMulti_sub_cupDerivations_mem_coboundaries`: the normalized map sends
  `D₁ ∧ ⋯ ∧ Dₙ` to a cocycle cohomologous to the cup product `D₁ ∪ ⋯ ∪ Dₙ`.
* `TauCeti.hochschildEvaluationPairing_mk_formsToHochschildCommHomology_smul_ιMulti`: the class of
  any cocycle `ψ` evaluates to `a₀ ∑_σ sgn(σ) ψ(a_σ(1), …, a_σ(n))` on `εₙ(a₀ da₁ ∧ ⋯ ∧ daₙ)`.
* `TauCeti.hochschildEvaluationPairing_mk_comp_formsToHochschildCommHomology_eq_of_alternatization`:
  `hₙ[ψ] ∘ εₙ` is the linear map on forms `da₁ ∧ ⋯ ∧ daₙ ↦ ∑_σ sgn(σ) ψ(a_σ(1), …, a_σ(n))`.
* `TauCeti.hochschildEvaluationPairing_mk_cupDerivations`,
  `TauCeti.hochschildEvaluationPairing_mk_detCochain`: the two evaluation formulas above.
* `TauCeti.hochschildEvaluationPairing_mk_cupDerivations_eq_polyvectorPairing`,
  `TauCeti.hochschildEvaluationPairing_mk_detCochain_eq_polyvectorPairing`: the same formulas on
  `εₙ ω` for any form `ω`, in terms of the pairing of `D₁ ∧ ⋯ ∧ Dₙ` with `ω`.
* `TauCeti.hochschildEvaluationPairing_mk_hkrMap`,
  `TauCeti.hochschildEvaluationPairing_mk_normalizedHKRMap`: the classes of the images of a
  polyvector field `ξ` evaluate on `εₙ ω` to `n!` times the pairing of `ξ` with `ω`, and to the
  pairing of `ξ` with `ω`.

## References

* B. Antieau and G. Vezzosi, *A remark on the Hochschild–Kostant–Rosenberg theorem in
  characteristic p*, arXiv:1710.06039, Ann. Sc. Norm. Super. Pisa Cl. Sci. (2020), proof of
  Lemma 3.5 (the factor `n!`).
* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §9.2.
* G. Hochschild, B. Kostant and A. Rosenberg, *Differential forms on regular affine algebras*,
  Trans. Amer. Math. Soc. 102 (1962), §5.
-/

public section

open KaehlerDifferential

namespace TauCeti

/-! ### Cochains from linear maps on differential forms -/

section Forms

variable (k A M : Type*) [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [IsScalarTower k A M]

/-- The Hochschild cochain `(a₁, …, aₙ) ↦ φ(da₁ ∧ ⋯ ∧ daₙ)` of an `A`-linear map `φ` on the
`n`-forms of `A`. -/
noncomputable def formsToHochschildCochains (n : ℕ) :
    (⋀[A]^n Ω[A⁄k] →ₗ[A] M) →ₗ[A] ((Fin n → A) →ₘₗ[k] M) where
  toFun φ := ((φ.compAlternatingMap (exteriorPower.ιMulti A n)).toMultilinearMap.restrictScalars
    k).compLinearMap fun _ ↦ (D k A).toLinearMap
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

variable {k A M} {n : ℕ}

@[simp]
lemma formsToHochschildCochains_apply (φ : ⋀[A]^n Ω[A⁄k] →ₗ[A] M) (a : Fin n → A) :
    formsToHochschildCochains k A M n φ a =
      φ (exteriorPower.ιMulti A n fun i ↦ D k A (a i)) :=
  (rfl)

variable (k A M n) in
/-- A linear map on differential forms is determined by its Hochschild cochain. -/
lemma formsToHochschildCochains_injective :
    Function.Injective (formsToHochschildCochains k A M n) := fun _ _ h ↦
  exteriorPower_hom_ext fun a ↦ congr($h a)

/-- The cochain of a linear map on differential forms obeys the Leibniz rule in each argument. -/
lemma formsToHochschildCochains_update_mul (φ : ⋀[A]^n Ω[A⁄k] →ₗ[A] M) (a : Fin n → A)
    (i : Fin n) (x y : A) :
    formsToHochschildCochains k A M n φ (Function.update a i (x * y)) =
      x • formsToHochschildCochains k A M n φ (Function.update a i y) +
        y • formsToHochschildCochains k A M n φ (Function.update a i x) := by
  have h (z : A) : (fun j ↦ D k A (Function.update a i z j)) =
      Function.update (fun j ↦ D k A (a j)) i (D k A z) :=
    funext fun j ↦ Function.apply_update (fun _ ↦ D k A) a i z j
  simp only [formsToHochschildCochains_apply, h, Derivation.leibniz, AlternatingMap.map_update_add,
    AlternatingMap.map_update_smul, map_add, map_smul]

/-- The cochain of a linear map on differential forms is normalized. -/
lemma formsToHochschildCochains_mem_normalized (φ : ⋀[A]^n Ω[A⁄k] →ₗ[A] M) :
    formsToHochschildCochains k A M n φ ∈ hochschildBimoduleNormalizedCochains k A M n := by
  rw [mem_hochschildBimoduleNormalizedCochains]
  intro a i hi
  rw [formsToHochschildCochains_apply, AlternatingMap.map_coord_zero _ i (by simp [hi]), map_zero]

/-- The cochain of a linear map on differential forms is alternating, so its alternatization is its
multiple by `n!`. -/
@[simp]
lemma alternatization_formsToHochschildCochains_apply (φ : ⋀[A]^n Ω[A⁄k] →ₗ[A] M)
    (a : Fin n → A) :
    MultilinearMap.alternatization (formsToHochschildCochains k A M n φ) a =
      n.factorial • φ (exteriorPower.ιMulti A n fun i ↦ D k A (a i)) := by
  -- The cochain is the multilinear map underlying a `k`-alternating map on `A`.
  have h : formsToHochschildCochains k A M n φ =
      (((φ.compAlternatingMap (exteriorPower.ιMulti A n)).restrictScalars k).compLinearMap
        (D k A).toLinearMap).toMultilinearMap := by
    ext; simp
  rw [h, AlternatingMap.coe_alternatization]
  simp

/-- The cochain of a linear map on differential forms is a Hochschild cocycle with coefficients
in the symmetric bimodule `M`. -/
lemma formsToHochschildCochains_mem_cocycles [Module Aᵐᵒᵖ M] [IsScalarTower k Aᵐᵒᵖ M]
    [IsCentralScalar A M] (φ : ⋀[A]^n Ω[A⁄k] →ₗ[A] M) :
    formsToHochschildCochains k A M n φ ∈ hochschildBimoduleCocycles k A M n :=
  mem_hochschildBimoduleCocycles_iff.mpr <|
    hochschildBimoduleCoboundary_eq_zero_of_update_mul _ (formsToHochschildCochains_update_mul φ)

end Forms

/-! ### The unnormalized map -/

section HKR

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- The unnormalized **Hochschild–Kostant–Rosenberg map** from the polyvector fields
`⋀ⁿ Der_k(A)` to the Hochschild `n`-cochains of `A`: the cochain of `ξ` takes `(a₁, …, aₙ)` to the
pairing of `ξ` with `da₁ ∧ ⋯ ∧ daₙ`. -/
noncomputable def hkrMap (n : ℕ) : Polyvector k A n →ₗ[A] ((Fin n → A) →ₘₗ[k] A) :=
  formsToHochschildCochains k A A n ∘ₗ polyvectorPairing k A n

variable {k A} {n : ℕ}

lemma hkrMap_apply (ξ : Polyvector k A n) (a : Fin n → A) :
    hkrMap k A n ξ a =
      polyvectorPairing k A n ξ (exteriorPower.ιMulti A n fun i ↦ D k A (a i)) :=
  (rfl)

/-- The Hochschild–Kostant–Rosenberg map sends `D₁ ∧ ⋯ ∧ Dₙ` to the determinant cochain
`(a₁, …, aₙ) ↦ det (Dⱼ aᵢ)`. -/
@[simp]
lemma hkrMap_ιMulti (derivs : Fin n → Derivation k A A) :
    hkrMap k A n (exteriorPower.ιMulti A n derivs) = detCochain derivs := by
  ext a
  rw [hkrMap_apply, polyvectorPairing_ιMulti_ιMulti_D, detCochain_apply]

/-- The values of the Hochschild–Kostant–Rosenberg map are normalized cochains. -/
lemma hkrMap_mem_normalized (ξ : Polyvector k A n) :
    hkrMap k A n ξ ∈ hochschildBimoduleNormalizedCochains k A A n :=
  formsToHochschildCochains_mem_normalized _

/-- The values of the Hochschild–Kostant–Rosenberg map are Hochschild cocycles. -/
lemma hkrMap_mem_cocycles (ξ : Polyvector k A n) :
    hkrMap k A n ξ ∈ hochschildBimoduleCocycles k A A n :=
  formsToHochschildCochains_mem_cocycles _

/-- In degree zero the Hochschild–Kostant–Rosenberg map is the identity of `A`. -/
lemma hkrMap_zero_apply (ξ : Polyvector k A 0) :
    hkrMap k A 0 ξ = MultilinearMap.constOfIsEmpty (RingHom.id k) (fun _ : Fin 0 ↦ A)
      (exteriorPower.zeroEquiv A (Derivation k A A) ξ) := by
  ext a
  rw [hkrMap_apply, polyvectorPairing_zero, exteriorPower.zeroEquiv_ιMulti, mul_one,
    MultilinearMap.constOfIsEmpty_apply, Function.const_apply]

/-- In degree one the Hochschild–Kostant–Rosenberg map regards a derivation as a cochain. -/
lemma hkrMap_one_apply (ξ : Polyvector k A 1) :
    hkrMap k A 1 ξ = MultilinearMap.ofSubsingleton (RingHom.id k) A A (0 : Fin 1)
      (exteriorPower.oneEquiv A (Derivation k A A) ξ).toLinearMap := by
  ext a
  rw [hkrMap_apply, polyvectorPairing_one, exteriorPower.oneEquiv_ιMulti,
    Derivation.liftKaehlerDifferential_comp_D, MultilinearMap.ofSubsingleton_apply_apply,
    Derivation.coeFn_coe]

variable (k A n) in
/-- **The Hochschild–Kostant–Rosenberg map is injective** when the module of Kähler differentials
is finite projective, for instance when `A` is smooth over `k`. -/
theorem hkrMap_injective [Module.Finite A Ω[A⁄k]] [Module.Projective A Ω[A⁄k]] :
    Function.Injective (hkrMap k A n) :=
  (formsToHochschildCochains_injective k A A n).comp <| by
    rw [← toLinearMap_polyvectorPairingEquiv]
    exact (polyvectorPairingEquiv k A n).injective

/-- **Naturality for isomorphisms**: transporting a polyvector field along `e : A ≃ₐ[k] B`
conjugates its Hochschild cochain by `e`. -/
theorem hkrMap_polyvectorMap {B : Type*} [CommRing B] [Algebra k B] (e : A ≃ₐ[k] B)
    (ξ : Polyvector k A n) :
    hkrMap k B n (polyvectorMap e n ξ) =
      MultilinearMap.mapLinearMap (fun _ ↦ e.symm.toLinearMap) e.toLinearMap (hkrMap k A n ξ) := by
  ext b
  simp only [MultilinearMap.mapLinearMap_apply, AlgEquiv.toLinearMap_apply]
  induction exteriorPower.mem_span_ιMulti ξ using Submodule.span_induction with
  | mem ξ hξ =>
    obtain ⟨derivs, rfl⟩ := hξ
    rw [polyvectorMap_ιMulti, hkrMap_ιMulti, hkrMap_ιMulti, detCochain_apply, detCochain_apply,
      AlgEquiv.map_det]
    exact congrArg _ (Matrix.ext fun i j ↦ by simp)
  | zero => simp
  | add ξ η _ _ hξ hη => simp [hξ, hη]
  | smul c ξ _ hξ => simp [hξ]

end HKR

/-! ### The normalized map -/

section Normalized

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- The normalized **Hochschild–Kostant–Rosenberg map**, defined when `n!` is invertible in `k`:
the multiple by `1 / n!` of `TauCeti.hkrMap`. -/
noncomputable def normalizedHKRMap (n : ℕ) [Invertible (n.factorial : k)] :
    Polyvector k A n →ₗ[A] ((Fin n → A) →ₘₗ[k] A) :=
  algebraMap k A ⅟(n.factorial : k) • hkrMap k A n

variable {k A} {n : ℕ} [Invertible (n.factorial : k)]

lemma normalizedHKRMap_apply (ξ : Polyvector k A n) :
    normalizedHKRMap k A n ξ = ⅟(n.factorial : k) • hkrMap k A n ξ := by
  ext a
  simp [normalizedHKRMap, Algebra.smul_def]

/-- The normalized map sends `D₁ ∧ ⋯ ∧ Dₙ` to `1 / n!` times the determinant cochain. -/
@[simp]
lemma normalizedHKRMap_ιMulti (derivs : Fin n → Derivation k A A) :
    normalizedHKRMap k A n (exteriorPower.ιMulti A n derivs) =
      ⅟(n.factorial : k) • detCochain derivs := by
  rw [normalizedHKRMap_apply, hkrMap_ιMulti]

/-- Multiplying the normalized map by `n!` gives the unnormalized map. -/
lemma factorial_smul_normalizedHKRMap (ξ : Polyvector k A n) :
    n.factorial • normalizedHKRMap k A n ξ = hkrMap k A n ξ := by
  rw [normalizedHKRMap_apply, ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_invOf_self, one_smul]

/-- The values of the normalized Hochschild–Kostant–Rosenberg map are normalized cochains. -/
lemma normalizedHKRMap_mem_normalized (ξ : Polyvector k A n) :
    normalizedHKRMap k A n ξ ∈ hochschildBimoduleNormalizedCochains k A A n :=
  normalizedHKRMap_apply ξ ▸ Submodule.smul_mem _ _ (hkrMap_mem_normalized ξ)

/-- The values of the normalized Hochschild–Kostant–Rosenberg map are Hochschild cocycles. -/
lemma normalizedHKRMap_mem_cocycles (ξ : Polyvector k A n) :
    normalizedHKRMap k A n ξ ∈ hochschildBimoduleCocycles k A A n :=
  normalizedHKRMap_apply ξ ▸ Submodule.smul_mem _ _ (hkrMap_mem_cocycles ξ)

variable (k A n) in
/-- The normalized Hochschild–Kostant–Rosenberg map is injective when the module of Kähler
differentials is finite projective. -/
theorem normalizedHKRMap_injective [Module.Finite A Ω[A⁄k]] [Module.Projective A Ω[A⁄k]] :
    Function.Injective (normalizedHKRMap k A n) := fun ξ η h ↦
  hkrMap_injective k A n <| by
    rw [← factorial_smul_normalizedHKRMap, h, factorial_smul_normalizedHKRMap]

/-- The normalized Hochschild–Kostant–Rosenberg map sends `D₁ ∧ ⋯ ∧ Dₙ` to a cocycle in the
class of the cup product `D₁ ∪ ⋯ ∪ Dₙ`. -/
theorem normalizedHKRMap_ιMulti_sub_cupDerivations_mem_coboundaries
    (derivs : Fin n → Derivation k A A) :
    normalizedHKRMap k A n (exteriorPower.ιMulti A n derivs) - cupDerivations derivs ∈
      hochschildBimoduleCoboundaries k A A n := by
  have h := Submodule.smul_mem _ (⅟(n.factorial : k))
    (detCochain_sub_factorial_smul_cupDerivations_mem_coboundaries derivs)
  rwa [smul_sub, ← Nat.cast_smul_eq_nsmul k, smul_smul, invOf_mul_self, one_smul,
    ← normalizedHKRMap_ιMulti] at h

end Normalized

/-! ### Evaluation on antisymmetrized forms -/

section Evaluation

universe u

variable {k A M : Type u} [CommRing k] [CommRing A] [Algebra k A] [AddCommGroup M] [Module k M]
  [Module A M] [Module Aᵐᵒᵖ M] [IsCentralScalar A M] [IsScalarTower k A M]
  [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M] {n : ℕ}

/-- **The evaluation of a Hochschild cocycle on an antisymmetrized form**: the class of a cocycle
`ψ` evaluates to `a₀ ∑_σ sgn(σ) ψ(a_σ(1), …, a_σ(n))` on `εₙ(a₀ da₁ ∧ ⋯ ∧ daₙ)`. -/
theorem hochschildEvaluationPairing_mk_formsToHochschildCommHomology_smul_ιMulti
    (ψ : hochschildCommBimoduleCocycles k A M n) (a₀ : A) (a : Fin n → A) :
    hochschildEvaluationPairing k A M n (hochschildCommBimoduleCohomology.mk k A M n ψ)
        (formsToHochschildCommHomology k A n
          (a₀ • exteriorPower.ιMulti A n fun i ↦ D k A (a i))) =
      a₀ • MultilinearMap.alternatization (ψ : (Fin n → A) →ₘₗ[k] M) a := by
  rw [formsToHochschildCommHomology_smul_ιMulti, hochschildEvaluationPairing_mk_homologyπ,
    iCycles_hochschildCommAntisymmetrizedCycle]
  -- The chain is a term of `hochschildCommChainComplex`, which is `hochschildChains k A A n` only
  -- by unfolding, so the value is substituted by `exact` and not by `rw`.
  exact hochschildCochainsEquivLinearMap_antisymmetrizedHochschildChain _ a₀ a

/-- **The linear map on differential forms of a class**: if `φ` is a linear map on differential
forms with `φ(da₁ ∧ ⋯ ∧ daₙ) = ∑_σ sgn(σ) ψ(a_σ(1), …, a_σ(n))`, then evaluating the class of the
cocycle `ψ` on antisymmetrized forms is `φ`. -/
theorem hochschildEvaluationPairing_mk_comp_formsToHochschildCommHomology_eq_of_alternatization
    (ψ : hochschildCommBimoduleCocycles k A M n) (φ : ⋀[A]^n Ω[A⁄k] →ₗ[A] M)
    (h : ∀ a, MultilinearMap.alternatization (ψ : (Fin n → A) →ₘₗ[k] M) a =
      φ (exteriorPower.ιMulti A n fun i ↦ D k A (a i))) :
    (hochschildEvaluationPairing k A M n (hochschildCommBimoduleCohomology.mk k A M n ψ)).hom ∘ₗ
      formsToHochschildCommHomology k A n = φ := by
  refine exteriorPower_hom_ext fun a ↦ ?_
  simpa [h, Function.comp_def] using
    hochschildEvaluationPairing_mk_formsToHochschildCommHomology_smul_ιMulti ψ 1 a

/- The simp lemmas below state the coercion to functions at the type of linear maps into `M`.
Elaborated without that type, its codomain is the carrier of `ModuleCat.of A M`, and `simp` does not
find the lemma: it indexes the carrier as written, but reduces it to `M` in the goal. Both forms are
reducibly equal, so the lemmas apply to goals written either way. -/

/-- The class of the cocycle `(a₁, …, aₙ) ↦ φ(da₁ ∧ ⋯ ∧ daₙ)` of an `A`-linear map `φ` on
differential forms evaluates to `n! φ(ω)` on `εₙ ω`. -/
@[simp]
theorem hochschildEvaluationPairing_mk_formsToHochschildCochains (φ : ⋀[A]^n Ω[A⁄k] →ₗ[A] M)
    (ω : ⋀[A]^n Ω[A⁄k]) :
    DFunLike.coe (F := hochschildCommHomology k A A n →ₗ[A] M)
        (hochschildEvaluationPairing k A M n (hochschildCommBimoduleCohomology.mk k A M n
          ⟨formsToHochschildCochains k A M n φ,
            mem_hochschildCommBimoduleCocycles_iff.2
              (formsToHochschildCochains_mem_cocycles φ)⟩)).hom
        (formsToHochschildCommHomology k A n ω) = n.factorial • φ ω := by
  simpa using LinearMap.congr_fun
    (hochschildEvaluationPairing_mk_comp_formsToHochschildCommHomology_eq_of_alternatization
      ⟨formsToHochschildCochains k A M n φ, _⟩ (n.factorial • φ) fun a ↦ by simp) ω

/-- **The evaluation of the unnormalized Hochschild–Kostant–Rosenberg map**: the class of the
cocycle of a polyvector field `ξ` evaluates on `εₙ ω` to `n!` times the pairing of `ξ` with `ω`. -/
@[simp]
theorem hochschildEvaluationPairing_mk_hkrMap (ξ : Polyvector k A n) (ω : ⋀[A]^n Ω[A⁄k]) :
    DFunLike.coe (F := hochschildCommHomology k A A n →ₗ[A] A)
        (hochschildEvaluationPairing k A A n (hochschildCommBimoduleCohomology.mk k A A n
          ⟨hkrMap k A n ξ, mem_hochschildCommBimoduleCocycles_iff.2 (hkrMap_mem_cocycles ξ)⟩)).hom
        (formsToHochschildCommHomology k A n ω) =
      n.factorial • polyvectorPairing k A n ξ ω :=
  hochschildEvaluationPairing_mk_formsToHochschildCochains (polyvectorPairing k A n ξ) ω

/-- **The evaluation of the normalized Hochschild–Kostant–Rosenberg map**: the class of the
normalized cocycle of a polyvector field `ξ` evaluates on `εₙ ω` to the pairing of `ξ` with `ω`. -/
@[simp]
theorem hochschildEvaluationPairing_mk_normalizedHKRMap [Invertible (n.factorial : k)]
    (ξ : Polyvector k A n) (ω : ⋀[A]^n Ω[A⁄k]) :
    DFunLike.coe (F := hochschildCommHomology k A A n →ₗ[A] A)
        (hochschildEvaluationPairing k A A n (hochschildCommBimoduleCohomology.mk k A A n
          ⟨normalizedHKRMap k A n ξ,
            mem_hochschildCommBimoduleCocycles_iff.2 (normalizedHKRMap_mem_cocycles ξ)⟩)).hom
        (formsToHochschildCommHomology k A n ω) =
      polyvectorPairing k A n ξ ω := by
  have h : (⟨normalizedHKRMap k A n ξ,
      mem_hochschildCommBimoduleCocycles_iff.2 (normalizedHKRMap_mem_cocycles ξ)⟩ :
        hochschildCommBimoduleCocycles k A A n) = algebraMap k A ⅟(n.factorial : k) •
      ⟨hkrMap k A n ξ, mem_hochschildCommBimoduleCocycles_iff.2 (hkrMap_mem_cocycles ξ)⟩ :=
    Subtype.ext <| MultilinearMap.ext fun a ↦ by simp [normalizedHKRMap_apply, Algebra.smul_def]
  rw [h, map_smul, map_smul]
  -- A multiple of a morphism of `ModuleCat A` is the multiple of its underlying linear map.
  refine (LinearMap.smul_apply _ (ModuleCat.Hom.hom _) _).trans ?_
  rw [hochschildEvaluationPairing_mk_hkrMap, algebraMap_smul, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, invOf_mul_self, one_smul]

/-- **The evaluation of the cup product of derivations**: the class of `D₁ ∪ ⋯ ∪ Dₙ` evaluates on
`εₙ ω` to the pairing of the polyvector field `D₁ ∧ ⋯ ∧ Dₙ` with `ω`. -/
@[simp]
theorem hochschildEvaluationPairing_mk_cupDerivations_eq_polyvectorPairing
    (derivs : Fin n → Derivation k A A) (ω : ⋀[A]^n Ω[A⁄k]) :
    DFunLike.coe (F := hochschildCommHomology k A A n →ₗ[A] A)
        (hochschildEvaluationPairing k A A n (hochschildCommBimoduleCohomology.mk k A A n
          ⟨cupDerivations derivs,
            mem_hochschildCommBimoduleCocycles_iff.2 (cupDerivations_mem_cocycles derivs)⟩)).hom
        (formsToHochschildCommHomology k A n ω) =
      polyvectorPairing k A n (exteriorPower.ιMulti A n derivs) ω := by
  simpa using LinearMap.congr_fun
    (hochschildEvaluationPairing_mk_comp_formsToHochschildCommHomology_eq_of_alternatization
      ⟨cupDerivations derivs, _⟩ (polyvectorPairing k A n (exteriorPower.ιMulti A n derivs))
      fun a ↦ by rw [alternatization_cupDerivations_apply, polyvectorPairing_ιMulti_ιMulti_D]) ω

/-- **The evaluation of the cup product of derivations on `a₀ da₁ ∧ ⋯ ∧ daₙ`**:
`hₙ[D₁ ∪ ⋯ ∪ Dₙ](εₙ(a₀ da₁ ∧ ⋯ ∧ daₙ)) = a₀ det (Dⱼ aᵢ)`. -/
theorem hochschildEvaluationPairing_mk_cupDerivations (derivs : Fin n → Derivation k A A)
    (a₀ : A) (a : Fin n → A) :
    hochschildEvaluationPairing k A A n (hochschildCommBimoduleCohomology.mk k A A n
        ⟨cupDerivations derivs,
          mem_hochschildCommBimoduleCocycles_iff.2 (cupDerivations_mem_cocycles derivs)⟩)
        (formsToHochschildCommHomology k A n
          (a₀ • exteriorPower.ιMulti A n fun i ↦ D k A (a i))) =
      a₀ * (Matrix.of fun i j ↦ derivs j (a i)).det := by
  rw [hochschildEvaluationPairing_mk_cupDerivations_eq_polyvectorPairing, map_smul,
    polyvectorPairing_ιMulti_ιMulti_D, smul_eq_mul]

/-- **The evaluation of the determinant cocycle**: the class of `detCochain derivs`, the cocycle
`(a₁, …, aₙ) ↦ det (Dⱼ aᵢ)`, evaluates on `εₙ ω` to `n!` times the pairing of the polyvector field
`D₁ ∧ ⋯ ∧ Dₙ` with `ω`. -/
@[simp]
theorem hochschildEvaluationPairing_mk_detCochain_eq_polyvectorPairing
    (derivs : Fin n → Derivation k A A) (ω : ⋀[A]^n Ω[A⁄k]) :
    DFunLike.coe (F := hochschildCommHomology k A A n →ₗ[A] A)
        (hochschildEvaluationPairing k A A n (hochschildCommBimoduleCohomology.mk k A A n
          ⟨detCochain derivs,
            mem_hochschildCommBimoduleCocycles_iff.2 (detCochain_mem_cocycles derivs)⟩)).hom
        (formsToHochschildCommHomology k A n ω) =
      n.factorial • polyvectorPairing k A n (exteriorPower.ιMulti A n derivs) ω := by
  simpa only [hkrMap_ιMulti] using
    hochschildEvaluationPairing_mk_hkrMap (exteriorPower.ιMulti A n derivs) ω

/-- **The evaluation of the determinant cocycle on `a₀ da₁ ∧ ⋯ ∧ daₙ`**: for the cocycle
`⟨D₁, …, Dₙ⟩ = detCochain derivs`, which is `(a₁, …, aₙ) ↦ det (Dⱼ aᵢ)`,
`hₙ[⟨D₁, …, Dₙ⟩](εₙ(a₀ da₁ ∧ ⋯ ∧ daₙ)) = n! a₀ det (Dⱼ aᵢ)`. -/
theorem hochschildEvaluationPairing_mk_detCochain (derivs : Fin n → Derivation k A A)
    (a₀ : A) (a : Fin n → A) :
    hochschildEvaluationPairing k A A n (hochschildCommBimoduleCohomology.mk k A A n
        ⟨detCochain derivs,
          mem_hochschildCommBimoduleCocycles_iff.2 (detCochain_mem_cocycles derivs)⟩)
        (formsToHochschildCommHomology k A n
          (a₀ • exteriorPower.ιMulti A n fun i ↦ D k A (a i))) =
      n.factorial • (a₀ * (Matrix.of fun i j ↦ derivs j (a i)).det) := by
  rw [hochschildEvaluationPairing_mk_detCochain_eq_polyvectorPairing, map_smul,
    polyvectorPairing_ιMulti_ιMulti_D, smul_eq_mul]

end Evaluation

end TauCeti
