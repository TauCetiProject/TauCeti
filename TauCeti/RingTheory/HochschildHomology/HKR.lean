/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeRham.Pullback
public import TauCeti.RingTheory.HochschildHomology.Antisymmetrization
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Basic
import TauCeti.RingTheory.Kaehler.AlternatingLift

/-!
# The Hochschild–Kostant–Rosenberg maps on Hochschild homology

Let `R` be a commutative `k`-algebra and `HHₙ(R, R)` its Hochschild homology, an `R`-module through
the coefficients (`TauCeti.hochschildCommHomology`). This file constructs the two `R`-linear maps
comparing it with the differential forms `Ωⁿ = ⋀[R]^n Ω[R⁄k]`, with no hypothesis on `k` or `R`:

* the antisymmetrization map `εₙ : Ωⁿ → HHₙ(R, R)`, which sends `r₀ dr₁ ∧ ⋯ ∧ drₙ` to the class of
  `∑_σ sgn(σ) r₀ ⊗ r_σ(1) ⊗ ⋯ ⊗ r_σ(n)`;
* the projection `πₙ : HHₙ(R, R) → Ωⁿ`, which sends the class of `r₀ ⊗ r₁ ⊗ ⋯ ⊗ rₙ` to
  `r₀ dr₁ ∧ ⋯ ∧ drₙ`.

They satisfy `πₙ ∘ εₙ = n!`, and in degrees zero and one they are inverse isomorphisms, so that
`HH₁(R, R) ≃ Ω[R⁄k]` for every commutative algebra. The Hochschild–Kostant–Rosenberg theorem says
that `εₙ` is an isomorphism in every degree when `R` is smooth.

`TauCeti.normalizedHochschildChains.hkrAntisymmetrization` and
`TauCeti.normalizedHochschildChains.hkrHomologyProjection` are the corresponding maps on the
homology of the normalized Hochschild chains, the complex which carries Connes' operator. The maps
here are defined on the Hochschild complex itself, the complex which computes `Tor` over the
enveloping algebra and which pairs with the Hochschild cochains
(`TauCeti.hochschildEvaluationPairing`).

## Main definitions

* `TauCeti.hochschildCommHomologyToForms`: the projection `πₙ`.
* `TauCeti.formsToHochschildCommHomology`: the antisymmetrization map `εₙ`.
* `TauCeti.hochschildCommHomologyOneEquiv`: the isomorphism `HH₁(R, R) ≃ₗ[R] Ω[R⁄k]`.

## Main results

* `TauCeti.formsToHochschildCommHomology_smul_ιMulti`,
  `TauCeti.hochschildCommHomologyToForms_homologyπ`: the values of the two maps.
* `TauCeti.hochschildCommHomologyToForms_formsToHochschildCommHomology`: `πₙ ∘ εₙ = n!`, and
  `TauCeti.formsToHochschildCommHomology_injective`: `εₙ` is injective when `n!` is a unit.
* `TauCeti.formsToHochschildCommHomology_bijective_of_le_one`: `εₙ` is bijective for `n ≤ 1`.
* `TauCeti.hochschildHomologyMap_formsToHochschildCommHomology`,
  `TauCeti.hochschildCommHomologyToForms_eq_pullback`: both maps are natural in `R`.

## References

* G. Hochschild, B. Kostant, A. Rosenberg, *Differential forms on regular affine algebras*,
  Trans. Amer. Math. Soc. 102 (1962).
* J.-L. Loday, *Cyclic Homology*, §§1.3 and 3.4.
* V. Ginzburg, *Lectures on noncommutative geometry*, arXiv:math/0506603, §9.2.
-/

public section

open CategoryTheory Function MulOpposite PiTensorProduct
open scoped KaehlerDifferential TensorProduct

namespace TauCeti

universe u

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-! ### The projection onto differential forms -/

/-- The `R`-linear map `r₀ ⊗ r₁ ⊗ ⋯ ⊗ rₙ ↦ r₀ dr₁ ∧ ⋯ ∧ drₙ` from the Hochschild chains of a
commutative `k`-algebra `R` to its differential `n`-forms. -/
noncomputable def hochschildChainsToForms (n : ℕ) :
    hochschildChains k R R n →ₗ[R] ⋀[R]^n (Ω[R⁄k]) :=
  LinearMap.liftBaseChange R (PiTensorProduct.lift
    (((normalizedHochschildChains.hkrProjection k R n).compMultilinearMap
      (normalizedHochschildChains.tensor k R n)).curryLeft 1))

variable {k R}

/-- The projection of a pure chain `r₀ ⊗ r₁ ⊗ ⋯ ⊗ rₙ` is `r₀ dr₁ ∧ ⋯ ∧ drₙ`. -/
@[simp]
theorem hochschildChainsToForms_tmul_tprod {n : ℕ} (r₀ : R) (a : Fin n → R) :
    hochschildChainsToForms k R n (r₀ ⊗ₜ tprod k a) =
      r₀ • exteriorPower.ιMulti R n fun i ↦ KaehlerDifferential.D k R (a i) := by
  simp [hochschildChainsToForms]

/-- On pure chains the projection is the projection of normalized Hochschild chains, read on the
tuple `(r₀, …, rₙ)`. -/
private theorem hochschildChainsToForms_tmul_tprod_eq_hkrProjection {n : ℕ} (r₀ : R)
    (a : Fin n → R) :
    hochschildChainsToForms k R n (r₀ ⊗ₜ tprod k a) =
      normalizedHochschildChains.hkrProjection k R n
        (normalizedHochschildChains.tensor k R n (Fin.cons r₀ a)) := by
  simp

/-- The projection onto differential forms vanishes on Hochschild boundaries. -/
@[simp]
theorem hochschildChainsToForms_hochschildBoundary (n : ℕ) (x : hochschildChains k R R (n + 1)) :
    hochschildChainsToForms k R n (hochschildBoundary k R R n x) = 0 := by
  suffices h : (hochschildChainsToForms k R n).restrictScalars k ∘ₗ hochschildBoundary k R R n = 0
    from LinearMap.congr_fun h x
  refine hochschildChains_hom_ext fun r₀ a ↦ ?_
  have h := LinearMap.congr_fun (normalizedHochschildChains.hkrProjection_comp_b k R n)
    (normalizedHochschildChains.tensor k R (n + 1) (Fin.cons r₀ a))
  simpa only [LinearMap.comp_apply, LinearMap.zero_apply, normalizedHochschildChains.b_tensor,
    map_sum, map_zsmul, LinearMap.restrictScalars_apply, hochschildBoundary_self_tmul_tprod,
    hochschildChainsToForms_tmul_tprod_eq_hkrProjection, Fin.cons_self_tail] using h

/-- The projection of an antisymmetrized chain is `n!` times a form:
`∑_σ sgn(σ) r₀ ⊗ r_σ(1) ⊗ ⋯ ⊗ r_σ(n) ↦ n! r₀ dr₁ ∧ ⋯ ∧ drₙ`. -/
@[simp]
theorem hochschildChainsToForms_antisymmetrizedHochschildChain {n : ℕ} (r₀ : R) (a : Fin n → R) :
    hochschildChainsToForms k R n (antisymmetrizedHochschildChain k R R n r₀ a) =
      n.factorial • r₀ • exteriorPower.ιMulti R n fun i ↦ KaehlerDifferential.D k R (a i) := by
  rw [← normalizedHochschildChains.hkrProjection_antisymmetrizedChain,
    normalizedHochschildChains.antisymmetrizedChain_apply, antisymmetrizedHochschildChain_apply]
  simp only [map_sum, Units.smul_def, map_zsmul,
    hochschildChainsToForms_tmul_tprod_eq_hkrProjection]

variable (k R) in
/-- **The Hochschild–Kostant–Rosenberg projection** `πₙ : HHₙ(R, R) → Ωⁿ`, the `R`-linear map
sending the class of a cycle `∑ r₀ ⊗ r₁ ⊗ ⋯ ⊗ rₙ` to `∑ r₀ dr₁ ∧ ⋯ ∧ drₙ`. -/
noncomputable def hochschildCommHomologyToForms (n : ℕ) :
    hochschildCommHomology k R R n →ₗ[R] ⋀[R]^n (Ω[R⁄k]) :=
  ((hochschildCommChainComplex k R R).descHomology (M := ModuleCat.of R (⋀[R]^n (Ω[R⁄k])))
    (ModuleCat.ofHom (hochschildChainsToForms k R n)) (n + 1) (ChainComplex.prev ℕ n) <| by
      rw [hochschildCommChainComplex_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
        (congrArg _ (hochschildCommBoundary_apply n x)).trans
          (hochschildChainsToForms_hochschildBoundary n x))).hom

/-- The projection of the class of a cycle is the projection of its underlying chain. -/
@[simp]
theorem hochschildCommHomologyToForms_homologyπ {n : ℕ}
    (z : (hochschildCommChainComplex k R R).cycles n) :
    hochschildCommHomologyToForms k R n ((hochschildCommChainComplex k R R).homologyπ n z) =
      hochschildChainsToForms k R n ((hochschildCommChainComplex k R R).iCycles n z) :=
  ConcreteCategory.congr_hom ((hochschildCommChainComplex k R R).homologyπ_descHomology
    (M := ModuleCat.of R (⋀[R]^n (Ω[R⁄k]))) (ModuleCat.ofHom (hochschildChainsToForms k R n))
    (n + 1) (ChainComplex.prev ℕ n) _) z

/-! ### The antisymmetrization map -/

/-- The action of `r` on a cycle is the action of `r` on the coefficient. -/
theorem smul_hochschildCommAntisymmetrizedCycle {n : ℕ} (r r₀ : R) (a : Fin n → R) :
    r • hochschildCommAntisymmetrizedCycle k r₀ a =
      hochschildCommAntisymmetrizedCycle k (r * r₀) a := by
  refine HomologicalComplex.moduleCat_iCycles_injective _ _ ?_
  rw [map_smul, iCycles_hochschildCommAntisymmetrizedCycle,
    iCycles_hochschildCommAntisymmetrizedCycle]
  exact smul_antisymmetrizedHochschildChain r r₀ a

/-- **The Leibniz rule for antisymmetrized classes** in every argument after the coefficient. -/
theorem homologyπ_hochschildCommAntisymmetrizedCycle_update_mul {n : ℕ} (r₀ x y : R)
    (a : Fin n → R) (i : Fin n) :
    (hochschildCommChainComplex k R R).homologyπ n
        (hochschildCommAntisymmetrizedCycle k r₀ (update a i (x * y))) =
      x • (hochschildCommChainComplex k R R).homologyπ n
          (hochschildCommAntisymmetrizedCycle k r₀ (update a i y)) +
        y • (hochschildCommChainComplex k R R).homologyπ n
          (hochschildCommAntisymmetrizedCycle k r₀ (update a i x)) := by
  rw [← map_smul, ← map_smul, ← map_add,
    (hochschildCommChainComplex k R R).moduleCat_homologyπ_eq_iff (ChainComplex.prev ℕ n)]
  obtain ⟨c, hc⟩ := antisymmetrizedHochschildChain_update_mul_sub_mem_range (k := k) r₀ x y a i
  refine ⟨c, ?_⟩
  rw [hochschildCommChainComplex_d, map_add, map_smul, map_smul,
    iCycles_hochschildCommAntisymmetrizedCycle, iCycles_hochschildCommAntisymmetrizedCycle,
    iCycles_hochschildCommAntisymmetrizedCycle]
  exact (hochschildCommBoundary_apply n c).trans (hc.trans (sub_sub _ _ _))

variable (k R) in
/-- The class of the antisymmetrized chain with coefficient `1`, as an alternating map over `k`.
The homology is a module over `R`; its `k`-module structure is the restriction along `k → R`. -/
private noncomputable def antisymmetrizedClass (n : ℕ) :
    letI := Module.compHom (hochschildCommHomology k R R n) (algebraMap k R)
    R [⋀^Fin n]→ₗ[k] hochschildCommHomology k R R n :=
  letI := Module.compHom (hochschildCommHomology k R R n) (algebraMap k R)
  { toFun a := (hochschildCommChainComplex k R R).homologyπ n
      (hochschildCommAntisymmetrizedCycle k 1 a)
    map_update_add' a i x y := by
      rw [← map_add]
      congr 1
      refine HomologicalComplex.moduleCat_iCycles_injective _ _ ?_
      rw [map_add]
      simp only [iCycles_hochschildCommAntisymmetrizedCycle]
      exact (antisymmetrizedHochschildChain k R R n 1).map_update_add a i x y
    map_update_smul' a i c x := by
      -- The action of `c` on the homology is by definition that of its image in `R`.
      change _ = algebraMap k R c • (hochschildCommChainComplex k R R).homologyπ n
        (hochschildCommAntisymmetrizedCycle k 1 (update a i x))
      rw [← map_smul]
      congr 1
      refine HomologicalComplex.moduleCat_iCycles_injective _ _ ?_
      rw [map_smul]
      simp only [iCycles_hochschildCommAntisymmetrizedCycle]
      exact ((antisymmetrizedHochschildChain k R R n 1).map_update_smul a i c x).trans
        (algebraMap_smul R c _).symm
    map_eq_zero_of_eq' a i j h hij := by
      rw [← map_zero ((hochschildCommChainComplex k R R).homologyπ n).hom]
      refine congrArg _ (HomologicalComplex.moduleCat_iCycles_injective _ _ ?_)
      rw [iCycles_hochschildCommAntisymmetrizedCycle, map_zero]
      exact (antisymmetrizedHochschildChain k R R n 1).map_eq_zero_of_eq a h hij }

variable (k R) in
/-- **The antisymmetrization map** `εₙ : Ωⁿ → HHₙ(R, R)` of a commutative `k`-algebra `R`, the
`R`-linear map sending `r₀ dr₁ ∧ ⋯ ∧ drₙ` to the class of the cycle
`∑_σ sgn(σ) r₀ ⊗ r_σ(1) ⊗ ⋯ ⊗ r_σ(n)`
(`TauCeti.formsToHochschildCommHomology_smul_ιMulti`). -/
noncomputable def formsToHochschildCommHomology (n : ℕ) :
    ⋀[R]^n (Ω[R⁄k]) →ₗ[R] hochschildCommHomology k R R n :=
  letI := Module.compHom (hochschildCommHomology k R R n) (algebraMap k R)
  haveI : IsScalarTower k R (hochschildCommHomology k R R n) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  KaehlerDifferential.liftExteriorPower (antisymmetrizedClass k R n)
    fun a i x y ↦ homologyπ_hochschildCommAntisymmetrizedCycle_update_mul 1 x y a i

/-- The antisymmetrization map sends `dr₁ ∧ ⋯ ∧ drₙ` to the class of
`∑_σ sgn(σ) 1 ⊗ r_σ(1) ⊗ ⋯ ⊗ r_σ(n)`. -/
@[simp]
theorem formsToHochschildCommHomology_ιMulti {n : ℕ} (a : Fin n → R) :
    formsToHochschildCommHomology k R n
        (exteriorPower.ιMulti R n fun i ↦ KaehlerDifferential.D k R (a i)) =
      (hochschildCommChainComplex k R R).homologyπ n
        (hochschildCommAntisymmetrizedCycle k 1 a) :=
  letI := Module.compHom (hochschildCommHomology k R R n) (algebraMap k R)
  haveI : IsScalarTower k R (hochschildCommHomology k R R n) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  KaehlerDifferential.liftExteriorPower_ιMulti_D (antisymmetrizedClass k R n) _ a

/-- The antisymmetrization map sends `r₀ dr₁ ∧ ⋯ ∧ drₙ` to the class of
`∑_σ sgn(σ) r₀ ⊗ r_σ(1) ⊗ ⋯ ⊗ r_σ(n)`. -/
theorem formsToHochschildCommHomology_smul_ιMulti {n : ℕ} (r₀ : R) (a : Fin n → R) :
    formsToHochschildCommHomology k R n
        (r₀ • exteriorPower.ιMulti R n fun i ↦ KaehlerDifferential.D k R (a i)) =
      (hochschildCommChainComplex k R R).homologyπ n
        (hochschildCommAntisymmetrizedCycle k r₀ a) := by
  rw [map_smul, formsToHochschildCommHomology_ιMulti, ← map_smul,
    smul_hochschildCommAntisymmetrizedCycle, mul_one]

/-- **`πₙ ∘ εₙ = n!`**: the projection of the antisymmetrization of a form `ω` is `n! ω`. -/
@[simp]
theorem hochschildCommHomologyToForms_formsToHochschildCommHomology {n : ℕ}
    (ω : ⋀[R]^n (Ω[R⁄k])) :
    hochschildCommHomologyToForms k R n (formsToHochschildCommHomology k R n ω) =
      n.factorial • ω := by
  suffices h : hochschildCommHomologyToForms k R n ∘ₗ formsToHochschildCommHomology k R n =
      n.factorial • LinearMap.id from LinearMap.congr_fun h ω
  refine KaehlerDifferential.exteriorPower_hom_ext fun a ↦ ?_
  simp [comp_def]

/-- When `n!` is a unit in `R`, the antisymmetrization map is injective. -/
theorem formsToHochschildCommHomology_injective {n : ℕ} (h : IsUnit (n.factorial : R)) :
    Injective (formsToHochschildCommHomology k R n) := by
  refine Injective.of_comp (f := hochschildCommHomologyToForms k R n) fun ω η hωη ↦ ?_
  simp only [comp_apply, hochschildCommHomologyToForms_formsToHochschildCommHomology,
    ← Nat.cast_smul_eq_nsmul R] at hωη
  exact h.smul_left_cancel.mp hωη

/-! ### Degrees zero and one -/

/-- In degrees zero and one every Hochschild chain of a commutative algebra is a cycle. -/
private theorem hochschildCommChainComplex_d_eq_zero_of_le_one {n : ℕ} (hn : n ≤ 1) (m : ℕ) :
    (hochschildCommChainComplex k R R).d n m = 0 := by
  by_cases h : m + 1 = n
  · obtain rfl : m = 0 := by omega
    obtain rfl := h
    rw [hochschildCommChainComplex_d]
    exact ModuleCat.hom_ext <| LinearMap.ext fun c ↦ (hochschildCommBoundary_apply 0 c).trans
      (LinearMap.congr_fun (hochschildBoundary_zero_eq_zero k R R) c)
  · exact HomologicalComplex.shape _ _ _ h

/-- In degrees zero and one the antisymmetrization map is a left inverse of the projection onto
forms: `εₙ ∘ πₙ = id`. -/
theorem formsToHochschildCommHomology_hochschildCommHomologyToForms_of_le_one {n : ℕ}
    (hn : n ≤ 1) (x : hochschildCommHomology k R R n) :
    formsToHochschildCommHomology k R n (hochschildCommHomologyToForms k R n x) = x := by
  let K := hochschildCommChainComplex k R R
  -- Every chain is a cycle, so taking classes is a linear map on all chains.
  let cl : hochschildChains k R R n →ₗ[R] hochschildCommHomology k R R n :=
    K.moduleCatHomologyClass rfl LinearMap.id fun z ↦ by
      rw [hochschildCommChainComplex_d_eq_zero_of_le_one hn]; rfl
  have hcl (z : K.cycles n) : cl (K.iCycles n z) = K.homologyπ n z :=
    (K.moduleCatHomologyClass_apply _ _ _ _).trans <| congrArg (K.homologyπ n) <|
      HomologicalComplex.moduleCat_iCycles_injective _ _
        (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _)
  -- The class map is `εₙ ∘ πₙ` on chains, since both agree on pure tensors.
  have h (c : hochschildChains k R R n) :
      formsToHochschildCommHomology k R n (hochschildChainsToForms k R n c) = cl c := by
    induction c using TensorProduct.inductionOn with
    | add c c' hc hc' => rw [map_add, map_add, map_add, hc, hc']
    | tmul r₀ t =>
      induction t using PiTensorProduct.induction_on with
      | add t t' ht ht' => rw [TensorProduct.tmul_add, map_add, map_add, map_add, ht, ht']
      | smul_tprod c a =>
        rw [← TensorProduct.smul_tmul, hochschildChainsToForms_tmul_tprod,
          formsToHochschildCommHomology_smul_ιMulti, ← antisymmetrizedHochschildChain_of_le_one hn,
          ← iCycles_hochschildCommAntisymmetrizedCycle]
        exact (hcl _).symm
  obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective n x
  rw [hochschildCommHomologyToForms_homologyπ]
  exact (h _).trans (hcl z)

/-- In degrees zero and one the antisymmetrization map is bijective, for every commutative
algebra. -/
theorem formsToHochschildCommHomology_bijective_of_le_one {n : ℕ} (hn : n ≤ 1) :
    Bijective (formsToHochschildCommHomology k R n) :=
  bijective_iff_has_inverse.2 ⟨hochschildCommHomologyToForms k R n, fun ω ↦ by
    simp [Nat.factorial_eq_one.2 hn],
    formsToHochschildCommHomology_hochschildCommHomologyToForms_of_le_one hn⟩

/-- In degree zero the antisymmetrization map sends `r`, as a `0`-form, to the class of the
`0`-chain `r`: it is the identity of `R` under `Ω⁰ ≃ R` and `HH₀(R, R) = R`. -/
theorem formsToHochschildCommHomology_zeroEquiv_symm (r : R) (a : Fin 0 → R) :
    formsToHochschildCommHomology k R 0 ((exteriorPower.zeroEquiv R (Ω[R⁄k])).symm r) =
      (hochschildCommChainComplex k R R).homologyπ 0
        (hochschildCommAntisymmetrizedCycle k r a) := by
  rw [← formsToHochschildCommHomology_smul_ιMulti]
  refine congrArg _ ((LinearEquiv.symm_apply_eq _).2 ?_)
  rw [map_smul, exteriorPower.zeroEquiv_ιMulti, smul_eq_mul, mul_one]

/-- In degree one the antisymmetrized cycle is the cycle `r₀ ⊗ r`. -/
theorem hochschildCommAntisymmetrizedCycle_one (r₀ : R) (a : Fin 1 → R) :
    hochschildCommAntisymmetrizedCycle k r₀ a = hochschildCommTmulCycle k r₀ (a 0) := by
  have ha : a = ![a 0] := by
    ext j
    fin_cases j
    rfl
  refine HomologicalComplex.moduleCat_iCycles_injective _ _ ?_
  rw [iCycles_hochschildCommAntisymmetrizedCycle, iCycles_hochschildCommTmulCycle,
    antisymmetrizedHochschildChain_of_le_one le_rfl]
  exact congrArg (fun b ↦ r₀ ⊗ₜ[k] tprod k b) ha

variable (k R) in
/-- **First Hochschild homology is the module of Kähler differentials**: for every commutative
`k`-algebra `R`, the `R`-linear isomorphism `HH₁(R, R) ≃ Ω[R⁄k]` sending the class of `r₀ ⊗ r` to
`r₀ dr`. -/
noncomputable def hochschildCommHomologyOneEquiv :
    hochschildCommHomology k R R 1 ≃ₗ[R] Ω[R⁄k] :=
  LinearEquiv.ofLinearMap (hochschildCommHomologyToForms k R 1)
      (formsToHochschildCommHomology k R 1)
      (LinearMap.ext fun ω ↦ by simp)
      (LinearMap.ext <|
        formsToHochschildCommHomology_hochschildCommHomologyToForms_of_le_one le_rfl) ≪≫ₗ
    exteriorPower.oneEquiv R (Ω[R⁄k])

/-- The isomorphism `HH₁(R, R) ≃ Ω[R⁄k]` is the projection onto `1`-forms. -/
theorem hochschildCommHomologyOneEquiv_apply (x : hochschildCommHomology k R R 1) :
    hochschildCommHomologyOneEquiv k R x =
      exteriorPower.oneEquiv R (Ω[R⁄k]) (hochschildCommHomologyToForms k R 1 x) :=
  (rfl)

/-- The isomorphism `HH₁(R, R) ≃ Ω[R⁄k]` sends the class of `r₀ ⊗ r` to `r₀ dr`. -/
@[simp]
theorem hochschildCommHomologyOneEquiv_homologyπ_hochschildCommTmulCycle (r₀ r : R) :
    hochschildCommHomologyOneEquiv k R ((hochschildCommChainComplex k R R).homologyπ 1
      (hochschildCommTmulCycle k r₀ r)) = r₀ • KaehlerDifferential.D k R r := by
  rw [hochschildCommHomologyOneEquiv_apply, hochschildCommHomologyToForms_homologyπ,
    iCycles_hochschildCommTmulCycle]
  refine (congrArg _ (hochschildChainsToForms_tmul_tprod r₀ ![r])).trans ?_
  simp

/-- The inverse of `HH₁(R, R) ≃ Ω[R⁄k]` sends `r₀ dr` to the class of `r₀ ⊗ r`. -/
theorem hochschildCommHomologyOneEquiv_symm_smul_D (r₀ r : R) :
    (hochschildCommHomologyOneEquiv k R).symm (r₀ • KaehlerDifferential.D k R r) =
      (hochschildCommChainComplex k R R).homologyπ 1 (hochschildCommTmulCycle k r₀ r) := by
  rw [LinearEquiv.symm_apply_eq, hochschildCommHomologyOneEquiv_homologyπ_hochschildCommTmulCycle]

/-! ### Naturality -/

section Naturality

variable {S : Type u} [CommRing S] [Algebra k S] (φ : R →ₐ[k] S)

/-- The projection onto differential forms is natural in the algebra, on Hochschild chains. -/
@[simp]
theorem hochschildChainsToForms_hochschildChainsMap {n : ℕ} (x : hochschildChains k R R n) :
    hochschildChainsToForms k S n (hochschildChainsMap φ φ.toLinearMap n x) =
      DeRham.pullback φ n (hochschildChainsToForms k R n x) := by
  suffices h : (hochschildChainsToForms k S n).restrictScalars k ∘ₗ
      hochschildChainsMap φ φ.toLinearMap n =
        DeRham.pullbackLinear φ n ∘ₗ (hochschildChainsToForms k R n).restrictScalars k from
    (LinearMap.congr_fun h x).trans (DeRham.pullbackLinear_apply φ _)
  refine hochschildChains_hom_ext fun r₀ a ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, hochschildChainsMap_tmul_tprod,
    hochschildChainsToForms_tmul_tprod, DeRham.pullbackLinear_apply, map_smulₛₗ,
    DeRham.pullback_ιMulti, comp_def, KaehlerDifferential.mapSemilinear_D,
    AlgHom.toLinearMap_apply, RingHom.coe_coe]

variable (k R) in
/-- The identification of the Hochschild homology of `R` as an `R`-module with that over `k`, as an
additive map. -/
private noncomputable def toBase (n : ℕ) :
    hochschildCommHomology k R R n →+ hochschildHomology k R R n :=
  (hochschildCommHomologyRestrictScalarsIso k R R n).hom.hom.toAddMonoidHom

/-- The identification with Hochschild homology over `k` sends the class of a cycle to the class of
any cycle with the same underlying chain. -/
private theorem toBase_homologyπ {n : ℕ} (z : (hochschildCommChainComplex k R R).cycles n)
    (w : (hochschildChainComplex k R R).cycles n)
    (h : (hochschildChainComplex k R R).iCycles n w =
      (hochschildCommChainComplex k R R).iCycles n z) :
    toBase k R n ((hochschildCommChainComplex k R R).homologyπ n z) =
      (hochschildChainComplex k R R).homologyπ n w :=
  hochschildCommHomologyRestrictScalarsIso_hom_homologyπ z w h

/-- A chain is a cycle of the complex of `R`-modules exactly when it is a cycle over `k`. -/
private theorem hochschildCommChainComplex_d_apply_eq_zero_iff {n m : ℕ}
    (c : hochschildChains k R R n) :
    (hochschildCommChainComplex k R R).d n m c = 0 ↔
      (hochschildChainComplex k R R).d n m c = 0 := by
  by_cases h : m + 1 = n
  · subst h
    rw [hochschildCommChainComplex_d, hochschildChainComplex_d]
    exact Eq.congr_left (hochschildCommBoundary_apply m c)
  · rw [HomologicalComplex.shape _ _ _ h, HomologicalComplex.shape _ _ _ h]
    exact iff_of_true rfl rfl

/-- The map induced on Hochschild homology by a homomorphism `φ` of commutative algebras sends the
class of a cycle `z` to the class of any cycle `w` whose underlying chain is the image of that of
`z`. -/
private theorem hochschildHomologyMap_toBase_homologyπ {n : ℕ}
    (z : (hochschildCommChainComplex k R R).cycles n)
    (w : (hochschildCommChainComplex k S S).cycles n)
    (h : (hochschildCommChainComplex k S S).iCycles n w =
      hochschildChainsMap φ φ.toLinearMap n ((hochschildCommChainComplex k R R).iCycles n z)) :
    hochschildHomologyMap φ φ.toLinearMap (map_mul φ) (fun a m ↦ map_mul φ m a) n
        (toBase k R n ((hochschildCommChainComplex k R R).homologyπ n z)) =
      toBase k S n ((hochschildCommChainComplex k S S).homologyπ n w) := by
  let z' := (hochschildChainComplex k R R).moduleCatCyclesMk _ _ rfl
    ((hochschildCommChainComplex_d_apply_eq_zero_iff _).1
      ((hochschildCommChainComplex k R R).moduleCat_d_iCycles_apply n _ z))
  have hz' : (hochschildChainComplex k R R).iCycles n z' =
      (hochschildCommChainComplex k R R).iCycles n z :=
    HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
  rw [toBase_homologyπ z z' hz']
  refine (hochschildHomologyMap_homologyπ φ φ.toLinearMap _ _ n z').trans
    (toBase_homologyπ w _ ?_).symm
  rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply, hz', h]
  exact LinearMap.congr_fun (hochschildChainComplexMap_f_hom φ φ.toLinearMap _ _ n) _

/-- The image of the underlying chain of a cycle under a homomorphism of commutative algebras
underlies a cycle. -/
private theorem exists_iCycles_eq_hochschildChainsMap {n : ℕ}
    (z : (hochschildCommChainComplex k R R).cycles n) :
    ∃ w : (hochschildCommChainComplex k S S).cycles n,
      (hochschildCommChainComplex k S S).iCycles n w =
        hochschildChainsMap φ φ.toLinearMap n ((hochschildCommChainComplex k R R).iCycles n z) := by
  let f := hochschildChainComplexMap φ φ.toLinearMap (map_mul φ) (fun a m ↦ map_mul φ m a)
  have hz := (hochschildCommChainComplex_d_apply_eq_zero_iff _).1
    ((hochschildCommChainComplex k R R).moduleCat_d_iCycles_apply n
      ((ComplexShape.down ℕ).next n) z)
  exact ⟨_, (HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ rfl
    ((hochschildCommChainComplex_d_apply_eq_zero_iff _).2
      (f.d_apply_eq_zero_of_d_apply_eq_zero n _ _ hz))).trans
        (LinearMap.congr_fun (hochschildChainComplexMap_f_hom φ φ.toLinearMap _ _ n) _)⟩

/-- **Naturality of the antisymmetrization map**: the map induced by `φ` on Hochschild homology
sends `εₙ ω` to `εₙ (φ^* ω)`. The map induced by `φ` is defined on Hochschild homology over `k`, so
both sides are read there through `TauCeti.hochschildCommHomologyRestrictScalarsIso`. -/
theorem hochschildHomologyMap_formsToHochschildCommHomology {n : ℕ} (ω : ⋀[R]^n (Ω[R⁄k])) :
    hochschildHomologyMap φ φ.toLinearMap (map_mul φ) (fun a m ↦ map_mul φ m a) n
        ((hochschildCommHomologyRestrictScalarsIso k R R n).hom
          (formsToHochschildCommHomology k R n ω)) =
      (hochschildCommHomologyRestrictScalarsIso k S S n).hom
        (formsToHochschildCommHomology k S n (DeRham.pullback φ n ω)) := by
  suffices h : hochschildHomologyMap φ φ.toLinearMap (map_mul φ) (fun a m ↦ map_mul φ m a) n
      (toBase k R n (formsToHochschildCommHomology k R n ω)) =
        toBase k S n (formsToHochschildCommHomology k S n (DeRham.pullback φ n ω)) from h
  induction ω using DeRham.induction_elementary with
  | zero => simp only [map_zero]
  | add ω η hω hη => simp only [map_add, hω, hη]
  | elem r₀ a =>
    rw [DeRham.pullback_elementary, DeRham.elementary_def, DeRham.elementary_def,
      formsToHochschildCommHomology_smul_ιMulti, formsToHochschildCommHomology_smul_ιMulti]
    refine hochschildHomologyMap_toBase_homologyπ φ _ _ ?_
    rw [iCycles_hochschildCommAntisymmetrizedCycle, iCycles_hochschildCommAntisymmetrizedCycle]
    exact (hochschildChainsMap_antisymmetrizedHochschildChain φ φ.toLinearMap r₀ a).symm

/-- **Naturality of the projection onto forms**: if the map induced by `φ` on Hochschild homology
sends `x` to `y`, then `πₙ y = φ^* (πₙ x)`. The map induced by `φ` is defined on Hochschild homology
over `k`, so `x` and `y` are read there through
`TauCeti.hochschildCommHomologyRestrictScalarsIso`. -/
theorem hochschildCommHomologyToForms_eq_pullback {n : ℕ} {x : hochschildCommHomology k R R n}
    {y : hochschildCommHomology k S S n}
    (h : hochschildHomologyMap φ φ.toLinearMap (map_mul φ) (fun a m ↦ map_mul φ m a) n
        ((hochschildCommHomologyRestrictScalarsIso k R R n).hom x) =
      (hochschildCommHomologyRestrictScalarsIso k S S n).hom y) :
    hochschildCommHomologyToForms k S n y =
      DeRham.pullback φ n (hochschildCommHomologyToForms k R n x) := by
  obtain ⟨z, rfl⟩ := (hochschildCommChainComplex k R R).moduleCat_homologyπ_surjective n x
  obtain ⟨w, hw⟩ := exists_iCycles_eq_hochschildChainsMap φ z
  have hy : y = (hochschildCommChainComplex k S S).homologyπ n w :=
    (ConcreteCategory.bijective_of_isIso (hochschildCommHomologyRestrictScalarsIso k S S n).hom).1
      (h.symm.trans (hochschildHomologyMap_toBase_homologyπ φ z w hw))
  rw [hy, hochschildCommHomologyToForms_homologyπ, hochschildCommHomologyToForms_homologyπ, hw]
  exact hochschildChainsToForms_hochschildChainsMap φ _

end Naturality

end TauCeti
