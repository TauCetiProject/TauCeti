/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.TensorProduct.Quotient
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.Ideal.Maps

import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Exactness
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap

/-!
# Module adic completion vs. completion along an extended ideal

Let `S` be a commutative `R`-algebra, `I` an ideal of `R`, and `M` an `S`-module with
`[IsScalarTower R S M]`. Since `I ^ n • (⊤ : Submodule R M)` and
`(I.map (algebraMap R S)) ^ n • (⊤ : Submodule S M)` agree as `R`-submodules
(`Submodule.restrictScalars_map_smul_eq`), `AdicCompletion I M` and
`AdicCompletion (I.map (algebraMap R S)) M` are canonically `R`-linearly isomorphic without
Noetherian or finite-generation hypotheses. This bridges module-level exactness with
`AdicCompletion.mapₐ`, yielding Artin–Rees injectivity `AdicCompletion.mapₐ_ofId_injective`.

## Main definitions and results

* `AdicCompletion.mapAlgebraMapLinearEquiv`: `AdicCompletion I M ≃ₗ[R] AdicCompletion (I S) M`,
  characterized on arbitrary coordinates by `val_mapAlgebraMapLinearEquiv` and
  `val_mapAlgebraMapLinearEquiv_symm`, on Cauchy sequences by `val_mapAlgebraMapLinearEquiv_mk`
  and `val_mapAlgebraMapLinearEquiv_symm_mk`, and on `AdicCompletion.of` by
  `mapAlgebraMapLinearEquiv_of` and `mapAlgebraMapLinearEquiv_symm_of`.
* `AdicCompletion.mapAlgebraMapLinearEquiv_map_restrictScalars`,
  `AdicCompletion.mapAlgebraMapLinearEquiv_map_algebraLinearMap`, and
  `AdicCompletion.mapAlgebraMapLinearEquiv_map_algHom`: naturality for `S`-linear maps,
  `Algebra.linearMap R S`, and `R`-algebra homomorphisms.
* `AdicCompletion.mapₐ_ofId_injective`: injectivity of `AdicCompletion.mapₐ (Algebra.ofId R S)` for
  a module-finite faithful extension `S` of a Noetherian ring `R`.
* `AdicCompletion.eq_zero_of_sum_algebraMap_basis_mul_mapₐ_eq_zero`: a basis of `S` over `R` stays
  linearly independent over the completion of `R` along `I` in the completion of `S` along an ideal
  `I'` contained in the extension of `I`.
* `AdicCompletion.mapₐ_surjective`: surjectivity of `AdicCompletion.mapₐ f hf` when `f` is
  surjective modulo `I'` and `I' ≤ I.map f`.
* `AdicCompletion.quotientTensorEquiv`: if `I` is finitely generated and `K` is an ideal of `R`
  containing a power of `I`, then `S` and its completion along the extended ideal have the same base
  change to `R ⧸ K`. This inverts the base change of the completion map and is compatible with
  enlarging `K` (`AdicCompletion.factorₐ_quotientTensorEquiv`).

## References

* N. Bourbaki, *Commutative Algebra*, Chapter III, §2, no. 6.
* H. Matsumura, *Commutative Ring Theory*, §8.
-/

public section

namespace AdicCompletion

section Module

variable {R : Type*} [CommRing R] (I : Ideal R) (S M : Type*) [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- Completing an `S`-module `M` as an `R`-module along `I` is canonically `R`-linearly isomorphic
to completing `M` as an `S`-module along the extended ideal `I.map (algebraMap R S)`. -/
noncomputable def mapAlgebraMapLinearEquiv :
    AdicCompletion I M ≃ₗ[R] AdicCompletion (I.map (algebraMap R S)) M :=
  let e (n : ℕ) :=
    Submodule.quotEquivOfEqRestrictScalars (I ^ n • ⊤ : Submodule R M)
      ((I.map (algebraMap R S)) ^ n • ⊤ : Submodule S M)
      (by rw [← Ideal.map_pow, Submodule.restrictScalars_map_smul_eq,
        Submodule.restrictScalars_top])
  { toFun := fun x ↦ ⟨fun n ↦ e n (x.val n), fun {m n} hmn ↦ by
      dsimp only
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
      have hx : x.val m = transitionMap I M hmn (x.val n) := (x.property hmn).symm
      simp [e, hx, ← ha]⟩
    invFun := fun y ↦ ⟨fun n ↦ (e n).symm (y.val n), fun {m n} hmn ↦ by
      dsimp only
      obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (y.val n)
      have hy : y.val m = transitionMap (I.map (algebraMap R S)) M hmn (y.val n) :=
        (y.property hmn).symm
      simp [e, hy, ← ha]⟩
    map_add' := fun x y ↦ ext fun n ↦ map_add (e n) (x.val n) (y.val n)
    map_smul' := fun r x ↦ ext fun n ↦ map_smul (e n) r (x.val n)
    left_inv := fun x ↦ ext fun n ↦ (e n).symm_apply_apply (x.val n)
    right_inv := fun y ↦ ext fun n ↦ (e n).apply_symm_apply (y.val n) }

/-- The `n`-th coordinate of `mapAlgebraMapLinearEquiv I S M x` transports `x.val n` along
`Submodule.quotEquivOfEqRestrictScalars`. -/
@[simp] theorem val_mapAlgebraMapLinearEquiv (x : AdicCompletion I M) (n : ℕ) :
    (mapAlgebraMapLinearEquiv I S M x).val n =
      Submodule.quotEquivOfEqRestrictScalars (I ^ n • ⊤ : Submodule R M)
        ((I.map (algebraMap R S)) ^ n • ⊤ : Submodule S M)
        (by rw [← Ideal.map_pow, Submodule.restrictScalars_map_smul_eq,
          Submodule.restrictScalars_top]) (x.val n) :=
  (rfl)

/-- The `n`-th coordinate of `(mapAlgebraMapLinearEquiv I S M).symm y` transports `y.val n`
backward along `Submodule.quotEquivOfEqRestrictScalars`. -/
@[simp] theorem val_mapAlgebraMapLinearEquiv_symm
    (y : AdicCompletion (I.map (algebraMap R S)) M) (n : ℕ) :
    ((mapAlgebraMapLinearEquiv I S M).symm y).val n =
      (Submodule.quotEquivOfEqRestrictScalars (I ^ n • ⊤ : Submodule R M)
        ((I.map (algebraMap R S)) ^ n • ⊤ : Submodule S M)
        (by rw [← Ideal.map_pow, Submodule.restrictScalars_map_smul_eq,
          Submodule.restrictScalars_top])).symm (y.val n) :=
  (rfl)

/-- On a Cauchy sequence `c`, the `n`-th coordinate of `mapAlgebraMapLinearEquiv I S M (mk I M c)`
is the class of `c n` modulo `(I.map (algebraMap R S)) ^ n • ⊤`. -/
theorem val_mapAlgebraMapLinearEquiv_mk (c : AdicCauchySequence I M) (n : ℕ) :
    (mapAlgebraMapLinearEquiv I S M (mk I M c)).val n = Submodule.Quotient.mk (c n) := by
  simp

/-- On a Cauchy sequence `c`, the `n`-th coordinate of
`(mapAlgebraMapLinearEquiv I S M).symm (mk (I.map (algebraMap R S)) M c)` is `c n` mod `I ^ n • ⊤`.
-/
theorem val_mapAlgebraMapLinearEquiv_symm_mk
    (c : AdicCauchySequence (I.map (algebraMap R S)) M) (n : ℕ) :
    ((mapAlgebraMapLinearEquiv I S M).symm (mk (I.map (algebraMap R S)) M c)).val n =
      Submodule.Quotient.mk (c n) := by
  simp

/-- `mapAlgebraMapLinearEquiv` commutes with `AdicCompletion.of`. -/
@[simp] theorem mapAlgebraMapLinearEquiv_of (m : M) :
    mapAlgebraMapLinearEquiv I S M (of I M m) = of (I.map (algebraMap R S)) M m :=
  ext fun _ ↦ by simp

/-- The inverse of `mapAlgebraMapLinearEquiv` commutes with `AdicCompletion.of`. -/
@[simp] theorem mapAlgebraMapLinearEquiv_symm_of (m : M) :
    (mapAlgebraMapLinearEquiv I S M).symm (of (I.map (algebraMap R S)) M m) = of I M m :=
  ext fun _ ↦ by simp

/-- `mapAlgebraMapLinearEquiv` commutes with completions of `S`-linear maps. -/
theorem mapAlgebraMapLinearEquiv_map_restrictScalars {N : Type*} [AddCommGroup N] [Module R N]
    [Module S N] [IsScalarTower R S N] (f : M →ₗ[S] N) (x : AdicCompletion I M) :
    mapAlgebraMapLinearEquiv I S N (map I (f.restrictScalars R) x) =
      map (I.map (algebraMap R S)) f (mapAlgebraMapLinearEquiv I S M x) := by
  refine ext fun n ↦ ?_
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  simp [← hm]

end Module

section Algebra

variable {R S S' : Type*} [CommRing R] [CommRing S] [CommRing S'] [Algebra R S] [Algebra R S']
  (I : Ideal R)

/-- On an `R`-algebra `S`, `mapAlgebraMapLinearEquiv` intertwines the module-level completion of
`Algebra.linearMap R S` with `AdicCompletion.mapₐ (Algebra.ofId R S)`. -/
@[simp] theorem mapAlgebraMapLinearEquiv_map_algebraLinearMap (x : AdicCompletion I R) :
    mapAlgebraMapLinearEquiv I S S (map I (Algebra.linearMap R S) x) =
      mapₐ (Algebra.ofId R S)
        (fun _ hx ↦ Ideal.mem_comap.mpr (Ideal.mem_map_of_mem (algebraMap R S) hx)) x := by
  refine ext_evalₐ fun n ↦ ?_
  rw [evalₐ_mapₐ, ← factor_eval_eq_evalₐ _ _ ((Ideal.smul_eq_mul _ _).trans_le Ideal.mul_le_left),
    ← factor_eval_eq_evalₐ I x ((Ideal.smul_eq_mul _ _).trans_le Ideal.mul_le_left),
    eval_apply, eval_apply, val_mapAlgebraMapLinearEquiv, map_val_apply]
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [← hr, LinearMap.reduceModIdeal_apply, Submodule.quotEquivOfEqRestrictScalars_mk,
    ← Submodule.mkQ_apply, Submodule.factor_mk, ← Submodule.mkQ_apply, Submodule.factor_mk]
  simp

/-- An `R`-algebra homomorphism `f : S →ₐ[R] S'` maps `I.map (algebraMap R S)` into
`I.map (algebraMap R S')`, and `mapAlgebraMapLinearEquiv` intertwines `map I f.toLinearMap` with
`mapₐ f`. -/
theorem mapAlgebraMapLinearEquiv_map_algHom (f : S →ₐ[R] S')
    (hf : I.map (algebraMap R S) ≤ (I.map (algebraMap R S')).comap f :=
      Ideal.map_le_iff_le_comap.mpr fun r hr ↦ Ideal.mem_comap.mpr
        (Ideal.mem_comap.mpr ((f.commutes r).symm ▸ Ideal.mem_map_of_mem (algebraMap R S') hr)))
    (x : AdicCompletion I S) :
    mapAlgebraMapLinearEquiv I S' S' (map I f.toLinearMap x) =
      mapₐ f hf (mapAlgebraMapLinearEquiv I S S x) := by
  refine ext_evalₐ fun n ↦ ?_
  rw [evalₐ_mapₐ, ← factor_eval_eq_evalₐ _ _ ((Ideal.smul_eq_mul _ _).trans_le Ideal.mul_le_left),
    ← factor_eval_eq_evalₐ _ _ ((Ideal.smul_eq_mul _ _).trans_le Ideal.mul_le_left),
    eval_apply, eval_apply, val_mapAlgebraMapLinearEquiv, val_mapAlgebraMapLinearEquiv,
    map_val_apply]
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [← hs, LinearMap.reduceModIdeal_apply, Submodule.quotEquivOfEqRestrictScalars_mk,
    Submodule.quotEquivOfEqRestrictScalars_mk]
  simp [Ideal.Quotient.factor_mk]

/-- For a module-finite faithful extension `S` of a Noetherian ring `R` and any ideal `I` of `R`,
`AdicCompletion I R →ₐ[R] AdicCompletion (I.map (algebraMap R S)) S` is injective. -/
theorem mapₐ_ofId_injective [FaithfulSMul R S] [IsNoetherianRing R] [Module.Finite R S]
    (hle : I ≤ (I.map (algebraMap R S)).comap (Algebra.ofId R S) :=
      fun _ hx ↦ Ideal.mem_comap.mpr (Ideal.mem_map_of_mem (algebraMap R S) hx)) :
    Function.Injective (mapₐ (Algebra.ofId R S) hle) := by
  let f := Algebra.linearMap R S
  have hf : Function.Injective f := FaithfulSMul.algebraMap_injective R S
  have hmap : Function.Injective (map I f) := map_injective_of_injective I hf
  have hcomp : ⇑(mapₐ (Algebra.ofId R S) hle) = ⇑(mapAlgebraMapLinearEquiv I S S) ∘ ⇑(map I f) :=
    funext fun x ↦ (mapAlgebraMapLinearEquiv_map_algebraLinearMap I x).symm
  exact hcomp ▸ (mapAlgebraMapLinearEquiv I S S).injective.comp hmap

/-- A basis `b` of `S` over `R` stays linearly independent after completion: if `I'` lies in the
extension of `I` to `S`, a relation `∑ i, b i * y i = 0` in `AdicCompletion I' S` with coefficients
`y i` from `AdicCompletion I R` is trivial. -/
theorem eq_zero_of_sum_algebraMap_basis_mul_mapₐ_eq_zero {S ι : Type*} [CommRing S]
    [Algebra R S] {I : Ideal R} {I' : Ideal S} [Fintype ι] (b : Module.Basis ι R S)
    (hle : I ≤ I'.comap (Algebra.ofId R S))
    (hI' : I' ≤ I.map (algebraMap R S)) {y : ι → AdicCompletion I R}
    (h : ∑ i, algebraMap S (AdicCompletion I' S) (b i) * mapₐ (Algebra.ofId R S) hle (y i) = 0) :
    y = 0 := by
  refine funext fun i ↦ ext_evalₐ fun n ↦ ?_
  choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (evalₐ I n (y i))
  have key : ∑ i, a i • b i ∈ I ^ n • (⊤ : Submodule R S) := by
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow]
    refine Ideal.pow_right_mono hI' n (Ideal.Quotient.eq_zero_iff_mem.mp ?_)
    have hn := congr(evalₐ I' n $h)
    simp only [map_sum, map_mul, evalₐ_mapₐ, ← ha, _root_.map_zero] at hn
    rw [map_sum]
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hn
    rw [Algebra.smul_def, mul_comm, map_mul]
    simp
  rw [← ha, Pi.zero_apply, _root_.map_zero, Ideal.Quotient.eq_zero_iff_mem]
  have := b.mem_smul_top_iff.mp key i
  rwa [b.repr_sum_self] at this

/-- The map of completions `mapₐ f hf` is surjective when `f` is surjective modulo `I'` and
`I' ≤ I.map f`. -/
theorem mapₐ_surjective {I : Ideal S} {I' : Ideal S'} (f : S →ₐ[R] S') (hf : I ≤ I'.comap f)
    (hsurj : Function.Surjective (Ideal.Quotient.mk I' ∘ f)) (hI' : I' ≤ I.map f) :
    Function.Surjective (mapₐ f hf) := by
  obtain rfl : I' = I.map f := le_antisymm hI' (Ideal.map_le_iff_le_comap.mpr hf)
  let _ : Algebra S S' := f.toRingHom.toAlgebra
  have hmkQ : Function.Surjective
      ((I • ⊤ : Submodule S S').mkQ ∘ₗ Algebra.linearMap S S') := by
    intro y
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨s, hs⟩ := hsurj (Ideal.Quotient.mk (I.map (f : S →+* S')) a)
    refine ⟨s, ?_⟩
    suffices f s - a ∈ I.map (f : S →+* S') by
      simpa [Submodule.Quotient.eq, Ideal.smul_top_eq_map, RingHom.algebraMap_toAlgebra]
    exact Ideal.Quotient.eq.mp hs
  have hmap := map_surjective_of_mkQ_comp_surjective hmkQ
  have hcomp : ⇑(mapₐ f hf) =
      ⇑(mapAlgebraMapLinearEquiv I S' S') ∘ ⇑(map I (Algebra.linearMap S S')) :=
    funext fun x ↦ by
      rw [Function.comp_apply, mapAlgebraMapLinearEquiv_map_algebraLinearMap]
      exact mapₐ_congr (R₁ := R) (R₂ := S) (fun _ ↦ rfl) x
  exact hcomp ▸ (mapAlgebraMapLinearEquiv I S' S').surjective.comp hmap

end Algebra

section QuotientTensor

open scoped TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {I K K' : Ideal R}

/-- For a finitely generated ideal `I` of `R` and an ideal `K` containing a power of `I`, the map
from an `R`-algebra `S` to its completion along `I S` becomes bijective after base change to
`R ⧸ K`. -/
theorem lTensor_quotient_toAlgHom_bijective (fg : I.FG) (hK : ∃ n : ℕ, I ^ n ≤ K) :
    Function.Bijective (Algebra.TensorProduct.lTensor (S := R ⧸ K) (R ⧸ K)
      (IsScalarTower.toAlgHom R S (AdicCompletion (I.map (algebraMap R S)) S))) := by
  obtain ⟨n, hn⟩ := hK
  -- Read the map on the quotients of `S` and of its completion by the extensions of `K`.
  have hmap := Ideal.map_map (I := K) (algebraMap R S)
    (algebraMap S (AdicCompletion (I.map (algebraMap R S)) S))
  rw [← IsScalarTower.algebraMap_eq] at hmap
  have h := Ideal.quotientMap_bijective_of_eq hmap (h₂ := Ideal.map_le_iff_le_comap.1 hmap.le)
    (quotientMap_algebraMap_bijective_of_pow_le (fg.map (algebraMap R S)) (n := n)
      (by rw [← Ideal.map_pow]; exact Ideal.map_mono hn))
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor S K
  let e' := Algebra.TensorProduct.quotIdealMapEquivQuotTensor
    (AdicCompletion (I.map (algebraMap R S)) S) K
  refine (Function.Bijective.of_comp_iff _ e.bijective).1 ?_
  convert e'.bijective.comp h using 1
  funext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp [e, e', -Ideal.Quotient.mk_algebraMap]

/-- For a finitely generated ideal `I` of `R` and an ideal `K` containing a power of `I`, an
`R`-algebra `S` and its completion along `I S` have the same base change to `R ⧸ K`. The inverse is
the base change of the completion map. For `K = I ^ n` this identifies the reductions modulo `I ^ n`
of the completion and of `S`, as algebras over `R ⧸ I ^ n`. -/
noncomputable def quotientTensorEquiv (fg : I.FG) (hK : ∃ n : ℕ, I ^ n ≤ K) :
    (R ⧸ K) ⊗[R] AdicCompletion (I.map (algebraMap R S)) S ≃ₐ[R ⧸ K] (R ⧸ K) ⊗[R] S :=
  (AlgEquiv.ofBijective _ (lTensor_quotient_toAlgHom_bijective fg hK)).symm

/-- The inverse of `quotientTensorEquiv` is the base change of the completion map. -/
@[simp]
theorem quotientTensorEquiv_symm_tmul (fg : I.FG) (hK : ∃ n : ℕ, I ^ n ≤ K) (a : R ⧸ K) (x : S) :
    (quotientTensorEquiv fg hK).symm (a ⊗ₜ x) =
      a ⊗ₜ algebraMap S (AdicCompletion (I.map (algebraMap R S)) S) x := by
  simp [quotientTensorEquiv]

/-- On the image of `S`, `quotientTensorEquiv` is the identity. -/
@[simp]
theorem quotientTensorEquiv_tmul_algebraMap (fg : I.FG) (hK : ∃ n : ℕ, I ^ n ≤ K) (a : R ⧸ K)
    (x : S) :
    quotientTensorEquiv fg hK
      (a ⊗ₜ algebraMap S (AdicCompletion (I.map (algebraMap R S)) S) x) = a ⊗ₜ x := by
  rw [← quotientTensorEquiv_symm_tmul fg hK, AlgEquiv.apply_symm_apply]

/-- `quotientTensorEquiv` is compatible with the projections `R ⧸ K → R ⧸ K'` for `K ≤ K'`. For
`K = I ^ n` and `K' = I ^ m` with `m ≤ n` these are the transition maps between the reductions
modulo the powers of `I`. -/
theorem factorₐ_quotientTensorEquiv (fg : I.FG) (hK : ∃ n : ℕ, I ^ n ≤ K) (h : K ≤ K')
    (t : (R ⧸ K) ⊗[R] AdicCompletion (I.map (algebraMap R S)) S) :
    Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R h) (AlgHom.id R S)
        (quotientTensorEquiv fg hK t) =
      quotientTensorEquiv fg (hK.imp fun _ hn ↦ hn.trans h)
        (Algebra.TensorProduct.map (Ideal.Quotient.factorₐ R h) (AlgHom.id R _) t) := by
  obtain ⟨t, rfl⟩ := (quotientTensorEquiv fg hK).symm.surjective t
  rw [AlgEquiv.apply_symm_apply]
  induction t using TensorProduct.inductionOn with
  | tmul a x => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']

/-- `quotientTensorEquiv` is natural in the `R`-algebra. -/
theorem lTensor_quotientTensorEquiv {S' : Type*} [CommRing S'] [Algebra R S'] (fg : I.FG)
    (hK : ∃ n : ℕ, I ^ n ≤ K) (f : S →ₐ[R] S')
    (t : (R ⧸ K) ⊗[R] AdicCompletion (I.map (algebraMap R S)) S) :
    Algebra.TensorProduct.lTensor (S := R ⧸ K) (R ⧸ K) f (quotientTensorEquiv fg hK t) =
      quotientTensorEquiv fg hK
        (Algebra.TensorProduct.lTensor (S := R ⧸ K) (R ⧸ K)
          (mapₐ f (Ideal.map_le_iff_le_comap.1 (Ideal.map_map_algebraMap f I).le)) t) := by
  obtain ⟨t, rfl⟩ := (quotientTensorEquiv fg hK).symm.surjective t
  rw [AlgEquiv.apply_symm_apply]
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    have hf := Ideal.map_le_iff_le_comap.1 (Ideal.map_map_algebraMap f I).le
    have h : mapₐ f hf (algebraMap S _ x) = algebraMap S' _ (f x) := mapₐ_of f hf x
    simp [h]
  | add t t' ht ht' => simp only [map_add, ht, ht']

end QuotientTensor

end AdicCompletion
