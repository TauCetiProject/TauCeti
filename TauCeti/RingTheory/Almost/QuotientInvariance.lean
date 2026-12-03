/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.RingTheory.Almost.BasicSetup

/-!
# Quotient invariance for tensor products with almost-torsion modules

Let `S` be a commutative ring, `t : S`, `A` a commutative `S`-algebra, `I : Ideal A`, and `M` an
`S`-module annihilated by `t`. We prove that `(I.restrictScalars S).subtype.rTensor M = 0`—and
hence `A ⊗[S] M ≃ₗ[S] (A ⧸ I) ⊗[S] M`—whenever either:
1. every element of `I` is divisible by `algebraMap S A t`
   (`TauCeti.Almost.rTensor_ideal_subtype_eq_zero_of_dvd`), or
2. `algebraMap S A t` is radical in `A` and `(Ideal.span {t}).radical • ⊤ = ⊤` on `M`
   (`TauCeti.Almost.rTensor_ideal_subtype_eq_zero_of_isRadical`).

For a `TauCeti.Almost.BasicSetup` `B` over `R` with `B.ideal ≤ (Ideal.span {t}).radical` (for
example `BasicSetup.ofValuationRing` on the tilt `O♭` with `t = p♭`), an `R`-algebra `S`, an
`R`-module `N` killed by `t`, and an `S`-module `D`, the module `D ⊗[R] (N ⊗[R] B.ideal)`
satisfies both hypotheses (`TauCeti.Almost.BasicSetup.smul_eq_zero_tensor_ideal`,
`TauCeti.Almost.BasicSetup.radical_smul_top_eq_top_tensor_ideal`), yielding
`TauCeti.Almost.BasicSetup.bijective_rTensor_mkQ_tensor_ideal`.

## References

* [ShortProof]: `grh-lean`,
  https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207,
  file `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
  (`New.Variety.rTensor_ideal_subtype_eq_zero`, `New.Variety.tensorPush_quotient_ne_zero`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Generalized here to arbitrary commutative rings,
  any `TauCeti.Almost.BasicSetup` with `B.ideal ≤ √(t)`, and arbitrary `S`-modules `M` with
  `t • M = 0` and `√(t) • M = M`.
-/

public section

open TensorProduct

namespace TauCeti.Almost

section General

variable {S : Type*} [CommRing S] {A : Type*} [CommRing A] [Algebra S A]
  {M : Type*} [AddCommGroup M] [Module S M]

/-- If `t : S` annihilates `M` and `algebraMap S A t` divides every element of an ideal
`I : Ideal A`, then the inclusion `I → A` vanishes after tensoring with `M` over `S`. -/
theorem rTensor_ideal_subtype_eq_zero_of_dvd {t : S} (I : Ideal A)
    (htM : ∀ z : M, t • z = 0) (hI : ∀ y ∈ I, algebraMap S A t ∣ y) :
    (I.restrictScalars S).subtype.rTensor M = 0 := by
  refine TensorProduct.ext' fun ⟨y, hy⟩ z ↦ ?_
  obtain ⟨y', hy'⟩ := hI y hy
  simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, LinearMap.zero_apply]
  calc
    y ⊗ₜ[S] z = (t • y') ⊗ₜ[S] z := by rw [hy', Algebra.smul_def]
    _ = y' ⊗ₜ[S] (t • z) := smul_tmul t y' z
    _ = 0 := by rw [htM z, tmul_zero]

/-- If `t : S` annihilates `M`, `(Ideal.span {t}).radical • ⊤ = ⊤` on `M`, and
`algebraMap S A t` is radical in `A`, then for every ideal `I : Ideal A` the inclusion `I → A`
vanishes after tensoring with `M` over `S`. -/
theorem rTensor_ideal_subtype_eq_zero_of_isRadical {t : S} (I : Ideal A)
    (htM : ∀ z : M, t • z = 0) (hM : (Ideal.span {t}).radical • (⊤ : Submodule S M) = ⊤)
    (htA : IsRadical (algebraMap S A t)) :
    (I.restrictScalars S).subtype.rTensor M = 0 := by
  refine TensorProduct.ext' fun ⟨y, _⟩ z ↦ ?_
  simp only [LinearMap.rTensor_tmul, Submodule.coe_subtype, LinearMap.zero_apply]
  have hz : z ∈ (Ideal.span {t}).radical • (⊤ : Submodule S M) := hM.symm ▸ Submodule.mem_top
  refine Submodule.smul_induction_on hz (fun s hs z' _ ↦ ?_) fun _ _ h₁ h₂ ↦ by
    rw [tmul_add, h₁, h₂, add_zero]
  obtain ⟨n, hn⟩ := hs
  have hdvd : algebraMap S A t ∣ algebraMap S A s := htA n (algebraMap S A s) <| by
    rw [← map_pow]
    exact map_dvd (algebraMap S A) (Ideal.mem_span_singleton.mp hn)
  obtain ⟨y', hy'⟩ := hdvd.mul_right y
  calc
    y ⊗ₜ[S] (s • z') = (algebraMap S A s * y) ⊗ₜ[S] z' := by rw [← smul_tmul, Algebra.smul_def]
    _ = (t • y') ⊗ₜ[S] z' := by rw [hy', Algebra.smul_def]
    _ = y' ⊗ₜ[S] (t • z') := smul_tmul t y' z'
    _ = 0 := by rw [htM z', tmul_zero]

/-- If the inclusion `I → A` vanishes after tensoring with `M` over `S`, then the quotient map
`A → A ⧸ I` induces a bijection `A ⊗[S] M → (A ⧸ I) ⊗[S] M`. -/
theorem bijective_rTensor_mkQ {I : Ideal A}
    (h_zero : (I.restrictScalars S).subtype.rTensor M = 0) :
    Function.Bijective ((I.restrictScalars S).mkQ.rTensor M) := by
  refine ⟨LinearMap.ker_eq_bot.mp ?_, LinearMap.rTensor_surjective M (Submodule.mkQ_surjective _)⟩
  rw [rTensor_mkQ, h_zero, LinearMap.range_zero]

end General

namespace BasicSetup

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
  {D : Type*} [AddCommGroup D] [Module R D] [Module S D] [IsScalarTower R S D]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- If `t : R` annihilates `N`, then `algebraMap R S t` annihilates `D ⊗[R] (N ⊗[R] B.ideal)`. -/
theorem smul_eq_zero_tensor_ideal (B : BasicSetup R) {t : R} (hN : ∀ x : N, t • x = 0)
    (z : D ⊗[R] (N ⊗[R] B.ideal)) :
    algebraMap R S t • z = 0 := by
  rw [algebraMap_smul]
  induction z with
  | tmul w u =>
    induction u with
    | tmul x m => rw [← tmul_smul, smul_tmul', hN x, zero_tmul, tmul_zero]
    | add _ _ hu₁ hu₂ => rw [tmul_add, smul_add, hu₁, hu₂, add_zero]
  | add _ _ hz₁ hz₂ => rw [smul_add, hz₁, hz₂, add_zero]

/-- If `B : BasicSetup R` satisfies `B.ideal ≤ (Ideal.span {t}).radical`, then
`(Ideal.span {algebraMap R S t}).radical • ⊤ = ⊤` on `D ⊗[R] (N ⊗[R] B.ideal)`. -/
theorem radical_smul_top_eq_top_tensor_ideal (B : BasicSetup R) {t : R}
    (hB : B.ideal ≤ (Ideal.span {t}).radical) :
    (Ideal.span {algebraMap R S t}).radical • (⊤ : Submodule S (D ⊗[R] (N ⊗[R] B.ideal))) = ⊤ := by
  have hmul : B.ideal * B.ideal = B.ideal := B.isIdempotentElem
  refine top_unique fun z _ ↦ ?_
  induction z with
  | add _ _ hz₁ hz₂ => exact Submodule.add_mem _ (hz₁ Submodule.mem_top) (hz₂ Submodule.mem_top)
  | tmul w u =>
    induction u with
    | add _ _ hu₁ hu₂ =>
      rw [tmul_add]
      exact Submodule.add_mem _ (hu₁ Submodule.mem_top) (hu₂ Submodule.mem_top)
    | tmul x m =>
      have hm : ∀ a (ha : a ∈ B.ideal * B.ideal), w ⊗ₜ[R] (x ⊗ₜ[R] (⟨a, hmul ▸ ha⟩ : B.ideal)) ∈
          (Ideal.span {algebraMap R S t}).radical •
            (⊤ : Submodule S (D ⊗[R] (N ⊗[R] B.ideal))) := by
        intro a ha
        refine Submodule.mul_induction_on' (fun s hs k hk ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h₁ h₂ ↦ ?_) ha
        · obtain ⟨n, hn⟩ := hB hs
          have hs_rad : algebraMap R S s ∈ (Ideal.span {algebraMap R S t}).radical :=
            ⟨n, Ideal.mem_span_singleton.mpr <| by
              rw [← map_pow]
              exact map_dvd (algebraMap R S) (Ideal.mem_span_singleton.mp hn)⟩
          have h_eq : (⟨s * k, hmul ▸ Submodule.mul_mem_mul hs hk⟩ : B.ideal) =
              s • (⟨k, hk⟩ : B.ideal) := rfl
          rw [h_eq, tmul_smul, tmul_smul,
            ← algebraMap_smul S s (w ⊗ₜ[R] (x ⊗ₜ[R] (⟨k, hk⟩ : B.ideal)))]
          exact Submodule.smul_mem_smul hs_rad Submodule.mem_top
        · have h_add : (⟨a₁ + a₂, hmul ▸ add_mem ha₁ ha₂⟩ : B.ideal) =
              (⟨a₁, hmul ▸ ha₁⟩ : B.ideal) + (⟨a₂, hmul ▸ ha₂⟩ : B.ideal) := rfl
          rw [h_add, tmul_add, tmul_add]
          exact Submodule.add_mem _ h₁ h₂
      exact hm m.val (hmul.symm ▸ m.property)

/-- Quotient invariance for almost-torsion tensor products: for `B : BasicSetup R` with
`B.ideal ≤ (Ideal.span {t}).radical`, an `R`-module `N` killed by `t`, and an ideal `I : Ideal A`
either contained in `(algebraMap R A t)` or with `algebraMap R A t` radical in `A`, the quotient
map `A → A ⧸ I` induces a bijection
`A ⊗[S] (D ⊗[R] (N ⊗[R] B.ideal)) → (A ⧸ I) ⊗[S] (D ⊗[R] (N ⊗[R] B.ideal))`. -/
theorem bijective_rTensor_mkQ_tensor_ideal (B : BasicSetup R) {A : Type*} [CommRing A]
    [Algebra R A] [Algebra S A] [IsScalarTower R S A] {t : R}
    (hB : B.ideal ≤ (Ideal.span {t}).radical) (hN : ∀ x : N, t • x = 0) (I : Ideal A)
    (hI : (∀ y ∈ I, algebraMap R A t ∣ y) ∨ IsRadical (algebraMap R A t)) :
    Function.Bijective ((I.restrictScalars S).mkQ.rTensor (D ⊗[R] (N ⊗[R] B.ideal))) := by
  refine bijective_rTensor_mkQ ?_
  have htM : ∀ z : D ⊗[R] (N ⊗[R] B.ideal), algebraMap R S t • z = 0 :=
    B.smul_eq_zero_tensor_ideal hN
  rw [IsScalarTower.algebraMap_eq R S A] at hI
  rcases hI with h_dvd | h_rad
  · exact rTensor_ideal_subtype_eq_zero_of_dvd I htM h_dvd
  · exact rTensor_ideal_subtype_eq_zero_of_isRadical I htM
      (B.radical_smul_top_eq_top_tensor_ideal hB) h_rad

end BasicSetup

end TauCeti.Almost
