/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Quotient
public import TauCeti.RingTheory.Almost.BasicSetup
import TauCeti.LinearAlgebra.TensorProduct.Torsion

/-!
# Quotient invariance for tensor products with almost-torsion modules

For an idempotent ideal `K : Ideal R` with `K ≤ (Ideal.span {t}).radical` (for example
`B.ideal` for a `TauCeti.Almost.BasicSetup` `B` over `R`, such as `BasicSetup.ofValuationRing`
on the tilt `O♭` with `t = p♭`), an `R`-algebra `S`, an `R`-module `N` killed by `t`, and an
`S`-module `D`, the module `D ⊗[R] (N ⊗[R] K)` is annihilated by `algebraMap R S t`
(`TauCeti.Almost.smul_eq_zero_tensor`, valid for any `R`-module `P` in place of `K`) and
satisfies `(Ideal.span {algebraMap R S t}).radical • ⊤ = ⊤`
(`Ideal.radical_smul_top_eq_top_tensor`). Combining these with
`Ideal.rTensor_subtype_eq_zero_of_dvd`, `Ideal.rTensor_subtype_eq_zero_of_isRadical`, and
`Submodule.bijective_rTensor_mkQ` yields `Ideal.bijective_rTensor_mkQ_tensor` and its
`BasicSetup` specializations (`TauCeti.Almost.BasicSetup.smul_eq_zero_tensor_ideal`,
`TauCeti.Almost.BasicSetup.radical_smul_top_eq_top_tensor_ideal`,
`TauCeti.Almost.BasicSetup.bijective_rTensor_mkQ_tensor_ideal`).

## References

* [ShortProof]: `grh-lean`,
  https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207,
  file `src/Lib/PadicComparison/Descent/AlmostDescent.lean`
  (`New.Variety.rTensor_ideal_subtype_eq_zero`, `New.Variety.tensorPush_quotient_ne_zero`);
  Apache 2.0, Copyright 2026 Anthropic, PBC. Generalized here to arbitrary commutative rings,
  any idempotent ideal `K ≤ √(t)` (and hence any `TauCeti.Almost.BasicSetup` with
  `B.ideal ≤ √(t)`), and arbitrary `R`-modules `P` for annihilation.
-/

public section

open TensorProduct

namespace TauCeti.Almost

section Annihilation

variable {R : Type*} [CommSemiring R] {S : Type*} [CommSemiring S] [Algebra R S]
  {D : Type*} [AddCommMonoid D] [Module R D] [Module S D] [IsScalarTower R S D]
  {N : Type*} [AddCommMonoid N] [Module R N]
  {P : Type*} [AddCommMonoid P] [Module R P]

/-- If `t : R` annihilates `N`, then `algebraMap R S t` annihilates `D ⊗[R] (N ⊗[R] P)` for any
`R`-module `P`. -/
theorem smul_eq_zero_tensor {t : R} (hN : ∀ x : N, t • x = 0)
    (z : D ⊗[R] (N ⊗[R] P)) :
    algebraMap R S t • z = 0 := by
  rw [algebraMap_smul]
  exact TauCeti.isTorsionBy_tensorProduct_right
    (TauCeti.isTorsionBy_tensorProduct_left (fun {x} ↦ hN x)) (x := z)

end Annihilation

end TauCeti.Almost

namespace Ideal

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
  {D : Type*} [AddCommGroup D] [Module R D] [Module S D] [IsScalarTower R S D]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- If an idempotent ideal `K : Ideal R` satisfies `K ≤ (Ideal.span {t}).radical`, then
`(Ideal.span {algebraMap R S t}).radical • ⊤ = ⊤` on `D ⊗[R] (N ⊗[R] K)`. -/
theorem radical_smul_top_eq_top_tensor (K : Ideal R) (hK : K * K = K) {t : R}
    (hKt : K ≤ (Ideal.span {t}).radical) :
    (Ideal.span {algebraMap R S t}).radical • (⊤ : Submodule S (D ⊗[R] (N ⊗[R] K))) = ⊤ := by
  refine top_unique fun z _ ↦ ?_
  induction z with
  | add _ _ hz₁ hz₂ => exact Submodule.add_mem _ (hz₁ Submodule.mem_top) (hz₂ Submodule.mem_top)
  | tmul w u =>
    induction u with
    | add _ _ hu₁ hu₂ =>
      rw [tmul_add]
      exact Submodule.add_mem _ (hu₁ Submodule.mem_top) (hu₂ Submodule.mem_top)
    | tmul x m =>
      have hm : ∀ a (ha : a ∈ K * K), w ⊗ₜ[R] (x ⊗ₜ[R] (⟨a, hK ▸ ha⟩ : K)) ∈
          (Ideal.span {algebraMap R S t}).radical •
            (⊤ : Submodule S (D ⊗[R] (N ⊗[R] K))) := by
        intro a ha
        refine Submodule.mul_induction_on' (fun s hs k hk ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h₁ h₂ ↦ ?_) ha
        · obtain ⟨n, hn⟩ := hKt hs
          have hs_rad : algebraMap R S s ∈ (Ideal.span {algebraMap R S t}).radical :=
            ⟨n, Ideal.mem_span_singleton.mpr <| by
              rw [← map_pow]
              exact map_dvd (algebraMap R S) (Ideal.mem_span_singleton.mp hn)⟩
          have h_eq : (⟨s * k, hK ▸ Submodule.mul_mem_mul hs hk⟩ : K) =
              s • (⟨k, hk⟩ : K) := rfl
          rw [h_eq, tmul_smul, tmul_smul,
            ← algebraMap_smul S s (w ⊗ₜ[R] (x ⊗ₜ[R] (⟨k, hk⟩ : K)))]
          exact Submodule.smul_mem_smul hs_rad Submodule.mem_top
        · have h_add : (⟨a₁ + a₂, hK ▸ add_mem ha₁ ha₂⟩ : K) =
              (⟨a₁, hK ▸ ha₁⟩ : K) + (⟨a₂, hK ▸ ha₂⟩ : K) := rfl
          rw [h_add, tmul_add, tmul_add]
          exact Submodule.add_mem _ h₁ h₂
      exact hm m.val (hK.symm ▸ m.property)

/-- Quotient invariance for tensor products with an idempotent ideal: for `K : Ideal R` with
`K * K = K` and `K ≤ (Ideal.span {t}).radical`, an `R`-module `N` killed by `t`, and an ideal
`I : Ideal A` either contained in `(algebraMap R A t)` or with `algebraMap R A t` radical in `A`,
the quotient map `A → A ⧸ I` induces a bijection
`A ⊗[S] (D ⊗[R] (N ⊗[R] K)) → (A ⧸ I) ⊗[S] (D ⊗[R] (N ⊗[R] K))`. -/
theorem bijective_rTensor_mkQ_tensor (K : Ideal R) (hK : K * K = K) {A : Type*} [CommRing A]
    [Algebra R A] [Algebra S A] [IsScalarTower R S A] {t : R}
    (hKt : K ≤ (Ideal.span {t}).radical) (hN : ∀ x : N, t • x = 0) (I : Ideal A)
    (hI : (∀ y ∈ I, algebraMap R A t ∣ y) ∨ _root_.IsRadical (algebraMap R A t)) :
    Function.Bijective ((I.restrictScalars S).mkQ.rTensor (D ⊗[R] (N ⊗[R] K))) := by
  refine Submodule.bijective_rTensor_mkQ ?_
  have htM : ∀ z : D ⊗[R] (N ⊗[R] K), algebraMap R S t • z = 0 :=
    TauCeti.Almost.smul_eq_zero_tensor hN
  rw [IsScalarTower.algebraMap_eq R S A] at hI
  rcases hI with h_dvd | h_rad
  · exact I.rTensor_subtype_eq_zero_of_dvd htM h_dvd
  · exact I.rTensor_subtype_eq_zero_of_isRadical htM
      (K.radical_smul_top_eq_top_tensor hK hKt) h_rad

end Ideal

namespace TauCeti.Almost.BasicSetup

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
  {D : Type*} [AddCommGroup D] [Module R D] [Module S D] [IsScalarTower R S D]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- If `t : R` annihilates `N`, then `algebraMap R S t` annihilates `D ⊗[R] (N ⊗[R] B.ideal)`. -/
theorem smul_eq_zero_tensor_ideal (B : BasicSetup R) {t : R} (hN : ∀ x : N, t • x = 0)
    (z : D ⊗[R] (N ⊗[R] B.ideal)) :
    algebraMap R S t • z = 0 :=
  smul_eq_zero_tensor hN z

/-- If `B : BasicSetup R` satisfies `B.ideal ≤ (Ideal.span {t}).radical`, then
`(Ideal.span {algebraMap R S t}).radical • ⊤ = ⊤` on `D ⊗[R] (N ⊗[R] B.ideal)`. -/
theorem radical_smul_top_eq_top_tensor_ideal (B : BasicSetup R) {t : R}
    (hB : B.ideal ≤ (Ideal.span {t}).radical) :
    (Ideal.span {algebraMap R S t}).radical • (⊤ : Submodule S (D ⊗[R] (N ⊗[R] B.ideal))) = ⊤ :=
  B.ideal.radical_smul_top_eq_top_tensor B.isIdempotentElem hB

/-- Quotient invariance for almost-torsion tensor products: for `B : BasicSetup R` with
`B.ideal ≤ (Ideal.span {t}).radical`, an `R`-module `N` killed by `t`, and an ideal `I : Ideal A`
either contained in `(algebraMap R A t)` or with `algebraMap R A t` radical in `A`, the quotient
map `A → A ⧸ I` induces a bijection
`A ⊗[S] (D ⊗[R] (N ⊗[R] B.ideal)) → (A ⧸ I) ⊗[S] (D ⊗[R] (N ⊗[R] B.ideal))`. -/
theorem bijective_rTensor_mkQ_tensor_ideal (B : BasicSetup R) {A : Type*} [CommRing A]
    [Algebra R A] [Algebra S A] [IsScalarTower R S A] {t : R}
    (hB : B.ideal ≤ (Ideal.span {t}).radical) (hN : ∀ x : N, t • x = 0) (I : Ideal A)
    (hI : (∀ y ∈ I, algebraMap R A t ∣ y) ∨ IsRadical (algebraMap R A t)) :
    Function.Bijective ((I.restrictScalars S).mkQ.rTensor (D ⊗[R] (N ⊗[R] B.ideal))) :=
  B.ideal.bijective_rTensor_mkQ_tensor B.isIdempotentElem hB hN I hI

end TauCeti.Almost.BasicSetup
