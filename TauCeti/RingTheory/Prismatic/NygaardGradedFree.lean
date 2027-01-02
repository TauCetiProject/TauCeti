/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.Prismatic.NygaardSymbolEquiv

/-!
# The coefficient module of a Nygaard graded piece

The first step annihilates every graded piece. When constants and the degree-one
variable lift in the polynomial comparison, the graded pieces are free of rank one
over the quotient by the first step and hence faithfully flat. These hypotheses hold
in particular for oriented perfect prisms. This is the base case of the flatness
assertion in Bhatt and Scholze, Theorem 12.2.
-/

public noncomputable section

namespace TauCeti.Prismatic.Nygaard

open Ideal Polynomial

variable {B : Type*} [CommRing B] (φ : B →+* B) (J : Ideal B) (n : ℕ)

/-- The first Nygaard ideal annihilates each associated graded module. -/
theorem isTorsionBySet_gr : Module.IsTorsionBySet B (gr φ J n) (fil φ J 1) := by
  intro x a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
  change (a : B) * (y : B) ∈ fil φ J (n + 1)
  rw [mul_comm]
  exact mul_mem_fil y.property a.property

/-- Scalars on the graded piece descend canonically through the first Nygaard ideal. -/
scoped instance grModule : Module (B ⧸ fil φ J 1) (gr φ J n) :=
  (isTorsionBySet_gr φ J n).module

@[simp]
theorem gr_mk_smul (a : B) (x : gr φ J n) :
    Ideal.Quotient.mk (fil φ J 1) a • x = a • x :=
  (isTorsionBySet_gr φ J n).mk_smul _ _

variable {d : B} (hd : IsRegular d)

local notation "π" => Ideal.Quotient.mk (span {(d : B)})
local notation "S" => B ⧸ fil φ (span {(d : B)}) 1
local notation "G" => gr φ (span {(d : B)}) n

/-- A class mapping to `1` is a free generator whenever the coefficient image is
the entire residue ring. -/
theorem bijective_toSpanSingleton_gr (h₀ : Function.Surjective ((π).comp φ))
    (x : G) (hx : grDividedFrobenius φ hd n x = 1) :
    Function.Bijective (LinearMap.toSpanSingleton S G x) := by
  have h (a : B) : grDividedFrobenius φ hd n (a • x) = π (φ a) := by
    rw [map_smulₛₗ, hx, Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq]
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [LinearMap.toSpanSingleton_apply, gr_mk_smul] at ha
    rw [Ideal.Quotient.eq_zero_iff_mem, fil_one, mem_comap, ← Ideal.Quotient.eq_zero_iff_mem,
      ← h, ha, map_zero]
  · intro y
    obtain ⟨a, ha⟩ := h₀ (grDividedFrobenius φ hd n y)
    refine ⟨Ideal.Quotient.mk _ a, (grDividedFrobenius_injective φ hd n) ?_⟩
    rw [LinearMap.toSpanSingleton_apply, gr_mk_smul, h]
    exact ha

/-- The coefficient of a lifted polynomial lies in the corresponding graded image. -/
theorem coeff_mem_range_grDividedFrobenius (P : (B ⧸ span {d})[X])
    (h : P ∈ (symbol φ hd).range) : P.coeff n ∈ Set.range (grDividedFrobenius φ hd n) := by
  have h' := (mem_range_gradedSymbol_iff φ hd (filtration φ (span {d}))
    (fun _ ↦ by rw [filtration_ideal]) P).mp h n
  suffices ∀ M : ℕ → Ideal B, M = fil φ (span {d}) →
      ∀ hM : ∀ i, M i ≤ fil φ (span {d}) i,
        P.coeff n ∈ Set.range (grDividedFrobeniusOfLE φ hd M hM n) →
          P.coeff n ∈ Set.range (grDividedFrobenius φ hd n) from
    this _ filtration_ideal _ h'
  rintro _ rfl hM ⟨x, hx⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [grDividedFrobeniusOfLE_mk] at hx
  exact ⟨Submodule.Quotient.mk x, by rw [grDividedFrobenius_mk]; exact hx⟩

variable (h₀ : Function.Surjective ((Ideal.Quotient.mk (span {d})).comp φ))
  (h₁ : ∃ e, φ e - d ∈ span {d} ^ 2)

include h₀ h₁ in
/-- The polynomial comparison supplies a normalized generator in every degree. -/
theorem one_mem_range_grDividedFrobenius :
    1 ∈ Set.range (grDividedFrobenius φ hd n) := by
  have h := (symbol_surjective_iff φ hd).mpr ⟨h₀, h₁⟩
  have h' := coeff_mem_range_grDividedFrobenius φ n hd (monomial n 1) (h _)
  rwa [coeff_monomial, Finsupp.single_eq_same] at h'

/-- The quotient by the first step identifies linearly with every graded piece. -/
def grLinearEquiv : S ≃ₗ[S] G :=
  LinearEquiv.ofBijective _ (bijective_toSpanSingleton_gr φ n hd h₀ _
    (one_mem_range_grDividedFrobenius φ n hd h₀ h₁).choose_spec)

/-- The trivialization is normalized by divided Frobenius, with its scalar twist. -/
@[simp]
theorem grDividedFrobenius_grLinearEquiv_mk (a : B) :
    grDividedFrobenius φ hd n (grLinearEquiv φ n hd h₀ h₁ (Ideal.Quotient.mk _ a)) = π (φ a) := by
  let h := one_mem_range_grDividedFrobenius φ n hd h₀ h₁
  change grDividedFrobenius φ hd n
    (Ideal.Quotient.mk (fil φ (span {d}) 1) a • h.choose) = _
  rw [gr_mk_smul, map_smulₛₗ, h.choose_spec, Algebra.smul_def, mul_one,
    Ideal.Quotient.algebraMap_eq]

/-- With an exact lift of the generator, the trivialization sends the class of
`a` to the class of `eⁿ a` for every choice of lift `e`. -/
theorem grLinearEquiv_mk_of_preimage {e : B} (he : φ e = d) (a : B) :
    grLinearEquiv φ n hd h₀ h₁ (Ideal.Quotient.mk _ a) =
      Submodule.Quotient.mk (⟨e ^ n * a, by
        rw [mem_fil_span_singleton_iff, map_mul, map_pow, he]
        exact dvd_mul_right _ _⟩ : fil φ (span {d}) n) := by
  apply grDividedFrobenius_injective φ hd n
  rw [grDividedFrobenius_grLinearEquiv_mk, grDividedFrobenius_mk,
    dividedFrobenius_pow_mul hd he, Ideal.Quotient.mk_eq_mk]

include hd h₀ h₁ in
/-- In particular every graded piece is free over the coefficient ring. -/
theorem free_gr : Module.Free S G :=
  Module.Free.of_equiv (grLinearEquiv φ n hd h₀ h₁)

include hd h₀ h₁ in
/-- Faithful flatness over the degree-zero coefficient ring. -/
theorem faithfullyFlat_gr : Module.FaithfullyFlat S G :=
  Module.FaithfullyFlat.of_linearEquiv S S (grLinearEquiv φ n hd h₀ h₁).symm

end TauCeti.Prismatic.Nygaard
