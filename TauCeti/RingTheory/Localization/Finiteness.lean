/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Finiteness
public import TauCeti.RingTheory.Localization.AtPrime.FractionRing

/-!
# Finiteness and clearing denominators under localization

Pulling Mathlib's `multiple_mem_span_of_mem_localization_span` back along an injective linear map
clears denominators in a localized span; conversely, the localizing elements act invertibly on the
localized span, so this characterizes membership in it. This applies to arbitrary spanning sets in
modules, including lifts of a basis along an injective algebra map, and to subalgebras generated
over a fraction field inside an extension of prime localizations.

Finiteness of a module is local on `Spec R` (Mathlib's `Module.Finite.of_localizationSpan`). In
the form recorded here, it suffices to find, around every closed point of `Spec R`, a basic open
`D(r)` over which the module is finite.

## Main results

* `Submodule.exists_finset_smul_mem_span_of_fg_span_image`: a submodule whose image in a module
  over a localization spans a finitely generated submodule is finitely generated up to the
  localizing submonoid.
* `LinearMap.mem_span_image_iff_exists_smul_eq`: a vector lies in the span of the image
  of a submodule over a localization exactly when a denominator multiple lies in the image.
* `LinearMap.apply_mem_span_image_iff_exists_smul_mem_span`: an injective linear map sends an
  element into the localized span of the image of a set if and only if a multiple of that element
  by a denominator lies in the original span.
* `TauCeti.Localization.AtPrime.exists_mul_mem_adjoin`: in commuting domain/fraction-ring squares
  `B → L` and `B₁ → E` with primes `Q` over `P`, any element of `Localization.AtPrime Q` whose image
  in `E` lies in `L[s]` lands in `(Localization.AtPrime P)[s]` after multiplication by a nonzero
  element of `Localization.AtPrime P`.
* `Module.Finite.of_forall_isMaximal_exists_notMem`: a module is finite as soon as every maximal
  ideal `q` avoids some `r` such that the localization `M_r` is a finite `R_r`-module.
-/

public section

namespace LinearMap

variable {A K B L : Type*} [CommSemiring A] [CommSemiring K] [Algebra A K]
  [AddCommMonoid B] [AddCommMonoid L] [Module A B] [Module A L] [Module K L]
  [IsScalarTower A K L]

/-- An element belongs to the scalar span of the image of a submodule if and only if a
denominator multiple belongs to the image. No injectivity of the linear map is required. -/
theorem mem_span_image_iff_exists_smul_eq (f : B →ₗ[A] L) (M : Submonoid A)
    [IsLocalization M K] (P : Submodule A B) {y : L} :
    y ∈ Submodule.span K (f '' P) ↔ ∃ a ∈ M, ∃ x ∈ P, a • y = f x := by
  constructor
  · intro hy
    obtain ⟨⟨a, ha⟩, h⟩ := multiple_mem_span_of_mem_localization_span M K _ _ hy
    rw [← Submodule.map_span, Submodule.span_eq] at h
    obtain ⟨x, hx, he⟩ := h
    exact ⟨a, ha, x, hx, he.symm⟩
  · rintro ⟨a, ha, x, hx, he⟩
    apply (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units K ⟨a, ha⟩)).mp
    rw [algebraMap_smul, he]
    exact Submodule.subset_span ⟨x, hx, rfl⟩

/-- An injective linear map sends `x` into the span over a localization of the image of `s` if
and only if a multiple of `x` by an element of the localizing submonoid lies in the original span
of `s`. -/
theorem apply_mem_span_image_iff_exists_smul_mem_span {f : B →ₗ[A] L} (hf : Function.Injective f)
    (M : Submonoid A) [IsLocalization M K] {s : Set B} {x : B} :
    f x ∈ Submodule.span K (f '' s) ↔ ∃ a ∈ M, a • x ∈ Submodule.span A s := by
  rw [← Submodule.span_span_of_tower A, ← Submodule.map_span, Submodule.map_coe,
    mem_span_image_iff_exists_smul_eq f M]
  simp only [← map_smul, hf.eq_iff, exists_eq_right']

end LinearMap

namespace Submodule

variable {A K B L : Type*} [CommSemiring A] [CommSemiring K] [Algebra A K]
  [AddCommMonoid B] [AddCommMonoid L] [Module A B] [Module A L] [Module K L]
  [IsScalarTower A K L]

/-- Let `f : B →ₗ[A] L` be injective, with `L` a module over a localization `K` of `A` at `M`. If
the image of a submodule `N` spans a finitely generated `K`-submodule, then `N` is finitely
generated up to `M`: a finite subset of `N` spans a submodule containing a multiple `a • x`, with
`a ∈ M`, of every `x ∈ N`. -/
theorem exists_finset_smul_mem_span_of_fg_span_image {f : B →ₗ[A] L}
    (hf : Function.Injective f) (M : Submonoid A) [IsLocalization M K] {N : Submodule A B}
    (hN : (span K (f '' N)).FG) :
    ∃ s : Finset B, (s : Set B) ⊆ N ∧ ∀ x ∈ N, ∃ a ∈ M, a • x ∈ span A (s : Set B) := by
  classical
  obtain ⟨s', hs'N, hspan⟩ := (fg_span_iff_fg_span_finset_subset (f '' N)).mp hN
  obtain ⟨s, hsN, rfl⟩ := Finset.subset_set_image_iff.mp hs'N
  refine ⟨s, hsN, fun x hx ↦
    (LinearMap.apply_mem_span_image_iff_exists_smul_mem_span (K := K) hf M).mp ?_⟩
  rw [← Finset.coe_image, ← hspan]
  exact subset_span ⟨x, hx, rfl⟩

end Submodule

namespace TauCeti.Localization.AtPrime

variable {B L B₁ E : Type*} [CommRing B] [IsDomain B] [CommRing L] [Algebra B L]
  [IsFractionRing B L] [CommRing B₁] [IsDomain B₁] [Algebra B B₁]
  [CommRing E] [Algebra B E] [Algebra L E] [Algebra B₁ E]
  [IsScalarTower B L E] [IsScalarTower B B₁ E] [IsFractionRing B₁ E]

/-- Let `B → B₁` be an extension of domains with fraction rings `L` and `E` forming a commuting
square, and let `Q` be a prime of `B₁` lying over a prime `P` of `B`. If the image in `E` of
`c : Localization.AtPrime Q` lies in the `L`-subalgebra generated by the image of `s : Set B₁`, then
multiplying `c` by a nonzero element of `Localization.AtPrime P` places it in the
`Localization.AtPrime P`-subalgebra generated by the image of `s`. -/
theorem exists_mul_mem_adjoin (P : Ideal B) [P.IsPrime] (Q : Ideal B₁) [Q.IsPrime] [Q.LiesOver P]
    {s : Set B₁} {c : Localization.AtPrime Q}
    (hc : algebraMap (Localization.AtPrime Q) E c ∈ Algebra.adjoin L (algebraMap B₁ E '' s)) :
    letI := Localization.AtPrime.algebraOfLiesOver P Q
    ∃ t : Localization.AtPrime P, t ≠ 0 ∧
      algebraMap (Localization.AtPrime P) (Localization.AtPrime Q) t * c ∈
        Algebra.adjoin (Localization.AtPrime P)
          (algebraMap B₁ (Localization.AtPrime Q) '' s) := by
  let := Localization.AtPrime.algebraOfLiesOver P Q
  have : IsScalarTower B (Localization.AtPrime Q) E := .to₁₃₄ B B₁ (Localization.AtPrime Q) E
  let j : Localization.AtPrime Q →ₐ[B] E := IsScalarTower.toAlgHom B (Localization.AtPrime Q) E
  have hj : Function.Injective j := IsFractionRing.injective (Localization.AtPrime Q) E
  have himg : j '' (algebraMap B₁ (Localization.AtPrime Q) '' s) = algebraMap B₁ E '' s := by
    rw [← Set.image_comp]
    exact Set.image_congr fun b _ ↦
      (IsScalarTower.algebraMap_apply B₁ (Localization.AtPrime Q) E b).symm
  have hc' : j.toLinearMap c ∈
      Submodule.span L (j.toLinearMap ''
        (Submonoid.closure (algebraMap B₁ (Localization.AtPrime Q) '' s) : Set _)) := by
    rw [← himg, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span,
      ← MonoidHom.map_mclosure j, Submonoid.coe_map, ← AlgHom.coe_toLinearMap] at hc
    exact hc
  obtain ⟨a, ha, hac⟩ :=
    (LinearMap.apply_mem_span_image_iff_exists_smul_mem_span hj (nonZeroDivisors B)).mp hc'
  rw [← Algebra.adjoin_eq_span, Subalgebra.mem_toSubmodule, Algebra.smul_def,
    IsScalarTower.algebraMap_apply B (Localization.AtPrime P) (Localization.AtPrime Q)] at hac
  refine ⟨algebraMap B (Localization.AtPrime P) a,
    (map_ne_zero_iff _ (IsLocalization.injective _ P.primeCompl_le_nonZeroDivisors)).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp ha), ?_⟩
  exact Algebra.adjoin_le (R := B)
    (S := (Algebra.adjoin (Localization.AtPrime P)
      (algebraMap B₁ (Localization.AtPrime Q) '' s)).restrictScalars B)
    (fun _ hx ↦ Algebra.subset_adjoin hx) hac

end TauCeti.Localization.AtPrime

namespace Module.Finite

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- **Finiteness is local around closed points.** If every maximal ideal `q` of `R` avoids an
element `r` such that the localization `M_r` is a finite `R_r`-module, then `M` is a finite
`R`-module. -/
theorem of_forall_isMaximal_exists_notMem
    (H : ∀ q : Ideal R, q.IsMaximal →
      ∃ r ∉ q, Module.Finite (Localization.Away r) (LocalizedModule.Away r M)) :
    Module.Finite R M := by
  -- The elements `r` with `M_r` finite generate the unit ideal: no maximal ideal contains them.
  refine of_localizationSpan
    {r | Module.Finite (Localization.Away r) (LocalizedModule.Away r M)} ?_ fun r ↦ r.property
  by_contra h
  obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨r, hrq, hr⟩ := H q hq
  exact hrq (hle (Ideal.subset_span hr))

end Module.Finite

end
