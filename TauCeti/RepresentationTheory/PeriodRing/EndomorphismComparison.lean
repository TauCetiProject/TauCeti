/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing
import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Algebra.Hom
import TauCeti.LinearAlgebra.Dimension.LinearMap
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Period comparison and invariant bijectivity via a range-factoring endomorphism

Given an injective `G`-equivariant `F`-algebra map `ι : B₀ →ₐ[F] B` and a `G`-equivariant
`φ : B →ₐ[F] B` with `Set.range φ ⊆ Set.range ι` (such as `B_cris ↪ B_max` and Frobenius):
* `exists_algHom_comp_eq_of_range_subset` factors `φ` through `ι` as a `G`-equivariant
  `ψ : B →ₐ[F] B₀` via `AlgHom.range_comp_left_of_injective`.
* Surjectivity of `periodComparison` transfers both ways with no finiteness, continuity, or
  injectivity of `φ`; for regular `B₀`, bijectivity for `B₀` equals surjectivity for `B`.
* When `E₀` is a field, `ι` is `E₀`-linear, `φ` is injective and `σ`-semilinear over
  `σ : E₀ ≃+* E₀`, and `ρ.periodInvariants B₀ E₀` is finite-dimensional over `E₀`,
  `periodInvariantsMap` is bijective and yields `periodInvariantsEquivOfRangeSubset`.

## Provenance
Original formalization with no external formal source; the invariant-bijectivity argument
abstracts Caruso, Theorem 4.3.6 into Tau Ceti's `Representation.periodInvariants` framework.

## References
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5.
* X. Caruso, *An introduction to p-adic period rings* (2019), Theorem 4.3.6.
-/

public section

open Module TensorProduct
open scoped TensorProduct
namespace Representation

/-- An equivariant endomorphism `φ : B →ₐ[F] B` whose range lies in the range of an injective
equivariant `ι : B₀ →ₐ[F] B` factors as `ι ∘ ψ` for a `G`-equivariant `ψ : B →ₐ[F] B₀`. -/
theorem exists_algHom_comp_eq_of_range_subset {F G B₀ B : Type*} [CommSemiring F]
    [Semiring B₀] [Algebra F B₀] [SMul G B₀] [Semiring B] [Algebra F B] [SMul G B]
    (ι : B₀ →ₐ[F] B) (hι_inj : Function.Injective ι)
    (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
    (φ : B →ₐ[F] B) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
    (hrange : Set.range φ ⊆ Set.range ι) :
    ∃ ψ : B →ₐ[F] B₀, (∀ b : B, ι (ψ b) = φ b) ∧ (∀ (g : G) (b : B), g • ψ b = ψ (g • b)) := by
  obtain ⟨ψ, hψ⟩ : φ ∈ Set.range (fun x : B →ₐ[F] B₀ ↦ ι.comp x) :=
    (AlgHom.range_comp_left_of_injective ι hι_inj).ge fun b ↦ hrange ⟨b, rfl⟩
  have hιψ (b : B) : ι (ψ b) = φ b := DFunLike.congr_fun hψ b
  exact ⟨ψ, hιψ, fun g b ↦ hι_inj (by rw [← hι, hιψ, hιψ, hφ])⟩

variable {F G B₀ B V : Type*} [Field F] [Monoid G]
  [CommRing B₀] [Algebra F B₀] [MulSemiringAction G B₀] [SMulCommClass G F B₀]
  [CommRing B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
  [AddCommGroup V] [Module F V]

section RangeSubset
variable (ι : B₀ →ₐ[F] B) (hι_inj : Function.Injective ι)
  (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
  (φ : B →ₐ[F] B) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
  (hrange : Set.range φ ⊆ Set.range ι) (ρ : Representation F G V)
include hι_inj hι hφ hrange

/-- Surjectivity of `periodComparison` is equivalent for `B₀` and `B` whenever an injective
`G`-equivariant `ι : B₀ →ₐ[F] B` has `Set.range φ ⊆ Set.range ι` for a `G`-equivariant
`φ : B →ₐ[F] B` (no finiteness, continuity, or injectivity of `φ` assumed). -/
theorem periodComparison_surjective_iff_of_range_subset (E₀ E : Type*) [CommSemiring E₀]
    [Algebra E₀ B₀] [SMulCommClass F E₀ B₀] [SMulCommClass G E₀ B₀]
    [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B] :
    Function.Surjective (ρ.periodComparison B₀ E₀) ↔
      Function.Surjective (ρ.periodComparison B E) := by
  obtain ⟨ψ, -, hψ⟩ := exists_algHom_comp_eq_of_range_subset ι hι_inj hι φ hφ hrange
  exact ⟨periodComparison_surjective_of_algHom ρ ι hι E₀ E,
    periodComparison_surjective_of_algHom ρ ψ hψ E E₀⟩

/-- For regular `B₀`, bijectivity of `ρ.periodComparison B₀ E₀` is equivalent to surjectivity of
`ρ.periodComparison B E` under a range-factoring endomorphism `φ`. -/
theorem periodComparison_bijective_iff_surjective_of_range_subset (E₀ E : Type*) [Field E₀]
    [Algebra E₀ B₀] [SMulCommClass F E₀ B₀] [SMulCommClass G E₀ B₀]
    [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
    (h₀ : TauCeti.IsRegularPeriodRing F E₀ G B₀) :
    Function.Bijective (ρ.periodComparison B₀ E₀) ↔ Function.Surjective (ρ.periodComparison B E) :=
  ⟨fun h ↦ (periodComparison_surjective_iff_of_range_subset ι hι_inj hι φ hφ hrange ρ E₀ E).mp
      h.surjective,
    fun h ↦ ⟨ρ.periodComparison_injective h₀,
      (periodComparison_surjective_iff_of_range_subset ι hι_inj hι φ hφ hrange ρ E₀ E).mpr h⟩⟩

/-- For regular `B₀` and `B`, admissibility is equivalent under a range-factoring `φ`. -/
theorem periodComparison_bijective_iff_of_range_subset (E₀ E : Type*) [Field E₀]
    [Algebra E₀ B₀] [SMulCommClass F E₀ B₀] [SMulCommClass G E₀ B₀]
    [Field E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
    (h₀ : TauCeti.IsRegularPeriodRing F E₀ G B₀) (h : TauCeti.IsRegularPeriodRing F E G B) :
    Function.Bijective (ρ.periodComparison B₀ E₀) ↔ Function.Bijective (ρ.periodComparison B E) :=
  (periodComparison_bijective_iff_surjective_of_range_subset ι hι_inj hι φ hφ hrange ρ
      E₀ E h₀).trans ⟨fun hs ↦ ⟨ρ.periodComparison_injective h, hs⟩, fun hb ↦ hb.surjective⟩

end RangeSubset

section InvariantsBijective
variable (E₀ : Type*) [Field E₀]
  [Algebra E₀ B₀] [SMulCommClass F E₀ B₀] [SMulCommClass G E₀ B₀]
  [Algebra E₀ B] [SMulCommClass F E₀ B] [SMulCommClass G E₀ B]
  (ρ : Representation F G V) [Module.Finite E₀ (ρ.periodInvariants B₀ E₀)]
  (ι : B₀ →ₐ[F] B) (hι_inj : Function.Injective ι)
  (hι : ∀ (g : G) (b₀ : B₀), g • ι b₀ = ι (g • b₀))
  (hιE : ∀ e : E₀, ι (algebraMap E₀ B₀ e) = algebraMap E₀ B e) (σ : E₀ ≃+* E₀)
include hι_inj

/-- If `ι : B₀ →ₐ[F] B` is injective, `G`-equivariant, and `E₀`-linear, `ψ : B →ₐ[F] B₀` is
injective, `G`-equivariant, and `σ`-semilinear over `σ : E₀ ≃+* E₀`, and `ρ.periodInvariants B₀ E₀`
is finite-dimensional over `E₀`, then `periodInvariantsMap` is bijective. -/
theorem periodInvariantsMap_bijective_of_algHom_semilinear (ψ : B →ₐ[F] B₀)
    (hψ_inj : Function.Injective ψ) (hψ : ∀ (g : G) (b : B), g • ψ b = ψ (g • b))
    (hψσ : ∀ e : E₀, ψ (algebraMap E₀ B e) = algebraMap E₀ B₀ (σ e)) :
    Function.Bijective (periodInvariantsMap ρ ι hι E₀ E₀ hιE) := by
  let g : ρ.periodInvariants B E₀ →ₛₗ[σ.toRingHom] ρ.periodInvariants B₀ E₀ :=
    { toFun := fun x ↦ ⟨ψ.toLinearMap.rTensor V x.val,
        rTensor_mem_periodInvariants ρ ψ hψ E₀ E₀ x.prop⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun e x ↦ Subtype.ext <| by
        simp only [Submodule.coe_smul_of_tower, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← algebraMap_smul B e, ← algebraMap_smul B₀ (σ e),
          AlgHom.rTensor_toLinearMap_apply_smul, hψσ] }
  have hf_inj : Function.Injective (periodInvariantsMap ρ ι hι E₀ E₀ hιE) := fun _ _ h ↦
    Subtype.ext <| Module.Flat.rTensor_preserves_injective_linearMap ι.toLinearMap hι_inj <| by
      simpa only [coe_periodInvariantsMap] using congrArg Subtype.val h
  have hg_inj : Function.Injective g := fun _ _ h ↦
    Subtype.ext <| Module.Flat.rTensor_preserves_injective_linearMap ψ.toLinearMap hψ_inj
      (congrArg Subtype.val h)
  exact LinearMap.bijective_of_injective_of_injectiveₛ
    (M := ρ.periodInvariants B₀ E₀) (N := ρ.periodInvariants B E₀) σ _ hf_inj g hg_inj

/-- Range-factoring form of `periodInvariantsMap_bijective_of_algHom_semilinear`: an injective
`G`-equivariant `σ`-semilinear endomorphism `φ : B →ₐ[F] B` with `Set.range φ ⊆ Set.range ι`
makes `periodInvariantsMap` bijective. -/
theorem periodInvariantsMap_bijective_of_range_subset (φ : B →ₐ[F] B)
    (hφ_inj : Function.Injective φ) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
    (hφσ : ∀ e : E₀, φ (algebraMap E₀ B e) = algebraMap E₀ B (σ e))
    (hrange : Set.range φ ⊆ Set.range ι) :
    Function.Bijective (periodInvariantsMap ρ ι hι E₀ E₀ hιE) := by
  obtain ⟨ψ, hιψ, hψ⟩ := exists_algHom_comp_eq_of_range_subset ι hι_inj hι φ hφ hrange
  exact periodInvariantsMap_bijective_of_algHom_semilinear E₀ ρ ι hι_inj hι hιE σ ψ
    (fun _ _ h ↦ hφ_inj (by rw [← hιψ, ← hιψ, h])) hψ
    (fun e ↦ hι_inj (by rw [hιψ, hφσ, hιE]))

/-- The `E₀`-linear equivalence `ρ.periodInvariants B₀ E₀ ≃ₗ[E₀] ρ.periodInvariants B E₀` induced
by an injective `E₀`-linear `ι` and an injective `σ`-semilinear endomorphism `φ` with
`Set.range φ ⊆ Set.range ι`. -/
noncomputable def periodInvariantsEquivOfRangeSubset (φ : B →ₐ[F] B)
    (hφ_inj : Function.Injective φ) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
    (hφσ : ∀ e : E₀, φ (algebraMap E₀ B e) = algebraMap E₀ B (σ e))
    (hrange : Set.range φ ⊆ Set.range ι) :
    ρ.periodInvariants B₀ E₀ ≃ₗ[E₀] ρ.periodInvariants B E₀ :=
  LinearEquiv.ofBijective (periodInvariantsMap ρ ι hι E₀ E₀ hιE)
    (periodInvariantsMap_bijective_of_range_subset E₀ ρ ι hι_inj hι hιE σ φ hφ_inj hφ hφσ hrange)

/-- Underlying value of `periodInvariantsEquivOfRangeSubset`. -/
@[simp]
theorem coe_periodInvariantsEquivOfRangeSubset (φ : B →ₐ[F] B)
    (hφ_inj : Function.Injective φ) (hφ : ∀ (g : G) (b : B), g • φ b = φ (g • b))
    (hφσ : ∀ e : E₀, φ (algebraMap E₀ B e) = algebraMap E₀ B (σ e))
    (hrange : Set.range φ ⊆ Set.range ι) (x : ρ.periodInvariants B₀ E₀) :
    (periodInvariantsEquivOfRangeSubset E₀ ρ ι hι_inj hι hιE σ φ hφ_inj hφ hφσ hrange x :
      B ⊗[F] V) = ι.toLinearMap.rTensor V x.val :=
  coe_periodInvariantsMap ρ ι hι hιE x

end InvariantsBijective

end Representation
