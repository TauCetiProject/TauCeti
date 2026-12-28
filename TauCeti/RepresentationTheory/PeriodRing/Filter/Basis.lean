/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic

import TauCeti.LinearAlgebra.Basis.FixedBySemilinear
import TauCeti.LinearAlgebra.Submodule.FixedBySemilinear
import TauCeti.LinearAlgebra.TensorProduct.Retraction

/-!
# Bases of filter-invariant periods

Connects filter-based admissibility (`Representation.periodComparisonFilter`) to `B`-bases of
`B ⊗[F] V` consisting of `l`-invariant periods (`Representation.periodInvariantsFilter`).

## Main results

* `Representation.periodComparisonFilter_surjective_of_basis`: any `B`-basis of `B ⊗[F] V`
  consisting of `l`-invariant periods witnesses surjectivity of `periodComparisonFilter B E l`.
* `Representation.exists_basis_mem_periodInvariantsFilter`,
  `Representation.periodComparisonFilter_surjective_iff_exists_basis`: under invariant-fraction
  divisibility along `l`, an `l`-admissible representation admits a `B`-basis of `l`-invariant
  periods, and conversely.
* `Representation.periodComparisonFilter_surjective_of_injective`: under the same condition on `B`,
  admissibility along `l` passes to subrepresentations, also over a ring `F` of coefficients that
  maps to a field contained in `B`.

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), §5.2;
  J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), 113–184.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Crystalline/Regularity.lean` (`New.Period.IsAdmissible.exists_basis`).
* `periodComparisonFilter_surjective_of_injective` is adapted from
  `New.Period.IsAdmissible.of_jointly_injective` in the same file of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter Module Submodule TensorProduct
open scoped TensorProduct

namespace Representation

section Surjective

variable {F G B E V ι : Type*} [Field F] [CommRing B] [Algebra F B] [AddCommGroup V] [Module F V]
  [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B] [CommSemiring E] [Algebra E B]
  [SMulCommClass F E B] [SMulCommClass G E B] (ρ : Representation F G V) (l : Filter G)

/-- If `B ⊗[F] V` admits a `B`-basis of elements of `periodInvariantsFilter B E l`, then
`ρ.periodComparisonFilter B E l` is surjective. -/
theorem periodComparisonFilter_surjective_of_basis (b : Basis ι B (B ⊗[F] V))
    (hb : ∀ i, b i ∈ ρ.periodInvariantsFilter B E l) :
    Function.Surjective (ρ.periodComparisonFilter B E l) := by
  rw [ρ.periodComparisonFilter_surjective_iff_span_eq_top l, eq_top_iff, ← b.span_eq]
  exact span_mono (Set.range_subset_iff.mpr hb)

end Surjective

section Basis

variable {F G B E V : Type*} [Field F] [CommRing B] [IsCancelMulZero B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  (ρ : Representation F G V) (l : Filter G)

/-- **Basis of `l`-invariant periods.** Under invariant-fraction divisibility along `l`, if `ρ` is
admissible along `l`, then `B ⊗[F] V` has a `B`-basis of `l`-invariant periods. -/
theorem exists_basis_mem_periodInvariantsFilter
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in l, (g • b) * c = b * (g • c)) → c ∣ b)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    ∃ (s : Set (B ⊗[F] V)) (b : Basis s B (B ⊗[F] V)),
      ∀ i, b i ∈ ρ.periodInvariantsFilter B E l := by
  obtain ⟨s, b, hb⟩ := TauCeti.exists_basis_forall_eventually_apply_eq (σ := ρ.periodAction B) hfrac
    (by simpa only [coe_periodInvariantsFilter] using
      (ρ.periodComparisonFilter_surjective_iff_span_eq_top l).mp hsurj)
  exact ⟨s, b, fun i ↦ (mem_periodInvariantsFilter_iff ρ l).mpr (hb i)⟩

/-- Under invariant-fraction divisibility along `l`, `ρ` is admissible along `l` if and only if
`B ⊗[F] V` admits a `B`-basis of elements of `periodInvariantsFilter B E l`. -/
theorem periodComparisonFilter_surjective_iff_exists_basis
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in l, (g • b) * c = b * (g • c)) → c ∣ b) :
    Function.Surjective (ρ.periodComparisonFilter B E l) ↔
      ∃ (s : Set (B ⊗[F] V)) (b : Basis s B (B ⊗[F] V)),
        ∀ i, b i ∈ ρ.periodInvariantsFilter B E l :=
  ⟨ρ.exists_basis_mem_periodInvariantsFilter l hfrac,
    fun ⟨_, b, hb⟩ ↦ ρ.periodComparisonFilter_surjective_of_basis l b hb⟩

end Basis

section Injective

variable {F : Type*} (K : Type*) {G B E V₁ V₂ : Type*} [CommRing F] [Field K] [Algebra F K]
  [CommRing B] [IsDomain B] [Algebra F B] [Algebra K B] [IsScalarTower F K B] [Module.Flat F B]
  [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂] [Monoid G]
  [MulSemiringAction G B] [SMulCommClass G F B] [CommSemiring E] [Algebra E B]
  [SMulCommClass F E B] [SMulCommClass G E B] {ρ₁ : Representation F G V₁}
  {ρ₂ : Representation F G V₂} {l : Filter G}

include K in
/-- **Admissibility along `l` passes to subrepresentations.** Let `B` be an algebra over a field
`K` under `F`, and assume invariant-fraction divisibility along `l`. If `ρ₂` is admissible along
`l` and `f : V₁ → V₂` is an injective linear map that intertwines `ρ₁` and `ρ₂` at `l`-almost
every `g`, then `ρ₁` is admissible along `l`. -/
theorem periodComparisonFilter_surjective_of_injective
    (hfrac : ∀ ⦃b c : B⦄, c ≠ 0 → (∀ᶠ g in l, (g • b) * c = b * (g • c)) → c ∣ b)
    (f : V₁ →ₗ[F] V₂) (hf : ∀ᶠ g in l, ∀ v, f (ρ₁ g v) = ρ₂ g (f v)) (hinj : Function.Injective f)
    (h : Function.Surjective (ρ₂.periodComparisonFilter B E l)) :
    Function.Surjective (ρ₁.periodComparisonFilter B E l) := by
  rw [periodComparisonFilter_surjective_iff_span_eq_top, coe_periodInvariantsFilter] at h ⊢
  -- `B ⊗[F] V₂` is free over `B`, being the scalar extension of `K ⊗[F] V₂`
  have : Module.Free B (B ⊗[F] V₂) :=
    .of_equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange F K B B V₂)
  obtain ⟨Ψ, hΨ⟩ := TauCeti.exists_leftInverse_baseChange_of_flat K (A := B) hinj
  refine TauCeti.span_fixed_eq_top_of_retraction (κ := Unit) (σ := ρ₁.periodAction B)
    (τ := fun _ ↦ ρ₂.periodAction B) hfrac (fun _ ↦ h) (fun _ ↦ f.baseChange B)
    (fun _ x ↦ hf.mono fun g hg ↦ ?_) (Ψ ∘ₗ LinearMap.proj ()) hΨ
  exact (periodAction_baseChange_apply_of_forall hg x).symm

end Injective

end Representation
