/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.EigenQuotient
public import TauCeti.RepresentationTheory.PeriodRing.Admissible

/-!
# Admissibility of eigenquotients

For an eigenquotient `F i : V i → Q` (`TauCeti.IsEigenQuotient`) of representations `ρ i` over `K`,
with values in a representation `r` on an `L`-module `Q`, the `K`-linear maps `x ↦ l • F i x`
(`l : L`) are equivariant and their images span `Q` over `K`
(`TauCeti.IsEigenQuotient.span_range_smul_eq_top`). By
`Representation.periodComparison_surjective_of_span_eq_top`, the comparison map of `r`, read as a
representation over `K`, is therefore surjective as soon as those of all `ρ i` are
(`TauCeti.IsEigenQuotient.periodComparison_surjective`). For a regular period ring `B` over a field
`K`, with field of invariants `E`, the comparison maps are injective, so bijectivity
(`B`-admissibility) passes from the `ρ i` to `r`
(`TauCeti.IsEigenQuotient.periodComparison_bijective`).

For `B = B_cris`, with field of `Γ`-invariants `E = K₀`, bijectivity of the comparison map is
the definition of a crystalline representation (Fontaine–Ouyang, *Theory of p-adic Galois
representations*), so an eigenquotient of crystalline representations is crystalline. When `Γ`
maps to the absolute Galois group of `K` with open image, the `Γ`-invariants of `B_cris` form a
field; this is the only use of that assumption, and it enters as the regularity hypothesis
`hB : IsRegularPeriodRing K E Γ B`. The surjective half needs no hypothesis on `Γ`.

## Main results

* `TauCeti.IsEigenQuotient.periodComparison_surjective`,
  `TauCeti.IsEigenQuotient.periodComparison_bijective`: surjectivity and bijectivity of
  `periodComparison` pass to an eigenquotient.

## Attribution

* Adapts the theorem `New.Variety.IsEigenQuotient.isCrystalline` in
  `grh/src/Lib/Shimura/Eigenspace.lean` of https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC); the
  proofs here were written independently.
-/

public section

open TensorProduct

namespace TauCeti

variable {K L Γ S ι : Type*} {V : ι → Type*}

section Semiring

variable [CommSemiring K] [CommSemiring L] [Algebra K L]
  [Monoid Γ] [∀ i, AddCommMonoid (V i)] [∀ i, Module K (V i)]
  {ρ : ∀ i, Representation K Γ (V i)} {T : ∀ i, S → Module.End K (V i)} {θ : S → L}
  {Q : Type*} [AddCommMonoid Q] [Module L Q] [Module K Q] [IsScalarTower K L Q]
  {r : Representation L Γ Q} {F : ∀ i, V i →ₗ[K] Q}

variable (B : Type*) [CommSemiring B] [Algebra K B] [MulSemiringAction Γ B] [SMulCommClass Γ K B]
  (E : Type*) [CommSemiring E] [Algebra E B] [SMulCommClass Γ E B]

/-- If the comparison maps of all `ρ i` are surjective, so is that of an eigenquotient `r`, read
as a representation over `K`. -/
theorem IsEigenQuotient.periodComparison_surjective (h : IsEigenQuotient ρ T θ r F)
    (hρ : ∀ i, Function.Surjective ((ρ i).periodComparison B E)) :
    Function.Surjective ((r.restrictScalars K).periodComparison B E) :=
  Representation.periodComparison_surjective_of_span_eq_top B E (ρ := fun p : L × ι ↦ ρ p.2)
    (fun p ↦ (LinearMap.lsmul L Q p.1).restrictScalars K ∘ₗ F p.2)
    (fun p g v ↦ by simp [h.map_apply]) h.span_range_smul_eq_top fun p ↦ hρ p.2

end Semiring

variable [Field K] [CommSemiring L] [Algebra K L] [Monoid Γ] [∀ i, AddCommMonoid (V i)]
  [∀ i, Module K (V i)] {ρ : ∀ i, Representation K Γ (V i)} {T : ∀ i, S → Module.End K (V i)}
  {θ : S → L} {Q : Type*} [AddCommGroup Q] [Module L Q] [Module K Q] [IsScalarTower K L Q]
  {r : Representation L Γ Q} {F : ∀ i, V i →ₗ[K] Q} {B : Type*} [CommRing B] [Algebra K B]
  [MulSemiringAction Γ B] [SMulCommClass Γ K B] {E : Type*} [Field E] [Algebra E B]
  [SMulCommClass K E B] [SMulCommClass Γ E B]

/-- For a regular period ring `B` with field of invariants `E`, if the comparison maps of all
`ρ i` are bijective (the `ρ i` are `B`-admissible), so is that of an eigenquotient `r`, read as a
representation over `K`. For `B = B_cris`: an eigenquotient of crystalline representations is
crystalline. -/
theorem IsEigenQuotient.periodComparison_bijective (h : IsEigenQuotient ρ T θ r F)
    (hB : IsRegularPeriodRing K E Γ B)
    (hρ : ∀ i, Function.Bijective ((ρ i).periodComparison B E)) :
    Function.Bijective ((r.restrictScalars K).periodComparison B E) :=
  ⟨(r.restrictScalars K).periodComparison_injective hB,
    h.periodComparison_surjective B E fun i ↦ (hρ i).2⟩

end TauCeti
