/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Admissible

import TauCeti.RepresentationTheory.PeriodRing.Restrict

/-!
# Filter-based period invariants and admissibility along filters

For a representation `ρ` of a monoid `G` on an `F`-vector space `V`, a period ring `B`, a subring
`E` of `G`-invariant scalars, and a filter `l : Filter G`, `Representation.periodInvariantsFilter`
collects the elements of `B ⊗[F] V` fixed by `ρ.periodAction B g` for `l`-almost all `g`. Here
`l = ⊤` recovers ordinary global admissibility (`Representation.periodComparison`), while taking `l`
to be the neighbourhood filter of `1` models admissibility after restriction to an open subgroup
(as used for potential admissibility). `periodInvariantsFilter` is antitone in `l` and sends binary
suprema to intersections, so admissibility (surjectivity of `periodComparisonFilter`) along `l`
implies admissibility along every finer filter `l' ≤ l`, and global admissibility (`⊤`) implies
admissibility along every `l`. Along a compatible monoid homomorphism `φ : G' →* G`, filter-based
invariants and admissibility for `ρ.comp φ` along `l'` equal those for `ρ` along `l'.map φ`.

## Main definitions and results

* `Representation.periodInvariantsFilter`, `Representation.mem_periodInvariantsFilter_iff`,
  `Representation.coe_periodInvariantsFilter`, `Representation.periodInvariantsFilter_top`,
  `Representation.periodInvariantsFilter_antitone`, `Representation.periodInvariantsFilter_sup`
* `Representation.periodComparisonFilter`, `Representation.periodComparisonFilter_tmul`,
  `Representation.range_periodComparisonFilter`,
  `Representation.periodComparisonFilter_surjective_iff_span_eq_top`,
  `Representation.ext_of_periodComparisonFilter_surjective`
* `Representation.periodComparisonFilter_surjective_of_le`,
  `Representation.periodComparisonFilter_injective_top_iff`,
  `Representation.periodComparisonFilter_surjective_top_iff`,
  `Representation.periodComparisonFilter_bijective_top_iff`,
  `Representation.periodComparisonFilter_surjective_of_periodComparison_surjective`
* `Representation.periodInvariantsFilter_comp`,
  `Representation.periodComparisonFilter_surjective_comp_iff`,
  `Representation.periodComparisonFilter_surjective_comp_of_tendsto`,
  `Representation.eqOn_periodInvariantsFilter_comp_iff`,
  `Representation.eq_of_periodComparisonFilter_surjective_comp`

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5;
  J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), 113–184.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Crystalline/Basic.lean` (`New.Period.fixedPeriods`,
  `New.Period.IsAdmissible.mono`, `New.Period.IsCrystalline.isPotentiallyCrystalline`,
  `New.Period.isAdmissible_comp_iff`, `New.Period.IsPotentiallyCrystalline.comp`).
-/

public section

open Filter Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G : Type*} (B E : Type*) {V : Type*} [Field F] [CommRing B] [Algebra F B]
  [AddCommGroup V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- The `E`-submodule of `B ⊗[F] V` fixed by `ρ.periodAction B g` for `l`-almost all `g`. -/
def periodInvariantsFilter (ρ : Representation F G V) (l : Filter G) : Submodule E (B ⊗[F] V) where
  carrier := {x | ∀ᶠ g in l, ρ.periodAction B g x = x}
  add_mem' hx hy := (hx.and hy).mono fun _ ⟨hx', hy'⟩ ↦ by simp [hx', hy']
  zero_mem' := Eventually.of_forall fun _ ↦ map_zero _
  smul_mem' e x hx := hx.mono fun _ hg ↦ by
    rw [← algebraMap_smul B e x, map_smulₛₗ, MulSemiringAction.toRingHom_apply, smul_algebraMap, hg]

variable {B E}

/-- Membership in `periodInvariantsFilter B E l`. -/
@[simp] theorem mem_periodInvariantsFilter_iff (ρ : Representation F G V) (l : Filter G)
    {x : B ⊗[F] V} :
    x ∈ ρ.periodInvariantsFilter B E l ↔ ∀ᶠ g in l, ρ.periodAction B g x = x := Iff.rfl

/-- The underlying set of `periodInvariantsFilter B E l`. -/
@[simp] theorem coe_periodInvariantsFilter (ρ : Representation F G V) (l : Filter G) :
    (ρ.periodInvariantsFilter B E l : Set (B ⊗[F] V)) =
      {x : B ⊗[F] V | ∀ᶠ g in l, ρ.periodAction B g x = x} := by rfl

/-- At `⊤`, `periodInvariantsFilter` recovers `periodInvariants`. -/
@[simp] theorem periodInvariantsFilter_top (ρ : Representation F G V) :
    ρ.periodInvariantsFilter B E ⊤ = ρ.periodInvariants B E := by ext x; simp

/-- `periodInvariantsFilter` is antitone in the filter `l`. -/
theorem periodInvariantsFilter_antitone (ρ : Representation F G V) :
    Antitone (ρ.periodInvariantsFilter B E) := fun _ _ hle _ hx ↦ hx.filter_mono hle

/-- Periods fixed along `l₁ ⊔ l₂` are those fixed along both `l₁` and `l₂`. -/
theorem periodInvariantsFilter_sup (ρ : Representation F G V) (l₁ l₂ : Filter G) :
    ρ.periodInvariantsFilter B E (l₁ ⊔ l₂) =
      ρ.periodInvariantsFilter B E l₁ ⊓ ρ.periodInvariantsFilter B E l₂ := by ext x; simp

variable (B E) in
/-- Fontaine's comparison map `B ⊗[E] D_{B,l}(V) → B ⊗[F] V` for periods fixed along `l`. -/
def periodComparisonFilter (ρ : Representation F G V) (l : Filter G) :
    B ⊗[E] ρ.periodInvariantsFilter B E l →ₗ[B] B ⊗[F] V :=
  (ρ.periodInvariantsFilter B E l).subtype.liftBaseChange B

/-- Evaluation of `periodComparisonFilter` on pure tensors. -/
@[simp] theorem periodComparisonFilter_tmul (ρ : Representation F G V) (l : Filter G) (b : B)
    (x : ρ.periodInvariantsFilter B E l) :
    ρ.periodComparisonFilter B E l (b ⊗ₜ x) = b • (x : B ⊗[F] V) :=
  LinearMap.liftBaseChange_tmul _ _ _ _

/-- The range of `periodComparisonFilter B E l` is the `B`-span of the `l`-invariant periods. -/
theorem range_periodComparisonFilter (ρ : Representation F G V) (l : Filter G) :
    LinearMap.range (ρ.periodComparisonFilter B E l) =
      Submodule.span B (ρ.periodInvariantsFilter B E l : Set (B ⊗[F] V)) := by
  rw [periodComparisonFilter, LinearMap.range_liftBaseChange, Submodule.range_subtype]

/-- Surjectivity of `periodComparisonFilter B E l` equals `l`-invariant periods spanning `B ⊗ V`. -/
theorem periodComparisonFilter_surjective_iff_span_eq_top (ρ : Representation F G V)
    (l : Filter G) : Function.Surjective (ρ.periodComparisonFilter B E l) ↔
      Submodule.span B (ρ.periodInvariantsFilter B E l : Set (B ⊗[F] V)) = ⊤ := by
  rw [← LinearMap.range_eq_top, range_periodComparisonFilter]

/-- If `ρ.periodComparisonFilter B E l` is surjective, then any two `B`-linear maps out of
`B ⊗[F] V` that agree on `ρ.periodInvariantsFilter B E l` are equal. -/
theorem ext_of_periodComparisonFilter_surjective {W : Type*} [AddCommMonoid W] [Module B W]
    (ρ : Representation F G V) (l : Filter G)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) {ψ₁ ψ₂ : B ⊗[F] V →ₗ[B] W}
    (heq : ∀ x ∈ ρ.periodInvariantsFilter B E l, ψ₁ x = ψ₂ x) : ψ₁ = ψ₂ := by
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨z, rfl⟩ := hsurj y
  induction z using TensorProduct.inductionOn with
  | tmul b x => simp [heq x x.property]
  | add _ _ hz₁ hz₂ => simp [hz₁, hz₂]

/-- Admissibility along `l` implies admissibility along every finer filter `l' ≤ l`. -/
theorem periodComparisonFilter_surjective_of_le (ρ : Representation F G V) {l l' : Filter G}
    (hle : l' ≤ l) (h : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    Function.Surjective (ρ.periodComparisonFilter B E l') := by
  rw [← LinearMap.range_eq_top, range_periodComparisonFilter] at h ⊢
  exact eq_top_mono (Submodule.span_mono (ρ.periodInvariantsFilter_antitone hle)) h

/-- Injectivity of `periodComparisonFilter B E ⊤` equals injectivity of `periodComparison B E`. -/
theorem periodComparisonFilter_injective_top_iff (ρ : Representation F G V) :
    Function.Injective (ρ.periodComparisonFilter B E ⊤) ↔
      Function.Injective (ρ.periodComparison B E) := by
  rw [periodComparisonFilter, periodComparison_def, periodInvariantsFilter_top]

/-- Surjectivity of `periodComparisonFilter B E ⊤` equals surjectivity of `periodComparison B E`. -/
theorem periodComparisonFilter_surjective_top_iff (ρ : Representation F G V) :
    Function.Surjective (ρ.periodComparisonFilter B E ⊤) ↔
      Function.Surjective (ρ.periodComparison B E) := by
  rw [← LinearMap.range_eq_top, range_periodComparisonFilter, periodInvariantsFilter_top,
    ← LinearMap.range_eq_top, range_periodComparison]

/-- Bijectivity of `periodComparisonFilter B E ⊤` equals bijectivity of `periodComparison B E`. -/
theorem periodComparisonFilter_bijective_top_iff (ρ : Representation F G V) :
    Function.Bijective (ρ.periodComparisonFilter B E ⊤) ↔
      Function.Bijective (ρ.periodComparison B E) :=
  and_congr (periodComparisonFilter_injective_top_iff ρ)
    (periodComparisonFilter_surjective_top_iff ρ)

/-- Global admissibility implies admissibility along every filter `l`. -/
theorem periodComparisonFilter_surjective_of_periodComparison_surjective
    (ρ : Representation F G V) (l : Filter G) (h : Function.Surjective (ρ.periodComparison B E)) :
    Function.Surjective (ρ.periodComparisonFilter B E l) :=
  ρ.periodComparisonFilter_surjective_of_le le_top
    (ρ.periodComparisonFilter_surjective_top_iff.mpr h)

section Pullback

variable {G' : Type*} [Monoid G'] [MulSemiringAction G' B] [SMulCommClass G' F B]
  [SMulCommClass G' E B]

/-- `l'`-invariant periods of `ρ.comp φ` equal `(l'.map φ)`-invariant periods of `ρ`. -/
theorem periodInvariantsFilter_comp (ρ : Representation F G V) (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) (l' : Filter G') :
    periodInvariantsFilter B E (ρ.comp φ) l' = ρ.periodInvariantsFilter B E (l'.map φ) := by
  ext x; simp [periodAction_comp ρ φ hφ, eventually_map]

/-- `ρ.comp φ` is admissible along `l'` iff `ρ` is admissible along `l'.map φ`. -/
theorem periodComparisonFilter_surjective_comp_iff (ρ : Representation F G V) (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) (l' : Filter G') :
    Function.Surjective (periodComparisonFilter B E (ρ.comp φ) l') ↔
      Function.Surjective (ρ.periodComparisonFilter B E (l'.map φ)) := by
  simp only [← LinearMap.range_eq_top, range_periodComparisonFilter,
    periodInvariantsFilter_comp ρ φ hφ]

/-- If `φ` tends from `l'` to `l` and `ρ` is admissible along `l`, so is `ρ.comp φ` along `l'`. -/
theorem periodComparisonFilter_surjective_comp_of_tendsto (ρ : Representation F G V)
    (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) {l : Filter G} {l' : Filter G'}
    (hφl : Tendsto φ l' l) (h : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    Function.Surjective (periodComparisonFilter B E (ρ.comp φ) l') :=
  (periodComparisonFilter_surjective_comp_iff ρ φ hφ l').mpr
    (ρ.periodComparisonFilter_surjective_of_le hφl h)

/-- Two maps out of `B ⊗[F] V` agree on the `l'`-invariant periods of `ρ.comp φ` if and only if
they agree on the `(l'.map φ)`-invariant periods of `ρ`. -/
theorem eqOn_periodInvariantsFilter_comp_iff {α : Type*} (ρ : Representation F G V) (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) (l' : Filter G') {f₁ f₂ : B ⊗[F] V → α} :
    Set.EqOn f₁ f₂ (periodInvariantsFilter B E (ρ.comp φ) l') ↔
      Set.EqOn f₁ f₂ (ρ.periodInvariantsFilter B E (l'.map φ)) := by
  rw [periodInvariantsFilter_comp ρ φ hφ l']

/-- If `φ : G' →* G` tends from `l'` to `l`, `ρ` is `B`-admissible along `l`, and two `B`-linear
maps `β'` and `β` out of `B ⊗[F] V` agree with the same map `T` on the `l'`-invariant periods of
`ρ.comp φ` and the `l`-invariant periods of `ρ` respectively, then `β' = β`. -/
theorem eq_of_periodComparisonFilter_surjective_comp {W : Type*} [AddCommMonoid W] [Module B W]
    (ρ : Representation F G V) (φ : G' →* G) (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b)
    {l : Filter G} {l' : Filter G'} (hφl : Tendsto φ l' l)
    (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l)) {T : B ⊗[F] V → W}
    {β' β : B ⊗[F] V →ₗ[B] W}
    (hβ' : ∀ x ∈ periodInvariantsFilter B E (ρ.comp φ) l', β' x = T x)
    (hβ : ∀ x ∈ ρ.periodInvariantsFilter B E l, β x = T x) : β' = β := by
  refine ρ.ext_of_periodComparisonFilter_surjective l hsurj fun x hx ↦ ?_
  have hx' : x ∈ periodInvariantsFilter B E (ρ.comp φ) l' := by
    rw [periodInvariantsFilter_comp ρ φ hφ l']
    exact ρ.periodInvariantsFilter_antitone hφl hx
  rw [hβ' x hx', hβ x hx]

end Pullback

end Representation
