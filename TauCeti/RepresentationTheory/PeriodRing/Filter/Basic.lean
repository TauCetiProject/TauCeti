/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Basic
public import TauCeti.RepresentationTheory.PeriodRing.Admissible
public import TauCeti.RepresentationTheory.RestrictScalars

import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import TauCeti.RepresentationTheory.PeriodRing.Restrict

/-!
# Filter-based period invariants and admissibility along filters

For a representation `ρ` of a monoid `G` on an `F`-module `V`, a period ring `B`, a subring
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
  `Representation.periodComparisonFilter_surjective_iff_span_eq_top`
* `Representation.periodComparisonFilter_surjective_of_le`,
  `Representation.periodComparisonFilter_surjective_of_span_eq_top`,
  `Representation.periodComparisonFilter_surjective_of_surjective`,
  `Representation.periodComparisonFilter_injective_top_iff`,
  `Representation.periodComparisonFilter_surjective_top_iff`,
  `Representation.periodComparisonFilter_bijective_top_iff`,
  `Representation.periodComparisonFilter_surjective_of_periodComparison_surjective`
* `Representation.periodInvariantsFilter_comp`,
  `Representation.periodComparisonFilter_surjective_comp_iff`,
  `Representation.periodComparisonFilter_surjective_comp_of_tendsto`,
  `Representation.eq_of_periodComparisonFilter_surjective_of_tendsto`
* `Representation.periodComparisonFilter_surjective_iff_exists_principal_of_hasBasis`: for `V`
  finitely generated over a coefficient ring commuting with the action and any basis of `l`,
  surjectivity of `periodComparisonFilter B E l` equals its surjectivity along the principal
  filter of one basis set.

## References

* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory* (2009), Chapter 5;
  J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque **223** (1994), 113–184.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/PadicHodge/Crystalline/Basic.lean` (`New.Period.fixedPeriods`,
  `New.Period.IsAdmissible.mono`, `New.Period.IsCrystalline.isPotentiallyCrystalline`,
  `New.Period.isAdmissible_comp_iff`, `New.Period.IsPotentiallyCrystalline.comp`).
* `baseChange_mem_periodInvariantsFilter` is adapted from
  `New.Period.fixedPeriods.periodTensorMap_mem` in `src/Lib/PadicHodge/Crystalline/Basic.lean` of
  https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
  descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), and
  `periodComparisonFilter_surjective_of_surjective` from
  `New.Period.IsAdmissible.periodTensorMap_mem_span_fixedPeriods` in the same file.
-/

public section

open Filter Module TensorProduct
open scoped TensorProduct

namespace Representation

variable {F G : Type*} (B E : Type*) {V : Type*} [CommSemiring F] [CommSemiring B] [Algebra F B]
  [AddCommMonoid V] [Module F V] [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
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

/-- An `F`-linear map that intertwines `ρ₁` and `ρ₂` at `l`-almost every `g` sends
`l`-invariant periods of `ρ₁` to `l`-invariant periods of `ρ₂` after base change to `B`. -/
theorem baseChange_mem_periodInvariantsFilter {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module F V₁]
    [AddCommMonoid V₂] [Module F V₂] {ρ₁ : Representation F G V₁} {ρ₂ : Representation F G V₂}
    {l : Filter G} {f : V₁ →ₗ[F] V₂} (hf : ∀ᶠ g in l, ∀ v, f (ρ₁ g v) = ρ₂ g (f v))
    {x : B ⊗[F] V₁} (hx : x ∈ ρ₁.periodInvariantsFilter B E l) :
    f.baseChange B x ∈ ρ₂.periodInvariantsFilter B E l := by
  rw [mem_periodInvariantsFilter_iff] at hx ⊢
  filter_upwards [hx, hf] with g hg hfg
  rw [periodAction_baseChange_apply_of_forall hfg, hg]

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

/-- Admissibility along `l` implies admissibility along every finer filter `l' ≤ l`. -/
theorem periodComparisonFilter_surjective_of_le (ρ : Representation F G V) {l l' : Filter G}
    (hle : l' ≤ l) (h : Function.Surjective (ρ.periodComparisonFilter B E l)) :
    Function.Surjective (ρ.periodComparisonFilter B E l') := by
  rw [← LinearMap.range_eq_top, range_periodComparisonFilter] at h ⊢
  exact eq_top_mono (Submodule.span_mono (ρ.periodInvariantsFilter_antitone hle)) h

/-- If the images of maps `f i` from representations admissible along `l` span the target and
each `f i` is equivariant at `l`-almost every `g`, the target is admissible along `l`. -/
theorem periodComparisonFilter_surjective_of_span_eq_top {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module F (V i)] {ρ : ∀ i, Representation F G (V i)}
    {W : Type*} [AddCommMonoid W] [Module F W] {σ : Representation F G W} {l : Filter G}
    (f : ∀ i, V i →ₗ[F] W) (hf : ∀ i, ∀ᶠ g in l, ∀ v, f i (ρ i g v) = σ g (f i v))
    (hspan : Submodule.span F (⋃ i, Set.range (f i)) = ⊤)
    (h : ∀ i, Function.Surjective ((ρ i).periodComparisonFilter B E l)) :
    Function.Surjective (σ.periodComparisonFilter B E l) := by
  rw [← Set.range_sigma_eq_iUnion_range (fun x : Σ i, V i ↦ f x.1 x.2)] at hspan
  rw [periodComparisonFilter_surjective_iff_span_eq_top, eq_top_iff,
    ← TauCeti.span_one_tmul_eq_top (A := B) hspan, Submodule.span_le]
  rintro _ ⟨⟨i, x⟩, rfl⟩
  simp only [SetLike.mem_coe, ← LinearMap.baseChange_tmul (f i) (1 : B) x]
  apply Submodule.mapsTo_span (f := (f i).baseChange B)
    (fun _ hx ↦ baseChange_mem_periodInvariantsFilter (hf i) hx)
  rw [(periodComparisonFilter_surjective_iff_span_eq_top (ρ i) l).1 (h i)]
  exact Submodule.mem_top

/-- Admissibility along `l` passes to quotients: it is carried along a surjective linear map that
intertwines `ρ₁` and `ρ₂` at `l`-almost every `g`. -/
theorem periodComparisonFilter_surjective_of_surjective {V₁ V₂ : Type*} [AddCommMonoid V₁]
    [Module F V₁] [AddCommMonoid V₂] [Module F V₂] {ρ₁ : Representation F G V₁}
    {ρ₂ : Representation F G V₂} {l : Filter G} (f : V₁ →ₗ[F] V₂)
    (hf : ∀ᶠ g in l, ∀ v, f (ρ₁ g v) = ρ₂ g (f v)) (hsurj : Function.Surjective f)
    (h : Function.Surjective (ρ₁.periodComparisonFilter B E l)) :
    Function.Surjective (ρ₂.periodComparisonFilter B E l) :=
  periodComparisonFilter_surjective_of_span_eq_top (ι := Unit) (ρ := fun _ ↦ ρ₁) (fun _ ↦ f)
    (fun _ ↦ hf) (by rw [Set.iUnion_const, Set.range_eq_univ.2 hsurj, Submodule.span_univ])
    fun _ ↦ h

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

/-- If `φ : G' →* G` tends from `l'` to `l`, `ρ` is `B`-admissible along `l`, and two `B`-linear
maps `β'` and `β` out of `B ⊗[F] V` agree with the same map `T` on the `l'`-invariant periods of
`ρ.comp φ` and the `l`-invariant periods of `ρ` respectively, then `β' = β`. -/
theorem eq_of_periodComparisonFilter_surjective_of_tendsto {W : Type*} [AddCommMonoid W]
    [Module B W] (ρ : Representation F G V) (φ : G' →* G)
    (hφ : ∀ (g' : G') (b : B), g' • b = φ g' • b) {l : Filter G} {l' : Filter G'}
    (hφl : Tendsto φ l' l) (hsurj : Function.Surjective (ρ.periodComparisonFilter B E l))
    {T : B ⊗[F] V → W} {β' β : B ⊗[F] V →ₗ[B] W}
    (hβ' : ∀ x ∈ periodInvariantsFilter B E (ρ.comp φ) l', β' x = T x)
    (hβ : ∀ x ∈ ρ.periodInvariantsFilter B E l, β x = T x) : β' = β := by
  refine LinearMap.ext_on ((ρ.periodComparisonFilter_surjective_iff_span_eq_top l).mp hsurj)
    fun x hx ↦ ?_
  have hx' : x ∈ periodInvariantsFilter B E (ρ.comp φ) l' := by
    rw [periodInvariantsFilter_comp ρ φ hφ l']
    exact ρ.periodInvariantsFilter_antitone hφl hx
  rw [hβ' x hx', hβ x hx]

end Pullback

-- The coefficient ring may be larger than the base ring of the period tensor product.
section FiniteOverCoefficients

variable {F R G V : Type*} (B E : Type*) [CommSemiring F] [Semiring R] [Algebra F R]
  [CommSemiring B] [Algebra F B] [AddCommMonoid V] [Module F V] [Module R V] [IsScalarTower F R V]
  [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- If `V` is finitely generated over the coefficient ring, surjectivity of comparison along a
filter with a basis is equivalent to surjectivity along the principal filter of one basis set. -/
theorem periodComparisonFilter_surjective_iff_exists_principal_of_hasBasis
    [Module.Finite R V] (ρ : Representation R G V)
    {I : Type*} {l : Filter G} {p : I → Prop} {H : I → Set G}
    (hl : l.HasBasis p H) :
    Function.Surjective ((ρ.restrictScalars F).periodComparisonFilter B E l) ↔
      ∃ i, p i ∧ Function.Surjective
        ((ρ.restrictScalars F).periodComparisonFilter B E (𝓟 (H i))) := by
  classical
  let σ := ρ.restrictScalars F
  constructor
  · intro h
    rw [periodComparisonFilter_surjective_iff_span_eq_top] at h
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := V)
    -- One finite set `T` of periods spans the images `1 ⊗ v` of the generators `v ∈ s`.
    obtain ⟨T, hT, hsT⟩ := Submodule.subset_span_finite_of_subset_span
      (s := (σ.periodInvariantsFilter B E l : Set (B ⊗[F] V)))
      (t := s.image fun v ↦ (1 : B) ⊗ₜ[F] v) fun x _ ↦ by
        rw [SetLike.mem_coe, h]
        exact Submodule.mem_top
    have he : ∀ᶠ g in l, ∀ d ∈ T, σ.periodAction B g d = d :=
      (eventually_all_finset T).2 fun d hd ↦ (σ.mem_periodInvariantsFilter_iff l).1 (hT hd)
    obtain ⟨i, hpi, hi⟩ := hl.eventually_iff.1 he
    let P := σ.periodInvariantsFilter B E (𝓟 (H i))
    have hTP : (T : Set (B ⊗[F] V)) ⊆ P := fun d hd ↦
      (σ.mem_periodInvariantsFilter_iff _).2 (Filter.mem_principal.2 fun g hg ↦ hi hg d hd)
    let c (a : R) : σ.IntertwiningMap σ :=
      (Algebra.lsmul F F V a).intertwiningMap_of_isIntertwiningMap σ σ (fun g v ↦ by simp [σ])
    -- The `R`-action on `V` preserves the periods, hence their `B`-span.
    have hc (a : R) : Set.MapsTo ((c a).toLinearMap.baseChange B)
        (Submodule.span B (P : Set (B ⊗[F] V))) (Submodule.span B (P : Set (B ⊗[F] V))) :=
      Submodule.mapsTo_span fun _ hy ↦ baseChange_mem_periodInvariantsFilter
        (f := (c a).toLinearMap) (.of_forall fun g v ↦ congr($((c a).isIntertwining' g) v))
        (SetLike.mem_coe.1 hy)
    have h1 (v : V) : (1 : B) ⊗ₜ[F] v ∈ Submodule.span B (P : Set (B ⊗[F] V)) := by
      have hvs : v ∈ Submodule.span R (s : Set V) := hs ▸ Submodule.mem_top
      induction hvs using Submodule.span_induction with
      | mem v hvs => exact Submodule.span_mono hTP (hsT (Finset.mem_image_of_mem _ hvs))
      | zero => simp
      | add v w _ _ hv hw => rw [TensorProduct.tmul_add]; exact add_mem hv hw
      | smul a v _ hv =>
        simpa only [LinearMap.baseChange_tmul, c, IntertwiningMap.toLinearMap_apply,
          LinearMap.toIntertwiningMap, Algebra.lsmul_coe, SetLike.mem_coe] using hc a hv
    refine ⟨i, hpi, (σ.periodComparisonFilter_surjective_iff_span_eq_top _).2 ?_⟩
    rw [eq_top_iff, ← TauCeti.span_one_tmul_eq_top (R := F) (A := B) (X := (id : V → V))
      (by rw [Set.range_id, Submodule.span_univ])]
    exact Submodule.span_le.2 (Set.range_subset_iff.2 h1)
  · rintro ⟨i, hi, h⟩
    exact σ.periodComparisonFilter_surjective_of_le
      (Filter.le_principal_iff.2 (hl.mem_of_mem hi)) h

end FiniteOverCoefficients

end Representation
