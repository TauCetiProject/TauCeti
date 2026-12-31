/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Period.PadicComplex
public import TauCeti.RingTheory.Perfectoid.PeriodRing.BMax.Basic
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Defs.Filter

import TauCeti.RepresentationTheory.PeriodRing.ScalarCharacter
import TauCeti.RingTheory.Perfectoid.PeriodRing.Period.Galois

/-!
# Admissibility for `B_max`

Let `R` be a `p`-adically complete ring in which `p` is not a unit, with an action of a group `G`.
Then `G` acts on the period ring `B_max` of `R`. Let `Γ` be a monoid, `j : Γ →* G` a homomorphism
and `ρ` a representation of `Γ` on a `ℤ_p`-module `T`. Then `γ ∈ Γ` acts on `B_max ⊗ T` by
`j(γ) ⊗ ρ(γ)`. For a filter `l` on `Γ`, the periods of `ρ` along `l` are the elements of
`B_max ⊗ T` fixed by `l`-almost all `γ`, and `ρ` is admissible along `l` when they span `B_max ⊗ T`
over `B_max`. The two cases of interest are the periods fixed by every `γ`, and, for a topology on
`G`, those fixed by all `γ` with `j γ` near `1` (the filter `(𝓝 1).comap j`), which form
`D_pcris(T)`. No topology on `Γ` is used.

No finiteness or continuity is assumed of `T`. In particular every representation on a module killed
by a power of `p` is admissible, since then `B_max ⊗ T = 0`: on such modules the condition says
nothing, and it is not a notion of torsion crystalline representation. On general modules
`PotentiallyMaxAdmissible` does not provide one open subgroup over which `ρ` becomes admissible.

If `G` multiplies a nonzero element `t` of the period line of `B⁺_max` by a character `χ` with
values in `ℤ_pˣ`, then `χ ^ c` is admissible for every integer `c`, with period `t ^ (-c)`. For `G`
the Galois group of a field `K` between `ℚ_p` and `PadicAlgCl p`, acting on `R = 𝓞_ℂ_[p]`, `χ` is
the cyclotomic character, and this is the case of the Tate twists `ℤ_p(c)`.

## Main definitions

* `TauCeti.Perfectoid.maxPeriodsAlong`: the periods of `ρ` along a filter.
* `TauCeti.Perfectoid.dPcris`: the periods fixed by all `γ` with `j γ` near `1`.
* `TauCeti.Perfectoid.MaxAdmissibleAlong`, `TauCeti.Perfectoid.MaxAdmissible`,
  `TauCeti.Perfectoid.PotentiallyMaxAdmissible`: admissibility along a filter, for all of `Γ`, and
  for the `γ` with `j γ` near `1`.

## Main results

* `TauCeti.Perfectoid.mem_maxPeriodsAlong_iff`, `TauCeti.Perfectoid.mem_dPcris_iff`: membership in
  the periods and in `D_pcris(T)`.
* `TauCeti.Perfectoid.maxAdmissibleAlong_iff_periodComparisonFilter_surjective`,
  `TauCeti.Perfectoid.maxAdmissible_iff_periodComparison_surjective`: admissibility is surjectivity
  of the comparison map.
* `TauCeti.Perfectoid.maxPeriodsAlong_top`, `TauCeti.Perfectoid.maxPeriodsAlong_antitone`,
  `TauCeti.Perfectoid.maxPeriodsAlong_comp`: the periods along `⊤`, under a change of filter and
  under a change of monoid.
* `TauCeti.Perfectoid.maxAdmissibleAlong_comp_iff`,
  `TauCeti.Perfectoid.MaxAdmissibleAlong.comp_of_tendsto`: admissibility of `ρ ∘ φ` for a
  homomorphism `φ : Γ' →* Γ`, for instance the inclusion of a subgroup.
* `TauCeti.Perfectoid.MaxAdmissibleAlong.of_span_range_eq_top`: admissibility passes along jointly
  spanning maps.
* `TauCeti.Perfectoid.MaxAdmissibleAlong.of_surjective`: admissibility passes to quotients.
* `TauCeti.Perfectoid.maxAdmissibleAlong_of_zpow`: a representation by the scalars `χ ^ c` is
  admissible.
* `TauCeti.PadicComplexInt.maxAdmissibleAlong_of_cyclotomicCharacter_zpow`,
  `TauCeti.PadicComplexInt.maxAdmissible_of_cyclotomicCharacter_zpow`: a representation by the
  scalars `χ ^ c`, for `χ` the cyclotomic character, is admissible.
* `TauCeti.PadicComplexInt.maxPeriodsAlong_ne_bot_of_cyclotomicCharacter_zpow`,
  `TauCeti.PadicComplexInt.dPcris_ne_bot_of_cyclotomicCharacter_zpow`: `D_pcris(ℤ_p(c)) ≠ 0`.

## Provenance

Adapted from `New.Period.fixedPeriods`, `New.Period.IsAdmissible`, `New.Period.IsAdmissible.mono`,
`New.Period.isAdmissible_comp_iff`, `New.Period.IsAdmissible.periodTensorMap_mem_span_fixedPeriods`,
`New.Period.exists_tate_twist_unit` and `New.Period.isAdmissible_of_cyclotomicGp_zpow` in
`src/Lib/PadicHodge/Crystalline/Basic.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), descending from `grh-lean`, https://github.com/lsernau/grh-lean.

## References

* J.-M. Fontaine, *Représentations p-adiques semi-stables*, Astérisque 223 (1994), 113–184.
* P. Colmez, *Théorie d'Iwasawa des représentations de de Rham d'un corps local*, Ann. of Math.
  148 (1998), §III.
-/

public section

open _root_.WittVector TensorProduct Filter
open scoped Topology TauCeti.Perfectoid.ACris

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] (R : Type*) [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R] {G : Type*} [Group G] [MulSemiringAction G R]
  {Γ : Type*} [Monoid Γ] (j : Γ →* G) {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

/-- The periods of `ρ` along the filter `l`: the elements of `B_max ⊗ T` fixed by `j(γ) ⊗ ρ(γ)` for
`l`-almost all `γ`. -/
noncomputable def maxPeriodsAlong (ρ : Representation ℤ_[p] Γ T) (l : Filter Γ) :
    Submodule ℤ_[p] (BMax p R ⊗[ℤ_[p]] T) :=
  letI := BMax.mulSemiringActionComp p R j
  haveI := BMax.smulCommClass_mulSemiringActionComp p R j
  ρ.periodInvariantsFilter (BMax p R) ℤ_[p] l

/-- The periods of `ρ` along `l` are the elements of `B_max ⊗ T` fixed by the diagonal action of
`l`-almost all `γ`. -/
@[simp]
theorem mem_maxPeriodsAlong_iff {ρ : Representation ℤ_[p] Γ T} {l : Filter Γ}
    {x : BMax p R ⊗[ℤ_[p]] T} :
    letI := BMax.mulSemiringActionComp p R j
    haveI := BMax.smulCommClass_mulSemiringActionComp p R j
    x ∈ maxPeriodsAlong R j ρ l ↔ ∀ᶠ γ in l, ρ.periodAction (BMax p R) γ x = x :=
  letI := BMax.mulSemiringActionComp p R j
  haveI := BMax.smulCommClass_mulSemiringActionComp p R j
  Representation.mem_periodInvariantsFilter_iff ρ l

/-- `D_pcris(T)`, for a topology on `G`: the elements of `B_max ⊗ T` fixed by `j(γ) ⊗ ρ(γ)` for all
`γ` with `j γ` near `1`. -/
noncomputable def dPcris [TopologicalSpace G] (ρ : Representation ℤ_[p] Γ T) :
    Submodule ℤ_[p] (BMax p R ⊗[ℤ_[p]] T) :=
  maxPeriodsAlong R j ρ ((𝓝 1).comap j)

/-- `D_pcris(T)` is the module of periods along the preimage under `j` of the neighbourhood filter
of `1` in `G`. -/
theorem dPcris_def [TopologicalSpace G] (ρ : Representation ℤ_[p] Γ T) :
    dPcris R j ρ = maxPeriodsAlong R j ρ ((𝓝 1).comap j) :=
  (rfl)

/-- The elements of `D_pcris(T)` are those of `B_max ⊗ T` fixed by the diagonal action of all `γ`
with `j γ` near `1`. -/
@[simp]
theorem mem_dPcris_iff [TopologicalSpace G] {ρ : Representation ℤ_[p] Γ T}
    {x : BMax p R ⊗[ℤ_[p]] T} :
    letI := BMax.mulSemiringActionComp p R j
    haveI := BMax.smulCommClass_mulSemiringActionComp p R j
    x ∈ dPcris R j ρ ↔
      ∀ᶠ γ in (𝓝 1).comap j, ρ.periodAction (BMax p R) γ x = x := by
  rw [dPcris_def, mem_maxPeriodsAlong_iff]

/-- `ρ` is `B_max`-admissible along `l` when its periods along `l` span `B_max ⊗ T` over
`B_max`. -/
def MaxAdmissibleAlong (ρ : Representation ℤ_[p] Γ T) (l : Filter Γ) : Prop :=
  Submodule.span (BMax p R)
    (maxPeriodsAlong R j ρ l : Set (BMax p R ⊗[ℤ_[p]] T)) = ⊤

/-- `ρ` is `B_max`-admissible when the elements of `B_max ⊗ T` fixed by `Γ` span it over `B_max`. -/
def MaxAdmissible (ρ : Representation ℤ_[p] Γ T) : Prop :=
  MaxAdmissibleAlong R j ρ ⊤

/-- `ρ` is potentially `B_max`-admissible, for a topology on `G`, when `D_pcris(T)` spans
`B_max ⊗ T` over `B_max`. -/
def PotentiallyMaxAdmissible [TopologicalSpace G] (ρ : Representation ℤ_[p] Γ T) : Prop :=
  MaxAdmissibleAlong R j ρ ((𝓝 1).comap j)

variable {ρ : Representation ℤ_[p] Γ T} {l l' : Filter Γ}

theorem maxAdmissibleAlong_iff_span_eq_top :
    MaxAdmissibleAlong R j ρ l ↔ Submodule.span (BMax p R)
      (maxPeriodsAlong R j ρ l : Set (BMax p R ⊗[ℤ_[p]] T)) = ⊤ :=
  Iff.rfl

theorem maxAdmissible_iff_maxAdmissibleAlong_top :
    MaxAdmissible R j ρ ↔ MaxAdmissibleAlong R j ρ ⊤ :=
  Iff.rfl

/-- `ρ` is potentially admissible if and only if it is admissible along the preimage under `j` of
the neighbourhood filter of `1` in `G`. -/
theorem potentiallyMaxAdmissible_iff_maxAdmissibleAlong [TopologicalSpace G] :
    PotentiallyMaxAdmissible R j ρ ↔ MaxAdmissibleAlong R j ρ ((𝓝 1).comap j) :=
  Iff.rfl

theorem potentiallyMaxAdmissible_iff_span_dPcris_eq_top [TopologicalSpace G] :
    PotentiallyMaxAdmissible R j ρ ↔ Submodule.span (BMax p R)
      (dPcris R j ρ : Set (BMax p R ⊗[ℤ_[p]] T)) = ⊤ :=
  Iff.rfl

/-- `ρ` is admissible along `l` if and only if its comparison map for `B_max` along `l` is
surjective. -/
theorem maxAdmissibleAlong_iff_periodComparisonFilter_surjective :
    letI := BMax.mulSemiringActionComp p R j
    haveI := BMax.smulCommClass_mulSemiringActionComp p R j
    MaxAdmissibleAlong R j ρ l ↔
      Function.Surjective (ρ.periodComparisonFilter (BMax p R) ℤ_[p] l) :=
  letI := BMax.mulSemiringActionComp p R j
  haveI := BMax.smulCommClass_mulSemiringActionComp p R j
  (ρ.periodComparisonFilter_surjective_iff_span_eq_top l).symm

/-- `ρ` is admissible if and only if its comparison map for `B_max` is surjective. -/
theorem maxAdmissible_iff_periodComparison_surjective :
    letI := BMax.mulSemiringActionComp p R j
    haveI := BMax.smulCommClass_mulSemiringActionComp p R j
    MaxAdmissible R j ρ ↔
      Function.Surjective (ρ.periodComparison (BMax p R) ℤ_[p]) :=
  letI := BMax.mulSemiringActionComp p R j
  haveI := BMax.smulCommClass_mulSemiringActionComp p R j
  (maxAdmissibleAlong_iff_periodComparisonFilter_surjective R j).trans
    ρ.periodComparisonFilter_surjective_top_iff

/-- The periods along `⊤` are the elements of `B_max ⊗ T` fixed by every `γ`. -/
@[simp]
theorem maxPeriodsAlong_top :
    letI := BMax.mulSemiringActionComp p R j
    haveI := BMax.smulCommClass_mulSemiringActionComp p R j
    maxPeriodsAlong R j ρ ⊤ = ρ.periodInvariants (BMax p R) ℤ_[p] :=
  letI := BMax.mulSemiringActionComp p R j
  haveI := BMax.smulCommClass_mulSemiringActionComp p R j
  ρ.periodInvariantsFilter_top

/-- The periods along a finer filter contain the periods along a coarser one. -/
theorem maxPeriodsAlong_antitone : Antitone (maxPeriodsAlong R j ρ) :=
  letI := BMax.mulSemiringActionComp p R j
  haveI := BMax.smulCommClass_mulSemiringActionComp p R j
  ρ.periodInvariantsFilter_antitone

/-- For a homomorphism `φ : Γ' →* Γ`, the periods of `ρ ∘ φ` along `l'` are the periods of `ρ`
along the image filter `l'.map φ`. -/
theorem maxPeriodsAlong_comp {Γ' : Type*} [Monoid Γ'] (φ : Γ' →* Γ) (l' : Filter Γ') :
    maxPeriodsAlong R (j.comp φ) (ρ.comp φ) l' = maxPeriodsAlong R j ρ (l'.map φ) :=
  letI := BMax.mulSemiringActionComp p R j
  haveI := BMax.smulCommClass_mulSemiringActionComp p R j
  letI := BMax.mulSemiringActionComp p R (j.comp φ)
  haveI := BMax.smulCommClass_mulSemiringActionComp p R (j.comp φ)
  ρ.periodInvariantsFilter_comp φ (fun γ b ↦ by
    rw [BMax.mulSemiringActionComp_smul_def, BMax.mulSemiringActionComp_smul_def,
      MonoidHom.comp_apply]) l'

variable {R} {j}

/-- A representation admissible along `l` is admissible along every finer filter. -/
theorem MaxAdmissibleAlong.mono (h : MaxAdmissibleAlong R j ρ l) (hl : l' ≤ l) :
    MaxAdmissibleAlong R j ρ l' := by
  rw [maxAdmissibleAlong_iff_periodComparisonFilter_surjective] at h ⊢
  let := BMax.mulSemiringActionComp p R j
  have := BMax.smulCommClass_mulSemiringActionComp p R j
  exact ρ.periodComparisonFilter_surjective_of_le hl h

/-- If the images of the `f i` from `B_max`-admissible representations along `l` span the target
and the maps are equivariant at `l`-almost every `γ`, the target is admissible along `l`. -/
theorem MaxAdmissibleAlong.of_span_range_eq_top {ι : Type*} {U : ι → Type*}
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℤ_[p] (U i)] {σ : ∀ i, Representation ℤ_[p] Γ (U i)}
    (f : ∀ i, U i →ₗ[ℤ_[p]] T) (h : ∀ i, MaxAdmissibleAlong R j (σ i) l)
    (hf : ∀ i, ∀ᶠ γ in l, ∀ x, f i (σ i γ x) = ρ γ (f i x))
    (hspan : Submodule.span ℤ_[p] (⋃ i, Set.range (f i)) = ⊤) :
    MaxAdmissibleAlong R j ρ l := by
  rw [maxAdmissibleAlong_iff_periodComparisonFilter_surjective]
  let := BMax.mulSemiringActionComp p R j
  have := BMax.smulCommClass_mulSemiringActionComp p R j
  exact Representation.periodComparisonFilter_surjective_of_span_eq_top f hf hspan fun i ↦
    (maxAdmissibleAlong_iff_periodComparisonFilter_surjective R j).1 (h i)

/-- Admissibility along `l` passes to quotients: it is carried along a surjective linear map that is
equivariant for `l`-almost all `γ`. -/
theorem MaxAdmissibleAlong.of_surjective {T' : Type*} [AddCommGroup T'] [Module ℤ_[p] T']
    {ρ' : Representation ℤ_[p] Γ T'} (h : MaxAdmissibleAlong R j ρ l) (f : T →ₗ[ℤ_[p]] T')
    (hf : ∀ᶠ γ in l, ∀ x, f (ρ γ x) = ρ' γ (f x)) (hsurj : Function.Surjective f) :
    MaxAdmissibleAlong R j ρ' l := by
  rw [maxAdmissibleAlong_iff_periodComparisonFilter_surjective] at h ⊢
  let := BMax.mulSemiringActionComp p R j
  have := BMax.smulCommClass_mulSemiringActionComp p R j
  exact Representation.periodComparisonFilter_surjective_of_surjective f hf hsurj h

/-- An admissible representation is potentially admissible. -/
theorem MaxAdmissible.potentiallyMaxAdmissible [TopologicalSpace G]
    (h : MaxAdmissible R j ρ) : PotentiallyMaxAdmissible R j ρ :=
  MaxAdmissibleAlong.mono h le_top

/-- For a homomorphism `φ : Γ' →* Γ`, the representation `ρ ∘ φ` is admissible along `l'` if and
only if `ρ` is admissible along the image filter `l'.map φ`. -/
theorem maxAdmissibleAlong_comp_iff {Γ' : Type*} [Monoid Γ'] {l' : Filter Γ'} (φ : Γ' →* Γ) :
    MaxAdmissibleAlong R (j.comp φ) (ρ.comp φ) l' ↔
      MaxAdmissibleAlong R j ρ (l'.map φ) := by
  rw [maxAdmissibleAlong_iff_span_eq_top, maxAdmissibleAlong_iff_span_eq_top, maxPeriodsAlong_comp]

/-- If `ρ` is admissible along `l` and `φ : Γ' →* Γ` tends to `l` along `l'`, then `ρ ∘ φ` is
admissible along `l'`. -/
theorem MaxAdmissibleAlong.comp_of_tendsto {Γ' : Type*} [Monoid Γ'] {l' : Filter Γ'}
    (φ : Γ' →* Γ) (h : MaxAdmissibleAlong R j ρ l) (hφ : Tendsto φ l' l) :
    MaxAdmissibleAlong R (j.comp φ) (ρ.comp φ) l' :=
  (maxAdmissibleAlong_comp_iff φ).mpr (h.mono hφ)

section PeriodCharacter

variable {t : BMaxPlus p R} (ht : t ∈ BMaxPlus.periodLine p R) (h0 : t ≠ 0)
  {χ : G → ℤ_[p]ˣ} (hχ : ∀ g, g • t = (χ g : ℤ_[p]) • t)

include hχ

/-- Let `G` multiply the nonzero period `t` by `χ`. If `γ` multiplies `x ∈ T` by `χ (j γ) ^ c`, for
`l`-almost all `γ`, then `t ^ (-c) ⊗ x` is a period along `l`. -/
theorem periodUnit_zpow_neg_tmul_mem_maxPeriodsAlong {c : ℤ} {x : T}
    (hρ : ∀ᶠ γ in l, ρ γ x = ((χ (j γ) ^ c : ℤ_[p]ˣ) : ℤ_[p]) • x) :
    ((BMax.periodUnit ht h0 ^ (-c) : (BMax p R)ˣ) : BMax p R)
      ⊗ₜ[ℤ_[p]] x ∈ maxPeriodsAlong R j ρ l :=
  letI := BMax.mulSemiringActionComp p R j
  haveI := BMax.smulCommClass_mulSemiringActionComp p R j
  Representation.tmul_mem_periodInvariantsFilter hρ
    (.of_forall fun γ ↦ by
      rw [BMax.mulSemiringActionComp_smul_def]
      exact BMax.zpow_smul_smul_periodUnit_zpow_neg ht h0 (hχ (j γ)) c)

include ht h0

/-- **Powers of the period character are admissible.** If `G` multiplies a nonzero element `t` of
the period line by `χ`, then a representation in which `γ` acts by the scalar `χ (j γ) ^ c`, for
`l`-almost all `γ`, is `B_max`-admissible along `l`. -/
theorem maxAdmissibleAlong_of_zpow {c : ℤ}
    (hρ : ∀ᶠ γ in l, ∀ x, ρ γ x = ((χ (j γ) ^ c : ℤ_[p]ˣ) : ℤ_[p]) • x) :
    MaxAdmissibleAlong R j ρ l := by
  rw [maxAdmissibleAlong_iff_periodComparisonFilter_surjective]
  let := BMax.mulSemiringActionComp p R j
  have := BMax.smulCommClass_mulSemiringActionComp p R j
  exact Representation.periodComparisonFilter_surjective_of_smul_smul_eq _ _
    (BMax.periodUnit ht h0 ^ (-c)).isUnit hρ
    (.of_forall fun γ ↦ by
      rw [BMax.mulSemiringActionComp_smul_def]
      exact BMax.zpow_smul_smul_periodUnit_zpow_neg ht h0 (hχ (j γ)) c)

end PeriodCharacter

end TauCeti.Perfectoid

namespace TauCeti.PadicComplexInt

open TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
  {Γ : Type*} [Monoid Γ] (j : Γ →* (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))
  {T : Type*} [AddCommGroup T] [Module ℤ_[p] T] {ρ : Representation ℤ_[p] Γ T}

/-- The period line of `B⁺_max` over `𝓞_ℂ_[p]` has a nonzero element, and the Galois group
multiplies it by the cyclotomic character. -/
private theorem exists_mem_periodLine_smul_eq (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)] :
    ∃ t ∈ BMaxPlus.periodLine p 𝓞_ℂ_[p], t ≠ 0 ∧
      ∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p,
        σ • t = (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv : ℤ_[p]) • t := by
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := 𝓞_ℂ_[p]) (p := p)
  have ht := toBMaxPlus_mem_periodLine
    (BCrisPlus.algebraMap_tateLogarithm_mem_periodLine p
      (PreTilt.tateModuleEquiv 𝓞_ℂ_[p] p hε.toTateSubgroup))
  refine ⟨_, ht, toBMaxPlus_tateLogarithm_ne_zero p hε isPrincipal_ker_fontaineTheta,
    fun σ ↦ ?_⟩
  rw [smul_eq_of_mem_bMaxPlusPeriodLine σ ht, ← PadicInt.algebraMap_apply,
    algebraMap_smul]

/-- **Tate twists are admissible.** For a monoid `Γ` over `Gal(PadicAlgCl p / K)`, a representation
of `Γ` in which `γ` acts by the scalar `χ(j γ) ^ c` for `l`-almost all `γ`, with `χ` the cyclotomic
character and `c : ℤ`, is `B_max`-admissible along `l`. -/
theorem maxAdmissibleAlong_of_cyclotomicCharacter_zpow {l : Filter Γ} {c : ℤ}
    (hρ : ∀ᶠ γ in l, ∀ x, ρ γ x =
      ((cyclotomicCharacter (PadicAlgCl p) p (j γ).toRingEquiv ^ c : ℤ_[p]ˣ) : ℤ_[p]) • x) :
    MaxAdmissibleAlong 𝓞_ℂ_[p] j ρ l := by
  obtain ⟨t, ht, h0, hχ⟩ := exists_mem_periodLine_smul_eq (p := p) K
  exact maxAdmissibleAlong_of_zpow (j := j)
    (χ := fun σ ↦ cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv) ht h0 hχ hρ

/-- For a monoid `Γ` over `Gal(PadicAlgCl p / K)`, a representation of `Γ` by the scalars `χ ^ c`,
with `χ` the cyclotomic character and `c : ℤ`, is `B_max`-admissible. -/
theorem maxAdmissible_of_cyclotomicCharacter_zpow {c : ℤ}
    (hρ : ∀ γ x, ρ γ x =
      ((cyclotomicCharacter (PadicAlgCl p) p (j γ).toRingEquiv ^ c : ℤ_[p]ˣ) : ℤ_[p]) • x) :
    MaxAdmissible 𝓞_ℂ_[p] j ρ :=
  maxAdmissibleAlong_of_cyclotomicCharacter_zpow j (.of_forall hρ)

/-- For a representation of a monoid `Γ` over `Gal(PadicAlgCl p / K)` on `ℤ_p` in which `γ` acts by
`χ(j γ) ^ c` for `l`-almost all `γ`, with `χ` the cyclotomic character, the module of periods along
`l` is not zero. For a nonzero period `t` it contains `t ^ (-c) ⊗ 1`, by
`periodUnit_zpow_neg_tmul_mem_maxPeriodsAlong`. -/
theorem maxPeriodsAlong_ne_bot_of_cyclotomicCharacter_zpow {l : Filter Γ}
    {ρ : Representation ℤ_[p] Γ ℤ_[p]} {c : ℤ}
    (hρ : ∀ᶠ γ in l, ρ γ 1 =
      ((cyclotomicCharacter (PadicAlgCl p) p (j γ).toRingEquiv ^ c : ℤ_[p]ˣ) : ℤ_[p]) • 1) :
    maxPeriodsAlong 𝓞_ℂ_[p] j ρ l ≠ ⊥ := by
  have := BMax.nontrivial p (R := 𝓞_ℂ_[p]) isPrincipal_ker_fontaineTheta
  obtain ⟨t, ht, h0, hχ⟩ := exists_mem_periodLine_smul_eq (p := p) K
  have hmem := periodUnit_zpow_neg_tmul_mem_maxPeriodsAlong (j := j)
    (χ := fun σ ↦ cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv) ht h0 hχ hρ
  exact (Submodule.ne_bot_iff _).mpr ⟨_, hmem, (map_ne_zero_iff _
    (TensorProduct.rid ℤ_[p] (BMax p 𝓞_ℂ_[p])).injective).mp (by simp)⟩

/-- For a representation of a monoid `Γ` over `Gal(PadicAlgCl p / K)` on `ℤ_p` in which `γ` acts by
`χ(j γ) ^ c` for all `γ` with `j γ` near `1` in the Krull topology, with `χ` the cyclotomic
character, the module `D_pcris(ℤ_p(c))` is not zero. For explicit elements see
`periodUnit_zpow_neg_tmul_mem_maxPeriodsAlong`. -/
theorem dPcris_ne_bot_of_cyclotomicCharacter_zpow
    {ρ : Representation ℤ_[p] Γ ℤ_[p]} {c : ℤ}
    (hρ : ∀ᶠ γ in (𝓝 1).comap j, ρ γ 1 =
      ((cyclotomicCharacter (PadicAlgCl p) p (j γ).toRingEquiv ^ c : ℤ_[p]ˣ) : ℤ_[p]) • 1) :
    dPcris 𝓞_ℂ_[p] j ρ ≠ ⊥ :=
  maxPeriodsAlong_ne_bot_of_cyclotomicCharacter_zpow j hρ

end TauCeti.PadicComplexInt
