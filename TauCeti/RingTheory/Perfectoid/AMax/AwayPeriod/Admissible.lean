/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.AwayPeriod.Action
public import TauCeti.RingTheory.Perfectoid.AMax.Galois
public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic
public import Mathlib.Topology.Defs.Filter

import TauCeti.RepresentationTheory.PeriodRing.ScalarCharacter

/-!
# Admissibility for `B_max`

Let a monoid `G` act on `B_max` (`TauCeti.Perfectoid.BMaxAwayPeriod.mapMonoidHom`), let
`j : Γ →* G` be a homomorphism of monoids and let `ρ` be a representation of `Γ` on a `ℤ_p`-module
`T`. Then `γ ∈ Γ` acts on `B_max ⊗ T` by `j(γ) ⊗ ρ(γ)`. For a filter `l` on `Γ`, the periods of `ρ`
along `l` are the elements of `B_max ⊗ T` fixed by `l`-almost all `γ`, and `ρ` is admissible along
`l` when they span `B_max ⊗ T` over `B_max`. The two cases of interest are the periods fixed by
every `γ`, and those fixed by all `γ` near `1`, which form `D_pcris(T)`.

No finiteness or continuity is assumed of `T`. In particular every representation on a module killed
by a power of `p` is admissible, since then `B_max ⊗ T = 0`: on such modules the condition says
nothing, and it is not a notion of torsion crystalline representation. On general modules
`PotentiallyMaxAdmissible` does not provide one open subgroup over which `ρ` becomes admissible.

If `G` multiplies the period `t = log[ε]` by a character `χ` with values in `ℤ_pˣ`, then `χ ^ c` is
admissible for every integer `c`, with period `t ^ (-c)`. For `G` the Galois group of a field `K`
between `ℚ_p` and `PadicAlgCl p`, `χ` is the cyclotomic character, and this is the case of the Tate
twists `ℤ_p(c)`.

## Main definitions

* `TauCeti.Perfectoid.maxPeriodsAlong`: the periods of `ρ` along a filter.
* `TauCeti.Perfectoid.dPcris`: the periods fixed near `1`.
* `TauCeti.Perfectoid.MaxAdmissibleAlong`, `TauCeti.Perfectoid.MaxAdmissible`,
  `TauCeti.Perfectoid.PotentiallyMaxAdmissible`: admissibility along a filter, for all of `Γ`, and
  near `1`.

## Main results

* `TauCeti.Perfectoid.maxAdmissibleAlong_iff_periodComparisonFilter_surjective`: admissibility along
  a filter is surjectivity of the comparison map.
* `TauCeti.Perfectoid.maxAdmissibleAlong_comp_iff`,
  `TauCeti.Perfectoid.MaxAdmissibleAlong.of_tendsto`: admissibility of `ρ ∘ φ` for a homomorphism
  `φ : Γ' →* Γ`, for instance the inclusion of a subgroup.
* `TauCeti.Perfectoid.maxAdmissibleAlong_of_zpow`: a representation by the scalars `χ ^ c` is
  admissible.
* `TauCeti.PadicComplexInt.maxAdmissible_of_cyclotomicCharacter_zpow`: a representation by the
  scalars `χ ^ c`, for `χ` the cyclotomic character, is `MaxAdmissible`.
* `TauCeti.PadicComplexInt.dPcris_ne_bot_of_cyclotomicCharacter_zpow`: `D_pcris(ℤ_p(c)) ≠ 0`.

## Provenance

Adapted from `New.Period.fixedPeriods`, `New.Period.IsAdmissible`, `New.Period.IsAdmissible.mono`,
`New.Period.isAdmissible_comp_iff`, `New.Period.exists_tate_twist_unit` and
`New.Period.isAdmissible_of_cyclotomicGp_zpow` in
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
open scoped Topology

namespace TauCeti.Perfectoid

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  [Algebra ℤ_[p] (WittVector p S)] {ε : S} {G : Type*} [Monoid G] [MulSemiringAction G S]
  (hG : ∀ g : G, g • xi p ε ∈ Ideal.span {(p : WittVector p S), xi p ε})
  (ht : ∀ g : G, IsUnit (algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε)
    (BMaxPlus.mapMonoidHom hG g (toBMaxPlus p ε (bCrisPlusPeriod p ε)))))
  {Γ : Type*} [Monoid Γ] (j : Γ →* G) {T : Type*} [AddCommGroup T] [Module ℤ_[p] T]

namespace BMaxAwayPeriod

/-- The action of `Γ` on `B_max` through a homomorphism `j : Γ →* G` to a monoid acting on
`B_max`. -/
@[instance_reducible]
noncomputable def mulSemiringActionComp : MulSemiringAction Γ (BMaxAwayPeriod p ε) :=
  MulSemiringAction.compHom (BMaxAwayPeriod p ε) ((mapMonoidHom hG ht).comp j)

/-- `γ` acts on `B_max` as `j γ`. -/
theorem smulComp_def (γ : Γ) (x : BMaxAwayPeriod p ε) :
    letI := mulSemiringActionComp hG ht j
    γ • x = mapMonoidHom hG ht (j γ) x :=
  (rfl)

/-- The action on `B_max` through `j` is `ℤ_p`-linear. -/
theorem smulCommClassComp :
    letI := mulSemiringActionComp hG ht j
    SMulCommClass Γ ℤ_[p] (BMaxAwayPeriod p ε) :=
  letI := mulSemiringActionComp hG ht j
  ⟨fun γ c x ↦ by
    have h (y : BMaxAwayPeriod p ε) : c • y = algebraMap _ _ c * y := Algebra.smul_def c y
    rw [smulComp_def, smulComp_def, h, h, map_mul, mapMonoidHom_algebraMap_padicInt]⟩

variable (p ε) in
/-- The period `t = log[ε]` as a unit of `B_max`. -/
noncomputable def periodUnit : (BMaxAwayPeriod p ε)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := BMaxAwayPeriod p ε)
    (toBMaxPlus p ε (bCrisPlusPeriod p ε))).unit

@[simp]
theorem coe_periodUnit : (periodUnit p ε : BMaxAwayPeriod p ε) =
    algebraMap (BMaxPlus p ε) (BMaxAwayPeriod p ε) (toBMaxPlus p ε (bCrisPlusPeriod p ε)) :=
  IsUnit.unit_spec _

/-- If `g` multiplies `t` by `a ∈ ℤ_pˣ`, then it multiplies `t ^ c` by `a ^ c` for `c : ℤ`. -/
theorem mapMonoidHom_periodUnit_zpow {g : G} {a : ℤ_[p]ˣ}
    (ha : BMaxPlus.mapMonoidHom hG g (toBMaxPlus p ε (bCrisPlusPeriod p ε)) =
      algebraMap ℤ_[p] (BMaxPlus p ε) a * toBMaxPlus p ε (bCrisPlusPeriod p ε)) (c : ℤ) :
    mapMonoidHom hG ht g ((periodUnit p ε ^ c : (BMaxAwayPeriod p ε)ˣ) : BMaxAwayPeriod p ε) =
      algebraMap ℤ_[p] (BMaxAwayPeriod p ε) ((a ^ c : ℤ_[p]ˣ) : ℤ_[p]) *
        ((periodUnit p ε ^ c : (BMaxAwayPeriod p ε)ˣ) : BMaxAwayPeriod p ε) := by
  have h : Units.map (mapMonoidHom hG ht g).toMonoidHom (periodUnit p ε) =
      Units.map (algebraMap ℤ_[p] (BMaxAwayPeriod p ε)).toMonoidHom a * periodUnit p ε := by
    ext
    simp [ha, IsScalarTower.algebraMap_apply ℤ_[p] (BMaxPlus p ε) (BMaxAwayPeriod p ε)]
  have hc := congrArg (fun u : (BMaxAwayPeriod p ε)ˣ ↦ ((u ^ c : (BMaxAwayPeriod p ε)ˣ) :
    BMaxAwayPeriod p ε)) h
  simpa only [mul_zpow, ← map_zpow, Units.val_mul, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass] using hc

end BMaxAwayPeriod

open BMaxAwayPeriod

/-- The periods of `ρ` along the filter `l`: the elements of `B_max ⊗ T` fixed by `j(γ) ⊗ ρ(γ)` for
`l`-almost all `γ`. -/
noncomputable def maxPeriodsAlong (ρ : Representation ℤ_[p] Γ T) (l : Filter Γ) :
    Submodule ℤ_[p] (BMaxAwayPeriod p ε ⊗[ℤ_[p]] T) :=
  letI := mulSemiringActionComp hG ht j
  haveI := smulCommClassComp hG ht j
  ρ.periodInvariantsFilter (BMaxAwayPeriod p ε) ℤ_[p] l

/-- The periods of `ρ` along `l` are the elements of `B_max ⊗ T` fixed by the diagonal action of
`l`-almost all `γ`. -/
theorem mem_maxPeriodsAlong_iff {ρ : Representation ℤ_[p] Γ T} {l : Filter Γ}
    {x : BMaxAwayPeriod p ε ⊗[ℤ_[p]] T} :
    letI := mulSemiringActionComp hG ht j
    haveI := smulCommClassComp hG ht j
    x ∈ maxPeriodsAlong hG ht j ρ l ↔ ∀ᶠ γ in l, ρ.periodAction (BMaxAwayPeriod p ε) γ x = x :=
  letI := mulSemiringActionComp hG ht j
  haveI := smulCommClassComp hG ht j
  Representation.mem_periodInvariantsFilter_iff ρ l

/-- `D_pcris(T)`: the elements of `B_max ⊗ T` fixed by `j(γ) ⊗ ρ(γ)` for all `γ` near `1`. -/
noncomputable def dPcris [TopologicalSpace Γ] (ρ : Representation ℤ_[p] Γ T) :
    Submodule ℤ_[p] (BMaxAwayPeriod p ε ⊗[ℤ_[p]] T) :=
  maxPeriodsAlong hG ht j ρ (𝓝 1)

/-- `D_pcris(T)` is the module of periods along the neighbourhood filter of `1`. -/
theorem dPcris_def [TopologicalSpace Γ] (ρ : Representation ℤ_[p] Γ T) :
    dPcris hG ht j ρ = maxPeriodsAlong hG ht j ρ (𝓝 1) :=
  (rfl)

/-- `ρ` is `B_max`-admissible along `l` when its periods along `l` span `B_max ⊗ T` over
`B_max`. -/
def MaxAdmissibleAlong (ρ : Representation ℤ_[p] Γ T) (l : Filter Γ) : Prop :=
  Submodule.span (BMaxAwayPeriod p ε)
    (maxPeriodsAlong hG ht j ρ l : Set (BMaxAwayPeriod p ε ⊗[ℤ_[p]] T)) = ⊤

/-- `ρ` is `B_max`-admissible when the elements of `B_max ⊗ T` fixed by `Γ` span it over `B_max`. -/
def MaxAdmissible (ρ : Representation ℤ_[p] Γ T) : Prop :=
  MaxAdmissibleAlong hG ht j ρ ⊤

/-- `ρ` is potentially `B_max`-admissible when `D_pcris(T)` spans `B_max ⊗ T` over `B_max`. -/
def PotentiallyMaxAdmissible [TopologicalSpace Γ] (ρ : Representation ℤ_[p] Γ T) : Prop :=
  MaxAdmissibleAlong hG ht j ρ (𝓝 1)

variable {ρ : Representation ℤ_[p] Γ T} {l l' : Filter Γ}

theorem maxAdmissibleAlong_iff_span_eq_top :
    MaxAdmissibleAlong hG ht j ρ l ↔ Submodule.span (BMaxAwayPeriod p ε)
      (maxPeriodsAlong hG ht j ρ l : Set (BMaxAwayPeriod p ε ⊗[ℤ_[p]] T)) = ⊤ :=
  Iff.rfl

theorem maxAdmissible_iff_maxAdmissibleAlong_top :
    MaxAdmissible hG ht j ρ ↔ MaxAdmissibleAlong hG ht j ρ ⊤ :=
  Iff.rfl

theorem potentiallyMaxAdmissible_iff_span_dPcris_eq_top [TopologicalSpace Γ] :
    PotentiallyMaxAdmissible hG ht j ρ ↔ Submodule.span (BMaxAwayPeriod p ε)
      (dPcris hG ht j ρ : Set (BMaxAwayPeriod p ε ⊗[ℤ_[p]] T)) = ⊤ :=
  Iff.rfl

/-- `ρ` is admissible along `l` if and only if its comparison map for `B_max` along `l` is
surjective. -/
theorem maxAdmissibleAlong_iff_periodComparisonFilter_surjective :
    letI := mulSemiringActionComp hG ht j
    haveI := smulCommClassComp hG ht j
    MaxAdmissibleAlong hG ht j ρ l ↔
      Function.Surjective (ρ.periodComparisonFilter (BMaxAwayPeriod p ε) ℤ_[p] l) :=
  letI := mulSemiringActionComp hG ht j
  haveI := smulCommClassComp hG ht j
  (ρ.periodComparisonFilter_surjective_iff_span_eq_top l).symm

variable {hG ht j}

/-- A representation admissible along `l` is admissible along every finer filter. -/
theorem MaxAdmissibleAlong.mono (h : MaxAdmissibleAlong hG ht j ρ l) (hl : l' ≤ l) :
    MaxAdmissibleAlong hG ht j ρ l' := by
  rw [maxAdmissibleAlong_iff_periodComparisonFilter_surjective] at h ⊢
  let := mulSemiringActionComp hG ht j
  have := smulCommClassComp hG ht j
  exact ρ.periodComparisonFilter_surjective_of_le hl h

/-- An admissible representation is potentially admissible. -/
theorem MaxAdmissible.potentiallyMaxAdmissible [TopologicalSpace Γ]
    (h : MaxAdmissible hG ht j ρ) : PotentiallyMaxAdmissible hG ht j ρ :=
  MaxAdmissibleAlong.mono h le_top

/-- For a homomorphism `φ : Γ' →* Γ`, the representation `ρ ∘ φ` is admissible along `l'` if and
only if `ρ` is admissible along the image filter `l'.map φ`. -/
theorem maxAdmissibleAlong_comp_iff {Γ' : Type*} [Monoid Γ'] {l' : Filter Γ'} (φ : Γ' →* Γ) :
    MaxAdmissibleAlong hG ht (j.comp φ) (ρ.comp φ) l' ↔
      MaxAdmissibleAlong hG ht j ρ (l'.map φ) := by
  rw [maxAdmissibleAlong_iff_periodComparisonFilter_surjective,
    maxAdmissibleAlong_iff_periodComparisonFilter_surjective]
  let := mulSemiringActionComp hG ht j
  have := smulCommClassComp hG ht j
  let := mulSemiringActionComp hG ht (j.comp φ)
  have := smulCommClassComp hG ht (j.comp φ)
  exact ρ.periodComparisonFilter_surjective_comp_iff φ (fun _ _ ↦ rfl) l'

/-- If `ρ` is admissible along `l` and `φ : Γ' →* Γ` tends to `l` along `l'`, then `ρ ∘ φ` is
admissible along `l'`. -/
theorem MaxAdmissibleAlong.of_tendsto {Γ' : Type*} [Monoid Γ'] {l' : Filter Γ'} (φ : Γ' →* Γ)
    (h : MaxAdmissibleAlong hG ht j ρ l) (hφ : Tendsto φ l' l) :
    MaxAdmissibleAlong hG ht (j.comp φ) (ρ.comp φ) l' :=
  (maxAdmissibleAlong_comp_iff φ).mpr (h.mono hφ)

section PeriodCharacter

variable {χ : G → ℤ_[p]ˣ}
  (hχ : ∀ g, BMaxPlus.mapMonoidHom hG g (toBMaxPlus p ε (bCrisPlusPeriod p ε)) =
    algebraMap ℤ_[p] (BMaxPlus p ε) (χ g) * toBMaxPlus p ε (bCrisPlusPeriod p ε))

include hχ

/-- If `G` multiplies `t` by `χ`, then `j γ` multiplies `t ^ (-c)` by the inverse of
`χ (j γ) ^ c`. -/
theorem zpow_smul_mapMonoidHom_periodUnit_zpow_neg (c : ℤ) (g : G) :
    ((χ g ^ c : ℤ_[p]ˣ) : ℤ_[p]) • mapMonoidHom hG ht g
        ((periodUnit p ε ^ (-c) : (BMaxAwayPeriod p ε)ˣ) : BMaxAwayPeriod p ε) =
      ((periodUnit p ε ^ (-c) : (BMaxAwayPeriod p ε)ˣ) : BMaxAwayPeriod p ε) := by
  have h (a : ℤ_[p]) (y : BMaxAwayPeriod p ε) : a • y = algebraMap _ _ a * y :=
    Algebra.smul_def a y
  rw [mapMonoidHom_periodUnit_zpow hG ht (hχ g), h, ← mul_assoc, ← map_mul, ← Units.val_mul,
    ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, map_one, one_mul]

/-- If `γ` multiplies `x ∈ T` by `χ (j γ) ^ c`, for `l`-almost all `γ`, then `t ^ (-c) ⊗ x` is a
period along `l`. -/
theorem periodUnit_zpow_neg_tmul_mem_maxPeriodsAlong {c : ℤ} {x : T}
    (hρ : ∀ᶠ γ in l, ρ γ x = ((χ (j γ) ^ c : ℤ_[p]ˣ) : ℤ_[p]) • x) :
    ((periodUnit p ε ^ (-c) : (BMaxAwayPeriod p ε)ˣ) : BMaxAwayPeriod p ε) ⊗ₜ[ℤ_[p]] x ∈
      maxPeriodsAlong hG ht j ρ l :=
  letI := mulSemiringActionComp hG ht j
  haveI := smulCommClassComp hG ht j
  Representation.tmul_mem_periodInvariantsFilter hρ
    (.of_forall fun γ ↦ zpow_smul_mapMonoidHom_periodUnit_zpow_neg hχ c (j γ))

/-- **Powers of the period character are admissible.** If `G` multiplies `t` by `χ`, then a
representation in which `γ` acts by the scalar `χ (j γ) ^ c`, for `l`-almost all `γ`, is
`B_max`-admissible along `l`. -/
theorem maxAdmissibleAlong_of_zpow {c : ℤ}
    (hρ : ∀ᶠ γ in l, ∀ x, ρ γ x = ((χ (j γ) ^ c : ℤ_[p]ˣ) : ℤ_[p]) • x) :
    MaxAdmissibleAlong hG ht j ρ l := by
  rw [maxAdmissibleAlong_iff_periodComparisonFilter_surjective]
  let := mulSemiringActionComp hG ht j
  have := smulCommClassComp hG ht j
  exact Representation.periodComparisonFilter_surjective_of_smul_smul_eq _ _
    (periodUnit p ε ^ (-c)).isUnit hρ
    (.of_forall fun γ ↦ zpow_smul_mapMonoidHom_periodUnit_zpow_neg hχ c (j γ))

end PeriodCharacter

end TauCeti.Perfectoid

namespace TauCeti.PadicComplexInt

open TauCeti.Perfectoid BMaxAwayPeriod

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra ℚ_[p] K]
  [Algebra K (PadicAlgCl p)] [IsScalarTower ℚ_[p] K (PadicAlgCl p)]
  [Algebra ℤ_[p] (WittVector p (PreTilt 𝓞_ℂ_[p] p))] {ε : PreTilt 𝓞_ℂ_[p] p}
  (hε : ε.IsPrimitiveRootSystem) {Γ : Type*} [Monoid Γ] (j : Γ →* (PadicAlgCl p ≃ₐ[K] PadicAlgCl p))
  {T : Type*} [AddCommGroup T] [Module ℤ_[p] T] {ρ : Representation ℤ_[p] Γ T}

include hε in
/-- `B_max` is not the zero ring. -/
theorem nontrivial_bMaxAwayPeriod : Nontrivial (BMaxAwayPeriod p ε) := by
  have hker := ker_fontaineTheta_eq_span_xi hε
  have h1 : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm ε) ≠ 1 :=
    (hε.isPrimitiveRoot_untilt_iterate_frobeniusEquiv_symm 1).ne_one (by simpa using
      (Fact.out : p.Prime).one_lt)
  have hθ : fontaineTheta 𝓞_ℂ_[p] p (xi p ε) = 0 := by
    rw [← RingHom.mem_ker, hker]
    exact Ideal.mem_span_singleton_self _
  have := nontrivial_of_ne _ _ (toBMaxPlus_cyclotomicLogarithm_ne_zero p ε
    (ε.isSMulRegular_xi_of_untilt_ne_one h1) hθ h1)
  exact (BMaxAwayPeriod.algebraMap_injective p ε hker h1).nontrivial

/-- **Tate twists are admissible.** For a group `Γ` over `Gal(PadicAlgCl p / K)`, a representation
of `Γ` by the scalars `χ ^ c`, with `χ` the cyclotomic character and `c : ℤ`, is
`B_max`-admissible. -/
theorem maxAdmissible_of_cyclotomicCharacter_zpow {c : ℤ}
    (hρ : ∀ γ x, ρ γ x =
      ((cyclotomicCharacter (PadicAlgCl p) p (j γ).toRingEquiv ^ c : ℤ_[p]ˣ) : ℤ_[p]) • x) :
    MaxAdmissible (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε))
      (isUnit_algebraMap_mapMonoidHom_period hε) j ρ :=
  maxAdmissibleAlong_of_zpow (χ := fun σ ↦ cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv)
    (mapMonoidHom_toBMaxPlus_bCrisPlusPeriod hε) (.of_forall hρ)

/-- For a representation of `Γ` on `ℤ_p` by the scalars `χ ^ c`, with `χ` the cyclotomic character,
`D_pcris(ℤ_p(c))` is not zero: it contains `t ^ (-c) ⊗ 1`. -/
theorem dPcris_ne_bot_of_cyclotomicCharacter_zpow [TopologicalSpace Γ]
    {ρ : Representation ℤ_[p] Γ ℤ_[p]} {c : ℤ}
    (hρ : ∀ γ x, ρ γ x =
      ((cyclotomicCharacter (PadicAlgCl p) p (j γ).toRingEquiv ^ c : ℤ_[p]ˣ) : ℤ_[p]) • x) :
    dPcris (smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε))
      (isUnit_algebraMap_mapMonoidHom_period hε) j ρ ≠ ⊥ := by
  have := nontrivial_bMaxAwayPeriod hε
  have hmem := periodUnit_zpow_neg_tmul_mem_maxPeriodsAlong
    (hG := smul_xi_mem_span_pair (ker_fontaineTheta_eq_span_xi hε))
    (ht := isUnit_algebraMap_mapMonoidHom_period hε) (j := j) (l := 𝓝 1)
    (χ := fun σ ↦ cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv)
    (mapMonoidHom_toBMaxPlus_bCrisPlusPeriod hε) (.of_forall fun γ ↦ hρ γ 1)
  rw [dPcris_def]
  refine (Submodule.ne_bot_iff _).mpr ⟨_, hmem, fun h ↦ (periodUnit p ε ^ (-c)).ne_zero ?_⟩
  simpa using congrArg (TensorProduct.rid ℤ_[p] (BMaxAwayPeriod p ε)) h

end TauCeti.PadicComplexInt
