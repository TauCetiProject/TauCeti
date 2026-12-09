/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Twist
public import TauCeti.RepresentationTheory.GL2.CompactWeight.Admissible
public import TauCeti.RepresentationTheory.PrincipalSeries.GL2

/-!
# The principal series of `GL₂(ℝ)` as a `(𝔤𝔩₂(ℂ), O(2))`-module

The weights `ℓ ≡ ε mod 2` of the principal series `TauCeti.principalSeries ε k μ` form a symmetric
set, so it is stable under the action `TauCeti.CompactWeightModule.orthogonalRep` of `O(2)`, in
which a rotation `r_θ` acts on `v_ℓ` by `e^{iℓθ}` and the reflection `A = diag(1, -1)` by
`v_ℓ ↦ v_{-ℓ}`. For the principal series induced from `χ₁ ⊗ χ₂`, `χⱼ = sgn^{eⱼ} |·|^{sⱼ}`, the
reflection acts on the compact-picture weight vector `f_ℓ` by `χ₂(-1) f_{-ℓ} = (-1)^{e₂} f_{-ℓ}`,
since `r_θ A = A r_{-θ}`. So the principal series is
`TauCeti.principalSeriesGKModule ε δ k μ`, the twist of this `(𝔤𝔩₂(ℂ), O(2))`-module by the
character `det^δ` of `O(2)` (`TauCeti.orthogonalSignChar δ`), with `δ = e₂`, `ε = e₁ + e₂`,
`k = 1 + s₁ - s₂` and `μ = s₁ + s₂`. The two values of `δ` give different actions of `A` on `v_0`
when `ε = 0`.

The principal series is irreducible exactly when `k` is not an integer `m ≡ ε mod 2` with `m ≠ 1`,
that is, when `ν = k - 1` is not a nonzero integer with `ν ≡ ε + 1 mod 2`
(`TauCeti.isIrreducible_principalSeriesGKModule_iff`). At such an integer `k = m` the coefficient
of `X_c` vanishes at `v_{-m}` and that of `Y_c` at `v_m`: for `m ≥ 2` the vectors supported on
`|ℓ| ≥ m` form the discrete series `D_m(μ)`, a proper submodule, and for `m ≤ 0` those supported
on `|ℓ| ≤ -m` form a proper finite-dimensional submodule. At `m = 1` the two rays `ℓ ≥ 1` and
`ℓ ≤ -1` are submodules for `𝔤𝔩₂(ℂ)` but the reflection interchanges them, so the principal series
`D₁(μ)` is irreducible for `GL₂(ℝ)`. Every principal series is admissible, so an irreducible one is
a Harish-Chandra module.

## Main definitions

* `TauCeti.principalSeriesGKSubmodule ε k μ`: the principal series as a
  `(𝔤𝔩₂(ℂ), O(2))`-submodule of `TauCeti.CompactWeightModule.gkModule k μ`.
* `TauCeti.principalSeriesGKModule ε δ k μ`: the `(𝔤𝔩₂(ℂ), O(2))`-module of the principal series,
  on which `g ∈ O(2)` acts by `(det g) ^ δ • TauCeti.CompactWeightModule.orthogonalRep k μ g`.

## Main results

* `TauCeti.principalSeriesGKModule_ρ_orthogonalDiagonalReflection_weightVector`: the reflection
  `A` sends `v_ℓ` to `(-1) ^ δ v_{-ℓ}`.
* `TauCeti.isIrreducible_principalSeriesGKModule_iff`: the principal series is irreducible exactly
  when `k` is not an integer `m ≡ ε mod 2` with `m ≠ 1`.
* `TauCeti.hasFiniteMultiplicities_principalSeriesGKModule`: the principal series is admissible.
* `TauCeti.isHarishChandraModule_principalSeriesGKModule`: an irreducible principal series is a
  Harish-Chandra module.

## References

* D. Bump, *Automorphic Forms and Representations*, Cambridge Stud. Adv. Math. 55, Cambridge
  University Press, 1997, §2.5.
* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
-/

public section

noncomputable section

open Matrix Representation

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

open CompactWeightModule

variable {ε δ : ZMod 2} {k μ : ℂ}

/-! ### The `(𝔤𝔩₂(ℂ), O(2))`-module -/

variable (ε k μ) in
/-- **The principal series as a `(𝔤𝔩₂(ℂ), O(2))`-submodule** of the module of all compact weights:
`O(2)` preserves its symmetric set of weights. -/
def principalSeriesGKSubmodule : GKSubmodule (CompactWeightModule.gkModule k μ) where
  toLieSubmodule := principalSeries ε k μ
  apply_mem g _ hv := mem_principalSeries_iff.2 <| by
    rw [CompactWeightModule.gkModule_ρ]
    exact equivFinsupp_orthogonalRep_mem_supported (fun _ ↦ neg_mem_principalSeriesWeights_iff) g
      (mem_principalSeries_iff.1 hv)

/-- The underlying Lie submodule of `TauCeti.principalSeriesGKSubmodule ε k μ` is the principal
series. -/
@[simp]
theorem toLieSubmodule_principalSeriesGKSubmodule (ε : ZMod 2) (k μ : ℂ) :
    (principalSeriesGKSubmodule ε k μ).toLieSubmodule = principalSeries ε k μ :=
  (rfl)

/-- The untwisted principal series: `O(2)` acting through `TauCeti.CompactWeightModule.gkModule`. -/
private abbrev untwisted (ε : ZMod 2) (k μ : ℂ) :
    GKModule (orthogonalAd (Fin 2)) (principalSeries ε k μ) :=
  (CompactWeightModule.gkModule k μ).submodule (principalSeriesGKSubmodule ε k μ)

/-- `O(2)` acts on the untwisted principal series through
`TauCeti.CompactWeightModule.orthogonalRep`. -/
private theorem untwisted_ρ_apply_coe (g : orthogonalGroup (Fin 2) ℝ)
    (v : principalSeries ε k μ) :
    ((untwisted ε k μ).ρ g v : CompactWeightModule k μ) = orthogonalRep k μ g v :=
  (GKModule.submodule_ρ_apply_coe (M := CompactWeightModule.gkModule k μ)
    (N := principalSeriesGKSubmodule ε k μ) g v).trans (by rw [CompactWeightModule.gkModule_ρ])

variable (ε δ k μ) in
/-- **The principal series of `GL₂(ℝ)` as a `(𝔤𝔩₂(ℂ), O(2))`-module**: the principal series
`TauCeti.principalSeries ε k μ`, on which `g ∈ O(2)` acts by
`(det g) ^ δ • TauCeti.CompactWeightModule.orthogonalRep k μ g`. For the principal series induced
from `sgn^{e₁} |·|^{s₁} ⊗ sgn^{e₂} |·|^{s₂}`, `ε = e₁ + e₂`, `δ = e₂`, `k = 1 + s₁ - s₂` and
`μ = s₁ + s₂`. -/
def principalSeriesGKModule : GKModule (orthogonalAd (Fin 2)) (principalSeries ε k μ) :=
  (untwisted ε k μ).charTwist (orthogonalSignChar δ)

/-- `g ∈ O(2)` acts on the principal series by `(det g) ^ δ • g`, where `g` acts on the compact
weights by `TauCeti.CompactWeightModule.orthogonalRep`. -/
@[simp]
theorem principalSeriesGKModule_ρ_apply_coe (g : orthogonalGroup (Fin 2) ℝ)
    (v : principalSeries ε k μ) :
    ((principalSeriesGKModule ε δ k μ).ρ g v : CompactWeightModule k μ) =
      ((orthogonalSign g : ℂ) ^ δ.val) • orthogonalRep k μ g v := by
  have h : (principalSeriesGKModule ε δ k μ).ρ g v =
      (orthogonalSignChar δ g : ℂ) • (untwisted ε k μ).ρ g v :=
    (congrArg (fun ρ ↦ ρ g v) (GKModule.charTwist_ρ (untwisted ε k μ) (orthogonalSignChar δ))).trans
      (charTwist_apply_apply _ _ _ _)
  rw [h, LieSubmodule.coe_smul, untwisted_ρ_apply_coe, coe_orthogonalSignChar_apply]

/-- **The reflection `A = diag(1, -1)` sends `v_ℓ` to `(-1) ^ δ v_{-ℓ}`** in the principal
series. -/
theorem principalSeriesGKModule_ρ_orthogonalDiagonalReflection_weightVector {ℓ : ℤ}
    (hℓ : ℓ ∈ principalSeriesWeights ε) :
    ((principalSeriesGKModule ε δ k μ).ρ (orthogonalDiagonalReflection ℝ 1)
        ⟨weightVector k μ ℓ, weightVector_mem_principalSeries hℓ⟩ : CompactWeightModule k μ) =
      ((-1 : ℂ) ^ δ.val) • weightVector k μ (-ℓ) := by
  rw [principalSeriesGKModule_ρ_apply_coe, orthogonalSign_orthogonalDiagonalReflection,
    orthogonalRep_orthogonalDiagonalReflection]
  simp

/-! ### Admissibility -/

/-- **The principal series is admissible**: its `O(2)`-action has finite multiplicities, as the
twist of a `(𝔤𝔩₂(ℂ), O(2))`-submodule of the compact weights. -/
theorem hasFiniteMultiplicities_principalSeriesGKModule (ε δ : ZMod 2) (k μ : ℂ) :
    (principalSeriesGKModule ε δ k μ).ρ.HasFiniteMultiplicities :=
  (GKModule.hasFiniteMultiplicities_charTwist_iff _ _).2 <|
    GKModule.hasFiniteMultiplicities_submodule
      (by rw [CompactWeightModule.gkModule_ρ]; exact hasFiniteMultiplicities_orthogonalRep) _

/-! ### Irreducibility -/

/-- When `k` is not an integer `m ≡ ε mod 2` with `m ≠ 1`, the untwisted principal series is
irreducible: a `(𝔤𝔩₂(ℂ), O(2))`-submodule is a Lie submodule stable under the reflection
`A = diag(1, -1)`, so `TauCeti.eq_bot_or_eq_principalSeries_of_reflection` applies. -/
private theorem isIrreducible_untwisted (hk : ∀ m : ℤ, (m : ZMod 2) = ε → k = m → m = 1) :
    (untwisted ε k μ).IsIrreducible := by
  refine GKModule.IsIrreducible.mk fun N hN ↦ ?_
  let P := principalSeries ε k μ
  have hinj := LieSubmodule.map_injective_of_injective (f := P.incl) (LieSubmodule.injective_incl P)
  have hrefl : ∀ v ∈ N.toLieSubmodule.map P.incl,
      reflection k μ v ∈ N.toLieSubmodule.map P.incl := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨(untwisted ε k μ).ρ (orthogonalDiagonalReflection ℝ 1) w, N.apply_mem _ hw, ?_⟩
    simp only [LieModuleHom.coe_toLinearMap, LieSubmodule.incl_apply, untwisted_ρ_apply_coe,
      orthogonalRep_orthogonalDiagonalReflection, LinearEquiv.coe_toLinearMap]
  rcases eq_bot_or_eq_principalSeries_of_reflection hk LieSubmodule.map_incl_le hrefl with h | h
  · exact absurd (GKSubmodule.toLieSubmodule_injective
      (hinj (by rw [h, GKSubmodule.toLieSubmodule_bot, LieSubmodule.map_bot]))) hN
  · exact GKSubmodule.toLieSubmodule_injective
      (hinj (by rw [h, GKSubmodule.toLieSubmodule_top, LieSubmodule.map_incl_top]))

/-- A symmetric set `S` of weights of parity `ε` that `X_c` and `Y_c` leave only with coefficient
zero, containing a weight `a` and missing a weight `b` of parity `ε`, cuts out a proper nonzero
`(𝔤𝔩₂(ℂ), O(2))`-submodule of the principal series, which is then reducible. -/
private theorem not_isIrreducible_untwisted (S : Set ℤ) (hX : ∀ ℓ ∈ S, ℓ + 2 ∉ S → k + ℓ = 0)
    (hY : ∀ ℓ ∈ S, ℓ - 2 ∉ S → k - ℓ = 0) (hS : ∀ ℓ, -ℓ ∈ S ↔ ℓ ∈ S)
    {a b : ℤ} (ha : a ∈ S) (haε : a ∈ principalSeriesWeights ε) (hb : b ∉ S)
    (hbε : b ∈ principalSeriesWeights ε) : ¬(untwisted ε k μ).IsIrreducible := by
  intro hirr
  let P := principalSeries ε k μ
  let N : GKSubmodule (untwisted ε k μ) :=
    { toLieSubmodule := (weightLieSubmodule k μ S hX hY).comap P.incl
      apply_mem g v hv := by
        rw [LieSubmodule.mem_comap, LieSubmodule.incl_apply, untwisted_ρ_apply_coe,
          mem_weightLieSubmodule]
        exact equivFinsupp_orthogonalRep_mem_supported hS g
          (mem_weightLieSubmodule.1 (LieSubmodule.mem_comap.1 hv)) }
  have hmem {ℓ : ℤ} (hℓ : ℓ ∈ principalSeriesWeights ε) :
      (⟨weightVector k μ ℓ, weightVector_mem_principalSeries hℓ⟩ : P) ∈ N ↔ ℓ ∈ S := by
    rw [← GKSubmodule.mem_toLieSubmodule, LieSubmodule.mem_comap, LieSubmodule.incl_apply,
      mem_weightLieSubmodule, equivFinsupp_weightVector]
    exact ⟨fun h ↦ (Finsupp.mem_supported ℂ _).1 h (by simp),
      fun h ↦ Finsupp.single_mem_supported ℂ _ h⟩
  rcases hirr.eq_bot_or_eq_top N with h | h
  · have := (hmem haε).2 ha
    rw [h, GKSubmodule.mem_bot] at this
    have h' : weightVector k μ a = 0 := congrArg Subtype.val this
    rw [← weightBasis_apply] at h'
    exact (weightBasis k μ).ne_zero a h'
  · exact hb ((hmem hbε).1 (h ▸ GKSubmodule.mem_top _))

/-- For an integer `m ≤ 0`, the untwisted principal series of parity `m` at `k = m` is reducible:
the vectors supported on the weights `m ≤ ℓ ≤ -m` form a proper finite-dimensional submodule, since
`Y_c v_m = 0` and `X_c v_{-m} = 0`. -/
private theorem not_isIrreducible_untwisted_of_nonpos {m : ℤ} (hm0 : m ≤ 0) :
    ¬(untwisted (m : ZMod 2) (m : ℂ) μ).IsIrreducible := by
  have hmw : m ∈ principalSeriesWeights (m : ZMod 2) := mem_principalSeriesWeights.2 rfl
  refine not_isIrreducible_untwisted
    {ℓ | ℓ ∈ principalSeriesWeights (m : ZMod 2) ∧ m ≤ ℓ ∧ ℓ ≤ -m}
    (fun ℓ hℓ h ↦ ?_) (fun ℓ hℓ h ↦ ?_) (fun ℓ ↦ ?_) (a := m) (b := -m + 2)
    ⟨hmw, le_rfl, by omega⟩ hmw (fun h ↦ by have := h.2; omega)
    (mem_principalSeriesWeights_of_two_dvd_sub hmw ⟨-m + 1, by ring⟩)
  · have := two_dvd_sub_of_mem_principalSeriesWeights hmw hℓ.1
    have := hℓ.2
    have : ¬(m ≤ ℓ + 2 ∧ ℓ + 2 ≤ -m) := fun h' ↦
      h ⟨mem_principalSeriesWeights_of_two_dvd_sub hℓ.1 ⟨1, by ring⟩, h'⟩
    exact_mod_cast (show m + ℓ = 0 by omega)
  · have := two_dvd_sub_of_mem_principalSeriesWeights hmw hℓ.1
    have := hℓ.2
    have : ¬(m ≤ ℓ - 2 ∧ ℓ - 2 ≤ -m) := fun h' ↦
      h ⟨mem_principalSeriesWeights_of_two_dvd_sub hℓ.1 ⟨-1, by ring⟩, h'⟩
    exact_mod_cast (show m - ℓ = 0 by omega)
  · exact and_congr neg_mem_principalSeriesWeights_iff (by omega)

/-- For an integer `m ≥ 2`, the untwisted principal series of parity `m` at `k = m` is reducible:
the vectors supported on the weights `|ℓ| ≥ m` form the discrete series `D_m(μ)`, a proper
submodule, since `Y_c v_m = 0` and `X_c v_{-m} = 0`. -/
private theorem not_isIrreducible_untwisted_of_two_le {m : ℤ} (hm2 : 2 ≤ m) :
    ¬(untwisted (m : ZMod 2) (m : ℂ) μ).IsIrreducible := by
  have hmw : m ∈ principalSeriesWeights (m : ZMod 2) := mem_principalSeriesWeights.2 rfl
  refine not_isIrreducible_untwisted
    {ℓ | ℓ ∈ principalSeriesWeights (m : ZMod 2) ∧ (m ≤ ℓ ∨ ℓ ≤ -m)}
    (fun ℓ hℓ h ↦ ?_) (fun ℓ hℓ h ↦ ?_) (fun ℓ ↦ ?_) (a := m) (b := m - 2)
    ⟨hmw, Or.inl le_rfl⟩ hmw (fun h ↦ by have := h.2; omega)
    (mem_principalSeriesWeights_of_two_dvd_sub hmw ⟨-1, by ring⟩)
  · have := two_dvd_sub_of_mem_principalSeriesWeights hmw hℓ.1
    have := hℓ.2
    have : ¬(m ≤ ℓ + 2 ∨ ℓ + 2 ≤ -m) := fun h' ↦
      h ⟨mem_principalSeriesWeights_of_two_dvd_sub hℓ.1 ⟨1, by ring⟩, h'⟩
    exact_mod_cast (show m + ℓ = 0 by omega)
  · have := two_dvd_sub_of_mem_principalSeriesWeights hmw hℓ.1
    have := hℓ.2
    have : ¬(m ≤ ℓ - 2 ∨ ℓ - 2 ≤ -m) := fun h' ↦
      h ⟨mem_principalSeriesWeights_of_two_dvd_sub hℓ.1 ⟨-1, by ring⟩, h'⟩
    exact_mod_cast (show m - ℓ = 0 by omega)
  · exact and_congr neg_mem_principalSeriesWeights_iff (by omega)

/-- At an integer `k = m ≡ ε mod 2` with `m ≠ 1` the untwisted principal series is reducible. -/
private theorem not_isIrreducible_untwisted_of_eq {m : ℤ} (hm : (m : ZMod 2) = ε) (hkm : k = m)
    (hm1 : m ≠ 1) : ¬(untwisted ε k μ).IsIrreducible := by
  subst hm hkm
  rcases le_or_gt m 0 with hm0 | hm0
  · exact not_isIrreducible_untwisted_of_nonpos hm0
  · exact not_isIrreducible_untwisted_of_two_le (by omega)

/-- **Irreducibility of the principal series of `GL₂(ℝ)`.** The `(𝔤𝔩₂(ℂ), O(2))`-module
`TauCeti.principalSeriesGKModule ε δ k μ` is irreducible exactly when `k` is not an integer
`m ≡ ε mod 2` with `m ≠ 1`; in terms of `ν = k - 1`, exactly when `ν` is not a nonzero integer
with `ν ≡ ε + 1 mod 2`. -/
theorem isIrreducible_principalSeriesGKModule_iff :
    (principalSeriesGKModule ε δ k μ).IsIrreducible ↔
      ∀ m : ℤ, (m : ZMod 2) = ε → k = m → m = 1 :=
  (GKModule.isIrreducible_charTwist_iff (untwisted ε k μ) (orthogonalSignChar δ)).trans
    ⟨fun h _ hm hkm ↦ by_contra fun hm1 ↦ not_isIrreducible_untwisted_of_eq hm hkm hm1 h,
      isIrreducible_untwisted⟩

/-- **An irreducible principal series is a Harish-Chandra module**: it is admissible and, being
irreducible, finitely generated over `𝔤𝔩₂(ℂ)`. -/
theorem isHarishChandraModule_principalSeriesGKModule
    (hk : ∀ m : ℤ, (m : ZMod 2) = ε → k = m → m = 1) :
    (principalSeriesGKModule ε δ k μ).IsHarishChandraModule :=
  (isIrreducible_principalSeriesGKModule_iff.2 hk).isHarishChandraModule_iff.2
    (hasFiniteMultiplicities_principalSeriesGKModule ε δ k μ)

/-! ### Checks -/

/-- At `k = 1` the odd principal series, the sum of the limits of discrete series `D₁^±` as a
`𝔤𝔩₂(ℂ)`-module, is irreducible for `GL₂(ℝ)`. -/
theorem isIrreducible_principalSeriesGKModule_one_one :
    (principalSeriesGKModule 1 δ 1 μ).IsIrreducible :=
  isIrreducible_principalSeriesGKModule_iff.2 fun _ _ hm ↦ by exact_mod_cast hm.symm

/-- At `k = 2`, that is `ν = 1`, the even principal series is reducible: it contains `D₂(μ)`. -/
theorem not_isIrreducible_principalSeriesGKModule_zero_two :
    ¬(principalSeriesGKModule 0 δ 2 μ).IsIrreducible := by
  rw [isIrreducible_principalSeriesGKModule_iff]
  intro h
  have := h 2 (by decide) (by norm_num)
  omega

/-- At `k = 0`, that is `ν = -1`, the even principal series is reducible: `v_0` spans a
one-dimensional submodule. -/
theorem not_isIrreducible_principalSeriesGKModule_zero_zero :
    ¬(principalSeriesGKModule 0 δ 0 μ).IsIrreducible := by
  rw [isIrreducible_principalSeriesGKModule_iff]
  intro h
  have := h 0 (by simp) (by simp)
  omega

end TauCeti
