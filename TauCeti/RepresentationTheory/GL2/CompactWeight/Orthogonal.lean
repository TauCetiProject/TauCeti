/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.RepresentationTheory.GKModule.Irreducible.Basic
public import TauCeti.RepresentationTheory.GKModule.Twist
public import TauCeti.RepresentationTheory.GL2.CompactCartan.Orthogonal
public import TauCeti.RepresentationTheory.GL2.CompactWeight.Module
import TauCeti.Algebra.Ring.Parity
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# The action of `O(2)` on the module of compact weights

The orthogonal group `O(2)` acts on `𝔤𝔩₂(ℂ)` by conjugation, `TauCeti.orthogonalAd`. A rotation
`g = !![a, -b; b, a]` has phase `z(g) = a - i b` (`TauCeti.orthogonalPhase`), of absolute value one,
and every reflection is a rotation followed by `A = diag(1, -1)`. This file makes
`TauCeti.CompactWeightModule k μ` a `(𝔤𝔩₂(ℂ), O(2))`-module: a rotation acts on the weight vector
`v_ℓ` by `z(g) ^ ℓ` and a reflection `g` by `v_ℓ ↦ z(g) ^ (-ℓ) v_{-ℓ}`, that is
`g • v_ℓ = z(g) ^ (ε ℓ) v_{ε ℓ}` with `ε = det g = ±1`. For the rotation `r_θ = exp(θJ)`,
`z(r_θ) = e^{iθ}`, so `r_θ` acts on `v_ℓ` by `e^{iℓθ}`, matching the derivative
`TauCeti.lie_gl2RotationGenerator_weightVector`; `A` acts by
`TauCeti.CompactWeightModule.reflection`. The action is covariant: conjugation by a rotation
multiplies the `X_c`- and `Y_c`-coordinates of a matrix by `z(g) ^ 2` and `z(g) ^ (-2)`
(`TauCeti.compactCoordX_orthogonalAd_of_det_eq_one`), and the reflection case follows from that of
`A` (`TauCeti.CompactWeightModule.reflection_lie`).

The Lie submodules `TauCeti.CompactWeightModule.weightLieSubmodule k μ S` with `-S = S` are
`O(2)`-stable, so they are `(𝔤𝔩₂(ℂ), O(2))`-modules; this applies to the discrete series
`D_k(μ)`, whose weights `|ℓ| ≥ k`, `ℓ ≡ k mod 2` form a symmetric set. The principal series and the
irreducible finite-dimensional modules are twists of such modules by the character `det^δ` of `O(2)`
(`TauCeti.CompactWeightModule.signTwist`).

## Main definitions

* `TauCeti.CompactWeightModule.orthogonalRep k μ`: the action of `O(2)` on the compact weights.
* `TauCeti.CompactWeightModule.gkModule k μ`: the `(𝔤𝔩₂(ℂ), O(2))`-module of all compact weights.
* `TauCeti.CompactWeightModule.weightGKSubmodule L`: the `(𝔤𝔩₂(ℂ), O(2))`-submodule given by a Lie
  submodule `L` of the vectors supported on a symmetric set of weights.
* `TauCeti.CompactWeightModule.signTwist P δ`: the twist of a `(𝔤𝔩₂(ℂ), O(2))`-submodule `P` by the
  character `det^δ` of `O(2)`.

## Main results

* `TauCeti.CompactWeightModule.orthogonalRep_weightVector`: `g • v_ℓ = z(g) ^ (ε ℓ) v_{ε ℓ}`.
* `TauCeti.CompactWeightModule.orthogonalRep_neg_one_apply`: `-1` acts by `(-1) ^ ε` on the vectors
  supported on weights `ℓ ≡ ε mod 2`.
* `TauCeti.CompactWeightModule.aeval_orthogonalRep_eq_zero_iff`: if the roots of `q` among the
  `z(g) ^ ℓ` are those with `ℓ ∈ S`, then `q(g)` kills exactly the vectors supported on `S`.
* `TauCeti.CompactWeightModule.orthogonalRep_orthogonalDiagonalReflection`: `A` acts by the
  reflection `v_ℓ ↦ v_{-ℓ}`.
* `TauCeti.CompactWeightModule.orthogonalRep_lie`: covariance,
  `g • ⁅M, v⁆ = ⁅g M g⁻¹, g • v⁆`.
* `TauCeti.CompactWeightModule.signTwist_ρ_apply_coe`: `g ∈ O(2)` acts on the twist by
  `(det g) ^ δ • g`.
* `TauCeti.CompactWeightModule.isIrreducible_submodule_of_reflection`: a nonzero
  `(𝔤𝔩₂(ℂ), O(2))`-submodule `P` is irreducible if every Lie submodule of `P` stable under `A` is
  `⊥` or `P`.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
* W. Casselman, *Representations of SL₂(ℝ)*, lecture notes, §§2, 5–6, pp. 9–11, 17–20.
-/

public section

noncomputable section

open Complex Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

/-! ### The action of `O(2)` on the compact weights -/

namespace CompactWeightModule

variable {k μ : ℂ}

variable (k μ) in
/-- **The action of `O(2)` on the compact weights**: `g ∈ O(2)` sends `v_ℓ` to
`z(g) ^ (ε ℓ) v_{ε ℓ}`, where `z(g)` is the phase and `ε = det g = ±1`. A rotation `r_θ` acts on
`v_ℓ` by `e^{iℓθ}`, and `A = diag(1, -1)` acts by the reflection `v_ℓ ↦ v_{-ℓ}`. -/
def orthogonalRep : Representation ℂ (orthogonalGroup (Fin 2) ℝ) (CompactWeightModule k μ) where
  toFun g := (weightBasis k μ).constr ℂ fun ℓ ↦
    (orthogonalPhase g ^ (orthogonalSign g * ℓ)) • weightVector k μ (orthogonalSign g * ℓ)
  map_one' := (weightBasis k μ).ext fun ℓ ↦ by
    simp [constr_weightVector]
  map_mul' g h := (weightBasis k μ).ext fun ℓ ↦ by
    simp [constr_weightVector, smul_smul, orthogonalSign_mul, orthogonalPhase_mul, mul_zpow,
      ← _root_.zpow_mul, mul_assoc]
    module

/-- `g ∈ O(2)` sends `v_ℓ` to `z(g) ^ (ε ℓ) v_{ε ℓ}`, `ε = det g`. -/
@[simp]
theorem orthogonalRep_weightVector (g : orthogonalGroup (Fin 2) ℝ) (ℓ : ℤ) :
    orthogonalRep k μ g (weightVector k μ ℓ) =
      (orthogonalPhase g ^ (orthogonalSign g * ℓ)) • weightVector k μ (orthogonalSign g * ℓ) :=
  constr_weightVector _ ℓ

/-- A rotation `g` is diagonal in the weight basis, with eigenvalue `z(g) ^ ℓ` at `v_ℓ`. -/
private theorem orthogonalRep_weightBasis_of_det_eq_one {g : orthogonalGroup (Fin 2) ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1) (ℓ : ℤ) :
    orthogonalRep k μ g (weightBasis k μ ℓ) = orthogonalPhase g ^ ℓ • weightBasis k μ ℓ := by
  simp [orthogonalRep_weightVector, orthogonalSign_of_det_eq_one hg]

/-- The action of `O(2)` in the coordinates of the weight vectors depends on neither parameter: two
vectors with the same coordinates, in `TauCeti.CompactWeightModule k μ` and in
`TauCeti.CompactWeightModule k' μ'`, have images under `g ∈ O(2)` with the same coordinates. -/
theorem equivFinsupp_orthogonalRep_congr {k' μ' : ℂ} (g : orthogonalGroup (Fin 2) ℝ)
    {v : CompactWeightModule k μ} {v' : CompactWeightModule k' μ'}
    (h : equivFinsupp k μ v = equivFinsupp k' μ' v') :
    equivFinsupp k μ (orthogonalRep k μ g v) = equivFinsupp k' μ' (orthogonalRep k' μ' g v') := by
  rw [← sum_smul_weightVector v, ← sum_smul_weightVector v', h]
  simp

/-- **The central element `-1` of `O(2)` acts by the parity of the weights**: by `(-1) ^ ε` on the
vectors supported on weights `ℓ ≡ ε mod 2`. -/
theorem orthogonalRep_neg_one_apply {ε : ZMod 2} {v : CompactWeightModule k μ}
    (hv : equivFinsupp k μ v ∈ Finsupp.supported ℂ ℂ {ℓ : ℤ | (ℓ : ZMod 2) = ε}) :
    orthogonalRep k μ (-1) v = (-1 : ℂ) ^ ε.val • v := by
  conv_rhs => rw [← sum_smul_weightVector v]
  conv_lhs => rw [← sum_smul_weightVector v]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hε : (ℓ : ZMod 2) = ε := (Finsupp.mem_supported ℂ _).1 hv hℓ
  have hpow : (-1 : ℂ) ^ ℓ = (-1) ^ ε.val := by
    rw [← zpow_natCast]
    refine neg_one_zpow_eq_of_even_sub (even_iff_two_dvd.2 ?_)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by simp [hε])
  rw [map_smul, orthogonalRep_weightVector, orthogonalSign_neg_one, one_mul,
    orthogonalPhase_neg_one, hpow, smul_comm]

open Polynomial in
/-- **The kernel of a polynomial in a rotation**: if the roots of `q` among the powers
`z(g) ^ ℓ` are exactly those with `ℓ ∈ S`, then `q(g)` kills exactly the vectors supported on
`S`. -/
theorem aeval_orthogonalRep_eq_zero_iff {g : orthogonalGroup (Fin 2) ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1) {q : ℂ[X]} {S : Set ℤ}
    (hq : ∀ ℓ : ℤ, q.eval (orthogonalPhase g ^ ℓ) = 0 ↔ ℓ ∈ S) (v : CompactWeightModule k μ) :
    aeval (orthogonalRep k μ g) q v = 0 ↔ equivFinsupp k μ v ∈ Finsupp.supported ℂ ℂ S := by
  rw [← weightBasis_repr]
  exact (weightBasis k μ).aeval_apply_eq_zero_iff_repr_mem_supported
    (orthogonalRep_weightBasis_of_det_eq_one hg) hq v

/-- **The reflection `A = diag(1, -1)` acts by `TauCeti.CompactWeightModule.reflection`**,
`v_ℓ ↦ v_{-ℓ}`. -/
theorem orthogonalRep_orthogonalDiagonalReflection :
    orthogonalRep k μ (orthogonalDiagonalReflection ℝ 1) = (reflection k μ).toLinearMap :=
  (weightBasis k μ).ext fun ℓ ↦ by simp

/-- Covariance for a rotation. -/
private theorem orthogonalRep_lie_of_det_eq_one {g : orthogonalGroup (Fin 2) ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (v : CompactWeightModule k μ) :
    orthogonalRep k μ g ⁅M, v⁆ = ⁅orthogonalAd (Fin 2) g M, orthogonalRep k μ g v⁆ := by
  have hz := orthogonalPhase_ne_zero g
  have h : orthogonalRep k μ g ∘ₗ LieModule.toEnd ℂ _ _ M =
      LieModule.toEnd ℂ _ _ (orthogonalAd (Fin 2) g M) ∘ₗ orthogonalRep k μ g := by
    refine (weightBasis k μ).ext fun ℓ ↦ ?_
    simp only [weightBasis_apply, LinearMap.coe_comp, Function.comp_apply,
      LieModule.toEnd_apply_apply, lie_weightVector, map_add, map_smul,
      orthogonalRep_weightVector, smul_add, smul_smul, orthogonalSign_of_det_eq_one hg, one_mul,
      compactCoordH_orthogonalAd_of_det_eq_one hg, compactCoordX_orthogonalAd_of_det_eq_one hg,
      compactCoordY_orthogonalAd_of_det_eq_one hg, compactCoordOne_orthogonalAd_of_det_eq_one hg]
    rw [zpow_add₀ hz, zpow_sub₀ hz, zpow_two, div_eq_mul_inv]
    module
  simpa using congr($h v)

/-- **Covariance of the action of `O(2)`**: `g • ⁅M, v⁆ = ⁅g M g⁻¹, g • v⁆`. A reflection `g` is
the rotation `g A` followed by `A`, which acts by `TauCeti.CompactWeightModule.reflection`. -/
theorem orthogonalRep_lie (g : orthogonalGroup (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (v : CompactWeightModule k μ) :
    orthogonalRep k μ g ⁅M, v⁆ = ⁅orthogonalAd (Fin 2) g M, orthogonalRep k μ g v⁆ := by
  rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup g.property with hg | hg
  · exact orthogonalRep_lie_of_det_eq_one hg M v
  obtain ⟨r, hr, rfl⟩ := exists_eq_mul_orthogonalDiagonalReflection hg 1
  simp only [map_mul, mul_apply_eq_comp, orthogonalRep_orthogonalDiagonalReflection,
    LinearEquiv.coe_toLinearMap, reflection_lie, orthogonalRep_lie_of_det_eq_one hr,
    orthogonalAd_orthogonalDiagonalReflection]

variable (k μ) in
/-- **The `(𝔤𝔩₂(ℂ), O(2))`-module of all compact weights**: `TauCeti.CompactWeightModule k μ` with
the action `TauCeti.CompactWeightModule.orthogonalRep k μ` of `O(2)`, covariant for the
conjugation action `TauCeti.orthogonalAd`. Every vector is `O(2)`-finite: the orbit of `v_ℓ` lies
in the span of `v_ℓ` and `v_{-ℓ}`. -/
def gkModule : GKModule (orthogonalAd (Fin 2)) (CompactWeightModule k μ) where
  ρ := orthogonalRep k μ
  map_lie := orthogonalRep_lie
  isGFinite v := by
    have hfin : ∀ ℓ, (orthogonalRep k μ).IsGFinite (weightVector k μ ℓ) := fun ℓ ↦ by
      have := FiniteDimensional.span_of_finite ℂ
        (Set.toFinite {weightVector k μ ℓ, weightVector k μ (-ℓ)})
      refine Representation.IsGFinite.of_forall_apply_mem
        (W := Submodule.span ℂ {weightVector k μ ℓ, weightVector k μ (-ℓ)}) fun g ↦ ?_
      rw [orthogonalRep_weightVector]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rcases orthogonalSign_eq_one_or_neg_one g with h | h <;> simp [h]
    have htop : ⊤ ≤ (orthogonalRep k μ).gFiniteSubmodule := by
      rw [← (weightBasis k μ).span_eq, Submodule.span_le]
      rintro _ ⟨ℓ, rfl⟩
      exact (Representation.mem_gFiniteSubmodule _).2 (by simpa using hfin ℓ)
    exact (Representation.mem_gFiniteSubmodule _).1 (htop Submodule.mem_top)

/-- The action of `O(2)` in `TauCeti.CompactWeightModule.gkModule`. -/
@[simp]
theorem gkModule_ρ : (gkModule k μ).ρ = orthogonalRep k μ :=
  (rfl)

/-- `O(2)` preserves the vectors supported on a symmetric set of weights `S`, `-S = S`. -/
theorem equivFinsupp_orthogonalRep_mem_supported {S : Set ℤ} (hS : ∀ ℓ, -ℓ ∈ S ↔ ℓ ∈ S)
    (g : orthogonalGroup (Fin 2) ℝ) {v : CompactWeightModule k μ}
    (hv : equivFinsupp k μ v ∈ Finsupp.supported ℂ ℂ S) :
    equivFinsupp k μ (orthogonalRep k μ g v) ∈ Finsupp.supported ℂ ℂ S := by
  have hc : ∀ ℓ ∈ S, orthogonalSign g * ℓ ∉ S → orthogonalPhase g ^ (orthogonalSign g * ℓ) = 0 :=
    fun ℓ hℓ hℓ' ↦ by
      rcases orthogonalSign_eq_one_or_neg_one g with h | h <;> simp only [h, one_mul,
        neg_one_mul] at hℓ'
      · exact absurd hℓ hℓ'
      · exact absurd ((hS ℓ).2 hℓ) hℓ'
  have key := Finsupp.map_mem_supported_of_map_single_eq_smul_single ℂ
    ((equivFinsupp k μ).toLinearMap ∘ₗ orthogonalRep k μ g ∘ₗ (equivFinsupp k μ).symm.toLinearMap)
    (fun ℓ ↦ orthogonalPhase g ^ (orthogonalSign g * ℓ)) (fun ℓ ↦ orthogonalSign g * ℓ)
    (fun ℓ ↦ by
      rw [← equivFinsupp_weightVector (k := k) (μ := μ),
        ← equivFinsupp_weightVector (k := k) (μ := μ)]
      simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        LinearEquiv.symm_apply_apply, orthogonalRep_weightVector, map_smul]) hc hv
  simpa using key

/-- **The `(𝔤𝔩₂(ℂ), O(2))`-submodule of the vectors supported on a symmetric set of weights**: a Lie
submodule `L` that consists of the vectors supported on a set `S` with `-S = S`, such as
`TauCeti.CompactWeightModule.weightLieSubmodule k μ S`, is `O(2)`-stable. The body is exposed so
that the `(𝔤𝔩₂(ℂ), O(2))`-modules built from it have `L` as their underlying space. -/
@[expose]
def weightGKSubmodule (L : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule k μ))
    {S : Set ℤ} (hL : ∀ {v}, v ∈ L ↔ equivFinsupp k μ v ∈ Finsupp.supported ℂ ℂ S)
    (hS : ∀ {ℓ}, -ℓ ∈ S ↔ ℓ ∈ S) : GKSubmodule (gkModule k μ) where
  toLieSubmodule := L
  apply_mem g _ hv := hL.2 <| by
    rw [gkModule_ρ]
    exact equivFinsupp_orthogonalRep_mem_supported (fun _ ↦ hS) g (hL.1 hv)

/-- The underlying Lie submodule of `TauCeti.CompactWeightModule.weightGKSubmodule`. -/
@[simp]
theorem toLieSubmodule_weightGKSubmodule
    (L : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule k μ)) {S : Set ℤ}
    (hL : ∀ {v}, v ∈ L ↔ equivFinsupp k μ v ∈ Finsupp.supported ℂ ℂ S)
    (hS : ∀ {ℓ}, -ℓ ∈ S ↔ ℓ ∈ S) : (weightGKSubmodule L hL hS).toLieSubmodule = L :=
  (rfl)

/-- `O(2)` acts on a `(𝔤𝔩₂(ℂ), O(2))`-submodule of the compact weights through
`TauCeti.CompactWeightModule.orthogonalRep`. -/
theorem submodule_gkModule_ρ_apply_coe (P : GKSubmodule (gkModule k μ))
    (g : orthogonalGroup (Fin 2) ℝ) (v : P.toLieSubmodule) :
    (((gkModule k μ).submodule P).ρ g v : CompactWeightModule k μ) = orthogonalRep k μ g v := by
  rw [GKModule.submodule_ρ_apply_coe, gkModule_ρ]

/-! ### Twists by the sign character -/

/-- **The twist of a `(𝔤𝔩₂(ℂ), O(2))`-submodule `P` of the compact weights** by the character
`det^δ` of `O(2)`: the module `P`, on which `g ∈ O(2)` acts by
`(det g) ^ δ • TauCeti.CompactWeightModule.orthogonalRep k μ g`. -/
def signTwist (P : GKSubmodule (gkModule k μ)) (δ : ZMod 2) :
    GKModule (orthogonalAd (Fin 2)) P.toLieSubmodule :=
  ((gkModule k μ).submodule P).charTwist (orthogonalSignChar δ)

/-- `TauCeti.CompactWeightModule.signTwist P δ` is the twist of `P` by
`TauCeti.orthogonalSignChar δ`. -/
theorem signTwist_def (P : GKSubmodule (gkModule k μ)) (δ : ZMod 2) :
    signTwist P δ = ((gkModule k μ).submodule P).charTwist (orthogonalSignChar δ) :=
  (rfl)

/-- `g ∈ O(2)` acts on `TauCeti.CompactWeightModule.signTwist P δ` by `(det g) ^ δ • g`, where `g`
acts on the compact weights by `TauCeti.CompactWeightModule.orthogonalRep`. -/
@[simp]
theorem signTwist_ρ_apply_coe (P : GKSubmodule (gkModule k μ)) (δ : ZMod 2)
    (g : orthogonalGroup (Fin 2) ℝ) (v : P.toLieSubmodule) :
    ((signTwist P δ).ρ g v : CompactWeightModule k μ) =
      ((orthogonalSign g : ℂ) ^ δ.val) • orthogonalRep k μ g v := by
  rw [signTwist, GKModule.charTwist_ρ, Representation.charTwist_apply_apply,
    LieSubmodule.coe_smul, submodule_gkModule_ρ_apply_coe, coe_orthogonalSignChar_apply]

/-- The reflection `A = diag(1, -1)` acts on `TauCeti.CompactWeightModule.signTwist P δ` by
`(-1) ^ δ` times `TauCeti.CompactWeightModule.reflection`. -/
theorem signTwist_ρ_orthogonalDiagonalReflection_apply_coe (P : GKSubmodule (gkModule k μ))
    (δ : ZMod 2) (v : P.toLieSubmodule) :
    ((signTwist P δ).ρ (orthogonalDiagonalReflection ℝ 1) v : CompactWeightModule k μ) =
      ((-1 : ℂ) ^ δ.val) • reflection k μ v := by
  simp [orthogonalRep_orthogonalDiagonalReflection]

/-- `TauCeti.CompactWeightModule.signTwist P δ` is irreducible exactly when `P` is. -/
@[simp]
theorem isIrreducible_signTwist_iff {P : GKSubmodule (gkModule k μ)} {δ : ZMod 2} :
    (signTwist P δ).IsIrreducible ↔ ((gkModule k μ).submodule P).IsIrreducible :=
  GKModule.isIrreducible_charTwist_iff _ _

/-! ### Irreducibility -/

/-- **Irreducibility from the reflection.** A nonzero `(𝔤𝔩₂(ℂ), O(2))`-submodule `P` of the compact
weights is an irreducible `(𝔤𝔩₂(ℂ), O(2))`-module when every Lie submodule `N ≤ P` stable under the
reflection `A = diag(1, -1)` is `⊥` or `P`: the image of a `(𝔤𝔩₂(ℂ), O(2))`-submodule of `P` is
such an `N`. -/
theorem isIrreducible_submodule_of_reflection {P : GKSubmodule (gkModule k μ)}
    [Nontrivial P.toLieSubmodule]
    (h : ∀ N : LieSubmodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) (CompactWeightModule k μ),
      N ≤ P.toLieSubmodule → (∀ v ∈ N, reflection k μ v ∈ N) → N = ⊥ ∨ N = P.toLieSubmodule) :
    ((gkModule k μ).submodule P).IsIrreducible := by
  refine GKModule.IsIrreducible.mk fun N hN ↦ ?_
  let D := P.toLieSubmodule
  have hinj := LieSubmodule.map_injective_of_injective (f := D.incl) (LieSubmodule.injective_incl D)
  have hrefl : ∀ v ∈ N.toLieSubmodule.map D.incl,
      reflection k μ v ∈ N.toLieSubmodule.map D.incl := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨((gkModule k μ).submodule P).ρ (orthogonalDiagonalReflection ℝ 1) w,
      N.apply_mem _ hw, ?_⟩
    simp only [LieModuleHom.coe_toLinearMap, LieSubmodule.incl_apply,
      GKModule.submodule_ρ_apply_coe, gkModule_ρ, orthogonalRep_orthogonalDiagonalReflection,
      LinearEquiv.coe_toLinearMap]
  rcases h _ LieSubmodule.map_incl_le hrefl with h | h
  · exact absurd (GKSubmodule.toLieSubmodule_injective
      (hinj (by rw [h, GKSubmodule.toLieSubmodule_bot, LieSubmodule.map_bot]))) hN
  · exact GKSubmodule.toLieSubmodule_injective
      (hinj (by rw [h, GKSubmodule.toLieSubmodule_top, LieSubmodule.map_incl_top]))

end CompactWeightModule

end TauCeti
