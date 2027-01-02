/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.DiscreteSeries.GL2.Irreducible
public import TauCeti.RepresentationTheory.GKModule.Irreducible.Basic
public import TauCeti.RepresentationTheory.GL2.CompactWeight.Orthogonal

/-!
# The discrete series of `GL₂(ℝ)` as a `(𝔤𝔩₂(ℂ), O(2))`-module

The weights `|ℓ| ≥ k`, `ℓ ≡ k mod 2` of the discrete series `D_k(μ)` form a symmetric set, so
`D_k(μ)` is stable under the action `TauCeti.CompactWeightModule.orthogonalRep` of `O(2)` on the
compact weights: a rotation `r_θ` acts on `v_ℓ` by `e^{iℓθ}`, and a reflection interchanges the two
rays. This makes `D_k(μ)` a `(𝔤𝔩₂(ℂ), O(2))`-submodule of the module of all compact weights, hence a
`(𝔤𝔩₂(ℂ), O(2))`-module. For `k ≥ 1` it is irreducible: a `(𝔤𝔩₂(ℂ), O(2))`-submodule is a Lie
submodule stable under the reflection `A = diag(1, -1)`, so `TauCeti.eq_bot_or_eq_discreteSeries`
applies. Hence it is finitely generated over `𝔤𝔩₂(ℂ)`.

## Main definitions

* `TauCeti.discreteSeriesGKSubmodule k μ`: `D_k(μ)` as a `(𝔤𝔩₂(ℂ), O(2))`-submodule of
  `TauCeti.CompactWeightModule.gkModule k μ`.
* `TauCeti.discreteSeriesGKModule k μ`: the `(𝔤𝔩₂(ℂ), O(2))`-module `D_k(μ)`, on which `O(2)`
  acts by `TauCeti.CompactWeightModule.orthogonalRep`
  (`TauCeti.discreteSeriesGKModule_ρ_apply_coe`).

## Main statements

* `TauCeti.discreteSeriesGKModule_ρ_neg_one_apply`: the element `-1` of `O(2)` acts on `D_k(μ)` by
  `(-1) ^ k`.
* `TauCeti.isIrreducible_discreteSeriesGKModule`: for `k ≥ 1`, `D_k(μ)` is an irreducible
  `(𝔤𝔩₂(ℂ), O(2))`-module.
* `TauCeti.exists_lieSpan_eq_top_discreteSeries`: for `k ≥ 1`, `D_k(μ)` is generated over
  `𝔤𝔩₂(ℂ)` by a finite set.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
-/

public section

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

/-- **The discrete series `D_k(μ)` as a `(𝔤𝔩₂(ℂ), O(2))`-submodule** of the module of all compact
weights: `O(2)` preserves its symmetric set of weights. -/
def discreteSeriesGKSubmodule (k : ℕ) (μ : ℂ) :
    GKSubmodule (CompactWeightModule.gkModule (k : ℂ) μ) :=
  CompactWeightModule.weightGKSubmodule (discreteSeries k μ) mem_discreteSeries_iff
    neg_mem_discreteSeriesWeights_iff

/-- The underlying Lie submodule of `TauCeti.discreteSeriesGKSubmodule k μ` is `D_k(μ)`. -/
@[simp]
theorem toLieSubmodule_discreteSeriesGKSubmodule (k : ℕ) (μ : ℂ) :
    (discreteSeriesGKSubmodule k μ).toLieSubmodule = discreteSeries k μ :=
  (rfl)

/-- **The `(𝔤𝔩₂(ℂ), O(2))`-module `D_k(μ)`**: the discrete series with the action of `O(2)` by
`r_θ v_ℓ = e^{iℓθ} v_ℓ` and `A v_ℓ = v_{-ℓ}`, covariant for the conjugation action of `O(2)` on
`𝔤𝔩₂(ℂ)`. -/
def discreteSeriesGKModule (k : ℕ) (μ : ℂ) :
    GKModule (orthogonalAd (Fin 2)) (discreteSeries k μ) :=
  (CompactWeightModule.gkModule (k : ℂ) μ).submodule (discreteSeriesGKSubmodule k μ)

/-- `O(2)` acts on `TauCeti.discreteSeriesGKModule k μ` by
`TauCeti.CompactWeightModule.orthogonalRep`. -/
@[simp]
theorem discreteSeriesGKModule_ρ_apply_coe (k : ℕ) (μ : ℂ) (g : Matrix.orthogonalGroup (Fin 2) ℝ)
    (v : discreteSeries k μ) :
    ((discreteSeriesGKModule k μ).ρ g v : CompactWeightModule (k : ℂ) μ) =
      CompactWeightModule.orthogonalRep (k : ℂ) μ g v :=
  CompactWeightModule.submodule_gkModule_ρ_apply_coe (discreteSeriesGKSubmodule k μ) g v

/-- The central element `-1` of `O(2)` acts on `D_k(μ)` by `(-1) ^ k`, the common parity of its
weights. -/
theorem discreteSeriesGKModule_ρ_neg_one_apply (k : ℕ) (μ : ℂ) (v : discreteSeries k μ) :
    (discreteSeriesGKModule k μ).ρ (-1) v = (-1 : ℂ) ^ k • v := by
  have hv : CompactWeightModule.equivFinsupp (k : ℂ) μ v ∈
      Finsupp.supported ℂ ℂ {ℓ : ℤ | (ℓ : ZMod 2) = (k : ZMod 2)} :=
    Finsupp.supported_mono (fun ℓ hℓ ↦ (ZMod.intCast_eq_intCast_iff' ℓ k 2).2
      (mem_discreteSeriesWeights.1 hℓ).2) (mem_discreteSeries_iff.1 v.property)
  refine Subtype.ext ?_
  rw [discreteSeriesGKModule_ρ_apply_coe, LieSubmodule.coe_smul,
    CompactWeightModule.orthogonalRep_neg_one_apply hv, ZMod.val_natCast,
    ← neg_one_pow_eq_pow_mod_two]

/-- **`D_k(μ)` is an irreducible `(𝔤𝔩₂(ℂ), O(2))`-module** for `k ≥ 1`: its only
`(𝔤𝔩₂(ℂ), O(2))`-submodules are `⊥` and `⊤`. -/
theorem isIrreducible_discreteSeriesGKModule {k : ℕ} (hk : 1 ≤ k) (μ : ℂ) :
    (discreteSeriesGKModule k μ).IsIrreducible := by
  rw [discreteSeriesGKModule]
  have : Nontrivial (discreteSeriesGKSubmodule k μ).toLieSubmodule := by
    rw [toLieSubmodule_discreteSeriesGKSubmodule]
    exact nontrivial_discreteSeries k μ
  refine CompactWeightModule.isIrreducible_submodule_of_reflection fun _ hN hrefl ↦ ?_
  rw [toLieSubmodule_discreteSeriesGKSubmodule] at hN ⊢
  exact eq_bot_or_eq_discreteSeries hk hN hrefl

/-- **`D_k(μ)` is finitely generated over `𝔤𝔩₂(ℂ)`** for `k ≥ 1`, since it is an irreducible
`(𝔤𝔩₂(ℂ), O(2))`-module. -/
theorem exists_lieSpan_eq_top_discreteSeries {k : ℕ} (hk : 1 ≤ k) (μ : ℂ) :
    ∃ s : Finset (discreteSeries k μ),
      LieSubmodule.lieSpan ℂ (Matrix (Fin 2) (Fin 2) ℂ) (s : Set (discreteSeries k μ)) = ⊤ :=
  (isIrreducible_discreteSeriesGKModule hk μ).exists_lieSpan_eq_top

end TauCeti
