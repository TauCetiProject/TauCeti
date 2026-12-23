/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GL2.CompactWeight.WeightSpace.Compatible
public import TauCeti.RepresentationTheory.DiscreteSeries.GL2.GKModule
public import TauCeti.RepresentationTheory.GL2.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.PrincipalSeries.GL2.GKModule
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Eigenspace.Quadratic
import TauCeti.RepresentationTheory.DiscreteSeries.GL2.Compatible
import TauCeti.RepresentationTheory.PrincipalSeries.GL2.Compatible

/-!
# The classification of irreducible admissible `(𝔤𝔩₂(ℂ), O(2))`-modules

An irreducible admissible compatible `(𝔤𝔩₂(ℂ), O(2))`-module `M` is isomorphic to a
finite-dimensional module `TauCeti.gl2FiniteGKModule n δ μ`, to an irreducible principal series
`TauCeti.principalSeriesGKModule ε δ k μ`, or to a discrete series or its limit
`TauCeti.discreteSeriesGKModule k μ`, `k ≥ 1`. An isomorphism is given as a bijective morphism of
`(𝔤𝔩₂(ℂ), O(2))`-modules. The last two cases overlap at `k = 1`, where `D₁(μ)` is the odd principal
series, and the principal series at `k` and `2 - k` are isomorphic. There are no other isomorphisms
between these modules (`TauCeti.RepresentationTheory.GL2.Classification.Isomorphism`).

## The argument

By Schur's lemma the identity matrix acts by a scalar `μ` and the Casimir operator by a scalar,
written `k (k - 2) / 4` with `re k ≥ 1`. Let `m ≥ 0` be the least nonnegative compact weight. There
is a nonzero vector `v` of weight `m` such that

* if `m = 0`, then `A v = ± v` for the reflection `A = diag(1, -1)`;
* if `m = 1`, then `A Y_c v = ± (k - 1) / 2 v`, since `(A Y_c)² = X_c Y_c` acts on the weight space
  of `1` by `((k - 1) / 2)²`;
* if `m ≥ 2`, then `Y_c v = 0`, since the weight `m - 2` does not occur; and then one may take
  `k = m`.

The vectors obtained from `v` by applying `X_c` repeatedly, normalized by the nonzero coefficients
`(k + ℓ) / 2`, and their images under `A`, then satisfy the relations of the weight vectors `v_ℓ`
of `TauCeti.CompactWeightModule k μ`, for `ℓ ≡ m mod 2` and `|ℓ| ≥ m`. This gives a nonzero map to
`M` from the principal series if `m ≤ 1` and from `D_m(μ)` if `m ≥ 2`, which is surjective, and is
bijective if its source is irreducible. The principal series is reducible only if `k = p` is an
integer `p ≥ 2` with `p ≡ m mod 2`. Then the ladder of `v` for the parameter `2 - p`, which gives
the same Casimir scalar, reaches the weight `p - 2`, where its raising coefficient vanishes, and
`X_c` maps the vector of weight `p - 2` to a vector `x` of weight `p` killed by `Y_c`. If `x ≠ 0`,
then `M` is isomorphic to `D_p(μ)`, and if `x = 0`, then the ladder stops and `M` is isomorphic to
the module `TauCeti.gl2FiniteGKModule (p - 2) δ μ` of dimension `p - 1`.

## Main results

* `TauCeti.GKModule.IsIrreducible.exists_compactWeightSpace_eq_span_singleton`,
  `TauCeti.GKModule.IsIrreducible.finrank_compactWeightSpace_le_one`: the compact weights of an
  irreducible admissible module with compact weights have multiplicity at most one.
* `TauCeti.GKModule.IsIrreducible.gl2Finite_or_principalSeries_or_discreteSeries`: the
  classification, for modules that have compact weights.
* `TauCeti.GKModule.IsCompatible.gl2Finite_or_principalSeries_or_discreteSeries`: the
  classification, for compatible modules.
* `TauCeti.GKModule.exists_bijective_principalSeriesGKModuleHom_two_sub`: the irreducible principal
  series at `k` and `2 - k` are isomorphic.
* `TauCeti.GKModule.exists_bijective_principalSeriesGKModuleHom_discreteSeriesGKModule_one`: the odd
  principal series at `k = 1` is `D₁(μ)`.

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

open CompactWeightModule

namespace GKModule

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V]
  [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V] {M : GKModule (orthogonalAd (Fin 2)) V}

/-! ### Maps out of the modules of compact weights -/

/-- Vectors `w ℓ` of weight `ℓ`, for `ℓ` in a set `S` of weights, on which `X_c` and the reflection
`A` act by the formulas of the compact weight vectors, up to the sign `(-1) ^ δ` for `A`. -/
private structure IsWeightFamily (M : GKModule (orthogonalAd (Fin 2)) V) (S : Set ℤ) (δ : ZMod 2)
    (k : ℂ) (w : ℤ → V) : Prop where
  mem {ℓ : ℤ} (hℓ : ℓ ∈ S) : w ℓ ∈ M.compactWeightSpace ℓ
  raise {ℓ : ℤ} (hℓ : ℓ ∈ S) : ⁅compactCartanX, w ℓ⁆ = ((k + ℓ) / 2) • w (ℓ + 2)
  reflect {ℓ : ℤ} (hℓ : ℓ ∈ S) :
    M.ρ (orthogonalDiagonalReflection ℝ 1) (w ℓ) = ((-1 : ℂ) ^ δ.val) • w (-ℓ)

omit [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V] [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V] in
private theorem neg_one_pow_smul_smul (n : ℕ) (v : V) :
    ((-1 : ℂ) ^ n) • ((-1 : ℂ) ^ n) • v = v := by
  rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- `Y_c` acts by the formula of the compact weight vectors, since `Y_c = A X_c A`. -/
private theorem IsWeightFamily.lower {S : Set ℤ} {δ : ZMod 2} {k : ℂ} {w : ℤ → V}
    (hw : IsWeightFamily M S δ k w) (hS : ∀ ℓ, -ℓ ∈ S ↔ ℓ ∈ S)
    (hS' : ∀ ℓ ∈ S, ℓ + 2 ∉ S → k + ℓ = 0) {ℓ : ℤ} (hℓ : ℓ ∈ S) :
    ⁅compactCartanY, w ℓ⁆ = ((k - ℓ) / 2) • w (ℓ - 2) := by
  have h₁ : w ℓ = ((-1 : ℂ) ^ δ.val) • M.ρ (orthogonalDiagonalReflection ℝ 1) (w (-ℓ)) := by
    rw [hw.reflect ((hS ℓ).2 hℓ), neg_one_pow_smul_smul, neg_neg]
  rw [h₁, lie_smul, ← ρ_orthogonalDiagonalReflection_lie_compactCartanX,
    hw.raise ((hS ℓ).2 hℓ), map_smul]
  by_cases h : -ℓ + 2 ∈ S
  · rw [hw.reflect h, smul_comm (_ / _), neg_one_pow_smul_smul]
    congr 2 <;> push_cast <;> ring
  · have h0 := hS' _ ((hS ℓ).2 hℓ) h
    push_cast at h0
    rw [Int.cast_neg, h0, sub_eq_add_neg, h0]
    simp

omit [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V] [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V] in
/-- Two linear maps agree at a vector supported on `S` when they agree at the weight vectors of
`S`. -/
private theorem eq_of_supported {k μ : ℂ} {S : Set ℤ} {f g : CompactWeightModule k μ →ₗ[ℂ] V}
    (h : ∀ ℓ ∈ S, f (weightVector k μ ℓ) = g (weightVector k μ ℓ)) {x : CompactWeightModule k μ}
    (hx : equivFinsupp k μ x ∈ Finsupp.supported ℂ ℂ S) : f x = g x :=
  LinearMap.eqOn_span (s := weightBasis k μ '' S) (by rintro _ ⟨ℓ, hℓ, rfl⟩; simpa using h ℓ hℓ)
    ((weightBasis k μ).mem_span_image.2 (weightBasis_repr (k := k) (μ := μ) ▸
      (Finsupp.mem_supported ℂ _).1 hx))

section Lift

variable {S : Set ℤ} {δ : ZMod 2} {k μ : ℂ} {w : ℤ → V}

private theorem lift_lie (h : M.HasCompactWeights) (hw : IsWeightFamily M S δ k w)
    (hS : ∀ ℓ, -ℓ ∈ S ↔ ℓ ∈ S) (hS' : ∀ ℓ ∈ S, ℓ + 2 ∉ S → k + ℓ = 0)
    (hμ : ∀ v : V, ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = μ • v) (N : Matrix (Fin 2) (Fin 2) ℂ)
    {x : CompactWeightModule k μ} (hx : equivFinsupp k μ x ∈ Finsupp.supported ℂ ℂ S) :
    (weightBasis k μ).constr ℂ w ⁅N, x⁆ = ⁅N, (weightBasis k μ).constr ℂ w x⁆ := by
  refine eq_of_supported (f := (weightBasis k μ).constr ℂ w ∘ₗ LieModule.toEnd ℂ _ _ N)
    (g := LieModule.toEnd ℂ _ _ N ∘ₗ (weightBasis k μ).constr ℂ w) (fun ℓ hℓ ↦ ?_) hx
  simp only [LinearMap.comp_apply, LieModule.toEnd_apply_apply, constr_weightVector,
    lie_weightVector, map_add, map_smul]
  conv_rhs => rw [eq_compactCoord N]
  simp only [add_lie, smul_lie, h.lie_compactCartanH (hw.mem hℓ), hw.raise hℓ, hw.lower hS hS' hℓ,
    hμ]
  module

private theorem lift_ρ (hw : IsWeightFamily M S δ k w) (hS : ∀ ℓ, -ℓ ∈ S ↔ ℓ ∈ S)
    (g : orthogonalGroup (Fin 2) ℝ)
    {x : CompactWeightModule k μ} (hx : equivFinsupp k μ x ∈ Finsupp.supported ℂ ℂ S) :
    (weightBasis k μ).constr ℂ w (((orthogonalSign g : ℂ) ^ δ.val) • orthogonalRep k μ g x) =
      M.ρ g ((weightBasis k μ).constr ℂ w x) := by
  refine eq_of_supported (f := (weightBasis k μ).constr ℂ w ∘ₗ (((orthogonalSign g : ℂ) ^ δ.val) •
    orthogonalRep k μ g)) (g := M.ρ g ∘ₗ (weightBasis k μ).constr ℂ w) (fun ℓ hℓ ↦ ?_) hx
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, constr_weightVector, map_smul,
    orthogonalRep_weightVector]
  rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup g.property with hg | hg
  · rw [orthogonalSign_of_det_eq_one hg, mem_compactWeightSpace_iff.1 (hw.mem hℓ) g hg]
    simp
  · obtain ⟨r, hr, rfl⟩ := exists_eq_mul_orthogonalDiagonalReflection hg 1
    rw [orthogonalSign_of_det_eq_neg_one hg, map_mul, mul_apply_eq_comp, hw.reflect hℓ, map_smul,
      mem_compactWeightSpace_iff.1 (hw.mem ((hS ℓ).2 hℓ)) r hr, orthogonalPhase_mul]
    simp

/-- The map from the principal series given by a family of weight vectors. -/
private theorem exists_principalSeriesHom {ε : ZMod 2} (h : M.HasCompactWeights)
    (hw : IsWeightFamily M (principalSeriesWeights ε) δ k w)
    (hμ : ∀ v : V, ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = μ • v) :
    ∃ φ : Hom (principalSeriesGKModule ε δ k μ) M, ∀ x, φ x = (weightBasis k μ).constr ℂ w x := by
  have hS := fun ℓ ↦ neg_mem_principalSeriesWeights_iff (ε := ε) (ℓ := ℓ)
  exact ⟨{ (weightBasis k μ).constr ℂ w ∘ₗ (principalSeries ε k μ).incl.toLinearMap with
    map_lie' := fun {N x} ↦ lift_lie h hw hS principalSeriesWeights_raise hμ N
      (mem_principalSeries_iff.1 x.property)
    map_ρ := fun g x ↦ (congrArg ((weightBasis k μ).constr ℂ w)
      (principalSeriesGKModule_ρ_apply_coe g x)).trans
      (lift_ρ hw hS g (mem_principalSeries_iff.1 x.property)) }, fun _ ↦ rfl⟩

/-- The map from the discrete series given by a family of weight vectors. -/
private theorem exists_discreteSeriesHom {m : ℕ} (h : M.HasCompactWeights)
    (hw : IsWeightFamily M (discreteSeriesWeights m) 0 m w)
    (hμ : ∀ v : V, ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = μ • v) :
    ∃ φ : Hom (discreteSeriesGKModule m μ) M, ∀ x, φ x = (weightBasis m μ).constr ℂ w x := by
  have hS := fun ℓ ↦ neg_mem_discreteSeriesWeights_iff (k := m) (ℓ := ℓ)
  refine ⟨{ (weightBasis m μ).constr ℂ w ∘ₗ (discreteSeries m μ).incl.toLinearMap with
    map_lie' := fun {N x} ↦ lift_lie h hw hS discreteSeriesWeights_raise hμ N
      (mem_discreteSeries_iff.1 x.property)
    map_ρ := fun g x ↦ ?_ }, fun _ ↦ rfl⟩
  refine (congrArg ((weightBasis m μ).constr ℂ w)
    (discreteSeriesGKModule_ρ_apply_coe m μ g x)).trans ?_
  refine Eq.trans ?_ (lift_ρ hw hS g (mem_discreteSeries_iff.1 x.property))
  rw [ZMod.val_zero, pow_zero, one_smul, LieSubmodule.incl_coe, Submodule.subtype_apply]

/-- The map from the finite-dimensional module given by a family of weight vectors. -/
private theorem exists_gl2FiniteHom {n : ℕ} (h : M.HasCompactWeights)
    (hw : IsWeightFamily M (gl2FiniteWeights n) δ (-(n : ℂ)) w)
    (hμ : ∀ v : V, ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = μ • v) :
    ∃ φ : Hom (gl2FiniteGKModule n δ μ) M,
      ∀ x, φ x = (weightBasis (-(n : ℂ)) μ).constr ℂ w x := by
  have hS := fun ℓ ↦ neg_mem_gl2FiniteWeights_iff (n := n) (ℓ := ℓ)
  exact ⟨{ (weightBasis (-(n : ℂ)) μ).constr ℂ w ∘ₗ (gl2FiniteModule n μ).incl.toLinearMap with
    map_lie' := fun {N x} ↦ lift_lie h hw hS gl2FiniteWeights_raise hμ N
      (mem_gl2FiniteModule_iff.1 x.property)
    map_ρ := fun g x ↦ (congrArg ((weightBasis (-(n : ℂ)) μ).constr ℂ w)
      (gl2FiniteGKModule_ρ_apply_coe g x)).trans
      (lift_ρ hw hS g (mem_gl2FiniteModule_iff.1 x.property)) }, fun _ ↦ rfl⟩

end Lift

/-! ### The ladder of a vector -/

/-- The vectors `u 0 = v`, `u (n + 1) = 2 / (k + m + 2n) X_c (u n)`. -/
private def ladder (k : ℂ) (m : ℕ) (v : V) : ℕ → V
  | 0 => v
  | n + 1 => (2 / (k + (m + 2 * n : ℕ))) • ⁅compactCartanX, ladder k m v n⁆

private theorem ladder_mem {k : ℂ} {m : ℕ} {v : V} (hv : v ∈ M.compactWeightSpace m) (n : ℕ) :
    ladder k m v n ∈ M.compactWeightSpace (m + 2 * n : ℕ) := by
  induction n with
  | zero => simpa [ladder] using hv
  | succ n ih =>
    rw [ladder, show ((m + 2 * (n + 1) : ℕ) : ℤ) = (m + 2 * n : ℕ) + 2 by push_cast; ring]
    exact Submodule.smul_mem _ _ (lie_compactCartanX_mem_compactWeightSpace ih)

/-- The family of weight vectors on the weights `|ℓ| ≥ m`, `ℓ ≡ m mod 2`, built from the ladder of
`v` and its reflection. -/
private def ladderFamily (M : GKModule (orthogonalAd (Fin 2)) V) (k : ℂ) (m : ℕ) (δ : ZMod 2)
    (v : V) (ℓ : ℤ) : V :=
  if 0 ≤ ℓ then ladder k m v ((ℓ - m) / 2).toNat else
    ((-1 : ℂ) ^ δ.val) • M.ρ (orthogonalDiagonalReflection ℝ 1)
      (ladder k m v ((-ℓ - m) / 2).toNat)

private theorem ladderFamily_natCast (k : ℂ) (m : ℕ) (δ : ZMod 2) (v : V) (n : ℕ) :
    ladderFamily M k m δ v (m + 2 * n : ℕ) = ladder k m v n := by
  rw [ladderFamily, ite_eq_left (by positivity)]
  congr
  omega

/-- The conditions under which the ladder of `v`, of weight `m`, and its reflection close up. -/
private def LadderCloses (M : GKModule (orthogonalAd (Fin 2)) V) (k : ℂ) (m : ℕ) (δ : ZMod 2)
    (v : V) : Prop :=
  (m = 0 ∧ M.ρ (orthogonalDiagonalReflection ℝ 1) v = ((-1 : ℂ) ^ δ.val) • v) ∨
  (m = 1 ∧ M.ρ (orthogonalDiagonalReflection ℝ 1) ⁅compactCartanY, v⁆ =
    ((-1 : ℂ) ^ δ.val) • ((k - 1) / 2) • v) ∨
  (1 ≤ m ∧ k = m ∧ ⁅compactCartanY, v⁆ = 0)

omit [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V] [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V] in
private theorem neg_one_pow_val_add_one_smul (δ : ZMod 2) (v : V) :
    ((-1 : ℂ) ^ (δ + 1).val) • v = -(((-1 : ℂ) ^ δ.val) • v) := by
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) δ with rfl | rfl
  · simp [ZMod.val_one]
  · simp [show (1 + 1 : ZMod 2) = 0 from rfl, ZMod.val_one]

/-- The parameters `k` and `2 - k` give the same Casimir scalar, and a ladder from a weight `m ≤ 1`
that closes for one of them closes for the other. For `m = 1` the sign changes, since the
eigenvalue `(k - 1) / 2` of `A Y_c` does. -/
private theorem LadderCloses.two_sub {k : ℂ} {m : ℕ} {δ : ZMod 2} {v : V}
    (h : LadderCloses M k m δ v) (hm : m ≤ 1) : LadderCloses M (2 - k) m (δ + m) v := by
  obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h1, rfl, h⟩ := h
  · exact .inl ⟨rfl, by simpa using h⟩
  · refine .inr (.inl ⟨rfl, ?_⟩)
    rw [h, Nat.cast_one, neg_one_pow_val_add_one_smul, ← smul_neg, ← neg_smul]
    congr 2
    ring
  · obtain rfl : m = 1 := by omega
    refine .inr (.inl ⟨rfl, ?_⟩)
    rw [h, map_zero, Nat.cast_one, show ((2 : ℂ) - (1 : ℕ) - 1) / 2 = 0 by norm_num,
      zero_smul, smul_zero]

private theorem ladderFamily_neg_natCast {k : ℂ} {m : ℕ} {δ : ZMod 2} {v : V}
    (hclose : LadderCloses M k m δ v) (n : ℕ) : ladderFamily M k m δ v (-(m + 2 * n : ℕ)) =
      ((-1 : ℂ) ^ δ.val) • M.ρ (orthogonalDiagonalReflection ℝ 1) (ladder k m v n) := by
  rcases Nat.eq_zero_or_pos (m + 2 * n) with h0 | h0
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    obtain ⟨-, h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ := hclose
    · simpa [ladder, h1, neg_one_pow_smul_smul] using ladderFamily_natCast (M := M) k 0 δ v 0
    all_goals omega
  · rw [ladderFamily, ite_eq_right (by omega)]
    congr
    omega

omit [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V] in
private theorem lie_compactCartanX_ladder {k : ℂ} {m : ℕ} (v : V) {n : ℕ}
    (hk : k + (m + 2 * n : ℕ) ≠ 0) : ⁅compactCartanX, ladder k m v n⁆ =
      ((k + (m + 2 * n : ℕ)) / 2) • ladder k m v (n + 1) := by
  rw [ladder, smul_smul, div_mul_div_cancel₀ two_ne_zero, div_self hk, one_smul]

private theorem lie_compactCartanY_ladder_succ (h : M.HasCompactWeights) {k : ℂ}
    (hc : ∀ v : V, gl2Casimir V v = (k * (k - 2) / 4) • v) {m : ℕ} {v : V}
    (hv : v ∈ M.compactWeightSpace m) {n : ℕ} (hk : k + (m + 2 * n : ℕ) ≠ 0) :
    ⁅compactCartanY, ladder k m v (n + 1)⁆ =
      ((k - (m + 2 * n : ℕ) - 2) / 2) • ladder k m v n := by
  rw [ladder, lie_smul, h.lie_compactCartanY_lie_compactCartanX (hc _) (ladder_mem hv n),
    smul_smul]
  congr 1
  push_cast at hk ⊢
  field_simp
  ring

/-- The family of a ladder that closes satisfies the relations of the compact weight vectors, on a
symmetric set `S` of weights on which the raising relation holds along the ladder. -/
private theorem isWeightFamily_ladderFamily_of_subset (h : M.HasCompactWeights) {k : ℂ}
    (hc : ∀ v : V, gl2Casimir V v = (k * (k - 2) / 4) • v) {m : ℕ} {δ : ZMod 2} {v : V}
    (hv : v ∈ M.compactWeightSpace m) {S : Set ℤ} (hS : S ⊆ discreteSeriesWeights m)
    (hSneg : ∀ ℓ, -ℓ ∈ S ↔ ℓ ∈ S)
    (hX : ∀ n : ℕ, ((m + 2 * n : ℕ) : ℤ) ∈ S → ⁅compactCartanX, ladder k m v n⁆ =
      ((k + (m + 2 * n : ℕ)) / 2) • ladder k m v (n + 1))
    (hk : ∀ n : ℕ, ((m + 2 * (n + 1) : ℕ) : ℤ) ∈ S → k + (m + 2 * n : ℕ) ≠ 0)
    (hclose : LadderCloses M k m δ v) :
    IsWeightFamily M S δ k (ladderFamily M k m δ v) := by
  have hneg := ladderFamily_neg_natCast hclose
  refine ⟨fun {ℓ} hℓ ↦ ?_, fun {ℓ} hℓ ↦ ?_, fun {ℓ} hℓ ↦ ?_⟩
  · obtain ⟨n, rfl | rfl⟩ := exists_eq_of_mem_discreteSeriesWeights (hS hℓ)
    · rw [ladderFamily_natCast]
      exact ladder_mem hv n
    · rw [hneg]
      exact Submodule.smul_mem _ _
        (ρ_orthogonalDiagonalReflection_mem_compactWeightSpace (ladder_mem hv n))
  · obtain ⟨n, rfl | rfl⟩ := exists_eq_of_mem_discreteSeriesWeights (hS hℓ)
    · have hs : ((m + 2 * n : ℕ) : ℤ) + 2 = (m + 2 * (n + 1) : ℕ) := by push_cast; ring
      rw [ladderFamily_natCast, hX n hℓ, hs, ladderFamily_natCast]
      norm_cast
    -- On the negative ray `X_c A u = A Y_c u`.
    rw [hSneg] at hℓ
    rw [hneg, lie_smul, ← ρ_orthogonalDiagonalReflection_lie_compactCartanY]
    cases n with
    | succ n =>
      have hs : -((m + 2 * (n + 1) : ℕ) : ℤ) + 2 = -(m + 2 * n : ℕ) := by push_cast; ring
      rw [lie_compactCartanY_ladder_succ h hc hv (hk n hℓ), hs, hneg, map_smul, smul_comm]
      congr 2
      push_cast
      ring
    | zero =>
      obtain ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨-, rfl, h2⟩ := hclose
      · have h2 := hX 0 hℓ
        have h3 := ladderFamily_natCast (M := M) k 0 δ v 1
        simp only [ladder, mul_zero, add_zero, Nat.cast_zero, neg_zero,
          Int.cast_zero, zero_add, ρ_orthogonalDiagonalReflection_lie_compactCartanY, h1, lie_smul,
          neg_one_pow_smul_smul] at h2 h3 ⊢
        rw [h2]
        congr 1
        exact h3.symm
      · have h3 := ladderFamily_natCast (M := M) k 1 δ v 0
        simp only [ladder, h1, neg_one_pow_smul_smul, mul_zero, add_zero, Nat.cast_one,
          Int.cast_neg, Int.cast_one] at h3 ⊢
        rw [show (-1 + 2 : ℤ) = 1 by norm_num, h3, sub_eq_add_neg]
      · simp [ladder, h2]
  · obtain ⟨n, rfl | rfl⟩ := exists_eq_of_mem_discreteSeriesWeights (hS hℓ)
    · rw [hneg, neg_one_pow_smul_smul, ladderFamily_natCast]
    · rw [hneg, neg_neg, map_smul, ρ_orthogonalDiagonalReflection_ρ_orthogonalDiagonalReflection,
        ladderFamily_natCast]

/-- The family of a ladder that closes satisfies the relations of the compact weight vectors on all
weights `|ℓ| ≥ m`, `ℓ ≡ m mod 2`, when no raising coefficient vanishes. -/
private theorem isWeightFamily_ladderFamily (h : M.HasCompactWeights) {k : ℂ}
    (hc : ∀ v : V, gl2Casimir V v = (k * (k - 2) / 4) • v) {m : ℕ} {δ : ZMod 2} {v : V}
    (hv : v ∈ M.compactWeightSpace m) (hk : ∀ n : ℕ, k + (m + 2 * n : ℕ) ≠ 0)
    (hclose : LadderCloses M k m δ v) :
    IsWeightFamily M (discreteSeriesWeights m) δ k (ladderFamily M k m δ v) :=
  isWeightFamily_ladderFamily_of_subset h hc hv subset_rfl
    (fun _ ↦ neg_mem_discreteSeriesWeights_iff) (fun n _ ↦ lie_compactCartanX_ladder v (hk n))
    (fun n _ ↦ hk n) hclose

/-! ### Finding a ladder that closes -/

/-- A root `k` of `k (k - 2) / 4 = c` with real part at least `1`. -/
private theorem exists_root (c : ℂ) : ∃ k : ℂ, k * (k - 2) / 4 = c ∧ 1 ≤ k.re := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (4 * c + 1) two_pos
  rcases le_total 0 s.re with h | h
  · exact ⟨1 + s, by linear_combination hs / 4, by simpa using h⟩
  · exact ⟨1 - s, by linear_combination hs / 4, by simpa using h⟩

/-- The least nonnegative weight of a nonzero module with compact weights. -/
private theorem exists_least_weight [Nontrivial V] (h : M.HasCompactWeights) :
    ∃ m : ℕ, M.compactWeightSpace m ≠ ⊥ ∧ ∀ j < m, M.compactWeightSpace (j : ℕ) = ⊥ := by
  classical
  have hex : ∃ m : ℕ, M.compactWeightSpace m ≠ ⊥ := by
    by_contra! hall
    have hall' (ℓ : ℤ) : M.compactWeightSpace ℓ = ⊥ := by
      obtain ⟨n, rfl | rfl⟩ := ℓ.eq_nat_or_neg
      · exact hall n
      · refine (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_
        have := ρ_orthogonalDiagonalReflection_mem_compactWeightSpace hv
        rw [neg_neg, hall, Submodule.mem_bot] at this
        rw [← M.ρ_orthogonalDiagonalReflection_ρ_orthogonalDiagonalReflection v, this, map_zero]
    have := h.iSup_compactWeightSpace_eq_top
    simp [hall'] at this
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ not_not.1 (Nat.find_min hex hj)⟩

/-- The reflection `A` acts on the weight space of `0` with eigenvalues `±1`. -/
private theorem exists_ladderCloses_zero (k : ℂ) {v : V} (hv : v ∈ M.compactWeightSpace (0 : ℕ))
    (hv0 : v ≠ 0) :
    ∃ (δ : ZMod 2) (w : V), w ≠ 0 ∧ w ∈ M.compactWeightSpace (0 : ℕ) ∧ LadderCloses M k 0 δ w := by
  have hAv := ρ_orthogonalDiagonalReflection_mem_compactWeightSpace hv
  rw [Nat.cast_zero, neg_zero] at hAv
  obtain ⟨w, hw, hw0, h | h⟩ := Module.End.exists_eigenvector_of_apply_apply_eq_sq_smul (c := 1)
    (by rw [ρ_orthogonalDiagonalReflection_ρ_orthogonalDiagonalReflection, one_pow, one_smul])
    hv hAv hv0
  · exact ⟨0, w, hw0, hw, .inl ⟨rfl, by simpa using h⟩⟩
  · exact ⟨1, w, hw0, hw, .inl ⟨rfl, by simpa [ZMod.val_one] using h⟩⟩

/-- `A Y_c` acts on the weight space of `1` with square `((k - 1) / 2) ^ 2`, hence has an
eigenvector there for `(k - 1) / 2` or `-(k - 1) / 2`. -/
private theorem exists_ladderCloses_one (h : M.HasCompactWeights) {k : ℂ}
    (hc : ∀ v : V, gl2Casimir V v = (k * (k - 2) / 4) • v) {v : V}
    (hv : v ∈ M.compactWeightSpace (1 : ℕ)) (hv0 : v ≠ 0) :
    ∃ (δ : ZMod 2) (w : V), w ≠ 0 ∧ w ∈ M.compactWeightSpace (1 : ℕ) ∧ LadderCloses M k 1 δ w := by
  let T := M.ρ (orthogonalDiagonalReflection ℝ 1) ∘ₗ
    LieModule.toEnd ℂ (Matrix (Fin 2) (Fin 2) ℂ) V compactCartanY
  have hT_apply (x : V) : T x = M.ρ (orthogonalDiagonalReflection ℝ 1) ⁅compactCartanY, x⁆ := by
    simp only [T, LinearMap.comp_apply, LieModule.toEnd_apply_apply]
  have hT : T (T v) = ((k - 1) / 2) ^ 2 • v := by
    rw [hT_apply, hT_apply, ρ_orthogonalDiagonalReflection_lie_compactCartanY,
      ρ_orthogonalDiagonalReflection_ρ_orthogonalDiagonalReflection,
      h.lie_compactCartanX_lie_compactCartanY (hc _) hv]
    congr 1
    push_cast
    ring
  have hTv : T v ∈ M.compactWeightSpace (1 : ℕ) := by
    have := ρ_orthogonalDiagonalReflection_mem_compactWeightSpace
      (lie_compactCartanY_mem_compactWeightSpace hv)
    rwa [Nat.cast_one, show -((1 : ℤ) - 2) = 1 by norm_num] at this
  obtain ⟨w, hw, hw0, h | h⟩ :=
    Module.End.exists_eigenvector_of_apply_apply_eq_sq_smul hT hv hTv hv0
  · refine ⟨0, w, hw0, hw, .inr (.inl ⟨rfl, ?_⟩)⟩
    rw [← hT_apply, h, ZMod.val_zero, pow_zero, one_smul]
  · refine ⟨1, w, hw0, hw, .inr (.inl ⟨rfl, ?_⟩)⟩
    rw [← hT_apply, h, ZMod.val_one, pow_one, neg_one_smul]

/-- **Every nonzero module with compact weights and a Casimir scalar contains a ladder that
closes.** The parameter `k` has `k (k - 2) / 4` equal to the Casimir scalar and real part at least
`1`, so no raising coefficient of the ladder vanishes. -/
private theorem exists_ladderCloses [Nontrivial V] (h : M.HasCompactWeights) {c : ℂ}
    (hc : ∀ v : V, gl2Casimir V v = c • v) :
    ∃ (k : ℂ) (m : ℕ) (δ : ZMod 2) (v : V), k * (k - 2) / 4 = c ∧ 1 ≤ k.re ∧ v ≠ 0 ∧
      v ∈ M.compactWeightSpace m ∧ LadderCloses M k m δ v ∧
        (m ≤ 1 ∨ δ = 0 ∧ k = m ∧ ⁅compactCartanY, v⁆ = 0) := by
  obtain ⟨m, hm, hmin⟩ := exists_least_weight h
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm
  obtain ⟨k, hk, hk1⟩ := exists_root c
  subst hk
  obtain rfl | rfl | hm2 : m = 0 ∨ m = 1 ∨ 2 ≤ m := by omega
  · obtain ⟨δ, w, hw0, hw, h1⟩ := exists_ladderCloses_zero k hv hv0
    exact ⟨k, 0, δ, w, rfl, hk1, hw0, hw, h1, .inl zero_le_one⟩
  · obtain ⟨δ, w, hw0, hw, h1⟩ := exists_ladderCloses_one h hc hv hv0
    exact ⟨k, 1, δ, w, rfl, hk1, hw0, hw, h1, .inl le_rfl⟩
  · -- The weight `m - 2` does not occur, so `Y_c v = 0`.
    have hY : ⁅compactCartanY, v⁆ = 0 := by
      have := lie_compactCartanY_mem_compactWeightSpace hv
      rwa [show (m : ℤ) - 2 = (m - 2 : ℕ) by omega, hmin _ (by omega), Submodule.mem_bot] at this
    have hkm : (m : ℂ) * (m - 2) / 4 = k * (k - 2) / 4 := by
      have := h.lie_compactCartanX_lie_compactCartanY (hc v) hv
      rw [hY, lie_zero, eq_comm, smul_eq_zero_iff_left hv0] at this
      push_cast at this
      linear_combination -this
    refine ⟨m, m, 0, v, hkm, ?_, hv0, hv, .inr (.inr ⟨by omega, rfl, hY⟩), .inr ⟨rfl, rfl, hY⟩⟩
    rw [natCast_re]
    exact_mod_cast (by omega : 1 ≤ m)

/-! ### The classification -/

omit [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V] [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V] in
/-- The image of a surjective map out of vectors supported on `S` is spanned by the family. -/
private theorem span_image_eq_top {k μ : ℂ} {S : Set ℤ} {w : ℤ → V}
    (hsurj : ∀ y : V, ∃ x : CompactWeightModule k μ,
      equivFinsupp k μ x ∈ Finsupp.supported ℂ ℂ S ∧ (weightBasis k μ).constr ℂ w x = y) :
    Submodule.span ℂ (w '' S) = ⊤ := by
  have hmap : (Submodule.span ℂ (weightBasis k μ '' S)).map ((weightBasis k μ).constr ℂ w) =
      Submodule.span ℂ (w '' S) := by
    rw [Submodule.map_span, Set.image_image]
    simp only [weightBasis_apply, constr_weightVector]
  refine eq_top_iff.2 fun y _ ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hsurj y
  exact hmap ▸ Submodule.mem_map_of_mem
    ((weightBasis k μ).mem_span_image.2 (weightBasis_repr (k := k) (μ := μ) ▸
      (Finsupp.mem_supported ℂ _).1 hx))

section Classification

variable {k μ : ℂ} {m : ℕ} {δ : ZMod 2} {v : V}

/-- A ladder that closes at a weight `m ≤ 1` gives a map from the principal series onto an
irreducible module. -/
private theorem exists_surjective_principalSeriesHom (hM : M.IsIrreducible)
    (h : M.HasCompactWeights) (hμ : ∀ v : V, ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = μ • v)
    (hm : m ≤ 1) (hv0 : v ≠ 0)
    (hw : IsWeightFamily M (discreteSeriesWeights m) δ k (ladderFamily M k m δ v)) :
    ∃ φ : Hom (principalSeriesGKModule (m : ZMod 2) δ k μ) M, Function.Surjective φ ∧
      Submodule.span ℂ (ladderFamily M k m δ v '' discreteSeriesWeights m) = ⊤ := by
  have hS := principalSeriesWeights_natCast_eq_discreteSeriesWeights hm
  rw [← hS] at hw
  obtain ⟨φ, hφ⟩ := exists_principalSeriesHom h hw hμ
  have hmem : (m : ℤ) ∈ principalSeriesWeights (m : ZMod 2) := by simp
  have hne : φ ⟨weightVector k μ m, weightVector_mem_principalSeries hmem⟩ ≠ 0 := by
    rw [hφ, constr_weightVector]
    simpa [ladder] using (ladderFamily_natCast (M := M) k m δ v 0).trans_ne hv0
  have hsurj := hM.surjective_of_ne_zero φ hne
  refine ⟨φ, hsurj, span_image_eq_top (k := k) (μ := μ) fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨x, hS ▸ mem_principalSeries_iff.1 x.property, (hφ x).symm⟩

/-- A vector of weight `m ≥ 1` killed by `Y_c` gives an isomorphism from the discrete series, or its
limit, onto an irreducible module. -/
private theorem exists_bijective_discreteSeriesHom (hM : M.IsIrreducible)
    (h : M.HasCompactWeights) (hμ : ∀ v : V, ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = μ • v)
    (hm : 1 ≤ m) (hv0 : v ≠ 0)
    (hw : IsWeightFamily M (discreteSeriesWeights m) 0 m (ladderFamily M m m 0 v)) :
    ∃ φ : Hom (discreteSeriesGKModule m μ) M, Function.Bijective φ ∧
      Submodule.span ℂ (ladderFamily M m m 0 v '' discreteSeriesWeights m) = ⊤ := by
  obtain ⟨φ, hφ⟩ := exists_discreteSeriesHom h hw hμ
  have hmem : (m : ℤ) ∈ discreteSeriesWeights m := by simp
  have hne : φ ⟨weightVector m μ m, weightVector_mem_discreteSeries hmem⟩ ≠ 0 := by
    rw [hφ, constr_weightVector]
    simpa [ladder] using (ladderFamily_natCast (M := M) m m 0 v 0).trans_ne hv0
  have hsurj := hM.surjective_of_ne_zero φ hne
  refine ⟨φ, ⟨(isIrreducible_discreteSeriesGKModule hm μ).injective_of_ne_zero φ hne, hsurj⟩,
    span_image_eq_top (k := m) (μ := μ) fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact ⟨x, mem_discreteSeries_iff.1 x.property, (hφ x).symm⟩

/-- A ladder that closes at a weight `m ≤ 1` for the parameter of an irreducible principal series
gives an isomorphism from it onto an irreducible module. -/
private theorem exists_bijective_principalSeriesHom (hM : M.IsIrreducible)
    (h : M.HasCompactWeights) (hμ : ∀ v : V, ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = μ • v)
    (hc : ∀ v : V, gl2Casimir V v = (k * (k - 2) / 4) • v) (hm : m ≤ 1)
    (hv : v ∈ M.compactWeightSpace m) (hv0 : v ≠ 0) (hclose : LadderCloses M k m δ v)
    (hirr : (principalSeriesGKModule (m : ZMod 2) δ k μ).IsIrreducible) :
    ∃ φ : Hom (principalSeriesGKModule (m : ZMod 2) δ k μ) M, Function.Bijective φ := by
  have hk (n : ℕ) : k + (m + 2 * n : ℕ) ≠ 0 := fun h0 ↦ by
    have := isIrreducible_principalSeriesGKModule_iff.1 hirr (-(m + 2 * n : ℕ))
      (mem_principalSeriesWeights.1 (mem_principalSeriesWeights_of_two_dvd_sub (ℓ := m) (by simp)
        ⟨-m - n, by push_cast; ring⟩))
      (by push_cast at h0 ⊢; linear_combination h0)
    omega
  obtain ⟨φ, hφ, -⟩ := exists_surjective_principalSeriesHom hM h hμ hm hv0
    (isWeightFamily_ladderFamily h hc hv hk hclose)
  obtain ⟨x, rfl⟩ := hφ v
  exact ⟨φ, hirr.injective_of_ne_zero φ hv0, hφ⟩

/-- A ladder with parameter `k = -(m + 2N)` that closes and stops at the weight `m + 2N` gives an
isomorphism from the finite-dimensional module of highest weight `m + 2N` onto an irreducible
module. -/
private theorem exists_bijective_gl2FiniteHom {N : ℕ} (hM : M.IsIrreducible)
    (h : M.HasCompactWeights) (hμ : ∀ v : V, ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = μ • v)
    (hk : k = -(m + 2 * N : ℕ)) (hc : ∀ v : V, gl2Casimir V v = (k * (k - 2) / 4) • v)
    (hm : m ≤ 1) (hv : v ∈ M.compactWeightSpace m) (hv0 : v ≠ 0) (hclose : LadderCloses M k m δ v)
    (hN : ⁅compactCartanX, ladder k m v N⁆ = 0) :
    ∃ φ : Hom (gl2FiniteGKModule (m + 2 * N) δ μ) M, Function.Bijective φ := by
  subst hk
  have hne {n : ℕ} (hn : n < N) : -((m + 2 * N : ℕ) : ℂ) + (m + 2 * n : ℕ) ≠ 0 := fun h0 ↦ by
    have : -((m + 2 * N : ℕ) : ℤ) + (m + 2 * n : ℕ) = 0 := by exact_mod_cast h0
    omega
  have hle {n : ℕ} (hn : ((m + 2 * n : ℕ) : ℤ) ∈ gl2FiniteWeights (m + 2 * N)) : n ≤ N := by
    have := (abs_le.1 (mem_gl2FiniteWeights.1 hn).1).2
    omega
  have hw : IsWeightFamily M (gl2FiniteWeights (m + 2 * N)) δ (-((m + 2 * N : ℕ) : ℂ))
      (ladderFamily M (-((m + 2 * N : ℕ) : ℂ)) m δ v) := by
    refine isWeightFamily_ladderFamily_of_subset h hc hv (fun ℓ hℓ ↦ ?_)
      (fun _ ↦ neg_mem_gl2FiniteWeights_iff) (fun n hn ↦ ?_) (fun n hn ↦ hne (hle hn)) hclose
    · rw [mem_gl2FiniteWeights] at hℓ
      rw [mem_discreteSeriesWeights]
      rcases abs_cases ℓ with h' | h' <;> push_cast at hℓ <;> omega
    · obtain hn | rfl := (hle hn).lt_or_eq
      · exact lie_compactCartanX_ladder v (hne hn)
      · rw [hN, neg_add_cancel, zero_div, zero_smul]
  obtain ⟨φ, hφ⟩ := exists_gl2FiniteHom h hw hμ
  have hmem : (m : ℤ) ∈ gl2FiniteWeights (m + 2 * N) := by
    rw [mem_gl2FiniteWeights, abs_of_nonneg (by omega)]
    omega
  have hne : φ ⟨weightVector _ μ m, weightVector_mem_gl2FiniteModule hmem⟩ ≠ 0 := by
    rw [hφ, constr_weightVector]
    simpa [ladder] using
      (ladderFamily_natCast (M := M) (-((m + 2 * N : ℕ) : ℂ)) m δ v 0).trans_ne hv0
  exact ⟨φ, (isIrreducible_gl2FiniteGKModule _ δ μ).injective_of_ne_zero φ hne,
    hM.surjective_of_ne_zero φ hne⟩

/-- **The setup of the classification.** An irreducible admissible module with compact weights has
a central scalar `μ`, a Casimir scalar `k (k - 2) / 4` with `1 ≤ re k`, and a ladder of parameter
`k` from a vector of weight `m` whose family of weight vectors spans the module. The family is the
image of a surjection from the principal series when `m ≤ 1`, and of an isomorphism from `D_m(μ)`
otherwise. -/
private theorem IsIrreducible.exists_ladder (hM : M.IsIrreducible)
    (hadm : M.ρ.HasFiniteMultiplicities) (h : M.HasCompactWeights) :
    ∃ (μ k : ℂ) (m : ℕ) (δ : ZMod 2) (v : V),
      (∀ v : V, ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ = μ • v) ∧
      (∀ v : V, gl2Casimir V v = (k * (k - 2) / 4) • v) ∧ 1 ≤ k.re ∧
      v ≠ 0 ∧ v ∈ M.compactWeightSpace m ∧
      IsWeightFamily M (discreteSeriesWeights m) δ k (ladderFamily M k m δ v) ∧
      Submodule.span ℂ (ladderFamily M k m δ v '' discreteSeriesWeights m) = ⊤ ∧
      ((m ≤ 1 ∧ LadderCloses M k m δ v ∧ ∃ φ : Hom (principalSeriesGKModule (m : ZMod 2) δ k μ) M,
          Function.Surjective φ) ∨
        1 ≤ m ∧ ∃ φ : Hom (discreteSeriesGKModule m μ) M, Function.Bijective φ) := by
  have := hM.nontrivial
  obtain ⟨μ, hμ⟩ := hM.exists_one_lie_eq_smul hadm
  obtain ⟨c, hc⟩ := hM.exists_gl2Casimir_eq_smul hadm
  obtain ⟨k, m, δ, v, rfl, hk, hv0, hv, hclose, hcases⟩ := exists_ladderCloses h hc
  have hk' (n : ℕ) : k + n ≠ 0 :=
    ne_zero_of_re_pos (by rw [add_re, natCast_re]; linarith [n.cast_nonneg (α := ℝ)])
  have hw := isWeightFamily_ladderFamily h hc hv (fun n ↦ hk' _) hclose
  rcases hcases with hm | ⟨rfl, rfl, -⟩
  · obtain ⟨φ, hφ, hspan⟩ := exists_surjective_principalSeriesHom hM h hμ hm hv0 hw
    exact ⟨μ, k, m, δ, v, hμ, hc, hk, hv0, hv, hw, hspan, .inl ⟨hm, hclose, φ, hφ⟩⟩
  · have hm : 1 ≤ m := by exact_mod_cast natCast_re m ▸ hk
    obtain ⟨φ, hφ, hspan⟩ := exists_bijective_discreteSeriesHom hM h hμ hm hv0 hw
    exact ⟨μ, m, m, 0, v, hμ, hc, hk, hv0, hv, hw, hspan, .inr ⟨hm, φ, hφ⟩⟩

end Classification

/-- **Classification of the irreducible admissible `(𝔤𝔩₂(ℂ), O(2))`-modules** that have compact
weights: such a module is isomorphic to a finite-dimensional module
`TauCeti.gl2FiniteGKModule n δ μ`, to an irreducible principal series, or to `D_k(μ)` for some
`k ≥ 1`. -/
theorem IsIrreducible.gl2Finite_or_principalSeries_or_discreteSeries
    (hM : M.IsIrreducible) (hadm : M.ρ.HasFiniteMultiplicities) (h : M.HasCompactWeights) :
    (∃ (n : ℕ) (δ : ZMod 2) (μ : ℂ), ∃ φ : Hom (gl2FiniteGKModule n δ μ) M, Function.Bijective φ) ∨
      (∃ (ε δ : ZMod 2) (k μ : ℂ), (principalSeriesGKModule ε δ k μ).IsIrreducible ∧
        ∃ φ : Hom (principalSeriesGKModule ε δ k μ) M, Function.Bijective φ) ∨
      ∃ (k : ℕ) (μ : ℂ), 1 ≤ k ∧
        ∃ φ : Hom (discreteSeriesGKModule k μ) M, Function.Bijective φ := by
  obtain ⟨μ, k, m, δ, v, hμ, hc, hk, hv0, hv, -, -, ⟨hm, hclose, φ, hφ⟩ | ⟨hm, φ, hφ⟩⟩ :=
    hM.exists_ladder hadm h
  swap
  · exact .inr (.inr ⟨m, μ, hm, φ, hφ⟩)
  by_cases hirr : (principalSeriesGKModule (m : ZMod 2) δ k μ).IsIrreducible
  · exact .inr (.inl ⟨m, δ, k, μ, hirr,
      exists_bijective_principalSeriesHom hM h hμ hc hm hv hv0 hclose hirr⟩)
  -- Otherwise `k = p ≥ 2` is an integer of the parity of `m`.
  obtain ⟨p, rfl, hp, hpm⟩ : ∃ p : ℕ, k = p ∧ 2 ≤ p ∧ p % 2 = m % 2 := by
    rw [isIrreducible_principalSeriesGKModule_iff] at hirr
    push Not at hirr
    obtain ⟨j, hj, rfl, hj1⟩ := hirr
    rw [intCast_re] at hk
    have hj0 : 1 ≤ j := by exact_mod_cast hk
    rw [← Int.cast_natCast (R := ZMod 2), ZMod.intCast_eq_intCast_iff'] at hj
    push_cast at hj
    exact ⟨j.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)], by omega, by omega⟩
  -- The parameter `2 - p = -(p - 2)` has the same Casimir scalar. Its ladder reaches the weight
  -- `p - 2` at step `N`, and `X_c` maps this step to a vector `x` of weight `p` killed by `Y_c`.
  obtain ⟨N, rfl⟩ : ∃ N, p = m + 2 * N + 2 := ⟨(p - 2 - m) / 2, by omega⟩
  replace hclose := hclose.two_sub hm
  rw [show (2 : ℂ) - (m + 2 * N + 2 : ℕ) = -(m + 2 * N : ℕ) by push_cast; ring] at hclose
  have hc' (v : V) : gl2Casimir V v =
      (-((m + 2 * N : ℕ) : ℂ) * (-(m + 2 * N : ℕ) - 2) / 4) • v := by
    rw [hc]
    congr 1
    push_cast
    ring
  by_cases hN : ⁅compactCartanX, ladder (-((m + 2 * N : ℕ) : ℂ)) m v N⁆ = 0
  · exact .inl ⟨_, _, μ, exists_bijective_gl2FiniteHom hM h hμ rfl hc' hm hv hv0 hclose hN⟩
  have hx := ladder_mem (k := -((m + 2 * N : ℕ) : ℂ)) hv N
  have hY := h.lie_compactCartanY_lie_compactCartanX (hc' _) hx
  rw [Int.cast_natCast, neg_add_cancel, zero_mul, zero_div, zero_smul] at hY
  have hw := isWeightFamily_ladderFamily (δ := 0) (m := m + 2 * N + 2) h hc
    (by simpa using lie_compactCartanX_mem_compactWeightSpace hx)
    (fun n ↦ by exact_mod_cast (by omega : m + 2 * N + 2 + (m + 2 * N + 2 + 2 * n) ≠ 0))
    (.inr (.inr ⟨by omega, rfl, hY⟩))
  obtain ⟨φ, hφ, -⟩ := exists_bijective_discreteSeriesHom hM h hμ (by omega) hN hw
  exact .inr (.inr ⟨_, μ, by omega, φ, hφ⟩)

/-- **The compact weights of an irreducible admissible `(𝔤𝔩₂(ℂ), O(2))`-module that has compact
weights have multiplicity at most one**: each compact weight space is spanned by one vector. -/
theorem IsIrreducible.exists_compactWeightSpace_eq_span_singleton
    (hM : M.IsIrreducible) (hadm : M.ρ.HasFiniteMultiplicities) (h : M.HasCompactWeights) (ℓ : ℤ) :
    ∃ u : V, M.compactWeightSpace ℓ = ℂ ∙ u := by
  obtain ⟨-, k, m, δ, v, -, -, -, -, -, hw, hspan, -⟩ := hM.exists_ladder hadm h
  set w := ladderFamily M k m δ v
  obtain ⟨u, hu, hwu⟩ : ∃ u ∈ M.compactWeightSpace ℓ, ℓ ∈ discreteSeriesWeights m → w ℓ = u := by
    by_cases hℓ : ℓ ∈ discreteSeriesWeights m
    · exact ⟨w ℓ, hw.mem hℓ, fun _ ↦ rfl⟩
    · exact ⟨0, zero_mem _, fun h ↦ absurd h hℓ⟩
  have hle : (⊤ : Submodule ℂ V) ≤ (ℂ ∙ u) ⊔ ⨆ (j) (_ : j ≠ ℓ), M.compactWeightSpace j := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    rcases eq_or_ne j ℓ with rfl | hjℓ
    · exact Submodule.mem_sup_left (hwu hj ▸ Submodule.mem_span_singleton_self _)
    · exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem j
        (Submodule.mem_iSup_of_mem hjℓ (hw.mem hj)))
  have huℓ : (ℂ ∙ u) ≤ M.compactWeightSpace ℓ := (Submodule.span_singleton_le_iff_mem _ _).2 hu
  refine ⟨u, le_antisymm (fun x hx ↦ ?_) huℓ⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hle (Submodule.mem_top (x := x)))
  have hbℓ : b ∈ M.compactWeightSpace ℓ := by simpa using sub_mem hx (huℓ ha)
  rwa [Submodule.disjoint_def.1 (M.iSupIndep_compactWeightSpace ℓ) b hbℓ hb, add_zero]

/-- The compact weight spaces of an irreducible admissible `(𝔤𝔩₂(ℂ), O(2))`-module that has compact
weights are at most one-dimensional. -/
theorem IsIrreducible.finrank_compactWeightSpace_le_one
    (hM : M.IsIrreducible) (hadm : M.ρ.HasFiniteMultiplicities) (h : M.HasCompactWeights) (ℓ : ℤ) :
    Module.finrank ℂ (M.compactWeightSpace ℓ) ≤ 1 := by
  obtain ⟨u, hu⟩ := hM.exists_compactWeightSpace_eq_span_singleton hadm h ℓ
  rw [hu]
  exact (finrank_span_le_card {u}).trans (by simp)

/-! ### The principal series at `k` and `2 - k` -/

/-- The weight vector `v_ℓ` of the principal series has compact weight `ℓ`. -/
theorem weightVector_mem_compactWeightSpace_principalSeriesGKModule {ε δ : ZMod 2} {k μ : ℂ} {ℓ : ℤ}
    (hℓ : ℓ ∈ principalSeriesWeights ε) :
    (⟨weightVector k μ ℓ, weightVector_mem_principalSeries hℓ⟩ : principalSeries ε k μ) ∈
      (principalSeriesGKModule ε δ k μ).compactWeightSpace ℓ := by
  refine mem_compactWeightSpace_iff.2 fun g hg ↦ Subtype.ext ?_
  rw [principalSeriesGKModule_ρ_apply_coe, orthogonalSign_of_det_eq_one hg,
    orthogonalRep_weightVector, orthogonalSign_of_det_eq_one hg]
  simp

/-- The weight vector `v_ℓ` of `D_k(μ)` has compact weight `ℓ`. -/
theorem weightVector_mem_compactWeightSpace_discreteSeriesGKModule {k : ℕ} {μ : ℂ} {ℓ : ℤ}
    (hℓ : ℓ ∈ discreteSeriesWeights k) :
    (⟨weightVector (k : ℂ) μ ℓ, weightVector_mem_discreteSeries hℓ⟩ : discreteSeries k μ) ∈
      (discreteSeriesGKModule k μ).compactWeightSpace ℓ := by
  refine mem_compactWeightSpace_iff.2 fun g hg ↦ Subtype.ext ?_
  rw [discreteSeriesGKModule_ρ_apply_coe, orthogonalRep_weightVector,
    orthogonalSign_of_det_eq_one hg]
  simp

/-- **The principal series at `k` and `2 - k` are isomorphic** when irreducible: the
`(𝔤𝔩₂(ℂ), O(2))`-module `TauCeti.principalSeriesGKModule ε δ k μ` is isomorphic to
`TauCeti.principalSeriesGKModule ε (δ + ε) (2 - k) μ`. In terms of the inducing characters this is
the isomorphism of the principal series of `χ₁ ⊗ χ₂` and `χ₂ ⊗ χ₁`. -/
theorem exists_bijective_principalSeriesGKModuleHom_two_sub {ε δ : ZMod 2} {k μ : ℂ}
    (hirr : (principalSeriesGKModule ε δ k μ).IsIrreducible) :
    ∃ φ : Hom (principalSeriesGKModule ε (δ + ε) (2 - k) μ) (principalSeriesGKModule ε δ k μ),
      Function.Bijective φ := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ℕ, m ≤ 1 ∧ ε = m :=
    ⟨ε.val, Nat.le_of_lt_succ ε.val_lt, (ZMod.natCast_rightInverse ε).symm⟩
  have hmem : (m : ℤ) ∈ principalSeriesWeights (m : ZMod 2) := by simp
  have hneg : (m : ℤ) - 2 ∈ principalSeriesWeights (m : ZMod 2) :=
    mem_principalSeriesWeights_of_two_dvd_sub hmem (by simp)
  have hclose : LadderCloses (principalSeriesGKModule (m : ZMod 2) δ k μ) k m δ
      ⟨weightVector k μ m, weightVector_mem_principalSeries hmem⟩ := by
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · refine .inl ⟨rfl, Subtype.ext ?_⟩
      rw [principalSeriesGKModule_ρ_orthogonalDiagonalReflection_weightVector hmem]
      simp
    · refine .inr (.inl ⟨rfl, ?_⟩)
      have hY : ⁅compactCartanY, (⟨weightVector k μ (1 : ℕ),
          weightVector_mem_principalSeries hmem⟩ : principalSeries ((1 : ℕ) : ZMod 2) k μ)⁆ =
            ((k - 1) / 2) • ⟨_, weightVector_mem_principalSeries hneg⟩ := Subtype.ext (by simp)
      rw [hY, map_smul, smul_comm]
      congr 1
      refine Subtype.ext ?_
      rw [principalSeriesGKModule_ρ_orthogonalDiagonalReflection_weightVector hneg]
      simp
  refine exists_bijective_principalSeriesHom hirr (hasCompactWeights_principalSeriesGKModule ..)
    one_lie_principalSeries (fun v ↦ ?_) hm
    (weightVector_mem_compactWeightSpace_principalSeriesGKModule hmem)
    (fun h ↦ weightVector_ne_zero _ (congrArg Subtype.val h)) (hclose.two_sub hm)
    (isIrreducible_principalSeriesGKModule_iff.2 fun j hj hkj ↦ ?_)
  · rw [gl2Casimir_principalSeries]
    congr 1
    ring
  · have := isIrreducible_principalSeriesGKModule_iff.1 hirr (2 - j)
      (mem_principalSeriesWeights.1 (mem_principalSeriesWeights_of_two_dvd_sub
        (mem_principalSeriesWeights.2 hj) ⟨1 - j, by ring⟩))
      (by push_cast; linear_combination -hkj)
    omega

/-- **The limit of discrete series `D₁(μ)` is the odd principal series at `k = 1`**, for either
value of `δ`: since `Y_c v_1 = 0`, the two signs of the reflection give isomorphic modules. -/
theorem exists_bijective_principalSeriesGKModuleHom_discreteSeriesGKModule_one (δ : ZMod 2)
    (μ : ℂ) : ∃ φ : Hom (principalSeriesGKModule 1 δ 1 μ) (discreteSeriesGKModule 1 μ),
      Function.Bijective φ := by
  have hmem : ((1 : ℕ) : ℤ) ∈ discreteSeriesWeights 1 := by simp
  have hY : ⁅compactCartanY, (⟨weightVector ((1 : ℕ) : ℂ) μ (1 : ℕ),
      weightVector_mem_discreteSeries hmem⟩ : discreteSeries 1 μ)⁆ = 0 := Subtype.ext (by simp)
  -- The parameters `1` are the casts of the natural number `1`.
  suffices ∀ (ε : ZMod 2) (k : ℂ), ε = (1 : ℕ) → k = (1 : ℕ) →
      ∃ φ : Hom (principalSeriesGKModule ε δ k μ) (discreteSeriesGKModule 1 μ),
        Function.Bijective φ from this 1 1 Nat.cast_one.symm Nat.cast_one.symm
  rintro _ _ rfl rfl
  exact exists_bijective_principalSeriesHom
    (isIrreducible_discreteSeriesGKModule le_rfl μ) (hasCompactWeights_discreteSeriesGKModule 1 μ)
    (one_lie_discreteSeries 1) (gl2Casimir_discreteSeries 1) le_rfl
    (weightVector_mem_compactWeightSpace_discreteSeriesGKModule hmem)
    (fun h ↦ weightVector_ne_zero _ (congrArg Subtype.val h)) (.inr (.inr ⟨le_rfl, rfl, hY⟩))
    (isIrreducible_principalSeriesGKModule_iff.2 fun j _ hj ↦ by exact_mod_cast hj.symm)

/-! ### Compatible modules -/

section Compatible

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- **Classification of the irreducible admissible compatible `(𝔤𝔩₂(ℂ), O(2))`-modules.** An
irreducible admissible `(𝔤𝔩₂(ℂ), O(2))`-module that is compatible with the inclusion
`Lie O(2) → 𝔤𝔩₂(ℂ)` is isomorphic to a finite-dimensional module
`TauCeti.gl2FiniteGKModule n δ μ`, to an irreducible principal series, or to `D_k(μ)` for some
`k ≥ 1`. -/
theorem IsCompatible.gl2Finite_or_principalSeries_or_discreteSeries
    (hcomp : M.IsCompatible (orthogonalLieInclusion (Fin 2))) (hM : M.IsIrreducible)
    (hadm : M.ρ.HasFiniteMultiplicities) :
    (∃ (n : ℕ) (δ : ZMod 2) (μ : ℂ), ∃ φ : Hom (gl2FiniteGKModule n δ μ) M, Function.Bijective φ) ∨
      (∃ (ε δ : ZMod 2) (k μ : ℂ), (principalSeriesGKModule ε δ k μ).IsIrreducible ∧
        ∃ φ : Hom (principalSeriesGKModule ε δ k μ) M, Function.Bijective φ) ∨
      ∃ (k : ℕ) (μ : ℂ), 1 ≤ k ∧
        ∃ φ : Hom (discreteSeriesGKModule k μ) M, Function.Bijective φ :=
  hM.gl2Finite_or_principalSeries_or_discreteSeries hadm hcomp.hasCompactWeights

end Compatible

end GKModule

end TauCeti
