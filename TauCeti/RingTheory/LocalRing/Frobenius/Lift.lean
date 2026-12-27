/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.FieldTheory.Frobenius.FixedPoints
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.Residue.Basic
import TauCeti.LinearAlgebra.Matrix.SemilinearMap
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.AdicCompletion.SemilinearFixedPoints
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.LocalRing.ResidueField.Map
import TauCeti.RingTheory.RootsOfUnity.MinimalPeriod
import TauCeti.RingTheory.Teichmuller

/-!
# Lifts of Frobenius on complete local rings

Let `O` be a complete local ring with algebraically closed residue field of characteristic `p`, and
let `φ` be an endomorphism of `O` which lifts the `p ^ f`-power Frobenius of the residue field, with
`f ≠ 0`. This file finds elements of `O` on which `φ` acts in a prescribed way.

The Teichmüller lift of an element of the residue field whose period under `x ↦ x ^ (p ^ f)` is `n`
has period `n` under `φ`. The equation `φ x = u x`, for a unit `u`, says that `x` is fixed by the
semilinear map `u⁻¹ φ` of the module `O`. If the maximal ideal of `O` is finitely generated, it
has a unit solution by Lang's lemma and successive approximation. More generally the equation
`φ x = u x` for `u ∈ GLₙ(O)` has a solution `x ∈ GLₙ(O)`, whose columns are fixed vectors of the
semilinear map `u⁻¹ φ` of `Oⁿ` lifting a basis of fixed vectors over the residue field.

## Main results

* `TauCeti.IsLocalRing.prime_of_residue_eq_pow`: the existence of a lift `φ` forces `p` to be prime.
* `TauCeti.IsLocalRing.exists_minimalPeriod_eq`: `φ` has elements of every minimal period `n ≥ 1`.
* `TauCeti.IsLocalRing.exists_minimalPeriod_eq_of_injective`: so does every extension of `φ` to a
  ring containing `O`.
* `TauCeti.IsLocalRing.exists_generalLinearGroup_map_eq_mul`: if the maximal ideal is finitely
  generated, every `u ∈ GLₙ(O)` is of the form `φ x * x⁻¹` for some `x ∈ GLₙ(O)`.
* `TauCeti.IsLocalRing.surjective_commutatorMap_generalLinearGroup_map`: equivalently, the Lang map
  `x ↦ x / φ x` of `GLₙ(O)` is surjective.
* `TauCeti.IsLocalRing.exists_units_map_eq_mul`: if the maximal ideal is finitely generated, every
  unit is of the form `φ x / x` for a unit `x`.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563, for Lang's
  theorem over the residue field.
* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §4.1, for bases of fixed vectors of
  unit-root Frobenius modules.
-/

public section

open Function IsLocalRing Matrix
open scoped MatrixGroups

namespace TauCeti.IsLocalRing

/-- If an endomorphism `φ` of a local ring lifts the `p ^ f`-power map of the residue field, where
`p` is the characteristic of the residue field and `f ≠ 0`, then `p` is prime, that is, the residue
field does not have characteristic zero. -/
theorem prime_of_residue_eq_pow {O : Type*} [CommRing O] [IsLocalRing O] {p f : ℕ}
    [CharP (ResidueField O) p] {φ : O →+* O} (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) : p.Prime := by
  refine (CharP.char_is_prime_or_zero (ResidueField O) p).resolve_right ?_
  -- if `p = 0`, then `φ 0` reduces to `0 ^ 0 = 1`
  rintro rfl
  simpa [hf] using hφ 0

variable {O : Type*} [CommRing O] [IsLocalRing O] {p f : ℕ} [Fact p.Prime]
  [CharP (ResidueField O) p] [IsAlgClosed (ResidueField O)] [IsAdicComplete (maximalIdeal O) O]
  {φ : O →+* O}

/-- **Elements of every period.** Let `O` be a complete local ring with algebraically closed residue
field of characteristic `p`, and let `φ` be an endomorphism of `O` which lifts the `p ^ f`-power
Frobenius, with `f ≠ 0`. Then `φ` has an element of minimal period `n` for every `n ≠ 0`. -/
theorem exists_minimalPeriod_eq (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {n : ℕ} (hn : n ≠ 0) :
    ∃ x, minimalPeriod φ x = n := by
  obtain ⟨ξ, hξ⟩ := IsSepClosed.exists_minimalPeriod_pow_eq (ResidueField O)
    (Nat.one_lt_pow hf (Fact.out : p.Prime).one_lt) (by simp [hf]) hn
  have hφn (x : O) : residue O ((φ ^ n) x) = residue O x ^ p ^ (f * n) := by
    rw [(residue O).map_pow_endomorphism_apply hφ, ← pow_mul]
  have h𝔪 : maximalIdeal O ≤ (maximalIdeal O).comap (φ ^ n) :=
    Ideal.map_le_iff_le_comap.1 <| map_maximalIdeal_le_of_residue_eq
      (τ := iterateFrobenius (ResidueField O) p (f * n)) fun x ↦ by rw [hφn, iterateFrobenius_def]
  -- the sequence `x` of the `p ^ m`-th roots of `ξ`, whose Teichmüller lift has period `n`.
  -- `Perfection.teichmuller₀` is stated for quotients by ideals, so here `ξ`, and
  -- below `hφn w` and `hξ'`, are read in `O ⧸ maximalIdeal O`, which is `ResidueField O` by
  -- definition
  have : CharP (O ⧸ maximalIdeal O) p := inferInstanceAs (CharP (ResidueField O) p)
  have : PerfectRing (O ⧸ maximalIdeal O) p := inferInstanceAs (PerfectRing (ResidueField O) p)
  obtain ⟨x, hx⟩ := Perfection.coeff_surjective (surjective_frobenius (O ⧸ maximalIdeal O) p) 0 ξ
  have hT : residue O (Perfection.teichmuller₀ p (maximalIdeal O) x) = ξ := by
    rw [residue_def, Perfection.mk_teichmuller₀, hx]
  have hξ' : ξ ^ p ^ (f * n) = ξ := by
    simpa [hξ, IsPeriodicPt, IsFixedPt, pow_iterate, ← pow_mul] using
      isPeriodicPt_minimalPeriod (· ^ p ^ f) ξ
  have hmap : Perfection.map p (Ideal.quotientMap (maximalIdeal O) (φ ^ n) h𝔪) x = x := by
    -- an element of the perfection of a perfect ring is determined by its coefficient of index `0`
    have hid := PerfectionMap.id p (O ⧸ maximalIdeal O)
    have hcoeff (z) : hid.equiv.symm z = Perfection.coeff _ p 0 z := hid.comp_symm_equiv z
    refine hid.equiv.symm.injective ?_
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective ξ
    rw [hcoeff, hcoeff, Perfection.coeff_map, hx, Ideal.quotientMap_mk]
    exact (hφn w).trans hξ'
  have hper := Perfection.teichmuller₀_map (φ ^ n) h𝔪 x
  rw [hmap, RingHom.coe_pow] at hper
  refine ⟨_, Nat.dvd_antisymm (IsPeriodicPt.minimalPeriod_dvd hper.symm) ?_⟩
  have hsemi : Semiconj (residue O) φ (· ^ p ^ f) := hφ
  rw [← hξ, ← hT]
  exact hsemi.minimalPeriod_dvd _

/-- **Elements of every period in an extension.** Let `φ` be an endomorphism of a complete local
ring `O` as in `TauCeti.IsLocalRing.exists_minimalPeriod_eq`, and let `σ` extend `φ` along an
injective ring homomorphism `i : O → L`, for instance to the fraction field. Then `σ` has an element
of minimal period `n` for every `n ≠ 0`. -/
theorem exists_minimalPeriod_eq_of_injective {L : Type*} [Semiring L] {i : O →+* L}
    (hi : Injective i) {σ : L → L} (hσ : ∀ x, σ (i x) = i (φ x)) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) {n : ℕ} (hn : n ≠ 0) :
    ∃ y, minimalPeriod σ y = n := by
  obtain ⟨x, hx⟩ := exists_minimalPeriod_eq hf hφ hn
  have h : Semiconj i φ σ := fun x ↦ (hσ x).symm
  exact ⟨i x, (h.minimalPeriod_eq_of_injective hi x).trans hx⟩

omit [Fact p.Prime] in
/-- **Lang's theorem for `GLₙ` over a complete local ring.** Let `O` be a complete local ring with
finitely generated maximal ideal and algebraically closed residue field of characteristic `p`, and
let `φ` be an endomorphism of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`, acting
entrywise on matrices. For every `u ∈ GLₙ(O)` there is `x ∈ GLₙ(O)` with `φ x = u x`. -/
theorem exists_generalLinearGroup_map_eq_mul {n : Type*} [Fintype n] [DecidableEq n]
    (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f)
    (u : GL n O) : ∃ x : GL n O, GeneralLinearGroup.map φ x = u * x := by
  have : Fact p.Prime := ⟨prime_of_residue_eq_pow hf hφ⟩
  -- the semilinear map `x ↦ u⁻¹ φ(x)` of `Oⁿ`, whose fixed vectors are the columns of a solution
  let Ψ : (n → O) →ₛₗ[φ] (n → O) := (↑u⁻¹ : Matrix n n O).mulVecSemilinear φ
  have hΨ (B : Matrix n n O) (i j : n) : Ψ (B.col j) i = ((↑u⁻¹ : Matrix n n O) * B.map φ) i j := by
    simp [Ψ, Matrix.mulVecSemilinear_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hred (B : Matrix n n O) : (B.map φ).map (residue O) =
      (B.map (residue O)).map (iterateFrobenius (ResidueField O) p f) := by
    ext i j
    simp [hφ, iterateFrobenius_def]
  -- a solution modulo `𝔪`, by Lang's theorem over the residue field
  obtain ⟨B, hB, hAB⟩ := Matrix.exists_isUnit_mul_map_iterateFrobenius_eq (p := p) hf
    (GeneralLinearGroup.map (residue O) u⁻¹).isUnit
  obtain ⟨B, rfl⟩ := Matrix.map_surjective (residue_surjective (R := O)) B
  dsimp only at hB hAB
  rw [← hred, GeneralLinearGroup.val_map_apply, ← Matrix.map_mul] at hAB
  -- its columns lift to fixed vectors
  have hcol (j : n) : ∃ x, IsFixedPt Ψ x ∧ x - B.col j ∈ (maximalIdeal O • ⊤ : Submodule O _) := by
    refine Ψ.exists_isFixedPt_sub_mem_of_sub_mem h𝔪 hf hφ ?_
    rw [Ideal.mem_smul_top_pi_self_iff]
    intro i
    rw [← residue_eq_zero_iff, Pi.sub_apply, map_sub, sub_eq_zero, hΨ, Matrix.col_apply]
    simpa only [Matrix.map_apply] using congrFun₂ hAB i j
  choose x hx hxB using hcol
  let X : Matrix n n O := Matrix.of fun i j ↦ x j i
  have hX (j : n) : X.col j = x j := by
    ext i
    simp [X]
  have hXB : X.map (residue O) = B.map (residue O) := by
    ext i j
    rw [← sub_eq_zero, Matrix.map_apply, Matrix.map_apply, ← map_sub, residue_eq_zero_iff]
    simpa only [← hX, Pi.sub_apply, Matrix.col_apply] using
      (Ideal.mem_smul_top_pi_self_iff _).mp (hxB j) i
  have hdet : IsUnit X.det := by
    rwa [← Matrix.isUnit_det_map_residue_iff, hXB, ← Matrix.isUnit_iff_isUnit_det]
  refine ⟨GeneralLinearGroup.mk'' X hdet, eq_mul_of_inv_mul_eq ?_⟩
  refine Units.ext (Matrix.ext fun i j ↦ ?_)
  rw [Units.val_mul, GeneralLinearGroup.val_map_apply, GeneralLinearGroup.val_mk'', ← hΨ, hX,
    (hx j).eq, ← hX, Matrix.col_apply]

omit [Fact p.Prime] in
/-- **Surjectivity of the Lang map of `GLₙ`.** Under the hypotheses of
`TauCeti.IsLocalRing.exists_generalLinearGroup_map_eq_mul`, every element of `GLₙ(O)` is of the form
`x / φ x`. -/
theorem surjective_commutatorMap_generalLinearGroup_map (n : Type*) [Fintype n] [DecidableEq n]
    (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0) (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) :
    Surjective (MonoidHom.commutatorMap (GeneralLinearGroup.map (n := n) φ)) := fun u ↦ by
  obtain ⟨x, hx⟩ := exists_generalLinearGroup_map_eq_mul h𝔪 hf hφ u⁻¹
  exact ⟨x, by simp [MonoidHom.commutatorMap_apply, hx, div_eq_mul_inv]⟩

omit [Fact p.Prime] in
/-- **Lang's theorem for units.** Let `O` be a complete local ring with finitely generated maximal
ideal and algebraically closed residue field of characteristic `p`, and let `φ` be an endomorphism
of `O` which lifts the `p ^ f`-power Frobenius, with `f ≠ 0`. For every unit `u` there is a unit `x`
with `φ x = u x`. -/
theorem exists_units_map_eq_mul (h𝔪 : (maximalIdeal O).FG) (hf : f ≠ 0)
    (hφ : ∀ x, residue O (φ x) = residue O x ^ p ^ f) (u : Oˣ) : ∃ x : Oˣ, φ x = u * x := by
  -- the determinant of a solution for `1 × 1` matrices
  obtain ⟨x, hx⟩ := exists_generalLinearGroup_map_eq_mul (n := Unit) h𝔪 hf hφ
    (GeneralLinearGroup.scalar Unit u)
  exact ⟨GeneralLinearGroup.det x,
    by simpa using congrArg (fun y ↦ (GeneralLinearGroup.det y : O)) hx⟩

end TauCeti.IsLocalRing
