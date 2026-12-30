/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.Basic
public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous.Derivation

/-!
# Derivations of the coefficient ring of a binary form

The coefficient variable `aᵢ` corresponds to `x ^ (d - i) * y ^ i` in a binary form of degree
`d`. The raising and lowering derivations on the coefficient ring send `aᵢ` to
`(d - i + 1) aᵢ₋₁` and `(i + 1) aᵢ₊₁`, respectively. Their commutator sends `aᵢ` to
`(d - 2i) aᵢ`. Together they satisfy the `sl₂` relations on every homogeneous component, which
lets one count binary form invariants using the weights on coefficient monomials.

## References

* B. Sturmfels, *Algorithms in Invariant Theory*, 2nd ed., §4.2.
-/

public section

open MvPolynomial

namespace TauCeti

/-- Index the coefficients of a binary form of degree `d` by the exponent of its second variable. -/
noncomputable def binaryIndex (d : ℕ) :
    Fin (d + 1) ≃ {s : Fin 2 →₀ ℕ // s.degree = d} :=
  Fin.revPerm.trans (finsuppDegreeFinTwoEquiv d).symm

/-- The coefficient index `i` has exponents `(d - i, i)`. -/
@[simp]
theorem coe_binaryIndex {d : ℕ} (i : Fin (d + 1)) :
    (binaryIndex d i).val = Finsupp.single 0 (d - i) + Finsupp.single 1 (i : ℕ) := by
  simp [binaryIndex, Fin.val_rev, Nat.sub_sub_self i.is_le]

variable (R : Type*) (d : ℕ)

local notation "CoeffIndex" => {s : Fin 2 →₀ ℕ // s.degree = d}
local notation "CoeffPoly" => MvPolynomial CoeffIndex R

section Coefficients

variable [CommSemiring R]

/-- The coefficient variable of `x ^ (d - i) * y ^ i`. -/
noncomputable def binaryCoeff (i : Fin (d + 1)) : CoeffPoly :=
  X (binaryIndex d i)

/-- The indexed coefficient is the variable at `binaryIndex d i`. -/
theorem binaryCoeff_eq_X (i : Fin (d + 1)) :
    binaryCoeff R d i = X (binaryIndex d i) :=
  (rfl)

/-- The coefficient variable of integer index `m`, extended by zero outside `[0, d]`. -/
noncomputable def binaryCoeffInt (m : ℤ) : CoeffPoly :=
  if h : 0 ≤ m ∧ m ≤ d then binaryCoeff R d ⟨m.toNat, by omega⟩ else 0

/-- The extended coefficient at an index in `[0, d]` is the corresponding variable. -/
theorem binaryCoeffInt_of_mem {m : ℤ} (hm : 0 ≤ m ∧ m ≤ d) :
    binaryCoeffInt R d m = binaryCoeff R d ⟨m.toNat, by omega⟩ := by
  simp only [binaryCoeffInt, dite_eq_left hm]

/-- Extending by zero preserves the coefficient at every valid index. -/
@[simp]
theorem binaryCoeffInt_fin (i : Fin (d + 1)) :
    binaryCoeffInt R d (i : ℕ) = binaryCoeff R d i := by
  rw [binaryCoeffInt_of_mem _ _ ⟨Int.natCast_nonneg _, by exact_mod_cast i.is_le⟩]
  rfl

/-- The extended coefficient at a negative index is zero. -/
@[simp]
theorem binaryCoeffInt_of_neg {m : ℤ} (hm : m < 0) : binaryCoeffInt R d m = 0 := by
  simp [binaryCoeffInt, hm.not_ge]

/-- The extended coefficient at an index above the degree is zero. -/
@[simp]
theorem binaryCoeffInt_of_lt {m : ℤ} (hm : (d : ℤ) < m) : binaryCoeffInt R d m = 0 := by
  simp [binaryCoeffInt, hm.not_ge]

/-- Extended coefficient variables are homogeneous of degree one, including at out-of-range
indices, where they vanish. -/
theorem binaryCoeffInt_mem_homogeneousSubmodule (m : ℤ) :
    binaryCoeffInt R d m ∈ homogeneousSubmodule CoeffIndex R 1 := by
  by_cases h : 0 ≤ m ∧ m ≤ d
  · rw [binaryCoeffInt_of_mem R d h, binaryCoeff_eq_X, mem_homogeneousSubmodule]
    exact isHomogeneous_X (R := R) _
  · simp [binaryCoeffInt, h]

end Coefficients

variable [CommRing R]

/-- The raising derivation sends `aᵢ` to `(d - i + 1) aᵢ₋₁`. -/
noncomputable def binaryRaise : Derivation R CoeffPoly CoeffPoly :=
  mkDerivation R fun s ↦
    ((d : ℤ) - (s.val 1 : ℤ) + 1) • binaryCoeffInt R d (s.val 1 - 1 : ℤ)

/-- The lowering derivation sends `aᵢ` to `(i + 1) aᵢ₊₁`. -/
noncomputable def binaryLower : Derivation R CoeffPoly CoeffPoly :=
  mkDerivation R fun s ↦ ((s.val 1 : ℤ) + 1) • binaryCoeffInt R d (s.val 1 + 1 : ℤ)

/-- The diagonal derivation sends `aᵢ` to its weight `d - 2i` times `aᵢ`. -/
noncomputable def binaryWeight : Derivation R CoeffPoly CoeffPoly :=
  mkDerivation R fun s ↦ ((d : ℤ) - 2 * (s.val 1 : ℤ)) • X s

/-- The action of the raising derivation on a coefficient variable. -/
@[simp]
theorem binaryRaise_binaryCoeff (i : Fin (d + 1)) :
    binaryRaise R d (binaryCoeff R d i) =
      ((d : ℤ) - (i : ℕ) + 1) • binaryCoeffInt R d ((i : ℕ) - 1 : ℤ) := by
  simp [binaryRaise, binaryCoeff_eq_X]

/-- The action of the lowering derivation on a coefficient variable. -/
@[simp]
theorem binaryLower_binaryCoeff (i : Fin (d + 1)) :
    binaryLower R d (binaryCoeff R d i) =
      ((i : ℕ) + 1 : ℤ) • binaryCoeffInt R d ((i : ℕ) + 1 : ℤ) := by
  simp [binaryLower, binaryCoeff_eq_X]

/-- The action of the diagonal derivation on a coefficient variable. -/
@[simp]
theorem binaryWeight_binaryCoeff (i : Fin (d + 1)) :
    binaryWeight R d (binaryCoeff R d i) = ((d : ℤ) - 2 * (i : ℕ)) • binaryCoeff R d i := by
  simp [binaryWeight, binaryCoeff_eq_X]

private theorem binaryWeight_binaryCoeffInt (m : ℤ) :
    binaryWeight R d (binaryCoeffInt R d m) = ((d : ℤ) - 2 * m) • binaryCoeffInt R d m := by
  by_cases h : 0 ≤ m ∧ m ≤ d
  · rw [binaryCoeffInt_of_mem R d h, binaryWeight_binaryCoeff, Int.toNat_of_nonneg h.1]
  · simp [binaryCoeffInt, h]

private theorem binaryRaise_binaryCoeffInt_succ (i : Fin (d + 1)) :
    binaryRaise R d (binaryCoeffInt R d ((i : ℕ) + 1 : ℤ)) =
      ((d : ℤ) - (i : ℕ)) • binaryCoeff R d i := by
  by_cases hi : (i : ℕ) < d
  · have h : 0 ≤ (i : ℤ) + 1 ∧ (i : ℤ) + 1 ≤ d := by omega
    rw [binaryCoeffInt_of_mem R d h, binaryRaise_binaryCoeff]
    dsimp only
    rw [Int.toNat_of_nonneg h.1, add_sub_cancel_right, binaryCoeffInt_fin]
    congr 1
    ring
  · have hd : (i : ℕ) = d := by omega
    simp [hd]

private theorem binaryLower_binaryCoeffInt_pred (i : Fin (d + 1)) :
    binaryLower R d (binaryCoeffInt R d ((i : ℕ) - 1 : ℤ)) =
      ((i : ℕ) : ℤ) • binaryCoeff R d i := by
  by_cases hi : 0 < (i : ℕ)
  · have h : 0 ≤ (i : ℤ) - 1 ∧ (i : ℤ) - 1 ≤ d := by have := i.is_le; omega
    rw [binaryCoeffInt_of_mem R d h, binaryLower_binaryCoeff]
    dsimp only
    rw [Int.toNat_of_nonneg h.1, sub_add_cancel, binaryCoeffInt_fin]
  · have hz : (i : ℕ) = 0 := by omega
    simp [hz]

/-- The commutator of the raising and lowering derivations is the diagonal derivation. -/
theorem lie_binaryRaise_binaryLower :
    ⁅binaryRaise R d, binaryLower R d⁆ = binaryWeight R d := by
  apply MvPolynomial.derivation_ext
  intro s
  obtain ⟨i, rfl⟩ := (binaryIndex d).surjective s
  simp only [← binaryCoeff_eq_X, Derivation.commutator_apply, binaryRaise_binaryCoeff,
    binaryLower_binaryCoeff, binaryWeight_binaryCoeff, map_zsmul, binaryRaise_binaryCoeffInt_succ,
    binaryLower_binaryCoeffInt_pred, ← mul_smul, ← sub_smul]
  congr 1
  ring

/-- The diagonal, raising and lowering derivations satisfy the three `sl₂` relations, including
the trivial action when `d = 0`. -/
theorem isSl2TripleOrZero_binaryDerivations :
    IsSl2TripleOrZero (binaryWeight R d) (binaryRaise R d) (binaryLower R d) where
  lie_e_f := lie_binaryRaise_binaryLower R d
  lie_h_e_nsmul := by
    apply MvPolynomial.derivation_ext
    intro s
    obtain ⟨i, rfl⟩ := (binaryIndex d).surjective s
    simp only [← binaryCoeff_eq_X, Derivation.commutator_apply, binaryRaise_binaryCoeff,
      binaryWeight_binaryCoeff, map_zsmul, binaryWeight_binaryCoeffInt, two_nsmul,
      add_apply, ← mul_smul, ← sub_smul, ← add_smul]
    congr 1
    ring
  lie_h_f_nsmul := by
    apply MvPolynomial.derivation_ext
    intro s
    obtain ⟨i, rfl⟩ := (binaryIndex d).surjective s
    simp only [← binaryCoeff_eq_X, Derivation.commutator_apply, binaryLower_binaryCoeff,
      binaryWeight_binaryCoeff, map_zsmul, binaryWeight_binaryCoeffInt, two_nsmul,
      add_apply, neg_apply, ← mul_smul, ← sub_smul, ← add_smul, ← neg_smul]
    congr 1
    ring

/-- The diagonal derivation acts on a coefficient monomial by the sum of the weights of its
variables, with multiplicity. -/
theorem binaryWeight_monomial (s : CoeffIndex →₀ ℕ) (c : R) :
    binaryWeight R d (monomial s c) = Finsupp.weight
      (fun i : CoeffIndex ↦ (d : ℤ) - 2 * (i.val 1 : ℤ)) s • monomial s c := by
  classical
  rw [binaryWeight, mkDerivation_monomial, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.smul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h : s - Finsupp.single i 1 + Finsupp.single i 1 = s :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr
      (Finsupp.mem_support_iff.mp hi)))
  simp only [smul_eq_mul, X, monomial_mul_monomial, h, mul_one, smul_monomial,
    ← Int.cast_smul_eq_zsmul R, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
  congr 1
  ring

/-- The raising derivation preserves each homogeneous degree in the coefficient ring. -/
theorem binaryRaise_mem_homogeneousSubmodule {k : ℕ} {p : CoeffPoly}
    (hp : p ∈ homogeneousSubmodule CoeffIndex R k) :
    binaryRaise R d p ∈ homogeneousSubmodule CoeffIndex R k := by
  rw [mem_homogeneousSubmodule] at hp ⊢
  refine (add_zero k) ▸ hp.derivation (w := (1 : CoeffIndex → ℕ)) 0 _ fun s ↦ ?_
  rw [binaryRaise, mkDerivation_X, Pi.one_apply, add_zero]
  rw [← Int.cast_smul_eq_zsmul R]
  exact (homogeneousSubmodule CoeffIndex R 1).smul_mem _
    (binaryCoeffInt_mem_homogeneousSubmodule R d _)

/-- The lowering derivation preserves each homogeneous degree in the coefficient ring. -/
theorem binaryLower_mem_homogeneousSubmodule {k : ℕ} {p : CoeffPoly}
    (hp : p ∈ homogeneousSubmodule CoeffIndex R k) :
    binaryLower R d p ∈ homogeneousSubmodule CoeffIndex R k := by
  rw [mem_homogeneousSubmodule] at hp ⊢
  refine (add_zero k) ▸ hp.derivation (w := (1 : CoeffIndex → ℕ)) 0 _ fun s ↦ ?_
  rw [binaryLower, mkDerivation_X, Pi.one_apply, add_zero]
  rw [← Int.cast_smul_eq_zsmul R]
  exact (homogeneousSubmodule CoeffIndex R 1).smul_mem _
    (binaryCoeffInt_mem_homogeneousSubmodule R d _)

/-- The diagonal derivation preserves each homogeneous degree in the coefficient ring. -/
theorem binaryWeight_mem_homogeneousSubmodule {k : ℕ} {p : CoeffPoly}
    (hp : p ∈ homogeneousSubmodule CoeffIndex R k) :
    binaryWeight R d p ∈ homogeneousSubmodule CoeffIndex R k := by
  rw [← lie_binaryRaise_binaryLower, Derivation.commutator_apply]
  exact Submodule.sub_mem _ (binaryRaise_mem_homogeneousSubmodule R d
    (binaryLower_mem_homogeneousSubmodule R d hp)) (binaryLower_mem_homogeneousSubmodule R d
    (binaryRaise_mem_homogeneousSubmodule R d hp))

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The three derivations restrict to endomorphisms of the polynomials of degree `k` and their
restrictions satisfy the `sl₂` relations. -/
theorem isSl2TripleOrZero_binaryDerivations_restrict (k : ℕ) :
    IsSl2TripleOrZero
      ((binaryWeight R d : Module.End R CoeffPoly).restrict
        (fun p hp ↦ binaryWeight_mem_homogeneousSubmodule R d (k := k) (p := p) hp))
      ((binaryRaise R d : Module.End R CoeffPoly).restrict
        (fun p hp ↦ binaryRaise_mem_homogeneousSubmodule R d (k := k) (p := p) hp))
      ((binaryLower R d : Module.End R CoeffPoly).restrict
        (fun p hp ↦ binaryLower_mem_homogeneousSubmodule R d (k := k) (p := p) hp)) :=
  (isSl2TripleOrZero_binaryDerivations R d).restrict (R := R)
    (fun _ hp ↦ binaryWeight_mem_homogeneousSubmodule R d hp)
    (fun _ hp ↦ binaryRaise_mem_homogeneousSubmodule R d hp)
    (fun _ hp ↦ binaryLower_mem_homogeneousSubmodule R d hp)

end TauCeti
