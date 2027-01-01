/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveLattice.Determinant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.DiscreteValuationRing
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.RingTheory.AffineGrassmannian.Lattice.Stabilizer
public import Mathlib.RingTheory.Valuation.Integers
import TauCeti.Algebra.Algebra.IsUnit
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CoefficientLattice
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.RingTheory.Valuation.AddValuation
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Algebra.Group.Action.End

/-!
# The orbits of `GLₙ` of the integers on lattices

Let `B` be a commutative ring, `K` a `B`-algebra with `B → K` injective, and `ξ ∈ B` an element
that becomes a unit in `K`. For an exponent vector `k : n → ℤ`, the lattice
`TauCeti.diagonalLattice k hξ = ⊕ ξ^{k_i} B` of the cocharacter `μ = (k_i)` of the diagonal torus
is the image `diag(ξ^k) Bⁿ` of the standard lattice, so it is a finite projective lattice
(`TauCeti.ProjectiveLattice.diagonal`). When `ξ` is not a unit of `B`, these lattices are ordered
by the reverse of the pointwise order of the exponents.

For a discrete valuation ring `R` with fraction field `K` and uniformizer `ϖ`, the Cartan
decomposition of `GLₙ(K)` (`TauCeti.existsUnique_monotone_mem_doubleCoset_diagGL_zpow`) becomes
the classification of the lattices in `Kⁿ` up to `GLₙ(R)`: since `GLₙ(K)` acts transitively on
lattices with stabilizer `GLₙ(R)` at the standard lattice
(`TauCeti.ProjectiveLattice.exists_GL_smul_standard_eq`,
`TauCeti.ProjectiveLattice.stabilizer_standard`), every lattice lies in the `GLₙ(R)`-orbit of
exactly one lattice `diag(ϖ^a) Rⁿ` with `a₀ ≤ ⋯ ≤ aₙ₋₁`. For a field `F`, `R = F⟦X⟧` and
`K = F⸨X⸩` with the algebra structure of Mathlib, for which `K` is the fraction field of `R`, and
`ϖ = X`, these are the rational points of the loop Grassmannian of `GLₙ` and the indexing of the
orbits of the positive loop group by the dominant coweights. Moreover, the lattice of the orbit of
`a` lies between `ϖ^N Rⁿ` and `ϖ^{-N} Rⁿ` exactly when every `|a_i| ≤ N`.

## Main definitions

* `TauCeti.ProjectiveLattice.diagonal k hξ`: the lattice `diag(ξ^k) Bⁿ`, whose underlying
  submodule is `TauCeti.diagonalLattice k hξ`.

## Main results

* `TauCeti.ProjectiveLattice.diagonal_le_diagonal_iff`: if `ξ` is not a unit of `B`, then
  `diag(ξ^a) Bⁿ ⊆ diag(ξ^b) Bⁿ` exactly when `b ≤ a`; in particular `diag(ξ^a) Bⁿ` determines
  `a` (`TauCeti.ProjectiveLattice.diagonal_inj`).
* `TauCeti.ProjectiveLattice.minorSpan_diagonal`: the minors of `diag(ξ^k) Bⁿ` on distinct
  coordinates `f` generate `ξ ^ (∑ b, k (f b)) B`.
* `TauCeti.ProjectiveLattice.coe_standardEquiv_mem_diagonal_natCast_iff`: for natural exponents `k`,
  an integral vector `x` lies in `diag(ξ^k) Bⁿ` exactly when `ξ ^ k i` divides every `x i`.
* `TauCeti.ProjectiveLattice.toSubmodule_GL_smul_diagonal`: the lattice `g diag(ξ^k) Bⁿ` is spanned
  by the multiples by `ξ ^ k i` of the columns of `g`. For natural exponents `k` see
  `TauCeti.ProjectiveLattice.toSubmodule_GL_smul_diagonal_natCast`.
* `TauCeti.ProjectiveLattice.relQuotientDiagonalEquiv`: for natural exponents `k`, the quotient
  `Bⁿ ⧸ diag(ξ^k) Bⁿ` is `∏ i, B ⧸ (ξ ^ k i)`.
* `TauCeti.ProjectiveLattice.diagonal_const_natCast_le_iff`: `ξ^m Bⁿ ⊆ Λ` exactly when `ξ ^ m`
  multiplies the standard lattice into `Λ`.
* `TauCeti.ProjectiveLattice.isBoundedBy_pow_iff_diagonal`: `Λ` is bounded by `ξ ^ m` exactly when
  `ξ^m Bⁿ ⊆ Λ ⊆ ξ^{-m} Bⁿ`.
* `TauCeti.ProjectiveLattice.exists_forall_le_diagonal_const_neg`: finitely many lattices in
  `B[1/ξ]ⁿ` lie in a common lattice `ξ^{-m} Bⁿ`.
* `TauCeti.ProjectiveLattice.mem_diagonal_iff_forall_le`: over the ring of integers of a valuation
  `v` with `v(ϖ) = 1`, a vector `x` lies in `diag(ϖ^k) Rⁿ` exactly when `k i ≤ v(x i)` for all `i`.
* `TauCeti.ProjectiveLattice.baseChange_diagonal`: base change along `B → B'` carries `diag(ξ^k) Bⁿ`
  to `diag(ξ^k) B'ⁿ`.
* `TauCeti.ProjectiveLattice.awayNatCastBaseChange_diagonal`: over `B[1/m]`, base change along ring
  maps preserves the lattices `diag(m^k) Bⁿ`.
* `TauCeti.ProjectiveLattice.permutationGL_smul_diagonal`: permutation matrices permute the
  exponents of `diag(ξ^k) Bⁿ`.
* `TauCeti.ProjectiveLattice.map_smul_diagonal_eq_iff`: the stabilizer of `diag(ξ^k) Bⁿ` in
  `GLₙ(B)` is `TauCeti.diagonalLatticeStabilizer k ξ`.
* `TauCeti.ProjectiveLattice.map_smul_diagonal_natCast_eq_iff`: for natural exponents `k` and `k'`
  and `g, g' ∈ GLₙ(B)`, the lattices `g diag(ξ^k) Bⁿ` and `g' diag(ξ^k') Bⁿ` agree exactly when the
  same `w ∈ Bⁿ` satisfy the divisibilities `ξ ^ k i ∣ (g⁻¹ w) i` and `ξ ^ k' i ∣ (g'⁻¹ w) i`.
* `TauCeti.ProjectiveLattice.map_smul_diagonal_mem_Icc_iff`: `g diag(ξ^a) Bⁿ` for `g ∈ GLₙ(B)`
  lies between `ξ^N Bⁿ` and `ξ^{-N} Bⁿ` exactly when every `|a_i| ≤ N`.
* `TauCeti.ProjectiveLattice.existsUnique_monotone_map_smul_diagonal_eq`: over a discrete
  valuation ring, every lattice is `g diag(ϖ^a) Rⁿ` for some `g ∈ GLₙ(R)` and exactly one
  monotone `a`.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*, in
  *Geometry of Moduli Spaces and Representation Theory*, IAS/Park City Math. Ser. 24 (2017),
  §1.1 and §2.1.
* I. G. Macdonald, *Spherical Functions on a Group of p-adic Type*, Ramanujan Institute (1971),
  Chapter II, §2.6.
-/

public section

open Matrix DoubleCoset

namespace TauCeti.ProjectiveLattice

section Diagonal

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  {n : Type*} [Fintype n] [DecidableEq n] {ξ : B}

/-- **The lattice of a diagonal cocharacter** as a finite projective lattice: for `k : n → ℤ` and
`ξ ∈ B` invertible in `K`, the image `diag(ξ^k) Bⁿ` of the standard lattice. Its underlying
submodule is `TauCeti.diagonalLattice k hξ` (`TauCeti.ProjectiveLattice.toSubmodule_diagonal`). -/
noncomputable def diagonal (k : n → ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    ProjectiveLattice B K (n → K) :=
  GeneralLinearGroup.diagonal (fun i ↦ hξ.unit ^ k i) • standard B K n

theorem diagGL_smul_standard (k : n → ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    GeneralLinearGroup.diagonal (fun i ↦ hξ.unit ^ k i) • standard B K n = diagonal k hξ :=
  (rfl)

@[simp]
theorem mem_diagonal {k : n → ℤ} {hξ : IsUnit (algebraMap B K ξ)} {v : n → K} :
    v ∈ diagonal k hξ ↔ ∀ i, ∃ b : B, v i = (hξ.unit ^ k i : Kˣ) * algebraMap B K b := by
  rw [← diagGL_smul_standard, mem_GL_smul, ← map_inv, GeneralLinearGroup.coe_diagonal_apply,
      mem_standard]
  simp only [mulVec_diagonal, Set.mem_range]
  refine forall_congr' fun i ↦ exists_congr fun b ↦ ?_
  rw [eq_comm, Pi.inv_apply, Units.inv_mul_eq_iff_eq_mul]

@[simp]
theorem toSubmodule_diagonal (k : n → ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    (diagonal k hξ).toSubmodule = diagonalLattice k hξ := by
  ext v
  rw [mem_toSubmodule, mem_diagonal, mem_diagonalLattice]

/-- The lattice of the zero cocharacter is the standard lattice. -/
@[simp]
theorem diagonal_zero (hξ : IsUnit (algebraMap B K ξ)) :
    diagonal (0 : n → ℤ) hξ = standard B K n := by
  rw [← diagGL_smul_standard]
  simp

/-- The lattice of a constant cocharacter `m` is `ξ^m` times the standard lattice. -/
theorem diagonal_const (m : ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    diagonal (fun _ : n ↦ m) hξ = GeneralLinearGroup.scalar n (hξ.unit ^ m) • standard B K n := by
  rw [← diagGL_smul_standard, diagGL_const]

/-- The lattice `g diag(ξ^k) Bⁿ` is spanned by the multiples `ξ ^ k i • g e_i` of the columns of
`g`. -/
theorem toSubmodule_GL_smul_diagonal (g : GL n K) (k : n → ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    (g • diagonal k hξ).toSubmodule =
      Submodule.span B (Set.range fun i ↦ ((hξ.unit ^ k i : Kˣ) : K) • g.val.col i) := by
  rw [← diagGL_smul_standard, smul_smul,
    GeneralLinearGroup.toSubmodule_smul_standard_eq_coefficientLattice,
    ← GeneralLinearGroup.span_range_col_eq_coefficientLattice]
  congr 2
  ext i j
  simp [GeneralLinearGroup.coe_diagonal_apply, mul_comm]

/-- For natural exponents `k`, the multiples `ξ ^ k i • g e_i` of the columns of `g`, which span the
lattice `g diag(ξ^k) Bⁿ`, have scalars in `B`. -/
theorem toSubmodule_GL_smul_diagonal_natCast (g : GL n K) (k : n → ℕ)
    (hξ : IsUnit (algebraMap B K ξ)) :
    (g • diagonal (fun i ↦ (k i : ℤ)) hξ).toSubmodule =
      Submodule.span B (Set.range fun i ↦ ξ ^ k i • g.val.col i) := by
  rw [toSubmodule_GL_smul_diagonal]
  congr! 3 with i
  rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec, ← map_pow, algebraMap_smul]

/-- `diag(ξ^a)` sends the lattice of `b` to the lattice of `a + b`. -/
theorem diagGL_smul_diagonal (a b : n → ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    GeneralLinearGroup.diagonal (fun i ↦ hξ.unit ^ a i) • diagonal b hξ = diagonal (a + b) hξ := by
  rw [← diagGL_smul_standard, ← diagGL_smul_standard, smul_smul, ← map_mul]
  congr 2
  funext i
  simp [_root_.zpow_add]

/-- Adding a constant `m` to the exponents rescales a translate of a diagonal lattice by `ξ^m`. -/
theorem smul_diagonal_const_add (g : GL n K) (m : ℤ) (a : n → ℤ)
    (hξ : IsUnit (algebraMap B K ξ)) :
    g • diagonal (fun i ↦ m + a i) hξ =
      GeneralLinearGroup.scalar n (hξ.unit ^ m) • g • diagonal a hξ := by
  rw [smul_smul, GeneralLinearGroup.scalar_commute, mul_smul, ← diagGL_const, diagGL_smul_diagonal,
    Pi.add_def]

/-- A permutation matrix permutes the exponents of a diagonal lattice. -/
theorem permutationGL_smul_diagonal (σ : Equiv.Perm n) (a : n → ℤ)
    (hξ : IsUnit (algebraMap B K ξ)) :
    (permutationGL σ : GL n K) • diagonal a hξ = diagonal (a ∘ ⇑σ⁻¹) hξ := by
  rw [← diagGL_smul_standard, smul_smul, permutationGL_mul_diagGL, mul_smul,
    ← map_permutationGL (algebraMap B K), map_smul_standard, ← diagGL_smul_standard]
  simp only [Function.comp_apply]

/-- If `ξ'` is a unit multiple of `ξ ^ d`, then `diag(ξ'^k) Bⁿ = diag(ξ^(d k)) Bⁿ`. In particular
the lattice `diag(ξ^k) Bⁿ` does not change when `ξ` is multiplied by a unit of `B`. -/
theorem diagonal_eq_diagonal_nsmul_of_associated_pow {ξ' : B} {d : ℕ}
    (h : Associated ξ' (ξ ^ d)) (a : n → ℤ) (hξ' : IsUnit (algebraMap B K ξ'))
    (hξ : IsUnit (algebraMap B K ξ)) :
    diagonal a hξ' = diagonal (d • a) hξ := by
  obtain ⟨u, hu⟩ := h.symm
  have hu' : hξ'.unit = hξ.unit ^ d * Units.map (algebraMap B K : B →* K) u := by
    ext
    simp [← hu]
  have hdiag : (GeneralLinearGroup.diagonal fun i ↦ hξ'.unit ^ a i) =
      (GeneralLinearGroup.diagonal fun i ↦ hξ.unit ^ (d • a) i) *
        GeneralLinearGroup.map (algebraMap B K) (GeneralLinearGroup.diagonal fun i ↦ u ^ a i) := by
    simp only [hu', map_diagGL, ← map_mul, map_zpow, mul_zpow, Pi.smul_apply, nsmul_eq_mul,
      _root_.zpow_mul, zpow_natCast, Pi.mul_def]
  rw [← diagGL_smul_standard, hdiag, mul_smul, map_smul_standard, diagGL_smul_standard]

/-- The image of `g ∈ GLₙ(B)` fixes the lattice `diag(ξ^k) Bⁿ` exactly when `g` lies in
`TauCeti.diagonalLatticeStabilizer k ξ`. -/
theorem map_smul_diagonal_eq_iff {g : GL n B} {k : n → ℤ} {hξ : IsUnit (algebraMap B K ξ)} :
    GeneralLinearGroup.map (algebraMap B K) g • diagonal k hξ = diagonal k hξ ↔
      g ∈ diagonalLatticeStabilizer k ξ := by
  rw [mem_diagonalLatticeStabilizer_iff_map_eq (FaithfulSMul.algebraMap_injective B K) hξ,
    ← toSubmodule_inj, toSubmodule_GL_smul, toSubmodule_diagonal,
    GeneralLinearGroup.val_map_apply]

/-- The image of `GLₙ(B)` fixes the lattice `ξ^m Bⁿ` of a constant cocharacter. -/
@[simp]
theorem map_smul_diagonal_const (A : GL n B) (m : ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    GeneralLinearGroup.map (algebraMap B K) A • diagonal (fun _ : n ↦ m) hξ =
      diagonal (fun _ : n ↦ m) hξ := by
  rw [diagonal_const, smul_smul, ← GeneralLinearGroup.scalar_commute, mul_smul,
    map_smul_standard]

/-- Increasing the exponents decreases the diagonal lattice, even when `ξ` is a unit. -/
theorem diagonal_antitone (hξ : IsUnit (algebraMap B K ξ)) :
    Antitone (fun k : n → ℤ ↦ diagonal k hξ) := by
  intro a b hab v hv
  refine mem_diagonal.mpr fun i ↦ ?_
  obtain ⟨c, hc⟩ := mem_diagonal.mp hv i
  exact ⟨ξ ^ (b i - a i).toNat * c, by
    rw [hc, IsUnit.val_unit_zpow_eq_mul_algebraMap_pow_of_le hξ (hab i), mul_assoc, map_mul]⟩

/-- If `ξ` is not a unit of `B`, then `diag(ξ^a) Bⁿ ⊆ diag(ξ^b) Bⁿ` exactly when `b ≤ a`
pointwise. -/
@[simp]
theorem diagonal_le_diagonal_iff (hξ' : ¬IsUnit ξ) {a b : n → ℤ}
    (hξ : IsUnit (algebraMap B K ξ)) : diagonal a hξ ≤ diagonal b hξ ↔ b ≤ a := by
  refine ⟨fun h i ↦ ?_, fun h ↦ diagonal_antitone hξ h⟩
  · by_contra hlt
    rw [not_le] at hlt
    -- `ξ^{a i} e_i` lies in `diag(ξ^a) Bⁿ`, hence `ξ^{a i} ∈ ξ^{b i} B`, making `ξ` a unit.
    have hv : Pi.single i ((hξ.unit ^ a i : Kˣ) : K) ∈ diagonal a hξ := mem_diagonal.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hj]⟩
    obtain ⟨c, hc⟩ := mem_diagonal.mp (h hv) i
    refine hlt.not_ge ((hξ.span_singleton_zpow_le_iff hξ').mp ?_)
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    exact ⟨c, by rw [Algebra.smul_def, mul_comm, ← hc, Pi.single_eq_same]⟩

/-- The module of minors of `diag(ξ^k) Bⁿ` on distinct coordinates `f` is generated by
`ξ ^ ∑ b, k (f b)`. -/
@[simp]
theorem minorSpan_diagonal {κ : Type*} [Fintype κ] [DecidableEq κ] (k : n → ℤ)
    (hξ : IsUnit (algebraMap B K ξ)) {f : κ → n} (hf : Function.Injective f) :
    minorSpan (diagonal k hξ) f =
      Submodule.span B {((hξ.unit ^ ∑ b, k (f b) : Kˣ) : K)} := by
  rw [← diagGL_smul_standard, minorSpan_GL_smul_standard fun b j hj ↦ by
      rw [GeneralLinearGroup.coe_diagonal_apply]
      exact diagonal_apply_ne _ fun h ↦ hj ⟨b, h⟩,
    GeneralLinearGroup.coe_diagonal_apply, det_submatrix_diagonal _ hf,
    ← Finset.prod_zpow_eq_zpow_sum, Units.coe_prod]

/-- The determinant module of `diag(ξ^k) Bⁿ` is generated by `ξ ^ ∑ i, k i`. -/
@[simp]
theorem detSpan_diagonal (k : n → ℤ) (hξ : IsUnit (algebraMap B K ξ)) :
    detSpan (diagonal k hξ) = Submodule.span B {((hξ.unit ^ ∑ i, k i : Kˣ) : K)} := by
  simpa using minorSpan_diagonal k hξ Function.injective_id

/-- For natural exponents, the diagonal lattice `diag(ξ^k) Bⁿ` lies in the standard lattice. -/
theorem diagonal_natCast_le_standard (k : n → ℕ) (hξ : IsUnit (algebraMap B K ξ)) :
    diagonal (fun i ↦ (k i : ℤ)) hξ ≤ standard B K n := by
  rw [← diagonal_zero hξ]
  exact diagonal_antitone hξ fun i ↦ Int.natCast_nonneg (k i)

/-- For a constant natural exponent `m`, the diagonal lattice `ξ^m Bⁿ` lies in a lattice `Λ`
exactly when `ξ ^ m` multiplies the standard lattice into `Λ`. -/
theorem diagonal_const_natCast_le_iff (m : ℕ) (hξ : IsUnit (algebraMap B K ξ))
    {Λ : ProjectiveLattice B K (n → K)} :
    diagonal (fun _ ↦ (m : ℤ)) hξ ≤ Λ ↔ ∀ v ∈ standard B K n, ξ ^ m • v ∈ Λ := by
  rw [diagonal_const, scalar_smul_le_iff]

/-- For a natural number `m`, a lattice `Λ` lies in the diagonal lattice `ξ^{-m} Bⁿ` exactly when
`ξ ^ m` multiplies `Λ` into the standard lattice. -/
theorem le_diagonal_const_neg_natCast_iff (m : ℕ) (hξ : IsUnit (algebraMap B K ξ))
    {Λ : ProjectiveLattice B K (n → K)} :
    Λ ≤ diagonal (fun _ ↦ -(m : ℤ)) hξ ↔ ∀ v ∈ Λ, ξ ^ m • v ∈ standard B K n := by
  refine forall₂_congr fun v _ ↦ ?_
  simp_rw [← diagonal_zero hξ, ← mem_toSubmodule, toSubmodule_diagonal,
    pow_smul_mem_diagonalLattice_iff, Pi.zero_apply, zero_sub]

/-- A lattice is bounded by `ξ ^ m` exactly when it lies between `ξ^m Bⁿ` and `ξ^{-m} Bⁿ`. -/
theorem isBoundedBy_pow_iff_diagonal (m : ℕ) (hξ : IsUnit (algebraMap B K ξ))
    {Λ : ProjectiveLattice B K (n → K)} :
    Λ.IsBoundedBy (ξ ^ m) ↔
      diagonal (fun _ ↦ (m : ℤ)) hξ ≤ Λ ∧ Λ ≤ diagonal (fun _ ↦ -(m : ℤ)) hξ := by
  rw [isBoundedBy_iff, diagonal_const_natCast_le_iff, le_diagonal_const_neg_natCast_iff]

/-- Finitely many lattices in `B[1/ξ]ⁿ` lie in a common lattice `ξ^{-m} Bⁿ`. -/
theorem exists_forall_le_diagonal_const_neg [IsLocalization.Away ξ K]
    (hξ : IsUnit (algebraMap B K ξ)) {κ : Type*} [Finite κ]
    (Λ : κ → ProjectiveLattice B K (n → K)) :
    ∃ m : ℕ, ∀ i, Λ i ≤ diagonal (fun _ ↦ -(m : ℤ)) hξ := by
  have key (i : κ) : ∃ m : ℕ, Λ i ≤ diagonal (fun _ ↦ -(m : ℤ)) hξ := by
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_isBoundedBy (Submonoid.powers ξ) (Λ i)
    exact ⟨m, ((isBoundedBy_pow_iff_diagonal m hξ).mp hm).2⟩
  choose m hm using key
  obtain ⟨M, hM⟩ := Finite.exists_le m
  exact ⟨M, fun i ↦ (hm i).trans (diagonal_antitone hξ fun _ ↦ neg_le_neg (mod_cast hM i))⟩

/-- For natural exponents `k`, the integral vector `x` lies in the diagonal lattice `diag(ξ^k) Bⁿ`
exactly when `ξ ^ k i` divides its `i`-th coordinate for every `i`. -/
theorem coe_standardEquiv_mem_diagonal_natCast_iff (k : n → ℕ) (hξ : IsUnit (algebraMap B K ξ))
    (x : n → B) :
    (standardEquiv B K n x : n → K) ∈ diagonal (fun i ↦ (k i : ℤ)) hξ ↔ ∀ i, ξ ^ k i ∣ x i := by
  rw [mem_diagonal]
  refine forall_congr' fun i ↦ exists_congr fun b ↦ ?_
  rw [← (FaithfulSMul.algebraMap_injective B K).eq_iff]
  simp

/-- For natural exponents `k` and `g ∈ GLₙ(B)`, an integral vector `w` lies in `g diag(ξ^k) Bⁿ`
exactly when `ξ ^ k i` divides every `(g⁻¹ w) i`. -/
theorem algebraMap_comp_mem_map_smul_diagonal_natCast_iff (g : GL n B) (k : n → ℕ)
    (hξ : IsUnit (algebraMap B K ξ)) (w : n → B) :
    algebraMap B K ∘ w ∈ GeneralLinearGroup.map (algebraMap B K) g •
        diagonal (fun i ↦ (k i : ℤ)) hξ ↔
      ∀ i, ξ ^ k i ∣ ((↑g⁻¹ : Matrix n n B) *ᵥ w) i := by
  rw [mem_GL_smul, ← coe_standardEquiv_mem_diagonal_natCast_iff k hξ]
  congr! 1
  ext i
  rw [← map_inv, GeneralLinearGroup.val_map_apply, coe_standardEquiv_apply]
  exact (RingHom.map_mulVec (algebraMap B K) (↑g⁻¹ : Matrix n n B) w i).symm

/-- For natural exponents `k` and `k'` and `g, g' ∈ GLₙ(B)`, the lattices `g diag(ξ^k) Bⁿ` and
`g' diag(ξ^k') Bⁿ` agree exactly when they contain the same integral vectors. -/
theorem map_smul_diagonal_natCast_eq_iff {g g' : GL n B} {k k' : n → ℕ}
    (hξ : IsUnit (algebraMap B K ξ)) :
    GeneralLinearGroup.map (algebraMap B K) g • diagonal (fun i ↦ (k i : ℤ)) hξ =
      GeneralLinearGroup.map (algebraMap B K) g' • diagonal (fun i ↦ (k' i : ℤ)) hξ ↔
    ∀ w : n → B, (∀ i, ξ ^ k i ∣ ((↑g⁻¹ : Matrix n n B) *ᵥ w) i) ↔
      ∀ i, ξ ^ k' i ∣ ((↑g'⁻¹ : Matrix n n B) *ᵥ w) i := by
  simp only [← algebraMap_comp_mem_map_smul_diagonal_natCast_iff (K := K) (hξ := hξ)]
  refine ⟨fun e w ↦ by rw [e], fun e ↦ ?_⟩
  have key (h : GL n B) (l : n → ℕ) : GeneralLinearGroup.map (algebraMap B K) h •
      diagonal (fun i ↦ (l i : ℤ)) hξ ≤ standard B K n := by
    rw [← map_smul_standard h, ProjectiveLattice.smul_le_smul_iff]
    exact diagonal_natCast_le_standard l hξ
  ext v
  by_cases hv : v ∈ standard B K n
  · choose w hw using mem_standard.mp hv
    obtain rfl : algebraMap B K ∘ w = v := funext hw
    exact e w
  · exact iff_of_false (fun h ↦ hv (key _ _ h)) fun h ↦ hv (key _ _ h)

/-- The diagonal lattice `diag(ξ^k) Bⁿ` of natural exponents `k`, as a submodule of the standard
lattice, is spanned by the multiples `ξ ^ k i • e_i` of the standard basis vectors. -/
private theorem comap_subtype_diagonal_natCast_eq_span (k : n → ℕ)
    (hξ : IsUnit (algebraMap B K ξ)) :
    (diagonal (fun i ↦ (k i : ℤ)) hξ).toSubmodule.comap (standard B K n).toSubmodule.subtype =
      Submodule.span B (Set.range fun i ↦
        ξ ^ k i • (Pi.basisFun B n).map (standardEquiv B K n) i) := by
  ext x
  obtain ⟨y, rfl⟩ := (standardEquiv B K n).surjective x
  rw [Module.Basis.mem_span_range_smul_iff, Submodule.mem_comap, Submodule.subtype_apply,
    mem_toSubmodule, coe_standardEquiv_mem_diagonal_natCast_iff]
  simp

/-- **The quotient by a diagonal lattice.** For natural exponents `k`, the quotient
`Bⁿ ⧸ diag(ξ^k) Bⁿ` is the product of the cyclic modules `B ⧸ (ξ ^ k i)`. -/
noncomputable def relQuotientDiagonalEquiv (k : n → ℕ) (hξ : IsUnit (algebraMap B K ξ)) :
    RelQuotient (standard B K n) (diagonal (fun i ↦ (k i : ℤ)) hξ) ≃ₗ[B]
      ∀ i, B ⧸ Ideal.span {ξ ^ k i} :=
  (Submodule.quotEquivOfEq _ _ (comap_subtype_diagonal_natCast_eq_span k hξ)).trans
    (((Pi.basisFun B n).map (standardEquiv B K n)).quotientSpanSMulEquiv fun i ↦ ξ ^ k i)

/-- The comparison sends the class of the integral vector `x` to the classes of its
coordinates. -/
@[simp]
theorem relQuotientDiagonalEquiv_mk_standardEquiv (k : n → ℕ) (hξ : IsUnit (algebraMap B K ξ))
    (x : n → B) (i : n) :
    relQuotientDiagonalEquiv k hξ (Submodule.Quotient.mk (standardEquiv B K n x)) i =
      Ideal.Quotient.mk _ (x i) := by
  rw [relQuotientDiagonalEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    Module.Basis.quotientSpanSMulEquiv_mk_apply]
  simp

/-- Base change of lattices along `B → B'` carries the lattice `diag(ξ^k) Bⁿ` to the lattice
`diag(ξ^k) B'ⁿ` of the image of `ξ` in `B'`. -/
theorem baseChange_diagonal {B' K' : Type*} [CommRing B'] [CommRing K'] [Algebra B' K']
    [Algebra B B'] [Algebra K K'] [Algebra B K'] [IsScalarTower B K K'] [IsScalarTower B B' K']
    (S : Submonoid B) [IsLocalization S K] [IsLocalization (Algebra.algebraMapSubmonoid B' S) K']
    [FaithfulSMul B' K'] (k : n → ℤ) (hξ : IsUnit (algebraMap B K ξ))
    (hξ' : IsUnit (algebraMap B' K' (algebraMap B B' ξ))) :
    (diagonal k hξ).baseChange B' S (.finitePow n (.linearMap K K')) = diagonal k hξ' := by
  have hu : Units.map (algebraMap K K' : K →* K') hξ.unit = hξ'.unit := by
    ext
    simp [← IsScalarTower.algebraMap_apply]
  rw [← diagGL_smul_standard, baseChange_GL_smul, baseChange_standard, ← diagGL_smul_standard,
    map_diagGL]
  simp only [map_zpow, hu]

/-- Base change along a ring map `f : B →+* B'` carries the lattice `diag(m^k) Bⁿ` of a natural
number `m` to the corresponding lattice over `B'`. -/
theorem awayNatCastBaseChange_diagonal {B B' : Type*} [CommRing B] [CommRing B'] {m : ℕ}
    [FaithfulSMul B (Localization.Away (m : B))] [FaithfulSMul B' (Localization.Away (m : B'))]
    (f : B →+* B') (k : n → ℤ) (hB : IsUnit (algebraMap B (Localization.Away (m : B)) m))
    (hB' : IsUnit (algebraMap B' (Localization.Away (m : B')) m)) :
    (diagonal k hB).awayNatCastBaseChange f = diagonal k hB' := by
  let := f.toAlgebra
  let := (Localization.awayNatCastMap m f).toAlgebra
  have := Localization.isScalarTower_awayNatCastMap m f
  have := Localization.isLocalization_algebraMapSubmonoid_powers_natCast m f
  rw [awayNatCastBaseChange_eq_baseChange]
  simpa only [map_natCast] using
    baseChange_diagonal (B' := B') (Submonoid.powers (m : B)) k hB (by rwa [map_natCast])

/-- If `ξ` is not a unit of `B`, a diagonal lattice determines its exponent vector. -/
@[simp]
theorem diagonal_inj (hξ' : ¬IsUnit ξ) {a b : n → ℤ} (hξ : IsUnit (algebraMap B K ξ)) :
    diagonal a hξ = diagonal b hξ ↔ a = b := by
  rw [le_antisymm_iff, diagonal_le_diagonal_iff hξ', diagonal_le_diagonal_iff hξ', and_comm,
    ← le_antisymm_iff]

/-- A lattice translated by `GLₙ(B)` contains `ξ^m Bⁿ` exactly when the lattice does. -/
@[simp]
theorem diagonal_const_le_map_smul_iff (A : GL n B) (m : ℤ) (hξ : IsUnit (algebraMap B K ξ))
    (Λ : ProjectiveLattice B K (n → K)) :
    diagonal (fun _ : n ↦ m) hξ ≤ GeneralLinearGroup.map (algebraMap B K) A • Λ ↔
      diagonal (fun _ : n ↦ m) hξ ≤ Λ := by
  rw [← map_smul_diagonal_const A m hξ, ProjectiveLattice.smul_le_smul_iff,
    map_smul_diagonal_const]

/-- A lattice translated by `GLₙ(B)` lies in `ξ^m Bⁿ` exactly when the lattice does. -/
@[simp]
theorem map_smul_le_diagonal_const_iff (A : GL n B) (m : ℤ) (hξ : IsUnit (algebraMap B K ξ))
    (Λ : ProjectiveLattice B K (n → K)) :
    GeneralLinearGroup.map (algebraMap B K) A • Λ ≤ diagonal (fun _ : n ↦ m) hξ ↔
      Λ ≤ diagonal (fun _ : n ↦ m) hξ := by
  rw [← map_smul_diagonal_const A m hξ, ProjectiveLattice.smul_le_smul_iff,
    map_smul_diagonal_const]

/-- The integral general linear group acts on the interval between constant diagonal lattices.
The endpoints need not be distinct, and an empty interval is allowed. -/
noncomputable def diagonalIntervalAction (hξ : IsUnit (algebraMap B K ξ)) (a b : ℤ) :
    GL n B →* Equiv.Perm
      (Set.Icc (diagonal (fun _ : n ↦ b) hξ) (diagonal (fun _ : n ↦ a) hξ)) := by
  letI := MulAction.compHom (ProjectiveLattice B K (n → K))
    (GeneralLinearGroup.map (n := n) (algebraMap B K))
  let S : SubMulAction (GL n B) (ProjectiveLattice B K (n → K)) :=
    { carrier := Set.Icc (diagonal (fun _ : n ↦ b) hξ) (diagonal (fun _ : n ↦ a) hξ)
      smul_mem' := fun g L hL ↦
        ⟨(diagonal_const_le_map_smul_iff g b hξ L).2 hL.1,
          (map_smul_le_diagonal_const_iff g a hξ L).2 hL.2⟩ }
  exact MulAction.toPermHom (GL n B) S

/-- The action on the interval is the usual matrix action on its underlying lattice. -/
@[simp]
theorem val_diagonalIntervalAction_apply (hξ : IsUnit (algebraMap B K ξ)) (a b : ℤ)
    (g : GL n B) (L : Set.Icc (diagonal (fun _ : n ↦ b) hξ)
      (diagonal (fun _ : n ↦ a) hξ)) :
    (diagonalIntervalAction hξ a b g L).val =
      GeneralLinearGroup.map (algebraMap B K) g • L.val := (rfl)

/-- A congruence element fixes a lattice between constant diagonal bounds when its level is
at least the width of the interval. -/
theorem map_smul_eq_of_congruent (hξ : IsUnit (algebraMap B K ξ)) {a b : ℤ} {m : ℕ}
    (hm : b ≤ a + m) {g : GL n B}
    (hg : ∀ i j, ξ ^ m ∣ ((g : Matrix n n B) - 1) i j)
    {L : ProjectiveLattice B K (n → K)}
    (hL : L ∈ Set.Icc (diagonal (fun _ : n ↦ b) hξ) (diagonal (fun _ : n ↦ a) hξ)) :
    GeneralLinearGroup.map (algebraMap B K) g • L = L := by
  have preserves (u : GL n B) (hu : ∀ i j, ξ ^ m ∣ ((u : Matrix n n B) - 1) i j)
      {v : n → K} (hv : v ∈ L) : (u : Matrix n n B).map (algebraMap B K) *ᵥ v ∈ L := by
    have hd := TauCeti.mulVec_sub_mem_diagonalLattice_const_add hξ a m hu
      (by simpa only [← toSubmodule_diagonal, mem_toSubmodule] using hL.2 hv)
    rw [← toSubmodule_diagonal, mem_toSubmodule] at hd
    have hd := hL.1 (diagonal_antitone hξ (fun _ ↦ hm) hd)
    simpa using add_mem hd hv
  let I : Ideal B := Ideal.span {ξ ^ m}
  have kernel_iff (u : GL n B) :
      u ∈ (GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker ↔
        ∀ i j, ξ ^ m ∣ ((u : Matrix n n B) - 1) i j := by
    simp only [GeneralLinearGroup.mem_ker_map_quotientMk_iff, I, Ideal.mem_span_singleton,
      Matrix.sub_apply]
  have hgi := (kernel_iff g⁻¹).1 (((GeneralLinearGroup.map (Ideal.Quotient.mk I)).ker).inv_mem
    ((kernel_iff g).2 hg))
  apply le_antisymm
  · intro v hv
    have hi : (g⁻¹ : GL n B).val.map (algebraMap B K) *ᵥ v ∈ L := by
      rwa [mem_GL_smul, ← map_inv, GeneralLinearGroup.val_map_apply] at hv
    simpa [mulVec_mulVec, ← Matrix.map_mul] using preserves g hg hi
  · intro v hv
    rw [mem_GL_smul, ← map_inv, GeneralLinearGroup.val_map_apply]
    exact preserves g⁻¹ hgi hv

/-- **Bounded lattices.** If `ξ` is not a unit of `B` and `g ∈ GLₙ(B)`, the lattice
`g diag(ξ^a) Bⁿ` lies between `ξ^N Bⁿ` and `ξ^{-N} Bⁿ` exactly when every `|a_i| ≤ N`. -/
theorem map_smul_diagonal_mem_Icc_iff (hξ' : ¬IsUnit ξ) (hξ : IsUnit (algebraMap B K ξ))
    (A : GL n B) (a : n → ℤ) (N : ℤ) :
    GeneralLinearGroup.map (algebraMap B K) A • diagonal a hξ ∈
        Set.Icc (diagonal (fun _ : n ↦ N) hξ) (diagonal (fun _ : n ↦ -N) hξ) ↔ ∀ i, |a i| ≤ N := by
  rw [Set.mem_Icc, diagonal_const_le_map_smul_iff, map_smul_le_diagonal_const_iff,
    diagonal_le_diagonal_iff hξ', diagonal_le_diagonal_iff hξ']
  simp only [Pi.le_def, abs_le]
  exact ⟨fun h i ↦ ⟨h.2 i, h.1 i⟩, fun h ↦ ⟨fun i ↦ (h i).2, fun i ↦ (h i).1⟩⟩

end Diagonal

/-- The lattice of a cocharacter is projective, as the underlying submodule of the finite
projective lattice `TauCeti.ProjectiveLattice.diagonal`. -/
instance _root_.TauCeti.instProjectiveDiagonalLattice {B K : Type*} [CommRing B] [CommRing K]
    [Algebra B K] [FaithfulSMul B K] {n : Type*} [Finite n] {ξ : B} (k : n → ℤ)
    (hξ : IsUnit (algebraMap B K ξ)) : Module.Projective B (diagonalLattice k hξ) := by
  classical
  have := Fintype.ofFinite n
  rw [← toSubmodule_diagonal]
  exact (diagonal k hξ).projective

section DiscreteValuationRing

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {ϖ : R} {n : ℕ}

/-- **Existence of the Cartan invariant of a lattice.** Over a discrete valuation ring `R` with
fraction field `K` and uniformizer `ϖ`, every lattice in `Kⁿ` is `g diag(ϖ^a) Rⁿ` for some
`g ∈ GLₙ(R)` and some monotone `a`. -/
theorem exists_monotone_map_smul_diagonal_eq (hϖ : Irreducible ϖ)
    (hξ : IsUnit (algebraMap R K ϖ)) (Λ : ProjectiveLattice R K (Fin n → K)) :
    ∃ a : Fin n → ℤ, Monotone a ∧
      ∃ g : GL (Fin n) R, GeneralLinearGroup.map (algebraMap R K) g • diagonal a hξ = Λ := by
  obtain ⟨h, rfl⟩ := exists_GL_smul_standard_eq (ι := Fin n) (nonZeroDivisors R) Λ
  obtain ⟨a, ha, hh⟩ := exists_monotone_mem_doubleCoset_diagGL_zpow hϖ hξ.unit_spec.symm h
  obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩ := mem_doubleCoset.mp hh
  exact ⟨a, ha, x, by rw [mul_smul, mul_smul, map_smul_standard, diagGL_smul_standard]⟩

/-- **Uniqueness of the Cartan invariant of a lattice.** Over a discrete valuation ring with
uniformizer `ϖ`, if `g diag(ϖ^a) Rⁿ = g' diag(ϖ^b) Rⁿ` for `g, g' ∈ GLₙ(R)` and monotone `a`, `b`,
then `a = b`. -/
theorem eq_of_monotone_of_map_smul_diagonal_eq (hϖ : Irreducible ϖ)
    (hξ : IsUnit (algebraMap R K ϖ)) {a b : Fin n → ℤ} (ha : Monotone a) (hb : Monotone b)
    {g g' : GL (Fin n) R}
    (h : GeneralLinearGroup.map (algebraMap R K) g • diagonal a hξ =
      GeneralLinearGroup.map (algebraMap R K) g' • diagonal b hξ) : a = b := by
  set φ := GeneralLinearGroup.map (n := Fin n) (algebraMap R K)
  -- `diag(ϖ^b)⁻¹ (φ g')⁻¹ (φ g) diag(ϖ^a)` fixes the standard lattice, so it is integral.
  have hs : (GeneralLinearGroup.diagonal fun i ↦ hξ.unit ^ b i)⁻¹ * (φ g')⁻¹ * φ g *
      GeneralLinearGroup.diagonal (fun i ↦ hξ.unit ^ a i) ∈
      MulAction.stabilizer (GL (Fin n) K) (standard R K (Fin n)) := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, mul_smul, diagGL_smul_standard, h,
      smul_smul (φ g')⁻¹, inv_mul_cancel, one_smul, ← diagGL_smul_standard, inv_smul_smul]
  rw [stabilizer_standard] at hs
  obtain ⟨s, hs⟩ := hs
  refine eq_of_monotone_of_mem_doubleCoset_diagGL_zpow hϖ hξ.unit_spec.symm ha hb
    (mem_doubleCoset_self _ _ _) (mem_doubleCoset.mpr ⟨φ (g⁻¹ * g'), ⟨_, rfl⟩, φ s, ⟨s, rfl⟩, ?_⟩)
  rw [hs, map_mul, map_inv]
  group

/-- **The Cartan decomposition for lattices.** Over a discrete valuation ring `R` with fraction
field `K` and uniformizer `ϖ`, every lattice in `Kⁿ` lies in the `GLₙ(R)`-orbit of
`diag(ϖ^a) Rⁿ` for exactly one monotone exponent vector `a`. -/
theorem existsUnique_monotone_map_smul_diagonal_eq (hϖ : Irreducible ϖ)
    (hξ : IsUnit (algebraMap R K ϖ)) (Λ : ProjectiveLattice R K (Fin n → K)) :
    ∃! a : Fin n → ℤ, Monotone a ∧
      ∃ g : GL (Fin n) R, GeneralLinearGroup.map (algebraMap R K) g • diagonal a hξ = Λ :=
  let ⟨a, ha, g, hg⟩ := exists_monotone_map_smul_diagonal_eq hϖ hξ Λ
  ⟨a, ⟨ha, g, hg⟩, fun _ ⟨hb, _, hg'⟩ ↦
    (eq_of_monotone_of_map_smul_diagonal_eq hϖ hξ ha hb (hg.trans hg'.symm)).symm⟩

end DiscreteValuationRing

section Valuation

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}

/-- Let `R` be the ring of integers of `v` and `v(ϖ) = 1`. A vector lies in `diag(ϖ^k) R^ι` exactly
when `k i ≤ v(x i)` for all `i`. -/
theorem mem_diagonal_iff_forall_le {ι : Type*} [Fintype ι] [DecidableEq ι] [FaithfulSMul R K]
    (hR : (AddValuation.toValuation v).Integers R) {ϖ : R} (hϖ : v (algebraMap R K ϖ) = 1)
    (hξ : IsUnit (algebraMap R K ϖ)) {k : ι → ℤ} {x : ι → K} :
    x ∈ diagonal k hξ ↔ ∀ i, (k i : WithTop ℤ) ≤ v (x i) := by
  have h0 (y : K) : (∃ b, algebraMap R K b = y) ↔ 0 ≤ v y :=
    ⟨fun ⟨b, hb⟩ ↦ hb ▸ hR.zero_le_map_algebraMap b, fun hy ↦ hR.exists_of_le_one
      ((Valuation.mem_integer_iff _ _).mp ((AddValuation.mem_integer_toValuation_iff v).mpr hy))⟩
  have hk (n : ℤ) : v (hξ.unit ^ n : Kˣ) = n := by
    rw [Units.val_zpow_eq_zpow_val, IsUnit.unit_spec, AddValuation.map_zpow_of_map_eq_one hϖ]
  rw [mem_diagonal]
  refine forall_congr' fun i ↦ ?_
  have : (∃ b, x i = (hξ.unit ^ k i : Kˣ) * algebraMap R K b) ↔
      ∃ b, algebraMap R K b = (hξ.unit ^ (-k i) : Kˣ) * x i :=
    exists_congr fun b ↦ by rw [_root_.zpow_neg, eq_comm, Units.eq_inv_mul_iff_mul_eq]
  rw [this, h0, v.map_mul, hk]
  induction v (x i) using WithTop.recTopCoe with
  | top => simp
  | coe n => norm_cast; omega

end Valuation

end TauCeti.ProjectiveLattice
