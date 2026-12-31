/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Contraction of block upper unitriangular matrices by diagonal matrices

Over a commutative ring with separately continuous multiplication, let `b` be a ranking of the
indices. Conjugation by a family of diagonal matrices `diag(s x i)` contracts each block upper
unitriangular matrix for `b` to `1` when the ratios `s x i / s x j` with `b i < b j` tend to `0`.
These matrices form the unipotent radical of a standard parabolic subgroup.

## Main results

* `TauCeti.tendsto_diagonal_mul_mul_inv_of_mem_unitriangularSubgroup`: contraction by a family of
  diagonal matrices.
* `IsTopologicallyNilpotent.tendsto_diagonal_zpow_mul_mul_inv_of_mem_unitriangularSubgroup`: the
  same for diagonal matrices of powers of a topologically nilpotent unit.
* In the same namespace,
  `tendsto_blockCocharacter_mul_pow_mul_mul_inv_of_mem_unitriangularSubgroup`: contraction of block
  unitriangular matrices with two blocks by the powers of a fundamental cocharacter, uniformly in an
  antitone cocharacter.

## References

The proof of `TauCeti.tendsto_diagonal_mul_mul_inv_of_mem_unitriangularSubgroup` generalizes the
original Tau Ceti argument for
`TauCeti.tendsto_diagonal_pow_mul_mul_inv_of_mem_upperUnitriangularGroup`, the case of upper
unitriangular matrices and the powers of one diagonal matrix, which is now deduced from it.
-/

public section

open Matrix Filter Topology

namespace TauCeti

/-- Let `b` be a ranking of the indices and `s x` a family of tuples of units such that
`s x i / s x j` tends to `0` along a filter whenever `b i < b j`. Then conjugation by the diagonal
matrices with entries `s x i` contracts each block upper unitriangular matrix for `b` to `1`. -/
theorem tendsto_diagonal_mul_mul_inv_of_mem_unitriangularSubgroup {ι β α R : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder β] {b : ι → β} [CommRing R] [TopologicalSpace R]
    [SeparatelyContinuousMul R] {l : Filter α} {s : α → ι → Rˣ}
    (hs : ∀ ⦃i j⦄, b i < b j → Tendsto (fun x ↦ ((s x i * (s x j)⁻¹ : Rˣ) : R)) l (𝓝 0))
    {u : GL ι R} (hu : u ∈ unitriangularSubgroup b R) :
    Tendsto (fun x ↦ GeneralLinearGroup.diagonal (s x) * u *
      (GeneralLinearGroup.diagonal (s x))⁻¹) l (𝓝 1) := by
  -- Entrywise convergence of the matrices. It applies to `u⁻¹` as well as to `u`.
  have hval {u : GL ι R} (hu : u ∈ unitriangularSubgroup b R) :
      Tendsto (fun x ↦ ((GeneralLinearGroup.diagonal (s x) * u *
        (GeneralLinearGroup.diagonal (s x))⁻¹ : GL ι R) : Matrix ι ι R)) l (𝓝 1) := by
    refine tendsto_iff_tendsto_apply.mpr fun i j ↦ ?_
    have hentry (x : α) : ((GeneralLinearGroup.diagonal (s x) * u *
        (GeneralLinearGroup.diagonal (s x))⁻¹ : GL ι R) : Matrix ι ι R) i j =
          ((s x i * (s x j)⁻¹ : Rˣ) : R) * (u : Matrix ι ι R) i j := by
      rw [diagGL_mul_mul_inv_apply, Units.val_mul]
      ring
    obtain ⟨hlow, hdiag⟩ := blockUnitriangular_iff.mp ((mem_unitriangularSubgroup b).mp hu)
    simp only [hentry]
    rcases lt_trichotomy (b i) (b j) with hij | hij | hji
    · simpa [one_apply_ne (ne_of_apply_ne b hij.ne)] using
        (hs hij).mul_const ((u : Matrix ι ι R) i j)
    · obtain rfl | hne := eq_or_ne i j
      · simpa [hdiag hij] using tendsto_const_nhds
      · simpa [hdiag hij, one_apply_ne hne] using tendsto_const_nhds
    · simpa [hlow hji, one_apply_ne (ne_of_apply_ne b hji.ne')] using tendsto_const_nhds
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  -- By definition `Units.embedProduct` sends `x` to `(x, op x⁻¹)`, and `1` to `(1, op 1)`.
  refine (hval hu).prodMk_nhds ((MulOpposite.continuous_op.tendsto 1).comp ?_)
  refine (hval (inv_mem hu)).congr fun k ↦ congrArg Units.val ?_
  group

end TauCeti

namespace IsTopologicallyNilpotent

open TauCeti

/-- Let `π` be a topologically nilpotent unit, `b` a ranking of the indices, and `e x` a family of
integer exponents such that `e x i - e x j` tends to `∞` along a filter whenever `b i < b j`. Then
conjugation by the diagonal matrices with entries `π ^ e x i` contracts each block upper
unitriangular matrix for `b` to `1`. -/
theorem tendsto_diagonal_zpow_mul_mul_inv_of_mem_unitriangularSubgroup
    {ι β α R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder β] {b : ι → β} [CommRing R]
    [TopologicalSpace R] [SeparatelyContinuousMul R] {l : Filter α} {π : Rˣ}
    (hπ : IsTopologicallyNilpotent (π : R)) {e : α → ι → ℤ}
    (he : ∀ ⦃i j⦄, b i < b j → Tendsto (fun x ↦ e x i - e x j) l atTop)
    {u : GL ι R} (hu : u ∈ unitriangularSubgroup b R) :
    Tendsto (fun x ↦ GeneralLinearGroup.diagonal (fun i ↦ π ^ e x i) * u *
      (GeneralLinearGroup.diagonal fun i ↦ π ^ e x i)⁻¹) l (𝓝 1) := by
  refine tendsto_diagonal_mul_mul_inv_of_mem_unitriangularSubgroup (fun i j hij ↦ ?_) hu
  have h : Tendsto (fun x ↦ (e x i - e x j).toNat) l atTop := tendsto_atTop.2 fun m ↦
    ((he hij).eventually_ge_atTop (m : ℤ)).mono fun x hx ↦ by omega
  -- By definition `hπ` says that the powers of `π` tend to `0`.
  refine (hπ.comp h).congr' ?_
  filter_upwards [(he hij).eventually_ge_atTop 0] with x hx
  rw [Function.comp_apply, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
    Int.toNat_of_nonneg hx, _root_.zpow_sub]

/-- Let `π` be a topologically nilpotent unit, `b` a ranking of the indices by a linear order `β`,
and `ω` the fundamental cocharacter with exponent `1` at the ranks before `i` and `0` from `i` on.
As `k → ∞`, conjugation by `ν_a(π) ν_ω(π) ^ k` contracts each block upper unitriangular matrix with
the two blocks `{j | b j < i}` and `{j | i ≤ b j}` to `1`, uniformly in the antitone cocharacter
`a`. -/
theorem tendsto_blockCocharacter_mul_pow_mul_mul_inv_of_mem_unitriangularSubgroup
    {ι β R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder β] [CommRing R] [TopologicalSpace R]
    [SeparatelyContinuousMul R] {π : Rˣ} (hπ : IsTopologicallyNilpotent (π : R)) (b : ι → β) (i : β)
    {u : GL ι R} (hu : u ∈ unitriangularSubgroup (fun j ↦ decide (i ≤ b j)) R) :
    Tendsto (fun x : ℕ × (β → ℤ) ↦
      blockCocharacter b π x.2 * blockCocharacter b π ((Set.Iio i).indicator 1) ^ x.1 * u *
        (blockCocharacter b π x.2 * blockCocharacter b π ((Set.Iio i).indicator 1) ^ x.1)⁻¹)
      (atTop ×ˢ 𝓟 {a | Antitone a}) (𝓝 1) := by
  have h := hπ.tendsto_diagonal_zpow_mul_mul_inv_of_mem_unitriangularSubgroup
    (l := (atTop : Filter ℕ) ×ˢ 𝓟 {a : β → ℤ | Antitone a})
    (e := fun x ↦ (x.2 + x.1 • (Set.Iio i).indicator 1 : β → ℤ) ∘ b) (fun j j' hj ↦ ?_) hu
  · refine h.congr fun x ↦ ?_
    rw [← blockCocharacter_nsmul, ← blockCocharacter_add, blockCocharacter_def]
    simp only [Function.comp_apply]
  -- For `b j < i ≤ b j'` the difference of the exponents is at least `k`.
  obtain ⟨h₁, h₂⟩ := Bool.lt_iff.1 hj
  have h₁ : b j < i := not_le.1 (of_decide_eq_false h₁)
  have h₂ : i ≤ b j' := of_decide_eq_true h₂
  refine tendsto_atTop_mono' _ (eventually_prod_principal_iff.2 <| .of_forall fun k a ha ↦ ?_)
    (tendsto_natCast_atTop_atTop.comp tendsto_fst)
  have := ha (h₁.trans_le h₂).le
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, nsmul_one,
    Set.indicator_of_mem (Set.mem_Iio.2 h₁), Set.indicator_of_notMem (Set.notMem_Iio.2 h₂),
    smul_zero, add_zero]
  linarith

end IsTopologicallyNilpotent
