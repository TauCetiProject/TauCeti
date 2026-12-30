/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# The topology of the upper-unitriangular group

Over a ring whose points are closed, upper-unitriangular matrices are a closed subset of the
general linear group. Their diagonal entries equal one and their entries below the diagonal
vanish. Continuity of ring operations is not required.
In particular they form a locally compact group if the general linear group is locally compact.

Over a commutative ring with separately continuous multiplication, let `b` be a ranking of the
indices. Conjugation by a family of diagonal matrices `diag(s x i)` contracts each block upper
unitriangular matrix for `b` to `1` when the ratios `s x i / s x j` with `b i < b j` tend to `0`. In
particular, conjugation by the powers of `diag(s i)` contracts each upper-unitriangular matrix to
`1` when the ratios `s i / s j` for `i < j` are topologically nilpotent.

## Main results

* `TauCeti.isClosed_upperUnitriangularGroup`: the closedness instance.
* `OrderIso.continuous_reindexUpperUnitriangularGroup`: order-preserving reindexing is continuous.
* `TauCeti.tendsto_diagonal_mul_mul_inv_of_mem_unitriangularSubgroup`: contraction of block upper
  unitriangular matrices by a family of diagonal matrices.
* `TauCeti.tendsto_diagonal_zpow_mul_mul_inv_of_mem_unitriangularSubgroup`: the same for diagonal
  matrices of powers of a topologically nilpotent unit.
* `TauCeti.tendsto_blockCocharacter_mul_pow_mul_mul_inv_of_mem_unitriangularSubgroup`: contraction
  of block unitriangular matrices with two blocks by the powers of a fundamental cocharacter,
  uniformly in an antitone cocharacter.
* `TauCeti.tendsto_diagonal_pow_mul_mul_inv_of_mem_upperUnitriangularGroup`: contraction of
  upper-unitriangular matrices by the powers of a diagonal matrix.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, first edition, Birkhäuser (1996), §VI.4,
  Example, pp.311–312, for the upper-unitriangular factor of the matrix Iwasawa decomposition.
-/

public section

open Matrix Filter Topology

namespace TauCeti

section Closed

variable (ι R : Type*) [Fintype ι] [LinearOrder ι] [Ring R] [TopologicalSpace R] [T1Space R]

/-- The upper-unitriangular matrices are closed in the general linear group. -/
instance isClosed_upperUnitriangularGroup :
    IsClosed (upperUnitriangularGroup ι R : Set (GL ι R)) := by
  have heq : (upperUnitriangularGroup ι R : Set (GL ι R)) =
      Units.val ⁻¹' ({M : Matrix ι ι R | ∀ i j, j < i → M i j = 0} ∩ {M | ∀ i, M i i = 1}) := by
    ext g
    exact (UpperUnitriangularGroup.mem_iff (g := g)).trans (Matrix.isUpperUnitriangular_def _)
  rw [heq]
  refine IsClosed.preimage Units.continuous_val (IsClosed.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (continuous_id.matrix_elem i j)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦
      isClosed_singleton.preimage (continuous_id.matrix_elem i i)

/-- The upper-unitriangular matrices are locally compact if the general linear group is. -/
instance [LocallyCompactSpace (GL ι R)] : LocallyCompactSpace (upperUnitriangularGroup ι R) :=
  (isClosed_upperUnitriangularGroup ι R).isClosedEmbedding_subtypeVal.locallyCompactSpace

end Closed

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

/-- Let `π` be a topologically nilpotent unit, `b` a ranking of the indices, and `e x` a family of
integer exponents such that `e x i - e x j` tends to `∞` along a filter whenever `b i < b j`. Then
conjugation by the diagonal matrices with entries `π ^ e x i` contracts each block upper
unitriangular matrix for `b` to `1`. -/
theorem tendsto_diagonal_zpow_mul_mul_inv_of_mem_unitriangularSubgroup {ι β α R : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder β] {b : ι → β} [CommRing R] [TopologicalSpace R]
    [SeparatelyContinuousMul R] {l : Filter α} {π : Rˣ} (hπ : IsTopologicallyNilpotent (π : R))
    {e : α → ι → ℤ} (he : ∀ ⦃i j⦄, b i < b j → Tendsto (fun x ↦ e x i - e x j) l atTop)
    {u : GL ι R} (hu : u ∈ unitriangularSubgroup b R) :
    Tendsto (fun x ↦ GeneralLinearGroup.diagonal (fun i ↦ π ^ e x i) * u *
      (GeneralLinearGroup.diagonal fun i ↦ π ^ e x i)⁻¹) l (𝓝 1) := by
  refine tendsto_diagonal_mul_mul_inv_of_mem_unitriangularSubgroup (fun i j hij ↦ ?_) hu
  have h : Tendsto (fun x ↦ (e x i - e x j).toNat) l atTop := tendsto_atTop.2 fun m ↦
    ((he hij).eventually_ge_atTop (m : ℤ)).mono fun x hx ↦ by omega
  refine (hπ.comp h).congr' ?_
  filter_upwards [(he hij).eventually_ge_atTop 0] with x hx
  rw [Function.comp_apply, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
    Int.toNat_of_nonneg hx, _root_.zpow_sub]

/-- Let `π` be a topologically nilpotent unit and `ω` the fundamental cocharacter with exponent `1`
at the indices before `i` and `0` from `i` on. As `k → ∞`, conjugation by `ν_a(π) ν_ω(π) ^ k`
contracts each block upper unitriangular matrix with the two blocks `{j | j < i}` and `{j | i ≤ j}`
to `1`, uniformly in the antitone cocharacter `a`. -/
theorem tendsto_blockCocharacter_mul_pow_mul_mul_inv_of_mem_unitriangularSubgroup {ι R : Type*}
    [Fintype ι] [LinearOrder ι] [CommRing R] [TopologicalSpace R] [SeparatelyContinuousMul R]
    {π : Rˣ} (hπ : IsTopologicallyNilpotent (π : R)) (i : ι) {u : GL ι R}
    (hu : u ∈ unitriangularSubgroup (fun j ↦ decide (i ≤ j)) R) :
    Tendsto (fun x : ℕ × (ι → ℤ) ↦
      blockCocharacter id π x.2 * blockCocharacter id π ((Set.Iio i).indicator 1) ^ x.1 * u *
        (blockCocharacter id π x.2 * blockCocharacter id π ((Set.Iio i).indicator 1) ^ x.1)⁻¹)
      (atTop ×ˢ 𝓟 {a | Antitone a}) (𝓝 1) := by
  have h := tendsto_diagonal_zpow_mul_mul_inv_of_mem_unitriangularSubgroup
    (l := (atTop : Filter ℕ) ×ˢ 𝓟 {a : ι → ℤ | Antitone a})
    (e := fun x ↦ x.2 + x.1 • (Set.Iio i).indicator 1) hπ (fun j j' hj ↦ ?_) hu
  · refine h.congr fun x ↦ ?_
    rw [← blockCocharacter_nsmul, ← blockCocharacter_add, blockCocharacter_def]
    simp only [id]
  -- For `j < i ≤ j'` the difference of the exponents is at least `k`.
  obtain ⟨h₁, h₂⟩ := Bool.lt_iff.1 hj
  have h₁ : j < i := not_le.1 (of_decide_eq_false h₁)
  have h₂ : i ≤ j' := of_decide_eq_true h₂
  refine tendsto_atTop_mono' _ (eventually_prod_principal_iff.2 <| .of_forall fun k a ha ↦ ?_)
    (tendsto_natCast_atTop_atTop.comp tendsto_fst)
  have := ha (h₁.trans_le h₂).le
  simp [h₁, h₂.not_gt]
  linarith

/-- Let `s` be a tuple of units such that `s i / s j` is topologically nilpotent for all `i < j`.
Then conjugation by the powers of the diagonal matrix with entries `s i` contracts each
upper-unitriangular matrix to `1`. -/
theorem tendsto_diagonal_pow_mul_mul_inv_of_mem_upperUnitriangularGroup {ι R : Type*} [Fintype ι]
    [LinearOrder ι] [CommRing R] [TopologicalSpace R] [SeparatelyContinuousMul R]
    {s : ι → Rˣ} (hs : ∀ ⦃i j⦄, i < j → IsTopologicallyNilpotent ((s i * (s j)⁻¹ : Rˣ) : R))
    {u : GL ι R} (hu : u ∈ upperUnitriangularGroup ι R) :
    Tendsto (fun k : ℕ ↦ GeneralLinearGroup.diagonal s ^ k * u *
      (GeneralLinearGroup.diagonal s ^ k)⁻¹) atTop (𝓝 1) := by
  simp only [← map_pow]
  refine tendsto_diagonal_mul_mul_inv_of_mem_unitriangularSubgroup (b := id) (fun i j hij ↦ ?_) ?_
  · simpa only [IsTopologicallyNilpotent, id, Pi.pow_apply, ← inv_pow, ← mul_pow,
      Units.val_pow_eq_pow_val] using hs hij
  · simpa [blockUnitriangular_iff, BlockTriangular, isUpperUnitriangular_def] using
      UpperUnitriangularGroup.mem_iff.mp hu

end TauCeti

/-- Order-preserving reindexing of upper-unitriangular matrices is continuous. -/
theorem OrderIso.continuous_reindexUpperUnitriangularGroup {m m' R : Type*} [Fintype m]
    [Fintype m'] [LinearOrder m] [LinearOrder m'] [Ring R] [TopologicalSpace R] (e : m ≃o m') :
    Continuous (e.reindexUpperUnitriangularGroup R) := by
  have h : Continuous (Units.map (reindexRingEquiv R e.toEquiv : Matrix m m R →* Matrix m' m' R)) :=
    Continuous.units_map _ (continuous_id.matrix_reindex _ _)
  exact continuous_induced_rng.2 <| (h.comp continuous_subtypeVal).congr fun g ↦
    Units.ext (by simp)
