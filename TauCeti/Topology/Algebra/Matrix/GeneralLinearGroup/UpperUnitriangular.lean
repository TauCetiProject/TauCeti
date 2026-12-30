/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Compact
import TauCeti.Topology.Algebra.TopologicallyNilpotent.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# The topology of the upper-unitriangular group

Over a ring whose points are closed, upper-unitriangular matrices are a closed subset of the
general linear group. Their diagonal entries equal one and their entries below the diagonal
vanish. Continuity of ring operations is not required.
In particular they form a locally compact group if the general linear group is locally compact.

Over a commutative ring with separately continuous multiplication, conjugation by the powers of a
diagonal matrix `diag(s i)` contracts each upper-unitriangular matrix to `1` when the ratios
`s i / s j` for `i < j` are topologically nilpotent. If there is such a tuple `s`, for instance over
a nonarchimedean local field, and the group is locally compact and nonarchimedean, then it follows
that the group is the union of its compact open subgroups.

## Main results

* `TauCeti.isClosed_upperUnitriangularGroup`: the closedness instance.
* `OrderIso.continuous_reindexUpperUnitriangularGroup`: order-preserving reindexing is continuous.
* `TauCeti.tendsto_diagonal_pow_mul_mul_inv_of_mem_upperUnitriangularGroup`: contraction by a
  diagonal matrix.
* `IsTopologicallyNilpotent.exists_forall_lt_isTopologicallyNilpotent_mul_inv`: a topologically
  nilpotent unit gives a diagonal matrix to which this applies.
* `TauCeti.UpperUnitriangularGroup.exists_isCompact_openSubgroup_mem`: given such a tuple `s`,
  every upper-unitriangular matrix lies in a compact open subgroup of the upper-unitriangular group.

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

/-- Let `s` be a tuple of units such that `s i / s j` is topologically nilpotent for all `i < j`.
Then conjugation by the powers of the diagonal matrix with entries `s i` contracts each
upper-unitriangular matrix to `1`. -/
theorem tendsto_diagonal_pow_mul_mul_inv_of_mem_upperUnitriangularGroup {ι R : Type*} [Fintype ι]
    [LinearOrder ι] [CommRing R] [TopologicalSpace R] [SeparatelyContinuousMul R]
    {s : ι → Rˣ} (hs : ∀ ⦃i j⦄, i < j → IsTopologicallyNilpotent ((s i * (s j)⁻¹ : Rˣ) : R))
    {u : GL ι R} (hu : u ∈ upperUnitriangularGroup ι R) :
    Tendsto (fun k : ℕ ↦ GeneralLinearGroup.diagonal s ^ k * u *
      (GeneralLinearGroup.diagonal s ^ k)⁻¹) atTop (𝓝 1) := by
  -- Entrywise convergence of the matrices. It applies to `u⁻¹` as well as to `u`.
  have hval {u : GL ι R} (hu : u ∈ upperUnitriangularGroup ι R) :
      Tendsto (fun k : ℕ ↦ ((GeneralLinearGroup.diagonal s ^ k * u *
        (GeneralLinearGroup.diagonal s ^ k)⁻¹ : GL ι R) : Matrix ι ι R)) atTop (𝓝 1) := by
    refine tendsto_iff_tendsto_apply.mpr fun i j ↦ ?_
    have hentry (k : ℕ) : ((GeneralLinearGroup.diagonal s ^ k * u *
        (GeneralLinearGroup.diagonal s ^ k)⁻¹ : GL ι R) : Matrix ι ι R) i j =
        ((s i * (s j)⁻¹ : Rˣ) : R) ^ k * (u : Matrix ι ι R) i j := by
      rw [← map_pow, diagGL_mul_mul_inv_apply]
      simp only [Pi.pow_apply, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val]
      ring
    obtain ⟨hlow, hdiag⟩ := (isUpperUnitriangular_def _).mp (UpperUnitriangularGroup.mem_iff.mp hu)
    simp only [hentry]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simpa [one_apply_ne hij.ne] using (hs hij).mul_const ((u : Matrix ι ι R) i j)
    · simpa [hdiag] using tendsto_const_nhds
    · simpa [hlow hji, one_apply_ne hji.ne'] using tendsto_const_nhds
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  -- By definition `Units.embedProduct` sends `x` to `(x, op x⁻¹)`, and `1` to `(1, op 1)`.
  refine (hval hu).prodMk_nhds ((MulOpposite.continuous_op.tendsto 1).comp ?_)
  refine (hval (inv_mem hu)).congr fun k ↦ congrArg Units.val ?_
  group

/-- If there is a topologically nilpotent unit `x`, then the entries of a diagonal matrix which
contracts the upper-unitriangular group can be chosen: there is a tuple `s` of units such that
`s i / s j` is topologically nilpotent for all `i < j`. -/
theorem _root_.IsTopologicallyNilpotent.exists_forall_lt_isTopologicallyNilpotent_mul_inv
    {ι M : Type*} [Finite ι] [Preorder ι] [MonoidWithZero M] [TopologicalSpace M] {x : Mˣ}
    (hx : IsTopologicallyNilpotent (x : M)) :
    ∃ s : ι → Mˣ, ∀ ⦃i j⦄, i < j → IsTopologicallyNilpotent ((s i * (s j)⁻¹ : Mˣ) : M) := by
  let e (i : ι) : ℕ := (Set.Iio i).ncard
  refine ⟨fun i ↦ (x ^ e i)⁻¹, fun i j hij ↦ ?_⟩
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_lt (Set.ncard_lt_ncard (Set.Iio_ssubset_Iio hij))
  have : (x ^ e i)⁻¹ * ((x ^ e j)⁻¹)⁻¹ = x ^ (t + 1) := by
    rw [inv_inv, show e j = e i + (t + 1) from ht, pow_add, inv_mul_cancel_left]
  rw [this, Units.val_pow_eq_pow_val]
  exact hx.pow t.succ_ne_zero

/-- Let `s` be a tuple of units such that `s i / s j` is topologically nilpotent for all `i < j`,
and suppose that the upper-unitriangular group is locally compact and nonarchimedean. Then every
upper-unitriangular matrix lies in a compact open subgroup of that group. -/
theorem UpperUnitriangularGroup.exists_isCompact_openSubgroup_mem {ι R : Type*} [Fintype ι]
    [LinearOrder ι] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [NonarchimedeanGroup (upperUnitriangularGroup ι R)]
    [WeaklyLocallyCompactSpace (upperUnitriangularGroup ι R)]
    {s : ι → Rˣ} (hs : ∀ ⦃i j⦄, i < j → IsTopologicallyNilpotent ((s i * (s j)⁻¹ : Rˣ) : R))
    (u : upperUnitriangularGroup ι R) :
    ∃ L : OpenSubgroup (upperUnitriangularGroup ι R),
      IsCompact (L : Set (upperUnitriangularGroup ι R)) ∧ u ∈ L := by
  obtain ⟨K, hK, -⟩ := NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup.mem_iff.1
    (univ_mem (f := 𝓝 (1 : upperUnitriangularGroup ι R)))
  have hcont (t : ι → Rˣ) : Continuous (diagGLConj t : MulAut (upperUnitriangularGroup ι R)) :=
    continuous_induced_rng.2 <| ((continuous_const.mul continuous_subtypeVal).mul
      continuous_const).congr fun v ↦ (coe_diagGLConj_apply t v).symm
  -- a power of `diag(s)` conjugates `u` into `K`
  have htend : Tendsto (fun k : ℕ ↦ diagGLConj (s ^ k) u) atTop (𝓝 1) := by
    refine tendsto_subtype_rng.2 ((tendsto_diagonal_pow_mul_mul_inv_of_mem_upperUnitriangularGroup
      hs u.property).congr fun k ↦ ?_)
    rw [coe_diagGLConj_apply, map_pow]
  obtain ⟨k, hk⟩ := (htend.eventually (K.isOpen.mem_nhds K.one_mem)).exists
  let e : upperUnitriangularGroup ι R ≃ₜ upperUnitriangularGroup ι R :=
    { toEquiv := (diagGLConj (s ^ k)).toEquiv
      continuous_toFun := hcont _
      continuous_invFun := by
        convert hcont (s ^ k)⁻¹ using 1
        rw [map_inv, MulAut.inv_def]
        simp }
  exact ⟨K.comap (diagGLConj (s ^ k)).toMonoidHom (hcont _), e.isCompact_preimage.2 hK, hk⟩

end TauCeti

/-- Order-preserving reindexing of upper-unitriangular matrices is continuous. -/
theorem OrderIso.continuous_reindexUpperUnitriangularGroup {m m' R : Type*} [Fintype m]
    [Fintype m'] [LinearOrder m] [LinearOrder m'] [Ring R] [TopologicalSpace R] (e : m ≃o m') :
    Continuous (e.reindexUpperUnitriangularGroup R) := by
  have h : Continuous (Units.map (reindexRingEquiv R e.toEquiv : Matrix m m R →* Matrix m' m' R)) :=
    Continuous.units_map _ (continuous_id.matrix_reindex _ _)
  exact continuous_induced_rng.2 <| (h.comp continuous_subtypeVal).congr fun g ↦
    Units.ext (by simp)
