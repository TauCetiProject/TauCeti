/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.LastColumn
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Center.FinTwo
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Corner
import TauCeti.Topology.Instances.Matrix

/-!
# The topology of the upper-unitriangular group

Over a ring whose points are closed, upper-unitriangular matrices are a closed subset of the
general linear group. Their diagonal entries equal one and their entries below the diagonal
vanish. Continuity of ring operations is not required.
In particular they form a locally compact group if the general linear group is locally compact.

Over a commutative ring with separately continuous multiplication, conjugation by the powers of a
diagonal matrix `diag(s i)` contracts each upper-unitriangular matrix to `1` when the ratios
`s i / s j` for `i < j` are topologically nilpotent.

Over a topological ring, splitting off the last column of an upper-unitriangular matrix of size
`n + 1` is a homeomorphism with the product of the upper-unitriangular matrices of size `n` and the
columns of length `n`.

## Main results

* `TauCeti.isClosed_upperUnitriangularGroup`: the closedness instance.
* `TauCeti.continuous_upperUnitriangularOfEntries`: over a topological ring, an upper-unitriangular
  matrix depends continuously on its entries above the diagonal.
* `TauCeti.UpperUnitriangularGroup.continuous_adjacentChar`: continuity of adjacent characters.
* `TauCeti.UpperUnitriangularGroup.lastColumnHomeomorph`: splitting off the last column.
* `TauCeti.UpperUnitriangularGroup.finTwoContinuousEquiv`: the upper-unitriangular subgroup of `GL₂`
  is the additive group of the ring, as a topological group.
* `TauCeti.exists_isCompact_forall_diagonal_mul_upperRightHom_mem`: the entry `x` of the matrices
  `t * !![1, x; 0, 1]`, for `t` diagonal, in a set that is compact modulo the centre is bounded.
* `OrderIso.continuous_reindexUpperUnitriangularGroup`: order-preserving reindexing is continuous.
* `TauCeti.tendsto_diagonal_pow_mul_mul_inv_of_mem_upperUnitriangularGroup`: contraction by a
  diagonal matrix.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, first edition, Birkhäuser (1996), §VI.4,
  Example, pp.311–312, for the upper-unitriangular factor of the matrix Iwasawa decomposition.
-/

public section

open Matrix Filter Topology
open scoped Pointwise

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

/-- Over a topological ring, an upper-unitriangular matrix depends continuously on its entries above
the diagonal. -/
@[fun_prop]
theorem continuous_upperUnitriangularOfEntries {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [Ring R] [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (upperUnitriangularOfEntries : _ → upperUnitriangularGroup ι R) := by
  have hc : Continuous fun f : {p : ι × ι // p.1 < p.2} → R ↦
      ((upperUnitriangularOfEntries f : GL ι R) : Matrix ι ι R) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [coe_upperUnitriangularOfEntries_apply, unitDiagonalMatrixOfEntries_apply]
    split_ifs <;> fun_prop
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 (Units.continuous_iff.2 ⟨hc, ?_⟩)
  -- `1 - g` is strictly upper triangular, so `g⁻¹` is a finite geometric series in `1 - g`
  have hs : Continuous fun f : {p : ι × ι // p.1 < p.2} → R ↦ ∑ k ∈ Finset.range (Fintype.card ι),
      (1 - ((upperUnitriangularOfEntries f : GL ι R) : Matrix ι ι R)) ^ k := by fun_prop
  refine hs.congr fun f ↦ (Units.inv_eq_of_mul_eq_one_right ?_).symm
  have hg : IsUpperUnitriangular ((upperUnitriangularOfEntries f : GL ι R) : Matrix ι ι R) :=
    UpperUnitriangularGroup.mem_iff.1 (upperUnitriangularOfEntries f).property
  have hpow := pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero
    (blockTriangular_one.sub hg.isUpperTriangular) fun i ↦ by simp
  simpa [hpow] using mul_neg_geom_sum
    (1 - ((upperUnitriangularOfEntries f : GL ι R) : Matrix ι ι R)) (Fintype.card ι)

section LastColumn

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R] {n : ℕ}

namespace UpperUnitriangularGroup

/-- The adjacent character `u ↦ ψ (∑ᵢ aᵢ uᵢ,ᵢ₊₁)` attached to a continuous additive character `ψ` is
continuous. -/
@[fun_prop]
theorem continuous_adjacentChar {M : Type*} [Monoid M] [TopologicalSpace M] {ψ : AddChar R M}
    (hψ : Continuous ψ) (a : Fin n → R) : Continuous (adjacentChar ψ a) := by
  have hc : Continuous fun u : upperUnitriangularGroup (Fin (n + 1)) R ↦
      ((u : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :=
    Units.continuous_val.comp continuous_subtypeVal
  exact (hψ.comp (continuous_finsetSum _ fun i _ ↦
    continuous_const.mul (hc.matrix_elem i.castSucc i.succ))).congr
      fun u ↦ (adjacentChar_apply ψ a u).symm

/-- **The upper-unitriangular subgroup of `GL₂` is the additive group of the ring**, as a
topological group: the isomorphism `b ↦ !![1, b; 0, 1]` of
`TauCeti.UpperUnitriangularGroup.finTwoEquiv` is a homeomorphism. -/
noncomputable def finTwoContinuousEquiv :
    Multiplicative R ≃ₜ* upperUnitriangularGroup (Fin 2) R where
  toMulEquiv := finTwoEquiv
  continuous_toFun := by
    refine (continuous_upperUnitriangularOfEntries.comp
      (continuous_pi fun _ ↦ continuous_toAdd)).congr fun x ↦ Subtype.ext (Units.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.upperRightHom]
  continuous_invFun :=
    (continuous_ofAdd.comp
      ((Units.continuous_val.comp continuous_subtypeVal).matrix_elem 0 1)).congr
        fun u ↦ ((finTwoEquiv_symm_apply u).trans (finTwoCoord_apply u)).symm

@[simp]
theorem coe_finTwoContinuousEquiv_apply (b : Multiplicative R) :
    (finTwoContinuousEquiv b : GL (Fin 2) R) = GeneralLinearGroup.upperRightHom b.toAdd :=
  coe_finTwoEquiv_apply b

@[simp]
theorem finTwoContinuousEquiv_symm_apply (u : upperUnitriangularGroup (Fin 2) R) :
    finTwoContinuousEquiv.symm u = finTwoCoord u :=
  finTwoEquiv_symm_apply u

/-- **Splitting off the last column** is a homeomorphism: `(v, y) ↦ L(v, y) = [[v, y], [0, 1]]`
identifies `Uₙ(R) × Rⁿ` with `Uₙ₊₁(R)` as topological spaces. -/
noncomputable def lastColumnHomeomorph : upperUnitriangularGroup (Fin n) R × (Fin n → R) ≃ₜ
    upperUnitriangularGroup (Fin (n + 1)) R where
  toEquiv := lastColumnEquiv
  continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.2 <|
    ((continuous_subtypeVal.comp continuous_fst).leftCornerGL continuous_snd).congr
      fun p ↦ (coe_lastColumnEquiv p).symm
  continuous_invFun := by
    have hc : Continuous fun u : upperUnitriangularGroup (Fin (n + 1)) R ↦
        ((u : GL (Fin (n + 1)) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :=
      Units.continuous_val.comp continuous_subtypeVal
    have hi (u : upperUnitriangularGroup (Fin (n + 1)) R) (i j : Fin n) :
        ((((lastColumnEquiv.symm u).1 : GL (Fin n) R)⁻¹ : GL (Fin n) R) :
            Matrix (Fin n) (Fin n) R) i j =
          (((u⁻¹ : upperUnitriangularGroup (Fin (n + 1)) R) : GL (Fin (n + 1)) R) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) R) i.castSucc j.castSucc := by
      rw [← coe_lastColumnEquiv_symm_fst_apply, lastColumnEquiv_symm_inv_fst, Subgroup.coe_inv]
    refine .prodMk (.subtype_mk (Units.continuous_iff.2 ⟨continuous_matrix fun i j ↦ ?_,
      continuous_matrix fun i j ↦ ?_⟩) _) (continuous_pi fun i ↦ ?_)
    · exact (hc.matrix_elem _ _).congr fun u ↦ (coe_lastColumnEquiv_symm_fst_apply u i j).symm
    · exact ((hc.comp continuous_inv).matrix_elem _ _).congr fun u ↦ (hi u i j).symm
    · exact (hc.matrix_elem _ _).congr fun u ↦ (lastColumnEquiv_symm_snd_apply u i).symm

/-- The homeomorphism `lastColumnHomeomorph` is the bijection `lastColumnEquiv`. -/
@[simp]
theorem coe_lastColumnHomeomorph :
    ⇑(lastColumnHomeomorph (R := R) (n := n)) = lastColumnEquiv :=
  (rfl)

/-- The inverse of `lastColumnHomeomorph` is the inverse of the bijection `lastColumnEquiv`. -/
@[simp]
theorem coe_lastColumnHomeomorph_symm :
    ⇑(lastColumnHomeomorph (R := R) (n := n)).symm = lastColumnEquiv.symm :=
  (rfl)

end UpperUnitriangularGroup

/-- If `t * !![1, x; 0, 1]` with `t` diagonal lies in a subset `C * Z` of `GL₂` that is compact
modulo the centre `Z`, then `x` lies in a compact set that depends only on `C`: it is the ratio of
the entries `(0, 1)` and `(0, 0)` of an upper triangular element of `C`. -/
theorem exists_isCompact_forall_diagonal_mul_upperRightHom_mem {F : Type*} [Field F]
    [TopologicalSpace F] [T1Space F] [ContinuousMul F] [ContinuousInv₀ F] {C : Set (GL (Fin 2) F)}
    (hC : IsCompact C) : ∃ X : Set F, IsCompact X ∧ ∀ (t : Fin 2 → Fˣ) (x : F),
      GeneralLinearGroup.diagonal t * GeneralLinearGroup.upperRightHom x ∈
        C * (Subgroup.center (GL (Fin 2) F) : Set (GL (Fin 2) F)) → x ∈ X := by
  have hcont (i j : Fin 2) :
      Continuous fun g : GL (Fin 2) F ↦ (g : Matrix (Fin 2) (Fin 2) F) i j :=
    Units.continuous_val.matrix_elem i j
  have hD : IsCompact (C ∩ {g | (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0}) :=
    hC.inter_right (isClosed_singleton.preimage (hcont 1 0))
  refine ⟨_, hD.image_of_continuousOn (f := fun g : GL (Fin 2) F ↦
    (g : Matrix (Fin 2) (Fin 2) F) 0 1 / (g : Matrix (Fin 2) (Fin 2) F) 0 0)
    ((hcont 0 1).continuousOn.div (hcont 0 0).continuousOn fun g hg h0 ↦ g.det_ne_zero ?_), ?_⟩
  · rw [Matrix.det_fin_two, h0, show (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 from hg.2]
    simp
  rintro t x ⟨c, hc, z, hz, h⟩
  obtain ⟨h01, h10, h11⟩ := GeneralLinearGroup.mem_center_iff_entries.1 hz
  have hz₀ : (z : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := fun h0 ↦ z.det_ne_zero <| by
    simp [Matrix.det_fin_two, h0, h01]
  have e (i j : Fin 2) := congr((($h : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) i j)
  have e00 : (c : Matrix (Fin 2) (Fin 2) F) 0 0 * (z : Matrix (Fin 2) (Fin 2) F) 0 0 = t 0 := by
    simpa [Matrix.mul_apply, h10, GeneralLinearGroup.upperRightHom] using e 0 0
  have e01 : (c : Matrix (Fin 2) (Fin 2) F) 0 1 * (z : Matrix (Fin 2) (Fin 2) F) 0 0 = t 0 * x := by
    simpa [Matrix.mul_apply, h01, ← h11, GeneralLinearGroup.upperRightHom] using e 0 1
  have e10 : (c : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
    simpa [Matrix.mul_apply, h10, hz₀, GeneralLinearGroup.upperRightHom] using e 1 0
  have hc₀ : (c : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := fun h0 ↦ (t 0).ne_zero <| by
    rw [← e00, h0, zero_mul]
  refine ⟨c, ⟨hc, e10⟩, ?_⟩
  rw [div_eq_iff hc₀]
  refine mul_right_cancel₀ hz₀ ?_
  rw [e01, mul_assoc, e00, mul_comm]

end LastColumn

end TauCeti

/-- Order-preserving reindexing of upper-unitriangular matrices is continuous. -/
theorem OrderIso.continuous_reindexUpperUnitriangularGroup {m m' R : Type*} [Fintype m]
    [Fintype m'] [LinearOrder m] [LinearOrder m'] [Ring R] [TopologicalSpace R] (e : m ≃o m') :
    Continuous (e.reindexUpperUnitriangularGroup R) := by
  have h : Continuous (Units.map (reindexRingEquiv R e.toEquiv : Matrix m m R →* Matrix m' m' R)) :=
    Continuous.units_map _ (continuous_id.matrix_reindex _ _)
  exact continuous_induced_rng.2 <| (h.comp continuous_subtypeVal).congr fun g ↦
    Units.ext (by simp)
