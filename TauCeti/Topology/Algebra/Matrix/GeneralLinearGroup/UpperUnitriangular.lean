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
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.LastColumn
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup.ToGL
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.UpperTriangular
import TauCeti.Topology.Algebra.Group.Conjugacy
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Corner
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Elementary
import TauCeti.Topology.Instances.Matrix

/-!
# The topology of the upper-unitriangular group

Over a ring whose points are closed, upper-unitriangular matrices are a closed subset of the
general linear group. Their diagonal entries equal one and their entries below the diagonal
vanish. Continuity of ring operations is not required.
In particular they form a locally compact group if the general linear group is locally compact.

Over a commutative ring with separately continuous multiplication, conjugation by the powers of a
diagonal matrix `diag(s i)` contracts each upper-unitriangular matrix to `1` when the ratios
`s i / s j` for `i < j` are topologically nilpotent. A topologically nilpotent unit gives such a
tuple `s` (`IsTopologicallyNilpotent.exists_forall_lt_isTopologicallyNilpotent_mul_inv`). If there
is one, and the group is locally compact and nonarchimedean, then it follows that the group is the
union of its compact open subgroups.

Let `ψ` be a continuous additive character of a topological ring `R` such that every continuous
additive character of `R` is a shift `x ↦ ψ (a x)`. Then every continuous character of `Uₙ₊₁(R)`
is `u ↦ ψ (∑ᵢ aᵢ uᵢ,ᵢ₊₁)` for some coefficients `a`.

Over a topological ring, splitting off the last column of an upper-unitriangular matrix of size
`n + 1` is a homeomorphism with the product of the upper-unitriangular matrices of size `n` and the
columns of length `n`.

## Main results

* `TauCeti.isClosed_upperUnitriangularGroup`: the closedness instance.
* `TauCeti.continuous_upperUnitriangularOfEntries`: over a topological ring, an upper-unitriangular
  matrix depends continuously on its entries above the diagonal.
* `TauCeti.UpperUnitriangularGroup.continuous_adjacentChar`: continuity of adjacent characters.
* `TauCeti.UpperUnitriangularGroup.adjacentContinuousChar`: the adjacent character of a continuous
  additive character, as a continuous homomorphism.
* `TauCeti.UpperUnitriangularGroup.exists_eq_adjacentContinuousChar`: every continuous character of
  `Uₙ₊₁(R)` has coefficients.
* `TauCeti.UpperUnitriangularGroup.lastColumnHomeomorph`: splitting off the last column.
* `TauCeti.UpperUnitriangularGroup.finTwoContinuousMulEquiv`: the upper-unitriangular subgroup
  of `GL₂` is the additive group of the ring, as a topological group.
* `OrderIso.continuous_reindexUpperUnitriangularGroup`: order-preserving reindexing is continuous.
* `TauCeti.tendsto_diagonal_pow_mul_mul_inv_of_mem_upperUnitriangularGroup`: contraction by a
  diagonal matrix.
* `TauCeti.UpperUnitriangularGroup.exists_mem_compactOpenSubgroup`: given such a tuple `s`,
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

/-- Upper-unitriangular matrices have determinant one, so they lie in the image of the continuous
inclusion of the special linear group. -/
theorem upperUnitriangularGroup_le_range_toGLContinuousMonoidHom {ι R : Type*} [Fintype ι]
    [LinearOrder ι] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    upperUnitriangularGroup ι R ≤
      ((SpecialLinearGroup.toGLContinuousMonoidHom : SpecialLinearGroup ι R →ₜ* GL ι R) :
        SpecialLinearGroup ι R →* GL ι R).range := by
  rw [SpecialLinearGroup.toMonoidHom_toGLContinuousMonoidHom]
  exact SpecialLinear.UpperTriangular.upperUnitriangularGroup_le_range_toGL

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

/-- Let `s` be a tuple of units such that `s i / s j` is topologically nilpotent for all `i < j`,
and suppose that the upper-unitriangular group is locally compact and nonarchimedean. Then every
upper-unitriangular matrix lies in a compact open subgroup of that group. -/
theorem UpperUnitriangularGroup.exists_mem_compactOpenSubgroup {ι R : Type*} [Fintype ι]
    [LinearOrder ι] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [NonarchimedeanGroup (upperUnitriangularGroup ι R)]
    [WeaklyLocallyCompactSpace (upperUnitriangularGroup ι R)]
    {s : ι → Rˣ} (hs : ∀ ⦃i j⦄, i < j → IsTopologicallyNilpotent ((s i * (s j)⁻¹ : Rˣ) : R))
    (u : upperUnitriangularGroup ι R) :
    ∃ L : CompactOpenSubgroup (upperUnitriangularGroup ι R), u ∈ L := by
  obtain ⟨K⟩ : Nonempty (CompactOpenSubgroup (upperUnitriangularGroup ι R)) := inferInstance
  let e (k : ℕ) := (upperUnitriangularGroup ι R).normalizerConj
    (⟨GeneralLinearGroup.diagonal s, diagGL_mem_normalizer s⟩ ^ k)
  -- a power of `diag(s)` conjugates `u` into `K`
  have htend : Tendsto (fun k ↦ e k u) atTop (𝓝 1) := by
    refine tendsto_subtype_rng.2 ((tendsto_diagonal_pow_mul_mul_inv_of_mem_upperUnitriangularGroup
      hs u.property).congr fun k ↦ ?_)
    simp [e]
  obtain ⟨k, hk⟩ := (htend.eventually K.mem_nhds_one).exists
  exact ⟨(e k).compactOpenSubgroupOrderIso.symm K,
    ((e k).mem_compactOpenSubgroupOrderIso_symm K).2 hk⟩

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

/-- The continuous character `u ↦ ψ (∑ᵢ aᵢ uᵢ,ᵢ₊₁)` of `Uₙ₊₁(R)` attached to a continuous additive
character `ψ` and coefficients `a`. -/
def adjacentContinuousChar {M : Type*} [Monoid M] [TopologicalSpace M] {ψ : AddChar R M}
    (hψ : Continuous ψ) (a : Fin n → R) : upperUnitriangularGroup (Fin (n + 1)) R →ₜ* M :=
  ⟨adjacentChar ψ a, continuous_adjacentChar hψ a⟩

/-- The homomorphism underlying `adjacentContinuousChar hψ a` is `adjacentChar ψ a`. -/
@[simp]
theorem toMonoidHom_adjacentContinuousChar {M : Type*} [Monoid M] [TopologicalSpace M]
    {ψ : AddChar R M} (hψ : Continuous ψ) (a : Fin n → R) :
    ((adjacentContinuousChar hψ a : _ →ₜ* M) : upperUnitriangularGroup (Fin (n + 1)) R →* M) =
      adjacentChar ψ a :=
  (rfl)

@[simp]
theorem adjacentContinuousChar_apply {M : Type*} [Monoid M] [TopologicalSpace M] {ψ : AddChar R M}
    (hψ : Continuous ψ) (a : Fin n → R) (u : upperUnitriangularGroup (Fin (n + 1)) R) :
    adjacentContinuousChar hψ a u = adjacentChar ψ a u :=
  (rfl)

/-- **The continuous characters of `Uₙ₊₁(R)`.** If every continuous additive character of `R` is a
shift of `ψ`, then every continuous character of `Uₙ₊₁(R)` with values in the same commutative
monoid is `u ↦ ψ (∑ᵢ aᵢ uᵢ,ᵢ₊₁)` for some coefficients `a`. -/
theorem exists_eq_adjacentContinuousChar {M : Type*} [CommMonoid M] [TopologicalSpace M]
    {ψ : AddChar R M} (hψ : Continuous ψ)
    (hsurj : ∀ χ : AddChar R M, Continuous χ → ∃ a, χ = ψ.mulShift a)
    (χ : upperUnitriangularGroup (Fin (n + 1)) R →ₜ* M) :
    ∃ a, χ = adjacentContinuousChar hψ a := by
  have hcont (i : Fin n) : Continuous (χ.toMonoidHom.simpleRootChar i) := by
    refine Continuous.congr (χ.continuous_toFun.comp (continuous_induced_rng.2 ?_)) fun c ↦
      (MonoidHom.simpleRootChar_apply χ.toMonoidHom i c).symm
    exact (continuous_transvectionUnit i.castSucc_lt_succ.ne).congr fun c ↦
      (coe_transvection i.castSucc_lt_succ c).symm
  choose a ha using fun i ↦ hsurj _ (hcont i)
  exact ⟨a, ContinuousMonoidHom.toMonoidHom_injective (eq_adjacentChar_iff.2 ha)⟩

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

end LastColumn

section FinTwo

variable {R : Type*} [Ring R] [TopologicalSpace R] [IsTopologicalRing R]

namespace UpperUnitriangularGroup

/-- **The upper-unitriangular subgroup of `GL₂` is the additive group of the ring**, as a
topological group: the isomorphism `b ↦ !![1, b; 0, 1]` of
`TauCeti.UpperUnitriangularGroup.finTwoMulEquiv` is a homeomorphism. -/
noncomputable def finTwoContinuousMulEquiv :
    Multiplicative R ≃ₜ* upperUnitriangularGroup (Fin 2) R where
  toMulEquiv := finTwoMulEquiv
  continuous_toFun := continuous_induced_rng.2 <|
    (GeneralLinearGroup.continuous_upperRightHom.comp continuous_toAdd).congr
      fun b ↦ (coe_finTwoMulEquiv_apply b).symm
  continuous_invFun :=
    (continuous_ofAdd.comp
      ((Units.continuous_val.comp continuous_subtypeVal).matrix_elem 0 1)).congr
        fun u ↦ ((finTwoMulEquiv_symm_apply u).trans (finTwoCoord_apply u)).symm

@[simp]
theorem coe_finTwoContinuousMulEquiv_apply (b : Multiplicative R) :
    (finTwoContinuousMulEquiv b : GL (Fin 2) R) = GeneralLinearGroup.upperRightHom b.toAdd :=
  coe_finTwoMulEquiv_apply b

@[simp]
theorem finTwoContinuousMulEquiv_symm_apply (u : upperUnitriangularGroup (Fin 2) R) :
    finTwoContinuousMulEquiv.symm u = finTwoCoord u :=
  finTwoMulEquiv_symm_apply u

/-- An element of `U₂(R)` is recovered from its upper right entry. -/
@[simp]
theorem finTwoContinuousMulEquiv_ofAdd_apply_zero_one (u : upperUnitriangularGroup (Fin 2) R) :
    finTwoContinuousMulEquiv (Multiplicative.ofAdd
      (((u : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1)) = u :=
  finTwoMulEquiv_ofAdd_apply_zero_one u

end UpperUnitriangularGroup

end FinTwo

end TauCeti

/-- Order-preserving reindexing of upper-unitriangular matrices is continuous. -/
theorem OrderIso.continuous_reindexUpperUnitriangularGroup {m m' R : Type*} [Fintype m]
    [Fintype m'] [LinearOrder m] [LinearOrder m'] [Ring R] [TopologicalSpace R] (e : m ≃o m') :
    Continuous (e.reindexUpperUnitriangularGroup R) := by
  have h : Continuous (Units.map (reindexRingEquiv R e.toEquiv : Matrix m m R →* Matrix m' m' R)) :=
    Continuous.units_map _ (continuous_id.matrix_reindex _ _)
  exact continuous_induced_rng.2 <| (h.comp continuous_subtypeVal).congr fun g ↦
    Units.ext (by simp)
