/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL
import TauCeti.LinearAlgebra.Matrix.HermiteNormalForm.Valuation.Pair
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Triangular decomposition of matrices over the finite adeles

Let `R` be a Dedekind domain with fraction field `K`, `𝔸_f` its finite adeles and `Ô = ∏_v 𝒪_v`
the integral finite adeles. Although `Ô` is far from a valuation ring (it has many idempotents),
it is a *valuation pair* inside `𝔸_f` (`Subring.IsValuationPair`): any two finite adeles are
`Ô`-multiples of a single one, obtained by choosing place by place the one of larger absolute
value. Indeed `Ô` is the pullback, along the injection of `𝔸_f` into the full product `∏_v K_v`,
of the product `∏_v 𝒪_v` of the valuation subrings, which is a valuation pair
(`Subring.IsValuationPair.pi`, `Subring.IsValuationPair.comap`,
`IsDedekindDomain.FiniteAdeleRing.isValuationPair_integralAdeles`).

Row reduction over a valuation pair (`Subring.IsValuationPair.exists_mul_blockTriangular`) then
gives the Iwasawa decomposition of matrices over `𝔸_f` along any flag of coordinate subspaces:
for an integer grading `deg` of the index set, every square matrix `Z` over `𝔸_f` becomes, after
multiplication on the right by a matrix of `GL_n(Ô)`, a matrix `b` such that `b` and `b⁻¹` have
degree `≥ 0`, that is, are block triangular for the blocks of equal degree
(`Matrix.raisesDegree_zero_iff_blockTriangular`). For `Z` invertible, `b = Z k` is a basis of the
`Ô`-lattice `Z Ôⁿ` adapted to the flag of the grades.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.exists_raisesDegree_mul_integralGL`: for every square matrix
  `Z` over `𝔸_f` there is `k ∈ GL_n(Ô)` such that `Z k` and `(Z k)⁻¹` have degree `≥ 0`.
* `IsDedekindDomain.FiniteAdeleRing.exists_mem_range_integralGL_mul_mem_blockTriangularGroup`: every
  element of `GL_n(𝔸_f)` is the product of an element of `GL_n(Ô)` and one of a given standard
  parabolic subgroup `P(𝔸_f)`.
* `IsDedekindDomain.FiniteAdeleRing.compactSpace_quotient_blockTriangularGroup`: the quotient
  `GL_n(𝔸_f) ⧸ P(𝔸_f)` is compact if the local integer rings are.
* `IsDedekindDomain.FiniteAdeleRing.ofAdicCompletionGL_mem_upperTriangularGroup_iff`,
  `IsDedekindDomain.FiniteAdeleRing.diag_ofAdicCompletionGL`: upper triangular matrices with
  trivial components away from one place, and their diagonals.

## References

* J. Tits, *Reductive groups over local fields*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33 (1979), §3.3.2, for the Iwasawa decomposition.
* N. Bourbaki, *Commutative Algebra*, Chapter VI (valuation rings and finitely generated ideals).

The statement `IsDedekindDomain.FiniteAdeleRing.exists_raisesDegree_mul_integralGL` corresponds to
`New.Grading.exists_basis_hasDegreeGe` in `src/Lib/Weil/Periods/GradedLattice.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0), stated there for the grade of a graded
hermitian space. The proof here is independent: it goes through valuation pairs.
-/

public section

open Matrix TauCeti

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

variable (K) in
/-- **Iwasawa decomposition over the finite adeles.** For an integer grading `deg` of a finite
index type `ι` and a square matrix `Z` over `𝔸_f`, some `k ∈ GL_ι(Ô)` makes both `b = Z k` and
`b⁻¹` of degree `≥ 0`: their entry in row `r` and column `s` vanishes whenever
`deg r < deg s`. -/
theorem exists_raisesDegree_mul_integralGL {ι : Type*} [Fintype ι] [DecidableEq ι] (deg : ι → ℤ)
    (Z : Matrix ι ι (FiniteAdeleRing R K)) :
    ∃ k : GL ι (integralAdeles R K),
      (Z * (integralGL K ι k).val).RaisesDegree deg 0 ∧
        (Z * (integralGL K ι k).val)⁻¹.RaisesDegree deg 0 := by
  obtain ⟨k, hk⟩ :=
    (isValuationPair_integralAdeles R K).exists_mul_blockTriangular (OrderDual.toDual ∘ deg) Z
  -- `k` lives in `GL ι` of the subring `(integralAdeles R K).toSubring`, whose underlying subtype
  -- is that of `integralAdeles R K`; `Subalgebra.toSubring_subtype` identifies the inclusions.
  rw [Subalgebra.toSubring_subtype] at hk
  have hb : (Z * (integralGL K ι k).val).RaisesDegree deg 0 := by
    rw [integralGL_def, raisesDegree_zero_iff_blockTriangular]
    exact hk
  exact ⟨k, hb, hb.inv⟩

/-- **The Iwasawa decomposition** for a standard parabolic subgroup of `GL_ι(𝔸_f)`: every `g` is
`k * p` with `k ∈ GL_ι(Ô)` and `p` block upper triangular. -/
theorem exists_mem_range_integralGL_mul_mem_blockTriangularGroup {ι α : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder α] (b : ι → α) (g : GL ι (FiniteAdeleRing R K)) :
    ∃ k ∈ (integralGL K ι (R := R)).range, ∃ p ∈ blockTriangularGroup (FiniteAdeleRing R K) b,
      g = k * p := by
  obtain ⟨W, hW⟩ := (isValuationPair_integralAdeles R K).exists_blockTriangular_mul b g.val
  -- `W` lives in `GL ι` of the subring `(integralAdeles R K).toSubring`, whose underlying subtype
  -- is that of `integralAdeles R K`; `Subalgebra.toSubring_subtype` identifies the inclusions.
  rw [Subalgebra.toSubring_subtype] at hW
  refine ⟨(integralGL K ι W)⁻¹, inv_mem ⟨W, rfl⟩, integralGL K ι W * g,
    mem_blockTriangularGroup_iff.2 ?_, (inv_mul_cancel_left _ g).symm⟩
  rw [integralGL_def]
  exact hW

/-- **The partial flag varieties of `GL_ι` over the finite adeles are compact** if the local integer
rings are, for instance over a number field: the quotient by a standard parabolic subgroup is
compact. -/
instance compactSpace_quotient_blockTriangularGroup {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [LinearOrder α] [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
    (b : ι → α) :
    CompactSpace (GL ι (FiniteAdeleRing R K) ⧸ blockTriangularGroup (FiniteAdeleRing R K) b) := by
  refine QuotientGroup.compactSpace_of_isCompact_mul_eq_univ (isCompact_range_integralGL K ι) <|
    Set.eq_univ_of_forall fun g ↦ ?_
  obtain ⟨k, hk, p, hp, rfl⟩ := exists_mem_range_integralGL_mul_mem_blockTriangularGroup b g
  exact Set.mul_mem_mul hk hp

/-- The full flag variety of `GL_ι` over the finite adeles is compact if the local integer rings
are. -/
instance compactSpace_quotient_upperTriangularGroup {ι : Type*} [Fintype ι] [LinearOrder ι]
    [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)] :
    CompactSpace (GL ι (FiniteAdeleRing R K) ⧸ upperTriangularGroup ι (FiniteAdeleRing R K)) := by
  rw [← blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id]
  infer_instance

section OfAdicCompletion

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (v : HeightOneSpectrum R)

/-- A matrix over the completion at `v`, extended by the identity matrix at the other places, is
upper triangular exactly if the matrix is. -/
-- Not a simp lemma: `UpperTriangularGroup.mem_iff` already rewrites the left-hand side.
theorem ofAdicCompletionGL_mem_upperTriangularGroup_iff {g : GL ι (v.adicCompletion K)} :
    ofAdicCompletionGL K v g ∈ upperTriangularGroup ι (FiniteAdeleRing R K) ↔
      g ∈ upperTriangularGroup ι (v.adicCompletion K) := by
  refine ⟨fun h ↦ ?_, fun h ↦ UpperTriangularGroup.mem_iff.2 fun i j hij ↦ ext K fun u ↦ ?_⟩
  · simpa using
      (UpperTriangularGroup.map (proj K v : _ →+* v.adicCompletion K) ⟨_, h⟩).property
  · rw [apply_eq_map_proj_apply]
    obtain rfl | hu := eq_or_ne u v
    · simpa using UpperTriangularGroup.mem_iff.1 h hij
    · rw [map_proj_ofAdicCompletionGL_of_ne hu]
      simp [(show j < i from hij).ne']

/-- The diagonal of a matrix over the completion at `v`, extended by the identity matrix at the
other places. -/
@[simp]
theorem diag_ofAdicCompletionGL (b : upperTriangularGroup ι (v.adicCompletion K))
    (h : ofAdicCompletionGL K v b ∈ upperTriangularGroup ι (FiniteAdeleRing R K)) (i : ι) :
    UpperTriangularGroup.diag ⟨ofAdicCompletionGL K v b, h⟩ i =
      unitsOfAdicCompletion K v (UpperTriangularGroup.diag b i) := by
  ext : 1
  rw [UpperTriangularGroup.diag_apply_val]
  refine ext K fun u ↦ ?_
  rw [apply_eq_map_proj_apply]
  obtain rfl | hu := eq_or_ne u v
  · simp
  · rw [map_proj_ofAdicCompletionGL_of_ne hu]
    simp [ofAdicCompletion_apply_of_ne K hu]

end OfAdicCompletion

end IsDedekindDomain.FiniteAdeleRing
