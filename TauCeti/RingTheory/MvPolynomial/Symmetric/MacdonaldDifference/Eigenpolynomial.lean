/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.Combinatorics.Enumerative.Partition.Dominance
public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Commute
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Triangular
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

/-!
# The Macdonald polynomials in finitely many variables

Let `K` be a field, `q t : K`, and let `λ` be a partition of `n` with at most `N` parts. The
*Macdonald polynomial* `P_λ(x₀, …, x_{N-1}; q, t)` is the unique symmetric polynomial
`P_λ = ∑_{μ ⊴ λ} u_{λμ} m_μ` with `u_{λλ} = 1`, a combination of the monomial symmetric
polynomials `m_μ` of the partitions `μ` dominated by `λ`, that is an eigenvector of all of
Macdonald's difference operators `D_N^r` (`TauCeti.Macdonald.difference`). We prove its existence
and uniqueness whenever the diagonal coefficient `∑ᵢ q^{λᵢ} t^{N-1-i}` of `D_N^1` on `m_λ` differs
from the diagonal coefficients of the other partitions of `n` with at most `N` parts
(`TauCeti.Macdonald.exists_unique_macdonald_of_sum_ne`), in particular whenever `q` and `t` are
algebraically independent over some commutative ring, such as `ℚ`
(`TauCeti.Macdonald.exists_unique_macdonald`).
The eigenvalue of `D_N^r` on `P_λ` is `e_r(q^{λ₀} t^{N-1}, q^{λ₁} t^{N-2}, …, q^{λ_{N-1}})`
(`TauCeti.Macdonald.eq_esymm_of_difference_eq`).

## Proof

On the symmetric polynomials of degree `n`, `D_N^r` is triangular in the basis of the `m_μ` for
the dominance order, with diagonal coefficients `e_r(q^{μᵢ} t^{N-1-i})`
(`TauCeti.Macdonald.exists_algebraMap_sum_smul_msymm_eq_difference_msymm`). So if `D_N^r P = e P`,
comparing the coefficients of `m_μ` for a partition `μ` maximal among those occurring in `P`
gives `e = e_r(q^{μᵢ} t^{N-1-i})`. So if `∑ᵢ q^{λᵢ} t^{N-1-i}` differs from the diagonal
coefficients of `D_N^1` at the other partitions, a nonzero eigenvector of `D_N^1` for this
eigenvalue must contain `m_λ`.

*Existence.* The span `W` of the `m_μ` with `μ` strictly dominated by `λ` is stable under
`D_N^1`, and by the above `D_N^1 - ∑ᵢ q^{λᵢ} t^{N-1-i}` is injective, hence bijective, on `W`.
It sends `m_λ` into `W`, so `m_λ` minus a suitable element of `W` is an eigenvector of `D_N^1`.

*Joint eigenvector and uniqueness.* The eigenspace of `D_N^1` for this eigenvalue is spanned by
that eigenvector, since an eigenvector without an `m_λ` term vanishes. The operators `D_N^r`
commute with `D_N^1` (`TauCeti.Macdonald.difference_commutes`), so they preserve it.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, (3.8)–(3.10), pp. 316–317: the triangular operator `D_N^1` with distinct
  eigenvalues and its eigenvectors; §4, (4.7), p. 322, and (4.15)–(4.16), pp. 324–325: the
  Macdonald polynomials as the joint eigenfunctions of the `D_N^r`, with their eigenvalues.
-/

public section

open MvPolynomial Finset YoungDiagram

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] {n N : ℕ}

/-- The constant polynomial `a` in the fraction field of `R[x₀, …, x_{N-1}]` is the image of `a`. -/
private theorem algebraMap_C (a : R) :
    algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R)) (C a) =
      algebraMap R _ a := by
  rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

variable [IsDomain R]

/-- `D_N^r`, on the symmetric polynomials of degree `n`, as an endomorphism. -/
private theorem exists_end_algebraMap_eq_difference (q t : R) (r : ℕ) :
    ∃ T : Module.End R (symmetricHomogeneousSubmodule (Fin N) R n), ∀ p,
      algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) (T p : MvPolynomial (Fin N) R) =
        difference q t r p := by
  choose g hgs hgh hg using fun p : symmetricHomogeneousSubmodule (Fin N) R n ↦
    difference_preserves_isHomogeneous q t r p.val
      (mem_symmetricHomogeneousSubmodule.1 p.property).1
      (mem_symmetricHomogeneousSubmodule.1 p.property).2
  have hinj := IsFractionRing.injective (MvPolynomial (Fin N) R)
    (FractionRing (MvPolynomial (Fin N) R))
  refine ⟨{ toFun p := ⟨g p, mem_symmetricHomogeneousSubmodule.2 ⟨hgs p, hgh p⟩⟩
            map_add' p p' := Subtype.ext (hinj ?_)
            map_smul' a p := Subtype.ext (hinj ?_) }, hg⟩
  · simp [hg]
  · simp [hg, smul_eq_C_mul, algebraMap_C]

/-- The coefficients of `D_N^r P` at the sorted monomials, in terms of those of `P` and of an
expansion `D_N^r m_ν = ∑_λ c_{νλ} m_λ`. -/
private theorem coeff_partWeight_eq_sum {q t : R} {r : ℕ} {c : n.Partition → n.Partition → R}
    (hc : ∀ ν, algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
      (∑ μ, c ν μ • msymm (Fin N) R μ) = difference q t r (msymm (Fin N) R ν))
    {P g : MvPolynomial (Fin N) R} (hP : P ∈ symmetricHomogeneousSubmodule (Fin N) R n)
    (hg : algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) g = difference q t r P)
    {lam : n.Partition} (hlam : lam.parts.card ≤ Fintype.card (Fin N)) :
    g.coeff (partWeight (Fin N) lam) =
      ∑ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)},
        P.coeff (partWeight (Fin N) ν.val) * c ν.val lam := by
  have hg' : g = ∑ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)},
      C (P.coeff (partWeight (Fin N) ν.val)) * ∑ μ, c ν.val μ • msymm (Fin N) R μ := by
    refine IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin N) R)) ?_
    rw [hg]
    conv_lhs => rw [eq_sum_coeff_partWeight_smul_msymm hP]
    rw [difference_sum, map_sum]
    refine sum_congr rfl fun ν _ ↦ ?_
    rw [smul_eq_C_mul, difference_C_mul, map_mul, hc, algebraMap_C]
  simp [hg', coeff_C_mul, coeff_msymm_partWeight R _ lam hlam]

/-- If `D_N^r P = e P` in the fraction field, then `D_N^r` sends `P` to the polynomial `e P`. -/
private theorem algebraMap_C_mul_eq_difference {q t e : R} {r : ℕ} {P : MvPolynomial (Fin N) R}
    (h : difference q t r P = algebraMap R _ e * algebraMap _ _ P) :
    algebraMap _ (FractionRing (MvPolynomial (Fin N) R)) (C e * P) = difference q t r P := by
  rw [h, map_mul, algebraMap_C]

/-- **The eigenvalue of `D_N^r` at a dominance-maximal term**: if a symmetric homogeneous `P` with
`D_N^r P = e P` has a nonzero coefficient at the sorted monomial `x^μ`, and none at `x^ν` for the
other partitions `ν` dominating `μ`, then `e = e_r(q^{μᵢ} t^{N-1-i})`. -/
private theorem eq_esymm_of_coeff {q t e : R} {r : ℕ} {P : MvPolynomial (Fin N) R}
    (hP : P ∈ symmetricHomogeneousSubmodule (Fin N) R n)
    (h : difference q t r P = algebraMap R _ e * algebraMap _ _ P) {mu : n.Partition}
    (hmu : mu.parts.card ≤ Fintype.card (Fin N)) (hne : P.coeff (partWeight (Fin N) mu) ≠ 0)
    (hmax : ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card (Fin N) →
      P.coeff (partWeight (Fin N) ν) ≠ 0 → ν.Dominates mu → ν = mu) :
    e = ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
      q ^ (ofPartition mu).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm r := by
  choose c hc hcdiag hcdiff using
    exists_algebraMap_sum_smul_msymm_eq_difference_msymm (R := R) (n := n) (N := N) q t r
  have key := coeff_partWeight_eq_sum hcdiff hP (algebraMap_C_mul_eq_difference h) hmu
  rw [coeff_C_mul, sum_eq_single_of_mem ⟨mu, hmu⟩ (mem_univ _) fun ν _ hν ↦ ?_, hcdiag,
    mul_comm] at key
  · exact mul_left_cancel₀ hne key
  · by_contra hne'
    exact hν (Subtype.ext (hmax _ ν.property (left_ne_zero_of_mul hne')
      (hc _ _ (right_ne_zero_of_mul hne'))))

/-- **A vanishing criterion for eigenvectors of `D_N^r`**: a symmetric homogeneous `P` with
`D_N^r P = e P` is zero if `e` differs from `e_r(q^{νᵢ} t^{N-1-i})` for every `ν` whose sorted
monomial `x^ν` occurs in `P`. -/
private theorem eq_zero_of_difference_eq {q t e : R} {r : ℕ} {P : MvPolynomial (Fin N) R}
    (hP : P ∈ symmetricHomogeneousSubmodule (Fin N) R n)
    (h : difference q t r P = algebraMap R _ e * algebraMap _ _ P)
    (hsep : ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card (Fin N) →
      P.coeff (partWeight (Fin N) ν) ≠ 0 → ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
        q ^ (ofPartition ν).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm r ≠ e) :
    P = 0 := by
  open scoped PartitionLex in
  classical
  by_contra hP0
  -- Take the lexicographically largest partition `μ` whose sorted monomial occurs in `P`.
  set S := (univ : Finset {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)}).filter
    fun ν ↦ P.coeff (partWeight (Fin N) ν.val) ≠ 0
  have hS : S.Nonempty := by
    by_contra hS
    refine hP0 (eq_zero_of_forall_coeff_partWeight_eq_zero hP fun ν hν ↦ ?_)
    by_contra hν'
    exact hS ⟨⟨ν, hν⟩, mem_filter.2 ⟨mem_univ _, hν'⟩⟩
  obtain ⟨mu, hmuS, hmax⟩ := exists_max_image S Subtype.val hS
  have hmu := (mem_filter.1 hmuS).2
  refine hsep _ mu.property hmu (eq_esymm_of_coeff hP h mu.property hmu fun ν hν hνP hdom ↦ ?_).symm
  exact le_antisymm (hmax ⟨ν, hν⟩ (mem_filter.2 ⟨mem_univ _, hνP⟩))
    (Nat.Partition.lex_le_of_dominates hdom)

/-- **The eigenvalues of the Macdonald polynomials**: if `P = ∑_ν a_ν m_ν` satisfies
`D_N^r P = e P`, and `μ` is a partition with at most `N` parts such that `a_μ ≠ 0` but `a_ν = 0`
for every other partition `ν` with at most `N` parts dominating `μ`, then
`e = e_r(q^{μ₀} t^{N-1}, q^{μ₁} t^{N-2}, …, q^{μ_{N-1}})`. This applies to `μ = λ` for a
combination `P = ∑_{ν ⊴ λ} a_ν m_ν` with `a_λ = 1`, such as the Macdonald polynomial `P_λ`. -/
theorem eq_esymm_of_difference_eq {q t e : R} {r : ℕ} {a : n.Partition → R}
    (h : difference q t r (∑ ν, a ν • msymm (Fin N) R ν) =
      algebraMap R _ e * algebraMap _ _ (∑ ν, a ν • msymm (Fin N) R ν))
    {mu : n.Partition} (hmu : mu.parts.card ≤ N) (hne : a mu ≠ 0)
    (hmax : ∀ ν : n.Partition, ν.parts.card ≤ N → a ν ≠ 0 → ν.Dominates mu → ν = mu) :
    e = ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
      q ^ (ofPartition mu).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm r := by
  have hmu' : mu.parts.card ≤ Fintype.card (Fin N) := hmu.trans (Fintype.card_fin N).ge
  refine eq_esymm_of_coeff (sum_smul_msymm_mem_symmetricHomogeneousSubmodule a) h hmu'
    (by rwa [coeff_partWeight_sum_smul_msymm a hmu'])
    fun ν hν hνP ↦ hmax ν (hν.trans (Fintype.card_fin N).le)
      (by rwa [coeff_partWeight_sum_smul_msymm a hν] at hνP)

/-- The difference of two eigenvectors of `D_N^r` for the same eigenvalue is one. -/
private theorem difference_sub_eq {q t u : R} {r : ℕ} {P P' : MvPolynomial (Fin N) R}
    (h : difference q t r P = algebraMap R _ u * algebraMap _ _ P)
    (h' : difference q t r P' = algebraMap R _ u * algebraMap _ _ P') :
    difference q t r (P - P') = algebraMap R _ u * algebraMap _ _ (P - P') := by
  rw [sub_eq_add_neg, neg_eq_neg_one_mul, ← C_1, ← C_neg, difference_add, difference_C_mul, h, h',
    map_add, map_mul, algebraMap_C]
  ring

section Field

variable {K : Type*} [Field K]

/-- Let `S` act on the coordinates `x : {ν // ν.parts.card ≤ N} → K` by
`(S x)_μ = ∑_ν x_ν c_{νμ} - e x_μ`, where `c_{νμ} ≠ 0` only if `ν` dominates `μ`, and
`c_{λλ} = e`. If `S` has no nonzero kernel vector supported on the partitions strictly
dominated by `λ`, then it has a kernel vector with coordinate `1` at `λ` that is supported on
the partitions dominated by `λ`. -/
private theorem exists_apply_eq_zero_of_triangular {lam : n.Partition}
    (hlam : lam.parts.card ≤ Fintype.card (Fin N)) {c : n.Partition → n.Partition → K}
    (hc : ∀ ν mu, c ν mu ≠ 0 → ν.Dominates mu) {e : K} (hce : c lam lam = e)
    (S : Module.End K ({ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)} → K))
    (hS : ∀ x mu, S x mu = ∑ ν, x ν * c ν.val mu.val - e * x mu)
    (hinj : ∀ x, (∀ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)},
      x ν ≠ 0 → lam.StrictlyDominates ν.val) → S x = 0 → x = 0) :
    ∃ y, S y = 0 ∧ y ⟨lam, hlam⟩ = 1 ∧
      ∀ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)},
        y ν ≠ 0 → lam.Dominates ν.val := by
  -- The coordinate subspace `W` of the partitions strictly dominated by `λ`.
  set W := Submodule.pi
    {ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)} | ¬lam.StrictlyDominates ν.val}
    fun _ ↦ (⊥ : Submodule K K)
  have hmemW (x : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)} → K) :
      x ∈ W ↔ ∀ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)},
        x ν ≠ 0 → lam.StrictlyDominates ν.val := by
    simp only [W, Submodule.mem_pi, Set.mem_ofPred_eq, Submodule.mem_bot]
    exact forall_congr' fun ν ↦ not_imp_comm
  -- `W` is stable under `S`, and `S` is injective on `W`, hence onto `W`.
  have hW (x) (hx : x ∈ W) : S x ∈ W := by
    rw [hmemW] at hx ⊢
    intro mu hmu
    rw [hS] at hmu
    by_cases hxmu : x mu = 0
    · rw [hxmu, mul_zero, sub_zero] at hmu
      obtain ⟨ν, -, hν⟩ := exists_ne_zero_of_sum_ne_zero hmu
      exact (hx ν (left_ne_zero_of_mul hν)).trans_dominates (hc _ _ (right_ne_zero_of_mul hν))
    · exact hx mu hxmu
  have hsurj := (LinearMap.injOn_iff_surjOn hW).1 fun x hx x' hx' h ↦ sub_eq_zero.1 <|
    hinj _ ((hmemW _).1 (W.sub_mem hx hx')) (by rw [map_sub, h, sub_self])
  -- `S` sends the coordinate vector of `λ` into `W`.
  have hv : S (Pi.single ⟨lam, hlam⟩ 1) ∈ W := by
    rw [hmemW]
    intro mu hmu
    rw [hS, sum_eq_single_of_mem ⟨lam, hlam⟩ (mem_univ _) fun ν _ hν ↦ by
      rw [Pi.single_eq_of_ne hν, zero_mul], Pi.single_eq_same, one_mul] at hmu
    by_cases hmulam : mu = ⟨lam, hlam⟩
    · subst hmulam
      simp [hce] at hmu
    · rw [Pi.single_eq_of_ne hmulam, mul_zero, sub_zero] at hmu
      exact Nat.Partition.strictlyDominates_iff.2 ⟨hc _ _ hmu, fun h ↦ hmulam (Subtype.ext h.symm)⟩
  obtain ⟨w, hwW, hw⟩ := hsurj hv
  have hwW' := (hmemW w).1 hwW
  refine ⟨Pi.single ⟨lam, hlam⟩ 1 - w, by rw [map_sub, hw, sub_self], ?_, fun ν hν ↦ ?_⟩
  · have hwlam : w ⟨lam, hlam⟩ = 0 :=
      by_contra fun h ↦ (Nat.Partition.strictlyDominates_iff.1 (hwW' _ h)).2 rfl
    rw [Pi.sub_apply, hwlam, Pi.single_eq_same, sub_zero]
  · by_cases hwν : w ν = 0
    · rw [Pi.sub_apply, hwν, sub_zero, Pi.single_apply] at hν
      split_ifs at hν with h
      · exact h ▸ lam.dominates_refl
      · exact absurd rfl hν
    · exact (Nat.Partition.strictlyDominates_iff.1 (hwW' ν hwν)).1

/-- The eigenvector of `D_N^1` for the eigenvalue `∑ᵢ q^{λᵢ} t^{N-1-i}`, given that this value
differs from `∑ᵢ q^{νᵢ} t^{N-1-i}` for the partitions `ν` strictly dominated by `λ`: it is `m_λ`
plus a combination of the `m_ν` for those `ν`. -/
private theorem exists_coeff_eq_one_and_difference_one_eq (q t : K) {lam : n.Partition}
    (hlam : lam.parts.card ≤ Fintype.card (Fin N))
    (hsep : ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card (Fin N) → lam.StrictlyDominates ν →
      ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
        q ^ (ofPartition ν).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm 1 ≠
      ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
        q ^ (ofPartition lam).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm 1) :
    ∃ P ∈ symmetricHomogeneousSubmodule (Fin N) K n, P.coeff (partWeight (Fin N) lam) = 1 ∧
      (∀ ν : n.Partition, ν.parts.card ≤ Fintype.card (Fin N) →
        P.coeff (partWeight (Fin N) ν) ≠ 0 → lam.Dominates ν) ∧
      difference q t 1 P = algebraMap K _ (((univ : Finset (Fin N)).val.map fun i : Fin N ↦
        q ^ (ofPartition lam).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm 1) * algebraMap _ _ P := by
  set e := ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
    q ^ (ofPartition lam).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm 1
  choose c hc hcdiag hcdiff using
    exists_algebraMap_sum_smul_msymm_eq_difference_msymm (R := K) (n := n) (N := N) q t 1
  obtain ⟨T, hT⟩ := exists_end_algebraMap_eq_difference (R := K) (N := N) (n := n) q t 1
  set b := msymmBasis (Fin N) K n
  -- The coefficients of `b.equivFun.symm x` at the sorted monomials are the coordinates `x`.
  have hcoeff (x) {ν : n.Partition} (hν : ν.parts.card ≤ Fintype.card (Fin N)) :
      ((b.equivFun.symm x : symmetricHomogeneousSubmodule (Fin N) K n) :
        MvPolynomial (Fin N) K).coeff (partWeight (Fin N) ν) = x ⟨ν, hν⟩ :=
    (msymmBasis_repr_apply (b.equivFun.symm x) ⟨ν, hν⟩).symm.trans
      (by rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply])
  -- `D_N^1 - e` in these coordinates.
  set S : Module.End K ({ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)} → K) :=
    b.equivFun.toLinearMap ∘ₗ T ∘ₗ b.equivFun.symm.toLinearMap - e • LinearMap.id with hS
  have hSapply (x) (mu : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)}) :
      S x mu = ∑ ν, x ν * c ν.val mu.val - e * x mu := by
    rw [hS, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
      LinearMap.id_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply,
      msymmBasis_repr_apply,
      coeff_partWeight_eq_sum hcdiff (b.equivFun.symm x).property (hT _) mu.property]
    congr 1
    exact sum_congr rfl fun (ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)}) _ ↦ by
      rw [hcoeff x ν.property]
  have hdiff (x) (hx : S x = 0) : difference q t 1 ((b.equivFun.symm x :
      symmetricHomogeneousSubmodule (Fin N) K n) : MvPolynomial (Fin N) K) =
        algebraMap K _ e * algebraMap _ _ (b.equivFun.symm x : MvPolynomial (Fin N) K) := by
    rw [hS, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
      LinearMap.id_apply] at hx
    rw [← hT, ← b.equivFun.symm_apply_apply (T _), hx, map_smul, Submodule.coe_smul,
      smul_eq_C_mul, map_mul, algebraMap_C]
  -- A kernel vector supported strictly below `λ` vanishes, by the separation hypothesis.
  have hinj (x) (hx : ∀ ν : {ν : n.Partition // ν.parts.card ≤ Fintype.card (Fin N)},
      x ν ≠ 0 → lam.StrictlyDominates ν.val) (hSx : S x = 0) : x = 0 := by
    have h := eq_zero_of_difference_eq (b.equivFun.symm x).property (hdiff x hSx)
      fun ν hν hxν ↦ hsep ν hν (hx ⟨ν, hν⟩ (by rwa [hcoeff x hν] at hxν))
    rw [← b.equivFun.apply_symm_apply x, show b.equivFun.symm x = 0 from Subtype.ext h, map_zero]
  obtain ⟨y, hy, hylam, hytri⟩ :=
    exists_apply_eq_zero_of_triangular hlam hc (hcdiag lam) S hSapply hinj
  exact ⟨_, (b.equivFun.symm y).property, by rw [hcoeff y hlam, hylam],
    fun ν hν hne ↦ hytri ⟨ν, hν⟩ (by rwa [hcoeff y hν] at hne), hdiff y hy⟩

/-- A joint eigenvector of all the `D_N^r`: if `P` is an eigenvector of `D_N^1` whose eigenvalue
`∑ᵢ q^{λᵢ} t^{N-1-i}` is simple, in the sense that it differs from the diagonal coefficient of
every other partition, and `P` has the coefficient `1` at `x^λ`, then `P` is an eigenvector of
every `D_N^r`, since `D_N^r` commutes with `D_N^1`. -/
private theorem exists_difference_eq_of_difference_one_eq {q t : K} {lam : n.Partition}
    (hsep : ∀ ν : n.Partition, ν.parts.card ≤ Fintype.card (Fin N) → ν ≠ lam →
      ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
        q ^ (ofPartition ν).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm 1 ≠
      ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
        q ^ (ofPartition lam).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm 1)
    {P : MvPolynomial (Fin N) K} (hP : P ∈ symmetricHomogeneousSubmodule (Fin N) K n)
    (hPlam : P.coeff (partWeight (Fin N) lam) = 1)
    (hPeig : difference q t 1 P = algebraMap K _ (((univ : Finset (Fin N)).val.map fun i : Fin N ↦
      q ^ (ofPartition lam).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm 1) * algebraMap _ _ P)
    (r : ℕ) : ∃ u : K, difference q t r P = algebraMap K _ u * algebraMap _ _ P := by
  set e := ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
    q ^ (ofPartition lam).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm 1
  obtain ⟨g, hgs, hgh, hg⟩ := difference_preserves_isHomogeneous q t r P
    (mem_symmetricHomogeneousSubmodule.1 hP).1 (mem_symmetricHomogeneousSubmodule.1 hP).2
  -- `g = D_N^r P` is an eigenvector of `D_N^1` for the same eigenvalue.
  have hgeig := difference_commutes q t r 1 (mem_symmetricHomogeneousSubmodule.1 hP).1 hg
    (algebraMap_C_mul_eq_difference hPeig)
  rw [difference_C_mul, ← hg] at hgeig
  have hCP : difference q t 1 (C (g.coeff (partWeight (Fin N) lam)) * P) =
      algebraMap K _ e * algebraMap _ _ (C (g.coeff (partWeight (Fin N) lam)) * P) := by
    rw [difference_C_mul, hPeig, map_mul, algebraMap_C]
    ring
  -- So `g - g_λ P` is an eigenvector without an `m_λ` term, hence zero.
  have hgP := sub_eq_zero.1 (eq_zero_of_difference_eq (Submodule.sub_mem _
    (mem_symmetricHomogeneousSubmodule.2 ⟨hgs, hgh⟩)
      (smul_eq_C_mul P _ ▸ Submodule.smul_mem _ (g.coeff (partWeight (Fin N) lam)) hP))
    (difference_sub_eq hgeig hCP) fun ν hν hne ↦ hsep ν hν fun h ↦ hne (by
      rw [h, AddMonoidAlgebra.coeff_sub_apply, coeff_C_mul, hPlam, mul_one, sub_self]))
  refine ⟨g.coeff (partWeight (Fin N) lam), ?_⟩
  rw [← hg]
  conv_lhs => rw [hgP]
  rw [map_mul, algebraMap_C]

/-- **Existence and uniqueness of the Macdonald polynomials.** Let `λ` be a partition of `n` with
at most `N` parts, and suppose that `∑ᵢ q^{λᵢ} t^{N-1-i}`, the diagonal coefficient of `D_N^1` on
`m_λ`, differs from `∑ᵢ q^{νᵢ} t^{N-1-i}` for every other partition `ν` of `n` with at most `N`
parts. Then there is a unique polynomial `P = ∑_{ν ⊴ λ} a_ν m_ν` with `a_λ = 1` that is an
eigenvector of all of Macdonald's difference operators `D_N^r`. -/
theorem exists_unique_macdonald_of_sum_ne (q t : K) {lam : n.Partition}
    (hlam : lam.parts.card ≤ N)
    (hsep : ∀ ν : n.Partition, ν.parts.card ≤ N → ν ≠ lam →
      ∑ i : Fin N, q ^ (ofPartition ν).rowLen i * t ^ (N - 1 - (i : ℕ)) ≠
        ∑ i : Fin N, q ^ (ofPartition lam).rowLen i * t ^ (N - 1 - (i : ℕ))) :
    ∃! P : MvPolynomial (Fin N) K,
      (∃ a : n.Partition → K, a lam = 1 ∧ (∀ ν, a ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, a ν • msymm (Fin N) K ν) ∧
      ∀ r, ∃ e : K, difference q t r P =
        algebraMap K (FractionRing (MvPolynomial (Fin N) K)) e *
          algebraMap (MvPolynomial (Fin N) K) (FractionRing (MvPolynomial (Fin N) K)) P := by
  have hlam' : lam.parts.card ≤ Fintype.card (Fin N) := hlam.trans (Fintype.card_fin N).ge
  have hesymm (ν : n.Partition) : ((univ : Finset (Fin N)).val.map fun i : Fin N ↦
      q ^ (ofPartition ν).rowLen i * t ^ (N - 1 - (i : ℕ))).esymm 1 =
        ∑ i : Fin N, q ^ (ofPartition ν).rowLen i * t ^ (N - 1 - (i : ℕ)) := by
    rw [Multiset.esymm_one, Finset.sum_map_val]
  have hsep' (ν : n.Partition) (hν : ν.parts.card ≤ Fintype.card (Fin N)) (hne : ν ≠ lam) :=
    (hesymm ν).trans_ne ((hsep ν (hν.trans (Fintype.card_fin N).le) hne).trans_eq
      (hesymm lam).symm)
  -- A monic dominance-triangular eigenvector of `D_N^1` has the eigenvalue `e_1(q^{λᵢ} t^{N-1-i})`.
  have heig {a : n.Partition → K} (ha : a lam = 1) (htri : ∀ ν, a ν ≠ 0 → lam.Dominates ν)
      {u : K} (h : difference q t 1 (∑ ν, a ν • msymm (Fin N) K ν) =
        algebraMap K _ u * algebraMap _ _ (∑ ν, a ν • msymm (Fin N) K ν)) :=
    eq_esymm_of_coeff (sum_smul_msymm_mem_symmetricHomogeneousSubmodule a) h hlam'
      (by rw [coeff_partWeight_sum_smul_msymm a hlam', ha]; exact one_ne_zero)
      fun ν hν hνP hdom ↦
        hdom.antisymm (htri ν (by rwa [coeff_partWeight_sum_smul_msymm a hν] at hνP))
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨P, hP, hPlam, hPtri, hPeig⟩ := exists_coeff_eq_one_and_difference_one_eq q t hlam'
      fun ν hν hdom ↦ hsep' ν hν fun h ↦ (Nat.Partition.strictlyDominates_iff.1 hdom).2 h.symm
    classical
    refine ⟨P, ⟨fun ν ↦ if ν.parts.card ≤ N then P.coeff (partWeight (Fin N) ν) else 0,
      by simp [hlam, hPlam], fun ν hν ↦ ?_, ?_⟩,
      exists_difference_eq_of_difference_one_eq hsep' hP hPlam hPeig⟩
    · dsimp only at hν
      split_ifs at hν with h
      exacts [hPtri ν (h.trans (Fintype.card_fin N).ge) hν, absurd rfl hν]
    · rw [sum_smul_msymm_eq_sum_subtype]
      conv_lhs => rw [eq_sum_coeff_partWeight_smul_msymm hP]
      exact sum_congr rfl fun ν _ ↦ by
        rw [ite_eq_left (ν.property.trans (Fintype.card_fin N).le)]
  · -- The difference of two such polynomials is an eigenvector of `D_N^1` without `m_λ` term.
    rintro _ _ ⟨⟨a, ha, htri, rfl⟩, he⟩ ⟨⟨a', ha', htri', rfl⟩, he'⟩
    obtain ⟨u, hu⟩ := he 1
    obtain ⟨u', hu'⟩ := he' 1
    rw [heig ha' htri' hu'] at hu'
    rw [heig ha htri hu] at hu
    refine sub_eq_zero.1 (eq_zero_of_difference_eq (Submodule.sub_mem _
      (sum_smul_msymm_mem_symmetricHomogeneousSubmodule a)
      (sum_smul_msymm_mem_symmetricHomogeneousSubmodule a')) (difference_sub_eq hu hu')
      fun ν hν hne ↦ hsep' ν hν ?_)
    rintro rfl
    rw [AddMonoidAlgebra.coeff_sub_apply, coeff_partWeight_sum_smul_msymm _ hlam',
      coeff_partWeight_sum_smul_msymm _ hlam', ha, ha', sub_self] at hne
    exact hne rfl

/-- **Existence and uniqueness of the Macdonald polynomials** `P_λ(x₀, …, x_{N-1}; q, t)` for
`q` and `t` algebraically independent over a commutative ring `A`, for instance over `ℚ`, or over
`ZMod p` in characteristic `p`: for every partition `λ` with at most `N` parts there is a unique
polynomial `P = ∑_{ν ⊴ λ} a_ν m_ν` with `a_λ = 1` that is an eigenvector of all of Macdonald's
difference operators `D_N^r`. -/
theorem exists_unique_macdonald {A : Type*} [CommRing A] [Algebra A K] (q t : K)
    (hqt : AlgebraicIndependent A ![q, t]) {lam : n.Partition} (hlam : lam.parts.card ≤ N) :
    ∃! P : MvPolynomial (Fin N) K,
      (∃ a : n.Partition → K, a lam = 1 ∧ (∀ ν, a ν ≠ 0 → lam.Dominates ν) ∧
        P = ∑ ν, a ν • msymm (Fin N) K ν) ∧
      ∀ r, ∃ e : K, difference q t r P =
        algebraMap K (FractionRing (MvPolynomial (Fin N) K)) e *
          algebraMap (MvPolynomial (Fin N) K) (FractionRing (MvPolynomial (Fin N) K)) P := by
  have : Nontrivial A := (algebraMap A K).domain_nontrivial
  refine exists_unique_macdonald_of_sum_ne q t hlam fun ν hν hne h ↦ hne ?_
  -- The two sums are the values at `(q, t)` of polynomials in `A[X][Y]`, which are then equal.
  let E (mu : n.Partition) : MvPolynomial (Fin 2) A :=
    ∑ i : Fin N, X 0 ^ (ofPartition mu).rowLen i * X 1 ^ (N - 1 - (i : ℕ))
  have hE (mu : n.Partition) : aeval ![q, t] (E mu) =
      ∑ i : Fin N, q ^ (ofPartition mu).rowLen i * t ^ (N - 1 - (i : ℕ)) := by
    simp [E]
  have hEq : E ν = E lam := hqt (by rw [hE, hE, h])
  refine injOn_sum_C_X_pow_mul_X_pow (R := A) hν hlam ?_
  simpa [E] using congrArg (aeval ![(.C .X : Polynomial (Polynomial A)), .X]) hEq

end Field

end TauCeti.Macdonald
