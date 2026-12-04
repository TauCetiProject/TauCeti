/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import TauCeti.Data.Finsupp.Weight
import TauCeti.Data.Set.Infinite
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Double points in degree two

A polynomial of total degree at most two lies in the kernel of the first-jet map
`TauCeti.firstJetMap P 2` exactly when it is singular, that is vanishes together with its first
partial derivatives, at every point `P i`. This file computes the rank of the first-jet matrix in
degree two at an explicit configuration, and deduces the rank that `q` double points attain in
degree two in `r` variables:
`(r + 2).choose 2 - (r + 2 - min q (r + 1)).choose 2`.

The configuration is `TauCeti.originAndBasisVectors R S`, the origin of `σ → R` together with
the standard basis vectors `eⱼ` for the variables `j` in a set `S`. A polynomial of degree at most
two singular at the origin has no constant and no linear term, so it is a quadratic form `Q`; it is
then singular at `eⱼ` exactly when the coefficients of `Xⱼ ^ 2` (the value `Q(eⱼ)`) and of
`Xⱼ Xₐ` for `a ≠ j` (the derivative `∂ₐQ(eⱼ)`) vanish. Hence the kernel consists of the quadratic
forms in the variables outside `S`, of dimension `(card Sᶜ).multichoose 2`
(`TauCeti.ker_firstJetMap_originAndBasisVectors`). This holds over every commutative semiring; no
division by two is needed, because the value at `eⱼ` already gives the coefficient of `Xⱼ ^ 2`.

With `card S = q - 1`, these `q` points attain the rank above. For `q ≥ r + 1`, the origin and all
`r` basis vectors already admit no singular polynomial of degree at most two
(`TauCeti.firstJetMap_originAndBasisVectors_univ_injective`), so adding further distinct points,
which exist over an infinite field, keeps the full rank `(r + 2).choose 2`.

This is the rank of `q` general double points of projective space `ℙʳ` on quadrics: a quadric
singular at `q` general points is singular along their linear span. It is smaller than the
expected rank `min ((r + 2).choose 2) (q (r + 1))` exactly when `2 ≤ q ≤ r`, the quadratic
exceptions of the Alexander–Hirschowitz theorem. This file proves that the rank is attained at
explicit distinct points; it does not prove that no configuration does better.

## Main definitions

* `TauCeti.originAndBasisVectors R S`: the origin together with the basis vectors `eⱼ`, `j ∈ S`.

## Main results

* `TauCeti.ker_firstJetMap_originAndBasisVectors`: the polynomials of degree at most two singular
  at these points are the quadratic forms in the variables outside `S`.
* `TauCeti.rank_firstJetMatrix_originAndBasisVectors`: the rank of their first-jet matrix in
  degree two is `(card σ + 2).choose 2 - (card Sᶜ).multichoose 2`.
* `TauCeti.firstJetMap_originAndBasisVectors_univ_injective`: no nonzero polynomial of degree at
  most two is singular at the origin and at all basis vectors.
* `TauCeti.exists_injective_firstJetMap_two_injective`: over an infinite field, at least `r + 1`
  distinct points in `r ≥ 1` variables can be chosen with no singular polynomial of degree at most
  two.
* `TauCeti.exists_injective_rank_firstJetMatrix_two_eq`: over an infinite field, every number `q`
  of distinct points in `r ≥ 1` variables is realized with rank
  `(r + 2).choose 2 - (r + 2 - min q (r + 1)).choose 2` in degree two.

## References

* M. C. Brambilla, G. Ottaviani, *On the Alexander–Hirschowitz theorem*, J. Pure Appl. Algebra
  212 (2008), no. 5, 1229–1251, §3.
-/

public section

namespace TauCeti

open MvPolynomial

variable {ι σ R k : Type*}

section CommSemiring

variable [CommSemiring R]

variable [DecidableEq σ]

variable (R) in
/-- The origin of `σ → R` together with the standard basis vectors `eⱼ = Pi.single j 1` for the
variables `j ∈ S`, indexed by `Option S`: `none` is the origin and `some j` is `eⱼ`. -/
def originAndBasisVectors (S : Set σ) : Option S → σ → R :=
  fun i ↦ i.elim 0 fun j ↦ Pi.single (j : σ) 1

variable (R) in
@[simp]
theorem originAndBasisVectors_none (S : Set σ) : originAndBasisVectors R S none = 0 :=
  (rfl)

variable (R) in
@[simp]
theorem originAndBasisVectors_some (S : Set σ) (j : S) :
    originAndBasisVectors R S (some j) = Pi.single (j : σ) 1 :=
  (rfl)

variable (R) in
/-- Over a nontrivial semiring, the origin and the basis vectors are distinct points. -/
theorem originAndBasisVectors_injective [Nontrivial R] (S : Set σ) :
    Function.Injective (originAndBasisVectors R S) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · simpa using congr_fun h j
  · simpa using congr_fun h i
  · simp only [originAndBasisVectors_some] at h
    exact congrArg some (Subtype.ext ((Pi.single_left_inj one_ne_zero).1 h))

/-- A polynomial of total degree at most two is singular, that is vanishes together with all its
first partial derivatives, at the origin and at the basis vectors `eⱼ` for `j ∈ S` exactly when it
is a quadratic form in the variables outside `S`: its exponents have degree two and avoid `S`. -/
theorem ker_firstJetMap_originAndBasisVectors (S : Set σ) :
    LinearMap.ker (firstJetMap (originAndBasisVectors R S) 2) =
      (restrictSupport R {s : σ →₀ ℕ | ↑s.support ⊆ Sᶜ ∧ s.degree = 2}).comap
        (restrictTotalDegree σ R 2).subtype := by
  ext f
  rw [mem_ker_firstJetMap_iff, Submodule.mem_comap, Submodule.subtype_apply,
    mem_restrictSupport_iff, Option.forall]
  simp only [originAndBasisVectors_none, originAndBasisVectors_some, Subtype.forall,
    eval_zero, constantCoeff_eq, coeff_pderiv, zero_add, Finsupp.coe_zero, Pi.zero_apply,
    Nat.cast_zero, mul_one]
  constructor
  · rintro ⟨⟨h0, h1⟩, hS⟩
    -- The conditions at the origin kill the constant and linear terms.
    have hhom := isHomogeneous_two_of_mem_restrictTotalDegree f.property h0 h1
    have hdeg (s : σ →₀ ℕ) (hs : s ∈ (f : MvPolynomial σ R).support) : s.degree = 2 := by
      rw [Finsupp.degree_apply, hhom.degree_eq_sum_deg_support hs]
    -- A remaining exponent `eₐ + eⱼ` with `j ∈ S` is killed by the conditions at `eⱼ`.
    intro s hs
    refine ⟨fun j hj hjS ↦ ?_, hdeg s hs⟩
    have hsplit := Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.1 hj)
    obtain ⟨a, ha⟩ : ∃ a, s - Finsupp.single j 1 = Finsupp.single a 1 := by
      refine (Finsupp.sum_eq_one_iff _).1 ?_
      rw [Finsupp.sum, ← Finsupp.degree_apply]
      have h := congrArg Finsupp.degree hsplit
      rw [map_add, Finsupp.degree_single, hdeg s hs] at h
      omega
    rw [ha] at hsplit
    apply mem_support_iff.1 hs
    rw [← hsplit]
    rcases eq_or_ne a j with rfl | haj
    · rw [← Finsupp.single_add, hhom.coeff_single_eq_eval]
      exact (hS a hjS).1
    · have h := (hS j hjS).2 a
      simpa [hhom.eval_single_one_pderiv, Finsupp.single_eq_of_ne haj,
        add_comm (Finsupp.single j 1)] using h
  · intro hf
    have hz {s : σ →₀ ℕ} (hs : ¬(↑s.support ⊆ Sᶜ ∧ s.degree = 2)) :
        (f : MvPolynomial σ R).coeff s = 0 :=
      notMem_support_iff.1 fun h ↦ hs (hf h)
    have hhom := isHomogeneous_two_of_mem_restrictTotalDegree f.property (hz (by simp))
      fun a ↦ hz (by simp)
    refine ⟨⟨hz (by simp), fun a ↦ hz (by simp)⟩, fun j hjS ↦ ⟨?_, fun a ↦ ?_⟩⟩
    · rw [← hhom.coeff_single_eq_eval]
      exact hz fun h ↦ h.1 (by simp) hjS
    · rw [hhom.eval_single_one_pderiv, hz fun h ↦ h.1 (by simp) hjS, zero_mul]

end CommSemiring

section CommRing

variable [CommRing R] [DecidableEq σ]

/-- No nonzero polynomial of total degree at most two is singular at the origin and at all basis
vectors: the first-jet map of these points in degree two is injective. -/
theorem firstJetMap_originAndBasisVectors_univ_injective :
    Function.Injective (firstJetMap (originAndBasisVectors R (Set.univ : Set σ)) 2) := by
  rw [← LinearMap.ker_eq_bot, ker_firstJetMap_originAndBasisVectors, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_comap, Submodule.subtype_apply, mem_restrictSupport_iff] at hf
  rw [Submodule.mem_bot]
  refine Subtype.ext (support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun s hs ↦ ?_))
  obtain ⟨hsupp, hdeg⟩ := hf hs
  rw [Set.compl_univ, Set.subset_empty_iff, Finset.coe_eq_empty, Finsupp.support_eq_empty] at hsupp
  simp [hsupp] at hdeg

end CommRing

section Field

variable [Field k]

/-- The polynomials of total degree at most two in `card σ` variables form a space of dimension
`(card σ + 2).choose 2`. -/
private theorem finrank_restrictTotalDegree_two [Fintype σ] :
    Module.finrank k (restrictTotalDegree σ k 2) = (Fintype.card σ + 2).choose 2 := by
  rw [finrank_restrictTotalDegree, Nat.add_comm 2 (Fintype.card σ)]
  exact Nat.choose_symm_add

/-- The rank of the first-jet matrix in degree two of the origin and the basis vectors `eⱼ`,
`j ∈ S`, is the number `(card σ + 2).choose 2` of monomials of degree at most two minus the number
`(card Sᶜ).multichoose 2` of quadratic monomials in the variables outside `S`. -/
theorem rank_firstJetMatrix_originAndBasisVectors [Fintype σ] [DecidableEq σ] (S : Set σ) :
    (firstJetMatrix (originAndBasisVectors k S) 2).rank =
      (Fintype.card σ + 2).choose 2 - Sᶜ.ncard.multichoose 2 := by
  have hle : restrictSupport k {s : σ →₀ ℕ | ↑s.support ⊆ Sᶜ ∧ s.degree = 2} ≤
      restrictTotalDegree σ k 2 := by
    rw [restrictTotalDegree_eq_restrictSupport]
    exact fun f hf ↦ (mem_restrictSupport_iff _).2
      (((mem_restrictSupport_iff _).1 hf).trans fun s hs ↦ hs.2.le)
  have hker : Module.finrank k (LinearMap.ker (firstJetMap (originAndBasisVectors k S) 2)) =
      Sᶜ.ncard.multichoose 2 := by
    rw [ker_firstJetMap_originAndBasisVectors, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq,
      finrank_restrictSupport, Nat.card_coe_set_eq, Finsupp.ncard_setOf_support_subset_degree_eq]
  have hdom := finrank_restrictTotalDegree_two (k := k) (σ := σ)
  have h := (firstJetMap (originAndBasisVectors k S) 2).finrank_range_add_finrank_ker
  rw [rank_firstJetMatrix_eq_finrank_range]
  omega

/-- Over an infinite field, at least `card σ + 1` distinct points in `card σ ≥ 1` variables can be
chosen so that no nonzero polynomial of total degree at most two is singular at all of them. -/
theorem exists_injective_firstJetMap_two_injective [Infinite k] [Fintype ι] [Fintype σ]
    [Nonempty σ] (hι : Fintype.card σ + 1 ≤ Fintype.card ι) :
    ∃ P : ι → σ → k, Function.Injective P ∧ Function.Injective (firstJetMap P 2) := by
  classical
  have h₀ := firstJetMap_originAndBasisVectors_univ_injective (R := k) (σ := σ)
  set C := originAndBasisVectors k (Set.univ : Set σ)
  -- Further distinct points outside the finitely many points of `C`.
  have hinf : (Set.range C)ᶜ.Infinite := (Set.finite_range C).infinite_compl
  obtain ⟨g, hg, hgC⟩ :=
    (Set.forall_exists_injective_iff_infinite _).2 hinf (Fintype.card ι - (Fintype.card σ + 1))
  have hP : Function.Injective (Sum.elim C g) :=
    (originAndBasisVectors_injective k _).sumElim hg fun a b h ↦ hgC b ⟨a, h⟩
  let e : ι ≃ Option (Set.univ : Set σ) ⊕ Fin (Fintype.card ι - (Fintype.card σ + 1)) :=
    Fintype.equivOfCardEq <| by simp; omega
  refine ⟨Sum.elim C g ∘ e, hP.comp e.injective, ?_⟩
  -- A polynomial singular at all the points is singular at the points of `C`.
  rw [← Sum.elim_comp_inl C g, firstJetMap_comp, LinearMap.coe_comp] at h₀
  rw [firstJetMap_comp, LinearMap.coe_comp]
  exact (LinearMap.funLeft_injective_of_surjective _ _ _ e.surjective).comp h₀.of_comp

/-- **Double points in degree two.** Over an infinite field, for `q = card ι` and `r = card σ ≥ 1`,
there are `q` distinct points in `r` variables whose first-jet matrix in degree two has rank
`(r + 2).choose 2 - (r + 2 - min q (r + 1)).choose 2`. This is the expected rank
`min ((r + 2).choose 2) (q (r + 1))` unless `2 ≤ q ≤ r`, where it is smaller. -/
theorem exists_injective_rank_firstJetMatrix_two_eq [Infinite k] [Fintype ι] [Fintype σ]
    [Nonempty σ] :
    ∃ P : ι → σ → k, Function.Injective P ∧
      (firstJetMatrix P 2).rank = (Fintype.card σ + 2).choose 2 -
        (Fintype.card σ + 2 - min (Fintype.card ι) (Fintype.card σ + 1)).choose 2 := by
  classical
  rcases le_or_gt (Fintype.card ι) (Fintype.card σ + 1) with hι | hι
  · rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
    · -- No points: the matrix has no rows.
      have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
      refine ⟨isEmptyElim, fun a ↦ isEmptyElim a, ?_⟩
      have hrank := Matrix.rank_le_card_height (firstJetMatrix (isEmptyElim : ι → σ → k) 2)
      rw [Fintype.card_prod, h0, zero_mul] at hrank
      simp [Nat.le_zero.1 hrank]
    · -- The origin and `q - 1` basis vectors.
      obtain ⟨S, -, hS⟩ := Set.exists_subset_card_eq (s := (Set.univ : Set σ))
        (n := Fintype.card ι - 1) (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; omega)
      have hSc : Sᶜ.ncard = Fintype.card σ - (Fintype.card ι - 1) := by
        have := Set.ncard_add_ncard_compl S
        rw [Nat.card_eq_fintype_card] at this
        omega
      let e : ι ≃ Option S := Fintype.equivOfCardEq <| by
        rw [Fintype.card_option, Fintype.card_eq_nat_card (α := S), Nat.card_coe_set_eq, hS]
        omega
      refine ⟨originAndBasisVectors k S ∘ e,
        (originAndBasisVectors_injective k S).comp e.injective, ?_⟩
      rw [rank_firstJetMatrix_comp_equiv, rank_firstJetMatrix_originAndBasisVectors, hSc,
        min_eq_left hι, Nat.multichoose_eq]
      congr 2
      omega
  · obtain ⟨P, hP, hinj⟩ := exists_injective_firstJetMap_two_injective (k := k) hι.le
    refine ⟨P, hP, ?_⟩
    rw [rank_firstJetMatrix_eq_finrank_range, LinearMap.finrank_range_of_inj hinj,
      finrank_restrictTotalDegree_two, min_eq_right hι.le,
      Nat.choose_eq_zero_of_lt (by omega : Fintype.card σ + 2 - (Fintype.card σ + 1) < 2),
      Nat.sub_zero]

end Field

end TauCeti
