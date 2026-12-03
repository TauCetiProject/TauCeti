/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm
import TauCeti.RingTheory.MvPolynomial.Quotient.Basic
import TauCeti.Data.Finsupp.Order
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.MvPolynomial.Tower
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Tactic

/-!
# Zero-dimensional ideals: finite dimension and the set of points

An ideal `I` of a polynomial ring `k[X_σ]` over a field `k` is *zero-dimensional* when the
quotient `A = k[X_σ] ⧸ I` is a finite-dimensional `k`-vector space. For finitely many variables
this is equivalent to each of the following: the set of standard monomials of `I` is finite; for
every variable, some pure power of it is the leading monomial of a nonzero member of `I`; every
variable satisfies a nonzero univariate polynomial in `I`; and the set of points of `I` over an
algebraically closed extension of `k` is finite (`MonomialOrder.finiteness_tfae`).

Whatever the monomial order, the dimension of `A` is the number of standard monomials
(`MonomialOrder.finrank_quotient_eq_nat_card_standardMonomials`).

The points of `I` over a field `K` are the `k`-algebra maps `A → K`
(`MvPolynomial.zeroLocusEquivAlgHom`). Consequently a finite-dimensional quotient has at most
`finrank k A` points over every field extension `K`, by linear independence of characters.

## Main results

* `MvPolynomial.zeroLocusEquivAlgHom`: the points of `I` over `K` are the `k`-algebra maps
  `k[X_σ] ⧸ I → K`.
* `MvPolynomial.zeroLocus_map_algebraMap`: extending the coefficients does not change the points.
* `MvPolynomial.card_zeroLocus_le_finrank`, `MvPolynomial.finite_zeroLocus`: at most
  `finrank k (k[X_σ] ⧸ I)` points over `K`, and finitely many, for a finite-dimensional quotient.
* `MvPolynomial.moduleFinite_quotient_iff_forall_isIntegral`: the quotient is finite-dimensional
  exactly when each variable is integral in it.
* `MvPolynomial.moduleFinite_quotient_iff_finite_zeroLocus`: over an algebraically closed field,
  the quotient is finite-dimensional exactly when there are finitely many points.
* `MonomialOrder.finrank_quotient_eq_nat_card_standardMonomials`,
  `MonomialOrder.moduleFinite_quotient_iff_finite_standardMonomials`,
  `MonomialOrder.finite_standardMonomials_iff_forall_exists_degree_eq_single`: the combinatorial
  counterparts of finite dimension, and `MonomialOrder.finiteness_tfae` combining them.

## References

The equivalence of finite dimension and finiteness of the set of points is stated in Cox (2020),
p. 1, with a reference to Cox–Little–O'Shea; Sturmfels states the equivalence with the finiteness
of the set of standard monomials.

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 5, §3, Theorem 6.
* D. A. Cox, *Stickelberger and the Eigenvalue Theorem*, arXiv:2007.12573, p. 1.
* B. Sturmfels, *Solving Systems of Polynomial Equations*, CBMS 97, AMS 2002, Proposition 2.1.
-/

public section

open TensorProduct MvPolynomial

namespace MvPolynomial

section Points

variable {k : Type*} [Field k] {σ : Type*} (K : Type*) [Field K] [Algebra k K]
  {I : Ideal (MvPolynomial σ k)}

/-- The points over `K` of an ideal `I` of `k[X_σ]` are the `k`-algebra maps from the quotient
`k[X_σ] ⧸ I` to `K`: a point `a` gives the map sending the class of `p` to its value `p(a)`,
and a map `φ` gives the point `i ↦ φ (X i)`. -/
noncomputable def zeroLocusEquivAlgHom (I : Ideal (MvPolynomial σ k)) :
    ↥(zeroLocus K I) ≃ (MvPolynomial σ k ⧸ I →ₐ[k] K) where
  toFun a := Ideal.Quotient.liftₐ I (aeval (R := k) (S₁ := K) (a : σ → K))
    fun p hp => mem_zeroLocus_iff.1 a.property p hp
  invFun φ :=
    ⟨fun i => φ (Ideal.Quotient.mk I (X i)), fun p hp => by
      have h : aeval (fun i => φ (Ideal.Quotient.mk I (X i))) p = φ (Ideal.Quotient.mk I p) := by
        rw [MvPolynomial.algHom_ext (R := k) (f := aeval _) (g := φ.comp (Ideal.Quotient.mkₐ k I))
          (fun i => by simp)]
        rfl
      rw [h, show Ideal.Quotient.mk I p = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hp, map_zero]⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    have h := congrFun (congrArg
      (fun f : MvPolynomial σ k →ₐ[k] K => (f : MvPolynomial σ k → K))
      (Ideal.Quotient.liftₐ_comp I (aeval (R := k) (S₁ := K) (a : σ → K))
        fun p hp => mem_zeroLocus_iff.1 a.property p hp)) (X i)
    simpa using h
  right_inv φ := by
    apply Ideal.Quotient.algHom_ext k
    rw [Ideal.Quotient.liftₐ_comp]
    exact MvPolynomial.algHom_ext (R := k) (f := aeval _)
      (g := φ.comp (Ideal.Quotient.mkₐ k I)) fun i => by simp

/-- The `k`-algebra map of a point evaluates at the point. -/
@[simp]
theorem zeroLocusEquivAlgHom_apply (a : ↥(zeroLocus K I)) (p : MvPolynomial σ k) :
    zeroLocusEquivAlgHom K I a (Ideal.Quotient.mk I p) = aeval (a : σ → K) p := by
  simp only [zeroLocusEquivAlgHom, Equiv.coe_fn_mk, Ideal.Quotient.liftₐ_apply]
  exact Ideal.Quotient.lift_mk _ _ _

/-- The point of a `k`-algebra map is given by its values on the variables. -/
@[simp]
theorem zeroLocusEquivAlgHom_symm_apply (φ : MvPolynomial σ k ⧸ I →ₐ[k] K) (i : σ) :
    ((zeroLocusEquivAlgHom K I).symm φ : σ → K) i = φ (Ideal.Quotient.mk I (X i)) :=
  (rfl)

/-- Extending the coefficients to `K` does not change the points over `K`. -/
theorem zeroLocus_map_algebraMap (I : Ideal (MvPolynomial σ k)) :
    zeroLocus K (I.map (map (algebraMap k K))) = zeroLocus K I := by
  refine le_antisymm ((le_zeroLocus_iff_le_vanishingIdeal).2 ?_)
    ((le_zeroLocus_iff_le_vanishingIdeal).2 ?_)
  · intro p hp
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [← aeval_map_algebraMap (R := k) K]
    exact hx _ (Ideal.mem_map_of_mem _ hp)
  · rw [Ideal.map_le_iff_le_comap]
    intro p hp
    rw [Ideal.mem_comap, mem_vanishingIdeal_iff]
    intro x hx
    rw [aeval_map_algebraMap (R := k) K]
    exact hx p hp

/-- A finite-dimensional quotient has at most `finrank k (k[X_σ] ⧸ I)` points over `K`. -/
theorem card_zeroLocus_le_finrank (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] :
    Nat.card (zeroLocus K I) ≤ Module.finrank k (MvPolynomial σ k ⧸ I) :=
  calc Nat.card ↥(zeroLocus K I) = Nat.card (MvPolynomial σ k ⧸ I →ₐ[k] K) :=
        Nat.card_congr (zeroLocusEquivAlgHom K I)
    _ ≤ Module.finrank k (MvPolynomial σ k ⧸ I) := card_algHom_le_finrank k _ K

/-- A finite-dimensional quotient has finitely many points over `K`. -/
theorem finite_zeroLocus (I : Ideal (MvPolynomial σ k))
    [Module.Finite k (MvPolynomial σ k ⧸ I)] :
    (zeroLocus K I).Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv _ (zeroLocusEquivAlgHom K I).symm)

end Points

section Integrality

variable {k : Type*} [CommRing k] {σ : Type*} [Finite σ] {I : Ideal (MvPolynomial σ k)}

/-- For a finite type of variables `σ`, a quotient of `k[X_σ]` is a finite `k`-module exactly when
the class of every variable is integral over `k`. -/
theorem moduleFinite_quotient_iff_forall_isIntegral :
    Module.Finite k (MvPolynomial σ k ⧸ I) ↔ ∀ i, IsIntegral k (Ideal.Quotient.mk I (X i)) := by
  constructor
  · intro h i
    exact IsIntegral.of_finite k _
  · intro h
    have htop : Algebra.adjoin k (Set.range fun i => Ideal.Quotient.mk I (X i)) = ⊤ := by
      rw [Algebra.adjoin_range_eq_range_aeval, ← MvPolynomial.mkₐ_eq_aeval,
        (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective k I)]
    have hfin := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range _)
      (fun x hx => by obtain ⟨i, rfl⟩ := Set.mem_range.1 hx; exact h i)
    rw [htop] at hfin
    have := hfin
    exact Module.Finite.equiv Subalgebra.topEquiv.toLinearEquiv

end Integrality

section Finiteness

variable {k : Type*} [Field k] {σ : Type*} [Finite σ] {I : Ideal (MvPolynomial σ k)}

/-- **The finiteness theorem.** Over an algebraically closed field `K` over `k`, the quotient of
`k[X_σ]` by an ideal `I` is finite-dimensional exactly when `I` has finitely many points in
`K^σ`. -/
theorem moduleFinite_quotient_iff_finite_zeroLocus (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] (I : Ideal (MvPolynomial σ k)) :
    Module.Finite k (MvPolynomial σ k ⧸ I) ↔ (zeroLocus K I).Finite := by
  refine ⟨fun _ => finite_zeroLocus K I, fun hpts => ?_⟩
  classical
  -- By the Nullstellensatz, each variable is integral over `K` in the quotient by the
  -- extension of `I` to `K`.
  have hint : ∀ i, IsIntegral K (Ideal.Quotient.mk (I.map (map (algebraMap k K))) (X i)) := by
    intro i
    -- A monic polynomial in one variable vanishing at the `i`-th coordinates of the points.
    obtain ⟨q, hq, hq0⟩ : ∃ q : Polynomial K, q.Monic ∧
        ∀ a ∈ zeroLocus K I, (Polynomial.aeval (a i)) q = 0 :=
      ⟨∏ b ∈ hpts.toFinset, (Polynomial.X - Polynomial.C (b i)),
        Polynomial.monic_prod_X_sub_C _ _, fun a ha => by
        rw [map_prod]
        exact Finset.prod_eq_zero (hpts.mem_toFinset.2 ha) (by simp)⟩
    have hrad : (Polynomial.aeval (X i : MvPolynomial σ K)) q ∈
        (I.map (map (algebraMap k K))).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) (k := K), mem_vanishingIdeal_iff]
      intro a ha
      rw [zeroLocus_map_algebraMap K I] at ha
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      exact hq0 a ha
    obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.1 hrad
    refine ⟨q ^ n, hq.pow n, ?_⟩
    have hmem : Ideal.Quotient.mk (I.map (map (algebraMap k K)))
        ((Polynomial.aeval (X i : MvPolynomial σ K)) q) ^ n = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 hn
    rw [Polynomial.eval₂_pow, ← Ideal.Quotient.mkₐ_eq_mk K _, ← Polynomial.aeval_def,
      Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk K _]
    exact hmem
  -- The extension of `I` to `K` has a finite-dimensional quotient over `K`. It is the base
  -- change of the quotient of `I`, and a `k`-basis of the quotient stays a `K`-basis after
  -- extending the scalars, so that basis is finite.
  have hJ : Module.Finite K (MvPolynomial σ K ⧸ I.map (map (algebraMap k K))) :=
    moduleFinite_quotient_iff_forall_isIntegral.2 hint
  have hK : Module.Finite K (K ⊗[k] (MvPolynomial σ k ⧸ I)) := by
    have e : (MvPolynomial σ K ⧸ I.map (map (algebraMap k K))) ≃ₗ[K]
        K ⊗[k] (MvPolynomial σ k ⧸ I) :=
      AlgEquiv.toLinearEquiv (R := K) (A₂ := K ⊗[k] (MvPolynomial σ k ⧸ I))
        (I.tensorQuotientMvPolynomialEquiv (A := k) (B := K)).symm
    have := hJ
    exact Module.Finite.equiv e
  have b := Module.Free.chooseBasis k (MvPolynomial σ k ⧸ I)
  have := Module.Finite.finite_basis (b.baseChange K)
  exact Module.Finite.of_basis b

end Finiteness

end MvPolynomial

namespace MonomialOrder

open MvPolynomial

variable {k R : Type*} [Field k] [CommSemiring R] {σ : Type*}

/-- Over a field, the standard monomials of an ideal form a basis of the quotient, for any
monomial order: the dimension of the quotient is the number of standard monomials. -/
theorem finrank_quotient_eq_nat_card_standardMonomials (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ k)) :
    Module.finrank k (MvPolynomial σ k ⧸ I) = Nat.card (m.standardMonomials I) :=
  Module.finrank_eq_nat_card_basis
    ((m.isGroebnerBasis_self I).basisQuotient fun _ _ hg => (m.isUnit_leadingCoeff).2 hg)

/-- The quotient of a polynomial ring over a field by an ideal is finite-dimensional exactly when
the ideal has finitely many standard monomials. -/
theorem moduleFinite_quotient_iff_finite_standardMonomials (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ k)) :
    Module.Finite k (MvPolynomial σ k ⧸ I) ↔ (m.standardMonomials I).Finite := by
  have hb : Module.Basis (m.standardMonomials I) k (MvPolynomial σ k ⧸ I) :=
    (m.isGroebnerBasis_self I).basisQuotient fun _ _ hg => (m.isUnit_leadingCoeff).2 hg
  constructor
  · intro h
    have hfin := Module.Finite.finite_basis hb
    exact Set.finite_coe_iff.mp hfin
  · intro h
    have := Set.finite_coe_iff.2 h
    exact Module.Finite.of_basis hb

/-- An ideal has finitely many standard monomials exactly when for every variable some pure power
of it is the leading monomial of a nonzero member of the ideal. -/
theorem finite_standardMonomials_iff_forall_exists_degree_eq_single (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ R)) [Finite σ] :
    (m.standardMonomials I).Finite ↔
      ∀ i, ∃ n : ℕ, ∃ p ∈ I, p ≠ 0 ∧ m.degree p = Finsupp.single i n := by
  constructor
  · intro h i
    -- Some pure power of `X i` is not standard: the pure powers are pairwise distinct.
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Finsupp.single i n ∉ m.standardMonomials I := by
      by_contra hcon
      push Not at hcon
      exact (Set.infinite_range_of_injective fun a b hab => by
        have := congrArg (fun f : σ →₀ ℕ => f i) hab
        simpa using this) (h.subset (Set.range_subset_iff.2 hcon))
    -- It is divisible by the leading monomial of a nonzero member of the ideal, which is a
    -- smaller pure power.
    rw [MonomialOrder.mem_standardMonomials_iff] at hn
    push Not at hn
    obtain ⟨p, hp, hp0, hle⟩ := hn
    obtain ⟨k, -, hk⟩ := Finsupp.le_single_iff.1 hle
    exact ⟨k, p, hp, hp0, hk⟩
  · -- A standard monomial is below every one of these pure powers, so it lies in a finite box.
    intro h
    classical
    have : Fintype σ := Fintype.ofFinite σ
    choose n p hp hp0 hd using h
    refine Finsupp.finite_of_degree_le (∑ i, n i) |>.subset ?_
    intro c hc
    have hci : ∀ i, c i < n i := fun i => Nat.lt_of_not_ge fun hle =>
      MonomialOrder.mem_standardMonomials_iff.1 hc (p i) (hp i) (hp0 i)
        (by rw [hd i]; exact (Finsupp.single_mono hle).trans (Finsupp.single_le_iff.2 le_rfl))
    rw [Set.mem_ofPred_eq]
    calc c.degree = ∑ i, c i := Finsupp.degree_eq_sum c
      _ ≤ ∑ i, n i := Finset.sum_le_sum fun i _ => (hci i).le

/-- **The finiteness theorem for zero-dimensional ideals.** Let `k` be a field, `σ` a finite type
of variables, `m` a monomial order and `K` an algebraically closed field over `k`. For an ideal
`I` of `k[X_σ]`, the following are equivalent:

1. the quotient `k[X_σ] ⧸ I` is a finite-dimensional `k`-vector space;
2. `I` has finitely many standard monomials for `m`;
3. for every variable `i`, some pure power of `X i` is the leading monomial of a nonzero member
   of `I`;
4. for every variable `i`, some nonzero polynomial `p` in one variable satisfies `p(X i) ∈ I`;
5. `I` has finitely many points over `K`. -/
theorem finiteness_tfae [Finite σ] (m : MonomialOrder σ) (K : Type*) [Field K] [IsAlgClosed K]
    [Algebra k K] (I : Ideal (MvPolynomial σ k)) :
    List.TFAE
      [Module.Finite k (MvPolynomial σ k ⧸ I),
        (m.standardMonomials I).Finite,
        ∀ i, ∃ n : ℕ, ∃ p ∈ I, p ≠ 0 ∧ m.degree p = Finsupp.single i n,
        ∀ i, ∃ p : Polynomial k, p ≠ 0 ∧ Polynomial.aeval (X i : MvPolynomial σ k) p ∈ I,
        (zeroLocus K I).Finite] := by
  tfae_have 1 ↔ 2 := m.moduleFinite_quotient_iff_finite_standardMonomials I
  tfae_have 2 ↔ 3 := m.finite_standardMonomials_iff_forall_exists_degree_eq_single I
  tfae_have 1 ↔ 4 := by
    -- A variable is integral exactly when it satisfies a nonzero univariate polynomial in `I`.
    rw [moduleFinite_quotient_iff_forall_isIntegral]
    refine forall_congr' fun i => ⟨fun ⟨q, hq, h0⟩ => ⟨q, hq.ne_zero, ?_⟩,
      fun ⟨p, hp0, hp⟩ => ⟨p * Polynomial.C p.leadingCoeff ⁻¹,
        Polynomial.monic_mul_leadingCoeff_inv hp0, ?_⟩⟩
    · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k I]
      rwa [← Ideal.Quotient.mkₐ_eq_mk k I, ← Polynomial.aeval_def,
        Polynomial.aeval_algHom_apply] at h0
    · have hmem : Ideal.Quotient.mk I (Polynomial.aeval (X i : MvPolynomial σ k) p) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 hp
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Ideal.Quotient.mkₐ_eq_mk k I,
        ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk k I,
        hmem, zero_mul]
  tfae_have 1 ↔ 5 := moduleFinite_quotient_iff_finite_zeroLocus K I
  tfae_finish

end MonomialOrder
