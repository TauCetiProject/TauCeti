/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Int.Interval
import TauCeti.Data.Finsupp.Order
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Size bounds for polynomial expressions and relations

An integer polynomial has size at most `g` if its total degree is at most `g` and the sum of the
absolute values of its coefficients is at most `2^g`. In a commutative ring, an element has size at
most `g` over a set if it is the value of such a polynomial in elements of the set. Equivalently,
it is a sum of at most `2^g` signed products, each with at most `g` factors from the set.

For a tuple over a commutative ring, a relation of size at most `g` is a polynomial vanishing at
the tuple whose expression in the variables and the allowed constants has size at most `g`.
These relations specify which equations are imposed when studying infinitesimal deformations.

The definitions follow `Size.PolySizeLE` and `Size.smallPolyValues` in
[abc-lean](https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16),
in `src/Definitions/Size/Polynomial.lean` and `src/Lib/Elimination/Ball.lean`.
-/

public section

open scoped BigOperators

namespace MvPolynomial

variable {σ τ : Type*}

/-- The sum of the absolute values of the coefficients of an integer polynomial. -/
noncomputable def coeffNatAbsSum (p : MvPolynomial σ ℤ) : ℕ :=
  (AddMonoidAlgebra.coeff p).sum fun _ c ↦ c.natAbs

/-- The coefficient sum as a sum over the monomial support. -/
theorem coeffNatAbsSum_def (p : MvPolynomial σ ℤ) :
    p.coeffNatAbsSum = ∑ m ∈ p.support, (p.coeff m).natAbs := (rfl)

/-- The zero polynomial has coefficient sum zero. -/
@[simp]
theorem coeffNatAbsSum_zero : (0 : MvPolynomial σ ℤ).coeffNatAbsSum = 0 := by
  simp [coeffNatAbsSum_def]

/-- The coefficient sum of a monomial is the absolute value of its coefficient. -/
@[simp]
theorem coeffNatAbsSum_monomial (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).coeffNatAbsSum = c.natAbs := by
  classical
  exact sum_monomial_eq (b := fun _ (c : ℤ) ↦ c.natAbs) rfl

/-- The coefficient sum of a constant polynomial is the absolute value of that constant. -/
@[simp]
theorem coeffNatAbsSum_intCast (c : ℤ) :
    (c : MvPolynomial σ ℤ).coeffNatAbsSum = c.natAbs := by
  rw [← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) c]
  exact coeffNatAbsSum_monomial 0 c

/-- A variable has coefficient sum one. -/
@[simp]
theorem coeffNatAbsSum_X (i : σ) : (X i : MvPolynomial σ ℤ).coeffNatAbsSum = 1 :=
  coeffNatAbsSum_monomial _ 1

/-- Each coefficient is bounded in absolute value by the coefficient sum. -/
theorem natAbs_coeff_le_coeffNatAbsSum (p : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ p.coeffNatAbsSum := by
  by_cases hm : m ∈ p.support
  · rw [coeffNatAbsSum_def]
    exact Finset.single_le_sum (f := fun m ↦ (p.coeff m).natAbs) (fun _ _ ↦ Nat.zero_le _) hm
  · simp [notMem_support_iff.mp hm]

/-- The coefficient sum is subadditive. -/
theorem coeffNatAbsSum_add_le (p q : MvPolynomial σ ℤ) :
    (p + q).coeffNatAbsSum ≤ p.coeffNatAbsSum + q.coeffNatAbsSum := by
  rw [coeffNatAbsSum, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index_le (fun _ ↦ rfl) fun _ ↦ Int.natAbs_add_le

/-- The coefficient sum of a polynomial sum is bounded by the sum of the coefficient sums. -/
theorem coeffNatAbsSum_finsetSum_le {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ ℤ) :
    (∑ i ∈ s, p i).coeffNatAbsSum ≤ ∑ i ∈ s, (p i).coeffNatAbsSum :=
  s.le_sum_of_subadditive coeffNatAbsSum coeffNatAbsSum_zero.le coeffNatAbsSum_add_le p

/-- The coefficient sum is submultiplicative. -/
theorem coeffNatAbsSum_mul_le (p q : MvPolynomial σ ℤ) :
    (p * q).coeffNatAbsSum ≤ p.coeffNatAbsSum * q.coeffNatAbsSum := by
  rw [mul_def, Finsupp.sum, coeffNatAbsSum_def p, coeffNatAbsSum_def q, Finset.sum_mul]
  refine (coeffNatAbsSum_finsetSum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [Finsupp.sum, Finset.mul_sum]
  exact (coeffNatAbsSum_finsetSum_le _ _).trans_eq
    (Finset.sum_congr rfl fun n _ ↦ by simp [Int.natAbs_mul])

/-- Identifying variables can only decrease the coefficient sum. -/
theorem coeffNatAbsSum_rename_le (f : σ → τ) (p : MvPolynomial σ ℤ) :
    (rename f p).coeffNatAbsSum ≤ p.coeffNatAbsSum := by
  have he : rename f p = ∑ m ∈ p.support, monomial (m.mapDomain f) (p.coeff m) := by
    simp only [← rename_monomial, ← map_sum, support_sum_monomial_coeff]
  rw [he]
  exact (coeffNatAbsSum_finsetSum_le _ _).trans_eq
    (Finset.sum_congr rfl fun m _ ↦ coeffNatAbsSum_monomial _ _)

/-- A polynomial has size at most `g` when its degree is at most `g` and its coefficient sum
is at most `2^g`. -/
def HasSize (p : MvPolynomial σ ℤ) (g : ℕ) : Prop :=
  p.totalDegree ≤ g ∧ p.coeffNatAbsSum ≤ 2 ^ g

/-- A size bound consists of a degree bound and a coefficient sum bound. -/
theorem hasSize_iff {p : MvPolynomial σ ℤ} {g : ℕ} :
    p.HasSize g ↔ p.totalDegree ≤ g ∧ p.coeffNatAbsSum ≤ 2 ^ g := (Iff.rfl)

variable {p q : MvPolynomial σ ℤ} {g h : ℕ}

/-- A polynomial of bounded size also satisfies every larger size bound. -/
theorem HasSize.mono (hp : p.HasSize g) (hgh : g ≤ h) : p.HasSize h := by
  obtain ⟨hd, hc⟩ := hasSize_iff.mp hp
  exact hasSize_iff.mpr ⟨hd.trans hgh, hc.trans (Nat.pow_le_pow_right (by decide) hgh)⟩

/-- For a constant polynomial, the size bound constrains only the constant. -/
@[simp]
theorem hasSize_intCast_iff (c : ℤ) :
    (c : MvPolynomial σ ℤ).HasSize g ↔ c.natAbs ≤ 2 ^ g := by
  rw [hasSize_iff, coeffNatAbsSum_intCast, ← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) c]
  simp only [totalDegree_C, Nat.zero_le, true_and]

/-- The zero polynomial satisfies every size bound. -/
@[simp]
theorem hasSize_zero : (0 : MvPolynomial σ ℤ).HasSize g := by simp [hasSize_iff]

/-- A variable has size at most one. -/
theorem hasSize_X (i : σ) (hg : 1 ≤ g) : (X i : MvPolynomial σ ℤ).HasSize g :=
  hasSize_iff.mpr ⟨by simpa only [totalDegree_X] using hg,
    by simpa only [coeffNatAbsSum_X] using Nat.one_le_pow g 2 (by decide)⟩

/-- The size bound for a product is the sum of the two bounds. -/
theorem HasSize.mul (hp : p.HasSize g) (hq : q.HasSize h) : (p * q).HasSize (g + h) := by
  obtain ⟨hpd, hpc⟩ := hasSize_iff.mp hp
  obtain ⟨hqd, hqc⟩ := hasSize_iff.mp hq
  exact hasSize_iff.mpr ⟨(totalDegree_mul p q).trans (Nat.add_le_add hpd hqd),
    (coeffNatAbsSum_mul_le p q).trans (by simpa only [pow_add] using Nat.mul_le_mul hpc hqc)⟩

/-- Adding two polynomials increases their common size bound by at most one. -/
theorem HasSize.add (hp : p.HasSize g) (hq : q.HasSize h) : (p + q).HasSize (max g h + 1) := by
  obtain ⟨hpd, hpc⟩ := hasSize_iff.mp (hp.mono (le_max_left g h))
  obtain ⟨hqd, hqc⟩ := hasSize_iff.mp (hq.mono (le_max_right g h))
  refine hasSize_iff.mpr ⟨(totalDegree_add p q).trans
    ((max_le hpd hqd).trans (Nat.le_succ _)), (coeffNatAbsSum_add_le p q).trans ?_⟩
  rw [pow_succ, Nat.mul_two]
  exact Nat.add_le_add hpc hqc

/-- A change of variable names preserves a size bound, even if it identifies variables. -/
theorem HasSize.rename (hp : p.HasSize g) (f : σ → τ) : (rename f p).HasSize g := by
  obtain ⟨hd, hc⟩ := hasSize_iff.mp hp
  exact hasSize_iff.mpr ⟨(totalDegree_rename_le f p).trans hd,
    (coeffNatAbsSum_rename_le f p).trans hc⟩

/-- With finitely many variables, there are finitely many integer polynomials of bounded size. -/
theorem finite_setOf_hasSize [Finite σ] (g : ℕ) :
    {p : MvPolynomial σ ℤ | p.HasSize g}.Finite := by
  let B : ℤ := ((2 : ℕ) ^ g : ℕ)
  refine (finite_and_ncard_setOf_totalDegree_le_coeff_mem_le (σ := σ) g
    (Set.finite_Icc (a := -B) (b := B))).1.subset ?_
  intro p hp
  obtain ⟨hd, hc⟩ := hasSize_iff.mp hp
  refine ⟨hd, fun m ↦ abs_le.mp ?_⟩
  rw [Int.abs_eq_natAbs]
  exact Int.ofNat_le.mpr ((natAbs_coeff_le_coeffNatAbsSum p m).trans hc)

/-- A polynomial of bounded size is a sum of at most `2^g` monomials with signs as coefficients,
each involving at most `g` variables counted with repetition. -/
theorem hasSize_iff_exists_sum_signed_monomials [DecidableEq σ] :
    p.HasSize g ↔ ∃ terms : Multiset (ℤ × Multiset σ),
      terms.card ≤ 2 ^ g ∧ (∀ t ∈ terms, t.1.natAbs = 1 ∧ t.2.card ≤ g) ∧
        p = (terms.map fun t ↦ monomial t.2.toFinsupp t.1).sum := by
  let mon (t : ℤ × Multiset σ) : MvPolynomial σ ℤ := monomial t.2.toFinsupp t.1
  constructor
  · -- Expand each coefficient as repeated copies of its sign.
    intro hp
    obtain ⟨hd, hc⟩ := hasSize_iff.mp hp
    let piece (m : σ →₀ ℕ) : Multiset (ℤ × Multiset σ) :=
      Multiset.replicate (p.coeff m).natAbs
        (if 0 ≤ p.coeff m then 1 else -1, m.toMultiset)
    refine ⟨∑ m ∈ p.support, piece m, ?_, ?_, ?_⟩
    · simpa only [Multiset.card_sum, piece, Multiset.card_replicate, ← coeffNatAbsSum_def] using hc
    · intro t ht
      obtain ⟨m, hm, ht⟩ := Multiset.mem_sum.mp ht
      rw [Multiset.eq_of_mem_replicate ht]
      refine ⟨by split <;> rfl, ?_⟩
      rw [Finsupp.card_toMultiset]
      exact (le_totalDegree hm).trans hd
    · have hpiece (m : σ →₀ ℕ) : ((piece m).map mon).sum = monomial m (p.coeff m) := by
        simp only [piece, Multiset.map_replicate, Multiset.sum_replicate, mon,
          Finsupp.toMultiset_toFinsupp]
        rw [← map_nsmul, nsmul_eq_mul]
        split_ifs with h
        · rw [mul_one, ← Int.eq_natAbs_of_nonneg h]
        · rw [mul_neg_one, Int.ofNat_natAbs_of_nonpos (le_of_not_ge h), neg_neg]
      calc
        p = ∑ m ∈ p.support, monomial m (p.coeff m) := p.as_sum
        _ = ∑ m ∈ p.support, ((piece m).map mon).sum :=
          Finset.sum_congr rfl fun m _ ↦ (hpiece m).symm
        _ = ((∑ m ∈ p.support, piece m).map mon).sum :=
          (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom mon))
            piece p.support).symm
  · -- Collecting terms preserves the degree bound and can only reduce the coefficient sum.
    rintro ⟨terms, hcard, hterms, rfl⟩
    have hbounds : (terms.map mon).sum.totalDegree ≤ g ∧
        (terms.map mon).sum.coeffNatAbsSum ≤ terms.card := by
      clear hcard
      induction terms using Multiset.induction_on with
      | empty => simp
      | cons t terms ih =>
        obtain ⟨hd, hc⟩ := ih fun u hu ↦ hterms u (by simp [hu])
        obtain ⟨hs, ht⟩ := hterms t (by simp)
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        refine ⟨(totalDegree_add _ _).trans (max_le ?_ hd),
          (coeffNatAbsSum_add_le _ _).trans ?_⟩
        · exact (totalDegree_monomial_le _ _).trans
            (by simpa only [Multiset.toFinsupp_sum_eq] using ht)
        · rw [coeffNatAbsSum_monomial, hs, add_comm 1]
          exact Nat.add_le_add_right hc 1
    exact hasSize_iff.mpr ⟨hbounds.1, hbounds.2.trans hcard⟩

section Evaluation

variable {A R : Type*} [CommSemiring A] [CommSemiring R] [Algebra A R]

/-- Evaluation of a monomial whose variables are given by a multiset. The product counts
repeated occurrences of a variable according to its multiplicity. -/
theorem aeval_monomial_toFinsupp [DecidableEq σ] (x : σ → R) (m : Multiset σ) (c : A) :
    aeval x (monomial m.toFinsupp c) = algebraMap A R c * (m.map x).prod := by
  rw [aeval_monomial]
  congr 1
  calc
    m.toFinsupp.prod (fun i n ↦ x i ^ n) =
        (m.toFinsupp.mapDomain x).prod (fun r n ↦ r ^ n) :=
      (Finsupp.prod_mapDomain_index (f := x) (s := m.toFinsupp) (h := fun r n ↦ r ^ n)
        (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _).symm
    _ = (m.map x).prod := by
      rw [← Finsupp.prod_toMultiset, ← Finsupp.toMultiset_map, Multiset.toFinsupp_toMultiset]

end Evaluation

end MvPolynomial

namespace TauCeti

open MvPolynomial

variable {R A σ : Type*} [CommRing R] [CommRing A] {S T : Set R} {g h : ℕ} {a b : R}

/-- An element has size at most `g` over `S` if it is the evaluation of an integer polynomial of
size at most `g` on elements of `S`. One variable for each element of `S` suffices. -/
def HasSizeOver (g : ℕ) (S : Set R) (a : R) : Prop :=
  ∃ p : MvPolynomial S ℤ, p.HasSize g ∧ aeval (Subtype.val : S → R) p = a

/-- An expression of bounded size admits a polynomial witness indexed by the allowed set. -/
theorem hasSizeOver_iff :
    HasSizeOver g S a ↔
      ∃ p : MvPolynomial S ℤ, p.HasSize g ∧ aeval (Subtype.val : S → R) p = a :=
  (Iff.rfl)

/-- Evaluating a bounded-size polynomial at any family of elements of `S` gives an element of
bounded size over `S`, allowing repeated values. -/
theorem HasSizeOver.of_aeval {p : MvPolynomial σ ℤ} (hp : p.HasSize g) (x : σ → R)
    (hx : ∀ i, x i ∈ S) : HasSizeOver g S (aeval x p) := by
  let j (i : σ) : S := ⟨x i, hx i⟩
  exact hasSizeOver_iff.mpr ⟨rename j p, hp.rename j, aeval_rename _ _ _⟩

/-- Enlarging the size bound or enlarging the available set preserves a size bound. -/
theorem HasSizeOver.mono (ha : HasSizeOver g S a) (hgh : g ≤ h) (hST : S ⊆ T) :
    HasSizeOver h T a := by
  obtain ⟨p, hp, rfl⟩ := hasSizeOver_iff.mp ha
  exact HasSizeOver.of_aeval (hp.mono hgh) Subtype.val fun i ↦ hST i.property

/-- Integers of absolute value at most `2^g` have size at most `g` over any set. -/
theorem hasSizeOver_intCast (n : ℤ) (hn : n.natAbs ≤ 2 ^ g) : HasSizeOver g S (n : R) :=
  hasSizeOver_iff.mpr ⟨n, (hasSize_intCast_iff _).mpr hn, by simp⟩

/-- Zero satisfies every size bound over any set. -/
@[simp]
theorem hasSizeOver_zero : HasSizeOver g S (0 : R) :=
  hasSizeOver_iff.mpr ⟨0, hasSize_zero, map_zero _⟩

/-- Each generator has size at most one over the set of generators. -/
theorem hasSizeOver_of_mem (ha : a ∈ S) (hg : 1 ≤ g) : HasSizeOver g S a :=
  hasSizeOver_iff.mpr ⟨X ⟨a, ha⟩, hasSize_X _ hg, by simp⟩

/-- A product of two elements has size bounded by the sum of their size bounds. -/
theorem HasSizeOver.mul (ha : HasSizeOver g S a) (hb : HasSizeOver h S b) :
    HasSizeOver (g + h) S (a * b) := by
  obtain ⟨p, hp, rfl⟩ := hasSizeOver_iff.mp ha
  obtain ⟨q, hq, rfl⟩ := hasSizeOver_iff.mp hb
  exact hasSizeOver_iff.mpr ⟨p * q, hp.mul hq, map_mul _ _ _⟩

/-- A sum of two elements has size bounded by one plus the larger size bound. -/
theorem HasSizeOver.add (ha : HasSizeOver g S a) (hb : HasSizeOver h S b) :
    HasSizeOver (max g h + 1) S (a + b) := by
  obtain ⟨p, hp, rfl⟩ := hasSizeOver_iff.mp ha
  obtain ⟨q, hq, rfl⟩ := hasSizeOver_iff.mp hb
  exact hasSizeOver_iff.mpr ⟨p + q, hp.add hq, map_add _ _ _⟩

/-- Over the empty set, only the bounded integer constants occur. -/
@[simp]
theorem hasSizeOver_empty_iff :
    HasSizeOver g (∅ : Set R) a ↔ ∃ n : ℤ, n.natAbs ≤ 2 ^ g ∧ (n : R) = a := by
  constructor
  · intro ha
    obtain ⟨p, hp, rfl⟩ := hasSizeOver_iff.mp ha
    refine ⟨p.constantCoeff, (natAbs_coeff_le_coeffNatAbsSum p 0).trans (hasSize_iff.mp hp).2, ?_⟩
    have hz : (Subtype.val : (∅ : Set R) → R) = 0 := by
      funext i
      exact False.elim i.property
    rw [hz, aeval_zero, eq_intCast]
  · rintro ⟨n, hn, rfl⟩
    exact hasSizeOver_intCast n hn

/-- A ring homomorphism maps the elements of size at most `g` over `S` onto the elements of size
at most `g` over its image of `S`. -/
theorem image_setOf_hasSizeOver (f : R →+* A) (g : ℕ) (S : Set R) :
    f '' {a | HasSizeOver g S a} = {b | HasSizeOver g (f '' S) b} := by
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hasSizeOver_iff.mp ha
    rw [map_aeval, RingHom.ext_int (f.comp (algebraMap ℤ R)) (algebraMap ℤ A),
      ← aeval_eq_eval₂Hom]
    exact HasSizeOver.of_aeval hp _ fun i ↦ ⟨i, i.property, rfl⟩
  · intro hb
    classical
    obtain ⟨p, hp, rfl⟩ := hasSizeOver_iff.mp hb
    have preimage (i : f '' S) : ∃ a : S, f a = i := by
      obtain ⟨a, ha, he⟩ := i.property
      exact ⟨⟨a, ha⟩, he⟩
    choose x hx using preimage
    refine ⟨aeval (fun i ↦ (x i : R)) p, HasSizeOver.of_aeval hp _ (fun i ↦ (x i).property), ?_⟩
    rw [map_aeval, RingHom.ext_int (f.comp (algebraMap ℤ R)) (algebraMap ℤ A),
      ← aeval_eq_eval₂Hom]
    exact congrArg (fun y : (f '' S) → A ↦ aeval y p) (funext hx)

/-- A family enumerating the allowed generators can be used as the variable index set. -/
theorem hasSizeOver_range_iff {x : σ → R} :
    HasSizeOver g (Set.range x) a ↔ ∃ p : MvPolynomial σ ℤ, p.HasSize g ∧ aeval x p = a := by
  constructor
  · intro ha
    classical
    obtain ⟨p, hp, rfl⟩ := hasSizeOver_iff.mp ha
    choose j hj using fun i : Set.range x ↦ i.property
    exact ⟨rename j p, hp.rename j, (aeval_rename _ _ _).trans
      (congrArg (fun y : Set.range x → R ↦ aeval y p) (funext hj))⟩
  · rintro ⟨p, hp, rfl⟩
    exact HasSizeOver.of_aeval hp x Set.mem_range_self

/-- Expressions in just the variables are the images of bounded-size integer polynomials under
the map from integer coefficients. -/
theorem hasSizeOver_range_X_iff {p : MvPolynomial σ R} :
    HasSizeOver g (Set.range (X : σ → MvPolynomial σ R)) p ↔
      ∃ q : MvPolynomial σ ℤ, q.HasSize g ∧ map (Int.castRingHom R) q = p := by
  rw [hasSizeOver_range_iff]
  -- Use the integer algebra instance from the ring-generic definition of HasSizeOver.
  have he (q : MvPolynomial σ ℤ) :
      @aeval ℤ (MvPolynomial σ R) σ _ _ (Ring.toIntAlgebra _) X q =
        map (Int.castRingHom R) q := by
    rw [aeval_eq_eval₂Hom, map_eq_eval₂Hom_C_comp]
    exact eval₂Hom_congr (RingHom.ext_int _ _) rfl rfl
  simp only [he]

/-- The size bound counts signed products, with each factor in the allowed set.
An empty multiset of factors gives the constant `1`. -/
theorem hasSizeOver_iff_exists_sum_signed_products :
    HasSizeOver g S a ↔ ∃ terms : Multiset (ℤ × Multiset S),
      terms.card ≤ 2 ^ g ∧ (∀ t ∈ terms, t.1.natAbs = 1 ∧ t.2.card ≤ g) ∧
        (terms.map fun t ↦ (t.1 : R) * (t.2.map Subtype.val).prod).sum = a := by
  classical
  constructor
  · intro ha
    obtain ⟨p, hp, rfl⟩ := hasSizeOver_iff.mp ha
    obtain ⟨terms, hcard, hterms, rfl⟩ := hasSize_iff_exists_sum_signed_monomials.mp hp
    exact ⟨terms, hcard, hterms, by simp only [map_multiset_sum, Multiset.map_map,
      Function.comp_def, aeval_monomial_toFinsupp, eq_intCast]⟩
  · rintro ⟨terms, hcard, hterms, ha⟩
    let p : MvPolynomial S ℤ := (terms.map fun t ↦ monomial t.2.toFinsupp t.1).sum
    refine hasSizeOver_iff.mpr ⟨p, hasSize_iff_exists_sum_signed_monomials.mpr
      ⟨terms, hcard, hterms, rfl⟩, ?_⟩
    simpa only [p, map_multiset_sum, Multiset.map_map, Function.comp_def,
      aeval_monomial_toFinsupp, eq_intCast] using ha

/-- The difference of two generators has size at most one. -/
theorem hasSizeOver_sub_of_mem (ha : a ∈ S) (hb : b ∈ S) :
    HasSizeOver 1 S (a - b) := by
  let terms : Multiset (ℤ × Multiset S) := (1, {⟨a, ha⟩}) ::ₘ (-1, {⟨b, hb⟩}) ::ₘ 0
  refine hasSizeOver_iff_exists_sum_signed_products.mpr ⟨terms, by simp [terms], ?_, ?_⟩
  · intro t ht
    simp only [terms, Multiset.mem_cons, Multiset.notMem_zero, or_false] at ht
    rcases ht with rfl | rfl <;> simp
  · simp [terms, sub_eq_add_neg]

/-- A relation of size at most `g` over `S` vanishes at `y` and has size at most `g`
as an expression in the variables and the constants in `S`. -/
def IsRelationOfSize (g : ℕ) (S : Set R) (y : σ → R) (p : MvPolynomial σ R) : Prop :=
  HasSizeOver g (C '' S ∪ Set.range X) p ∧ eval y p = 0

/-- A relation is a bounded-size expression whose evaluation at the tuple vanishes. -/
theorem isRelationOfSize_iff {y : σ → R} {p : MvPolynomial σ R} :
    IsRelationOfSize g S y p ↔ HasSizeOver g (C '' S ∪ Set.range X) p ∧ eval y p = 0 :=
  (Iff.rfl)

/-- The zero polynomial is a relation of every size at every tuple. -/
@[simp]
theorem isRelationOfSize_zero (y : σ → R) : IsRelationOfSize g S y 0 :=
  isRelationOfSize_iff.mpr ⟨hasSizeOver_zero, map_zero _⟩

/-- A relation remains a relation if the size bound or the set of constants is enlarged. -/
theorem IsRelationOfSize.mono {y : σ → R} {p : MvPolynomial σ R}
    (hp : IsRelationOfSize g S y p) (hgh : g ≤ h) (hST : S ⊆ T) :
    IsRelationOfSize h T y p := by
  obtain ⟨hsize, he⟩ := isRelationOfSize_iff.mp hp
  exact isRelationOfSize_iff.mpr ⟨hsize.mono hgh
    (Set.union_subset_union (Set.image_mono hST) (subset_refl _)), he⟩

/-- A coordinate that vanishes gives a size-one relation. -/
theorem isRelationOfSize_X {y : σ → R} {i : σ} (hy : y i = 0) :
    IsRelationOfSize 1 S y (X i) :=
  isRelationOfSize_iff.mpr ⟨hasSizeOver_of_mem (Or.inr (Set.mem_range_self i)) le_rfl,
    by simpa only [eval_X] using hy⟩

/-- A coordinate equal to an allowed constant gives a size-one relation. -/
theorem isRelationOfSize_X_sub_C {y : σ → R} {i : σ} {c : R} (hc : c ∈ S) (hy : y i = c) :
    IsRelationOfSize 1 S y (X i - C c) :=
  isRelationOfSize_iff.mpr
    ⟨hasSizeOver_sub_of_mem (Or.inr (Set.mem_range_self i)) (Or.inl ⟨c, hc, rfl⟩),
      by simp [hy]⟩

/-- With no allowed constants, the relations are the images of bounded-size integer polynomials
vanishing at the tuple. -/
theorem isRelationOfSize_empty_iff {y : σ → R} {p : MvPolynomial σ R} :
    IsRelationOfSize g ∅ y p ↔
      ∃ q : MvPolynomial σ ℤ, q.HasSize g ∧ map (Int.castRingHom R) q = p ∧ aeval y q = 0 := by
  rw [isRelationOfSize_iff, Set.image_empty, Set.empty_union, hasSizeOver_range_X_iff]
  have he (q : MvPolynomial σ ℤ) : eval y (map (Int.castRingHom R) q) = aeval y q := by
    rw [eval_map, aeval_def, RingHom.ext_int (Int.castRingHom R) (algebraMap ℤ R)]
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hy⟩
    exact ⟨q, hq, rfl, he q ▸ hy⟩
  · rintro ⟨q, hq, rfl, hy⟩
    exact ⟨⟨q, hq, rfl⟩, (he q).symm ▸ hy⟩

/-- The tuple has a relation of size at most `g` over `S` if some nonzero polynomial is such a
relation. -/
def HasRelationOfSize (g : ℕ) (S : Set R) (y : σ → R) : Prop :=
  ∃ p : MvPolynomial σ R, p ≠ 0 ∧ IsRelationOfSize g S y p

/-- A tuple has a relation precisely when the bounded equations include a nonzero polynomial. -/
theorem hasRelationOfSize_iff {y : σ → R} :
    HasRelationOfSize g S y ↔ ∃ p : MvPolynomial σ R, p ≠ 0 ∧ IsRelationOfSize g S y p :=
  (Iff.rfl)

/-- A tuple with a nonzero bounded relation has one for larger bounds and sets of constants. -/
theorem HasRelationOfSize.mono {y : σ → R} (hy : HasRelationOfSize g S y)
    (hgh : g ≤ h) (hST : S ⊆ T) : HasRelationOfSize h T y := by
  obtain ⟨p, hp, hrel⟩ := hasRelationOfSize_iff.mp hy
  exact hasRelationOfSize_iff.mpr ⟨p, hp, hrel.mono hgh hST⟩

/-- A vanishing coordinate supplies a nonzero relation of size at most one. -/
theorem hasRelationOfSize_of_apply_eq_zero [Nontrivial R] {y : σ → R} {i : σ} (hy : y i = 0) :
    HasRelationOfSize 1 S y :=
  hasRelationOfSize_iff.mpr ⟨X i, X_ne_zero i, isRelationOfSize_X hy⟩

end TauCeti
