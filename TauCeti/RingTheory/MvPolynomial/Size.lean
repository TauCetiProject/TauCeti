/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Multiset
public import TauCeti.Analysis.MvPolynomial.L1Norm
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Int.Interval
import TauCeti.Algebra.MvPolynomial.Monomial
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

/-- A polynomial has size at most `g` when its degree is at most `g` and its coefficient sum
is at most `2^g`. -/
def HasSize (p : MvPolynomial σ ℤ) (g : ℕ) : Prop :=
  p.totalDegree ≤ g ∧ p.l1Norm ≤ 2 ^ g

/-- A size bound consists of a degree bound and a coefficient sum bound. -/
theorem hasSize_iff {p : MvPolynomial σ ℤ} {g : ℕ} :
    p.HasSize g ↔ p.totalDegree ≤ g ∧ p.l1Norm ≤ 2 ^ g := (Iff.rfl)

variable {p q : MvPolynomial σ ℤ} {g h : ℕ}

/-- A polynomial of bounded size also satisfies every larger size bound. -/
theorem HasSize.mono (hp : p.HasSize g) (hgh : g ≤ h) : p.HasSize h := by
  obtain ⟨hd, hc⟩ := hasSize_iff.mp hp
  exact hasSize_iff.mpr ⟨hd.trans hgh, hc.trans (pow_le_pow_right₀ (by norm_num) hgh)⟩

/-- For a constant polynomial, the size bound constrains only the constant. -/
@[simp]
theorem hasSize_intCast_iff (c : ℤ) :
    (c : MvPolynomial σ ℤ).HasSize g ↔ c.natAbs ≤ 2 ^ g := by
  rw [hasSize_iff, ← eq_intCast (C : ℤ →+* MvPolynomial σ ℤ) c]
  simp only [totalDegree_C, Nat.zero_le, true_and, l1Norm_C, Int.norm_eq_abs,
    ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact_mod_cast (Iff.rfl : c.natAbs ≤ 2 ^ g ↔ c.natAbs ≤ 2 ^ g)

/-- The zero polynomial satisfies every size bound. -/
@[simp]
theorem hasSize_zero : (0 : MvPolynomial σ ℤ).HasSize g := by simp [hasSize_iff]

/-- A variable has size at most one. -/
theorem hasSize_X (i : σ) (hg : 1 ≤ g) : (X i : MvPolynomial σ ℤ).HasSize g :=
  hasSize_iff.mpr ⟨by simpa only [totalDegree_X] using hg,
    by rw [l1Norm_X]; exact one_le_pow₀ (by norm_num)⟩

/-- The size bound for a product is the sum of the two bounds. -/
theorem HasSize.mul (hp : p.HasSize g) (hq : q.HasSize h) : (p * q).HasSize (g + h) := by
  obtain ⟨hpd, hpc⟩ := hasSize_iff.mp hp
  obtain ⟨hqd, hqc⟩ := hasSize_iff.mp hq
  exact hasSize_iff.mpr ⟨(totalDegree_mul p q).trans (Nat.add_le_add hpd hqd),
    (l1Norm_mul_le p q).trans (by
      simpa only [pow_add] using mul_le_mul hpc hqc q.l1Norm_nonneg (by positivity))⟩

/-- Adding two polynomials increases their common size bound by at most one. -/
theorem HasSize.add (hp : p.HasSize g) (hq : q.HasSize h) : (p + q).HasSize (max g h + 1) := by
  obtain ⟨hpd, hpc⟩ := hasSize_iff.mp (hp.mono (le_max_left g h))
  obtain ⟨hqd, hqc⟩ := hasSize_iff.mp (hq.mono (le_max_right g h))
  refine hasSize_iff.mpr ⟨(totalDegree_add p q).trans
    ((max_le hpd hqd).trans (Nat.le_succ _)), (l1Norm_add_le p q).trans ?_⟩
  rw [pow_succ, mul_two]
  exact add_le_add hpc hqc

/-- Negating a polynomial preserves its size bounds. -/
@[simp]
theorem hasSize_neg_iff : (-p).HasSize g ↔ p.HasSize g := by
  simp only [hasSize_iff, totalDegree_neg, l1Norm_neg]

/-- The size of a difference is bounded by one plus the larger size bound. -/
theorem HasSize.sub (hp : p.HasSize g) (hq : q.HasSize h) : (p - q).HasSize (max g h + 1) := by
  rw [sub_eq_add_neg]
  exact hp.add (hasSize_neg_iff.mpr hq)

/-- A change of variable names preserves a size bound, even if it identifies variables. -/
theorem HasSize.rename (hp : p.HasSize g) (f : σ → τ) : (rename f p).HasSize g := by
  obtain ⟨hd, hc⟩ := hasSize_iff.mp hp
  exact hasSize_iff.mpr ⟨(totalDegree_rename_le f p).trans hd,
    (l1Norm_rename_le f p).trans hc⟩

private theorem natAbs_coeff_le_of_hasSize (hp : p.HasSize g) (m : σ →₀ ℕ) :
    (p.coeff m).natAbs ≤ 2 ^ g := by
  have h := (norm_coeff_le_l1Norm p m).trans (hasSize_iff.mp hp).2
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at h
  exact_mod_cast h

/-- With finitely many variables, there are finitely many integer polynomials of bounded size. -/
theorem finite_setOf_hasSize [Finite σ] (g : ℕ) :
    {p : MvPolynomial σ ℤ | p.HasSize g}.Finite := by
  let B : ℤ := ((2 : ℕ) ^ g : ℕ)
  refine (finite_and_ncard_setOf_totalDegree_le_coeff_mem_le (σ := σ) g
    (Set.finite_Icc (a := -B) (b := B))).1.subset ?_
  intro p hp
  refine ⟨(hasSize_iff.mp hp).1, fun m ↦ abs_le.mp ?_⟩
  rw [Int.abs_eq_natAbs, Int.ofNat_le]
  exact natAbs_coeff_le_of_hasSize hp m

private theorem sum_signed_monomials_bounds [DecidableEq σ]
    {terms : Multiset (ℤ × Multiset σ)} (hterms : ∀ t ∈ terms, t.1.natAbs = 1 ∧ t.2.card ≤ g) :
    let p : MvPolynomial σ ℤ := (terms.map fun t ↦ monomial t.2.toFinsupp t.1).sum
    p.totalDegree ≤ g ∧ p.l1Norm ≤ terms.card := by
  induction terms using Multiset.induction_on with
  | empty => simp
  | cons t terms ih =>
    obtain ⟨hd, hc⟩ := ih fun u hu ↦ hterms u (by simp [hu])
    obtain ⟨hs, ht⟩ := hterms t (by simp)
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨(totalDegree_add _ _).trans (max_le ?_ hd), (l1Norm_add_le _ _).trans ?_⟩
    · exact (totalDegree_monomial_le _ _).trans
        (by simpa only [Multiset.toFinsupp_sum_eq] using ht)
    · rw [l1Norm_monomial, Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast, hs, Nat.cast_one]
      simpa only [add_comm] using add_le_add_left hc 1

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
    · simp only [l1Norm_eq_sum_abs_coeff, ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast, ← Nat.cast_sum] at hc
      simp only [Multiset.card_sum, piece, Multiset.card_replicate]
      exact_mod_cast hc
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
    obtain ⟨hd, hc⟩ := sum_signed_monomials_bounds hterms
    exact hasSize_iff.mpr ⟨hd, hc.trans (by exact_mod_cast hcard)⟩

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
theorem hasSizeOver_aeval {p : MvPolynomial σ ℤ} (hp : p.HasSize g) (x : σ → R)
    (hx : ∀ i, x i ∈ S) : HasSizeOver g S (aeval x p) := by
  let j (i : σ) : S := ⟨x i, hx i⟩
  exact hasSizeOver_iff.mpr ⟨rename j p, hp.rename j, aeval_rename _ _ _⟩

/-- Enlarging the size bound or enlarging the available set preserves a size bound. -/
theorem HasSizeOver.mono (ha : HasSizeOver g S a) (hgh : g ≤ h) (hST : S ⊆ T) :
    HasSizeOver h T a := by
  obtain ⟨p, hp, rfl⟩ := hasSizeOver_iff.mp ha
  exact hasSizeOver_aeval (hp.mono hgh) Subtype.val fun i ↦ hST i.property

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

/-- Negating an element preserves its size bounds over the same generators. -/
@[simp]
theorem hasSizeOver_neg_iff : HasSizeOver g S (-a) ↔ HasSizeOver g S a := by
  have neg_witness {v : R} (hv : HasSizeOver g S v) : HasSizeOver g S (-v) := by
    obtain ⟨p, hp, rfl⟩ := hasSizeOver_iff.mp hv
    exact hasSizeOver_iff.mpr ⟨-p, hasSize_neg_iff.mpr hp, map_neg _ _⟩
  exact ⟨fun h ↦ neg_neg a ▸ neg_witness h, neg_witness⟩

/-- A difference has size bounded by one plus the larger size bound. -/
theorem HasSizeOver.sub (ha : HasSizeOver g S a) (hb : HasSizeOver h S b) :
    HasSizeOver (max g h + 1) S (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add (hasSizeOver_neg_iff.mpr hb)

/-- Over the empty set, only the bounded integer constants occur. -/
@[simp]
theorem hasSizeOver_empty_iff :
    HasSizeOver g (∅ : Set R) a ↔ ∃ n : ℤ, n.natAbs ≤ 2 ^ g ∧ (n : R) = a := by
  constructor
  · intro ha
    obtain ⟨p, hp, rfl⟩ := hasSizeOver_iff.mp ha
    refine ⟨p.constantCoeff, natAbs_coeff_le_of_hasSize hp 0, ?_⟩
    have hz : (Subtype.val : (∅ : Set R) → R) = 0 := by
      funext i
      exact False.elim i.property
    rw [hz, aeval_zero, eq_intCast]
  · rintro ⟨n, hn, rfl⟩
    exact hasSizeOver_intCast n hn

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
    exact hasSizeOver_aeval hp x Set.mem_range_self

/-- A ring homomorphism maps the elements of size at most `g` over `S` onto the elements of size
at most `g` over its image of `S`. -/
theorem image_setOf_hasSizeOver (f : R →+* A) (g : ℕ) (S : Set R) :
    f '' {a | HasSizeOver g S a} = {b | HasSizeOver g (f '' S) b} := by
  ext b
  simp only [Set.image_eq_range (f : R → A) S, Set.mem_ofPred, hasSizeOver_range_iff]
  have he (p : MvPolynomial S ℤ) :
      f (aeval (Subtype.val : S → R) p) = aeval (fun i : S ↦ f i) p :=
    comp_aeval_apply (f := (Subtype.val : S → R)) f.toIntAlgHom p
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hasSizeOver_iff.mp ha
    exact ⟨p, hp, (he p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, hasSizeOver_iff.mpr ⟨p, hp, rfl⟩, he p⟩

/-- A ring homomorphism transports a size bound to the image of the generators. -/
theorem HasSizeOver.map (ha : HasSizeOver g S a) (f : R →+* A) :
    HasSizeOver g (f '' S) (f a) := by
  have hm : f a ∈ f '' {v | HasSizeOver g S v} := ⟨a, ha, rfl⟩
  rw [image_setOf_hasSizeOver] at hm
  exact Set.mem_ofPred.mp hm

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

/-- A bounded-size relation has an integer-polynomial witness with separate variables for the
allowed constants and the coordinates of the tuple. -/
theorem isRelationOfSize_iff_exists_aeval {y : σ → R} {p : MvPolynomial σ R} :
    IsRelationOfSize g S y p ↔ ∃ q : MvPolynomial (S ⊕ σ) ℤ, q.HasSize g ∧
      aeval (Sum.elim (fun s : S ↦ C (s : R)) X) q = p ∧
      aeval (Sum.elim Subtype.val y) q = 0 := by
  rw [isRelationOfSize_iff, Set.image_eq_range (C : R → MvPolynomial σ R) S,
    ← Set.Sum.elim_range, hasSizeOver_range_iff]
  have he (q : MvPolynomial (S ⊕ σ) ℤ) :
      eval y (aeval (Sum.elim (fun s : S ↦ C (s : R)) X) q) =
        aeval (Sum.elim Subtype.val y) q := by
    calc
      _ = aeval (fun i ↦ eval y (Sum.elim (fun s : S ↦ C (s : R)) X i)) q :=
        comp_aeval_apply (f := Sum.elim (fun s : S ↦ C (s : R)) X) (eval y).toIntAlgHom q
      _ = _ := by
        refine congrArg (fun x : S ⊕ σ → R ↦ aeval x q) (funext fun i ↦ ?_)
        cases i <;> simp
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hy⟩
    exact ⟨q, hq, rfl, he q ▸ hy⟩
  · rintro ⟨q, hq, rfl, hy⟩
    exact ⟨⟨q, hq, rfl⟩, (he q).symm ▸ hy⟩

/-- Negating a polynomial preserves its bounded-size relation property. -/
@[simp]
theorem isRelationOfSize_neg_iff {y : σ → R} {p : MvPolynomial σ R} :
    IsRelationOfSize g S y (-p) ↔ IsRelationOfSize g S y p := by
  simp only [isRelationOfSize_iff, hasSizeOver_neg_iff, map_neg, neg_eq_zero]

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
