/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Groebner.NormalForm

/-!
# Leading-term reduction and division chains

The division algorithm for multivariate polynomials works on a pair `(p, r)` of a polynomial `p`
still to be divided and a remainder `r` built so far, starting from `(f, 0)`. While `p ≠ 0`, let
`c x^a` be the leading term of `p`. If the leading monomial `x^b` of some `g ∈ G` with a unit
leading coefficient divides `x^a`, the leading term may be cancelled: `p` becomes
`MonomialOrder.reduce`, that is `p - (c / lc g) x^(a - b) g`, or `p - c x^(a - b) g` for monic `g`.
If the leading monomial of no nonzero member of `G` divides `x^a`, the leading term is moved to the
remainder: `(p, r)` becomes `(p - c x^a, r + c x^a)`. When every nonzero member of `G` has a unit
leading coefficient, one of the two applies whenever `p ≠ 0`.

`MonomialOrder.DivisionStep m G y x` says that `y` is obtained from `x` by one such step. As for
`MonomialOrder.RemainderStep`, the new pair comes first, so that well-founded recursion follows the
steps, and a finite chain from `(f, 0)` to `y` is
`Relation.ReflTransGen (m.DivisionStep G) y (f, 0)`.
The choice of divisor at each step is arbitrary: the results below hold for every chain.

## Main results

* `MonomialOrder.DivisionStep.withBotDegree_fst_lt`: each step strictly lowers the degree of the
  polynomial still to be divided.
* `MonomialOrder.wellFounded_divisionStep`: hence there is no infinite chain of steps.
* `MonomialOrder.exists_divisionStep_iff`: when the nonzero members of `G` have unit leading
  coefficients, a step applies to `(p, r)` exactly when `p ≠ 0`.
* `MonomialOrder.isRemainder_of_reflTransGen_divisionStep`: a chain from `(f, 0)` to `(0, r)`
  computes a remainder `r` of `f` on division by `G`, in the sense of `MonomialOrder.IsRemainder`.
* `MonomialOrder.fst_eq_zero_and_isRemainder_of_reflTransGen_divisionStep`: every maximal chain
  from `(f, 0)` ends at some `(0, r)` with `r` a remainder of `f`;
  `MonomialOrder.exists_reflTransGen_divisionStep` shows that such chains exist.
* `MonomialOrder.IsGroebnerBasis.eq_normalForm_of_reflTransGen_divisionStep`: for a Gröbner basis
  the remainder computed by any chain is the normal form, and its coefficients at the standard
  monomials are the coordinates of `f` in the standard-monomial basis of the quotient
  (`MonomialOrder.IsGroebnerBasis.basisQuotient_repr_mk_eq_coeff_of_reflTransGen_divisionStep`).

## References

* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Chapter 2, §3: the division
  algorithm in `k[x₁, …, xₙ]`, Theorem 3 and its proof.
* T. Becker, V. Weispfenning, *Gröbner Bases*, Graduate Texts in Mathematics 141, Springer, 1993,
  §5.1: the reduction relation and its termination.
-/

public section

namespace MonomialOrder

open MvPolynomial

variable {σ R : Type*} {m : MonomialOrder σ} [CommRing R]

variable (m) in
/-- One step of the division algorithm by a set `G`, on pairs `(p, r)` of a polynomial `p` still to
be divided and a remainder `r`. The pair after the step is the first argument, as for a
well-founded reduction relation. -/
inductive DivisionStep (G : Set (MvPolynomial σ R)) :
    MvPolynomial σ R × MvPolynomial σ R → MvPolynomial σ R × MvPolynomial σ R → Prop
  /-- Cancel the leading term of `p ≠ 0` by a monomial multiple of a divisor `g ∈ G` with unit
  leading coefficient whose leading monomial divides that of `p`. -/
  | reduce {p r g : MvPolynomial σ R} (hp : p ≠ 0) (hgG : g ∈ G) (hg : IsUnit (m.leadingCoeff g))
      (hgp : m.degree g ≤ m.degree p) : DivisionStep G (m.reduce hg p, r) (p, r)
  /-- Move the leading term of `p ≠ 0` to the remainder, when the leading monomial of no nonzero
  member of `G` divides it. -/
  | transfer {p r : MvPolynomial σ R} (hp : p ≠ 0)
      (hG : ∀ g ∈ G, g ≠ 0 → ¬ m.degree g ≤ m.degree p) :
      DivisionStep G (p - m.leadingTerm p, r + m.leadingTerm p) (p, r)

variable {G : Set (MvPolynomial σ R)} {f p r : MvPolynomial σ R}
  {x y : MvPolynomial σ R × MvPolynomial σ R}

/-- A polynomial whose monomials lie at most at the leading monomial of `p ≠ 0`, with no term
there, has smaller degree than `p`. -/
private theorem withBotDegree_lt_of_degree_le_of_coeff_eq_zero {q : MvPolynomial σ R}
    (hp : p ≠ 0) (hle : m.degree q ≼[m] m.degree p) (hq : q.coeff (m.degree p) = 0) :
    m.withBotDegree q ≺'[m] m.withBotDegree p := by
  rw [withBotDegree_lt_withBotDegree_iff]
  by_cases hq0 : q = 0
  · exact Or.inr ⟨hq0, hp⟩
  refine Or.inl (lt_of_le_of_ne hle fun h ↦ hq0 ?_)
  rwa [← m.leadingCoeff_eq_zero_iff, leadingCoeff, m.toSyn.injective h]

/-- The monomial multiple of a divisor `g` subtracted from `p` by `MonomialOrder.reduce` has
degree at most the degree of `p`. -/
private theorem degree_monomial_mul_le_degree {g : MvPolynomial σ R} (hgp : m.degree g ≤ m.degree p)
    (c : R) : m.degree (monomial (m.degree p - m.degree g) c * g) ≼[m] m.degree p := by
  refine degree_mul_le.trans ?_
  conv_rhs => rw [← tsub_add_cancel_of_le hgp]
  rw [map_add, map_add]
  gcongr
  exact degree_monomial_le _

/-- Adding to the partial quotient `q` of a divisor `g ≠ 0` the monomial multiple subtracted from
`p` by `MonomialOrder.reduce` preserves the degree bound of a division representation of `f`,
provided `deg p ≤ deg f`. -/
private theorem toWithBotSyn_withBotDegree_add_monomial_le {g q : MvPolynomial σ R} (hp : p ≠ 0)
    (hg0 : g ≠ 0) (hgp : m.degree g ≤ m.degree p) (c : R)
    (hq : m.toWithBotSyn (m.withBotDegree g) + m.toWithBotSyn (m.withBotDegree q) ≤
      m.toWithBotSyn (m.withBotDegree f))
    (hpf : m.withBotDegree p ≼'[m] m.withBotDegree f) :
    m.toWithBotSyn (m.withBotDegree g) +
        m.toWithBotSyn (m.withBotDegree (q + monomial (m.degree p - m.degree g) c)) ≤
      m.toWithBotSyn (m.withBotDegree f) := by
  set t := monomial (m.degree p - m.degree g) c
  have ht : m.toWithBotSyn (m.withBotDegree g) + m.toWithBotSyn (m.withBotDegree t) ≤
      m.toWithBotSyn (m.withBotDegree f) := by
    refine le_trans ?_ hpf
    by_cases ht0 : t = 0
    · simp [ht0]
    rw [toWithBotSyn_withBotDegree_add_le_iff hg0 ht0 hp, ← map_add, ← add_tsub_cancel_of_le hgp,
      map_add, map_add]
    gcongr
    exact degree_monomial_le _
  have hsum := m.withBotDegree_add_le q t
  rcases le_total (m.toWithBotSyn (m.withBotDegree q)) (m.toWithBotSyn (m.withBotDegree t))
    with hle | hle
  · rw [sup_eq_right.2 hle] at hsum
    exact le_trans (by gcongr) ht
  · rw [sup_eq_left.2 hle] at hsum
    exact le_trans (by gcongr) hq

namespace DivisionStep

/-- A step applies only to pairs whose first component is nonzero. -/
theorem fst_ne_zero (h : m.DivisionStep G y x) : x.1 ≠ 0 := by
  cases h <;> assumption

/-- **Termination of division.** A step strictly lowers the degree of the polynomial still to be
divided. -/
theorem withBotDegree_fst_lt (h : m.DivisionStep G y x) :
    m.withBotDegree y.1 ≺'[m] m.withBotDegree x.1 := by
  cases h with
  | @reduce p r g hp hgG hg hgp =>
    refine withBotDegree_lt_of_degree_le_of_coeff_eq_zero hp
      (degree_sub_le.trans (sup_le le_rfl (degree_monomial_mul_le_degree hgp _))) ?_
    conv_lhs => rw [← tsub_add_cancel_of_le hgp]
    rw [MonomialOrder.reduce, AddMonoidAlgebra.coeff_sub, sub_apply, coeff_monomial_mul,
      ← leadingCoeff, tsub_add_cancel_of_le hgp, ← leadingCoeff, mul_right_comm, hg.val_inv_mul,
      one_mul, sub_self]
  | transfer hp _ =>
    refine withBotDegree_lt_of_degree_le_of_coeff_eq_zero hp (degree_sub_leadingTerm_le _) ?_
    classical
    simp [leadingTerm, leadingCoeff, coeff_monomial]

end DivisionStep

variable (m G) in
/-- **Termination of division.** There is no infinite chain of division steps, whatever the set of
divisors and whatever divisor is chosen at each step. -/
theorem wellFounded_divisionStep : WellFounded (m.DivisionStep G) :=
  (InvImage.wf (fun x : MvPolynomial σ R × MvPolynomial σ R ↦ m.toWithBotSyn (m.withBotDegree x.1))
    wellFounded_lt).mono fun _ _ h ↦ h.withBotDegree_fst_lt

/-- When the nonzero members of `G` have unit leading coefficients, a division step applies to
`(p, r)` exactly when `p ≠ 0`. -/
theorem exists_divisionStep_iff (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g)) :
    (∃ y, m.DivisionStep G y x) ↔ x.1 ≠ 0 := by
  refine ⟨fun ⟨_, h⟩ ↦ h.fst_ne_zero, fun hx ↦ ?_⟩
  obtain ⟨p, r⟩ := x
  by_cases hdiv : ∃ g ∈ G, g ≠ 0 ∧ m.degree g ≤ m.degree p
  · obtain ⟨g, hgG, hg0, hgp⟩ := hdiv
    exact ⟨_, .reduce hx hgG (hG g hgG hg0) hgp⟩
  · exact ⟨_, .transfer hx fun g hgG hg0 hgp ↦ hdiv ⟨g, hgG, hg0, hgp⟩⟩

/-- The division invariant along a chain from `(f, 0)` to `(p, r)`: `f = ∑ q_b * b + p + r` with
`deg b + deg q_b ≤ deg f` for every `b ∈ G`, `deg p ≤ deg f`, and no monomial of `r` is divisible
by the leading monomial of a nonzero member of `G`. -/
private theorem exists_linearCombination_of_reflTransGen_divisionStep
    (h : Relation.ReflTransGen (m.DivisionStep G) x (f, 0)) :
    (∃ q : G →₀ MvPolynomial σ R,
      f = Finsupp.linearCombination _ (fun b : G ↦ (b : MvPolynomial σ R)) q + x.1 + x.2 ∧
      ∀ b : G, m.toWithBotSyn (m.withBotDegree (b : MvPolynomial σ R)) +
        m.toWithBotSyn (m.withBotDegree (q b)) ≤ m.toWithBotSyn (m.withBotDegree f)) ∧
    m.withBotDegree x.1 ≼'[m] m.withBotDegree f ∧
    ∀ c ∈ x.2.support, ∀ b ∈ G, b ≠ 0 → ¬ m.degree b ≤ c := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨⟨0, by simp, by simp⟩, le_rfl, by simp⟩
  | head hstep _ ih =>
    obtain ⟨⟨q, hf, hq⟩, hpf, hr⟩ := ih
    have hlt := hstep.withBotDegree_fst_lt
    cases hstep with
    | @reduce p r g hp hgG hg hgp =>
      set t := monomial (m.degree p - m.degree g) (hg.unit⁻¹ * m.leadingCoeff p) with ht_def
      -- The new partial quotient of `g` is `q_g + t`.
      have hg0 : g ≠ 0 := by
        rintro rfl
        rw [leadingCoeff_zero, isUnit_zero_iff] at hg
        exact hp (MvPolynomial.ext _ _ fun d ↦ by simpa using congrArg (· * p.coeff d) hg.symm)
      refine ⟨⟨q + Finsupp.single ⟨g, hgG⟩ t, ?_, fun b ↦ ?_⟩, hlt.le.trans hpf, hr⟩
      · rw [map_add, Finsupp.linearCombination_single, hf, MonomialOrder.reduce, ← ht_def,
          smul_eq_mul]
        dsimp only
        abel
      rw [add_apply]
      by_cases hb : b = ⟨g, hgG⟩
      · subst hb
        rw [Finsupp.single_eq_same]
        exact toWithBotSyn_withBotDegree_add_monomial_le (f := f) hp hg0 hgp
          (hg.unit⁻¹ * m.leadingCoeff p) (hq ⟨g, hgG⟩) hpf
      · rw [Finsupp.single_eq_of_ne hb, add_zero]
        exact hq b
    | @transfer p r hp hG =>
      refine ⟨⟨q, by rw [hf]; dsimp only; abel, hq⟩, hlt.le.trans hpf, fun c hc b hb hb0 ↦ ?_⟩
      rcases Finset.mem_union.1 (support_add hc) with hc | hc
      · exact hr c hc b hb hb0
      · rw [m.support_leadingTerm' hp, Finset.mem_singleton] at hc
        exact hc ▸ hG b hb hb0

/-- **Correctness of division.** A chain of division steps from `(f, 0)` to `(0, r)` computes a
remainder `r` of `f` on division by `G`, whatever divisor is chosen at each step. -/
theorem isRemainder_of_reflTransGen_divisionStep
    (h : Relation.ReflTransGen (m.DivisionStep G) (0, r) (f, 0)) : m.IsRemainder f G r := by
  obtain ⟨⟨q, hf, hq⟩, -, hr⟩ := exists_linearCombination_of_reflTransGen_divisionStep h
  exact isRemainder_iff.2 ⟨⟨q, by rw [hf, add_zero], hq⟩, hr⟩

/-- **Maximal division chains.** When the nonzero members of `G` have unit leading coefficients,
every chain from `(f, 0)` that cannot be extended ends at a pair `(0, r)`, and `r` is a remainder
of `f` on division by `G`. -/
theorem fst_eq_zero_and_isRemainder_of_reflTransGen_divisionStep
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (h : Relation.ReflTransGen (m.DivisionStep G) x (f, 0)) (hx : ∀ y, ¬ m.DivisionStep G y x) :
    x.1 = 0 ∧ m.IsRemainder f G x.2 := by
  have hx0 : x.1 = 0 := by
    by_contra hx0
    obtain ⟨y, hy⟩ := (exists_divisionStep_iff hG).2 hx0
    exact hx y hy
  obtain ⟨p, r⟩ := x
  obtain rfl : p = 0 := hx0
  exact ⟨rfl, isRemainder_of_reflTransGen_divisionStep h⟩

/-- **Existence of division chains.** When the nonzero members of `G` have unit leading
coefficients, every pair `x` is joined by a chain of division steps to a pair `(0, r)`. -/
theorem exists_reflTransGen_divisionStep (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (x : MvPolynomial σ R × MvPolynomial σ R) :
    ∃ r, Relation.ReflTransGen (m.DivisionStep G) (0, r) x := by
  induction x using (wellFounded_divisionStep m G).induction with
  | h x ih =>
    obtain ⟨p, r⟩ := x
    by_cases hp : p = 0
    · exact ⟨r, hp ▸ .refl⟩
    obtain ⟨y, hy⟩ := (exists_divisionStep_iff (x := (p, r)) hG).2 hp
    obtain ⟨r', hr'⟩ := ih y hy
    exact ⟨r', hr'.tail hy⟩

/-- For a Gröbner basis of `I` whose nonzero members have unit leading coefficients, every chain of
division steps from `(f, 0)` to `(0, r)` computes the normal form `r` of `f`. -/
theorem IsGroebnerBasis.eq_normalForm_of_reflTransGen_divisionStep {I : Ideal (MvPolynomial σ R)}
    (h : m.IsGroebnerBasis G I) (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hc : Relation.ReflTransGen (m.DivisionStep G) (0, r) (f, 0)) : r = h.normalForm hG f :=
  (h.isRemainder_iff_eq_normalForm hG).1 (isRemainder_of_reflTransGen_divisionStep hc)

/-- For a Gröbner basis of `I` whose nonzero members have unit leading coefficients, the
coefficients at the standard monomials of the remainder computed by any chain of division steps
from `(f, 0)` to `(0, r)` are the coordinates of the class of `f` in the standard-monomial basis of
the quotient. -/
theorem IsGroebnerBasis.basisQuotient_repr_mk_eq_coeff_of_reflTransGen_divisionStep
    {I : Ideal (MvPolynomial σ R)} (h : m.IsGroebnerBasis G I)
    (hG : ∀ g ∈ G, g ≠ 0 → IsUnit (m.leadingCoeff g))
    (hc : Relation.ReflTransGen (m.DivisionStep G) (0, r) (f, 0)) (c : m.standardMonomials I) :
    (h.basisQuotient hG).repr (Ideal.Quotient.mk I f) c = r.coeff c := by
  rw [h.basisQuotient_repr_mk hG, h.eq_normalForm_of_reflTransGen_divisionStep hG hc]

end MonomialOrder
