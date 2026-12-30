/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.IntegralClosure
public import TauCeti.RingTheory.MvPolynomial.Ideal.NewtonPolyhedron
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Algebra.MonoidAlgebra.Ideal
import TauCeti.Algebra.MonoidAlgebra.ReesAlgebra
import TauCeti.Analysis.Convex.Cone.Caratheodory
import TauCeti.Analysis.Convex.LatticeHull
import TauCeti.Data.Finsupp.RatEmbed
import TauCeti.Data.Rat.NumDenDvd

/-!
# Integral closure of monomial ideals

Let `I` be a monomial ideal of a polynomial ring `R[X_i : i ∈ σ]`. A monomial `x` is integral over
`I` exactly when `x ^ n ∈ I ^ n` for some `n ≠ 0`. In terms of exponents, this says that the
exponent of `x` lies in the *Newton polyhedron* of `I` (`Ideal.newtonPolyhedron`), the convex hull
in `σ → ℝ` of the exponents of the monomials of `I`. If `R` is reduced, the integral closure of `I`
is again a monomial ideal, so it is determined by the lattice points of the Newton polyhedron: a
polynomial is integral over `I` exactly when its Newton polytope lies in the Newton polyhedron of
`I`.

The *theorem of Reid, Roberts and Vitulli* says that in `d` variables over a reduced ring only the
first `d - 1` powers have to be tested: if `I, I ^ 2, …, I ^ (d - 1)` are integrally closed, so are
all powers of `I`. In one variable the condition on the powers is empty; in two variables it only
asks that `I` be integrally closed.

## Method

If `X ^ s` satisfies an equation of degree `d` over `I`, the coefficient of `X ^ (d • s)` in it
shows that `X ^ (n • s) ∈ I ^ n` for some `0 < n ≤ d`. That the integral closure is monomial over a
reduced ring comes from the description of the integral closure of the Rees algebra of a monomial
ideal in the algebra of a submonoid of a torsion-free group
(`AddMonoidAlgebra.isIntegral_reesAlgebra_ideal_span_of'_image_iff`), applied to
`σ →₀ ℕ ⊆ σ →₀ ℤ`.

For the last theorem, let `X ^ s` be integral over `I ^ n` with `n ≥ max d 1` and `I ≠ R`. Then `s`
dominates a combination of exponents of `I` with rational weights of sum `n`. These exponents are
nonzero vectors with nonnegative coordinates, so by a form of Carathéodory's theorem linearly
independent ones suffice, without decreasing the sum of the weights. These are at most `d ≤ n`
exponents, so one of them, `a`, has weight at least `1`. Removing one copy of it shows that
`X ^ (s - a)` is integral over `I ^ (n - 1)`, and induction applies.

## Main results

* `Ideal.IsMonomial.monomial_mem_integralClosure_iff`: a monomial `x` is integral over `I` if and
  only if `x ^ n ∈ I ^ n` for some `n ≠ 0`.
* `Ideal.IsMonomial.integralClosure`: over a reduced ring, the integral closure of a monomial ideal
  is monomial.
* `Ideal.IsMonomial.monomial_mem_integralClosure_iff_exponentVector_mem`: the exponents of the
  integral closure of `I` are the lattice points of the Newton polyhedron of `I`.
* `Ideal.IsMonomial.mem_integralClosure_iff_newtonPolytope_subset`: over a reduced ring, `f` is
  integral over `I` if and only if its Newton polytope lies in the Newton polyhedron of `I`.
* `Ideal.IsMonomial.integralClosure_pow_eq_self`: the theorem of Reid, Roberts and Vitulli, for
  monomial ideals in finitely many variables over a reduced ring.

## References

* C. Huneke and I. Swanson, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: §1.4, Propositions 1.4.2 and 1.4.6 and
  Theorem 1.4.10, the last with the proof in the authors' errata.
* L. Reid, L. G. Roberts and M. A. Vitulli, *Some results on normal homogeneous ideals*, Comm.
  Algebra 31 (2003), 4485–4506.
-/

public section

open MvPolynomial TauCeti

namespace Ideal

variable {σ R : Type*} [CommRing R] {I : Ideal (MvPolynomial σ R)}

/-- A monomial `X ^ s` is integral over a monomial ideal `I` exactly when `(X ^ s) ^ n ∈ I ^ n` for
some `n ≠ 0`. -/
theorem IsMonomial.monomial_mem_integralClosure_iff (hI : I.IsMonomial) {s : σ →₀ ℕ} :
    monomial s (1 : R) ∈ I.integralClosure ↔ ∃ n ≠ 0, monomial (n • s) (1 : R) ∈ I ^ n := by
  classical
  cases subsingleton_or_nontrivial R
  · simp only [Subsingleton.elim (1 : R) 0, map_zero, Submodule.zero_mem, and_true, true_iff]
    exact ⟨1, one_ne_zero⟩
  refine ⟨fun h ↦ ?_, fun ⟨n, hn, h⟩ ↦ mem_integralClosure_of_pow_mem_pow hn ?_⟩
  · obtain ⟨p, hp, hpI, hps⟩ := isIntegralElem_iff.1 (mem_integralClosure_iff.1 h)
    -- Compare the coefficients of the monomial with exponent `d • s`, `d` the degree of `p`.
    have hcoeff := congrArg (fun f ↦ AddMonoidAlgebra.coeff f (p.natDegree • s)) hps
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree] at hcoeff
    simp only [monomial_pow, one_pow, one_mul, AddMonoidAlgebra.coeff_add, add_apply, coeff_sum,
      coeff_monomial, ite_true, AddMonoidAlgebra.coeff_zero, zero_apply, coeff_mul_monomial',
      mul_one] at hcoeff
    obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (fun h0 ↦ one_ne_zero (α := R) (by rwa [h0, zero_add] at hcoeff))
    rw [Finset.mem_range] at hi
    refine ⟨p.natDegree - i, by omega, ?_⟩
    refine (hI.pow _).monomial_mem (hpI i) (mem_support_iff.2 ?_)
    have hsub : p.natDegree • s - i • s = (p.natDegree - i) • s := by
      ext j; simp [Nat.sub_mul]
    rw [← hsub]
    exact fun h0 ↦ hne (by rw [h0, ite_self])
  · rwa [monomial_pow, one_pow]

/-! ### The integral closure of a monomial ideal is monomial -/

/-- Exponents as elements of the free abelian group `σ →₀ ℤ`. -/
private noncomputable def intExponent (σ : Type*) : (σ →₀ ℕ) →+ (σ →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

private theorem intExponent_injective : Function.Injective (intExponent σ) := fun _ _ h ↦
  Finsupp.mapRange_injective ((↑) : ℕ → ℤ) Nat.cast_zero Nat.cast_injective
    (by simpa [intExponent] using h)

/-- Over a reduced ring, the integral closure of a monomial ideal is a monomial ideal. Reducedness
is needed: over `ℤ/4ℤ` the constant `2` is integral over the ideal `0`, but `1` is not. -/
theorem IsMonomial.integralClosure [IsReduced R] (hI : I.IsMonomial) :
    I.integralClosure.IsMonomial := by
  refine isMonomial_iff.2 fun f hf s hs ↦ ?_
  let e := (intExponent σ).mrangeRestrict
  have he : Function.Injective e := fun a b h ↦
    intExponent_injective (by simpa [e] using congrArg Subtype.val h)
  set E : Set (σ →₀ ℕ) := {a | monomial a (1 : R) ∈ I}
  -- Embed `R[σ →₀ ℕ]` in the algebra of a submonoid of the torsion-free group `σ →₀ ℤ`.
  let φ := AddMonoidAlgebra.mapDomainRingHom R e
  have hmap : I.map φ ≤ span (AddMonoidAlgebra.of' R _ '' (e '' E)) := by
    rw [hI.eq_span, map_span, span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact subset_span ⟨e a, ⟨a, ha, rfl⟩, by
      simp [φ, ← single_eq_monomial, AddMonoidAlgebra.of'_apply]⟩
  have hφ := (isIntegralElem_iff_isIntegral_monomial_one _ _).1 <| mem_integralClosure_iff.1 <|
    integralClosure_mono hmap <| map_integralClosure_le φ I (mem_map_of_mem φ hf)
  have h1 := (AddMonoidAlgebra.isIntegral_reesAlgebra_ideal_span_of'_image_iff _ _).1 hφ 1
  rw [Polynomial.coeff_monomial_same, AddMonoidAlgebra.mem_ideal_span_of'_image_iff
    fun d _ ↦ Set.add_mem_saturatedMultiple d] at h1
  have hes : e s ∈ (e '' E).saturatedMultiple 1 := by
    by_contra h
    refine mem_support_iff.1 hs ?_
    have h0 := h1 _ h
    rwa [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain,
      Finsupp.mapDomain_apply_of_injective he] at h0
  -- Pull the resulting equation `c • e s = t.sum + d` back to exponents.
  obtain ⟨c, hc, t, ht, hcard, d, hd⟩ := Set.mem_saturatedMultiple.1 hes
  choose r hr using (intExponent σ).mrangeRestrict_surjective
  have hrt : (t.map r).map e = t := by simp [Multiset.map_map, e, hr]
  refine hI.monomial_mem_integralClosure_iff.2 ⟨c, hc.ne', hI.monomial_mem_pow_iff.2
    ⟨t.map r, fun a ha ↦ ?_, by simpa using hcard, le_iff_exists_add.2 ⟨r d, he ?_⟩⟩⟩
  · obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨b, hb, hbg⟩ := ht g hg
    rwa [he ((hr g).trans hbg.symm)]
  · rw [map_nsmul, hd, map_add, map_multiset_sum, hrt]
    exact congrArg _ (hr d).symm

/-! ### The integral closure and the Newton polyhedron -/

/-- The exponents of the integral closure of a monomial ideal `I` are the lattice points of the
Newton polyhedron of `I`. -/
theorem IsMonomial.monomial_mem_integralClosure_iff_exponentVector_mem (hI : I.IsMonomial)
    {s : σ →₀ ℕ} :
    monomial s (1 : R) ∈ I.integralClosure ↔ exponentVector s ∈ I.newtonPolyhedron := by
  rw [newtonPolyhedron_def, exponentVector_mem_convexHull_image_iff,
    hI.monomial_mem_integralClosure_iff]
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨t, ht, rfl, hsum⟩ := hI.monomial_mem_pow_iff.1 h
    -- Add the difference between `n • s` and the sum of the exponents to one of them.
    obtain ⟨d, hd⟩ := le_iff_exists_add.1 hsum
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (Nat.pos_of_ne_zero hn)
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
    simp only [Multiset.mem_cons, forall_eq_or_imp] at ht
    refine ⟨(a + d) ::ₘ t, by simp, ?_, by simp_all [add_right_comm]⟩
    simp only [Multiset.mem_cons, forall_eq_or_imp, Set.mem_ofPred_eq]
    refine ⟨?_, ht.2⟩
    by_contra had
    exact I.isLowerSet_setOf_monomial_notMem (show a ≤ a + d from le_self_add) had ht.1
  · rintro ⟨t, ht0, ht, hsum⟩
    exact ⟨t.card, by simpa using ht0, hI.monomial_mem_pow_iff.2 ⟨t, ht, rfl, hsum.le⟩⟩

/-- Over a reduced ring, a polynomial is integral over a monomial ideal `I` exactly when its Newton
polytope lies in the Newton polyhedron of `I`. -/
theorem IsMonomial.mem_integralClosure_iff_newtonPolytope_subset [IsReduced R]
    (hI : I.IsMonomial) {f : MvPolynomial σ R} :
    f ∈ I.integralClosure ↔ f.newtonPolytope ⊆ I.newtonPolyhedron := by
  rw [hI.integralClosure.mem_iff, newtonPolytope_subset_iff I.convex_newtonPolyhedron]
  exact forall₂_congr fun _ _ ↦ hI.monomial_mem_integralClosure_iff_exponentVector_mem

/-- A monomial ideal and its integral closure have the same Newton polyhedron. -/
@[simp]
theorem IsMonomial.newtonPolyhedron_integralClosure (hI : I.IsMonomial) :
    I.integralClosure.newtonPolyhedron = I.newtonPolyhedron :=
  ((newtonPolyhedron_subset_iff I.convex_newtonPolyhedron).2 fun _ hs ↦
    hI.monomial_mem_integralClosure_iff_exponentVector_mem.1 hs).antisymm
    (newtonPolyhedron_mono I.le_integralClosure)

/-! ### Powers of monomial ideals -/

/-- If the exponent `s` dominates a combination, with nonnegative rational weights of sum at least
`n`, of exponents of monomials of a monomial ideal `I`, then `X ^ s` is integral over `I ^ n`. -/
theorem IsMonomial.monomial_mem_integralClosure_pow_of_sum_le {κ : Type*} [Fintype κ]
    (hI : I.IsMonomial) {n : ℕ} {s : σ →₀ ℕ} {v : κ → σ →₀ ℕ}
    (hv : ∀ k, monomial (v k) (1 : R) ∈ I) {q : κ → ℚ} (hq : 0 ≤ q) (hn : (n : ℚ) ≤ ∑ k, q k)
    (hs : ∀ i, ∑ k, q k * v k i ≤ s i) : monomial s (1 : R) ∈ (I ^ n).integralClosure := by
  obtain ⟨N, c, hN, hc⟩ := Finset.exists_nat_mul_eq_natCast Finset.univ fun k _ ↦ hq k
  replace hc k : (N : ℚ) * q k = c k := hc k (Finset.mem_univ k)
  have hNn : n * N ≤ ∑ k, c k := by
    have : (N : ℚ) * n ≤ ∑ k, (c k : ℚ) := by
      simpa only [← hc, ← Finset.mul_sum] using mul_le_mul_of_nonneg_left hn N.cast_nonneg
    rw [mul_comm]
    exact_mod_cast this
  refine (hI.pow n).monomial_mem_integralClosure_iff.2 ⟨N, hN.ne', ?_⟩
  rw [← pow_mul]
  refine pow_le_pow_right hNn (hI.monomial_mem_pow_iff.2
    ⟨∑ k, c k • {v k}, fun a ha ↦ ?_, by simp, fun i ↦ ?_⟩)
  · obtain ⟨k, -, hk⟩ := Multiset.mem_sum.1 ha
    obtain rfl := Multiset.mem_singleton.1 (Multiset.mem_of_mem_nsmul hk)
    exact hv k
  · have h : ∑ k, (c k : ℚ) * v k i ≤ N * s i := by
      simpa only [← hc, mul_assoc, ← Finset.mul_sum] using
        mul_le_mul_of_nonneg_left (hs i) N.cast_nonneg
    have h' : ∑ k, c k * v k i ≤ N * s i := by exact_mod_cast h
    simpa [Multiset.sum_sum, Multiset.sum_nsmul, sum_apply] using h'

/-- If `X ^ s` is integral over `I ^ n` for a monomial ideal `I`, then `s` dominates a combination
of finitely many exponents of monomials of `I`, with nonnegative rational weights of sum `n`. -/
private theorem IsMonomial.exists_weights_of_mem_integralClosure_pow (hI : I.IsMonomial) {n : ℕ}
    {s : σ →₀ ℕ} (hs : monomial s (1 : R) ∈ (I ^ n).integralClosure) :
    ∃ (T : Finset (σ →₀ ℕ)) (w : T → ℚ), (∀ a ∈ T, monomial a (1 : R) ∈ I) ∧ 0 ≤ w ∧
      ∑ a, w a = n ∧ ∀ i, ∑ a, w a * (a : σ →₀ ℕ) i ≤ s i := by
  classical
  obtain ⟨c, hc, h⟩ := (hI.pow _).monomial_mem_integralClosure_iff.1 hs
  rw [← pow_mul] at h
  obtain ⟨t, ht, hcard, hsum⟩ := hI.monomial_mem_pow_iff.1 h
  have hc' : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
  refine ⟨t.toFinset, fun a ↦ t.count (a : σ →₀ ℕ) / c,
    fun a ha ↦ ht a (Multiset.mem_toFinset.1 ha), fun a ↦ by positivity, ?_, fun i ↦ ?_⟩
  · rw [← Finset.sum_div, Finset.sum_coe_sort t.toFinset fun a ↦ (t.count a : ℚ),
      ← Nat.cast_sum, Multiset.toFinset_sum_count_eq, hcard]
    push_cast
    field_simp
  · have h1 : ∑ a ∈ t.toFinset, t.count a * a i ≤ c * s i := by
      simpa [Finset.sum_multiset_count, sum_apply] using hsum i
    have h2 : ∑ a ∈ t.toFinset, (t.count a : ℚ) * a i ≤ c * s i := by exact_mod_cast h1
    rw [← Finset.sum_coe_sort] at h2
    simp only [div_mul_eq_mul_div]
    rwa [← Finset.sum_div, div_le_iff₀' hc']

/-- If the vectors `v k ∈ ℚ ^ σ` with nonzero weights `u k` are linearly independent and the weights
have sum at least `m ≥ max (card σ) 1`, then one of the weights is at least `1`. -/
private theorem exists_one_le_of_linearIndepOn [Finite σ] {κ : Type*} [Fintype κ] {v : κ → σ → ℚ}
    {u : κ → ℚ} (hli : LinearIndepOn ℚ v (Function.support u)) {m : ℕ} (hm : m ≠ 0)
    (hσ : Nat.card σ ≤ m) (hsum : (m : ℚ) ≤ ∑ k, u k) : ∃ k, 1 ≤ u k := by
  classical
  have := Fintype.ofFinite σ
  have hcard : (Finset.univ.filter fun k ↦ u k ≠ 0).card ≤ m := by
    have := hli.linearIndependent.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card (α := σ)] at this
    refine le_trans (le_of_eq ?_) (this.trans hσ)
    rw [Fintype.card_subtype]
    simp
  rw [← Finset.sum_filter_ne_zero] at hsum
  have hm' : (0 : ℚ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hsum' : ∑ _ ∈ Finset.univ.filter (fun k ↦ u k ≠ 0), (1 : ℚ) ≤
      ∑ k ∈ Finset.univ.filter (fun k ↦ u k ≠ 0), u k := by
    rw [Finset.sum_const, nsmul_one]
    exact le_trans (by exact_mod_cast hcard) hsum
  obtain ⟨k, -, hk⟩ := Finset.exists_le_of_sum_le
    (Finset.nonempty_of_sum_ne_zero (hm'.trans_le hsum).ne') hsum'
  exact ⟨k, hk⟩

/-- The inductive step in the theorem of Reid, Roberts and Vitulli, for a proper monomial ideal `I`:
if `I ^ n` is integrally closed and `n + 1` is at least the number of variables, every monomial
integral over `I ^ (n + 1)` is the product of a monomial of `I` and a monomial integral over
`I ^ n`, hence lies in `I ^ (n + 1)`. -/
private theorem IsMonomial.monomial_mem_pow_of_mem_integralClosure [Finite σ] (hI : I.IsMonomial)
    (hI0 : (1 : MvPolynomial σ R) ∉ I) {n : ℕ} (hn : Nat.card σ ≤ n + 1)
    (ih : (I ^ n).integralClosure ≤ I ^ n) {s : σ →₀ ℕ}
    (hs : monomial s (1 : R) ∈ (I ^ (n + 1)).integralClosure) :
    monomial s (1 : R) ∈ I ^ (n + 1) := by
  classical
  obtain ⟨T, w, hT, hw, hwsum, hws⟩ := hI.exists_weights_of_mem_integralClosure_pow hs
  have hvI (a : T) : monomial (a : σ →₀ ℕ) (1 : R) ∈ I := hT a a.property
  let v (a : T) : σ → ℚ := ratEmbed (a : σ →₀ ℕ)
  -- The exponents are nonzero and nonnegative, so `0` is only trivially a nonnegative combination
  -- of them, and at most `card σ ≤ n + 1` of them suffice. One of the weights is then at least `1`.
  obtain ⟨u, hu, -, huv, hli, hle⟩ := exists_nonneg_sum_smul_eq_and_linearIndepOn_and_sum_le v
    (fun b hb hb0 ↦ by
      ext a
      have ha : (a : σ →₀ ℕ) ≠ 0 := fun h ↦ hI0 (by simpa [h] using hvI a)
      obtain ⟨i, hi⟩ : ∃ i, (a : σ →₀ ℕ) i ≠ 0 := by simpa using Finsupp.ne_iff.1 ha
      have h0 := congrFun hb0 i
      simp only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ratEmbed_apply,
        Pi.zero_apply] at h0
      rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (hb a) (Nat.cast_nonneg _)] at h0
      rw [Pi.zero_apply]
      exact (mul_eq_zero.1 (h0 a (Finset.mem_univ a))).resolve_right (Nat.cast_ne_zero.2 hi)) hw
  rw [hwsum] at hle
  obtain ⟨a, ha⟩ := exists_one_le_of_linearIndepOn hli n.succ_ne_zero hn hle
  -- Remove one copy of the exponent with that weight.
  have hus (i : σ) : ∑ b, u b * (b : σ →₀ ℕ) i ≤ s i := by
    simpa [Finset.sum_apply, v] using (congrFun huv i).trans_le (by simpa [v] using hws i)
  have has : (a : σ →₀ ℕ) ≤ s := fun i ↦ by
    have h1 : ((a : σ →₀ ℕ) i : ℚ) ≤ u a * (a : σ →₀ ℕ) i :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) ha
    have h2 := Finset.single_le_sum (f := fun b ↦ u b * ((b : σ →₀ ℕ) i : ℚ))
      (fun b _ ↦ mul_nonneg (hu b) (Nat.cast_nonneg _)) (Finset.mem_univ a)
    exact_mod_cast h1.trans (h2.trans (hus i))
  have hsub : monomial (s - (a : σ →₀ ℕ)) (1 : R) ∈ I ^ n := by
    refine ih (hI.monomial_mem_integralClosure_pow_of_sum_le hvI (q := u - Pi.single a 1)
      (fun b ↦ ?_) ?_ fun i ↦ ?_)
    · rcases eq_or_ne b a with rfl | hb
      · simpa using ha
      · simpa [hb] using hu b
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
        ite_true]
      push_cast at hle
      linarith
    · simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finsupp.tsub_apply,
        Nat.cast_sub (has i)]
      exact sub_le_sub_right (hus i) _
  rw [← tsub_add_cancel_of_le has, ← mul_one (1 : R), ← monomial_mul_monomial, pow_succ]
  exact mul_mem_mul hsub (hvI a)

/-- **The theorem of Reid, Roberts and Vitulli.** Let `I` be a monomial ideal in `d` variables over
a reduced ring. If the powers `I, I ^ 2, …, I ^ (d - 1)` are integrally closed, then all powers of
`I` are integrally closed. -/
theorem IsMonomial.integralClosure_pow_eq_self [Finite σ] [IsReduced R] (hI : I.IsMonomial)
    (h : ∀ m, 0 < m → m < Nat.card σ → (I ^ m).integralClosure = I ^ m) (n : ℕ) :
    (I ^ n).integralClosure = I ^ n := by
  refine le_antisymm ?_ (le_integralClosure _)
  by_cases hI0 : (1 : MvPolynomial σ R) ∈ I
  · rw [(eq_top_iff_one I).2 hI0, ← one_eq_top, one_pow, one_eq_top]
    exact le_top
  induction n with
  | zero => simp [one_eq_top]
  | succ n ih =>
    rcases lt_or_ge (n + 1) (Nat.card σ) with hn | hn
    · exact (h _ n.succ_pos hn).le
    · exact (hI.pow _).integralClosure.le_iff.2 fun s hs ↦
        hI.monomial_mem_pow_of_mem_integralClosure hI0 hn ih hs

end Ideal
