/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.Map.ZMod
import TauCeti.Algebra.Polynomial.PartialFractions
import TauCeti.RingTheory.Polynomial.Monic.Squarefree
import TauCeti.RingTheory.Polynomial.Resultant.CommonFactor

/-!
# The discriminant near a polynomial with a single double root

Let `f` be a monic integral polynomial and `p` a natural number such that
`f ≡ (X - r) ^ 2 * g (mod p)` for a monic `g` with `g(r)` prime to `p`. Modulo `p ^ 2` the
discriminant of `f` is then determined by the single value `f(r)`:

`disc f ≡ -4 · f(r) · g(r) ^ 3 · disc g (mod p ^ 2)`.

As `p` divides `f(r)`, it divides `disc f`. When `p` is an odd prime dividing neither `g(r)` nor
`disc g`, so that the reduction of `f` modulo `p` has exactly one repeated root and that root is
double, `p ^ 2` divides `disc f` if and only if it divides `f(r)`: the discriminant has `p`-adic
valuation exactly one if and only if `f(r)` does. This is the first-order behaviour of the
discriminant along the stratum of residue polynomials with a single double root, which enters the
count of monic polynomials whose discriminant has valuation exactly one.

Conversely, every monic integral polynomial whose discriminant has valuation exactly one at a prime
`p` lies on this stratum: its reduction modulo `p` is `(X - r) ^ 2 g` with `g` squarefree and
`g(r) ≠ 0`. Otherwise the reduction and its derivative share a monic factor of degree at least two
(the square root of the repeated part, or `(X - r) ^ 2` at a triple root), and `p ^ 2` divides the
discriminant by `Polynomial.Monic.pow_natDegree_dvd_discr_of_dvd_map`. Together these give, for an
odd prime `p`, a criterion for the discriminant of a monic polynomial to have valuation exactly one,
in terms of its reduction modulo `p` and the single value `f(r)` modulo `p ^ 2`.

The congruence comes from an identity over an arbitrary commutative ring `R` containing an
element `π` with `π ^ 2 = 0`, such as `p` in `ZMod (p ^ 2)`: if `g` is monic and `g(r)` is a
unit, then
`disc ((X - r) ^ 2 * g + π * h) = -4 · π · h(r) · g(r) ^ 3 · disc g`
for every `h` for which the left-hand polynomial stays monic of degree `deg g + 2`.

## Main results

* `Polynomial.discr_X_sub_C_sq_mul_add_C_mul`: the identity over a ring with `π ^ 2 = 0`.
* `Polynomial.Monic.discr_modEq_of_dvd_sub_X_sub_C_sq_mul`: the congruence modulo `p ^ 2` for an
  integral polynomial congruent to `(X - r) ^ 2 * g` modulo `p`.
* `Polynomial.sq_dvd_discr_iff_of_dvd_sub_X_sub_C_sq_mul`: for an odd prime `p` and `g` with
  `p ∤ g(r)` and `p ∤ disc g`, `p ^ 2` divides `disc f` exactly when it divides `f(r)`.
* `Polynomial.Monic.exists_map_eq_X_sub_C_sq_mul_of_dvd_discr_of_not_sq_dvd_discr`: if a prime
  `p` divides `disc f` exactly once, the reduction of `f` modulo `p` is `(X - r) ^ 2 g` with `g`
  monic squarefree and `g(r) ≠ 0`.
* `Polynomial.exists_lift_of_map_eq_X_sub_C_sq_mul`: a reduction `(X - r) ^ 2 g` with `g` monic
  squarefree and `g(r) ≠ 0` lifts to `f ≡ (X - r.val) ^ 2 G (mod p)` with `G` monic,
  `p ∤ G(r.val)` and `p ∤ disc G`.
* `Polynomial.dvd_discr_and_not_sq_dvd_discr_iff_of_dvd_sub_X_sub_C_sq_mul`: for an odd prime `p`,
  on that stratum `disc f` has valuation exactly one exactly when `p ^ 2 ∤ f(r)`.
* `Polynomial.Monic.dvd_discr_and_not_sq_dvd_discr_iff`: for an odd prime `p`, `disc f` has
  valuation exactly one if and only if `f ≡ (X - r) ^ 2 g (mod p)` with `p ∤ g(r)`, `p ∤ disc g`
  and `p ^ 2 ∤ f(r)`.

## Implementation notes

Over `R`, the polynomials `(X - r) ^ 2` and `g` are coprime because `g(r)` is a unit, so the
partial fraction decomposition `Polynomial.exists_eq_mul_X_sub_C_pow_add_mul` writes
`h = K (X - r) ^ 2 + ρ g` with `deg ρ < 2`. This factors `(X - r) ^ 2 g + π h` exactly as
`((X - r) ^ 2 + π ρ) (g + π K)`, a one-step Hensel lift. The discriminant of a product of monic
polynomials (`Polynomial.Monic.discr_mul`) then separates the quadratic factor, whose
discriminant is `-4 π ρ(r)`, from a cofactor and a resultant that only matter modulo `π`.

## References

* A. Ash, J. Brakenhoff and T. Zarrabi, *Equality of polynomial and field discriminants*,
  Experiment. Math. 16 (2007), §6.
* M. Bhargava, A. Shankar and X. Wang, *Squarefree values of polynomial discriminants I*,
  Invent. Math. 228 (2022), §1.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Multiplication by an element `π` with `π ^ 2 = 0` only sees residues modulo `π`. -/
private theorem mul_eq_mul_of_mk_eq {π : R} (hπ : π ^ 2 = 0) {x y : R}
    (h : Ideal.Quotient.mk (Ideal.span {π}) x = Ideal.Quotient.mk _ y) : π * x = π * y := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp h)
  linear_combination c * hπ - π * hc

/-- The square of a monic linear polynomial has degree `2`. -/
private theorem natDegree_X_sub_C_sq [Nontrivial R] (r : R) : ((X - C r) ^ 2).natDegree = 2 := by
  compute_degree!

/-- The monic quadratic `(X - r) ^ 2 + π ρ` with `π ^ 2 = 0` and `deg ρ < 2` has discriminant
`-4 π ρ(r)`. -/
private theorem discr_X_sub_C_sq_add_C_mul {π : R} (hπ : π ^ 2 = 0) (r : R) {ρ : R[X]}
    (hρ : ρ.natDegree < 2) : ((X - C r) ^ 2 + C π * ρ).discr = -4 * π * ρ.eval r := by
  nontriviality R
  obtain ⟨c₁, c₀, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (by omega : ρ.natDegree ≤ 1)
  have hF : (X - C r) ^ 2 + C π * (C c₁ * X + C c₀) =
      X ^ 2 + C (π * c₁ - 2 * r) * X + C (r ^ 2 + π * c₀) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
    ring
  have hdeg : (X ^ 2 + C (π * c₁ - 2 * r) * X + C (r ^ 2 + π * c₀)).degree = 2 := by
    compute_degree!
  rw [hF, discr_of_degree_eq_two hdeg]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C]
  norm_num
  linear_combination c₁ ^ 2 * hπ

/-- **The discriminant near a single double root.** Let `π` be an element of a commutative ring
with `π ^ 2 = 0`, let `g` be monic with `g(r)` a unit, and let `h` be such that `π h` has degree
less than `deg g + 2`, so that `(X - r) ^ 2 g + π h` is monic of degree `deg g + 2`. Then its
discriminant is `-4 · π h(r) · g(r) ^ 3 · disc g`. -/
theorem discr_X_sub_C_sq_mul_add_C_mul {π : R} (hπ : π ^ 2 = 0) {r : R} {g h : R[X]}
    (hg : g.Monic) (hgr : IsUnit (g.eval r)) (hh : (C π * h).natDegree < g.natDegree + 2) :
    ((X - C r) ^ 2 * g + C π * h).discr =
      -4 * (π * h.eval r) * g.eval r ^ 3 * g.discr := by
  nontriviality R
  have hX : ((X - C r) ^ 2).Monic := (monic_X_sub_C r).pow 2
  have hXdeg := natDegree_X_sub_C_sq r
  -- A one-step Hensel lift: `(X - r) ^ 2 g + π h = ((X - r) ^ 2 + π ρ) (g + π K)`.
  obtain ⟨K, ρ, hsplit, hρ⟩ := exists_eq_mul_X_sub_C_pow_add_mul h hg hgr 2
  replace hρ : ρ.natDegree < 2 := by
    by_cases hρ0 : ρ = 0
    · simp [hρ0]
    · exact (natDegree_lt_iff_degree_lt hρ0).mpr hρ
  have hπρ : (C π * ρ).degree < ((X - C r) ^ 2).degree := degree_lt_degree <| by
    rw [hXdeg]; exact (natDegree_C_mul_le π ρ).trans_lt hρ
  have hF₁ : ((X - C r) ^ 2 + C π * ρ).Monic := hX.add_of_left hπρ
  have hF₁deg : ((X - C r) ^ 2 + C π * ρ).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_degree_lt hπρ, hXdeg]
  have hπK : (C π * K).degree < g.degree := by
    by_cases hK0 : C π * K = 0
    · rw [hK0, degree_zero, bot_lt_iff_ne_bot, Ne, degree_eq_bot]
      exact hg.ne_zero
    refine degree_lt_degree ?_
    have hlt : (C π * h - C π * ρ * g).natDegree < g.natDegree + 2 := by
      refine (natDegree_sub_le _ _).trans_lt (max_lt hh (natDegree_mul_le.trans_lt ?_))
      have := (natDegree_C_mul_le π ρ).trans_lt hρ
      omega
    rw [show C π * h - C π * ρ * g = (X - C r) ^ 2 * (C π * K) by rw [hsplit]; ring,
      hX.natDegree_mul' hK0, hXdeg] at hlt
    omega
  have hF₂ : (g + C π * K).Monic := hg.add_of_left hπK
  have hCπ : C π ^ 2 = 0 := by rw [← C_pow, hπ, C_0]
  have hfac : (X - C r) ^ 2 * g + C π * h = ((X - C r) ^ 2 + C π * ρ) * (g + C π * K) := by
    linear_combination C π * hsplit - ρ * K * hCπ
  -- Modulo `π` the factors are `(X - r) ^ 2` and `g`, which is all that `π` times their
  -- resultant, or `π` times the discriminant of the cofactor, can see.
  set φ := Ideal.Quotient.mk (Ideal.span {π})
  have hφπ : φ π = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self π)
  have hm₁ : ((X - C r) ^ 2 + C π * ρ).map φ = (X - C (φ r)) ^ 2 := by simp [hφπ]
  have hm₂ : (g + C π * K).map φ = g.map φ := by simp [hφπ]
  have hd₂ : π * (g + C π * K).discr = π * g.discr :=
    mul_eq_mul_of_mk_eq hπ <| by rw [← hF₂.discr_map, ← hg.discr_map, hm₂]
  have hres : π * ((X - C r) ^ 2 + C π * ρ).resultant (g + C π * K) = π * g.eval r ^ 2 := by
    refine mul_eq_mul_of_mk_eq hπ ?_
    rw [hF₁deg, natDegree_add_eq_left_of_degree_lt hπK, ← resultant_map_map, hm₁, hm₂,
      resultant_X_sub_C_pow_left _ _ _ _ natDegree_map_le, eval_map_apply, map_pow]
  have hh₀ : h.eval r = ρ.eval r * g.eval r := by simp [hsplit]
  rw [hfac, hF₁.discr_mul hF₂, discr_X_sub_C_sq_add_C_mul hπ r hρ, hh₀]
  linear_combination
    (-4 * ρ.eval r * ((X - C r) ^ 2 + C π * ρ).resultant (g + C π * K) ^ 2) * hd₂ +
    (-4 * ρ.eval r * g.discr *
      (((X - C r) ^ 2 + C π * ρ).resultant (g + C π * K) + g.eval r ^ 2)) * hres

/-- **The discriminant modulo `p ^ 2` near a single double root.** Let `f` and `g` be monic
integral polynomials with `deg f = deg g + 2` and `f ≡ (X - r) ^ 2 g (mod p)`, and let `g(r)` be
prime to `p`. Then `disc f ≡ -4 · f(r) · g(r) ^ 3 · disc g (mod p ^ 2)`. -/
theorem Monic.discr_modEq_of_dvd_sub_X_sub_C_sq_mul {f g : ℤ[X]} {r : ℤ} {p : ℕ} (hf : f.Monic)
    (hg : g.Monic) (hdeg : f.natDegree = g.natDegree + 2)
    (hfg : C (p : ℤ) ∣ f - (X - C r) ^ 2 * g) (hgr : IsCoprime (g.eval r) p) :
    f.discr ≡ -4 * f.eval r * g.eval r ^ 3 * g.discr [ZMOD p ^ 2] := by
  obtain ⟨h, hh⟩ := hfg
  have hfh : f = (X - C r) ^ 2 * g + C (p : ℤ) * h := by rw [← hh]; ring
  have hfr : f.eval r = p * h.eval r := by simp [hfh]
  -- `f - (X - r) ^ 2 g` is a difference of monic polynomials of the same degree.
  have hlt : (C (p : ℤ) * h).natDegree < g.natDegree + 2 := by
    rw [← hh]
    refine IsMonicOfDegree.natDegree_sub_lt (by omega) ⟨hdeg, hf⟩
      ⟨?_, (monic_X_sub_C r).pow 2 |>.mul hg⟩
    rw [((monic_X_sub_C r).pow 2).natDegree_mul hg, natDegree_X_sub_C_sq, add_comm]
  -- Pass to `ZMod (p ^ 2)`, where `p` squares to zero; it is the zero ring only for `p = 1`.
  rcases eq_or_ne p 1 with rfl | hp1
  · simp [Int.modEq_one]
  have : Nontrivial (ZMod (p ^ 2)) := ZMod.nontrivial_iff.mpr <| by
    simpa [Nat.pow_eq_one] using hp1
  set φ := Int.castRingHom (ZMod (p ^ 2))
  have hπ : φ p ^ 2 = 0 := by simp [φ, ← Nat.cast_pow]
  have hunit : IsUnit (φ (g.eval r)) :=
    (ZMod.isUnit_intCast_iff_isCoprime _ (p ^ 2)).mpr (by push_cast; exact hgr.symm.pow_left)
  have hmap : f.map φ = (X - C (φ r)) ^ 2 * g.map φ + C (φ p) * h.map φ := by simp [hfh]
  have key := discr_X_sub_C_sq_mul_add_C_mul hπ (r := φ r) (hg.map φ) (by rwa [eval_map_apply])
    (h := h.map φ) <| by
      rw [hg.natDegree_map, ← map_C, ← Polynomial.map_mul]
      exact natDegree_map_le.trans_lt hlt
  rw [← hmap, hf.discr_map, hg.discr_map, eval_map_apply, eval_map_apply] at key
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  simpa [φ, hfr, mul_assoc] using key

/-- **Valuation one along the single-double-root stratum.** Let `p` be an odd prime, and let `f`
and `g` be monic integral polynomials with `deg f = deg g + 2` and `f ≡ (X - r) ^ 2 g (mod p)`,
where `p` divides neither `g(r)` nor `disc g`. Then `p ^ 2` divides `disc f` if and only if it
divides `f(r)`. Since `p` divides both, the discriminant has `p`-adic valuation exactly one if
and only if `f(r)` does. -/
theorem sq_dvd_discr_iff_of_dvd_sub_X_sub_C_sq_mul {f g : ℤ[X]} {r : ℤ} {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hf : f.Monic) (hg : g.Monic) (hdeg : f.natDegree = g.natDegree + 2)
    (hfg : C (p : ℤ) ∣ f - (X - C r) ^ 2 * g) (hgr : ¬ (p : ℤ) ∣ g.eval r)
    (hdg : ¬ (p : ℤ) ∣ g.discr) :
    (p : ℤ) ^ 2 ∣ f.discr ↔ (p : ℤ) ^ 2 ∣ f.eval r := by
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have h2 : IsCoprime (p : ℤ) 2 := hpZ.coprime_iff_not_dvd.mpr fun h ↦
    hp2 <| (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (by exact_mod_cast h)
  have hu : IsCoprime ((p : ℤ) ^ 2) (-4 * g.eval r ^ 3 * g.discr) := by
    refine IsCoprime.pow_left (IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_)
    · have := (h2.pow_right (n := 2)).neg_right
      norm_num at this
      exact this
    · exact (hpZ.coprime_iff_not_dvd.mpr hgr).pow_right
    · exact hpZ.coprime_iff_not_dvd.mpr hdg
  have hmod := hf.discr_modEq_of_dvd_sub_X_sub_C_sq_mul hg hdeg hfg
    (hpZ.coprime_iff_not_dvd.mpr hgr).symm
  rw [Int.dvd_iff_emod_eq_zero, hmod, ← Int.dvd_iff_emod_eq_zero,
    show -4 * f.eval r * g.eval r ^ 3 * g.discr = f.eval r * (-4 * g.eval r ^ 3 * g.discr) by ring]
  exact hu.dvd_mul_right_iff

/-- **Discriminants of valuation one have a single double root modulo `p`.** Let `f` be a monic
integral polynomial and `p` a prime dividing its discriminant exactly once. Then the reduction of
`f` modulo `p` is `(X - r) ^ 2 g` with `g` monic and squarefree and `g(r) ≠ 0`: it has exactly one
repeated root, which is rational and double. Otherwise the reduction and its derivative share a
monic factor of degree at least two, and `p ^ 2` divides the discriminant. -/
theorem Monic.exists_map_eq_X_sub_C_sq_mul_of_dvd_discr_of_not_sq_dvd_discr {f : ℤ[X]}
    (hf : f.Monic) {p : ℕ} [Fact p.Prime] (hdvd : (p : ℤ) ∣ f.discr)
    (hsq : ¬ (p : ℤ) ^ 2 ∣ f.discr) :
    ∃ (r : ZMod p) (g : (ZMod p)[X]), g.Monic ∧ Squarefree g ∧ g.eval r ≠ 0 ∧
      f.map (Int.castRingHom (ZMod p)) = (X - C r) ^ 2 * g := by
  set F := f.map (Int.castRingHom (ZMod p))
  -- A common monic factor of `F` and `F'` has degree at most one.
  have hcommon {Φ : (ZMod p)[X]} (hΦ : Φ.Monic) (h₁ : Φ ∣ F) (h₂ : Φ ∣ derivative F) :
      Φ.natDegree ≤ 1 := by
    by_contra! h
    exact hsq <| (pow_dvd_pow _ h).trans (hf.pow_natDegree_dvd_discr_of_dvd_map hΦ h₁ h₂)
  have hF : ¬ Squarefree F := by
    rw [← PerfectField.separable_iff_squarefree, hf.separable_map_zmod_iff_not_dvd_discr]
    exact not_not.mpr hdvd
  obtain ⟨e, g, he, hg, hgsq, hFeg⟩ := (show F.Monic from hf.map _).exists_sq_mul_squarefree
  have he1 : e.natDegree = 1 := by
    refine le_antisymm (hcommon he ⟨e * g, by rw [← hFeg]; ring⟩ ?_) ?_
    · simpa using pow_sub_one_dvd_derivative_of_pow_dvd (n := 2) ⟨g, hFeg.symm⟩
    · by_contra! h
      rw [eq_one_of_monic_natDegree_zero he (by omega), one_pow, one_mul] at hFeg
      exact hF (hFeg ▸ hgsq)
  set r := -e.coeff 0
  have her : e = X - C r := by rw [he.eq_X_add_C he1, map_neg, sub_neg_eq_add]
  refine ⟨r, g, hg, hgsq, fun hgr ↦ ?_, by rw [← hFeg, her]⟩
  -- A further root `r` of `g` would make `(X - r) ^ 2` a common factor of `F` and `F'`.
  obtain ⟨g₁, rfl⟩ := dvd_iff_isRoot.mpr hgr
  have h3 : (X - C r) ^ 3 ∣ F := ⟨g₁, by rw [← hFeg, her]; ring⟩
  have := hcommon ((monic_X_sub_C r).pow 2) ((pow_dvd_pow _ (by norm_num)).trans h3)
    (pow_sub_one_dvd_derivative_of_pow_dvd h3)
  rw [(monic_X_sub_C r).natDegree_pow, natDegree_X_sub_C] at this
  omega

/-- **Lifting a single-double-root reduction.** Let `p` be a prime and `f` an integral polynomial
whose reduction modulo `p` is `(X - r) ^ 2 g` with `g` monic squarefree and `g(r) ≠ 0`. Then
`f ≡ (X - r.val) ^ 2 G (mod p)` for a monic integral lift `G` of `g`, and `p` divides neither
`G(r.val)` nor `disc G`. -/
theorem exists_lift_of_map_eq_X_sub_C_sq_mul {f : ℤ[X]} {p : ℕ} [Fact p.Prime] {r : ZMod p}
    {g : (ZMod p)[X]} (hg : g.Monic) (hgs : Squarefree g) (hgr : g.eval r ≠ 0)
    (hfg : f.map (Int.castRingHom (ZMod p)) = (X - C r) ^ 2 * g) :
    ∃ G : ℤ[X], G.Monic ∧ G.map (Int.castRingHom (ZMod p)) = g ∧
      C (p : ℤ) ∣ f - (X - C (r.val : ℤ)) ^ 2 * G ∧ ¬ (p : ℤ) ∣ G.eval (r.val : ℤ) ∧
        ¬ (p : ℤ) ∣ G.discr := by
  set φ := Int.castRingHom (ZMod p)
  obtain ⟨G, hGφ, -, hG⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts _).mpr (map_surjective φ ZMod.intCast_surjective g)) hg
  have hrφ : φ (r.val : ℤ) = r := by simp [φ]
  refine ⟨G, hG, hGφ, ?_, ?_, ?_⟩
  · obtain ⟨D, hD⟩ := exists_C_mul_eq_sub_of_map_zmod_eq (G := f)
      (G' := (X - C (r.val : ℤ)) ^ 2 * G) <| by
      rw [hfg, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, hrφ, hGφ]
    exact ⟨D, hD.symm⟩
  · rwa [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast φ, ← eval_map_apply, hGφ, hrφ]
  · rw [← hG.separable_map_zmod_iff_not_dvd_discr, hGφ, PerfectField.separable_iff_squarefree]
    exact hgs

/-- **Valuation one along the single-double-root stratum, without a degree hypothesis.** Let `p`
be an odd prime and `f`, `g` monic integral polynomials with `f ≡ (X - r) ^ 2 g (mod p)`, where
`p` divides neither `g(r)` nor `disc g`. Then the discriminant of `f` has `p`-adic valuation
exactly one if and only if `p ^ 2` does not divide `f(r)`. -/
theorem dvd_discr_and_not_sq_dvd_discr_iff_of_dvd_sub_X_sub_C_sq_mul {f g : ℤ[X]} {r : ℤ}
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hf : f.Monic) (hg : g.Monic)
    (hfg : C (p : ℤ) ∣ f - (X - C r) ^ 2 * g) (hgr : ¬ (p : ℤ) ∣ g.eval r)
    (hdg : ¬ (p : ℤ) ∣ g.discr) :
    ((p : ℤ) ∣ f.discr ∧ ¬ (p : ℤ) ^ 2 ∣ f.discr) ↔ ¬ (p : ℤ) ^ 2 ∣ f.eval r := by
  set φ := Int.castRingHom (ZMod p)
  -- Reducing modulo `p`, the degrees of the monic `f` and `(X - r) ^ 2 g` agree.
  have hdeg : f.natDegree = g.natDegree + 2 := by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨D, hD⟩ := hfg
    have hmap : f.map φ = ((X - C r) ^ 2 * g).map φ := by
      rw [← sub_eq_zero, ← Polynomial.map_sub, hD]
      simp [φ]
    rw [← hf.natDegree_map φ, hmap, (((monic_X_sub_C r).pow 2).mul hg).natDegree_map,
      ((monic_X_sub_C r).pow 2).natDegree_mul hg, (monic_X_sub_C r).natDegree_pow,
      natDegree_X_sub_C]
    ring
  have hsq := sq_dvd_discr_iff_of_dvd_sub_X_sub_C_sq_mul hp hp2 hf hg hdeg hfg hgr hdg
  refine ⟨fun h ↦ hsq.not.mp h.2, fun h ↦ ⟨?_, hsq.not.mpr h⟩⟩
  -- `p` divides `f(r)`, hence `-4 f(r) g(r) ^ 3 disc g`, which is `disc f` modulo `p ^ 2`.
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hpr : (p : ℤ) ∣ f.eval r := by simpa using eval_dvd (x := r) hfg
  have hmod := hf.discr_modEq_of_dvd_sub_X_sub_C_sq_mul hg hdeg hfg
    (hpZ.coprime_iff_not_dvd.mpr hgr).symm
  have h₁ := (dvd_pow_self (p : ℤ) two_ne_zero).trans hmod.dvd
  have h₂ : (p : ℤ) ∣ -4 * f.eval r * g.eval r ^ 3 * g.discr :=
    ((hpr.mul_left _).mul_right _).mul_right _
  simpa using dvd_sub h₂ h₁

/-- **Discriminants of valuation exactly one.** Let `p` be an odd prime and `f` a monic integral
polynomial. The discriminant of `f` has `p`-adic valuation exactly one if and only if
`f ≡ (X - r) ^ 2 g (mod p)` for a monic integral `g` and an integer `r` such that `p` divides
neither `g(r)` nor `disc g`, while `p ^ 2` does not divide `f(r)`. -/
theorem Monic.dvd_discr_and_not_sq_dvd_discr_iff {f : ℤ[X]} (hf : f.Monic) {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) :
    ((p : ℤ) ∣ f.discr ∧ ¬ (p : ℤ) ^ 2 ∣ f.discr) ↔
      ∃ (r : ℤ) (g : ℤ[X]), g.Monic ∧ C (p : ℤ) ∣ f - (X - C r) ^ 2 * g ∧
        ¬ (p : ℤ) ∣ g.eval r ∧ ¬ (p : ℤ) ∣ g.discr ∧ ¬ (p : ℤ) ^ 2 ∣ f.eval r := by
  have := Fact.mk hp
  refine ⟨fun h ↦ ?_, fun ⟨r, g, hg, hfg, hgr, hgd, hfr⟩ ↦
    (dvd_discr_and_not_sq_dvd_discr_iff_of_dvd_sub_X_sub_C_sq_mul hp hp2 hf hg hfg hgr hgd).mpr hfr⟩
  obtain ⟨r, g', hg', hgsq, hgr, hfg⟩ :=
    hf.exists_map_eq_X_sub_C_sq_mul_of_dvd_discr_of_not_sq_dvd_discr h.1 h.2
  obtain ⟨g, hg, -, hfg', hgr', hgd⟩ := exists_lift_of_map_eq_X_sub_C_sq_mul hg' hgsq hgr hfg
  exact ⟨r.val, g, hg, hfg', hgr', hgd,
    (dvd_discr_and_not_sq_dvd_discr_iff_of_dvd_sub_X_sub_C_sq_mul hp hp2 hf hg hfg' hgr' hgd).mp h⟩

end Polynomial
