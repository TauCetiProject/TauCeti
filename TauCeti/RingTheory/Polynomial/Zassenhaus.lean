/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.RingTheory.Polynomial.Content
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Analysis.Polynomial.SupNorm.Factor
import Mathlib.RingTheory.Int.Basic
import TauCeti.Algebra.Polynomial.FieldDivision
import TauCeti.Algebra.Polynomial.Map.ZMod
import TauCeti.Algebra.Polynomial.Monic
import TauCeti.RingTheory.Polynomial.HenselLift
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Balanced residues and Zassenhaus recombination

The Zassenhaus method factors a primitive `f ∈ ℤ[X]` by factoring it modulo a prime `p`, lifting
the factors to a modulus `p^l` and testing the products of subsets of the lifted factors. This
file proves that the test finds every divisor of `f`: if `p ∤ lc(f) disc(f)`,
`f ≡ lc(f) ∏ᵢ uᵢ mod p^l` with the `uᵢ` monic and irreducible modulo `p`, and
`2 |lc(f)| 2^(deg f) ‖f‖₂ < p^l`, then every divisor `g` of `f` is, up to sign, the primitive
part of the balanced residue modulo `p^l` of `lc(f) ∏_{i ∈ S} uᵢ` for a set `S` of indices.

The balanced residue `Polynomial.balancedMod M f` replaces every coefficient of `f` by its
representative in `[-M/2, M/2)` (`Int.bmod`); it recovers every polynomial with coefficients
below `M/2` in absolute value from its class modulo `M`. For `f = g q`, uniqueness of Hensel
lifting gives `lc(f) ∏_{i ∈ S} uᵢ ≡ lc(q) g mod p^l` for the set `S` of the factors of `g`
modulo `p`, and the Gelfond bound for the factors of an integer polynomial bounds the coefficients
of `lc(q) g` by `|lc(f)| 2^(deg f) ‖f‖₂`.

## Main definitions

* `Polynomial.balancedMod M f`: the balanced residue of `f ∈ ℤ[X]` modulo `M`.

## Main statements

* `Polynomial.coeff_balancedMod`: its coefficients are `Int.bmod (f.coeff i) M`.
* `Polynomial.C_dvd_balancedMod_sub`: it is congruent to `f` modulo `M`.
* `Polynomial.balancedMod_eq_of_dvd_sub`: if `a ≡ b mod M` and `2 |bᵢ| < M` for all `i`, then
  `balancedMod M a = b`.
* `Polynomial.abs_leadingCoeff_mul_coeff_le`: for `f = g q ≠ 0` in `ℤ[X]`, the coefficients of
  `lc(q) g` are at most `|lc(f)| 2^(deg f) ‖f‖₂` in absolute value.
* `Polynomial.exists_finset_map_eq_C_mul_prod`: modulo `p`, a divisor `g` of `f` is `lc(g)`
  times the product of a subset of the factors.
* `Polynomial.exists_finset_C_pow_dvd`: `lc(f) ∏_{i ∈ S} uᵢ ≡ lc(q) g mod p^l` for that subset.
* `Polynomial.exists_finset_associated_primPart_balancedMod`: Zassenhaus recombination.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, third edition, Cambridge
  University Press, 2013, Algorithm 15.19, p. 453, and Theorem 15.20, p. 454.
* J. Klüners, *The van Hoeij algorithm for factoring polynomials*, §2, pp. 2–3.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>),
  `POLY/FactorizationAlgorithms/Zassenhaus.lean` and
  `POLY/FactorizationAlgorithms/Recombination.lean`: the definition of `balancedMod`, the
  statements and the proofs of the recombination steps are adapted from there; the coefficient
  bound is here derived from the Gelfond bound
  `Polynomial.supNorm_le_two_pow_mul_supNorm_of_dvd`.
-/

public section

open Finset

namespace Polynomial

/-! ### Balanced residues -/

/-- The balanced residue of an integer polynomial modulo `M`: every coefficient is replaced by its
representative `Int.bmod` in `[-M/2, M/2)`. For `M = 0` it is `f`, and for `M = 1` it is `0`. -/
noncomputable def balancedMod (M : ℕ) (f : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ f.support, C (Int.bmod (f.coeff i) M) * X ^ i

/-- The defining sum of `balancedMod`. -/
theorem balancedMod_def (M : ℕ) (f : ℤ[X]) :
    balancedMod M f = ∑ i ∈ f.support, C (Int.bmod (f.coeff i) M) * X ^ i := by
  rw [balancedMod]

/-- The coefficients of the balanced residue are the balanced residues of the coefficients. -/
@[simp]
theorem coeff_balancedMod (M : ℕ) (f : ℤ[X]) (i : ℕ) :
    (balancedMod M f).coeff i = Int.bmod (f.coeff i) M := by
  rw [balancedMod_def, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, Int.zero_bmod]

/-- The balanced residue modulo `0` is the polynomial itself. -/
@[simp]
theorem balancedMod_zero (f : ℤ[X]) : balancedMod 0 f = f := by
  ext i
  rw [coeff_balancedMod, Int.bmod_zero]

/-- The balanced residue modulo `1` is `0`. -/
@[simp]
theorem balancedMod_one (f : ℤ[X]) : balancedMod 1 f = 0 := by
  ext i
  rw [coeff_balancedMod, Int.bmod_one, coeff_zero]

/-- The balanced residue is congruent to the polynomial modulo `M`. -/
theorem C_dvd_balancedMod_sub (M : ℕ) (f : ℤ[X]) : C (M : ℤ) ∣ balancedMod M f - f := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  rw [coeff_sub, coeff_balancedMod, Int.bmod_eq_self_sub_mul_bdiv, sub_sub_cancel_left]
  exact (dvd_mul_right _ _).neg_right

/-- A polynomial with coefficients below `M/2` in absolute value is the balanced residue modulo
`M` of every polynomial congruent to it modulo `M`. -/
theorem balancedMod_eq_of_dvd_sub {M : ℕ} {a b : ℤ[X]} (hab : C (M : ℤ) ∣ a - b)
    (hb : ∀ i, 2 * |b.coeff i| < M) : balancedMod M a = b := by
  obtain ⟨c, hc⟩ := hab
  ext i
  have hi : a.coeff i = b.coeff i + M * c.coeff i := by
    rw [← coeff_C_mul, ← hc, coeff_sub]
    ring
  rw [coeff_balancedMod, hi, Int.add_mul_bmod_self_left]
  have := hb i
  exact Int.bmod_eq_of_le_mul_two (by linarith [neg_abs_le (b.coeff i)])
    (by linarith [le_abs_self (b.coeff i)])

/-! ### The coefficient bound -/

/-- **Coefficient bound for the factors**: if `f = g q` in `ℤ[X]`, every coefficient of
`lc(q) g` is at most `|lc(f)| 2^(deg f) ‖f‖₂` in absolute value, where `‖f‖₂` is the Euclidean
norm of the coefficient vector of `f`. For `f = 0` both sides are `0`. -/
theorem abs_leadingCoeff_mul_coeff_le {f g q : ℤ[X]} (hfgq : f = g * q) (i : ℕ) :
    |(q.leadingCoeff : ℝ) * g.coeff i| ≤
      |(f.leadingCoeff : ℝ)| * (2 ^ f.natDegree * √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2)) := by
  rcases eq_or_ne f 0 with hf0 | hf0
  · rcases mul_eq_zero.mp (hfgq ▸ hf0) with rfl | rfl <;> simp [hf0]
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (hfgq ▸ hf0)
  -- `|lc(q)| ≤ |lc(f)|`, since `lc(f) = lc(g) lc(q)` with `lc(g) ≠ 0`.
  have hlc : |(q.leadingCoeff : ℝ)| ≤ |(f.leadingCoeff : ℝ)| := by
    rw [hfgq, leadingCoeff_mul, Int.cast_mul, abs_mul]
    refine le_mul_of_one_le_left (abs_nonneg _) ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hg0)
  have hgi : |(g.coeff i : ℝ)| ≤ 2 ^ f.natDegree * √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2) := by
    rw [← Int.norm_eq_abs]
    refine (g.le_supNorm i).trans ((supNorm_le_two_pow_mul_supNorm_of_dvd ⟨q, hfgq⟩ hf0).trans ?_)
    gcongr
    exact Real.le_sqrt_of_sq_le (sq_supNorm_le_sum_sq_norm_coeff f)
  rw [abs_mul]
  exact mul_le_mul hlc hgi (abs_nonneg _) (abs_nonneg _)

/-! ### Lifted factors -/

/-- **Factors modulo `p`**: let `p` be prime with `p ∤ lc(f)`, and
`f ≡ lc(f) ∏ᵢ uᵢ mod p` with monic `uᵢ` that are irreducible modulo `p`. Then every divisor `g`
of `f` satisfies `g ≡ lc(g) ∏_{i ∈ S} uᵢ mod p` for a set `S` of indices. -/
theorem exists_finset_map_eq_C_mul_prod {p : ℕ} [Fact p.Prime] {f g : ℤ[X]} (hgf : g ∣ f)
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff)
    {ι : Type*} [Fintype ι] {u : ι → ℤ[X]} (hmon : ∀ i, (u i).Monic)
    (hirr : ∀ i, Irreducible ((u i).map (Int.castRingHom (ZMod p))))
    (hfac : C (p : ℤ) ∣ f - C f.leadingCoeff * ∏ i, u i) :
    ∃ S : Finset ι, g.map (Int.castRingHom (ZMod p)) =
      C (Int.castRingHom (ZMod p) g.leadingCoeff) *
        ∏ i ∈ S, (u i).map (Int.castRingHom (ZMod p)) := by
  set π := Int.castRingHom (ZMod p)
  have hπ {a : ℤ} : π a = 0 ↔ (p : ℤ) ∣ a := ZMod.intCast_zmod_eq_zero_iff_dvd a p
  have hF : f.map π = C (π f.leadingCoeff) * ∏ i, (u i).map π := by
    rw [← sub_eq_zero, ← Polynomial.map_prod, ← map_C, ← Polynomial.map_mul, ← Polynomial.map_sub,
      map_intCastRingHom_zmod_eq_zero_iff, ← C_eq_natCast]
    exact hfac
  obtain ⟨S, -, hS⟩ := exists_subset_eq_C_mul_prod_of_dvd (T := Finset.univ)
    (fun h ↦ hlc (hπ.mp h)) (fun i _ ↦ (hmon i).map π) (fun i _ ↦ hirr i)
    (hF ▸ Polynomial.map_dvd π hgf)
  refine ⟨S, ?_⟩
  rwa [leadingCoeff_map_of_leadingCoeff_ne_zero] at hS
  obtain ⟨q, rfl⟩ := hgf
  exact fun h ↦ hlc (by rw [leadingCoeff_mul]; exact dvd_mul_of_dvd_left (hπ.mp h) _)

/-- **Lifted factors**: let `p` be prime, `f` squarefree modulo `p`, and
`f ≡ lc(f) ∏ᵢ uᵢ mod p^l` with monic `uᵢ` that are irreducible modulo `p`. If `f = g q` in
`ℤ[X]`, then `lc(f) ∏_{i ∈ S} uᵢ ≡ lc(q) g mod p^l` for a set `S` of indices: the factorization of
`f` modulo `p` determined by `g` lifts uniquely. -/
theorem exists_finset_C_pow_dvd {p : ℕ} (hp : p.Prime) {f g q : ℤ[X]} (hfgq : f = g * q)
    (hsq : Squarefree (f.map (Int.castRingHom (ZMod p)))) {l : ℕ} {ι : Type*} [Fintype ι]
    {u : ι → ℤ[X]} (hmon : ∀ i, (u i).Monic)
    (hirr : ∀ i, Irreducible ((u i).map (Int.castRingHom (ZMod p))))
    (hfac : C ((p : ℤ) ^ l) ∣ f - C f.leadingCoeff * ∏ i, u i) :
    ∃ S : Finset ι, C ((p : ℤ) ^ l) ∣ C f.leadingCoeff * ∏ i ∈ S, u i - C q.leadingCoeff * g := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · exact ⟨∅, by rw [pow_zero, C_1]; exact one_dvd _⟩
  set π := Int.castRingHom (ZMod p)
  have hCπ {h : ℤ[X]} : C (p : ℤ) ∣ h ↔ h.map π = 0 := by
    rw [map_intCastRingHom_zmod_eq_zero_iff, C_eq_natCast]
  have hpl : C (p : ℤ) ∣ C ((p : ℤ) ^ l) := _root_.map_dvd C (dvd_pow_self _ hl.ne')
  -- `p ∤ lc(f)`: otherwise `f ≡ 0 mod p`, which is not squarefree.
  have hlc : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h ↦ not_squarefree_zero <| by
    have h0 := hCπ.mp (hpl.trans hfac)
    rw [Polynomial.map_sub, Polynomial.map_mul, map_C, show π f.leadingCoeff = 0 from
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h, C_0, zero_mul, sub_zero] at h0
    exact h0 ▸ hsq
  obtain ⟨S, hS⟩ := exists_finset_map_eq_C_mul_prod (hfgq ▸ dvd_mul_right g q) hlc hmon hirr
    (hpl.trans hfac)
  have hlcf : f.leadingCoeff = g.leadingCoeff * q.leadingCoeff := by rw [hfgq, leadingCoeff_mul]
  set c := g.leadingCoeff
  -- `lc(g)` is a unit modulo `p^l`, so a monic `gs` is congruent to `a g` with `a c ≡ 1`.
  obtain ⟨a, b, hab⟩ : IsCoprime c ((p : ℤ) ^ l) :=
    ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr
      fun h ↦ hlc (hlcf ▸ dvd_mul_of_dvd_left h _)).pow_left.symm
  have habC : C a * C c + C b * C ((p : ℤ) ^ l) = 1 := by
    rw [← C_mul, ← C_mul, ← C_add, hab, C_1]
  obtain ⟨gs, hgsm, e, he⟩ :=
    exists_monic_C_dvd_sub_C_mul (g := g) (m := (p : ℤ) ^ l) (by rw [mul_comm _ b]; exact hab)
  have hsplit : C f.leadingCoeff * ∏ i, u i =
      C f.leadingCoeff * (∏ i ∈ Sᶜ, u i) * ∏ i ∈ S, u i := by
    rw [mul_assoc, Finset.prod_compl_mul_prod]
  -- Modulo `p` the complementary products are coprime, and `gs ≡ a g ≡ ∏_{i ∈ S} uᵢ`.
  have hF : f.map π = (C f.leadingCoeff * ∏ i ∈ Sᶜ, u i).map π * (∏ i ∈ S, u i).map π := by
    have h := hCπ.mp (hpl.trans hfac)
    rw [hsplit, Polynomial.map_sub, sub_eq_zero] at h
    rw [h, Polynomial.map_mul]
  have hcopT := (squarefree_mul_iff.mp (hF ▸ hsq)).1.isCoprime
  have h₂f : C ((p : ℤ) ^ l) ∣ f - C c * q * gs :=
    ⟨C b * g * q - C c * q * e, by rw [hfgq]; linear_combination (-(C c * q)) * he - g * q * habC⟩
  have h₂h : C (p : ℤ) ∣ gs - ∏ i ∈ S, u i := by
    have h1 := hCπ.mp (hpl.trans ⟨e, he⟩)
    have hac := congrArg (fun r ↦ (C (π r) : (ZMod p)[X])) hab
    simp only [Polynomial.map_sub, Polynomial.map_mul, map_C, map_add, map_mul,
      map_pow, map_natCast, ZMod.natCast_self, zero_pow hl.ne', mul_zero, add_zero, map_one]
      at h1 hac
    rw [hCπ, Polynomial.map_sub, Polynomial.map_prod]
    linear_combination h1 + C (π a) * hS + (∏ i ∈ S, (u i).map π) * hac
  obtain ⟨w, hw⟩ := (hensel_lift_int_unique hcopT (by rwa [← hsplit]) (by simp) (by simp)
    (monic_prod_of_monic _ _ fun i _ ↦ hmon i) h₂f h₂h hgsm).2
  refine ⟨S, C c * C q.leadingCoeff * (w + e) - C b * C q.leadingCoeff * g, ?_⟩
  rw [hlcf, C_mul]
  linear_combination (C c * C q.leadingCoeff) * (hw + he) + (C q.leadingCoeff * g) * habC

/-! ### Zassenhaus recombination -/

/-- **Zassenhaus recombination**: let `f ∈ ℤ[X]` be primitive, `p` a prime with
`p ∤ lc(f) disc(f)`, and `l` with `2 |lc(f)| 2^(deg f) ‖f‖₂ < p^l`. Let
`f ≡ lc(f) ∏ᵢ uᵢ mod p^l` with monic `uᵢ` that are irreducible modulo `p`. Then every divisor `g`
of `f` in `ℤ[X]` is associated to the primitive part of the balanced residue modulo `p^l` of
`lc(f) ∏_{i ∈ S} uᵢ` for some set `S` of indices. -/
theorem exists_finset_associated_primPart_balancedMod {f : ℤ[X]} (hprim : f.IsPrimitive)
    {p : ℕ} (hp : p.Prime) (hpf : ¬ (p : ℤ) ∣ f.leadingCoeff * f.discr) {l : ℕ}
    (hl : 2 * |(f.leadingCoeff : ℝ)| * (2 ^ f.natDegree * √(∑ i ∈ f.support, ‖f.coeff i‖ ^ 2)) <
      (p : ℝ) ^ l)
    {ι : Type*} [Fintype ι] {u : ι → ℤ[X]} (hmon : ∀ i, (u i).Monic)
    (hirr : ∀ i, Irreducible ((u i).map (Int.castRingHom (ZMod p))))
    (hfac : C ((p : ℤ) ^ l) ∣ f - C f.leadingCoeff * ∏ i, u i)
    {g : ℤ[X]} (hgf : g ∣ f) :
    ∃ S : Finset ι,
      Associated (balancedMod (p ^ l) (C f.leadingCoeff * ∏ i ∈ S, u i)).primPart g := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hfgq⟩ := hgf
  have hf0 : f ≠ 0 := hprim.ne_zero
  have hg0 : g ≠ 0 := left_ne_zero_of_mul (hfgq ▸ hf0)
  have hq0 : q ≠ 0 := right_ne_zero_of_mul (hfgq ▸ hf0)
  have hlc : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h ↦ hpf (dvd_mul_of_dvd_left h _)
  have hsq : Squarefree (f.map (Int.castRingHom (ZMod p))) :=
    ((separable_map_zmod_iff_not_dvd_discr f p hlc).mpr
      fun h ↦ hpf (dvd_mul_of_dvd_right h _)).squarefree
  obtain ⟨S, hS⟩ := exists_finset_C_pow_dvd hp hfgq hsq hmon hirr hfac
  refine ⟨S, ?_⟩
  rw [balancedMod_eq_of_dvd_sub (by rwa [Nat.cast_pow]) fun i ↦ ?_]
  · refine (associated_primPart_mul
      (mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hq0)) hg0)).trans ?_
    rw [(isPrimitive_of_dvd hprim ⟨q, hfgq⟩).primPart_eq]
    exact associated_unit_mul_left _ _ (isUnit_primPart_C _)
  · rw [coeff_C_mul]
    have := abs_leadingCoeff_mul_coeff_le hfgq i
    exact_mod_cast (by linarith : 2 * |(q.leadingCoeff : ℝ) * g.coeff i| < (p : ℝ) ^ l)

end Polynomial
