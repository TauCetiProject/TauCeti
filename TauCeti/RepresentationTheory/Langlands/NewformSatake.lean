/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Satake
public import TauCeti.RepresentationTheory.Langlands.HeckeSatake
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
import TauCeti.NumberTheory.ModularForms.LFunction.PrimeDensity
import TauCeti.NumberTheory.ModularForms.LevelOne.Newform
import TauCeti.NumberTheory.ModularForms.Newforms.Eigensequence
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.PrimeDensity
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm

/-!
# A newform does not have the Satake parameters of a sum of Hecke characters

Let `f` be a newform of weight `k` and level `N`, and divide its Satake parameters at `p` by
`p ^ ((k - 1) / 2)`, so that for `p ∤ N` their product has absolute value `1`. For
no formal sum `s` of blocks `(μ, n)` of Hecke characters of `ℚ` do these numbers agree at almost all
primes with the Satake parameters `heckeSatake v s`
(`TauCeti.Langlands.not_eventually_map_unitaryEigenvalue_satakeParameters_eq_heckeSatake`). The
characters are arbitrary: they need not be unitary or of finite order.

In terms of automorphic representations, the cuspidal representation `π_f` of `GL₂` is not nearly
equivalent to

* a one-dimensional representation `μ ∘ det`, which has the parameters of the block `(μ, 1)`;
* a sum `χ₁ ⊞ χ₂`, in particular `χ ⊞ χ`, which has those of `{(χ₁, 0), (χ₂, 0)}`.

In the first case the value of `μ` at each prime may be replaced by an arbitrary number
(`TauCeti.Langlands.not_eventually_exists_map_unitaryEigenvalue_satakeParameters_eq_twistString`).

This is strong multiplicity one for isobaric sums of `GL₂` over `ℚ`, for a newform against a sum of
characters. It enters where the hypotheses of weak functoriality are shown to be necessary. A
one-dimensional representation of the units of a quaternion algebra has the parameters of a block
`(μ, 1)` at the split places, so it is not a transfer of `π_f`. The parameters of the lift of `χ`
along the scalars `z ↦ diag(z, z)` are those of `χ ⊞ χ`, so no `π_f` is such a lift.

The same argument shows that the two normalised parameters differ at infinitely many primes
(see
`TauCeti.Langlands.not_eventually_exists_map_unitaryEigenvalue_satakeParameters_eq_pair_self`),
whether or not their common values at the other primes come from a Hecke character.

## The proof

Let `λ(p)` be the sum of the two normalised parameters. As `∑_{n < M} |a(n)|² = O(M ^ k)`, a bounded
function on the primes that is at most `|λ(p)|²` has prime density at most `1`
(`CuspForm.re_le_one_of_hasPrimeDensity_of_le_norm_sq`). If the parameters were those of a sum of
Hecke characters, `|λ(p)|²` would have density at least `2`:

* for the block `(μ, 1)`, `|λ(p)| = p ^ (1/2) + p ^ (-1/2)`;
* for `χ₁` and `χ₂` with `|χ₁| = |χ₂|⁻¹` not constant, `|λ(p)| → ∞`;
* for unitary `χ₁` and `χ₂`, `|λ(p)|² = 2 + 2 Re (χ₁ χ₂⁻¹)(p)`, of density `4` if `χ₁ = χ₂` and `2`
  otherwise (`TauCeti.GlobalNumberFields.HeckeCharacter.hasPrimeDensity_zero_primeIdeleClass`).

## References

* H. Jacquet and J. A. Shalika, *On Euler products and the classification of automorphic
  representations II*, Amer. J. Math. 103 (1981), Theorem 4.4, for the general statement.
* J. Arthur, *The principle of functoriality*, Bull. Amer. Math. Soc. 40 (2003), §4.
-/

public section

open Filter HeckeRing.GL2 IsDedekindDomain NumberField UpperHalfPlane
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

namespace TauCeti.Langlands

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- If the normalised Satake parameters at `p ∤ N` are `A` and `B`, then `A + B` is the normalised
eigenvalue and `|A| |B| = 1`. -/
private theorem add_eq_and_norm_mul_norm_eq_one (f : Newform N k) {p : ℕ} (hp : p ≠ 0)
    (hpN : p.Coprime N) {A B : ℂ}
    (h : (f.satakeParameters p).map (unitaryEigenvalue k p) = {A, B}) :
    A + B = unitaryEigenvalue k p ((qExpansion 1 f.toCuspForm).coeff p) ∧ ‖A‖ * ‖B‖ = 1 := by
  constructor
  · rw [← f.sum_map_unitaryEigenvalue_satakeParameters, h]
    simp
  · rw [← f.norm_prod_map_unitaryEigenvalue_satakeParameters_eq_one hp hpN, h]
    simp

/-- The mean square of the normalised eigenvalues of a newform at the primes is at most one. -/
private theorem re_le_one_of_le_norm_sq (f : Newform N k) {a A B : HeightOneSpectrum (𝓞 ℚ) → ℂ}
    {l : ℂ} (ha : HasPrimeDensity a l) {C : ℝ} (haC : ∀ᶠ v in cofinite, (a v).re ≤ C)
    (h : ∀ᶠ v in cofinite, (f.satakeParameters (Ideal.absNorm v.asIdeal)).map
      (unitaryEigenvalue k (Ideal.absNorm v.asIdeal)) = {A v, B v})
    (haf : ∀ᶠ v in cofinite, ‖A v‖ * ‖B v‖ = 1 → (a v).re ≤ ‖A v + B v‖ ^ 2) :
    l.re ≤ 1 := by
  refine CuspForm.re_le_one_of_hasPrimeDensity_of_le_norm_sq f.toCuspForm
    (one_mem_strictPeriods_Gamma1_map N) f.isHeckeEigensequence_qExpansion_coeff ha haC ?_
  filter_upwards [h, haf,
    Rat.HeightOneSpectrum.eventually_coprime_absNorm_asIdeal (NeZero.ne N)] with v hv hav hvN
  obtain ⟨hadd, hmul⟩ := add_eq_and_norm_mul_norm_eq_one f
    (Rat.HeightOneSpectrum.prime_absNorm_asIdeal v).ne_zero hvN hv
  exact hadd ▸ hav hmul

/-- **The normalised Satake parameters of a newform are not a pair `c √p`, `c / √p`** at almost all
primes `p`, for any choice of the numbers `c = c(p)`. For `c ≠ 0` such pairs are the Satake
parameters of the unramified one-dimensional representations of `GL₂(ℚ_p)`. -/
theorem not_eventually_exists_map_unitaryEigenvalue_satakeParameters_eq_twistString
    (f : Newform N k) :
    ¬ ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in cofinite, ∃ c : ℂ,
      (f.satakeParameters (Ideal.absNorm v.asIdeal)).map
        (unitaryEigenvalue k (Ideal.absNorm v.asIdeal)) =
      (twistString 1).map fun j ↦ c * (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ) ^ j := by
  intro h
  obtain ⟨c, h⟩ := h.choice
  have key := re_le_one_of_le_norm_sq f (hasPrimeDensity_const (K := ℚ) 2) (C := 2)
    (A := fun v ↦ c v * (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ))
    (B := fun v ↦ c v * (Real.sqrt (Ideal.absNorm v.asIdeal) : ℂ)⁻¹)
    (.of_forall fun _ ↦ by simp)
    (h.mono fun v hv ↦ hv.trans <| by
      rw [Multiset.pair_comm]
      simp [twistString_def, Multiset.range_succ])
    (.of_forall fun v hAB ↦ ?_)
  · norm_num at key
  set r := Real.sqrt (Ideal.absNorm v.asIdeal)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith [two_le_absNorm_asIdeal_real v])
  have hc : ‖c v‖ ^ 2 = 1 := by
    rw [norm_mul, norm_mul, norm_inv, mul_mul_mul_comm,
      mul_inv_cancel₀ (by simpa using hr.ne'), mul_one] at hAB
    rwa [sq]
  have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
  rw [← mul_add, norm_mul, mul_pow, hc, one_mul, ← Complex.ofReal_inv, ← Complex.ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.re_ofNat]
  nlinarith [sq_nonneg (r - r⁻¹)]

/-- If `χ₁` is not unitary, then `|χ₁(p) + χ₂(p)|² ≥ 2` at almost all of the primes `p` at which
`|χ₁(p)| |χ₂(p)| = 1`. -/
private theorem eventually_two_le_norm_add_sq {χ₁ χ₂ : HeckeCharacter ℚ} (h₁ : χ₁.shift ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in cofinite,
      ‖(χ₁ (primeIdeleClass ℚ v) : ℂ)‖ * ‖(χ₂ (primeIdeleClass ℚ v) : ℂ)‖ = 1 →
        2 ≤ ‖(χ₁ (primeIdeleClass ℚ v) : ℂ) + χ₂ (primeIdeleClass ℚ v)‖ ^ 2 := by
  -- `N(v) ^ |σ| ≥ 2` for almost all `v`, where `σ` is the shift of `χ₁`
  filter_upwards [(primesLE ℚ (2 ^ |χ₁.shift|⁻¹)).eventually_cofinite_notMem] with v hv hmul
  have hσ : 0 < |χ₁.shift| := abs_pos.mpr h₁
  have hN : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ |χ₁.shift| := by
    rw [mem_normLE, not_le] at hv
    exact ((Real.rpow_inv_lt_iff_of_pos zero_le_two (Nat.cast_nonneg _) hσ).mp hv).le
  set x := ‖(χ₁ (primeIdeleClass ℚ v) : ℂ)‖
  set y := ‖(χ₂ (primeIdeleClass ℚ v) : ℂ)‖
  have hx : x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-χ₁.shift) := χ₁.norm_apply_primeIdeleClass v
  have hxy : 2 ≤ x ∨ 2 ≤ y := by
    rcases abs_cases χ₁.shift with ⟨h, -⟩ | ⟨h, -⟩
    · right
      rwa [eq_inv_of_mul_eq_one_right hmul, hx, ← Real.rpow_neg (Nat.cast_nonneg _), neg_neg, ← h]
    · left
      rwa [hx, ← h]
  have hdiff : (x - y) ^ 2 ≤ ‖(χ₁ (primeIdeleClass ℚ v) : ℂ) + χ₂ (primeIdeleClass ℚ v)‖ ^ 2 := by
    have hle := abs_norm_sub_norm_le (χ₁ (primeIdeleClass ℚ v) : ℂ) (-χ₂ (primeIdeleClass ℚ v))
    rw [norm_neg, sub_neg_eq_add] at hle
    exact sq_le_sq.mpr (hle.trans (le_abs_self _))
  refine le_trans ?_ hdiff
  rcases hxy with h | h <;> nlinarith [sq_nonneg x, sq_nonneg y]

/-- The parameters of a newform are not those of a sum of two Hecke characters. -/
private theorem not_eventually_eq_heckeSatake_pair (f : Newform N k) (χ₁ χ₂ : HeckeCharacter ℚ) :
    ¬ ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in cofinite,
      (f.satakeParameters (Ideal.absNorm v.asIdeal)).map
        (unitaryEigenvalue k (Ideal.absNorm v.asIdeal)) =
      heckeSatake v {(χ₁, 0), (χ₂, 0)} := by
  intro h
  replace h := h.mono fun v hv ↦ hv.trans (show heckeSatake v {(χ₁, 0), (χ₂, 0)} =
      {(χ₁ (primeIdeleClass ℚ v) : ℂ), (χ₂ (primeIdeleClass ℚ v) : ℂ)} by
    rw [Multiset.insert_eq_cons, ← Multiset.singleton_add, heckeSatake_add, heckeSatake_degree_one,
      heckeSatake_degree_one, Multiset.singleton_add, Multiset.insert_eq_cons])
  by_cases h₁ : χ₁.shift = 0
  · by_cases h₂ : χ₂.shift = 0
    · -- `|χ₁ + χ₂|² = 2 + 2 Re ψ` for `ψ = χ₁ χ₂⁻¹`
      set ψ := χ₁ * χ₂⁻¹
      have hψ₀ : ψ.shift = 0 := by simp [ψ, h₁, h₂]
      obtain ⟨m, hm₀, hm⟩ : ∃ m : ℝ, 0 ≤ m ∧
          HasPrimeDensity (fun v ↦ (ψ (primeIdeleClass ℚ v) : ℂ)) m := by
        by_cases hψ : ψ = 1
        · exact ⟨1, zero_le_one, by simpa [hψ] using hasPrimeDensity_const (K := ℚ) 1⟩
        · exact ⟨0, le_rfl, mod_cast HeckeCharacter.hasPrimeDensity_zero_primeIdeleClass hψ₀.ge hψ⟩
      have key := re_le_one_of_le_norm_sq f
        ((hasPrimeDensity_const (K := ℚ) 2).add (hm.const_mul 2)) (C := 4)
        (.of_forall fun v ↦ ?_) h (.of_forall fun v _ ↦ le_of_eq ?_)
      · have : (2 : ℝ) + 2 * m ≤ 1 := by simpa using key
        linarith
      · have hre := (Complex.re_le_norm _).trans_eq
          (ψ.shift_eq_zero_iff.mp hψ₀ (primeIdeleClass ℚ v))
        simp only [Pi.add_apply, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
        linarith
      · have hn₁ := χ₁.shift_eq_zero_iff.mp h₁ (primeIdeleClass ℚ v)
        have hn₂ := χ₂.shift_eq_zero_iff.mp h₂ (primeIdeleClass ℚ v)
        have hψv : (ψ (primeIdeleClass ℚ v) : ℂ) =
            χ₁ (primeIdeleClass ℚ v) * (starRingEnd ℂ) (χ₂ (primeIdeleClass ℚ v) : ℂ) := by
          rw [← Complex.inv_eq_conj hn₂, mul_apply, inv_apply,
            Units.val_mul, Units.val_inv_eq_inv_val]
        rw [Complex.sq_norm, Complex.normSq_add, ← Complex.sq_norm, ← Complex.sq_norm, hn₁, hn₂,
          ← hψv]
        simp only [Pi.add_apply, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
        ring
    · have key := re_le_one_of_le_norm_sq f (hasPrimeDensity_const (K := ℚ) 2) (C := 2)
        (.of_forall fun _ ↦ by simp) (h.mono fun v hv ↦ hv.trans (Multiset.pair_comm _ _))
        (by simpa using eventually_two_le_norm_add_sq h₂)
      norm_num at key
  · have key := re_le_one_of_le_norm_sq f (hasPrimeDensity_const (K := ℚ) 2) (C := 2)
      (.of_forall fun _ ↦ by simp) h (by simpa using eventually_two_le_norm_add_sq h₁)
    norm_num at key

/-- **A newform does not have the Satake parameters of a sum of Hecke characters.** For a newform
`f` of weight `k` and any formal sum `s` of blocks of Hecke characters of `ℚ`, the numbers
`α / p ^ ((k - 1) / 2)`, for the Satake parameters `α` of `f` at `p`, do not agree with the
parameters `heckeSatake v s` at almost all primes. The blocks `s = {(μ, 1)}` are the
one-dimensional representations `μ ∘ det` of `GL₂`, and `s = {(χ₁, 0), (χ₂, 0)}` is `χ₁ ⊞ χ₂`. -/
theorem not_eventually_map_unitaryEigenvalue_satakeParameters_eq_heckeSatake (f : Newform N k)
    (s : Multiset (HeckeCharacter ℚ × ℕ)) :
    ¬ ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in cofinite,
      (f.satakeParameters (Ideal.absNorm v.asIdeal)).map
        (unitaryEigenvalue k (Ideal.absNorm v.asIdeal)) =
      heckeSatake v s := by
  intro h
  obtain ⟨v, hv⟩ := h.exists
  have hcard := congrArg Multiset.card hv
  rw [Multiset.card_map, f.card_satakeParameters, card_heckeSatake] at hcard
  rcases card_isobaricTwists_eq_two_iff.mp hcard.symm with ⟨μ, rfl⟩ | ⟨χ₁, χ₂, rfl⟩
  · exact not_eventually_exists_map_unitaryEigenvalue_satakeParameters_eq_twistString f
      (h.mono fun v hv ↦ ⟨_, hv.trans (heckeSatake_singleton v _)⟩)
  · exact not_eventually_eq_heckeSatake_pair f χ₁ χ₂ h

/-- **The normalised Satake parameters of a newform are not almost always equal.** For a newform `f`
of weight `k`, the two numbers `α / p ^ ((k - 1) / 2)`, for the Satake parameters `α` of `f` at `p`,
are different at infinitely many primes `p`. -/
theorem not_eventually_exists_map_unitaryEigenvalue_satakeParameters_eq_pair_self
    (f : Newform N k) :
    ¬ ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in cofinite, ∃ c : ℂ,
      (f.satakeParameters (Ideal.absNorm v.asIdeal)).map
        (unitaryEigenvalue k (Ideal.absNorm v.asIdeal)) = {c, c} := by
  intro h
  obtain ⟨c, hc⟩ := h.choice
  have key := re_le_one_of_le_norm_sq f (hasPrimeDensity_const (K := ℚ) 4) (C := 4)
    (.of_forall fun _ ↦ by simp) hc (.of_forall fun v hv ↦ ?_)
  · norm_num at key
  · rw [← two_mul, norm_mul, mul_pow, sq ‖c v‖, hv]
    norm_num

/-! ### Check -/

/-- The parameters of `Δ` are not those of a one-dimensional representation. -/
example (μ : HeckeCharacter ℚ) :
    ¬ ∀ᶠ v : HeightOneSpectrum (𝓞 ℚ) in cofinite,
      (discriminantNewform.satakeParameters (Ideal.absNorm v.asIdeal)).map
        (unitaryEigenvalue 12 (Ideal.absNorm v.asIdeal)) =
      heckeSatake v {(μ, 1)} :=
  not_eventually_map_unitaryEigenvalue_satakeParameters_eq_heckeSatake discriminantNewform _

end TauCeti.Langlands
