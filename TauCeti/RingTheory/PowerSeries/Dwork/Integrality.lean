/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Dwork's integrality criterion

Let `p` be a prime, `A` a commutative ring with an endomorphism `σ` lifting the Frobenius of
`A ⧸ p`, and `B` an `A`-algebra, such as `A[1/p]`, in which `p` is a nonzerodivisor and to which
`σ` extends. Let `g ∈ A⟦X⟧` have constant coefficient zero and be congruent to `X ^ p` modulo `p`.
For `f ∈ 1 + X B⟦X⟧` whose coefficients become integral after multiplication by a power of `p`,
**Dwork's integrality criterion** says that `f` has coefficients in `A` exactly when its linear
coefficient lies in `A` and

  `(σ f)(g) / f ^ p ∈ 1 + p A⟦X⟧`,

where `σ f` applies `σ` to the coefficients of `f`. When `p ^ 2` divides the linear coefficient of
`g`, the condition on the linear coefficient of `f` is automatic; for `g = X ^ p` this is the
classical lemma of Dieudonné and Dwork.

The substitution in the arithmetic Habiro ring is `g = (X + C ζ) ^ p - C ζ ^ p`. If `f` is the
expansion of a function `F` around a root of unity `ζ` of order prime to `p`, in the coordinate
`x = q - ζ`, and `σ ζ = ζ ^ p`, then `(σ f)(g)` is the expansion of `(σ F)(q ^ p)` around `ζ`. Its
linear coefficient `p ζ ^ (p - 1)` is not divisible by `p ^ 2`, so the linear coefficient of `f`
is not controlled by the quotient: `f = (1 + X) ^ (1 / p)` at `ζ = 1` has quotient `1`. This is why
the criterion keeps the linear coefficient as a separate hypothesis.

The proof determines the coefficients one at a time. Modulo `p`, `(σ F)(g) ≡ F ^ p` for every
series `F` over `A` (`PowerSeries.natCast_dvd_pow_sub_subst_map`). Comparing the coefficients of
`X ^ n` gives `p b - (coeff 1 g) ^ n σ(b) ∈ p A` for the `n`-th coefficient `b` of `f`, once the
earlier coefficients are known to lie in `A`. As `p ∣ coeff 1 g`, for `n ≥ 2`, and for `n = 1` if
`p ^ 2 ∣ coeff 1 g`, this says `b - p w σ(b) ∈ A` for some `w ∈ A`. Such a `b` lies in `A` as
soon as some `p ^ N b` does, by descent on `N`. Unlike the source, the argument does not use that
`A` is `p`-adically complete or that `σ` has finite order.

## Main results

* `PowerSeries.exists_natCast_dvd_sub_one_and_subst_map_eq_pow_mul`: an integral series satisfies
  the criterion.
* `PowerSeries.mem_range_map_of_subst_map_eq_pow_mul`: a series satisfying the criterion is
  integral.
* `PowerSeries.mem_range_map_of_subst_map_eq_pow_mul_of_sq_dvd`: if `p ^ 2 ∣ coeff 1 g`, the
  hypothesis on the linear coefficient of `f` is not needed.
* `PowerSeries.mem_range_map_iff_coeff_one_mem_range_and_subst_map_eq_pow_mul`: **Dwork's
  integrality criterion**.
* `PowerSeries.mem_range_map_iff_coeff_one_mem_range_and_subst_map_X_add_C_pow_sub_C_pow_eq_pow_mul`
  is the criterion for the substitution `(X + C ζ) ^ p - C ζ ^ p`.
* `PowerSeries.mem_range_map_iff_expand_map_eq_pow_mul`: the Dieudonné–Dwork lemma, for the
  substitution `X ^ p`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), Lemma 3.4.
* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, 2nd ed., Graduate Texts in
  Mathematics 58, Springer (1984), Chapter IV, §2, Lemma 3 (Dwork's lemma).
-/

public section

namespace PowerSeries

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {p : ℕ}
  {σA : A →+* A} {σB : B →+* B} {g : A⟦X⟧}

/-- Applying `σ` and substituting commute with extending the coefficients from `A` to `B`. -/
private theorem subst_map_map (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hgs : HasSubst g) (F : A⟦X⟧) :
    (map σB (map (algebraMap A B) F)).subst (map (algebraMap A B) g) =
      map (algebraMap A B) ((map σA F).subst g) := by
  rw [map_subst' _ hgs, ← RingHom.comp_apply (map σB),
    ← map_comp, hσ, map_comp, RingHom.comp_apply]

/-- The constant coefficient of the quotient in Dwork's criterion is `1`. -/
private theorem constantCoeff_map_eq_one (hg₀ : constantCoeff g = 0) {f : B⟦X⟧}
    (hf₀ : constantCoeff f = 1) {h : A⟦X⟧}
    (heq : (map σB f).subst (map (algebraMap A B) g) = f ^ p * map (algebraMap A B) h) :
    constantCoeff (map (algebraMap A B) h) = 1 := by
  have hG₀ : constantCoeff (map (algebraMap A B) g) = 0 := by simp [hg₀]
  simpa [constantCoeff_subst_of_constantCoeff_zero' hG₀, hf₀, eq_comm] using
    congrArg constantCoeff heq

/-- **Integral series satisfy Dwork's criterion.** If `f ∈ 1 + X B⟦X⟧` has coefficients in `A`,
then `(σ f)(g) = f ^ p h` for some `h ≡ 1` modulo `p`. Here `g` only needs to be a series that can
be substituted. -/
theorem exists_natCast_dvd_sub_one_and_subst_map_eq_pow_mul [Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hgs : HasSubst g)
    (hg : (p : A⟦X⟧) ∣ g - X ^ p) {f : B⟦X⟧} (hf₀ : constantCoeff f = 1)
    (hf : f ∈ Set.range (map (algebraMap A B))) :
    ∃ h : A⟦X⟧, (p : A⟦X⟧) ∣ h - 1 ∧
      (map σB f).subst (map (algebraMap A B) g) = f ^ p * map (algebraMap A B) h := by
  obtain ⟨F₀, rfl⟩ := hf
  -- Normalise the constant coefficient of the lift to `1`; this does not change its image.
  set F := F₀ + C (1 - constantCoeff F₀)
  have hFF₀ : map (algebraMap A B) F = map (algebraMap A B) F₀ := by
    rw [constantCoeff_map] at hf₀
    simp [F, hf₀]
  have hF₀ : constantCoeff F = 1 := by simp [F]
  obtain ⟨v, hv⟩ := (isUnit_iff_constantCoeff.2 (by simp [hF₀] : IsUnit (constantCoeff (F ^ p))))
  obtain ⟨r, hr⟩ := natCast_dvd_pow_sub_subst_map p hσA hgs hg F
  refine ⟨1 - p * r * ↑v⁻¹, ⟨-(r * ↑v⁻¹), by ring⟩, ?_⟩
  rw [← hFF₀, subst_map_map hσ hgs, ← map_pow, ← map_mul]
  congr 1
  have : F ^ p * ↑v⁻¹ = 1 := by rw [← hv, Units.mul_inv]
  linear_combination -hr + (p * r) * this

/-- **Descent of denominators.** If `b - p w σ(b)` lies in `A`, then so does `b`, provided some
`p ^ N b` does. -/
private theorem mem_range_of_sub_natCast_mul_mem_range
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA) (hpB : IsSMulRegular B (p : B))
    {w : A} {b : B} (hb : b - p * algebraMap A B w * σB b ∈ Set.range (algebraMap A B)) :
    ∀ N : ℕ, (p : B) ^ N * b ∈ Set.range (algebraMap A B) → b ∈ Set.range (algebraMap A B)
  | 0, hN => by simpa using hN
  | N + 1, hN => by
    obtain ⟨d, hd⟩ := hb
    obtain ⟨a, ha⟩ := hN
    refine mem_range_of_sub_natCast_mul_mem_range hσ hpB ⟨d, hd⟩ N
      ⟨p ^ N * d + w * σA a, hpB ?_⟩
    have hσa : algebraMap A B (σA a) = (p : B) ^ (N + 1) * σB b := by
      rw [← RingHom.comp_apply, ← hσ, RingHom.comp_apply, ha, map_mul, map_pow, map_natCast]
    simp only [smul_eq_mul, map_add, map_mul, map_pow, map_natCast, hσa, hd]
    ring

/-- The coefficient of `X ^ n`, for `n ≥ 1`, in `(x + X ^ n u) ^ p h` where `x` and `h` have
constant coefficient `1`: perturbing `x` by `X ^ n u` adds `p` times the constant coefficient of
`u`. -/
private theorem coeff_add_X_pow_mul_pow_mul {R : Type*} [CommRing R] {x h : R⟦X⟧}
    (hx : constantCoeff x = 1) (hh : constantCoeff h = 1) {n : ℕ} (hn : 1 ≤ n) (u : R⟦X⟧) :
    coeff n ((x + X ^ n * u) ^ p * h) = coeff n (x ^ p * h) + p * constantCoeff u := by
  obtain ⟨k, hk⟩ := Polynomial.binom_expansion (Polynomial.X ^ p) x (X ^ n * u)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.derivative_X_pow,
    Polynomial.eval_mul, Polynomial.eval_C] at hk
  have h₂ : coeff n ((p : R⟦X⟧) * x ^ (p - 1) * (X ^ n * u) * h) = p * constantCoeff u := by
    rw [show (p : R⟦X⟧) * x ^ (p - 1) * (X ^ n * u) * h =
        X ^ n * ((p : R⟦X⟧) * x ^ (p - 1) * u * h) by ring, coeff_X_pow_mul', ite_eq_left le_rfl,
      Nat.sub_self, coeff_zero_eq_constantCoeff_apply]
    simp [hx, hh]
  have h₃ : coeff n (k * (X ^ n * u) ^ 2 * h) = 0 := by
    have hX : (X ^ n : R⟦X⟧) ^ 2 = X ^ (n + 1) * X ^ (n - 1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [show k * (X ^ n * u) ^ 2 * h = X ^ (n + 1) * (X ^ (n - 1) * k * u ^ 2 * h) by
      rw [mul_pow, hX]; ring, coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [hk, add_mul, add_mul, map_add, map_add, h₂, h₃, add_zero]

/-- The coefficient of `X ^ n` in `(σ (F + X ^ n u))(g)` for `F` over `A` and `u` over `B`:
perturbing `F` by `X ^ n u` adds `(coeff 1 g) ^ n` times `σ` of the constant coefficient of `u`. -/
private theorem coeff_subst_map_add_X_pow_mul
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA) (hg₀ : constantCoeff g = 0)
    (F : A⟦X⟧) (u : B⟦X⟧) (n : ℕ) :
    coeff n ((map σB (map (algebraMap A B) F + X ^ n * u)).subst (map (algebraMap A B) g)) =
      algebraMap A B (coeff n ((map σA F).subst g)) +
        algebraMap A B (coeff 1 g) ^ n * σB (constantCoeff u) := by
  have hG₀ : constantCoeff (map (algebraMap A B) g) = 0 := by simp [hg₀]
  have hG := HasSubst.of_constantCoeff_zero' hG₀
  have hsubst : (map σB (map (algebraMap A B) F + X ^ n * u)).subst (map (algebraMap A B) g) =
      map (algebraMap A B) ((map σA F).subst g) +
        (map σB u).subst (map (algebraMap A B) g) * map (algebraMap A B) g ^ n := by
    rw [← subst_map_map hσ (HasSubst.of_constantCoeff_zero' hg₀)]
    simp [subst_add hG, subst_mul hG, subst_pow hG, subst_X hG, mul_comm]
  rw [hsubst, map_add, coeff_mul_pow_of_constantCoeff_eq_zero _ hG₀]
  simp [constantCoeff_subst_of_constantCoeff_zero' hG₀, mul_comm]

/-- The inductive step of Dwork's criterion: for `n ≥ 1` with `p ^ 2 ∣ (coeff 1 g) ^ n`, the
`n`-th coefficient of `f` lies in `A` once all earlier ones do. -/
private theorem coeff_mem_range_of_forall_lt [hp : Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hg₀ : constantCoeff g = 0)
    (hg : (p : A⟦X⟧) ∣ g - X ^ p) (hpB : IsSMulRegular B (p : B)) {f : B⟦X⟧}
    (hf₀ : constantCoeff f = 1) {n : ℕ}
    (hfp : ∃ N : ℕ, (p : B) ^ N * coeff n f ∈ Set.range (algebraMap A B))
    {h : A⟦X⟧} (hh : (p : A⟦X⟧) ∣ h - 1)
    (heq : (map σB f).subst (map (algebraMap A B) g) = f ^ p * map (algebraMap A B) h)
    (hn : 1 ≤ n) (hw : (p : A) ^ 2 ∣ coeff 1 g ^ n)
    (hlt : ∀ k < n, coeff k f ∈ Set.range (algebraMap A B)) :
    coeff n f ∈ Set.range (algebraMap A B) := by
  set ι := algebraMap A B
  -- `f = F + X ^ n u`, where the truncation `F` of `f` below degree `n` comes from `A`.
  choose a ha using hlt
  set F : A⟦X⟧ := mk fun k ↦ if hk : k < n then a k hk else 0
  obtain ⟨u, hu⟩ : X ^ n ∣ f - map ι F := X_pow_dvd_iff.2 fun m hm ↦ by simp [F, hm, ha]
  set b := coeff n f
  have hu₀ : constantCoeff u = b := by
    simpa [F, coeff_X_pow_mul'] using (congrArg (coeff n) hu).symm
  have hf : f = map ι F + X ^ n * u := by rw [← hu]; ring
  have hF₀ : constantCoeff (map ι F) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_mk, dite_eq_left (by omega), ha,
      coeff_zero_eq_constantCoeff_apply, hf₀]
  have hH₀ : constantCoeff (map ι h) = 1 := constantCoeff_map_eq_one hg₀ hf₀ heq
  -- The coefficient of `X ^ n` in `(σ f)(g)`.
  have hlhs : coeff n ((map σB f).subst (map ι g)) =
      ι (coeff n ((map σA F).subst g)) + ι (coeff 1 g) ^ n * σB b := by
    rw [hf, coeff_subst_map_add_X_pow_mul hσ hg₀, hu₀]
  -- The coefficient of `X ^ n` in `f ^ p h`.
  have hrhs : coeff n (f ^ p * map ι h) = ι (coeff n (F ^ p * h)) + p * b := by
    rw [hf, coeff_add_X_pow_mul_pow_mul hF₀ hH₀ hn, hu₀, ← map_pow, ← map_mul, coeff_map]
  -- Modulo `p`, `(σ F)(g) ≡ F ^ p ≡ F ^ p h`.
  obtain ⟨c, hc⟩ : (p : A) ∣ coeff n (F ^ p * h) - coeff n ((map σA F).subst g) := by
    have hdvd : (p : A⟦X⟧) ∣ F ^ p * h - (map σA F).subst g := by
      have := dvd_add (dvd_mul_of_dvd_right hh (F ^ p))
        (natCast_dvd_pow_sub_subst_map p hσA (HasSubst.of_constantCoeff_zero' hg₀) hg F)
      convert this using 1
      ring
    rw [← map_natCast C, C_dvd_iff_dvd_coeff] at hdvd
    simpa using hdvd n
  obtain ⟨w, hw⟩ := hw
  -- `b + c = p w σ(b)`, after cancelling `p`.
  have key : b + ι c = p * ι w * σB b := by
    refine hpB ?_
    have := congrArg (coeff n) heq
    rw [hlhs, hrhs, ← map_pow, hw, map_mul, map_pow, map_natCast] at this
    have hc' := congrArg ι hc
    simp only [map_sub, map_mul, map_natCast] at hc'
    simp only [smul_eq_mul]
    linear_combination -this - hc'
  exact mem_range_of_sub_natCast_mul_mem_range hσ hpB (w := w)
    ⟨-c, by rw [map_neg]; linear_combination -key⟩ hfp.choose hfp.choose_spec

/-- Dwork's criterion with the linear coefficient of `f` either assumed integral or controlled by
`p ^ 2 ∣ coeff 1 g`. -/
private theorem mem_range_map_of_subst_map_eq_pow_mul_aux [hp : Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hg₀ : constantCoeff g = 0)
    (hg : (p : A⟦X⟧) ∣ g - X ^ p) (hpB : IsSMulRegular B (p : B)) {f : B⟦X⟧}
    (hf₀ : constantCoeff f = 1)
    (hfp : ∀ n, ∃ N : ℕ, (p : B) ^ N * coeff n f ∈ Set.range (algebraMap A B))
    (hf₁ : coeff 1 f ∈ Set.range (algebraMap A B) ∨ (p : A) ^ 2 ∣ coeff 1 g) {h : A⟦X⟧}
    (hh : (p : A⟦X⟧) ∣ h - 1)
    (heq : (map σB f).subst (map (algebraMap A B) g) = f ^ p * map (algebraMap A B) h) :
    f ∈ Set.range (map (algebraMap A B)) := by
  -- `coeff 1 g ≡ coeff 1 (X ^ p) = 0` modulo `p`.
  obtain ⟨e, he⟩ : (p : A) ∣ coeff 1 g := by
    have hdvd := hg
    rw [← map_natCast C, C_dvd_iff_dvd_coeff] at hdvd
    simpa [coeff_X_pow, hp.out.one_lt.ne] using hdvd 1
  have key (n : ℕ) : coeff n f ∈ Set.range (algebraMap A B) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | _ | n
      · exact ⟨1, by rw [map_one, coeff_zero_eq_constantCoeff_apply, hf₀]⟩
      · refine hf₁.elim id fun h₁ ↦ ?_
        exact coeff_mem_range_of_forall_lt hσ hσA hg₀ hg hpB hf₀ (hfp _) hh heq le_rfl
          (by rwa [pow_one]) ih
      · exact coeff_mem_range_of_forall_lt hσ hσA hg₀ hg hpB hf₀ (hfp _) hh heq (by omega)
          ⟨p ^ n * e ^ (n + 2), by rw [he]; ring⟩ ih
  choose a ha using key
  exact ⟨mk a, by ext n; simp [ha]⟩

/-- **Series satisfying Dwork's criterion are integral.** Let `f ∈ 1 + X B⟦X⟧` with linear
coefficient in `A`, such that each coefficient lies in `A` after multiplication by a power of `p`.
If `(σ f)(g) = f ^ p h` with `h ≡ 1` modulo `p`, then `f` has coefficients in `A`. -/
theorem mem_range_map_of_subst_map_eq_pow_mul [Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hg₀ : constantCoeff g = 0)
    (hg : (p : A⟦X⟧) ∣ g - X ^ p) (hpB : IsSMulRegular B (p : B)) {f : B⟦X⟧}
    (hf₀ : constantCoeff f = 1)
    (hfp : ∀ n, ∃ N : ℕ, (p : B) ^ N * coeff n f ∈ Set.range (algebraMap A B))
    (hf₁ : coeff 1 f ∈ Set.range (algebraMap A B)) {h : A⟦X⟧} (hh : (p : A⟦X⟧) ∣ h - 1)
    (heq : (map σB f).subst (map (algebraMap A B) g) = f ^ p * map (algebraMap A B) h) :
    f ∈ Set.range (map (algebraMap A B)) :=
  mem_range_map_of_subst_map_eq_pow_mul_aux hσ hσA hg₀ hg hpB hf₀ hfp (.inl hf₁) hh heq

/-- **Dwork's criterion without the linear hypothesis.** If the linear coefficient of `g` is
divisible by `p ^ 2`, as for `g = X ^ p`, then Dwork's criterion needs no hypothesis on the linear
coefficient of `f`: a series `f ∈ 1 + X B⟦X⟧` whose coefficients lie in `A` after multiplication
by a power of `p`, with `(σ f)(g) = f ^ p h` and `h ≡ 1` modulo `p`, has coefficients in `A`. -/
theorem mem_range_map_of_subst_map_eq_pow_mul_of_sq_dvd [Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hg₀ : constantCoeff g = 0)
    (hg : (p : A⟦X⟧) ∣ g - X ^ p) (hg₁ : (p : A) ^ 2 ∣ coeff 1 g)
    (hpB : IsSMulRegular B (p : B)) {f : B⟦X⟧} (hf₀ : constantCoeff f = 1)
    (hfp : ∀ n, ∃ N : ℕ, (p : B) ^ N * coeff n f ∈ Set.range (algebraMap A B)) {h : A⟦X⟧}
    (hh : (p : A⟦X⟧) ∣ h - 1)
    (heq : (map σB f).subst (map (algebraMap A B) g) = f ^ p * map (algebraMap A B) h) :
    f ∈ Set.range (map (algebraMap A B)) :=
  mem_range_map_of_subst_map_eq_pow_mul_aux hσ hσA hg₀ hg hpB hf₀ hfp (.inr hg₁) hh heq

/-- **Dwork's integrality criterion.** Let `σ` lift the Frobenius of `A ⧸ p` and extend to `B`, in
which `p` is a nonzerodivisor, and let `g` have constant coefficient zero and be congruent to
`X ^ p` modulo `p`. A series `f ∈ 1 + X B⟦X⟧` whose coefficients lie in `A` after multiplication
by a power of `p` has coefficients in `A` if and only if its linear coefficient lies in `A` and
`(σ f)(g) = f ^ p h` for some `h ≡ 1` modulo `p`. -/
theorem mem_range_map_iff_coeff_one_mem_range_and_subst_map_eq_pow_mul [Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hg₀ : constantCoeff g = 0)
    (hg : (p : A⟦X⟧) ∣ g - X ^ p) (hpB : IsSMulRegular B (p : B)) {f : B⟦X⟧}
    (hf₀ : constantCoeff f = 1)
    (hfp : ∀ n, ∃ N : ℕ, (p : B) ^ N * coeff n f ∈ Set.range (algebraMap A B)) :
    f ∈ Set.range (map (algebraMap A B)) ↔ coeff 1 f ∈ Set.range (algebraMap A B) ∧
      ∃ h : A⟦X⟧, (p : A⟦X⟧) ∣ h - 1 ∧
        (map σB f).subst (map (algebraMap A B) g) = f ^ p * map (algebraMap A B) h := by
  refine ⟨fun hf ↦ ⟨?_, exists_natCast_dvd_sub_one_and_subst_map_eq_pow_mul hσ hσA
    (HasSubst.of_constantCoeff_zero' hg₀) hg hf₀ hf⟩,
    fun ⟨hf₁, h, hh, heq⟩ ↦
      mem_range_map_of_subst_map_eq_pow_mul hσ hσA hg₀ hg hpB hf₀ hfp hf₁ hh heq⟩
  obtain ⟨F, rfl⟩ := hf
  exact ⟨coeff 1 F, (coeff_map _ _ _).symm⟩

/-- **Dwork's integrality criterion at a root.** The criterion for the substitution
`g = (X + C ζ) ^ p - C ζ ^ p`. If `f` is the expansion of a function `F` around `ζ` and
`σ ζ = ζ ^ p`, then `(σ f)(g)` is the expansion of `(σ F)(q ^ p)` around `ζ`. -/
theorem mem_range_map_iff_coeff_one_mem_range_and_subst_map_X_add_C_pow_sub_C_pow_eq_pow_mul
    [hp : Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hpB : IsSMulRegular B (p : B)) (ζ : A) {f : B⟦X⟧}
    (hf₀ : constantCoeff f = 1)
    (hfp : ∀ n, ∃ N : ℕ, (p : B) ^ N * coeff n f ∈ Set.range (algebraMap A B)) :
    f ∈ Set.range (map (algebraMap A B)) ↔ coeff 1 f ∈ Set.range (algebraMap A B) ∧
      ∃ h : A⟦X⟧, (p : A⟦X⟧) ∣ h - 1 ∧
        (map σB f).subst ((X + C (algebraMap A B ζ)) ^ p - C (algebraMap A B ζ) ^ p) =
          f ^ p * map (algebraMap A B) h := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out X (C ζ)
  have := mem_range_map_iff_coeff_one_mem_range_and_subst_map_eq_pow_mul hσ hσA
    (g := (X + C ζ) ^ p - C ζ ^ p) (by simp) ⟨X * C ζ * r, by rw [hr]; ring⟩ hpB hf₀ hfp
  simpa using this

/-- **The Dieudonné–Dwork lemma.** Let `σ` lift the Frobenius of `A ⧸ p` and extend to `B`, in
which `p` is a nonzerodivisor. A series `f ∈ 1 + X B⟦X⟧` whose coefficients lie in `A` after
multiplication by a power of `p` has coefficients in `A` if and only if
`(σ f)(X ^ p) = f ^ p h` for some `h ≡ 1` modulo `p`. -/
theorem mem_range_map_iff_expand_map_eq_pow_mul [hp : Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hpB : IsSMulRegular B (p : B)) {f : B⟦X⟧}
    (hf₀ : constantCoeff f = 1)
    (hfp : ∀ n, ∃ N : ℕ, (p : B) ^ N * coeff n f ∈ Set.range (algebraMap A B)) :
    f ∈ Set.range (map (algebraMap A B)) ↔ ∃ h : A⟦X⟧, (p : A⟦X⟧) ∣ h - 1 ∧
      expand p hp.out.ne_zero (map σB f) = f ^ p * map (algebraMap A B) h := by
  have hX : map (algebraMap A B) (X ^ p : A⟦X⟧) = X ^ p := by simp
  have hg₀ : constantCoeff (X ^ p : A⟦X⟧) = 0 := by simp [hp.out.ne_zero]
  simp only [expand_apply, ← hX]
  refine ⟨fun hf ↦ exists_natCast_dvd_sub_one_and_subst_map_eq_pow_mul hσ hσA
      (HasSubst.of_constantCoeff_zero' hg₀) (by simp) hf₀ hf,
    fun ⟨h, hh, heq⟩ ↦ mem_range_map_of_subst_map_eq_pow_mul_of_sq_dvd hσ hσA hg₀ (by simp)
      (by simp [coeff_X_pow, hp.out.one_lt.ne]) hpB hf₀ hfp hh heq⟩

end PowerSeries
