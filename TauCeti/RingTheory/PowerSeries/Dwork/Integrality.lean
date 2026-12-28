/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Algebra.Ring.Hom
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.SubringCoeff
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Trunc

/-!
# Dwork's integrality criterion

Let `p` be a prime, `A` a commutative ring with an endomorphism `σ` lifting the Frobenius of
`A ⧸ p`, and `B` an `A`-algebra, such as `A[1/p]`, in which `p` is a nonzerodivisor and to which
`σ` extends. Let `g ∈ A⟦X⟧` have constant coefficient zero and be congruent to `X ^ p` modulo `p`.
Let `f ∈ B⟦X⟧` have a unit of `A` as constant coefficient, for instance `1`, and coefficients which
lie in `A` after multiplication by a power of `p`. **Dwork's integrality criterion** says that `f`
has coefficients in `A` exactly when its linear coefficient lies in `A` and

  `(σ f)(g) / f ^ p ∈ 1 + p A⟦X⟧`,

where `σ f` applies `σ` to the coefficients of `f`. When `p ^ 2` divides the linear coefficient of
`g`, the condition on the linear coefficient of `f` is automatic. When the linear coefficient of `g`
is zero, the coefficients of `f` need no bound on their denominators either; for `g = X ^ p` this is
the classical lemma of Dieudonné and Dwork.

The substitution in the arithmetic Habiro ring is `g = (X + C ζ) ^ p - C ζ ^ p`. If `f` is the
expansion of a function `F` around a root of unity `ζ` of order prime to `p`, in the coordinate
`x = q - ζ`, and `σ ζ = ζ ^ p`, then `(σ f)(g)` is the expansion of `(σ F)(q ^ p)` around `ζ`. Its
linear coefficient `p ζ ^ (p - 1)` is not divisible by `p ^ 2`, so the linear coefficient of `f`
is not controlled by the quotient: `f = (1 + X) ^ (1 / p)` at `ζ = 1` has quotient `1`. This is why
the criterion keeps the linear coefficient as a separate hypothesis.

The proof determines the coefficients one at a time. Modulo `p`, `(σ F)(g) ≡ F ^ p` for every
series `F` over `A` (`PowerSeries.natCast_dvd_pow_sub_subst_map`). Comparing the coefficients of
`X ^ n` gives `p e b - (coeff 1 g) ^ n σ(b) ∈ p A` for the `n`-th coefficient `b` of `f` and a unit
`e` of `A`, once the earlier coefficients are known to lie in `A`; if `f` has constant coefficient
`1`, then `e = 1`. As `p ∣ coeff 1 g`, for `n ≥ 2`, and for `n = 1` if `p ^ 2 ∣ coeff 1 g`, this
says `b - p w σ(b) ∈ A` for some `w ∈ A`. Such a `b` lies in `A` as soon as some `p ^ N b` does, by
descent on `N` (`Set.MapsTo.mem_of_sub_natCast_mul_mem`); if `coeff 1 g = 0`, the term with `σ(b)`
vanishes and there is nothing to descend. Unlike the source, the argument does not use that `A` is
`p`-adically complete or that `σ` has finite order.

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

/-- The constant coefficient of the quotient `h` in Dwork's criterion is `σ(a) / a ^ p`, where the
unit `a` is the constant coefficient of `f`. So `a ^ (p - 1) h(0)` is inverse to `a σ(a⁻¹)`. -/
private theorem algebraMap_mul_map_inv_mul_eq_one (hp₀ : p ≠ 0)
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA) (hg₀ : constantCoeff g = 0)
    {f : B⟦X⟧} {a : Aˣ} (hf₀ : constantCoeff f = algebraMap A B a) {h : A⟦X⟧}
    (heq : (map σB f).subst (map (algebraMap A B) g) = f ^ p * map (algebraMap A B) h) :
    algebraMap A B (a * σA ↑a⁻¹) * algebraMap A B (a ^ (p - 1) * constantCoeff h) = 1 := by
  have hG₀ : constantCoeff (map (algebraMap A B) g) = 0 := by simp [hg₀]
  have hσa : algebraMap A B (σA a) = algebraMap A B (a ^ p * constantCoeff h) := by
    rw [← RingHom.comp_apply, ← hσ]
    simpa [constantCoeff_subst_of_constantCoeff_zero' hG₀, hf₀] using congrArg constantCoeff heq
  calc
    _ = algebraMap A B (σA ↑a⁻¹) * algebraMap A B (a ^ p * constantCoeff h) := by
      rw [← map_mul, ← map_mul, ← mul_pow_sub_one hp₀ (a : A)]
      ring_nf
    _ = 1 := by rw [← hσa, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]

/-- **Integral series satisfy Dwork's criterion.** Let `σ` lift the Frobenius of `A ⧸ p` and extend
to `B`, and let `g` be congruent to `X ^ p` modulo `p`. If `f` has coefficients in `A` and a unit of
`A` as constant coefficient, then `(σ f)(g) = f ^ p h` for some `h ≡ 1` modulo `p`. The constant
coefficient of `g` need not vanish; it is enough that `g` can be substituted. -/
theorem exists_natCast_dvd_sub_one_and_subst_map_eq_pow_mul [Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hgs : HasSubst g)
    (hg : (p : A⟦X⟧) ∣ g - X ^ p) {f : B⟦X⟧} {a : Aˣ}
    (hf₀ : constantCoeff f = algebraMap A B a) (hf : f ∈ Set.range (map (algebraMap A B))) :
    ∃ h : A⟦X⟧, (p : A⟦X⟧) ∣ h - 1 ∧
      (map σB f).subst (map (algebraMap A B) g) = f ^ p * map (algebraMap A B) h := by
  obtain ⟨F₀, rfl⟩ := hf
  -- Normalise the constant coefficient of the lift to `a`; this does not change its image.
  set F := F₀ + C (a - constantCoeff F₀)
  have hFF₀ : map (algebraMap A B) F = map (algebraMap A B) F₀ := by
    rw [constantCoeff_map] at hf₀
    simp [F, hf₀]
  have hF₀ : constantCoeff F = a := by simp [F]
  obtain ⟨v, hv⟩ : IsUnit (F ^ p) := (isUnit_iff_constantCoeff.2 (hF₀ ▸ a.isUnit)).pow p
  obtain ⟨r, hr⟩ := natCast_dvd_pow_sub_subst_map p hσA hgs hg F
  refine ⟨1 - p * r * ↑v⁻¹, ⟨-(r * ↑v⁻¹), by ring⟩, ?_⟩
  rw [← hFF₀, subst_map_map hσ hgs, ← map_pow, ← map_mul]
  congr 1
  have : F ^ p * ↑v⁻¹ = 1 := by rw [← hv, Units.mul_inv]
  linear_combination -hr + (p * r) * this

/-- The coefficient of `X ^ n` in `(σ (F + X ^ n u))(g)` for `F` over `A` and `u` over `B`:
perturbing `F` by `X ^ n u` adds `(coeff 1 g) ^ n` times `σ` of the constant coefficient of `u`. -/
private theorem coeff_subst_map_add_X_pow_mul
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA) (hg₀ : constantCoeff g = 0)
    (F : A⟦X⟧) (u : B⟦X⟧) (n : ℕ) :
    coeff n ((map σB (map (algebraMap A B) F + X ^ n * u)).subst (map (algebraMap A B) g)) =
      algebraMap A B (coeff n ((map σA F).subst g)) +
        algebraMap A B (coeff 1 g) ^ n * σB (constantCoeff u) := by
  have hG₀ : constantCoeff (map (algebraMap A B) g) = 0 := by simp [hg₀]
  have hord : n ≤ (map σB (X ^ n * u)).order :=
    nat_le_order _ n fun i hi ↦ by simp [coeff_X_pow_mul', hi.not_ge]
  rw [map_add, subst_add (.of_constantCoeff_zero' hG₀), map_add,
    subst_map_map hσ (.of_constantCoeff_zero' hg₀), coeff_map, coeff_subst_eq_mul_pow hG₀ hord]
  simp [coeff_X_pow_mul', mul_comm]

/-- The inductive step of Dwork's criterion: for `n ≥ 1` with `p ^ 2 ∣ (coeff 1 g) ^ n`, the
`n`-th coefficient `b` of `f` lies in `A` once all earlier ones do. If `coeff 1 g = 0`, this needs
no bound on the denominator of `b`. -/
private theorem coeff_mem_range_of_forall_lt [hp : Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hg₀ : constantCoeff g = 0)
    (hg : (p : A⟦X⟧) ∣ g - X ^ p) (hpB : IsSMulRegular B (p : B)) {f : B⟦X⟧}
    {a : Aˣ} (hf₀ : constantCoeff f = algebraMap A B a) {n : ℕ}
    (hfp : coeff 1 g = 0 ∨ ∃ N : ℕ, (p : B) ^ N * coeff n f ∈ Set.range (algebraMap A B))
    {h : A⟦X⟧} (hh : (p : A⟦X⟧) ∣ h - 1)
    (heq : (map σB f).subst (map (algebraMap A B) g) = f ^ p * map (algebraMap A B) h)
    (hn : n ≠ 0) (hw : (p : A) ^ 2 ∣ coeff 1 g ^ n)
    (hlt : ∀ k < n, coeff k f ∈ Set.range (algebraMap A B)) :
    coeff n f ∈ Set.range (algebraMap A B) := by
  set ι := algebraMap A B
  -- `f = F + X ^ n u`, where the truncation `F` of `f` below degree `n` comes from `A`.
  choose t ht using hlt
  set F : A⟦X⟧ := mk fun k ↦ if hk : k < n then t k hk else 0
  obtain ⟨u, hu⟩ : X ^ n ∣ f - map ι F := X_pow_dvd_iff.2 fun m hm ↦ by simp [F, hm, ht]
  set b := coeff n f
  have hu₀ : constantCoeff u = b := by
    simpa [F, coeff_X_pow_mul'] using (congrArg (coeff n) hu).symm
  have hf : f = map ι F + X ^ n * u := by rw [← hu]; ring
  have hF₀ : constantCoeff (map ι F) = ι a := by
    have := congrArg constantCoeff hf
    simpa [hf₀, hn] using this.symm
  -- The coefficient of `X ^ n` in `(σ f)(g)`.
  have hlhs : coeff n ((map σB f).subst (map ι g)) =
      ι (coeff n ((map σA F).subst g)) + ι (coeff 1 g) ^ n * σB b := by
    rw [hf, coeff_subst_map_add_X_pow_mul hσ hg₀, hu₀]
  -- The coefficient of `X ^ n` in `f ^ p h`.
  have hrhs : coeff n (f ^ p * map ι h) =
      ι (coeff n (F ^ p * h)) + p * ι (a ^ (p - 1) * constantCoeff h) * b := by
    rw [hf, coeff_add_X_pow_mul_pow_mul _ _ _ hn, hF₀, hu₀, ← map_pow (map ι), ← map_mul (map ι),
      coeff_map, constantCoeff_map, map_mul ι (_ ^ _), map_pow ι]
    ring
  -- Modulo `p`, `(σ F)(g) ≡ F ^ p ≡ F ^ p h`.
  obtain ⟨c, hc⟩ : (p : A) ∣ coeff n (F ^ p * h) - coeff n ((map σA F).subst g) := by
    have hdvd := dvd_add (dvd_mul_of_dvd_right hh (F ^ p))
      (natCast_dvd_pow_sub_subst_map p hσA (HasSubst.of_constantCoeff_zero' hg₀) hg F)
    rw [← map_natCast C, C_dvd_iff_dvd_coeff] at hdvd
    simpa [mul_sub] using hdvd n
  obtain ⟨w, hw⟩ := hw
  -- `e b + c = p w σ(b)` with `e = a ^ (p - 1) h(0)`, after cancelling `p`.
  have key : ι (a ^ (p - 1) * constantCoeff h) * b + ι c = p * ι w * σB b := by
    refine hpB ?_
    have := congrArg (coeff n) heq
    rw [hlhs, hrhs, ← map_pow, hw, map_mul ι, map_pow, map_natCast] at this
    have hc' := congrArg ι hc
    simp only [map_sub, map_mul ι (p : A), map_natCast] at hc'
    simp only [smul_eq_mul]
    linear_combination -this - hc'
  -- `e` is a unit with inverse `a σ(a⁻¹)`.
  have he := algebraMap_mul_map_inv_mul_eq_one hp.out.ne_zero hσ hg₀ hf₀ heq
  have hmaps : Set.MapsTo σB ι.range ι.range := fun _ ⟨x, hx⟩ ↦
    ⟨σA x, hx ▸ (RingHom.congr_fun hσ x).symm⟩
  have hb : b - p * ι (a * σA ↑a⁻¹ * w) * σB b ∈ ι.range := by
    refine ⟨-(a * σA ↑a⁻¹ * c), ?_⟩
    rw [map_neg, map_mul _ _ c, map_mul _ _ w]
    linear_combination -ι (a * σA ↑a⁻¹) * key + b * he
  obtain hg₁ | ⟨N, hN⟩ := hfp
  · have hw₀ : ι w = 0 := hpB.pow 2 (by simpa [hg₁, hn] using (congrArg ι hw).symm)
    simpa [hw₀] using hb
  · exact hmaps.mem_of_sub_natCast_mul_mem ⟨a * σA ↑a⁻¹ * w, rfl⟩ hb hN

/-- Dwork's criterion with the linear coefficient of `f` either assumed integral or controlled by
`p ^ 2 ∣ coeff 1 g`, and with a bound on the denominators of `f` unless `coeff 1 g = 0`. -/
private theorem mem_range_map_of_subst_map_eq_pow_mul_aux [hp : Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hg₀ : constantCoeff g = 0)
    (hg : (p : A⟦X⟧) ∣ g - X ^ p) (hpB : IsSMulRegular B (p : B)) {f : B⟦X⟧}
    {a : Aˣ} (hf₀ : constantCoeff f = algebraMap A B a)
    (hfp : coeff 1 g = 0 ∨
      ∀ n, ∃ N : ℕ, (p : B) ^ N * coeff n f ∈ Set.range (algebraMap A B))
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
      · exact ⟨a, by rw [coeff_zero_eq_constantCoeff_apply, hf₀]⟩
      · refine hf₁.elim id fun h₁ ↦ ?_
        exact coeff_mem_range_of_forall_lt hσ hσA hg₀ hg hpB hf₀ (hfp.imp_right (· _)) hh heq
          one_ne_zero (by rwa [pow_one]) ih
      · exact coeff_mem_range_of_forall_lt hσ hσA hg₀ hg hpB hf₀ (hfp.imp_right (· _)) hh heq
          (by omega) ⟨p ^ n * e ^ (n + 2), by rw [he]; ring⟩ ih
  simp only [← RingHom.coe_range, SetLike.mem_coe] at key ⊢
  exact (mem_map_range _).2 key

/-- **Series satisfying Dwork's criterion are integral.** Let `σ` lift the Frobenius of `A ⧸ p` and
extend to `B`, in which `p` is a nonzerodivisor, and let `g` have constant coefficient zero and be
congruent to `X ^ p` modulo `p`. Let the constant coefficient of `f ∈ B⟦X⟧` be a unit of `A` and its
linear coefficient lie in `A`, and let each coefficient lie in `A` after multiplication by a power
of `p`. If `(σ f)(g) = f ^ p h` with `h ≡ 1` modulo `p`, then `f` has coefficients in `A`. -/
theorem mem_range_map_of_subst_map_eq_pow_mul [Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hg₀ : constantCoeff g = 0)
    (hg : (p : A⟦X⟧) ∣ g - X ^ p) (hpB : IsSMulRegular B (p : B)) {f : B⟦X⟧}
    {a : Aˣ} (hf₀ : constantCoeff f = algebraMap A B a)
    (hfp : ∀ n, ∃ N : ℕ, (p : B) ^ N * coeff n f ∈ Set.range (algebraMap A B))
    (hf₁ : coeff 1 f ∈ Set.range (algebraMap A B)) {h : A⟦X⟧} (hh : (p : A⟦X⟧) ∣ h - 1)
    (heq : (map σB f).subst (map (algebraMap A B) g) = f ^ p * map (algebraMap A B) h) :
    f ∈ Set.range (map (algebraMap A B)) :=
  mem_range_map_of_subst_map_eq_pow_mul_aux hσ hσA hg₀ hg hpB hf₀ (.inr hfp) (.inl hf₁) hh heq

/-- **Dwork's criterion without the linear hypothesis.** Let `σ` lift the Frobenius of `A ⧸ p` and
extend to `B`, in which `p` is a nonzerodivisor, and let `g` have constant coefficient zero and be
congruent to `X ^ p` modulo `p`. If the linear coefficient of `g` is divisible by `p ^ 2`, as for
`g = X ^ p`, then Dwork's criterion needs no hypothesis on the linear coefficient of `f`: a series
`f ∈ B⟦X⟧` whose constant coefficient is a unit of `A` and whose coefficients lie in `A` after
multiplication by a power of `p`, with `(σ f)(g) = f ^ p h` and `h ≡ 1` modulo `p`, has coefficients
in `A`. -/
theorem mem_range_map_of_subst_map_eq_pow_mul_of_sq_dvd [Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hg₀ : constantCoeff g = 0)
    (hg : (p : A⟦X⟧) ∣ g - X ^ p) (hg₁ : (p : A) ^ 2 ∣ coeff 1 g)
    (hpB : IsSMulRegular B (p : B)) {f : B⟦X⟧} {a : Aˣ}
    (hf₀ : constantCoeff f = algebraMap A B a)
    (hfp : ∀ n, ∃ N : ℕ, (p : B) ^ N * coeff n f ∈ Set.range (algebraMap A B)) {h : A⟦X⟧}
    (hh : (p : A⟦X⟧) ∣ h - 1)
    (heq : (map σB f).subst (map (algebraMap A B) g) = f ^ p * map (algebraMap A B) h) :
    f ∈ Set.range (map (algebraMap A B)) :=
  mem_range_map_of_subst_map_eq_pow_mul_aux hσ hσA hg₀ hg hpB hf₀ (.inr hfp) (.inr hg₁) hh heq

/-- **Dwork's integrality criterion.** Let `σ` lift the Frobenius of `A ⧸ p` and extend to `B`, in
which `p` is a nonzerodivisor, and let `g` have constant coefficient zero and be congruent to
`X ^ p` modulo `p`. A series `f ∈ B⟦X⟧` whose constant coefficient is a unit of `A` and whose
coefficients lie in `A` after multiplication by a power of `p` has coefficients in `A` if and only
if its linear coefficient lies in `A` and `(σ f)(g) = f ^ p h` for some `h ≡ 1` modulo `p`. -/
theorem mem_range_map_iff_coeff_one_mem_range_and_subst_map_eq_pow_mul [Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hg₀ : constantCoeff g = 0)
    (hg : (p : A⟦X⟧) ∣ g - X ^ p) (hpB : IsSMulRegular B (p : B)) {f : B⟦X⟧}
    {a : Aˣ} (hf₀ : constantCoeff f = algebraMap A B a)
    (hfp : ∀ n, ∃ N : ℕ, (p : B) ^ N * coeff n f ∈ Set.range (algebraMap A B)) :
    f ∈ Set.range (map (algebraMap A B)) ↔ coeff 1 f ∈ Set.range (algebraMap A B) ∧
      ∃ h : A⟦X⟧, (p : A⟦X⟧) ∣ h - 1 ∧
        (map σB f).subst (map (algebraMap A B) g) = f ^ p * map (algebraMap A B) h := by
  refine ⟨fun hf ↦ ⟨?_, exists_natCast_dvd_sub_one_and_subst_map_eq_pow_mul hσ hσA
    (HasSubst.of_constantCoeff_zero' hg₀) hg hf₀ hf⟩,
    fun ⟨hf₁, h, hh, heq⟩ ↦
      mem_range_map_of_subst_map_eq_pow_mul hσ hσA hg₀ hg hpB hf₀ hfp hf₁ hh heq⟩
  simp only [← RingHom.coe_range, SetLike.mem_coe] at hf ⊢
  exact (mem_map_range _).1 hf 1

/-- **Dwork's integrality criterion at a root.** The criterion for the substitution
`g = (X + C ζ) ^ p - C ζ ^ p`. If `f` is the expansion of a function `F` around `ζ` and
`σ ζ = ζ ^ p`, then `(σ f)(g)` is the expansion of `(σ F)(q ^ p)` around `ζ`. -/
theorem mem_range_map_iff_coeff_one_mem_range_and_subst_map_X_add_C_pow_sub_C_pow_eq_pow_mul
    [hp : Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hpB : IsSMulRegular B (p : B)) (ζ : A) {f : B⟦X⟧}
    {a : Aˣ} (hf₀ : constantCoeff f = algebraMap A B a)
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
which `p` is a nonzerodivisor. A series `f ∈ B⟦X⟧` whose constant coefficient is a unit of `A` has
coefficients in `A` if and only if `(σ f)(X ^ p) = f ^ p h` for some `h ≡ 1` modulo `p`. Neither the
linear coefficient nor the denominators of `f` need a hypothesis. -/
theorem mem_range_map_iff_expand_map_eq_pow_mul [hp : Fact p.Prime]
    (hσ : σB.comp (algebraMap A B) = (algebraMap A B).comp σA)
    (hσA : ∀ a, (p : A) ∣ σA a - a ^ p) (hpB : IsSMulRegular B (p : B)) {f : B⟦X⟧}
    {a : Aˣ} (hf₀ : constantCoeff f = algebraMap A B a) :
    f ∈ Set.range (map (algebraMap A B)) ↔ ∃ h : A⟦X⟧, (p : A⟦X⟧) ∣ h - 1 ∧
      expand p hp.out.ne_zero (map σB f) = f ^ p * map (algebraMap A B) h := by
  have hX : map (algebraMap A B) (X ^ p : A⟦X⟧) = X ^ p := by simp
  have hg₀ : constantCoeff (X ^ p : A⟦X⟧) = 0 := by simp [hp.out.ne_zero]
  have hg₁ : coeff 1 (X ^ p : A⟦X⟧) = 0 := by simp [coeff_X_pow, hp.out.one_lt.ne]
  simp only [expand_apply, ← hX]
  exact ⟨fun hf ↦ exists_natCast_dvd_sub_one_and_subst_map_eq_pow_mul hσ hσA
      (HasSubst.of_constantCoeff_zero' hg₀) (by simp) hf₀ hf,
    fun ⟨h, hh, heq⟩ ↦ mem_range_map_of_subst_map_eq_pow_mul_aux hσ hσA hg₀ (by simp) hpB hf₀
      (.inl hg₁) (.inr (hg₁ ▸ dvd_zero _)) hh heq⟩

end PowerSeries
