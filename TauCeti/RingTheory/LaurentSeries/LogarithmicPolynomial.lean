/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.LocalIndex
public import Mathlib.RingTheory.Derivation.MapCoeffs

/-!
# Polynomials in a formal logarithm over Laurent series

Let `L` be a formal logarithm of the Laurent parameter `X`, so that `dL = dX / X`. The formal
functions with logarithmic terms of arbitrary degree form the polynomial ring `R⸨X⸩[L]`, written
`R⸨X⸩[X]` in Lean, where the polynomial variable `Polynomial.X` plays the role of `L`. Its
differential `TauCeti.logLaurentDerivation` differentiates coefficients as Laurent series and
sends `L` to `X⁻¹`, as a derivation:
`d(∑ fᵢ Lⁱ) = ∑ (fᵢ' + (i + 1) X⁻¹ fᵢ₊₁) Lⁱ`, read as the coefficient of `dX`. It is the
`R`-linear form of Mathlib's `Differential.implicitDeriv` for the Laurent derivative and `X⁻¹`.

The germs `f + a L` with at most one logarithmic term, represented by pairs `(f, a)` in
`TauCeti.RingTheory.LaurentSeries.LocalIndex`, embed into this ring by
`TauCeti.logLaurentToPolynomial`. The embedding is injective, its image consists of the
polynomials of degree at most one whose `L`-coefficient is a constant, and it intertwines the
differential of pairs `TauCeti.logLaurentDerivative` with the differential of polynomials. Thus
`L` maps to the polynomial variable, which a map keeping only Laurent parts would lose, and `L²`
lies in the polynomial ring but not in the image.

Over a ring without additive torsion, for instance a field of characteristic zero, the kernel of
the differential is the constants: a coefficient of top degree `n ≥ 1` of an element of the
kernel is a constant `a` with `n a = 0`, the residue of the coefficient of `Lⁿ⁻¹`. Over a
`ℚ`-algebra every differential `w dX` with `w ∈ R⸨X⸩[L]` has a primitive, by integration by parts
in `L`: `fLⁿ dX` has primitive `F Lⁿ + (a / (n + 1)) Lⁿ⁺¹` up to the lower-degree term
`n F X⁻¹ Lⁿ⁻¹ dX`, where `f` has residue `a` and `F` is the termwise integral of `f - a X⁻¹`.
Hence the primitive of a differential is unique up to a constant. A differential is a Laurent
differential, with no logarithmic terms, exactly when its primitives have at most one logarithmic
term, a constant multiple of `L`. Both the kernel statement and the last one need coefficients
without additive torsion: over `ZMod 2`, `d(L²) = 2 L X⁻¹ = 0`.

The differential commutes with extension of coefficients along a ring homomorphism. The ring
contains the primitives of products of germs with one logarithmic term, such as `L² / 2`, a
primitive of `L dX / X`; primitives of this kind are the auxiliary data of local triple indices.

## Main definitions

* `TauCeti.logLaurentDerivation`: the derivation of `R⸨X⸩[L]` with `dL = X⁻¹`.
* `TauCeti.logLaurentToPolynomial`: the embedding `(f, a) ↦ f + a L` of germs with at most one
  logarithmic term.

## Main results

* `TauCeti.coeff_logLaurentDerivation`: the coefficient formula for the differential.
* `TauCeti.logLaurentDerivation_logLaurentToPolynomial`: the embedding intertwines the
  differentials.
* `TauCeti.logLaurentToPolynomial_injective` and `TauCeti.mem_range_logLaurentToPolynomial_iff`:
  the embedding is injective onto the polynomials `f + c L` with `c` constant.
* `TauCeti.logLaurentDerivation_eq_zero_iff`: without additive torsion the kernel of the
  differential is the constants.
* `TauCeti.logLaurentDerivation_surjective`: over a `ℚ`-algebra every differential has a
  primitive, unique up to a constant (`TauCeti.logLaurentDerivation_eq_logLaurentDerivation_iff`).
* `TauCeti.logLaurentDerivation_mem_range_C_iff`: the primitives of Laurent differentials are
  exactly the germs with at most one logarithmic term.
* `TauCeti.logLaurentDerivation_map`: compatibility with coefficient extension.

## References

* A. Besser, *p-adic heights and Vologodsky integration*, arXiv:1711.06957, Definition 3.1.
* A. Besser and R. de Jeu, *The syntomic regulator for K₄ of curves*, Pacific J. Math. 260
  (2012), §7.
-/

public section

open HahnSeries Polynomial
open scoped LaurentSeries

namespace TauCeti

section Ring

variable {R : Type*} [CommRing R]

/-- The coefficient formula for the differential of `R⸨X⸩[L]`, stated for its defining
expression. -/
private theorem coeff_logLaurentDerivation_aux (p : R⸨X⸩[X]) (n : ℕ) :
    (PolynomialModule.equivPolynomialSelf ((laurentSeriesDerivation R).mapCoeffs p) +
        C (single (-1) 1) * derivative p).coeff n =
      LaurentSeries.derivative R (p.coeff n) + single (-1) ((n : R) + 1) * p.coeff (n + 1) := by
  rw [Polynomial.coeff_add, coeff_C_mul, coeff_derivative, ← single_zero_natCast,
    ← single_zero_one, ← single_add, mul_comm (p.coeff _), ← mul_assoc, single_mul_single,
    add_zero, one_mul, ← laurentSeriesDerivation_apply, ← Derivation.mapCoeffs_apply]
  -- `equivPolynomialSelf` reads the coefficients of a polynomial module as a polynomial.
  rfl

variable (R) in
/-- **The differential of polynomials in a formal logarithm.** On `R⸨X⸩[L]`, with the polynomial
variable `L` standing for a logarithm of the Laurent parameter, this derivation differentiates
coefficients as Laurent series and sends `L` to `X⁻¹`, so that `dL = dX / X`. The value is the
coefficient of `dX`. -/
noncomputable def logLaurentDerivation : Derivation R R⸨X⸩[X] R⸨X⸩[X] where
  toFun p := PolynomialModule.equivPolynomialSelf ((laurentSeriesDerivation R).mapCoeffs p) +
    C (single (-1) 1) * derivative p
  map_add' p q := by
    simp only [map_add]
    ring
  map_smul' r p := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    rw [RingHom.id_apply, Algebra.smul_def, Polynomial.algebraMap_apply]
    simp only [AddMonoidAlgebra.coeff_smul_apply]
    rw [coeff_logLaurentDerivation_aux, coeff_logLaurentDerivation_aux, coeff_C_mul, coeff_C_mul,
      laurentSeries_algebraMap_mul_eq_smul, laurentSeries_algebraMap_mul_eq_smul, map_smul,
      mul_smul_comm, smul_add]
  map_one_eq_zero' := by simp
  leibniz' p q := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Derivation.leibniz, map_add, map_smul, map_smul, derivative_mul]
    simp only [smul_eq_mul]
    ring

/-- **The coefficient formula.** The coefficient of `Lⁿ` in `dp` is `pₙ' + (n + 1) X⁻¹ pₙ₊₁`. -/
@[simp]
theorem coeff_logLaurentDerivation (p : R⸨X⸩[X]) (n : ℕ) :
    (logLaurentDerivation R p).coeff n =
      LaurentSeries.derivative R (p.coeff n) + single (-1) ((n : R) + 1) * p.coeff (n + 1) :=
  coeff_logLaurentDerivation_aux p n

/-- A Laurent series is differentiated as a Laurent series. -/
@[simp]
theorem logLaurentDerivation_C (f : R⸨X⸩) :
    logLaurentDerivation R (C f) = C (LaurentSeries.derivative R f) := by
  simp [logLaurentDerivation]

/-- The logarithm `L` has differential `X⁻¹ dX`. -/
@[simp]
theorem logLaurentDerivation_X : logLaurentDerivation R X = C (single (-1) 1) := by
  simp [logLaurentDerivation]

/-- The differential of a monomial `f Lⁿ` is `f' Lⁿ + n X⁻¹ f Lⁿ⁻¹`. -/
theorem logLaurentDerivation_monomial (n : ℕ) (f : R⸨X⸩) :
    logLaurentDerivation R (monomial n f) =
      monomial n (LaurentSeries.derivative R f) + monomial (n - 1) (single (-1) (n : R) * f) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
  simp only [coeff_logLaurentDerivation, Polynomial.coeff_add, coeff_monomial,
    Finsupp.single_apply]
  rcases n with _ | n
  · split_ifs <;> simp_all
  · by_cases hm : m = n
    · subst hm
      simp
    · have h₁ : n + 1 ≠ m + 1 := by omega
      split_ifs <;> simp_all

/-- **Coefficient extension.** Differentiation commutes with mapping the coefficients along a ring
homomorphism. -/
theorem logLaurentDerivation_map {S : Type*} [CommRing S] (φ : R →+* S) (p : R⸨X⸩[X]) :
    logLaurentDerivation S (p.map (HahnSeries.mapRingHom φ)) =
      (logLaurentDerivation R p).map (HahnSeries.mapRingHom φ) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
  rw [coeff_logLaurentDerivation, coeff_map, coeff_map, coeff_map, coeff_logLaurentDerivation,
    RingHom.map_add, RingHom.map_mul, LaurentSeries.derivative_mapRingHom, mapRingHom_single]
  simp

variable (R) in
/-- The germ `f + a L` with at most one logarithmic term, as a polynomial in the logarithm `L`. -/
noncomputable def logLaurentToPolynomial : R⸨X⸩ × R →ₗ[R] R⸨X⸩[X] where
  toFun F := C F.1 + C (single 0 F.2) * X
  map_add' F G := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, single_add, add_mul]
    ring
  map_smul' c F := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    simp only [AddMonoidAlgebra.coeff_smul_apply]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, coeff_C_mul_X, coeff_C_mul_X, coeff_C,
      coeff_C, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add]
    congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp [← HahnSeries.single_zero_mul_eq_smul, single_mul_single]

theorem logLaurentToPolynomial_apply (F : R⸨X⸩ × R) :
    logLaurentToPolynomial R F = C F.1 + C (single 0 F.2) * X := (rfl)

/-- The constant coefficient of `f + a L` is `f`. -/
@[simp]
theorem coeff_zero_logLaurentToPolynomial (F : R⸨X⸩ × R) :
    (logLaurentToPolynomial R F).coeff 0 = F.1 := by
  simp [logLaurentToPolynomial_apply]

/-- The coefficient of `L` in `f + a L` is the constant `a`. -/
@[simp]
theorem coeff_one_logLaurentToPolynomial (F : R⸨X⸩ × R) :
    (logLaurentToPolynomial R F).coeff 1 = single 0 F.2 := by
  simp [logLaurentToPolynomial_apply]

/-- A germ with at most one logarithmic term has degree at most one in `L`. -/
theorem natDegree_logLaurentToPolynomial_le (F : R⸨X⸩ × R) :
    (logLaurentToPolynomial R F).natDegree ≤ 1 := by
  rw [logLaurentToPolynomial_apply, add_comm]
  exact natDegree_linear_le

/-- A Laurent series is embedded as a constant polynomial. -/
@[simp]
theorem logLaurentToPolynomial_mk_zero (f : R⸨X⸩) :
    logLaurentToPolynomial R (f, 0) = C f := by
  simp [logLaurentToPolynomial_apply]

/-- The logarithm `L` is embedded as the polynomial variable. -/
@[simp]
theorem logLaurentToPolynomial_zero_mk_one :
    logLaurentToPolynomial R ((0 : R⸨X⸩), (1 : R)) = X := by
  simp [logLaurentToPolynomial_apply]

/-- **The embedding of germs is injective**: `f + a L` determines `f` and `a`. -/
theorem logLaurentToPolynomial_injective :
    Function.Injective (logLaurentToPolynomial R) := by
  intro F G h
  refine Prod.ext ?_ ?_
  · simpa using congrArg (fun p : R⸨X⸩[X] ↦ p.coeff 0) h
  · simpa using congrArg (fun p : R⸨X⸩[X] ↦ (p.coeff 1).coeff 0) h

/-- **The image of the embedding**: the germs with at most one logarithmic term are the
polynomials of degree at most one in `L` whose `L`-coefficient is a constant. -/
theorem mem_range_logLaurentToPolynomial_iff {p : R⸨X⸩[X]} :
    p ∈ Set.range (logLaurentToPolynomial R) ↔
      p.natDegree ≤ 1 ∧ ∃ a : R, p.coeff 1 = single 0 a := by
  refine ⟨?_, fun ⟨hp, a, ha⟩ ↦ ⟨(p.coeff 0, a), ?_⟩⟩
  · rintro ⟨F, rfl⟩
    exact ⟨natDegree_logLaurentToPolynomial_le F, F.2, coeff_one_logLaurentToPolynomial F⟩
  · rw [logLaurentToPolynomial_apply, ← ha, eq_X_add_C_of_natDegree_le_one hp]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
    simp only [Polynomial.coeff_add, coeff_C, coeff_C_mul, coeff_X]
    rcases n with _ | _ | n <;> simp

/-- **The embedding intertwines the differentials**: the differential of `f + a L` as a
polynomial is the Laurent differential `f' + a X⁻¹` of the pair. -/
@[simp]
theorem logLaurentDerivation_logLaurentToPolynomial (F : R⸨X⸩ × R) :
    logLaurentDerivation R (logLaurentToPolynomial R F) = C (logLaurentDerivative R F) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
  rw [coeff_logLaurentDerivation, coeff_C, logLaurentDerivative_apply]
  rcases n with _ | _ | n
  · simp [single_mul_single]
  · simp [logLaurentToPolynomial_apply]
  · simp [logLaurentToPolynomial_apply]

/-- **Coefficient extension of the embedding.** Mapping the coefficients of `f + a L` along a ring
homomorphism maps `f` and `a`. -/
theorem logLaurentToPolynomial_map {S : Type*} [CommRing S] (φ : R →+* S) (F : R⸨X⸩ × R) :
    (logLaurentToPolynomial R F).map (HahnSeries.mapRingHom φ) =
      logLaurentToPolynomial S (Prod.map (HahnSeries.mapRingHom φ) φ F) := by
  simp [logLaurentToPolynomial_apply]

/-- **Descent from the top degree.** Without additive torsion, if the differential of `p` has no
terms of degree at least `m` in `L`, then neither has `p` in degrees above `m`. If `pₖ₊₂ = 0`
then `pₖ₊₁` has zero derivative, so it is a constant `a`, and the residue of the coefficient
`pₖ' + (k + 1) X⁻¹ pₖ₊₁ = 0` of `Lᵏ` is `(k + 1) a`. -/
private theorem coeff_succ_eq_zero_of_coeff_logLaurentDerivation_eq_zero [IsAddTorsionFree R]
    {p : R⸨X⸩[X]} {m : ℕ} (h : ∀ n, m ≤ n → (logLaurentDerivation R p).coeff n = 0) {k : ℕ}
    (hk : m ≤ k) : p.coeff (k + 1) = 0 := by
  have hc (n : ℕ) (hn : m ≤ n) :
      LaurentSeries.derivative R (p.coeff n) + single (-1) ((n : R) + 1) * p.coeff (n + 1) = 0 := by
    rw [← coeff_logLaurentDerivation, h n hn]
  -- Descending induction: `j` bounds the distance from `k` to the degree of `p`.
  suffices ∀ j k : ℕ, m ≤ k → p.natDegree ≤ k + j → p.coeff (k + 1) = 0 from
    this p.natDegree k hk (Nat.le_add_left _ _)
  intro j
  induction j with
  | zero => exact fun k _ hk ↦ coeff_eq_zero_of_natDegree_lt (by omega)
  | succ j ih =>
    intro k hmk hk
    have h₂ : p.coeff (k + 1 + 1) = 0 := ih (k + 1) (by omega) (by omega)
    have hconst : p.coeff (k + 1) = single 0 ((p.coeff (k + 1)).coeff 0) := by
      refine (LaurentSeries.derivative_eq_zero_iff_eq_single (R := R)).mp ?_
      simpa [h₂] using hc (k + 1) (by omega)
    have hres := congrArg (fun g : R⸨X⸩ ↦ g.coeff (-1)) (hc k hmk)
    simp only [HahnSeries.coeff_add, LaurentSeries.coeff_neg_one_derivative, zero_add,
      HahnSeries.coeff_zero] at hres
    rw [hconst, single_mul_single, add_zero, coeff_single_same, ← Nat.cast_succ,
      ← nsmul_eq_mul, nsmul_eq_zero_iff_right k.succ_ne_zero] at hres
    rw [hconst, hres, single_eq_zero]

/-- **The kernel of the differential.** Without additive torsion, for instance over a field of
characteristic zero, the polynomials in the logarithm with zero differential are exactly the
constants. -/
theorem logLaurentDerivation_eq_zero_iff [IsAddTorsionFree R] {p : R⸨X⸩[X]} :
    logLaurentDerivation R p = 0 ↔ ∃ c : R, p = C (single 0 c) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hp (k : ℕ) : p.coeff (k + 1) = 0 :=
      coeff_succ_eq_zero_of_coeff_logLaurentDerivation_eq_zero (m := 0) (by simp [h]) k.zero_le
    have hdeg : p.natDegree = 0 := by
      refine Nat.le_zero.mp (natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hN
      simpa using hp k
    have h₀ : LaurentSeries.derivative R (p.coeff 0) = 0 := by
      simpa [hp 0] using congrArg (fun p : R⸨X⸩[X] ↦ p.coeff 0) h
    refine ⟨(p.coeff 0).coeff 0, ?_⟩
    rw [← (LaurentSeries.derivative_eq_zero_iff_eq_single (R := R)).mp h₀]
    exact eq_C_of_natDegree_eq_zero hdeg
  · rintro ⟨c, rfl⟩
    simp

/-- Without additive torsion, two polynomials in the logarithm have the same differential exactly
when they differ by a constant. -/
theorem logLaurentDerivation_eq_logLaurentDerivation_iff [IsAddTorsionFree R] {p q : R⸨X⸩[X]} :
    logLaurentDerivation R p = logLaurentDerivation R q ↔ ∃ c : R, p = q + C (single 0 c) := by
  rw [← sub_eq_zero, ← map_sub, logLaurentDerivation_eq_zero_iff]
  simp only [sub_eq_iff_eq_add']

/-- **The primitives of Laurent differentials.** Without additive torsion, the differential of a
polynomial in the logarithm is a Laurent series, with no logarithmic terms, exactly when the
polynomial is a germ `f + a L` with at most one logarithmic term. -/
theorem logLaurentDerivation_mem_range_C_iff [IsAddTorsionFree R] {p : R⸨X⸩[X]} :
    logLaurentDerivation R p ∈ Set.range (C : R⸨X⸩ →+* R⸨X⸩[X]) ↔
      p ∈ Set.range (logLaurentToPolynomial R) := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨F, hF⟩ ↦ ⟨logLaurentDerivative R F, by simp [← hF]⟩⟩
  have hp {k : ℕ} (hk : 1 ≤ k) : p.coeff (k + 1) = 0 :=
    coeff_succ_eq_zero_of_coeff_logLaurentDerivation_eq_zero
      (fun n hn ↦ by simp [← hw, coeff_C, show n ≠ 0 by omega]) hk
  refine mem_range_logLaurentToPolynomial_iff.mpr ⟨?_, (p.coeff 1).coeff 0, ?_⟩
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun N hN ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hN
    exact hp (by omega)
  · have h₁ : (logLaurentDerivation R p).coeff 1 = 0 := by simp [← hw]
    rw [coeff_logLaurentDerivation, hp le_rfl, mul_zero, add_zero] at h₁
    exact (LaurentSeries.derivative_eq_zero_iff_eq_single (R := R)).mp h₁

variable [Module ℚ R]

/-- **Integration by parts in the logarithm.** With `F` the termwise integral of `f` and `a` the
residue of `f`, the differential of `F Lⁿ + (a / (n + 1)) Lⁿ⁺¹` is `f Lⁿ` plus the lower-degree
term `n X⁻¹ F Lⁿ⁻¹`. -/
private theorem logLaurentDerivation_monomial_primitive (n : ℕ) (f : R⸨X⸩) :
    logLaurentDerivation R (monomial n (laurentSeriesPrimitive R f) +
        monomial (n + 1) (single 0 (((n : ℚ) + 1)⁻¹ • f.coeff (-1)))) =
      monomial n f + monomial (n - 1) (single (-1) (n : R) * laurentSeriesPrimitive R f) := by
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  -- The residue term: `(n + 1) X⁻¹ · (a / (n + 1)) = a X⁻¹`.
  have hres : single (-1) (((n + 1 : ℕ) : R)) * single 0 (((n : ℚ) + 1)⁻¹ • f.coeff (-1)) =
      single (-1) (f.coeff (-1)) := by
    rw [single_mul_single, add_zero, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      Nat.cast_succ, mul_inv_cancel₀ hn, one_smul]
  rw [map_add, logLaurentDerivation_monomial, logLaurentDerivation_monomial,
    derivative_laurentSeriesPrimitive, Nat.add_sub_cancel, hres,
    show LaurentSeries.derivative R (single 0 (((n : ℚ) + 1)⁻¹ • f.coeff (-1))) = 0 by simp,
    monomial_zero_right, zero_add, map_sub]
  abel

/-- **Every differential has a primitive.** Over a `ℚ`-algebra, the differential of polynomials in
the logarithm is surjective: every `w dX` with `w ∈ R⸨X⸩[L]` is `dF` for some `F ∈ R⸨X⸩[L]`. -/
theorem logLaurentDerivation_surjective :
    Function.Surjective (logLaurentDerivation R) := by
  -- Monomials `f Lⁿ` have primitives, by induction on `n` using integration by parts.
  have hmono (n : ℕ) : ∀ f : R⸨X⸩, ∃ q, logLaurentDerivation R q = monomial n f := by
    induction n with
    | zero =>
      intro f
      refine ⟨_, (logLaurentDerivation_monomial_primitive 0 f).trans ?_⟩
      simp
    | succ n ih =>
      intro f
      obtain ⟨q, hq⟩ := ih (single (-1) ((n + 1 : ℕ) : R) * laurentSeriesPrimitive R f)
      refine ⟨_ - q, (map_sub _ _ _).trans
        ((congrArg₂ (· - ·) (logLaurentDerivation_monomial_primitive (n + 1) f) hq).trans ?_)⟩
      rw [Nat.add_sub_cancel, add_sub_cancel_right]
  intro w
  induction w using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P, rfl⟩ := hp
    obtain ⟨Q, rfl⟩ := hq
    exact ⟨P + Q, map_add _ _ _⟩
  | monomial n f => exact hmono n f

end Ring

end TauCeti
