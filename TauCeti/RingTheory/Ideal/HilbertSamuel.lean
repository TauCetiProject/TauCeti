/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.Basic.Sign.Defs
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Module.GradedModule.HilbertSerre
import TauCeti.Algebra.Module.GradedModule.Internal
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Polynomial.Eval.IntCast
import TauCeti.RingTheory.Ideal.AssociatedGraded.Module
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.SMulTop
import TauCeti.RingTheory.Length.Support
import TauCeti.RingTheory.LocalRing.Quotient
import TauCeti.RingTheory.LocalRing.SystemOfParameters
import TauCeti.RingTheory.Polynomial.HilbertPoly
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The Hilbert–Samuel series, polynomial, and multiplicity

For a finitely generated ideal `I` with `M / IM` of finite length, the series of cumulative
lengths `ℓ(M / I ^ (n + 1) M)` becomes the series of graded lengths after multiplication by
`1 - X` (`Ideal.hilbertSamuelSeries_mul_one_sub_X`), with the inverse formula
`Ideal.hilbertSamuelSeries_eq_adicGradedLengthSeries_mul_invOneSubPow`.

Applying Hilbert–Serre (`TauCeti.GradedModule.exists_hilbertSeries_mul_one_sub_X_pow`) to the
associated graded module `gr_I(M)` (`Ideal.AssociatedGradedModule`) shows that whenever `M / IM` is
finite over `R` and `I` has `e` generators, the `ENat.toNat`-truncated graded length series
`Ideal.adicGradedLengthSeries` times `(1 - X) ^ e` is an integer polynomial
(`Ideal.exists_adicGradedLengthSeries_mul_one_sub_X_pow`). Since `Ideal.adicGradedLengthSeries`
uses `ENat.toNat`, infinite-length graded pieces contribute `0`; when `M / IM` has finite length
(`IsFiniteLength R (M ⧸ I • ⊤)`), every graded piece `I ^ n M / I ^ (n + 1) M` also has finite
length (`Ideal.isFiniteLength_smul_top_quotient_smul_top`), so this is the genuine graded length
series. Together with finite generation of `I`, this supplies the **Hilbert–Samuel polynomial**
`Ideal.hilbertSamuelPoly I M : ℚ[X]`, of degree at most `e`, taking integer values at all
integers (`Ideal.exists_int_eval_hilbertSamuelPoly`), and strictly positive at infinity whenever
`M / IM` is nontrivial (`Ideal.hilbertSamuelPoly_ne_zero`,
`Ideal.leadingCoeff_hilbertSamuelPoly_pos`).

The normalized multiplicity `Ideal.hilbertSamuelMult I M d := d! * coeff_d(P_I(M))` is a
nonnegative integer whenever `natDegree (P_I(M)) ≤ d` (`Ideal.exists_natCast_hilbertSamuelMult`),
proved via iterated forward differences, and is additive along a short exact sequence
`0 → M₁ → M₂ → M₃ → 0` of finite modules over a noetherian ring whenever `M₂ / IM₂` has finite
length and `natDegree (P_I(M₂)) ≤ d`, by the Artin–Rees lemma
(`Ideal.hilbertSamuelMult_eq_add_of_exact`), without any local-ring hypothesis.

Over a noetherian local ring `(R, 𝔪)` with `M` finite and `M / IM` of finite length, the degree of
`P_I(M)` is bounded above by any `d ≥ Module.supportDim R M`
(`Ideal.degree_hilbertSamuelPoly_le_of_supportDim_le`), and equals `Module.supportDim R M` whenever
`I ≤ 𝔪` and `M` is nontrivial (`Ideal.natDegree_hilbertSamuelPoly_eq_of_supportDim_eq`). This yields
the `Module.supportDim`-indexed vanishing, nonnegativity, top-degree positivity, integrality, and
exact-sequence additivity theorems for `Ideal.hilbertSamuelMult`.

## Main definitions

* `Ideal.hilbertSamuelSeries`: the cumulative length generating series `∑ ℓ(M / I^(n+1) M) Xⁿ`.
* `Ideal.adicGradedLengthSeries`: the graded length generating series `∑ ℓ(Iⁿ M / I^(n+1) M) Xⁿ`.
* `Ideal.hilbertSamuelPoly`: the Hilbert–Samuel polynomial `P_I(M) : ℚ[X]`.
* `Ideal.hilbertSamuelMult`: the normalized multiplicity `e_I^d(M) = d! * coeff_d(P_I(M))`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Chapter 11.
* The Stacks Project, [Tag 00K1](https://stacks.math.columbia.edu/tag/00K1) and
  [Tag 00K8](https://stacks.math.columbia.edu/tag/00K8).
-/

public section

open Filter PowerSeries
open scoped Polynomial

namespace Ideal

section Series

variable {R : Type*} [CommRing R] (I : Ideal R)
variable (M : Type*) [AddCommGroup M] [Module R M]
variable (S : Type*) [Semiring S]

/-- The series whose coefficient at `n` is the length of `M / I ^ (n + 1) M`.
As for `ENat.toNat`, infinite lengths contribute zero. -/
noncomputable def hilbertSamuelSeries : PowerSeries S :=
  PowerSeries.mk fun n ↦ (Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat

/-- The degree-`n` coefficient of the Hilbert–Samuel series is the corresponding quotient
length, with an infinite length contributing zero. -/
@[simp] theorem coeff_hilbertSamuelSeries (n : ℕ) :
    coeff n (I.hilbertSamuelSeries M S) =
      (Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat := coeff_mk _ _

/-- The series of lengths of the graded pieces `I ^ n M / I ^ (n + 1) M` of the `I`-adic
filtration. Infinite lengths contribute zero. -/
noncomputable def adicGradedLengthSeries : PowerSeries S :=
  PowerSeries.mk fun n ↦ (Module.length R (↥(I ^ n • (⊤ : Submodule R M)) ⧸
    (I • ⊤ : Submodule R ↥(I ^ n • (⊤ : Submodule R M))))).toNat

/-- The degree-`n` coefficient of the graded length series is the length of the corresponding
graded piece, with an infinite length contributing zero. -/
@[simp] theorem coeff_adicGradedLengthSeries (n : ℕ) :
    coeff n (I.adicGradedLengthSeries M S) =
      (Module.length R (↥(I ^ n • (⊤ : Submodule R M)) ⧸
        (I • ⊤ : Submodule R ↥(I ^ n • (⊤ : Submodule R M))))).toNat := coeff_mk _ _

variable {M} (S : Type*) [CommRing S]

/-- Multiplication by `1 - X` converts the cumulative Hilbert–Samuel length series into the
graded length series when `I` is finitely generated and `M / IM` has finite length. -/
theorem hilbertSamuelSeries_mul_one_sub_X (hI : I.FG)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    I.hilbertSamuelSeries M S * (1 - X) = I.adicGradedLengthSeries M S := by
  let a (d : ℤ) : S :=
    (Module.length R (M ⧸ (I ^ (d + 1).toNat • (⊤ : Submodule R M)))).toNat
  let c (d : ℤ) : S := if 0 ≤ d then coeff d.toNat (I.adicGradedLengthSeries M S) else 0
  have ha : mk (fun n : ℕ ↦ a n) = I.hilbertSamuelSeries M S := by
    ext n
    simp [a]
  have hc : mk (fun n : ℕ ↦ c n) = I.adicGradedLengthSeries M S := by
    ext n
    simp [c]
  have hstep (d : ℤ) : 0 + a (d + 1) = a d + c (d + 1) := by
    by_cases hd : 0 ≤ d + 1
    · let n := (d + 1).toNat
      have hs : (d + 1 + 1).toNat = n + 1 := by omega
      have hgraded := Module.length_ne_top_iff.mpr
        (I.isFiniteLength_smul_top_quotient_smul_top (J := I ^ n) hI.pow hM)
      have htrunc := Module.length_ne_top_iff.mpr
        (I.isFiniteLength_quotient_pow_smul_top hI hM n)
      simp only [a, c, ite_eq_left hd, zero_add, coeff_adicGradedLengthSeries]
      rw [hs, I.length_quotient_pow_succ_smul_top, ENat.toNat_add hgraded htrunc, Nat.cast_add,
        add_comm]
    · have h₀ : (d + 1).toNat = 0 := by omega
      have h₁ : (d + 1 + 1).toNat = 0 := by omega
      simp only [a, c, ite_eq_right hd, zero_add, add_zero]
      rw [h₀, h₁]
  have hb : (mk (fun _ ↦ 0) : PowerSeries S) = 0 := by
    ext n
    rw [coeff_mk, map_zero]
  have hzero : a (0 - 1) = 0 := by simp [a]
  simpa only [zero_add, ha, hb, hc, mul_zero, sub_zero] using
    (mk_mul_one_sub_X_eq (d₀ := 0) (b := fun _ ↦ 0) hstep hzero rfl)

/-- For finitely generated `I` with `M / IM` of finite length, the cumulative length series
is the adic graded length series divided by `1 - X`. -/
theorem hilbertSamuelSeries_eq_adicGradedLengthSeries_mul_invOneSubPow (hI : I.FG)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    I.hilbertSamuelSeries M S = I.adicGradedLengthSeries M S * invOneSubPow S 1 := by
  have hinv : (invOneSubPow S 1).inv = 1 - X := by
    simpa only [pow_one] using invOneSubPow_inv_eq_one_sub_pow S 1
  rw [← I.hilbertSamuelSeries_mul_one_sub_X S hI hM, mul_assoc, ← hinv, Units.inv_val, mul_one]

variable {S} in
/-- For finitely generated `I` with `M / IM` of finite length, if the graded length series
has numerator `q` and denominator `(1 - X) ^ e`, the Hilbert–Samuel series has the same
numerator and one extra factor of `1 - X` in its denominator. -/
theorem hilbertSamuelSeries_eq_mul_invOneSubPow (hI : I.FG)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    {q : S[X]} {e : ℕ} (h : I.adicGradedLengthSeries M S * (1 - X) ^ e = q.toPowerSeries) :
    I.hilbertSamuelSeries M S = q * invOneSubPow S (e + 1) := by
  have hmul : I.hilbertSamuelSeries M S * (1 - X) ^ (e + 1) = q.toPowerSeries := by
    rw [pow_succ', ← mul_assoc, I.hilbertSamuelSeries_mul_one_sub_X S hI hM, h]
  rw [← hmul, mul_assoc, ← invOneSubPow_inv_eq_one_sub_pow, Units.inv_val, mul_one]

/-- For finitely generated `I` with `M / IM` of finite length, if the graded length series
has numerator `q` and denominator `(1 - X) ^ e`, then `q.hilbertPoly (e + 1)` eventually
gives the lengths of `M / I ^ (n + 1) M`. -/
theorem eventually_eval_hilbertPoly_eq_of_adicGradedLengthSeries (hI : I.FG)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    {q : ℚ[X]} {e : ℕ} (h : I.adicGradedLengthSeries M ℚ * (1 - X) ^ e = q.toPowerSeries) :
    ∀ᶠ n : ℕ in atTop, (q.hilbertPoly (e + 1)).eval (n : ℚ) =
      (Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat := by
  filter_upwards [eventually_gt_atTop q.natDegree] with n hn
  rw [← Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval _ hn,
    ← I.hilbertSamuelSeries_eq_mul_invOneSubPow hI hM h,
    coeff_hilbertSamuelSeries]

/-- For finitely generated `I` with `M / IM` of finite length, if the graded length series
has numerator `q` and denominator `(1 - X) ^ e`, then a polynomial agrees eventually with
the Hilbert–Samuel lengths exactly when it is `q.hilbertPoly (e + 1)`. -/
theorem eventually_eval_eq_length_iff_eq_hilbertPoly (hI : I.FG)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    {q : ℚ[X]} {e : ℕ} (h : I.adicGradedLengthSeries M ℚ * (1 - X) ^ e = q.toPowerSeries)
    {P : ℚ[X]} :
    (∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) =
      (Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat) ↔
      P = q.hilbertPoly (e + 1) := by
  refine ⟨fun hP ↦ ?_, fun hP ↦ hP ▸
    I.eventually_eval_hilbertPoly_eq_of_adicGradedLengthSeries hI hM h⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hP
  refine Polynomial.eq_hilbertPoly_of_forall_coeff_eq_eval N fun n hn ↦ ?_
  rw [← I.hilbertSamuelSeries_eq_mul_invOneSubPow hI hM h, coeff_hilbertSamuelSeries]
  exact (hN n hn.le).symm

end Series

section Rationality

variable {R : Type*} [CommRing R]

private noncomputable def adicGradedIntGrading (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] : ℤ → Submodule R (I.AssociatedGradedModule M)
  | (n : ℕ) => DirectSum.summand R (I.GradedModulePiece M) n
  | Int.negSucc _ => ⊥

private theorem isInternal_adicGradedIntGrading (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] : DirectSum.IsInternal (adicGradedIntGrading I M) := by
  classical
  have hfib := (DirectSum.isInternal_summand (R := R)
    (M := I.GradedModulePiece M)).iSup_fiber (Nat.cast : ℕ → ℤ)
  convert hfib with j
  cases j with
  | ofNat n =>
    simp only [adicGradedIntGrading, Int.ofNat_eq_natCast, Nat.cast_inj, iSup_iSup_eq_left]
  | negSucc _ =>
    simp [adicGradedIntGrading, eq_comm]

private theorem length_adicGradedIntGrading_nat (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] (n : ℕ) :
    let p := DirectSum.summand R (I.GradedModulePiece M) n
    @Module.length R ↥p _
      (@Submodule.addCommGroup R (I.AssociatedGradedModule M) _ inferInstance inferInstance p)
      inferInstance =
      Module.length R (I.GradedModulePiece M n) := by
  intro p
  have hinj : Function.Injective (DirectSum.lof R ℕ (I.GradedModulePiece M) n) := fun x y h ↦
    DirectSum.of_injective n (by simpa [DirectSum.lof_eq_of] using h)
  let e : I.GradedModulePiece M n ≃ₗ[R] ↥p :=
    (LinearEquiv.ofInjective _ hinj).trans
      (LinearEquiv.ofEq _ _ (DirectSum.summand_def (R := R) _ n).symm)
  let : AddCommGroup ↥p :=
    @Submodule.addCommGroup R (I.AssociatedGradedModule M) _ inferInstance inferInstance p
  exact e.length_eq.symm

private noncomputable def aevalGradedGenerators {σ : Type*} (I : Ideal R) (a : σ → R)
    (ha : ∀ i, a i ∈ I) : MvPolynomial σ R →ₐ[R] I.AssociatedGraded :=
  MvPolynomial.aeval fun i ↦ AssociatedGraded.mk I 1 ⟨a i, by rw [pow_one]; exact ha i⟩

private theorem aevalGradedGenerators_surjective {σ : Type*} (I : Ideal R) {a : σ → R}
    (ha : ∀ i, a i ∈ I) (hgen : I ≤ Ideal.span (Set.range a)) :
    Function.Surjective (aevalGradedGenerators I a ha) := by
  have hcomp : ∀ p : MvPolynomial σ R,
      AssociatedGraded.mvPolynomialHom I ha (MvPolynomial.map (Ideal.Quotient.mk I) p) =
        aevalGradedGenerators I a ha p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
      simp [aevalGradedGenerators, AssociatedGraded.algebraMap_quotient_mk]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      simp [aevalGradedGenerators, map_mul, hp, AssociatedGraded.mvPolynomialHom_X]
  intro y
  obtain ⟨q, rfl⟩ := AssociatedGraded.mvPolynomialHom_surjective ha hgen y
  obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective q
  exact ⟨p, (hcomp p).symm⟩

private theorem aevalGradedGenerators_smul_mem {σ : Type*} (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] {a : σ → R} (ha : ∀ i, a i ∈ I) :
    let φ := aevalGradedGenerators I a ha
    let : Module (MvPolynomial σ R) (I.AssociatedGradedModule M) :=
      Module.compHom (I.AssociatedGradedModule M) φ.toRingHom
    ∀ (i : ℕ) (j : ℤ) (p : MvPolynomial σ R),
      p ∈ MvPolynomial.homogeneousSubmodule σ R i →
        ∀ m ∈ adicGradedIntGrading I M j, p • m ∈ adicGradedIntGrading I M (j + i) := by
  intro φ _ i j p hp m hm
  have hf : ∀ (s : σ) (d : ℤ) (x : I.AssociatedGradedModule M),
      x ∈ adicGradedIntGrading I M d →
        (AssociatedGraded.mk I 1 ⟨a s, by rw [pow_one]; exact ha s⟩) • x ∈
          adicGradedIntGrading I M (d + 1) := by
    intro s d x hx
    cases d with
    | ofNat n =>
      obtain ⟨q, rfl⟩ := DirectSum.mem_summand.mp hx
      rw [show (Int.ofNat n : ℤ) + 1 = (((1 : ℕ) +ᵥ n : ℕ) : ℤ) from by simp [Nat.add_comm],
        AssociatedGraded.mk_apply, DirectSum.Gmodule.of_smul_of]
      exact DirectSum.of_mem_summand _ _
    | negSucc _ =>
      simp only [adicGradedIntGrading, Submodule.mem_bot] at hx
      simp [hx]
  have hp_hom : p.IsHomogeneous i := (MvPolynomial.mem_homogeneousSubmodule i p).mp hp
  have hsm : (MvPolynomial.aeval (fun s ↦
      AssociatedGraded.mk I 1 ⟨a s, by rw [pow_one]; exact ha s⟩) p) • m ∈
      adicGradedIntGrading I M (j + i) := by
    simpa using hp_hom.aeval_smul_mem (A := R) (B := I.AssociatedGraded)
      (r := (1 : ℤ)) hf hm
  exact hsm

/-- **Rationality of the adic graded length series.** If `I` is generated by a finite family
`a : σ → R` and `M / IM` is a finite `R`-module, then the generating series of graded-piece lengths
multiplied by `(1 - X) ^ Fintype.card σ` is an integer polynomial. Infinite-length pieces
contribute `0` via `ENat.toNat`. -/
theorem exists_adicGradedLengthSeries_mul_one_sub_X_pow {σ : Type*} [Fintype σ] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] {a : σ → R} (ha : ∀ i, a i ∈ I)
    (hgen : I ≤ Ideal.span (Set.range a)) [Module.Finite R (M ⧸ (I • (⊤ : Submodule R M)))] :
    ∃ h : ℤ[X], I.adicGradedLengthSeries M ℤ * (1 - X) ^ Fintype.card σ = h.toPowerSeries := by
  let φ := aevalGradedGenerators I a ha
  let : Module (MvPolynomial σ R) (I.AssociatedGradedModule M) :=
    Module.compHom (I.AssociatedGradedModule M) φ.toRingHom
  have : IsScalarTower R (MvPolynomial σ R) (I.AssociatedGradedModule M) :=
    ⟨fun r p m ↦ by change (φ (r • p)) • m = r • ((φ p) • m); rw [map_smul, smul_assoc]⟩
  let : Algebra (MvPolynomial σ R) I.AssociatedGraded :=
    RingHom.toAlgebra' φ.toRingHom fun r x ↦ mul_comm (φ.toRingHom r) x
  have : IsScalarTower (MvPolynomial σ R) I.AssociatedGraded (I.AssociatedGradedModule M) :=
    ⟨fun p g x ↦ by change (φ p * g) • x = φ p • (g • x); rw [mul_smul]⟩
  have : Module.Finite (MvPolynomial σ R) I.AssociatedGraded :=
    Module.Finite.of_surjective (Algebra.linearMap (MvPolynomial σ R) I.AssociatedGraded)
      (aevalGradedGenerators_surjective I ha hgen)
  have : Module.Finite I.AssociatedGraded (I.AssociatedGradedModule M) :=
    AssociatedGradedModule.moduleFinite_of_quotient
  have : Module.Finite (MvPolynomial σ R) (I.AssociatedGradedModule M) :=
    Module.Finite.trans I.AssociatedGraded (I.AssociatedGradedModule M)
  let ℳ := adicGradedIntGrading I M
  let : DirectSum.Decomposition ℳ := (isInternal_adicGradedIntGrading I M).chooseDecomposition
  have hsmul : ∀ (i : ℕ) (j : ℤ) (p : MvPolynomial σ R),
      p ∈ MvPolynomial.homogeneousSubmodule σ R i →
        ∀ m ∈ ℳ j, p • m ∈ ℳ (j + i) :=
    fun i j p hp m hm ↦ aevalGradedGenerators_smul_mem I M ha i j p hp m hm
  obtain ⟨h, hh⟩ := @TauCeti.GradedModule.exists_hilbertSeries_mul_one_sub_X_pow R _ σ _
    (I.AssociatedGradedModule M) inferInstance inferInstance inferInstance inferInstance
    inferInstance ℳ inferInstance hsmul 0
  refine ⟨h, ?_⟩
  convert hh using 2
  ext n
  have hsub : ℳ (0 + (n : ℤ)) = DirectSum.summand R (I.GradedModulePiece M) n := by
    rw [zero_add]; rfl
  simp only [coeff_adicGradedLengthSeries, coeff_mk]
  have hlen := (length_adicGradedIntGrading_nat I M n).symm
  convert congrArg (fun x : ℕ∞ ↦ (x.toNat : ℤ)) hlen

/-- If `I` is finitely generated and `M / IM` is a finite `R`-module, then the
`ENat.toNat`-truncated graded length series `I.adicGradedLengthSeries M ℤ` is rational with
denominator `(1 - X) ^ e` for some `e : ℕ`. Infinite-length pieces contribute `0` via `ENat.toNat`;
when `M / IM` has finite length (`IsFiniteLength R (M ⧸ I • ⊤)`), this is the genuine graded length
series. -/
theorem exists_adicGradedLengthSeries_mul_one_sub_X_pow_of_fg (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] (hI : I.FG)
    [Module.Finite R (M ⧸ (I • (⊤ : Submodule R M)))] :
    ∃ (e : ℕ) (h : ℤ[X]), I.adicGradedLengthSeries M ℤ * (1 - X) ^ e = h.toPowerSeries := by
  obtain ⟨n, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have ha_mem : ∀ i, a i ∈ I := fun i ↦ ha ▸ Ideal.subset_span ⟨i, rfl⟩
  have hgen : I ≤ Ideal.span (Set.range a) := ha.symm.le
  obtain ⟨h, hh⟩ := I.exists_adicGradedLengthSeries_mul_one_sub_X_pow M ha_mem hgen
  exact ⟨n, h, by simpa [Fintype.card_fin] using hh⟩

private theorem map_adicGradedLengthSeries (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    {S T : Type*} [Semiring S] [Semiring T] (f : S →+* T) :
    PowerSeries.map f (I.adicGradedLengthSeries M S) = I.adicGradedLengthSeries M T := by
  ext n
  simp

/-- Over any commutative ring `S`, if `a : σ → R` generates `I` and `M / IM` is finite over `R`,
the `ENat.toNat`-truncated graded length series `I.adicGradedLengthSeries M S` times
`(1 - X) ^ Fintype.card σ` is a polynomial obtained from `ℤ[X]`. Infinite-length pieces contribute
`0` via `ENat.toNat`; when `M / IM` has finite length (`IsFiniteLength R (M ⧸ I • ⊤)`), this is the
genuine graded length series. -/
theorem exists_adicGradedLengthSeries_mul_one_sub_X_pow_map {σ : Type*} [Fintype σ] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] {a : σ → R} (ha : ∀ i, a i ∈ I)
    (hgen : I ≤ Ideal.span (Set.range a)) [Module.Finite R (M ⧸ (I • (⊤ : Submodule R M)))]
    (S : Type*) [CommRing S] :
    ∃ h : ℤ[X], I.adicGradedLengthSeries M S * (1 - X) ^ Fintype.card σ =
      (h.map (Int.castRingHom S)).toPowerSeries := by
  obtain ⟨h, hh⟩ := I.exists_adicGradedLengthSeries_mul_one_sub_X_pow M ha hgen
  refine ⟨h, ?_⟩
  have hmap := congrArg (PowerSeries.map (Int.castRingHom S)) hh
  simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X,
    map_adicGradedLengthSeries] at hmap
  rwa [← Polynomial.polynomial_map_coe] at hmap

end Rationality

section Polynomial

variable {R : Type*} [CommRing R]

/-- **Existence of the Hilbert–Samuel polynomial.** For any commutative ring `R`, any finitely
generated ideal `I`, and any `R`-module `M` such that `M / IM` has finite length, there exists a
rational polynomial `P : ℚ[X]` agreeing with `n ↦ ℓ_R(M / I ^ (n + 1) M)` for all sufficiently
large `n`. -/
theorem exists_hilbertSamuelPolynomial (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    (hI : I.FG) (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    ∃ P : ℚ[X], ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) =
      (Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat := by
  have : Module.Finite R (M ⧸ (I • (⊤ : Submodule R M))) :=
    Module.finite_def.mpr ((isFiniteLength_iff_isNoetherian_isArtinian.mp hM).1.noetherian ⊤)
  obtain ⟨e, h, hh⟩ := I.exists_adicGradedLengthSeries_mul_one_sub_X_pow_of_fg M hI
  have hhQ : I.adicGradedLengthSeries M ℚ * (1 - X) ^ e =
      (h.map (Int.castRingHom ℚ)).toPowerSeries := by
    have hmap := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hh
    simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X,
      map_adicGradedLengthSeries] at hmap
    rwa [← Polynomial.polynomial_map_coe] at hmap
  exact ⟨(h.map (Int.castRingHom ℚ)).hilbertPoly (e + 1),
    I.eventually_eval_hilbertPoly_eq_of_adicGradedLengthSeries hI hM hhQ⟩

/-- The **Hilbert–Samuel polynomial** of `M` with respect to `I`: the unique rational polynomial
agreeing with `n ↦ ℓ_R(M / I ^ (n + 1) M)` for all sufficiently large `n : ℕ` when `I` is
finitely generated and `M / IM` has finite length, and `0` otherwise. -/
noncomputable def hilbertSamuelPoly (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    ℚ[X] := by
  classical
  exact if h : I.FG ∧ IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))) then
    Classical.choose (exists_hilbertSamuelPolynomial I M h.1 h.2)
  else 0

/-- For finitely generated `I` with `M / IM` of finite length, `I.hilbertSamuelPoly M` evaluates
to `ℓ_R(M / I ^ (n + 1) M)` for all sufficiently large `n`. -/
theorem eventually_eval_hilbertSamuelPoly_eq_length {I : Ideal R} {M : Type*} [AddCommGroup M]
    [Module R M] (hI : I.FG) (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    ∀ᶠ n : ℕ in atTop, (I.hilbertSamuelPoly M).eval (n : ℚ) =
      (Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat := by
  classical
  rw [hilbertSamuelPoly, dite_eq_left ⟨hI, hM⟩]
  exact Classical.choose_spec (exists_hilbertSamuelPolynomial I M hI hM)

/-- Uniqueness of the Hilbert–Samuel polynomial: any rational polynomial that agrees eventually with
`n ↦ ℓ_R(M / I ^ (n + 1) M)` equals `I.hilbertSamuelPoly M`. -/
theorem eq_hilbertSamuelPoly_of_eventually_eval_eq {I : Ideal R} {M : Type*} [AddCommGroup M]
    [Module R M] (hI : I.FG) (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    {P : ℚ[X]} (hP : ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) =
      (Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat) :
    P = I.hilbertSamuelPoly M := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hP
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (I.eventually_eval_hilbertSamuelPoly_eq_length hI hM)
  refine Polynomial.eq_of_forall_ge_intCast_eval_eq (N := max N₁ N₂) fun d hd ↦ ?_
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, d = n := ⟨d.toNat, by omega⟩
  have hn1 : N₁ ≤ n := by omega
  have hn2 : N₂ ≤ n := by omega
  exact (hN₁ n hn1).trans (hN₂ n hn2).symm

/-- When the graded length series has numerator `q` and denominator `(1 - X) ^ e`, the
Hilbert–Samuel polynomial equals `q.hilbertPoly (e + 1)`. -/
theorem hilbertSamuelPoly_eq_hilbertPoly_of_adicGradedLengthSeries {I : Ideal R} {M : Type*}
    [AddCommGroup M] [Module R M] (hI : I.FG)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    {q : ℚ[X]} {e : ℕ} (h : I.adicGradedLengthSeries M ℚ * (1 - X) ^ e = q.toPowerSeries) :
    I.hilbertSamuelPoly M = q.hilbertPoly (e + 1) :=
  ((I.eventually_eval_eq_length_iff_eq_hilbertPoly hI hM h).mp
    (I.eventually_eval_hilbertSamuelPoly_eq_length hI hM))

/-- If `I` is generated by `e = Fintype.card σ` elements and `M / IM` has finite length, then
the Hilbert–Samuel polynomial has degree at most `e`. -/
theorem degree_hilbertSamuelPoly_le {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    {σ : Type*} [Fintype σ] {a : σ → R} (ha : ∀ i, a i ∈ I)
    (hgen : I ≤ Ideal.span (Set.range a))
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    (I.hilbertSamuelPoly M).degree ≤ (Fintype.card σ : WithBot ℕ) := by
  classical
  have hI : I.FG := ⟨Finset.univ.image a, by
    simpa [Finset.coe_image] using le_antisymm (Ideal.span_le.mpr (Set.range_subset_iff.mpr ha))
      hgen⟩
  have : Module.Finite R (M ⧸ (I • (⊤ : Submodule R M))) :=
    Module.finite_def.mpr ((isFiniteLength_iff_isNoetherian_isArtinian.mp hM).1.noetherian ⊤)
  obtain ⟨h, hh⟩ := I.exists_adicGradedLengthSeries_mul_one_sub_X_pow_map M ha hgen ℚ
  rw [I.hilbertSamuelPoly_eq_hilbertPoly_of_adicGradedLengthSeries hI hM hh]
  exact Order.le_of_lt_succ (Polynomial.degree_hilbertPoly_lt _ _)

/-- If `I` is generated by `e = Fintype.card σ` elements and `M / IM` has finite length, then
the Hilbert–Samuel polynomial has `natDegree ≤ e`. -/
theorem natDegree_hilbertSamuelPoly_le {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    {σ : Type*} [Fintype σ] {a : σ → R} (ha : ∀ i, a i ∈ I)
    (hgen : I ≤ Ideal.span (Set.range a))
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    (I.hilbertSamuelPoly M).natDegree ≤ Fintype.card σ := by
  by_cases h0 : I.hilbertSamuelPoly M = 0
  · simp [h0]
  · have hdeg := degree_hilbertSamuelPoly_le ha hgen hM
    rwa [Polynomial.degree_eq_natDegree h0, Nat.cast_le] at hdeg

/-- The Hilbert–Samuel polynomial takes integer values at every integer. -/
theorem exists_int_eval_hilbertSamuelPoly (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    (z : ℤ) : ∃ m : ℤ, (I.hilbertSamuelPoly M).eval (z : ℚ) = m := by
  classical
  by_cases h : I.FG ∧ IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))
  · have : Module.Finite R (M ⧸ (I • (⊤ : Submodule R M))) :=
      Module.finite_def.mpr ((isFiniteLength_iff_isNoetherian_isArtinian.mp h.2).1.noetherian ⊤)
    obtain ⟨e, hq, hh⟩ := I.exists_adicGradedLengthSeries_mul_one_sub_X_pow_of_fg M h.1
    have hhQ : I.adicGradedLengthSeries M ℚ * (1 - X) ^ e =
        (hq.map (Int.castRingHom ℚ)).toPowerSeries := by
      have hmap := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hh
      simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X,
        map_adicGradedLengthSeries] at hmap
      rwa [← Polynomial.polynomial_map_coe] at hmap
    rw [I.hilbertSamuelPoly_eq_hilbertPoly_of_adicGradedLengthSeries h.1 h.2 hhQ]
    exact Polynomial.exists_int_eval_hilbertPoly_map_intCast hq (e + 1) z
  · exact ⟨0, by simp [hilbertSamuelPoly, h]⟩

/-- The Hilbert–Samuel polynomial is invariant under linear equivalence. -/
theorem hilbertSamuelPoly_congr (I : Ideal R) {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    I.hilbertSamuelPoly M = I.hilbertSamuelPoly N := by
  classical
  have hfin : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))) ↔
      IsFiniteLength R (N ⧸ (I • (⊤ : Submodule R N))) := by
    rw [← Module.length_ne_top_iff, ← Module.length_ne_top_iff,
      TauCeti.length_quotient_smul_top_congr e I]
  by_cases hI : I.FG
  · by_cases hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))
    · have hN := hfin.mp hM
      refine I.eq_hilbertSamuelPoly_of_eventually_eval_eq hI hN ?_
      filter_upwards [I.eventually_eval_hilbertSamuelPoly_eq_length hI hM] with n hn
      rwa [← TauCeti.length_quotient_smul_top_congr e (I ^ (n + 1))]
    · have hN : ¬ IsFiniteLength R (N ⧸ (I • (⊤ : Submodule R N))) := fun h' ↦ hM (hfin.mpr h')
      simp [hilbertSamuelPoly, hM, hN]
  · simp [hilbertSamuelPoly, hI]

/-- If `M / IM` is subsingleton, the Hilbert–Samuel polynomial vanishes. -/
theorem hilbertSamuelPoly_of_subsingleton (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    [Subsingleton (M ⧸ (I • (⊤ : Submodule R M)))] :
    I.hilbertSamuelPoly M = 0 := by
  classical
  by_cases hI : I.FG
  · have hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))) :=
      Module.length_ne_top_iff.mp (by simp)
    have hsmul : I • (⊤ : Submodule R M) = ⊤ := Submodule.Quotient.subsingleton_iff.mp inferInstance
    have hpow (n : ℕ) : I ^ n • (⊤ : Submodule R M) = ⊤ := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Submodule.mul_smul, ih, hsmul]
    symm
    refine I.eq_hilbertSamuelPoly_of_eventually_eval_eq hI hM ?_
    filter_upwards with n
    simp [hpow (n + 1)]
  · simp [hilbertSamuelPoly, hI]

/-- For `I = ⊤`, the Hilbert–Samuel polynomial is `0`. -/
@[simp]
theorem hilbertSamuelPoly_top (M : Type*) [AddCommGroup M] [Module R M] :
    (⊤ : Ideal R).hilbertSamuelPoly M = 0 := by
  have : Subsingleton (M ⧸ ((⊤ : Ideal R) • (⊤ : Submodule R M))) :=
    Submodule.Quotient.subsingleton_iff.mpr (by simp)
  exact hilbertSamuelPoly_of_subsingleton ⊤ M

/-- For `I = ⊥` and a module `M` of finite length, the Hilbert–Samuel polynomial is the constant
`ℓ_R(M)`. -/
theorem hilbertSamuelPoly_bot {M : Type*} [AddCommGroup M] [Module R M] (hM : IsFiniteLength R M) :
    (⊥ : Ideal R).hilbertSamuelPoly M = Polynomial.C ((Module.length R M).toNat : ℚ) := by
  have hbot : (⊥ : Ideal R) • (⊤ : Submodule R M) = ⊥ := by simp
  have hM' : IsFiniteLength R (M ⧸ ((⊥ : Ideal R) • (⊤ : Submodule R M))) := by
    rw [← Module.length_ne_top_iff, (Submodule.quotEquivOfEqBot _ hbot).length_eq]
    exact Module.length_ne_top_iff.mpr hM
  symm
  refine (⊥ : Ideal R).eq_hilbertSamuelPoly_of_eventually_eval_eq Submodule.fg_bot hM' ?_
  filter_upwards with n
  have hpow : (⊥ : Ideal R) ^ (n + 1) • (⊤ : Submodule R M) = ⊥ := by
    rw [← Submodule.zero_eq_bot, zero_pow (Nat.succ_ne_zero n), zero_smul, Submodule.zero_eq_bot]
  rw [Polynomial.eval_C, (Submodule.quotEquivOfEqBot _ hpow).length_eq]

/-- The leading coefficient of the Hilbert–Samuel polynomial is nonnegative. -/
theorem leadingCoeff_hilbertSamuelPoly_nonneg (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] : 0 ≤ (I.hilbertSamuelPoly M).leadingCoeff := by
  classical
  by_cases h : I.FG ∧ IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))
  · obtain ⟨B, hB⟩ := Polynomial.exists_sign_atTop (I.hilbertSamuelPoly M)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (I.eventually_eval_hilbertSamuelPoly_eq_length h.1 h.2)
    obtain ⟨n, hnB, hnN⟩ : ∃ n : ℕ, B < n ∧ N ≤ n :=
      ⟨max N (Nat.floor (max B 0) + 1),
        (Nat.lt_floor_add_one (max B 0)).trans_le' (le_max_left _ _) |>.trans_le
          (by exact_mod_cast le_max_right N _),
        le_max_left _ _⟩
    have hpos : 0 ≤ (I.hilbertSamuelPoly M).eval (n : ℚ) := by
      rw [hN n hnN]
      exact Nat.cast_nonneg _
    have hsign := hB n hnB
    by_contra! hlt
    rw [sign_neg hlt] at hsign
    exact absurd (sign_eq_neg_one_iff.mp hsign) (not_lt.mpr hpos)
  · simp [hilbertSamuelPoly, h]

/-- If `I` is finitely generated, `M / IM` is finite length and nontrivial, then
`I.hilbertSamuelPoly M ≠ 0`. -/
theorem hilbertSamuelPoly_ne_zero {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    (hI : I.FG) (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    [Nontrivial (M ⧸ (I • (⊤ : Submodule R M)))] :
    I.hilbertSamuelPoly M ≠ 0 := by
  intro h0
  obtain ⟨N, hN⟩ := eventually_atTop.mp (I.eventually_eval_hilbertSamuelPoly_eq_length hI hM)
  have hlen := hN N le_rfl
  rw [h0, Polynomial.eval_zero, eq_comm, Nat.cast_eq_zero,
    ENat.toNat_eq_zero] at hlen
  rcases hlen with hzero | htop
  · have hle : Module.length R (M ⧸ (I • (⊤ : Submodule R M))) ≤
        Module.length R (M ⧸ (I ^ (N + 1) • (⊤ : Submodule R M))) :=
      TauCeti.length_quotient_anti (Submodule.smul_mono (Ideal.pow_le_self (Nat.succ_ne_zero N))
        le_rfl)
    rw [hzero, nonpos_iff_eq_zero, Module.length_eq_zero_iff] at hle
    exact not_subsingleton _ hle
  · exact Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI hM (N + 1)) htop

/-- If `I` is finitely generated and `M / IM` has finite length and is nontrivial, then the
leading coefficient of `I.hilbertSamuelPoly M` is strictly positive. -/
theorem leadingCoeff_hilbertSamuelPoly_pos {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    (hI : I.FG) (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    [Nontrivial (M ⧸ (I • (⊤ : Submodule R M)))] :
    0 < (I.hilbertSamuelPoly M).leadingCoeff :=
  lt_of_le_of_ne (leadingCoeff_hilbertSamuelPoly_nonneg I M)
    (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr (I.hilbertSamuelPoly_ne_zero hI hM)))

/-- By Nakayama's lemma, if `I` lies in the Jacobson radical of `R`, `M` is finitely generated and
nontrivial, and `M / IM` has finite length, then `I.hilbertSamuelPoly M ≠ 0`. -/
theorem hilbertSamuelPoly_ne_zero_of_le_jacobson {I : Ideal R} {M : Type*} [AddCommGroup M]
    [Module R M] (hI : I.FG) (hI_le : I ≤ Ring.jacobson R)
    [Module.Finite R M] [Nontrivial M]
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    I.hilbertSamuelPoly M ≠ 0 := by
  have : Nontrivial (M ⧸ (I • (⊤ : Submodule R M))) := by
    refine Submodule.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
    have hbot : (⊤ : Submodule R M) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson I ⊤ Module.Finite.fg_top htop.symm.le hI_le
    exact top_ne_bot hbot
  exact I.hilbertSamuelPoly_ne_zero hI hM

end Polynomial

section Multiplicity

variable {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]

/-- The degree-`d` normalized Hilbert–Samuel multiplicity `d! * coeff_d(P_I(M))`.
When `(I.hilbertSamuelPoly M).natDegree ≤ d`, this is a nonnegative integer
(`Ideal.exists_natCast_hilbertSamuelMult`), agreeing with `d! * leadingCoeff(P_I(M))` in the
top degree `d = (I.hilbertSamuelPoly M).natDegree`. -/
noncomputable def hilbertSamuelMult (d : ℕ) : ℚ :=
  (d.factorial : ℚ) * (I.hilbertSamuelPoly M).coeff d

variable {I M}

/-- The normalized Hilbert–Samuel multiplicity is invariant under linear equivalence. -/
theorem hilbertSamuelMult_congr {N : Type*} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (d : ℕ) : I.hilbertSamuelMult M d = I.hilbertSamuelMult N d := by
  simp [hilbertSamuelMult, I.hilbertSamuelPoly_congr e]

variable (I M) in
/-- If `M / IM` is subsingleton, all normalized multiplicities vanish. -/
theorem hilbertSamuelMult_of_subsingleton [Subsingleton (M ⧸ (I • (⊤ : Submodule R M)))]
    (d : ℕ) : I.hilbertSamuelMult M d = 0 := by
  simp [hilbertSamuelMult, hilbertSamuelPoly_of_subsingleton I M]

/-- The normalized multiplicity vanishes in degrees strictly above `natDegree(P_I(M))`. -/
theorem hilbertSamuelMult_eq_zero_of_natDegree_lt {d : ℕ}
    (hd : (I.hilbertSamuelPoly M).natDegree < d) :
    I.hilbertSamuelMult M d = 0 := by
  simp [hilbertSamuelMult, Polynomial.coeff_eq_zero_of_natDegree_lt hd]

/-- In the top degree `d = natDegree(P_I(M))`, the normalized multiplicity equals
`d! * leadingCoeff(P_I(M))`. -/
theorem hilbertSamuelMult_eq_factorial_mul_leadingCoeff {d : ℕ}
    (hd : (I.hilbertSamuelPoly M).natDegree = d) :
    I.hilbertSamuelMult M d = (d.factorial : ℚ) * (I.hilbertSamuelPoly M).leadingCoeff := by
  rw [hilbertSamuelMult, ← hd, Polynomial.coeff_natDegree]

/-- In every degree at least `natDegree(P_I(M))`, the normalized multiplicity is nonnegative. -/
theorem hilbertSamuelMult_nonneg {d : ℕ} (hd : (I.hilbertSamuelPoly M).natDegree ≤ d) :
    0 ≤ I.hilbertSamuelMult M d := by
  rcases eq_or_lt_of_le hd with rfl | hlt
  · rw [hilbertSamuelMult_eq_factorial_mul_leadingCoeff rfl]
    exact mul_nonneg (Nat.cast_nonneg _) (leadingCoeff_hilbertSamuelPoly_nonneg I M)
  · rw [hilbertSamuelMult_eq_zero_of_natDegree_lt hlt]

/-- In the top degree `d = natDegree(P_I(M))`, when `I` is finitely generated and `M / IM` has
finite length and is nontrivial, the normalized multiplicity is strictly positive. -/
theorem hilbertSamuelMult_pos_of_natDegree_eq (hI : I.FG)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    [Nontrivial (M ⧸ (I • (⊤ : Submodule R M)))] {d : ℕ}
    (hd : (I.hilbertSamuelPoly M).natDegree = d) :
    0 < I.hilbertSamuelMult M d := by
  rw [hilbertSamuelMult_eq_factorial_mul_leadingCoeff hd]
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (leadingCoeff_hilbertSamuelPoly_pos hI hM)

private theorem iterate_diff_eq_C_factorial_mul_coeff {A : Type*} [Ring A] :
    ∀ (d : ℕ) (P : A[X]), P.natDegree ≤ d →
      (fun p : A[X] ↦ p.comp (Polynomial.X + 1) - p)^[d] P =
        Polynomial.C ((d.factorial : A) * P.coeff d)
  | 0, P, hdeg => by
    rw [Function.iterate_zero_apply, Nat.factorial_zero, Nat.cast_one, one_mul,
      ← Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)]
  | d + 1, P, hdeg => by
    let Q := P.comp (Polynomial.X + 1) - P
    have hQdeg : Q.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [Polynomial.coeff_sub, Polynomial.coeff_comp_X_add_one P (d + 2) k (by omega)]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hkgt
      · rw [Finset.sum_range_succ]
        have hzero : ∑ i ∈ Finset.range (d + 1), P.coeff i * (i.choose (d + 1) : A) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
        rw [hzero, zero_add, Nat.choose_self, Nat.cast_one, mul_one, sub_self]
      · have hzero : ∑ i ∈ Finset.range (d + 2), P.coeff i * (i.choose k : A) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [Nat.choose_eq_zero_of_lt (by have := Finset.mem_range.mp hi; omega),
              Nat.cast_zero, mul_zero]
        rw [hzero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
    have hQcoeff : Q.coeff d = ((d + 1 : ℕ) : A) * P.coeff (d + 1) := by
      rw [Polynomial.coeff_sub, Polynomial.coeff_comp_X_add_one P (d + 2) d (by omega),
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hlt : ∑ i ∈ Finset.range d, P.coeff i * (i.choose d : A) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
      rw [hlt, zero_add, Nat.choose_self, Nat.cast_one, mul_one,
        Nat.choose_succ_self_right, Nat.cast_comm, add_sub_cancel_left]
    rw [Function.iterate_succ_apply, iterate_diff_eq_C_factorial_mul_coeff d Q hQdeg, hQcoeff,
      ← mul_assoc, ← Nat.cast_mul, mul_comm d.factorial (d + 1), ← Nat.factorial_succ]

private theorem iterate_diff_eval_intCast {d : ℕ} {P : ℚ[X]}
    (hP : ∀ z : ℤ, ∃ m : ℤ, P.eval (z : ℚ) = m) (z : ℤ) :
    ∃ m : ℤ, ((fun p : ℚ[X] ↦ p.comp (Polynomial.X + 1) - p)^[d] P).eval (z : ℚ) = m := by
  induction d generalizing z with
  | zero => exact hP z
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨m₁, hm₁⟩ := ih (z + 1)
    obtain ⟨m₀, hm₀⟩ := ih z
    refine ⟨m₁ - m₀, ?_⟩
    rw [Polynomial.eval_sub, Polynomial.eval_comp_intCast, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, ← Int.cast_one, ← Int.cast_add, hm₁, hm₀, Int.cast_sub]

variable (I M) in
/-- For every `d ≥ natDegree(P_I(M))`, the normalized multiplicity `d! * coeff_d(P_I(M))` is an
integer. -/
theorem exists_int_hilbertSamuelMult {d : ℕ} (hd : (I.hilbertSamuelPoly M).natDegree ≤ d) :
    ∃ m : ℤ, I.hilbertSamuelMult M d = m := by
  obtain ⟨m, hm⟩ := iterate_diff_eval_intCast (d := d)
    (exists_int_eval_hilbertSamuelPoly I M) 0
  rw [iterate_diff_eq_C_factorial_mul_coeff d _ hd, Polynomial.eval_C] at hm
  exact ⟨m, hm⟩

variable (I M) in
/-- **Integrality and nonnegativity of multiplicity.** For every `d ≥ natDegree(P_I(M))`, the
normalized multiplicity `I.hilbertSamuelMult M d` is a natural number. -/
theorem exists_natCast_hilbertSamuelMult {d : ℕ} (hd : (I.hilbertSamuelPoly M).natDegree ≤ d) :
    ∃ m : ℕ, I.hilbertSamuelMult M d = m := by
  obtain ⟨m, hm⟩ := exists_int_hilbertSamuelMult I M hd
  have hm0 : 0 ≤ m := by exact_mod_cast (hm ▸ hilbertSamuelMult_nonneg hd)
  exact ⟨m.toNat, by rw [hm, ← Int.cast_natCast, Int.toNat_of_nonneg hm0]⟩

end Multiplicity

section Exact

variable {R : Type*} [CommRing R]

private theorem isFiniteLength_quotient_smul_top_of_exact [IsNoetherianRing R] (I : Ideal R)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₂]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hM₂ : IsFiniteLength R (M₂ ⧸ (I • (⊤ : Submodule R M₂)))) :
    IsFiniteLength R (M₁ ⧸ (I • (⊤ : Submodule R M₁))) ∧
      IsFiniteLength R (M₃ ⧸ (I • (⊤ : Submodule R M₃))) := by
  have hI : I.FG := IsNoetherian.noetherian I
  have hmapQ_surj : Function.Surjective
      (Submodule.mapQ _ _ g (Submodule.smul_top_le_comap_smul_top I g)) := by
    rintro ⟨y⟩
    obtain ⟨x, rfl⟩ := hg y
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  have hM₃ : IsFiniteLength R (M₃ ⧸ (I • (⊤ : Submodule R M₃))) :=
    hM₂.of_surjective hmapQ_surj
  let N := LinearMap.range f
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul N
  have hcomap : (I ^ (1 + k) • (⊤ : Submodule R M₂)).comap N.subtype ≤
      (I • (⊤ : Submodule R N)) := by
    intro x hx
    have hinf : (x : M₂) ∈ I ^ (1 + k) • (⊤ : Submodule R M₂) ⊓ N := ⟨hx, x.property⟩
    rw [hk (1 + k) (Nat.le_add_left k 1), Nat.add_sub_cancel, pow_one] at hinf
    exact (Submodule.mem_smul_top_iff I N x).mpr (Submodule.smul_mono le_rfl inf_le_right hinf)
  have hfin_pow : Module.length R (M₂ ⧸ (I ^ (1 + k) • (⊤ : Submodule R M₂))) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI hM₂ (1 + k))
  have hfin_map : Module.length R (N.map (I ^ (1 + k) • (⊤ : Submodule R M₂)).mkQ) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_pow
      (Module.length_le_of_injective _ (Submodule.injective_subtype _))
  have hfin_N : Module.length R (↥N ⧸ (I • (⊤ : Submodule R N))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin_map ?_
    rw [TauCeti.length_map_mkQ]
    exact TauCeti.length_quotient_anti hcomap
  refine ⟨Module.length_ne_top_iff.mp ?_, hM₃⟩
  rwa [TauCeti.length_quotient_smul_top_congr (LinearEquiv.ofInjective f hf) I]

private theorem length_quotient_pow_exact_eq (I : Ideal R)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hg : Function.Surjective g) (hex : Function.Exact f g) (m : ℕ) :
    Module.length R (M₂ ⧸ (I ^ m • (⊤ : Submodule R M₂))) =
      Module.length R (↥(LinearMap.range f) ⧸
          (I ^ m • (⊤ : Submodule R M₂)).comap (LinearMap.range f).subtype) +
        Module.length R (M₃ ⧸ (I ^ m • (⊤ : Submodule R M₃))) := by
  let P : Submodule R M₂ := I ^ m • (⊤ : Submodule R M₂)
  let N : Submodule R M₂ := LinearMap.range f
  have hN : N = LinearMap.ker g := hex.linearMap_ker_eq.symm
  have hmap : P.map g = I ^ m • (⊤ : Submodule R M₃) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hg]
  have hker : LinearMap.ker ((I ^ m • (⊤ : Submodule R M₃)).mkQ.comp g) = P ⊔ N := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      ← hmap, Submodule.mem_map, Submodule.mem_sup, hN]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y, hy, x - y, by rw [LinearMap.mem_ker, map_sub, hyx, sub_self], add_sub_cancel _ _⟩
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨y, hy, by rw [map_add, LinearMap.mem_ker.mp hz, add_zero]⟩
  have hsurj : Function.Surjective ((I ^ m • (⊤ : Submodule R M₃)).mkQ.comp g) :=
    (Submodule.mkQ_surjective _).comp hg
  have heq : Module.length R (M₂ ⧸ (P ⊔ N)) =
      Module.length R (M₃ ⧸ (I ^ m • (⊤ : Submodule R M₃))) :=
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective _ hsurj)).length_eq
  rw [TauCeti.length_quotient_eq_length_map_add_length_quotient_sup N P,
    TauCeti.length_map_mkQ N P, heq]

private theorem length_quotient_pow_squeeze_of_exact (I : Ideal R)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (hI : I.FG) (hM₁ : IsFiniteLength R (M₁ ⧸ (I • (⊤ : Submodule R M₁))))
    (hM₂ : IsFiniteLength R (M₂ ⧸ (I • (⊤ : Submodule R M₂))))
    (hM₃ : IsFiniteLength R (M₃ ⧸ (I • (⊤ : Submodule R M₃))))
    {k : ℕ} (hk : ∀ m ≥ k, I ^ m • (⊤ : Submodule R M₂) ⊓ LinearMap.range f =
      I ^ (m - k) • (I ^ k • (⊤ : Submodule R M₂) ⊓ LinearMap.range f))
    {n : ℕ} (hnk : k ≤ n) :
    (Module.length R (M₁ ⧸ (I ^ (n - k + 1) • (⊤ : Submodule R M₁)))).toNat +
        (Module.length R (M₃ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₃)))).toNat ≤
      (Module.length R (M₂ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₂)))).toNat ∧
    (Module.length R (M₂ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₂)))).toNat ≤
      (Module.length R (M₁ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₁)))).toNat +
        (Module.length R (M₃ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₃)))).toNat := by
  let N := LinearMap.range f
  let P := I ^ (n + 1) • (⊤ : Submodule R M₂)
  have heq := length_quotient_pow_exact_eq I hg hex (n + 1)
  have hfin₂ : Module.length R (M₂ ⧸ P) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI hM₂ (n + 1))
  have hfinN : Module.length R (↥N ⧸ P.comap N.subtype) ≠ ⊤ := fun htop ↦
    hfin₂ (by rw [heq, htop, top_add])
  have hfin₃ : Module.length R (M₃ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₃))) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI hM₃ (n + 1))
  have htoNat : (Module.length R (M₂ ⧸ P)).toNat =
      (Module.length R (↥N ⧸ P.comap N.subtype)).toNat +
        (Module.length R (M₃ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₃)))).toNat := by
    rw [heq, ENat.toNat_add hfinN hfin₃]
  have hlow : (Module.length R (M₁ ⧸ (I ^ (n - k + 1) • (⊤ : Submodule R M₁)))).toNat ≤
      (Module.length R (↥N ⧸ P.comap N.subtype)).toNat := by
    have hcomap : P.comap N.subtype ≤ I ^ (n - k + 1) • (⊤ : Submodule R N) := by
      intro x hx
      have hinf : (x : M₂) ∈ I ^ (n + 1) • (⊤ : Submodule R M₂) ⊓ N := ⟨hx, x.property⟩
      rw [hk (n + 1) (by omega), show n + 1 - k = n - k + 1 by omega] at hinf
      exact (Submodule.mem_smul_top_iff _ N x).mpr (Submodule.smul_mono le_rfl inf_le_right hinf)
    rw [TauCeti.length_quotient_smul_top_congr (LinearEquiv.ofInjective f hf) (I ^ (n - k + 1))]
    exact ENat.toNat_le_toNat (TauCeti.length_quotient_anti hcomap) hfinN
  have hupp : (Module.length R (↥N ⧸ P.comap N.subtype)).toNat ≤
      (Module.length R (M₁ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₁)))).toNat := by
    have hfin₁ : Module.length R (M₁ ⧸ (I ^ (n + 1) • (⊤ : Submodule R M₁))) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI hM₁ (n + 1))
    rw [TauCeti.length_quotient_smul_top_congr
      (LinearEquiv.ofInjective f hf) (I ^ (n + 1))] at hfin₁ ⊢
    exact ENat.toNat_le_toNat
      (TauCeti.length_quotient_anti (Submodule.smul_top_le_comap_smul_top (I ^ (n + 1)) N.subtype))
      hfin₁
  exact ⟨htoNat ▸ Nat.add_le_add_right hlow _, htoNat ▸ Nat.add_le_add_right hupp _⟩

private theorem eventually_hilbertSamuelPoly_squeeze_of_exact [IsNoetherianRing R] (I : Ideal R)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₂]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) (hM₂ : IsFiniteLength R (M₂ ⧸ (I • (⊤ : Submodule R M₂)))) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      0 ≤ (I.hilbertSamuelPoly M₁).eval (n : ℚ) ∧
      0 ≤ (I.hilbertSamuelPoly M₃).eval (n : ℚ) ∧
      (I.hilbertSamuelPoly M₁).eval ((n - k : ℕ) : ℚ) +
          (I.hilbertSamuelPoly M₃).eval (n : ℚ) ≤
        (I.hilbertSamuelPoly M₂).eval (n : ℚ) ∧
      (I.hilbertSamuelPoly M₂).eval (n : ℚ) ≤
        (I.hilbertSamuelPoly M₁).eval (n : ℚ) +
          (I.hilbertSamuelPoly M₃).eval (n : ℚ) := by
  have hI : I.FG := IsNoetherian.noetherian I
  obtain ⟨hM₁, hM₃⟩ := isFiniteLength_quotient_smul_top_of_exact I hf hg hM₂
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul (LinearMap.range f)
  refine ⟨k, ?_⟩
  have hev₁ := (eventually_ge_atTop k).and <|
    (eventually_atTop.mp (I.eventually_eval_hilbertSamuelPoly_eq_length hI hM₁)).elim fun B hB ↦
      eventually_atTop.mpr ⟨B + k, fun n hn ↦ hB (n - k) (by omega)⟩
  filter_upwards [hev₁,
    I.eventually_eval_hilbertSamuelPoly_eq_length hI hM₁,
    I.eventually_eval_hilbertSamuelPoly_eq_length hI hM₂,
    I.eventually_eval_hilbertSamuelPoly_eq_length hI hM₃] with n ⟨hnk, hn1k⟩ hn1 hn2 hn3
  obtain ⟨hlow, hupp⟩ := length_quotient_pow_squeeze_of_exact I hf hg hex hI hM₁ hM₂ hM₃ hk hnk
  refine ⟨hn1 ▸ Nat.cast_nonneg _, hn3 ▸ Nat.cast_nonneg _, ?_, ?_⟩
  · rw [hn1k, hn3, hn2]
    exact_mod_cast hlow
  · rw [hn1, hn3, hn2]
    exact_mod_cast hupp

private theorem coeff_comp_X_sub_C {p : ℚ[X]} {d : ℕ} (hd : p.natDegree ≤ d) (c : ℚ) :
    (p.comp (Polynomial.X - Polynomial.C c)).natDegree ≤ d ∧
      (p.comp (Polynomial.X - Polynomial.C c)).coeff d = p.coeff d := by
  have hnat : (p.comp (Polynomial.X - Polynomial.C c)).natDegree = p.natDegree := by
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]
  refine ⟨hnat ▸ hd, ?_⟩
  rcases eq_or_lt_of_le hd with rfl | hlt
  · have h1 : (p.comp (Polynomial.X - Polynomial.C c)).coeff p.natDegree =
        (p.comp (Polynomial.X - Polynomial.C c)).leadingCoeff := by
      rw [← hnat, Polynomial.coeff_natDegree]
    rw [h1, Polynomial.leadingCoeff_comp (by simp),
      (Polynomial.monic_X_sub_C c).leadingCoeff, one_pow, mul_one, Polynomial.coeff_natDegree]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hnat ▸ hlt)]

private theorem degree_comp_X_sub_C (p : ℚ[X]) (c : ℚ) :
    (p.comp (Polynomial.X - Polynomial.C c)).degree = p.degree := by
  have h0 : p.comp (Polynomial.X - Polynomial.C c) = 0 ↔ p = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    have hcomp := congrArg (·.comp (Polynomial.X + Polynomial.C c)) h
    simpa [Polynomial.comp_assoc] using hcomp
  by_cases hp : p = 0
  · simp [hp]
  · have hq : p.comp (Polynomial.X - Polynomial.C c) ≠ 0 := fun h ↦ hp (h0.mp h)
    rw [Polynomial.degree_eq_natDegree hq, Polynomial.degree_eq_natDegree hp,
      Polynomial.natDegree_comp, Polynomial.natDegree_X_sub_C, mul_one]

private theorem leadingCoeff_nonneg_of_eventually_nonneg {p : ℚ[X]}
    (hp : ∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n : ℚ)) : 0 ≤ p.leadingCoeff := by
  obtain ⟨B, hB⟩ := Polynomial.exists_sign_atTop p
  obtain ⟨N, hN⟩ := eventually_atTop.mp hp
  obtain ⟨n, hnB, hnN⟩ : ∃ n : ℕ, B < n ∧ N ≤ n :=
    ⟨max N (Nat.floor (max B 0) + 1),
      (Nat.lt_floor_add_one (max B 0)).trans_le' (le_max_left _ _) |>.trans_le
        (by exact_mod_cast le_max_right N _),
      le_max_left _ _⟩
  have h0 : 0 ≤ p.eval (n : ℚ) := hN n hnN
  have hsign := hB n hnB
  by_contra! hlt
  rw [sign_neg hlt] at hsign
  exact absurd (sign_eq_neg_one_iff.mp hsign) (not_lt.mpr h0)

private theorem coeff_nonneg_of_eventually_nonneg_of_natDegree_le {p : ℚ[X]} {d : ℕ}
    (hd : p.natDegree ≤ d) (hp : ∀ᶠ n : ℕ in atTop, 0 ≤ p.eval (n : ℚ)) : 0 ≤ p.coeff d := by
  rcases eq_or_lt_of_le hd with rfl | hlt
  · rw [Polynomial.coeff_natDegree]
    exact leadingCoeff_nonneg_of_eventually_nonneg hp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private theorem degree_le_max_of_eventually_le {P₁ P₂ P₃ : ℚ[X]}
    (h13 : ∀ᶠ n : ℕ in atTop, P₂.eval (n : ℚ) ≤ P₁.eval (n : ℚ) + P₃.eval (n : ℚ))
    (h2pos : ∀ᶠ n : ℕ in atTop, 0 ≤ P₂.eval (n : ℚ)) :
    P₂.degree ≤ max P₁.degree P₃.degree := by
  by_contra! hlt
  have h13deg : (P₁ + P₃).degree < P₂.degree := (Polynomial.degree_add_le P₁ P₃).trans_lt hlt
  have hP2 : P₂ ≠ 0 := by
    intro h0
    simp [h0] at hlt
  have hDlc : (P₁ + P₃ - P₂).leadingCoeff = -P₂.leadingCoeff := by
    rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt (by simpa using h13deg),
      Polynomial.leadingCoeff_neg]
  have hDnonneg : 0 ≤ (P₁ + P₃ - P₂).leadingCoeff :=
    leadingCoeff_nonneg_of_eventually_nonneg (h13.mono fun n hn ↦ by simp [hn])
  have hP2pos : 0 < P₂.leadingCoeff :=
    lt_of_le_of_ne (leadingCoeff_nonneg_of_eventually_nonneg h2pos)
      (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hP2))
  linarith

private theorem degree_le_of_eventually_le {A B : ℚ[X]}
    (hA : ∀ᶠ n : ℕ in atTop, 0 ≤ A.eval (n : ℚ))
    (hAB : ∀ᶠ n : ℕ in atTop, A.eval (n : ℚ) ≤ B.eval (n : ℚ)) :
    A.degree ≤ B.degree := by
  by_contra! hlt
  have hAne : A ≠ 0 := fun h0 ↦ by simp [h0] at hlt
  have hAlc : 0 < A.leadingCoeff :=
    lt_of_le_of_ne (leadingCoeff_nonneg_of_eventually_nonneg hA)
      (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hAne))
  have hBlc : (B - A).leadingCoeff = -A.leadingCoeff := by
    rw [sub_eq_add_neg, Polynomial.leadingCoeff_add_of_degree_lt (by simpa using hlt),
      Polynomial.leadingCoeff_neg]
  have hBnonneg : 0 ≤ (B - A).leadingCoeff :=
    leadingCoeff_nonneg_of_eventually_nonneg (hAB.mono fun n hn ↦ by simp [hn])
  linarith

/-- **Artin–Rees degree formula for a short exact sequence.** For a short exact sequence
`0 → M₁ → M₂ → M₃ → 0` of finite modules over a noetherian ring with `M₂ / IM₂` of finite length,
the degree of `P_I(M₂)` is the maximum of the degrees of `P_I(M₁)` and `P_I(M₃)`. -/
theorem degree_hilbertSamuelPoly_eq_max_of_exact [IsNoetherianRing R] (I : Ideal R)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₂]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) (hM₂ : IsFiniteLength R (M₂ ⧸ (I • (⊤ : Submodule R M₂)))) :
    (I.hilbertSamuelPoly M₂).degree =
      max (I.hilbertSamuelPoly M₁).degree (I.hilbertSamuelPoly M₃).degree := by
  obtain ⟨k, hk⟩ := eventually_hilbertSamuelPoly_squeeze_of_exact I hf hg hex hM₂
  let P₁ := I.hilbertSamuelPoly M₁
  let P₂ := I.hilbertSamuelPoly M₂
  let P₃ := I.hilbertSamuelPoly M₃
  let Q₁ := P₁.comp (Polynomial.X - Polynomial.C (k : ℚ))
  have hQ1pos : ∀ᶠ n : ℕ in atTop, 0 ≤ Q₁.eval (n : ℚ) := by
    obtain ⟨B, hB⟩ := eventually_atTop.mp (hk.mono fun n hn ↦ hn.1)
    refine eventually_atTop.mpr ⟨B + k, fun n hn ↦ ?_⟩
    simpa [Q₁, Polynomial.eval_sub, show (n : ℚ) - (k : ℚ) = ((n - k : ℕ) : ℚ) by
      rw [Nat.cast_sub (by omega)]] using hB (n - k) (by omega)
  have hQ1eval : ∀ᶠ n : ℕ in atTop, Q₁.eval (n : ℚ) + P₃.eval (n : ℚ) ≤ P₂.eval (n : ℚ) := by
    filter_upwards [hk, eventually_ge_atTop k] with n hn hnk
    simpa [Q₁, Polynomial.eval_sub, show (n : ℚ) - (k : ℚ) = ((n - k : ℕ) : ℚ) by
      rw [Nat.cast_sub hnk]] using hn.2.2.1
  have hP2pos : ∀ᶠ n : ℕ in atTop, 0 ≤ P₂.eval (n : ℚ) := by
    filter_upwards [hQ1pos, hk, hQ1eval] with n hq hn hle
    exact le_trans (add_nonneg hq hn.2.1) hle
  have hle_upp : P₂.degree ≤ max P₁.degree P₃.degree :=
    degree_le_max_of_eventually_le (hk.mono fun n hn ↦ hn.2.2.2) hP2pos
  have hle_low : max P₁.degree P₃.degree ≤ P₂.degree := by
    rw [← degree_comp_X_sub_C P₁ k]
    exact max_le
      (degree_le_of_eventually_le hQ1pos (by
        filter_upwards [hk, hQ1eval] with n hn hle; linarith [hn.2.1]))
      (degree_le_of_eventually_le (hk.mono fun n hn ↦ hn.2.1) (by
        filter_upwards [hQ1pos, hQ1eval] with n hq hle; linarith))
  exact le_antisymm hle_upp hle_low

/-- **Artin–Rees additivity of multiplicity.** For a short exact sequence
`0 → M₁ → M₂ → M₃ → 0` of finite modules over a noetherian ring with `M₂ / IM₂` of finite length,
the degree-`d` normalized multiplicity is additive whenever `natDegree (P_I(M₂)) ≤ d` (for example
when `I` is generated by `d` elements). -/
theorem hilbertSamuelMult_eq_add_of_exact [IsNoetherianRing R] (I : Ideal R)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₂]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) (hM₂ : IsFiniteLength R (M₂ ⧸ (I • (⊤ : Submodule R M₂))))
    {d : ℕ} (hd : (I.hilbertSamuelPoly M₂).natDegree ≤ d) :
    I.hilbertSamuelMult M₂ d = I.hilbertSamuelMult M₁ d + I.hilbertSamuelMult M₃ d := by
  have hdeg_max := I.degree_hilbertSamuelPoly_eq_max_of_exact hf hg hex hM₂
  have hd_deg : (I.hilbertSamuelPoly M₂).degree ≤ d :=
    Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hd)
  have hd₁ : (I.hilbertSamuelPoly M₁).natDegree ≤ d :=
    Polynomial.natDegree_le_of_degree_le (le_trans (le_max_left _ _) (hdeg_max ▸ hd_deg))
  have hd₃ : (I.hilbertSamuelPoly M₃).natDegree ≤ d :=
    Polynomial.natDegree_le_of_degree_le (le_trans (le_max_right _ _) (hdeg_max ▸ hd_deg))
  obtain ⟨k, hk⟩ := eventually_hilbertSamuelPoly_squeeze_of_exact I hf hg hex hM₂
  let P₁ := I.hilbertSamuelPoly M₁
  let P₂ := I.hilbertSamuelPoly M₂
  let P₃ := I.hilbertSamuelPoly M₃
  let Q₁ := P₁.comp (Polynomial.X - Polynomial.C (k : ℚ))
  obtain ⟨hQdeg, hQcoeff⟩ := coeff_comp_X_sub_C hd₁ k
  have hlow_diff : 0 ≤ (P₂ - (Q₁ + P₃)).coeff d := by
    refine coeff_nonneg_of_eventually_nonneg_of_natDegree_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le hd ((Polynomial.natDegree_add_le _ _).trans
        (max_le hQdeg hd₃)))) ?_
    filter_upwards [hk, eventually_ge_atTop k] with n hn hnk
    simpa [Q₁, Polynomial.eval_sub, show (n : ℚ) - (k : ℚ) = ((n - k : ℕ) : ℚ) by
      rw [Nat.cast_sub hnk]] using sub_nonneg.mpr hn.2.2.1
  have hupp_diff : 0 ≤ ((P₁ + P₃) - P₂).coeff d := by
    refine coeff_nonneg_of_eventually_nonneg_of_natDegree_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
        (max_le hd₁ hd₃)) hd)) ?_
    filter_upwards [hk] with n hn
    simpa [P₁, P₂, P₃] using sub_nonneg.mpr hn.2.2.2
  have hcoeff : P₂.coeff d = P₁.coeff d + P₃.coeff d := by
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add] at hlow_diff hupp_diff
    rw [hQcoeff] at hlow_diff
    linarith
  rw [hilbertSamuelMult, hilbertSamuelMult, hilbertSamuelMult,
    show (I.hilbertSamuelPoly M₂).coeff d = (I.hilbertSamuelPoly M₁).coeff d +
      (I.hilbertSamuelPoly M₃).coeff d from hcoeff, mul_add]

end Exact

section SupportDim

open IsLocalRing

private theorem length_quotient_map_smul_top {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (I : Ideal R) :
    let A := R ⧸ Module.annihilator R M
    let _ : Module A M := Module.quotientAnnihilator (R := R) (M := M)
    Module.length A (M ⧸ (I.map (Ideal.Quotient.mk (Module.annihilator R M)) •
        (⊤ : Submodule A M))) =
      Module.length R (M ⧸ (I • (⊤ : Submodule R M))) := by
  dsimp only
  let A := R ⧸ Module.annihilator R M
  let _ : Module A M := Module.quotientAnnihilator (R := R) (M := M)
  have _ : IsScalarTower R A M := (Module.isTorsionBySet_annihilator R M).isScalarTower
  let N : Submodule A M := I.map (Ideal.Quotient.mk (Module.annihilator R M)) • ⊤
  have hsmul : N.restrictScalars R = I • (⊤ : Submodule R M) := by
    rw [show N = I.map (algebraMap R A) • (⊤ : Submodule A M) from rfl,
      Submodule.restrictScalars_map_smul_eq, Submodule.restrictScalars_top]
  let e : (M ⧸ N) ≃ₗ[R] (M ⧸ (I • (⊤ : Submodule R M))) :=
    { toFun := fun x ↦ Quotient.liftOn' x (I • (⊤ : Submodule R M)).mkQ fun a b hab ↦
        Quotient.sound' ((Submodule.quotientRel_def _).mpr
          (by rw [← hsmul]; exact (Submodule.quotientRel_def N).mp hab))
      invFun := fun x ↦ Quotient.liftOn' x N.mkQ fun a b hab ↦ Quotient.sound'
        ((Submodule.quotientRel_def N).mpr (by
          change a - b ∈ N.restrictScalars R; rw [hsmul]
          exact (Submodule.quotientRel_def _).mp hab))
      left_inv := fun x ↦ Quotient.inductionOn' x fun _ ↦ rfl
      right_inv := fun x ↦ Quotient.inductionOn' x fun _ ↦ rfl
      map_add' := fun x y ↦ Quotient.inductionOn₂' x y fun _ _ ↦ rfl
      map_smul' := fun _ x ↦ Quotient.inductionOn' x fun _ ↦ rfl }
  rw [← Module.length_eq_of_surjective (S := R) (R := A) Ideal.Quotient.mk_surjective, e.length_eq]

private theorem hilbertSamuelPoly_map_quotientAnnihilator {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {I : Ideal R} (hI : I.FG)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    let _ := Module.quotientAnnihilator (R := R) (M := M)
    (I.map (Ideal.Quotient.mk (Module.annihilator R M))).hilbertSamuelPoly M =
      I.hilbertSamuelPoly M := by
  let A := R ⧸ Module.annihilator R M
  let _ : Module A M := Module.quotientAnnihilator (R := R) (M := M)
  let π : R →+* A := Ideal.Quotient.mk (Module.annihilator R M)
  have hMA : IsFiniteLength A (M ⧸ (I.map π • (⊤ : Submodule A M))) := by
    rw [← Module.length_ne_top_iff, length_quotient_map_smul_top I]
    exact Module.length_ne_top_iff.mpr hM
  refine (eq_hilbertSamuelPoly_of_eventually_eval_eq (hI.map π) hMA ?_).symm
  filter_upwards [I.eventually_eval_hilbertSamuelPoly_eq_length hI hM] with n hn
  have heq : (M ⧸ ((I.map π) ^ (n + 1) • (⊤ : Submodule A M))) ≃ₗ[A]
      (M ⧸ ((I ^ (n + 1)).map π • (⊤ : Submodule A M))) :=
    Submodule.quotEquivOfEq _ _ (by rw [Ideal.map_pow])
  rw [hn, heq.length_eq, length_quotient_map_smul_top (I ^ (n + 1))]

private theorem radical_map_quotientAnnihilator_eq_maximalIdeal {R M : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Nontrivial M] [IsLocalRing (R ⧸ Module.annihilator R M)] {I : Ideal R}
    (hI : I ≤ maximalIdeal R) (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    (I.map (Ideal.Quotient.mk (Module.annihilator R M))).radical =
      maximalIdeal (R ⧸ Module.annihilator R M) := by
  let π := Ideal.Quotient.mk (Module.annihilator R M)
  have hI_le : I.map π ≤ maximalIdeal (R ⧸ Module.annihilator R M) := by
    rw [← map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective]
    exact Ideal.map_mono hI
  refine le_antisymm
    ((IsLocalRing.maximalIdeal.isMaximal _).isPrime.radical_le_iff.mpr hI_le) ?_
  rw [Ideal.radical_eq_sInf, le_sInf_iff]
  intro P ⟨hIP, hP⟩
  let p : Ideal R := P.comap π
  have hp : p.IsPrime := hP.comap π
  have hann_p : Module.annihilator R M ≤ p := fun x hx ↦ by
    change π x ∈ P; rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hx]; exact P.zero_mem
  have hp_supp : (⟨p, hp⟩ : PrimeSpectrum R) ∈
      Module.support R (M ⧸ (I • (⊤ : Submodule R M))) := by
    rw [Module.support_quotient]
    exact ⟨Module.mem_support_iff_of_finite.mpr hann_p,
      (PrimeSpectrum.mem_zeroLocus _ _).mpr (Ideal.map_le_iff_le_comap.mp hIP)⟩
  have hm_supp : closedPoint R ∈ Module.support R (M ⧸ (I • (⊤ : Submodule R M))) := by
    rw [Module.support_quotient]
    exact ⟨closedPoint_mem_support R M, (PrimeSpectrum.mem_zeroLocus _ _).mpr hI⟩
  have hp_eq : p = maximalIdeal R := by
    refine le_antisymm (le_maximalIdeal hp.ne_top) ?_
    by_contra hnot
    let l : LTSeries (Module.support R (M ⧸ (I • (⊤ : Submodule R M)))) :=
      { length := 1
        toFun := ![⟨⟨p, hp⟩, hp_supp⟩, ⟨closedPoint R, hm_supp⟩]
        step := fun i ↦ by fin_cases i; exact lt_of_le_not_ge (le_maximalIdeal hp.ne_top) hnot }
    have hle : (1 : WithBot ℕ∞) ≤ Module.supportDim R (M ⧸ (I • (⊤ : Submodule R M))) :=
      le_iSup (fun s : LTSeries _ ↦ (s.length : WithBot ℕ∞)) l
    exact absurd (hle.trans (Module.isFiniteLength_iff_supportDim_le_zero.mp hM)) (by decide)
  rw [← Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective P, show P.comap π = p from rfl,
    hp_eq, map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective]

/-- **Dimension upper bound on the Hilbert–Samuel degree.** For a finite module `M` over a
noetherian local ring `R` and an ideal `I` with `M / IM` of finite length, any natural number
`d ≥ Module.supportDim R M` bounds `(I.hilbertSamuelPoly M).degree`. -/
theorem degree_hilbertSamuelPoly_le_of_supportDim_le {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    {d : ℕ} (hd : Module.supportDim R M ≤ d) :
    (I.hilbertSamuelPoly M).degree ≤ d := by
  by_cases hM0 : Subsingleton M
  · have : Subsingleton (M ⧸ (I • (⊤ : Submodule R M))) := (Submodule.mkQ_surjective _).subsingleton
    rw [hilbertSamuelPoly_of_subsingleton]; simp
  by_cases hI : I ≤ maximalIdeal R
  · have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM0
    let A := R ⧸ Module.annihilator R M
    let _ : IsLocalRing A :=
      TauCeti.isLocalRing_quotient (Module.annihilator_eq_top_iff.not.mpr hM0)
    let _ : Module A M := Module.quotientAnnihilator (R := R) (M := M)
    have _ : IsScalarTower R A M := (Module.isTorsionBySet_annihilator R M).isScalarTower
    have _ : Module.Finite A M := Module.Finite.of_restrictScalars_finite R A M
    let π := Ideal.Quotient.mk (Module.annihilator R M)
    let I_A : Ideal A := I.map π
    have hI_fg : I.FG := IsNoetherian.noetherian I
    have hIA_rad : I_A.radical = maximalIdeal A :=
      radical_map_quotientAnnihilator_eq_maximalIdeal hI hM
    obtain ⟨xs, hxs⟩ := TauCeti.exists_isSystemOfParameters A
    have hlen_le : xs.length ≤ d := by
      have hkrull : (xs.length : WithBot ℕ∞) ≤ d := by
        rwa [hxs.length_eq, ← Module.supportDim_eq_ringKrullDim_quotient_annihilator]
      exact_mod_cast hkrull
    choose k hk using fun i : Fin xs.length ↦
      Ideal.mem_radical_iff.mp (hIA_rad ▸ hxs.mem_maximalIdeal (List.getElem_mem ..))
    let y : Fin xs.length → A := fun i ↦ xs[i] ^ k i
    let J : Ideal A := Ideal.span (Set.range y)
    have hJ_le : J ≤ I_A := Ideal.span_le.mpr (Set.range_subset_iff.mpr hk)
    have hJ_rad : J.radical = maximalIdeal A := by
      refine le_antisymm ((IsLocalRing.maximalIdeal.isMaximal A).isPrime.radical_le_iff.mpr
        (hJ_le.trans (hIA_rad ▸ Ideal.le_radical))) ?_
      rw [← hxs.radical_ofList_eq]
      refine (Ideal.radical_mono ?_).trans_eq (Ideal.radical_idem J)
      rw [Ideal.ofList, Ideal.span_le]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      exact Ideal.mem_radical_iff.mpr ⟨k ⟨i, hi⟩, Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩⟩
    have hMA : IsFiniteLength A (M ⧸ (I_A • (⊤ : Submodule A M))) := by
      rw [← Module.length_ne_top_iff, length_quotient_map_smul_top I]
      exact Module.length_ne_top_iff.mpr hM
    have hMJ : IsFiniteLength A (M ⧸ (J • (⊤ : Submodule A M))) :=
      J.isFiniteLength_quotient_smul_top_of_isMaximal_radical
        (hJ_rad ▸ IsLocalRing.maximalIdeal.isMaximal A) M
    have hdeg_J : (J.hilbertSamuelPoly M).degree ≤ d := by
      have h1 := degree_hilbertSamuelPoly_le (I := J) (M := M) (a := y)
        (fun i ↦ Ideal.subset_span ⟨i, rfl⟩) le_rfl hMJ
      rw [Fintype.card_fin] at h1
      exact h1.trans (WithBot.coe_le_coe.mpr hlen_le)
    have hdeg_IA : (I_A.hilbertSamuelPoly M).degree ≤ (J.hilbertSamuelPoly M).degree := by
      refine degree_le_of_eventually_le
        ((I_A.eventually_eval_hilbertSamuelPoly_eq_length (hI_fg.map π) hMA).mono fun _ hn ↦
          hn ▸ Nat.cast_nonneg _) ?_
      filter_upwards [I_A.eventually_eval_hilbertSamuelPoly_eq_length (hI_fg.map π) hMA,
        J.eventually_eval_hilbertSamuelPoly_eq_length (IsNoetherian.noetherian J) hMJ] with
        n hnIA hnJ
      rw [hnIA, hnJ]
      have hfinJ : Module.length A (M ⧸ (J ^ (n + 1) • (⊤ : Submodule A M))) ≠ ⊤ :=
        Module.length_ne_top_iff.mpr
          (J.isFiniteLength_quotient_pow_smul_top (IsNoetherian.noetherian J) hMJ (n + 1))
      exact_mod_cast ENat.toNat_le_toNat (TauCeti.length_quotient_anti
        (Submodule.smul_mono_left (Ideal.pow_right_mono hJ_le (n + 1)))) hfinJ
    rw [← hilbertSamuelPoly_map_quotientAnnihilator hI_fg hM]
    exact hdeg_IA.trans hdeg_J
  · rw [not_not.mp fun hne ↦ hI (le_maximalIdeal hne), hilbertSamuelPoly_top]; simp

/-- **Dimension upper bound on `natDegree` of the Hilbert–Samuel polynomial.** For a finite module
`M` over a noetherian local ring `R` and an ideal `I` with `M / IM` of finite length, any natural
number `d ≥ Module.supportDim R M` bounds `(I.hilbertSamuelPoly M).natDegree`. -/
theorem natDegree_hilbertSamuelPoly_le_of_supportDim_le {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    {d : ℕ} (hd : Module.supportDim R M ≤ d) :
    (I.hilbertSamuelPoly M).natDegree ≤ d := by
  by_cases h0 : I.hilbertSamuelPoly M = 0
  · simp [h0]
  · have hdeg := degree_hilbertSamuelPoly_le_of_supportDim_le hM hd
    rwa [Polynomial.degree_eq_natDegree h0, Nat.cast_le] at hdeg

private theorem length_ltSeries_le_supportDim_quotient {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {p : Ideal R} (l : LTSeries (Module.support R M)) (hp_le : p ≤ (l 0).val.asIdeal) :
    (l.length : WithBot ℕ∞) ≤ Module.supportDim R (R ⧸ p) :=
  le_iSup (fun s : LTSeries (Module.support R (R ⧸ p)) ↦ (s.length : WithBot ℕ∞))
    { length := l.length
      toFun := fun i ↦ ⟨(l i).val, Module.mem_support_iff_of_finite.mpr
        (by rw [Ideal.annihilator_quotient]; exact hp_le.trans (l.monotone (Fin.zero_le i)))⟩
      step := fun i ↦ l.step i }

private theorem supportDim_le_of_natDegree_le_aux {R : Type u} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] : ∀ (n : ℕ) {I : Ideal R}, I ≤ maximalIdeal R →
    ∀ (N : Type u) [AddCommGroup N] [Module R N] [Module.Finite R N],
      IsFiniteLength R (N ⧸ (I • (⊤ : Submodule R N))) →
      (I.hilbertSamuelPoly N).natDegree ≤ n →
      Module.supportDim R N ≤ n
  | 0, I, hI, N, _, _, _, hN, hdeg => by
    by_cases hN0 : Subsingleton N
    · simp [Module.supportDim_eq_bot_of_subsingleton]
    have hI_fg : I.FG := IsNoetherian.noetherian I
    have hC : I.hilbertSamuelPoly N = Polynomial.C ((I.hilbertSamuelPoly N).coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    obtain ⟨k, hk⟩ := eventually_atTop.mp (I.eventually_eval_hilbertSamuelPoly_eq_length hI_fg hN)
    have htoNat : (Module.length R (N ⧸ (I ^ (k + 1) • (⊤ : Submodule R N)))).toNat =
        (Module.length R (N ⧸ (I ^ (k + 2) • (⊤ : Submodule R N)))).toNat := by
      have hk1 := hk k le_rfl; have hk2 := hk (k + 1) (Nat.le_succ k)
      rw [hC, Polynomial.eval_C] at hk1 hk2; exact_mod_cast hk1.symm.trans hk2
    have hfin1 : Module.length R (N ⧸ (I ^ (k + 1) • (⊤ : Submodule R N))) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI_fg hN (k + 1))
    have hfin2 : Module.length R (N ⧸ (I ^ (k + 2) • (⊤ : Submodule R N))) ≠ ⊤ :=
      Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI_fg hN (k + 2))
    have hlen_eq : Module.length R (N ⧸ (I ^ (k + 1) • (⊤ : Submodule R N))) =
        Module.length R (N ⧸ (I ^ (k + 2) • (⊤ : Submodule R N))) := by
      rw [← ENat.natCast_toNat hfin1, ← ENat.natCast_toNat hfin2, htoNat]
    have hsucc := I.length_quotient_pow_succ_smul_top (M := N) (k + 1)
    rw [show k + 1 + 1 = k + 2 from rfl, ← hlen_eq] at hsucc
    have hsmul_top : (I • (⊤ : Submodule R ↥(I ^ (k + 1) • (⊤ : Submodule R N)))) = ⊤ :=
      Submodule.Quotient.subsingleton_iff.mp (Module.length_eq_zero_iff.mp
        (WithTop.add_right_cancel hfin1 (hsucc.symm.trans (zero_add _).symm)))
    have hle_smul : I ^ (k + 1) • (⊤ : Submodule R N) ≤ I • (I ^ (k + 1) • (⊤ : Submodule R N)) :=
      fun x hx ↦ by
        have hx' : (⟨x, hx⟩ : ↥(I ^ (k + 1) • (⊤ : Submodule R N))) ∈
            (⊤ : Submodule R ↥(I ^ (k + 1) • (⊤ : Submodule R N))) := Submodule.mem_top
        rw [← hsmul_top] at hx'; exact (Submodule.mem_smul_top_iff I _ _).mp hx'
    have hbot : I ^ (k + 1) • (⊤ : Submodule R N) = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson I _ (IsNoetherian.noetherian _) hle_smul
        (hI.trans_eq (ringJacobson_eq_maximalIdeal (R := R)).symm)
    refine Module.isFiniteLength_iff_supportDim_le_zero.mp ?_
    rw [← Module.length_ne_top_iff, (Submodule.quotEquivOfEqBot _ hbot).symm.length_eq]
    exact hfin1
  | d + 1, I, hI, N, _, _, _, hN, hdeg => by
    rw [Module.supportDim, Order.krullDim]
    refine iSup_le fun l ↦ ?_
    by_cases hl0 : l.length = 0
    · rw [hl0]; exact WithBot.coe_le_coe.mpr (by simp)
    have hl_pos : 0 < l.length := Nat.pos_of_ne_zero hl0
    obtain ⟨p, hp_min, hp_le⟩ :=
      Ideal.exists_minimalPrimes_le (Module.mem_support_iff_of_finite.mp (l 0).property)
    obtain ⟨hp_prime, f, hf⟩ := (_root_.isAssociatedPrime_iff_exists_injective_linearMap p N).mp
      (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R N hp_min)
    let D := R ⧸ p
    have hD : IsFiniteLength R (D ⧸ (I • (⊤ : Submodule R D))) :=
      (isFiniteLength_quotient_smul_top_of_exact I hf (LinearMap.range f).mkQ_surjective hN).1
    have hdeg_max := I.degree_hilbertSamuelPoly_eq_max_of_exact hf
      (LinearMap.range f).mkQ_surjective (LinearMap.exact_iff.mpr (LinearMap.range f).ker_mkQ) hN
    have hD_deg : (I.hilbertSamuelPoly D).natDegree ≤ d + 1 :=
      Polynomial.natDegree_le_of_degree_le ((le_max_left _ _).trans (hdeg_max.symm.trans_le
        (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hdeg))))
    by_cases hD_le : (I.hilbertSamuelPoly D).natDegree ≤ d
    · exact (length_ltSeries_le_supportDim_quotient l hp_le).trans
        ((supportDim_le_of_natDegree_le_aux d hI D hD hD_le).trans
          (WithBot.coe_le_coe.mpr (by exact_mod_cast Nat.le_succ d)))
    · obtain ⟨x, hx₁, hxp⟩ :=
        Set.exists_of_ssubset (lt_of_le_of_lt hp_le (l.step ⟨0, hl_pos⟩))
      let μ : D →ₗ[R] D := LinearMap.lsmul R D x
      have hμ_inj : Function.Injective μ := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro y hy
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [LinearMap.mem_ker, LinearMap.lsmul_apply] at hy
        change Ideal.Quotient.mk p (x * r) = 0 at hy
        exact (Submodule.Quotient.mk_eq_zero p).mpr
          ((hp_prime.mem_or_mem ((Submodule.Quotient.mk_eq_zero p).mp hy)).resolve_left hxp)
      let Q := D ⧸ LinearMap.range μ
      have hQ : IsFiniteLength R (Q ⧸ (I • (⊤ : Submodule R Q))) :=
        (isFiniteLength_quotient_smul_top_of_exact I hμ_inj (LinearMap.range μ).mkQ_surjective hD).2
      have hQ_deg_max := I.degree_hilbertSamuelPoly_eq_max_of_exact hμ_inj
        (LinearMap.range μ).mkQ_surjective (LinearMap.exact_iff.mpr (LinearMap.range μ).ker_mkQ) hD
      have hQ_nat_le : (I.hilbertSamuelPoly Q).natDegree ≤ d + 1 :=
        Polynomial.natDegree_le_of_degree_le ((le_max_right _ _).trans (hQ_deg_max.symm.trans_le
          (Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr hD_deg))))
      have hadd := I.hilbertSamuelMult_eq_add_of_exact hμ_inj (LinearMap.range μ).mkQ_surjective
        (LinearMap.exact_iff.mpr (LinearMap.range μ).ker_mkQ) hD hD_deg
      have hcoeff0 : (I.hilbertSamuelPoly Q).coeff (d + 1) = 0 := by
        have hmultQ0 : I.hilbertSamuelMult Q (d + 1) = 0 := by linarith
        rw [hilbertSamuelMult, mul_eq_zero] at hmultQ0
        exact hmultQ0.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      have hQ_le : (I.hilbertSamuelPoly Q).natDegree ≤ d := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hgt
        · exact hcoeff0
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_nat_le hgt)
      have hannQ : Module.annihilator R Q ≤ (l ⟨1, Nat.succ_lt_succ hl_pos⟩).val.asIdeal := by
        intro r hr
        obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp
          (Module.mem_annihilator.mp hr (Submodule.Quotient.mk (Ideal.Quotient.mk p 1)))
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [LinearMap.lsmul_apply] at hy
        change Ideal.Quotient.mk p (x * s) = Ideal.Quotient.mk p (r * 1) at hy
        have hdiff : x * s - r ∈ p := by simpa using Ideal.Quotient.eq.mp hy
        rw [show r = x * s - (x * s - r) from by ring]
        exact sub_mem ((l ⟨1, Nat.succ_lt_succ hl_pos⟩).val.asIdeal.mul_mem_right s hx₁)
          (l.monotone (Fin.zero_le _) (hp_le hdiff))
      let lQ : LTSeries (Module.support R Q) :=
        { length := l.length - 1
          toFun := fun i ↦ ⟨(l ⟨i.val + 1, by omega⟩).val, Module.mem_support_iff_of_finite.mpr
            (hannQ.trans (l.monotone (Fin.mk_le_mk.mpr (by omega))))⟩
          step := fun i ↦ l.step ⟨i.val + 1, by omega⟩ }
      have hlen_sub : l.length - 1 ≤ d := by
        exact_mod_cast (le_iSup (fun s : LTSeries (Module.support R Q) ↦ (s.length : WithBot ℕ∞))
          lQ).trans (supportDim_le_of_natDegree_le_aux d hI Q hQ hQ_le)
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast (by omega : l.length ≤ d + 1))

/-- **Dimension lower bound on the Hilbert–Samuel degree.** For a finite module `M` over a
noetherian local ring `(R, 𝔪)` and an ideal `I ≤ 𝔪` with `M / IM` of finite length,
`Module.supportDim R M ≤ (I.hilbertSamuelPoly M).natDegree`. -/
theorem supportDim_le_natDegree_hilbertSamuelPoly {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hI : I ≤ maximalIdeal R) (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    Module.supportDim R M ≤ (I.hilbertSamuelPoly M).natDegree := by
  by_cases hM0 : Subsingleton M
  · simp [Module.supportDim_eq_bot_of_subsingleton]
  rw [Module.supportDim, Order.krullDim]
  refine iSup_le fun l ↦ ?_
  obtain ⟨p, hp_min, hp_le⟩ :=
    Ideal.exists_minimalPrimes_le (Module.mem_support_iff_of_finite.mp (l 0).property)
  obtain ⟨_, f, hf⟩ := (_root_.isAssociatedPrime_iff_exists_injective_linearMap p M).mp
    (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R M hp_min)
  let D := R ⧸ p
  have hD : IsFiniteLength R (D ⧸ (I • (⊤ : Submodule R D))) :=
    (isFiniteLength_quotient_smul_top_of_exact I hf (LinearMap.range f).mkQ_surjective hM).1
  have hdeg_max := I.degree_hilbertSamuelPoly_eq_max_of_exact hf (LinearMap.range f).mkQ_surjective
    (LinearMap.exact_iff.mpr (LinearMap.range f).ker_mkQ) hM
  have hD_deg : (I.hilbertSamuelPoly D).natDegree ≤ (I.hilbertSamuelPoly M).natDegree :=
    Polynomial.natDegree_le_of_degree_le
      ((le_max_left _ _).trans (hdeg_max.symm.trans_le Polynomial.degree_le_natDegree))
  exact (length_ltSeries_le_supportDim_quotient l hp_le).trans
    (supportDim_le_of_natDegree_le_aux (I.hilbertSamuelPoly M).natDegree hI D hD hD_deg)

/-- **Hilbert–Samuel degree equals support dimension.** For a finite module `M` over a noetherian
local ring `(R, 𝔪)` and an ideal `I ≤ 𝔪` with `M / IM` of finite length, if
`Module.supportDim R M = d` for `d : ℕ`, then `(I.hilbertSamuelPoly M).natDegree = d`. -/
theorem natDegree_hilbertSamuelPoly_eq_of_supportDim_eq {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hI : I ≤ maximalIdeal R)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    {d : ℕ} (hd : Module.supportDim R M = d) :
    (I.hilbertSamuelPoly M).natDegree = d := by
  refine le_antisymm (natDegree_hilbertSamuelPoly_le_of_supportDim_le hM hd.le) ?_
  have hle := supportDim_le_natDegree_hilbertSamuelPoly hI hM
  rw [hd] at hle
  exact_mod_cast hle

section MultiplicitySupportDim

variable {R : Type*} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- Over a noetherian local ring, the normalized multiplicity vanishes in degrees strictly above
`Module.supportDim R M`. -/
theorem hilbertSamuelMult_eq_zero_of_supportDim_lt
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    {d : ℕ} (hd : Module.supportDim R M < d) :
    I.hilbertSamuelMult M d = 0 := by
  by_cases hM0 : Subsingleton M
  · have : Subsingleton (M ⧸ (I • (⊤ : Submodule R M))) := (Submodule.mkQ_surjective _).subsingleton
    exact hilbertSamuelMult_of_subsingleton I M d
  have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM0
  obtain ⟨k, hk⟩ := Module.exists_supportDim_eq_natCast (R := R) (M := M)
  rw [hk] at hd
  exact hilbertSamuelMult_eq_zero_of_natDegree_lt
    ((natDegree_hilbertSamuelPoly_le_of_supportDim_le hM hk.le).trans_lt (by exact_mod_cast hd))

/-- Over a noetherian local ring, the normalized multiplicity is nonnegative in every degree
`d ≥ Module.supportDim R M`. -/
theorem hilbertSamuelMult_nonneg_of_supportDim_le
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    {d : ℕ} (hd : Module.supportDim R M ≤ d) :
    0 ≤ I.hilbertSamuelMult M d :=
  hilbertSamuelMult_nonneg (natDegree_hilbertSamuelPoly_le_of_supportDim_le hM hd)

/-- Over a noetherian local ring `(R, 𝔪)`, for an ideal `I ≤ 𝔪` with `M / IM` of finite length,
the normalized multiplicity is strictly positive in degree `d = Module.supportDim R M`. -/
theorem hilbertSamuelMult_pos_of_supportDim_eq (hI : I ≤ maximalIdeal R)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    {d : ℕ} (hd : Module.supportDim R M = d) :
    0 < I.hilbertSamuelMult M d := by
  have : Nontrivial M :=
    (Module.supportDim_ne_bot_iff_nontrivial R M).mp (by rw [hd]; exact WithBot.natCast_ne_bot d)
  have : Nontrivial (M ⧸ (I • (⊤ : Submodule R M))) :=
    Submodule.Quotient.nontrivial_iff.mpr fun htop ↦
      top_ne_bot (Submodule.eq_bot_of_le_smul_of_le_jacobson I ⊤ Module.Finite.fg_top htop.symm.le
        (hI.trans_eq (ringJacobson_eq_maximalIdeal (R := R)).symm))
  exact hilbertSamuelMult_pos_of_natDegree_eq (IsNoetherian.noetherian I) hM
    (natDegree_hilbertSamuelPoly_eq_of_supportDim_eq hI hM hd)

variable (I M) in
/-- Over a noetherian local ring, the normalized multiplicity `I.hilbertSamuelMult M d` is an
integer for every `d ≥ Module.supportDim R M`. -/
theorem exists_int_hilbertSamuelMult_of_supportDim_le
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    {d : ℕ} (hd : Module.supportDim R M ≤ d) :
    ∃ m : ℤ, I.hilbertSamuelMult M d = m :=
  exists_int_hilbertSamuelMult I M (natDegree_hilbertSamuelPoly_le_of_supportDim_le hM hd)

variable (I M) in
/-- Over a noetherian local ring, the normalized multiplicity `I.hilbertSamuelMult M d` is a
natural number for every `d ≥ Module.supportDim R M`. -/
theorem exists_natCast_hilbertSamuelMult_of_supportDim_le
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    {d : ℕ} (hd : Module.supportDim R M ≤ d) :
    ∃ m : ℕ, I.hilbertSamuelMult M d = m :=
  exists_natCast_hilbertSamuelMult I M (natDegree_hilbertSamuelPoly_le_of_supportDim_le hM hd)

end MultiplicitySupportDim

/-- **Artin–Rees additivity of multiplicity under a support-dimension bound.** For a short exact
sequence `0 → M₁ → M₂ → M₃ → 0` of finite modules over a noetherian local ring with `M₂ / IM₂` of
finite length, the degree-`d` normalized multiplicity is additive whenever
`Module.supportDim R M₂ ≤ d`. -/
theorem hilbertSamuelMult_eq_add_of_exact_of_supportDim_le {R : Type*} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (I : Ideal R)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₂]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) (hM₂ : IsFiniteLength R (M₂ ⧸ (I • (⊤ : Submodule R M₂))))
    {d : ℕ} (hd : Module.supportDim R M₂ ≤ d) :
    I.hilbertSamuelMult M₂ d = I.hilbertSamuelMult M₁ d + I.hilbertSamuelMult M₃ d :=
  I.hilbertSamuelMult_eq_add_of_exact hf hg hex hM₂
    (natDegree_hilbertSamuelPoly_le_of_supportDim_le hM₂ hd)

end SupportDim

end Ideal
