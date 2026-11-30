/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Jacobson.Ideal
import TauCeti.Algebra.Module.GradedModule.HilbertSerre
import TauCeti.Algebra.Module.GradedModule.Length
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Polynomial.Eval.Infinity
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.RingTheory.Ideal.ArtinRees
import TauCeti.RingTheory.Ideal.AssociatedGraded.Module
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.SMulTop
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
uses `ENat.toNat`, infinite-length graded pieces contribute `0`; when `I` is finitely generated and
`M / IM` has finite length (`IsFiniteLength R (M ⧸ I • ⊤)`), every graded piece
`I ^ n M / I ^ (n + 1) M` also has finite length
(`Ideal.isFiniteLength_smul_top_quotient_smul_top`), so this is the genuine graded length series.
Together with finite generation of `I`, this supplies the unique **Hilbert–Samuel polynomial**
`Ideal.hilbertSamuelPoly I M : ℚ[X]` (`Ideal.existsUnique_eventually_eval_eq_length`), of degree at
most `e`, taking integer values at all integers (`Ideal.exists_int_eval_hilbertSamuelPoly`), and
strictly positive at infinity whenever `M / IM` is nontrivial (`Ideal.hilbertSamuelPoly_ne_zero`,
`Ideal.leadingCoeff_hilbertSamuelPoly_pos`).

The normalized multiplicity `Ideal.hilbertSamuelMult I M d := d! * coeff_d(P_I(M))` (following the
normalization in Stacks Project Definition 43.15.1, Lemma 43.15.4, and Remark 43.15.6) is a
nonnegative integer whenever `natDegree (P_I(M)) ≤ d` (`Ideal.exists_natCast_hilbertSamuelMult`),
proved via Mathlib's iterated forward differences
(`Polynomial.fwdDiff_iter_degree_eq_factorial`), and is compatible with scalar-ring change along a
surjective map (`Ideal.hilbertSamuelMult_map_of_surjective`,
`Ideal.hilbertSamuelMult_map_quotientAnnihilator`). Moreover, along a short exact sequence
`0 → M₁ → M₂ → M₃ → 0` of finite modules over a noetherian ring with `M₂ / IM₂` of finite length,
Mathlib's Artin–Rees lemma (`Ideal.exists_pow_inf_eq_pow_smul`, compare Stacks Project Lemmas
10.59.10 and 43.15.2 in the local case) gives the degree formula
`deg P_I(M₂) = max (deg P_I(M₁)) (deg P_I(M₃))` (`Ideal.degree_hilbertSamuelPoly_eq_max_of_exact`)
and additivity of `Ideal.hilbertSamuelMult I M d` whenever `natDegree (P_I(M₂)) ≤ d`
(`Ideal.hilbertSamuelMult_eq_add_of_exact`), without any local-ring hypothesis. For the comparison
between `deg P_I(M)` and `Module.supportDim R M` over a noetherian local ring, see
`TauCeti.RingTheory.Ideal.HilbertSamuel.SupportDim`.

## Main definitions

* `Ideal.hilbertSamuelSeries`: the cumulative length generating series `∑ ℓ(M / I^(n+1) M) Xⁿ`,
  with infinite lengths contributing `0` via `ENat.toNat`.
* `Ideal.adicGradedLengthSeries`: the graded length generating series `∑ ℓ(Iⁿ M / I^(n+1) M) Xⁿ`,
  with infinite lengths contributing `0` via `ENat.toNat`.
* `Ideal.hilbertSamuelPoly`: the Hilbert–Samuel polynomial `P_I(M) : ℚ[X]`.
* `Ideal.hilbertSamuelMult`: the normalized multiplicity `e_I^d(M) = d! * coeff_d(P_I(M))`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Chapter 11.
* The Stacks Project, [Tag 00K1](https://stacks.math.columbia.edu/tag/00K1),
  [Tag 00K8](https://stacks.math.columbia.edu/tag/00K8), and
  [Tag 02MF](https://stacks.math.columbia.edu/tag/02MF) (Definitions/Lemmas 43.15.1–43.15.6).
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

/-- Mapping coefficients of `hilbertSamuelSeries` along a ring homomorphism gives the
Hilbert–Samuel series over the target semiring. -/
@[simp]
theorem map_hilbertSamuelSeries {S T : Type*} [Semiring S] [Semiring T] (f : S →+* T) :
    PowerSeries.map f (I.hilbertSamuelSeries M S) = I.hilbertSamuelSeries M T := by
  ext n
  simp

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

/-- Mapping coefficients of `adicGradedLengthSeries` along a ring homomorphism gives the graded
length series over the target semiring. -/
@[simp]
theorem map_adicGradedLengthSeries {S T : Type*} [Semiring S] [Semiring T] (f : S →+* T) :
    PowerSeries.map f (I.adicGradedLengthSeries M S) = I.adicGradedLengthSeries M T := by
  ext n
  simp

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

private theorem aevalGradedGenerators_smul_mem {σ : Type*} (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] {a : σ → R} (ha : ∀ i, a i ∈ I) :
    let φ := AssociatedGraded.aevalGradedGenerators I ha
    let : Module (MvPolynomial σ R) (I.AssociatedGradedModule M) :=
      Module.compHom (I.AssociatedGradedModule M) φ.toRingHom
    ∀ (i : ℕ) (j : ℤ) (p : MvPolynomial σ R),
      p ∈ MvPolynomial.homogeneousSubmodule σ R i →
        ∀ m ∈ adicGradedIntGrading I M j, p • m ∈ adicGradedIntGrading I M (j + i) := by
  intro φ _ i j p hp m hm
  have hp_hom : p.IsHomogeneous i := (MvPolynomial.mem_homogeneousSubmodule i p).mp hp
  have hact : φ p • m ∈ adicGradedIntGrading I M (j + i) := by
    rw [show φ p = AssociatedGraded.mvPolynomialHom I ha (p.map (Ideal.Quotient.mk I)) from
        (AssociatedGraded.mvPolynomialHom_map_quotientMk ha p).symm,
      AssociatedGraded.mvPolynomialHom_map_of_isHomogeneous ha hp_hom, AssociatedGraded.mk_apply]
    cases j with
    | ofNat n =>
      obtain ⟨q, rfl⟩ := DirectSum.mem_summand.mp hm
      have hidx : (Int.ofNat n : ℤ) + i = (((i +ᵥ n : ℕ) : ℤ)) := by
        simp only [Int.ofNat_eq_natCast, vadd_eq_add]
        omega
      rw [hidx, DirectSum.Gmodule.of_smul_of]
      exact DirectSum.of_mem_summand _ _
    | negSucc _ =>
      simp only [adicGradedIntGrading, Submodule.mem_bot] at hm
      simp [hm]
  rw [MulAction.compHom_smul_def]
  exact hact

/-- **Rationality of the adic graded length series.** If `I` is generated by a finite family
`a : σ → R` and `M / IM` is a finite `R`-module, then the generating series of graded-piece lengths
multiplied by `(1 - X) ^ Fintype.card σ` is an integer polynomial. Infinite-length pieces
contribute `0` via `ENat.toNat`; when `I` is finitely generated and `M / IM` has finite length,
every graded piece has finite length and this is the genuine graded length series. -/
theorem exists_adicGradedLengthSeries_mul_one_sub_X_pow {σ : Type*} [Fintype σ] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] {a : σ → R} (ha : ∀ i, a i ∈ I)
    (hgen : I ≤ Ideal.span (Set.range a)) [Module.Finite R (M ⧸ (I • (⊤ : Submodule R M)))] :
    ∃ h : ℤ[X], I.adicGradedLengthSeries M ℤ * (1 - X) ^ Fintype.card σ = h.toPowerSeries := by
  let φ := AssociatedGraded.aevalGradedGenerators I ha
  let : Module (MvPolynomial σ R) (I.AssociatedGradedModule M) :=
    Module.compHom (I.AssociatedGradedModule M) φ.toRingHom
  have : IsScalarTower R (MvPolynomial σ R) (I.AssociatedGradedModule M) :=
    ⟨fun r p m ↦ by
      simp only [MulAction.compHom_smul_def]
      exact (congrArg (· • m) (map_smul φ r p)).trans (smul_assoc r (φ p) m)⟩
  let : Algebra (MvPolynomial σ R) I.AssociatedGraded :=
    RingHom.toAlgebra' φ.toRingHom fun r x ↦ mul_comm (φ.toRingHom r) x
  have : IsScalarTower (MvPolynomial σ R) I.AssociatedGraded (I.AssociatedGradedModule M) :=
    ⟨fun p g x ↦ by
      rw [Algebra.smul_def, mul_smul]
      exact (MulAction.compHom_smul_def
        (φ.toRingHom : MvPolynomial σ R →* I.AssociatedGraded) p (g • x)).symm⟩
  have : Module.Finite (MvPolynomial σ R) I.AssociatedGraded :=
    Module.Finite.of_surjective (Algebra.linearMap (MvPolynomial σ R) I.AssociatedGraded)
      (AssociatedGraded.aevalGradedGenerators_surjective ha hgen)
  have : Module.Finite I.AssociatedGraded (I.AssociatedGradedModule M) :=
    AssociatedGradedModule.moduleFinite_of_finite_quotient
  have : Module.Finite (MvPolynomial σ R) (I.AssociatedGradedModule M) :=
    Module.Finite.trans I.AssociatedGraded (I.AssociatedGradedModule M)
  let ℳ := adicGradedIntGrading I M
  let : DirectSum.Decomposition ℳ := (isInternal_adicGradedIntGrading I M).chooseDecomposition
  -- Apply Hilbert–Serre with the locally constructed polynomial-module and decomposition instances.
  obtain ⟨h, hh⟩ := TauCeti.GradedModule.exists_hilbertSeries_mul_one_sub_X_pow
    ℳ (fun i j p hp m hm ↦ aevalGradedGenerators_smul_mem I M ha i j p hp m hm) 0
  refine ⟨h, ?_⟩
  convert hh using 2
  ext n
  have hlen := DirectSum.length_summand R (I.GradedModulePiece M) n
  have hm_eq : ℳ (0 + (n : ℤ)) = DirectSum.summand R (I.GradedModulePiece M) n := by
    rw [Int.zero_add]
    rfl
  simp only [coeff_adicGradedLengthSeries, coeff_mk]
  rw [hm_eq]
  exact congrArg (fun x : ℕ∞ ↦ (x.toNat : ℤ)) hlen.symm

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

/-- Transporting an integer-coefficient rationality identity for `adicGradedLengthSeries` along
`Int.castRingHom S` for any ring `S`. -/
theorem adicGradedLengthSeries_mul_one_sub_X_pow_map (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] {e : ℕ} {h : ℤ[X]}
    (hh : I.adicGradedLengthSeries M ℤ * (1 - X) ^ e = h.toPowerSeries)
    (S : Type*) [Ring S] :
    I.adicGradedLengthSeries M S * (1 - X) ^ e =
      (h.map (Int.castRingHom S)).toPowerSeries := by
  have hmap := congrArg (PowerSeries.map (Int.castRingHom S)) hh
  simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X,
    map_adicGradedLengthSeries] at hmap
  rw [hmap]
  ext n
  simp [Polynomial.coeff_coe]

/-- Over any ring `S`, if `a : σ → R` generates `I` and `M / IM` is finite over `R`, the
`ENat.toNat`-truncated graded length series `I.adicGradedLengthSeries M S` times
`(1 - X) ^ Fintype.card σ` is a polynomial obtained from `ℤ[X]`. Infinite-length pieces contribute
`0` via `ENat.toNat`; when `I` is finitely generated and `M / IM` has finite length, this is the
genuine graded length series. -/
theorem exists_adicGradedLengthSeries_mul_one_sub_X_pow_map {σ : Type*} [Fintype σ] (I : Ideal R)
    (M : Type*) [AddCommGroup M] [Module R M] {a : σ → R} (ha : ∀ i, a i ∈ I)
    (hgen : I ≤ Ideal.span (Set.range a)) [Module.Finite R (M ⧸ (I • (⊤ : Submodule R M)))]
    (S : Type*) [Ring S] :
    ∃ h : ℤ[X], I.adicGradedLengthSeries M S * (1 - X) ^ Fintype.card σ =
      (h.map (Int.castRingHom S)).toPowerSeries :=
  let ⟨h, hh⟩ := I.exists_adicGradedLengthSeries_mul_one_sub_X_pow M ha hgen
  ⟨h, I.adicGradedLengthSeries_mul_one_sub_X_pow_map M hh S⟩

/-- Over any ring `S`, if `I` is finitely generated and `M / IM` is finite over `R`, the
`ENat.toNat`-truncated graded length series `I.adicGradedLengthSeries M S` times `(1 - X) ^ e` is a
polynomial obtained from `ℤ[X]` for some `e : ℕ`. Infinite-length pieces contribute `0` via
`ENat.toNat`; when `M / IM` has finite length, this is the genuine graded length series. -/
theorem exists_adicGradedLengthSeries_mul_one_sub_X_pow_map_of_fg (I : Ideal R) (M : Type*)
    [AddCommGroup M] [Module R M] (hI : I.FG)
    [Module.Finite R (M ⧸ (I • (⊤ : Submodule R M)))] (S : Type*) [Ring S] :
    ∃ (e : ℕ) (h : ℤ[X]), I.adicGradedLengthSeries M S * (1 - X) ^ e =
      (h.map (Int.castRingHom S)).toPowerSeries :=
  let ⟨e, h, hh⟩ := I.exists_adicGradedLengthSeries_mul_one_sub_X_pow_of_fg M hI
  ⟨e, h, I.adicGradedLengthSeries_mul_one_sub_X_pow_map M hh S⟩

end Rationality

section Polynomial

variable {R : Type*} [CommRing R]

/-- **Existence of the Hilbert–Samuel polynomial.** For any commutative ring `R`, any finitely
generated ideal `I`, and any `R`-module `M` such that `M / IM` has finite length, there exists a
rational polynomial `P : ℚ[X]` agreeing with `n ↦ ℓ_R(M / I ^ (n + 1) M)` for all sufficiently
large `n`. -/
theorem exists_eventually_eval_eq_length (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    (hI : I.FG) (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    ∃ P : ℚ[X], ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) =
      (Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat := by
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hM).1
  obtain ⟨e, h, hh⟩ := I.exists_adicGradedLengthSeries_mul_one_sub_X_pow_map_of_fg M hI ℚ
  exact ⟨(h.map (Int.castRingHom ℚ)).hilbertPoly (e + 1),
    I.eventually_eval_hilbertPoly_eq_of_adicGradedLengthSeries hI hM hh⟩

/-- The **Hilbert–Samuel polynomial** of `M` with respect to `I`: the unique rational polynomial
agreeing with `n ↦ ℓ_R(M / I ^ (n + 1) M)` for all sufficiently large `n : ℕ` when `I` is
finitely generated and `M / IM` has finite length, and `0` otherwise. -/
noncomputable def hilbertSamuelPoly (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :
    ℚ[X] := by
  classical
  exact if h : I.FG ∧ IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))) then
    Classical.choose (exists_eventually_eval_eq_length I M h.1 h.2)
  else 0

/-- If `I` is not finitely generated, `I.hilbertSamuelPoly M = 0`. -/
theorem hilbertSamuelPoly_eq_zero_of_not_fg (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    (hI : ¬ I.FG) : I.hilbertSamuelPoly M = 0 := by
  classical
  simp [hilbertSamuelPoly, hI]

/-- If `M / IM` does not have finite length, `I.hilbertSamuelPoly M = 0`. -/
theorem hilbertSamuelPoly_eq_zero_of_not_isFiniteLength (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] (hM : ¬ IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    I.hilbertSamuelPoly M = 0 := by
  classical
  simp [hilbertSamuelPoly, hM]

/-- For finitely generated `I` with `M / IM` of finite length, `I.hilbertSamuelPoly M` evaluates
to `ℓ_R(M / I ^ (n + 1) M)` for all sufficiently large `n`. -/
theorem eventually_eval_hilbertSamuelPoly_eq_length {I : Ideal R} {M : Type*} [AddCommGroup M]
    [Module R M] (hI : I.FG) (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    ∀ᶠ n : ℕ in atTop, (I.hilbertSamuelPoly M).eval (n : ℚ) =
      (Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat := by
  classical
  rw [hilbertSamuelPoly, dite_eq_left ⟨hI, hM⟩]
  exact Classical.choose_spec (exists_eventually_eval_eq_length I M hI hM)

/-- Uniqueness of the Hilbert–Samuel polynomial: when `I` is finitely generated and `M / IM` has
finite length, any rational polynomial that agrees eventually with `n ↦ ℓ_R(M / I ^ (n + 1) M)`
equals `I.hilbertSamuelPoly M`. -/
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

/-- **Unique existence of the Hilbert–Samuel polynomial.** For finitely generated `I` with
`M / IM` of finite length, there is a unique rational polynomial agreeing eventually with
`n ↦ ℓ_R(M / I ^ (n + 1) M)`. -/
theorem existsUnique_eventually_eval_eq_length (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] (hI : I.FG) (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    ∃! P : ℚ[X], ∀ᶠ n : ℕ in atTop, P.eval (n : ℚ) =
      (Module.length R (M ⧸ (I ^ (n + 1) • (⊤ : Submodule R M)))).toNat :=
  ⟨I.hilbertSamuelPoly M, I.eventually_eval_hilbertSamuelPoly_eq_length hI hM,
    fun _ hP ↦ I.eq_hilbertSamuelPoly_of_eventually_eval_eq hI hM hP⟩

/-- For finitely generated `I` with `M / IM` of finite length, when the graded length series has
numerator `q` and denominator `(1 - X) ^ e`, the Hilbert–Samuel polynomial equals
`q.hilbertPoly (e + 1)`. -/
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
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hM).1
  obtain ⟨h, hh⟩ := I.exists_adicGradedLengthSeries_mul_one_sub_X_pow_map M ha hgen ℚ
  rw [I.hilbertSamuelPoly_eq_hilbertPoly_of_adicGradedLengthSeries hI hM hh]
  exact Order.le_of_lt_succ (Polynomial.degree_hilbertPoly_lt _ _)

/-- If `I` is generated by `e = Fintype.card σ` elements and `M / IM` has finite length, then
the Hilbert–Samuel polynomial has `natDegree ≤ e`. -/
theorem natDegree_hilbertSamuelPoly_le {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    {σ : Type*} [Fintype σ] {a : σ → R} (ha : ∀ i, a i ∈ I)
    (hgen : I ≤ Ideal.span (Set.range a))
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    (I.hilbertSamuelPoly M).natDegree ≤ Fintype.card σ :=
  Polynomial.natDegree_le_of_degree_le (degree_hilbertSamuelPoly_le ha hgen hM)

/-- The Hilbert–Samuel polynomial takes integer values at every integer. -/
theorem exists_int_eval_hilbertSamuelPoly (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
    (z : ℤ) : ∃ m : ℤ, (I.hilbertSamuelPoly M).eval (z : ℚ) = m := by
  by_cases hI : I.FG
  · by_cases hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))
    · have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hM).1
      obtain ⟨e, hq, hh⟩ := I.exists_adicGradedLengthSeries_mul_one_sub_X_pow_map_of_fg M hI ℚ
      rw [I.hilbertSamuelPoly_eq_hilbertPoly_of_adicGradedLengthSeries hI hM hh]
      exact Polynomial.exists_int_eval_hilbertPoly_map_intCast hq (e + 1) z
    · exact ⟨0, by simp [I.hilbertSamuelPoly_eq_zero_of_not_isFiniteLength M hM]⟩
  · exact ⟨0, by simp [I.hilbertSamuelPoly_eq_zero_of_not_fg M hI]⟩

/-- The Hilbert–Samuel polynomial is invariant under linear equivalence. -/
theorem hilbertSamuelPoly_congr (I : Ideal R) {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    I.hilbertSamuelPoly M = I.hilbertSamuelPoly N := by
  have hfin : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))) ↔
      IsFiniteLength R (N ⧸ (I • (⊤ : Submodule R N))) := by
    rw [← Module.length_ne_top_iff, ← Module.length_ne_top_iff,
      TauCeti.length_quotient_smul_top_congr e I]
  by_cases hI : I.FG
  · by_cases hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))
    · refine I.eq_hilbertSamuelPoly_of_eventually_eval_eq hI (hfin.mp hM) ?_
      filter_upwards [I.eventually_eval_hilbertSamuelPoly_eq_length hI hM] with n hn
      rwa [← TauCeti.length_quotient_smul_top_congr e (I ^ (n + 1))]
    · rw [I.hilbertSamuelPoly_eq_zero_of_not_isFiniteLength M hM,
        I.hilbertSamuelPoly_eq_zero_of_not_isFiniteLength N (hfin.not.mp hM)]
  · rw [I.hilbertSamuelPoly_eq_zero_of_not_fg M hI, I.hilbertSamuelPoly_eq_zero_of_not_fg N hI]

/-- Changing scalars along a surjective algebra map preserves the Hilbert–Samuel polynomial for
every finitely generated ideal `I`. -/
theorem hilbertSamuelPoly_map_of_surjective {A M : Type*} [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (hsurj : Function.Surjective (algebraMap R A)) (I : Ideal R) (hI : I.FG) :
    (I.map (algebraMap R A)).hilbertSamuelPoly M = I.hilbertSamuelPoly M := by
  have hfin : IsFiniteLength A (M ⧸ (I.map (algebraMap R A) • (⊤ : Submodule A M))) ↔
      IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))) := by
    rw [← Module.length_ne_top_iff, ← Module.length_ne_top_iff,
      TauCeti.length_quotient_map_smul_top_of_surjective hsurj I]
  by_cases hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))
  · refine (eq_hilbertSamuelPoly_of_eventually_eval_eq (hI.map _) (hfin.mpr hM) ?_).symm
    filter_upwards [I.eventually_eval_hilbertSamuelPoly_eq_length hI hM] with n hn
    have heq : (M ⧸ ((I.map (algebraMap R A)) ^ (n + 1) • (⊤ : Submodule A M))) ≃ₗ[A]
        (M ⧸ ((I ^ (n + 1)).map (algebraMap R A) • (⊤ : Submodule A M))) :=
      Submodule.quotEquivOfEq _ _ (by rw [Ideal.map_pow])
    rw [hn, heq.length_eq, TauCeti.length_quotient_map_smul_top_of_surjective hsurj (I ^ (n + 1))]
  · rw [hilbertSamuelPoly_eq_zero_of_not_isFiniteLength _ M (hfin.not.mpr hM),
      hilbertSamuelPoly_eq_zero_of_not_isFiniteLength _ M hM]

/-- Passing to the quotient by `Module.annihilator R M` preserves the Hilbert–Samuel polynomial for
every finitely generated ideal `I`. -/
theorem hilbertSamuelPoly_map_quotientAnnihilator {M : Type*} [AddCommGroup M] [Module R M]
    (I : Ideal R) (hI : I.FG) :
    let _ := Module.quotientAnnihilator (R := R) (M := M)
    (I.map (Ideal.Quotient.mk (Module.annihilator R M))).hilbertSamuelPoly M =
      I.hilbertSamuelPoly M := by
  let _ := Module.quotientAnnihilator (R := R) (M := M)
  have _ : IsScalarTower R (R ⧸ Module.annihilator R M) M :=
    (Module.isTorsionBySet_annihilator R M).isScalarTower
  exact hilbertSamuelPoly_map_of_surjective Ideal.Quotient.mk_surjective I hI

/-- If `M / IM` is subsingleton, the Hilbert–Samuel polynomial vanishes. -/
theorem hilbertSamuelPoly_eq_zero_of_subsingleton (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] [Subsingleton (M ⧸ (I • (⊤ : Submodule R M)))] :
    I.hilbertSamuelPoly M = 0 := by
  by_cases hI : I.FG
  · have hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))) :=
      Module.length_ne_top_iff.mp (by simp)
    have hsmul : (⊥ : Submodule R M) ⊔ I • (⊤ : Submodule R M) = ⊤ := by
      simpa using Submodule.Quotient.subsingleton_iff.mp inferInstance
    symm
    refine I.eq_hilbertSamuelPoly_of_eventually_eval_eq hI hM ?_
    filter_upwards with n
    have hpow : I ^ (n + 1) • (⊤ : Submodule R M) = ⊤ := by
      simpa using Submodule.sup_pow_smul_top_eq_top hsmul (n + 1)
    simp [hpow]
  · exact I.hilbertSamuelPoly_eq_zero_of_not_fg M hI

/-- For `I = ⊤`, the Hilbert–Samuel polynomial is `0`. -/
@[simp]
theorem hilbertSamuelPoly_top (M : Type*) [AddCommGroup M] [Module R M] :
    (⊤ : Ideal R).hilbertSamuelPoly M = 0 := by
  have : Subsingleton (M ⧸ ((⊤ : Ideal R) • (⊤ : Submodule R M))) :=
    Submodule.Quotient.subsingleton_iff.mpr (by simp)
  exact hilbertSamuelPoly_eq_zero_of_subsingleton ⊤ M

/-- For `I = ⊥`, the Hilbert–Samuel polynomial is the constant `(Module.length R M).toNat`. -/
theorem hilbertSamuelPoly_bot (M : Type*) [AddCommGroup M] [Module R M] :
    (⊥ : Ideal R).hilbertSamuelPoly M = Polynomial.C ((Module.length R M).toNat : ℚ) := by
  have hbot : (⊥ : Ideal R) • (⊤ : Submodule R M) = ⊥ := by simp
  by_cases hM : IsFiniteLength R M
  · have hM' : IsFiniteLength R (M ⧸ ((⊥ : Ideal R) • (⊤ : Submodule R M))) := by
      rw [← Module.length_ne_top_iff, (Submodule.quotEquivOfEqBot _ hbot).length_eq]
      exact Module.length_ne_top_iff.mpr hM
    symm
    refine (⊥ : Ideal R).eq_hilbertSamuelPoly_of_eventually_eval_eq Submodule.fg_bot hM' ?_
    filter_upwards with n
    have hpow : (⊥ : Ideal R) ^ (n + 1) • (⊤ : Submodule R M) = ⊥ := by
      rw [← Submodule.zero_eq_bot, zero_pow (Nat.succ_ne_zero n), zero_smul,
        Submodule.zero_eq_bot]
    rw [Polynomial.eval_C, (Submodule.quotEquivOfEqBot _ hpow).length_eq]
  · have hM' : ¬ IsFiniteLength R (M ⧸ ((⊥ : Ideal R) • (⊤ : Submodule R M))) := by
      rw [← Module.length_ne_top_iff, (Submodule.quotEquivOfEqBot _ hbot).length_eq]
      exact fun htop ↦ hM (Module.length_ne_top_iff.mp htop)
    rw [hilbertSamuelPoly_eq_zero_of_not_isFiniteLength _ _ hM',
      not_ne_iff.mp (Module.length_ne_top_iff.not.mpr hM), ENat.toNat_top, Nat.cast_zero,
      map_zero]

/-- The leading coefficient of the Hilbert–Samuel polynomial is nonnegative. -/
theorem leadingCoeff_hilbertSamuelPoly_nonneg (I : Ideal R) (M : Type*) [AddCommGroup M]
    [Module R M] : 0 ≤ (I.hilbertSamuelPoly M).leadingCoeff := by
  by_cases hI : I.FG
  · by_cases hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))
    · exact Polynomial.leadingCoeff_nonneg_of_eventually_natCast_nonneg
        ((I.eventually_eval_hilbertSamuelPoly_eq_length hI hM).mono fun _ hn ↦
          hn ▸ Nat.cast_nonneg _)
    · simp [I.hilbertSamuelPoly_eq_zero_of_not_isFiniteLength M hM]
  · simp [I.hilbertSamuelPoly_eq_zero_of_not_fg M hI]

/-- If `I` is finitely generated, `M / IM` has finite length and is nontrivial, then
`I.hilbertSamuelPoly M ≠ 0`. -/
theorem hilbertSamuelPoly_ne_zero {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    (hI : I.FG) (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    [Nontrivial (M ⧸ (I • (⊤ : Submodule R M)))] :
    I.hilbertSamuelPoly M ≠ 0 := by
  intro h0
  obtain ⟨N, hN⟩ := eventually_atTop.mp (I.eventually_eval_hilbertSamuelPoly_eq_length hI hM)
  have hlen := hN N le_rfl
  rw [h0, Polynomial.eval_zero, eq_comm, Nat.cast_eq_zero, ENat.toNat_eq_zero] at hlen
  rcases hlen with hzero | htop
  · have hle : Module.length R (M ⧸ (I • (⊤ : Submodule R M))) ≤
        Module.length R (M ⧸ (I ^ (N + 1) • (⊤ : Submodule R M))) :=
      TauCeti.length_quotient_anti (Submodule.smul_mono (Ideal.pow_le_self (Nat.succ_ne_zero N))
        le_rfl)
    rw [hzero, nonpos_iff_eq_zero, Module.length_eq_zero_iff] at hle
    exact not_subsingleton _ hle
  · exact Module.length_ne_top_iff.mpr (I.isFiniteLength_quotient_pow_smul_top hI hM (N + 1)) htop

/-- Whenever `I.hilbertSamuelPoly M ≠ 0`, its leading coefficient is strictly positive. -/
theorem leadingCoeff_hilbertSamuelPoly_pos_of_ne_zero {I : Ideal R} {M : Type*} [AddCommGroup M]
    [Module R M] (hP : I.hilbertSamuelPoly M ≠ 0) :
    0 < (I.hilbertSamuelPoly M).leadingCoeff :=
  lt_of_le_of_ne (leadingCoeff_hilbertSamuelPoly_nonneg I M)
    (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hP))

/-- If `I` is finitely generated and `M / IM` has finite length and is nontrivial, then the
leading coefficient of `I.hilbertSamuelPoly M` is strictly positive. -/
theorem leadingCoeff_hilbertSamuelPoly_pos {I : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]
    (hI : I.FG) (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    [Nontrivial (M ⧸ (I • (⊤ : Submodule R M)))] :
    0 < (I.hilbertSamuelPoly M).leadingCoeff :=
  leadingCoeff_hilbertSamuelPoly_pos_of_ne_zero (I.hilbertSamuelPoly_ne_zero hI hM)

/-- By Nakayama's lemma, if `I` lies in the Jacobson radical of `R` and `M` is finitely generated
and nontrivial, then `M / IM` is nontrivial. -/
theorem nontrivial_quotient_smul_top_of_le_jacobson {I : Ideal R} (hI : I ≤ Ring.jacobson R)
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] [Nontrivial M] :
    Nontrivial (M ⧸ (I • (⊤ : Submodule R M))) :=
  Submodule.Quotient.nontrivial_iff.mpr fun htop ↦
    Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (hI.trans Ideal.ringJacobson_le_jacobson) htop.symm

/-- By Nakayama's lemma, if `I` is finitely generated and lies in the Jacobson radical of `R`, `M`
is finitely generated and nontrivial, and `M / IM` has finite length, then
`I.hilbertSamuelPoly M ≠ 0`. -/
theorem hilbertSamuelPoly_ne_zero_of_le_jacobson {I : Ideal R} {M : Type*} [AddCommGroup M]
    [Module R M] (hI : I.FG) (hI_le : I ≤ Ring.jacobson R)
    [Module.Finite R M] [Nontrivial M]
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M)))) :
    I.hilbertSamuelPoly M ≠ 0 :=
  have := nontrivial_quotient_smul_top_of_le_jacobson hI_le M
  I.hilbertSamuelPoly_ne_zero hI hM

end Polynomial

section Multiplicity

variable {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]

/-- The degree-`d` normalized Hilbert–Samuel multiplicity `d! * coeff_d(P_I(M))`.
When `(I.hilbertSamuelPoly M).natDegree ≤ d`, this is a nonnegative integer
(`Ideal.exists_natCast_hilbertSamuelMult`), agreeing with `d! * leadingCoeff(P_I(M))` in the
top degree `d = (I.hilbertSamuelPoly M).natDegree`. -/
noncomputable def hilbertSamuelMult (d : ℕ) : ℚ :=
  (d.factorial : ℚ) * (I.hilbertSamuelPoly M).coeff d

/-- Formula for the degree-`d` normalized Hilbert–Samuel multiplicity in terms of the degree-`d`
coefficient of `I.hilbertSamuelPoly M`. -/
theorem hilbertSamuelMult_def (d : ℕ) :
    I.hilbertSamuelMult M d = (d.factorial : ℚ) * (I.hilbertSamuelPoly M).coeff d := by
  rw [hilbertSamuelMult]

variable {M}

/-- The normalized Hilbert–Samuel multiplicity is invariant under linear equivalence. -/
theorem hilbertSamuelMult_congr {N : Type*} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (d : ℕ) : I.hilbertSamuelMult M d = I.hilbertSamuelMult N d := by
  simp [hilbertSamuelMult, I.hilbertSamuelPoly_congr e]

/-- Changing scalars along a surjective algebra map preserves the normalized Hilbert–Samuel
multiplicity for every finitely generated ideal `I`. -/
theorem hilbertSamuelMult_map_of_surjective {A : Type*} [CommRing A] [Algebra R A]
    [Module A M] [IsScalarTower R A M] (hsurj : Function.Surjective (algebraMap R A))
    (hI : I.FG) (d : ℕ) :
    (I.map (algebraMap R A)).hilbertSamuelMult M d = I.hilbertSamuelMult M d := by
  simp [hilbertSamuelMult, hilbertSamuelPoly_map_of_surjective hsurj I hI]

/-- Passing to the quotient by `Module.annihilator R M` preserves the normalized Hilbert–Samuel
multiplicity for every finitely generated ideal `I`. -/
theorem hilbertSamuelMult_map_quotientAnnihilator (hI : I.FG) (d : ℕ) :
    let _ := Module.quotientAnnihilator (R := R) (M := M)
    (I.map (Ideal.Quotient.mk (Module.annihilator R M))).hilbertSamuelMult M d =
      I.hilbertSamuelMult M d := by
  let _ := Module.quotientAnnihilator (R := R) (M := M)
  simp [hilbertSamuelMult, hilbertSamuelPoly_map_quotientAnnihilator I hI]

variable {I}

variable (I M) in
/-- If `M / IM` is subsingleton, all normalized multiplicities vanish. -/
theorem hilbertSamuelMult_eq_zero_of_subsingleton [Subsingleton (M ⧸ (I • (⊤ : Submodule R M)))]
    (d : ℕ) : I.hilbertSamuelMult M d = 0 := by
  simp [hilbertSamuelMult, hilbertSamuelPoly_eq_zero_of_subsingleton I M]

/-- The normalized multiplicity vanishes in degrees strictly above `degree(P_I(M))`. -/
theorem hilbertSamuelMult_eq_zero_of_degree_lt {d : ℕ}
    (hd : (I.hilbertSamuelPoly M).degree < d) :
    I.hilbertSamuelMult M d = 0 := by
  simp [hilbertSamuelMult, Polynomial.coeff_eq_zero_of_degree_lt hd]

/-- The normalized multiplicity vanishes in degrees strictly above `natDegree(P_I(M))`. -/
theorem hilbertSamuelMult_eq_zero_of_natDegree_lt {d : ℕ}
    (hd : (I.hilbertSamuelPoly M).natDegree < d) :
    I.hilbertSamuelMult M d = 0 :=
  hilbertSamuelMult_eq_zero_of_degree_lt
    (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hd))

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

/-- In the top degree `d = natDegree(P_I(M))`, whenever `I.hilbertSamuelPoly M ≠ 0`, the
normalized multiplicity is strictly positive. -/
theorem hilbertSamuelMult_pos_of_natDegree_eq_of_ne_zero {d : ℕ}
    (hP : I.hilbertSamuelPoly M ≠ 0) (hd : (I.hilbertSamuelPoly M).natDegree = d) :
    0 < I.hilbertSamuelMult M d := by
  rw [hilbertSamuelMult_eq_factorial_mul_leadingCoeff hd]
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (leadingCoeff_hilbertSamuelPoly_pos_of_ne_zero hP)

/-- In the top degree `d = natDegree(P_I(M))`, when `I` is finitely generated and `M / IM` has
finite length and is nontrivial, the normalized multiplicity is strictly positive. -/
theorem hilbertSamuelMult_pos_of_natDegree_eq (hI : I.FG)
    (hM : IsFiniteLength R (M ⧸ (I • (⊤ : Submodule R M))))
    [Nontrivial (M ⧸ (I • (⊤ : Submodule R M)))] {d : ℕ}
    (hd : (I.hilbertSamuelPoly M).natDegree = d) :
    0 < I.hilbertSamuelMult M d :=
  hilbertSamuelMult_pos_of_natDegree_eq_of_ne_zero (I.hilbertSamuelPoly_ne_zero hI hM) hd

variable (I M) in
/-- For every `d ≥ natDegree(P_I(M))`, the normalized multiplicity `d! * coeff_d(P_I(M))` is an
integer. -/
theorem exists_int_hilbertSamuelMult {d : ℕ} (hd : (I.hilbertSamuelPoly M).natDegree ≤ d) :
    ∃ m : ℤ, I.hilbertSamuelMult M d = m := by
  rcases eq_or_lt_of_le hd with rfl | hlt
  · let P := I.hilbertSamuelPoly M
    have hfact : (fwdDiff (1 : ℚ))^[P.natDegree] P.eval 0 =
        I.hilbertSamuelMult M P.natDegree := by
      rw [hilbertSamuelMult_eq_factorial_mul_leadingCoeff rfl]
      simpa [mul_comm] using congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial P) (0 : ℚ)
    have hsum := fwdDiff_iter_eq_sum_shift (1 : ℚ) P.eval P.natDegree 0
    choose f hf using fun k : ℕ ↦ exists_int_eval_hilbertSamuelPoly I M k
    refine ⟨∑ k ∈ Finset.range (P.natDegree + 1),
      (-1 : ℤ) ^ (P.natDegree - k) * P.natDegree.choose k * f k, ?_⟩
    rw [← hfact, hsum]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [zsmul_eq_mul, zero_add, nsmul_eq_mul, mul_one, ← hf k]
    push_cast
    ring
  · exact ⟨0, by rw [hilbertSamuelMult_eq_zero_of_natDegree_lt hlt, Int.cast_zero]⟩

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

private theorem eventually_hilbertSamuelPoly_squeeze_of_exact [IsNoetherianRing R] (I : Ideal R)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₂]
    {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃} (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) (hM₂ : IsFiniteLength R (M₂ ⧸ (I • (⊤ : Submodule R M₂)))) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      0 ≤ (Polynomial.taylor (-(k : ℚ)) (I.hilbertSamuelPoly M₁)).eval (n : ℚ) ∧
      0 ≤ (I.hilbertSamuelPoly M₁).eval (n : ℚ) ∧
      0 ≤ (I.hilbertSamuelPoly M₃).eval (n : ℚ) ∧
      (Polynomial.taylor (-(k : ℚ)) (I.hilbertSamuelPoly M₁)).eval (n : ℚ) +
          (I.hilbertSamuelPoly M₃).eval (n : ℚ) ≤
        (I.hilbertSamuelPoly M₂).eval (n : ℚ) ∧
      (I.hilbertSamuelPoly M₂).eval (n : ℚ) ≤
        (I.hilbertSamuelPoly M₁).eval (n : ℚ) +
          (I.hilbertSamuelPoly M₃).eval (n : ℚ) := by
  have hI : I.FG := IsNoetherian.noetherian I
  have hM₁ := I.isFiniteLength_quotient_smul_top_of_injective hf hM₂
  have hM₃ := I.isFiniteLength_quotient_smul_top_of_surjective hg hM₂
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul (LinearMap.range f)
  refine ⟨k, ?_⟩
  have hev_shift := (Filter.tendsto_sub_atTop_nat k).eventually
    (I.eventually_eval_hilbertSamuelPoly_eq_length hI hM₁)
  filter_upwards [eventually_ge_atTop k, hev_shift,
    I.eventually_eval_hilbertSamuelPoly_eq_length hI hM₁,
    I.eventually_eval_hilbertSamuelPoly_eq_length hI hM₂,
    I.eventually_eval_hilbertSamuelPoly_eq_length hI hM₃] with n hnk hn1k hn1 hn2 hn3
  obtain ⟨hlow, hupp⟩ := I.length_quotient_pow_squeeze_of_exact hf hg hex hI hM₂ hk hnk
  have hshift : (Polynomial.taylor (-(k : ℚ)) (I.hilbertSamuelPoly M₁)).eval (n : ℚ) =
      (I.hilbertSamuelPoly M₁).eval ((n - k : ℕ) : ℚ) := by
    rw [Polynomial.taylor_eval, Nat.cast_sub hnk, sub_eq_add_neg]
  refine ⟨?_, hn1 ▸ Nat.cast_nonneg _, hn3 ▸ Nat.cast_nonneg _, ?_, ?_⟩
  · rw [hshift, hn1k]
    exact Nat.cast_nonneg _
  · rw [hshift, hn1k, hn3, hn2]
    exact_mod_cast hlow
  · rw [hn1, hn3, hn2]
    exact_mod_cast hupp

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
  have hP2pos : ∀ᶠ n : ℕ in atTop, 0 ≤ P₂.eval (n : ℚ) :=
    hk.mono fun n hn ↦ le_trans (add_nonneg hn.1 hn.2.2.1) hn.2.2.2.1
  have hle_upp : P₂.degree ≤ max P₁.degree P₃.degree :=
    Polynomial.degree_le_max_of_eventually_natCast_le (hk.mono fun _ hn ↦ hn.2.2.2.2) hP2pos
  have hle_low : max P₁.degree P₃.degree ≤ P₂.degree := by
    rw [← Polynomial.degree_taylor P₁ (-(k : ℚ))]
    exact max_le
      (Polynomial.degree_le_of_eventually_natCast_le (hk.mono fun _ hn ↦ hn.1)
        (hk.mono fun _ hn ↦ by linarith [hn.2.2.1, hn.2.2.2.1]))
      (Polynomial.degree_le_of_eventually_natCast_le (hk.mono fun _ hn ↦ hn.2.2.1)
        (hk.mono fun _ hn ↦ by linarith [hn.1, hn.2.2.2.1]))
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
  let Q₁ := Polynomial.taylor (-(k : ℚ)) P₁
  have hQdeg : Q₁.natDegree ≤ d := (Polynomial.natDegree_taylor P₁ _).symm ▸ hd₁
  have hQcoeff : Q₁.coeff d = P₁.coeff d :=
    Polynomial.coeff_taylor_eq_coeff_of_natDegree_le hd₁ (-(k : ℚ))
  have hlow_diff : 0 ≤ (P₂ - (Q₁ + P₃)).coeff d := by
    refine Polynomial.coeff_nonneg_of_eventually_natCast_nonneg_of_natDegree_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le hd ((Polynomial.natDegree_add_le _ _).trans
        (max_le hQdeg hd₃)))) ?_
    exact hk.mono fun n hn ↦ by simpa [Q₁, P₂, P₃] using sub_nonneg.mpr hn.2.2.2.1
  have hupp_diff : 0 ≤ ((P₁ + P₃) - P₂).coeff d := by
    refine Polynomial.coeff_nonneg_of_eventually_natCast_nonneg_of_natDegree_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans
        (max_le hd₁ hd₃)) hd)) ?_
    exact hk.mono fun n hn ↦ by simpa [P₁, P₂, P₃] using sub_nonneg.mpr hn.2.2.2.2
  have hcoeff : P₂.coeff d = P₁.coeff d + P₃.coeff d := by
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add] at hlow_diff hupp_diff
    rw [hQcoeff] at hlow_diff
    linarith
  simpa [hilbertSamuelMult_def, mul_add] using congrArg ((d.factorial : ℚ) * ·) hcoeff

end Exact

end Ideal
