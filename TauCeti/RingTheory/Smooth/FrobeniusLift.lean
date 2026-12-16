/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import TauCeti.RingTheory.DeltaRing.Basic

import Mathlib.NumberTheory.Multiplicity
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.Ideal.Operations

/-!
# Frobenius-compatible lifts of residue points

Let `R` be a `p`-adically complete ring with a ring automorphism `F`, for instance the Witt vectors
`W(k)` of a perfect ring `k` of characteristic `p` with their Frobenius. Let `A` be an `R`-algebra
with a Frobenius lift `σ` that is `F`-semilinear, `σ (r • 1) = F r • 1`. If `A` is formally smooth
over `R`, for instance the coordinate ring of a smooth affine scheme over `W(k)`, then every residue
point `a : A →ₐ[R] R ⧸ p` has exactly one lift to an `R`-point `P : A →ₐ[R] R` that intertwines the
Frobenius lifts, `P ∘ σ = F ∘ P`
(`TauCeti.DeltaRing.IsFrobeniusLift.existsUnique_mkₐ_comp_eq_and_semiconj`). This lift is
`TauCeti.frobeniusCompatibleLift`. It is not an arbitrary lift of `a`: over the affine line with
`σ (t) = t ^ p`, the compatible lift of a point is its Teichmüller representative.

The automorphism `F` is not assumed to lift the `p`-th power map modulo `p`. If `A` has a residue
point, this follows from the semilinearity of `σ`
(`TauCeti.DeltaRing.IsFrobeniusLift.of_semiconj_algebraMap`).

The construction is a contraction argument. For an `R`-point `Q`, the Frobenius twist
`F⁻¹ ∘ Q ∘ σ` is again an `R`-point. Two ring homomorphisms `Q, Q'` that agree modulo `p ^ m`,
`m ≥ 1`, agree modulo `p ^ (m + 1)` after precomposition with `σ`, because
`σ x ≡ x ^ p` modulo `p` and `u ≡ v` modulo `p ^ m` gives `u ^ p ≡ v ^ p` modulo `p ^ (m + 1)`
(`TauCeti.DeltaRing.IsFrobeniusLift.pow_succ_dvd_map_sub_map`). So the iterated twists of any
lift of `a` converge `p`-adically, and their limit is the compatible lift. The same estimate
shows that two compatible ring homomorphisms which agree modulo `p` agree modulo every power of
`p`, hence are equal (`TauCeti.DeltaRing.IsFrobeniusLift.ringHom_eq_of_semiconj`). Formal
smoothness is only used to produce some lift of `a`; existence from any given lift holds for every
`R`-algebra (`TauCeti.DeltaRing.IsFrobeniusLift.exists_dvd_sub_and_semiconj`).

Compatible lifts are natural: an `R`-algebra map intertwining the Frobenius lifts carries the
compatible lift of a residue point to that of its image (`TauCeti.frobeniusCompatibleLift_comp`).
Specializing coefficient objects over a smooth base along these points compares relative and
absolute Frobenius structures.

## References

* M. Asakura and K. Miyatani, *Milnor K-theory, F-isocrystals and syntomic regulators*,
  arXiv:2007.14255, Lemma 3.8.
-/

public section

namespace TauCeti

open Function

noncomputable section

variable {R A : Type*} [CommRing R] [CommRing A] {p : ℕ}

namespace DeltaRing.IsFrobeniusLift

variable {σ : A →+* A}

/-- If `σ` is a Frobenius lift and two ring homomorphisms `Q, Q'` agree modulo `p ^ m` with
`m ≠ 0`, then `Q ∘ σ` and `Q' ∘ σ` agree modulo `p ^ (m + 1)`. -/
theorem pow_succ_dvd_map_sub_map (hσ : IsFrobeniusLift p σ) {S : Type*} [CommRing S]
    {Q Q' : A →+* S} {m : ℕ} (hm : m ≠ 0) (h : ∀ x, (p : S) ^ m ∣ Q x - Q' x) (x : A) :
    (p : S) ^ (m + 1) ∣ Q (σ x) - Q' (σ x) := by
  obtain ⟨y, hy⟩ := (isFrobeniusLift_iff_exists σ).mp hσ x
  -- `σ x = x ^ p + p y`; the `p`-th powers gain a factor `p` from the geometric sum.
  have hpow : (p : S) ^ (m + 1) ∣ Q x ^ p - Q' x ^ p := by
    have := mul_dvd_mul (dvd_geom_sum₂_self ((dvd_pow_self _ hm).trans (h x))) (h x)
    rwa [geom_sum₂_mul, ← pow_succ'] at this
  have hlin : (p : S) ^ (m + 1) ∣ p * Q y - p * Q' y := by
    rw [← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ (h y)
  simp only [hy, map_add, map_pow, map_mul, map_natCast]
  convert dvd_add hpow hlin using 1
  ring

/-- **Uniqueness of Frobenius-compatible points.** Let `R` be `p`-adically separated with an
automorphism `F`, and `σ` a Frobenius lift on `A`. Two ring homomorphisms `P, P' : A →+* R` with
`P ∘ σ = F ∘ P` and `P' ∘ σ = F ∘ P'` that agree modulo `p` are equal. -/
theorem ringHom_eq_of_semiconj [IsHausdorff (Ideal.span {(p : R)}) R]
    (hσ : IsFrobeniusLift p σ) {F : R ≃+* R} {P P' : A →+* R} (hP : Semiconj P σ F)
    (hP' : Semiconj P' σ F) (h : ∀ x, (p : R) ∣ P x - P' x) : P = P' := by
  have key : ∀ n x, (p : R) ^ (n + 1) ∣ P x - P' x := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro x
      have := map_dvd (F.symm : R →+* R) (hσ.pow_succ_dvd_map_sub_map n.succ_ne_zero ih x)
      simpa [hP x, hP' x] using this
  refine RingHom.ext fun x ↦
    sub_eq_zero.mp (IsHausdorff.eq_zero_of_forall_pow_dvd (p : R) fun n ↦ ?_)
  cases n with
  | zero => simp
  | succ n => exact key n x

variable [Algebra R A]

/-- The Frobenius twist `F⁻¹ ∘ Q ∘ σ` of an `R`-point `Q`, for an `F`-semilinear `σ`. -/
private def twist (F : R ≃+* R) (σ : A →+* A) (hσF : Semiconj (algebraMap R A) F σ)
    (Q : A →ₐ[R] R) : A →ₐ[R] R :=
  { (F.symm : R →+* R).comp ((Q : A →+* R).comp σ) with
    commutes' r := by simp [← hσF r] }

private theorem twist_apply (F : R ≃+* R) (σ : A →+* A) (hσF : Semiconj (algebraMap R A) F σ)
    (Q : A →ₐ[R] R) (x : A) : twist F σ hσF Q x = F.symm (Q (σ x)) :=
  rfl

/-- A Frobenius twist improves a congruence modulo `p ^ m`, `m ≠ 0`, by one power of `p`. -/
private theorem pow_succ_dvd_twist_sub_twist (hσ : IsFrobeniusLift p σ) {F : R ≃+* R}
    (hσF : Semiconj (algebraMap R A) F σ) {Q₁ Q₂ : A →ₐ[R] R} {m : ℕ} (hm : m ≠ 0)
    (h : ∀ x, (p : R) ^ m ∣ Q₁ x - Q₂ x) (x : A) :
    (p : R) ^ (m + 1) ∣ twist F σ hσF Q₁ x - twist F σ hσF Q₂ x := by
  have := map_dvd (F.symm : R →+* R)
    (hσ.pow_succ_dvd_map_sub_map (Q := (Q₁ : A →+* R)) (Q' := Q₂) hm h x)
  simpa [twist_apply] using this

/-- If `P₀ ∘ σ ≡ F ∘ P₀` modulo `p`, the Frobenius twist of `P₀` is congruent to `P₀` modulo `p`. -/
private theorem dvd_twist_sub {F : R ≃+* R} (hσF : Semiconj (algebraMap R A) F σ)
    {P₀ : A →ₐ[R] R} (h₀ : ∀ x, (p : R) ∣ P₀ (σ x) - F (P₀ x)) (x : A) :
    (p : R) ∣ twist F σ hσF P₀ x - P₀ x := by
  simpa [twist_apply] using map_dvd (F.symm : R →+* R) (h₀ x)

/-- If `P₀ ∘ σ ≡ F ∘ P₀` modulo `p`, the iterated Frobenius twists of `P₀` form a `p`-adic Cauchy
sequence: the `m`-th and `n`-th agree modulo `p ^ m` for `m ≤ n`. -/
private theorem pow_dvd_iterate_twist_sub (hσ : IsFrobeniusLift p σ) {F : R ≃+* R}
    (hσF : Semiconj (algebraMap R A) F σ) {P₀ : A →ₐ[R] R}
    (h₀ : ∀ x, (p : R) ∣ P₀ (σ x) - F (P₀ x)) {m n : ℕ} (hmn : m ≤ n) (x : A) :
    (p : R) ^ m ∣ (twist F σ hσF)^[n] P₀ x - (twist F σ hσF)^[m] P₀ x := by
  set T := twist F σ hσF
  have hstep (n : ℕ) (x : A) : (p : R) ^ (n + 1) ∣ T^[n + 1] P₀ x - T^[n] P₀ x := by
    induction n generalizing x with
    | zero => simpa [T] using dvd_twist_sub hσF h₀ x
    | succ n ih =>
      simp only [iterate_succ_apply' T (n + 1), iterate_succ_apply' T n] at ih ⊢
      exact pow_succ_dvd_twist_sub_twist hσ hσF n.succ_ne_zero ih x
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [← sub_add_sub_cancel _ (T^[n] P₀ x)]
    exact dvd_add ((pow_dvd_pow _ (by omega)).trans (hstep n x)) ih

/-- **Existence of Frobenius-compatible points.** Let `R` be `p`-adically complete with an
automorphism `F`, and `σ` an `F`-semilinear Frobenius lift on an `R`-algebra `A`. If an `R`-point
`P₀` satisfies `P₀ ∘ σ ≡ F ∘ P₀` modulo `p`, then some `R`-point `P` congruent to `P₀` modulo `p`
satisfies `P ∘ σ = F ∘ P`. -/
theorem exists_dvd_sub_and_semiconj [IsAdicComplete (Ideal.span {(p : R)}) R]
    (hσ : IsFrobeniusLift p σ) {F : R ≃+* R} (hσF : Semiconj (algebraMap R A) F σ)
    {P₀ : A →ₐ[R] R} (h₀ : ∀ x, (p : R) ∣ P₀ (σ x) - F (P₀ x)) :
    ∃ P : A →ₐ[R] R, (∀ x, (p : R) ∣ P x - P₀ x) ∧ Semiconj P σ F := by
  set T := twist F σ hσF
  have hle {m n : ℕ} (hmn : m ≤ n) (x : A) := pow_dvd_iterate_twist_sub hσ hσF h₀ hmn x
  -- The reductions of the iterated twists form a compatible system modulo the powers of `p`;
  -- `P` is their limit.
  let f (n : ℕ) : A →ₐ[R] R ⧸ Ideal.span {(p : R)} ^ n := (Ideal.Quotient.mkₐ R _).comp (T^[n] P₀)
  have hf {m n : ℕ} (hmn : m ≤ n) :
      (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hmn)).comp (f n) = f m := by
    ext x
    simpa [f, Ideal.Quotient.eq, Ideal.mem_span_singleton_pow_iff] using hle hmn x
  set P := IsAdicComplete.liftAlgHom (Ideal.span {(p : R)}) f hf
  have hP (n : ℕ) (x : A) : (p : R) ^ n ∣ P x - T^[n] P₀ x := by
    rw [← Ideal.mem_span_singleton_pow_iff, ← Ideal.Quotient.eq]
    simpa only [f, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] using
      IsAdicComplete.mk_liftAlgHom _ f hf n x
  refine ⟨P, fun x ↦ ?_, fun x ↦
    sub_eq_zero.mp (IsHausdorff.eq_zero_of_forall_pow_dvd (p : R) fun n ↦ ?_)⟩
  · have := dvd_add (pow_one (p : R) ▸ hP 1 x) (dvd_twist_sub hσF h₀ x)
    rwa [iterate_one, sub_add_sub_cancel] at this
  · -- Modulo `p ^ (n + 2)`: `P (σ x) ≡ T^[n + 1] P₀ (σ x) = F (T^[n + 2] P₀ x) ≡ F (P x)`.
    have h₁ := hσ.pow_succ_dvd_map_sub_map (Q := (P : A →+* R)) (Q' := T^[n + 1] P₀)
      n.succ_ne_zero (hP (n + 1)) x
    have h₂ := map_dvd (F : R →+* R) (hP (n + 2) x)
    have hF : F (T^[n + 2] P₀ x) = T^[n + 1] P₀ (σ x) := by
      rw [iterate_succ_apply', twist_apply, RingEquiv.apply_symm_apply]
    simp only [RingHom.coe_coe, map_sub, map_pow, map_natCast, hF] at h₁ h₂
    have := dvd_sub h₁ h₂
    rw [sub_sub_sub_cancel_right] at this
    exact (pow_dvd_pow _ (by omega)).trans this

/-- Let `σ` be a Frobenius lift on an `R`-algebra `A` that is semilinear for a ring endomorphism `F`
of `R`. If `A` has a residue point `a : A →ₐ[R] R ⧸ p`, then `F` is a Frobenius lift. -/
theorem of_semiconj_algebraMap (hσ : IsFrobeniusLift p σ) {F : R →+* R}
    (hσF : Semiconj (algebraMap R A) F σ) (a : A →ₐ[R] R ⧸ Ideal.span {(p : R)}) :
    IsFrobeniusLift p F := by
  have hp : (p : R ⧸ Ideal.span {(p : R)}) = 0 := by
    simpa using Ideal.Quotient.mk_singleton_self (p : R)
  refine (isFrobeniusLift_iff_mk_eq F).mpr fun r ↦ ?_
  -- Apply `a` to the congruence `σ (r • 1) ≡ (r • 1) ^ p` modulo `p`.
  have h := map_dvd a (hσ.dvd_sub_pow (algebraMap R A r))
  simpa [← hσF r, hp, sub_eq_zero] using h

/-- **Frobenius-compatible lifts of residue points.** Let `R` be `p`-adically complete with an
automorphism `F`, and `σ` an `F`-semilinear Frobenius lift on a formally smooth `R`-algebra `A`.
Every residue point `a : A →ₐ[R] R ⧸ p` has exactly one lift to an `R`-point `P` with
`P ∘ σ = F ∘ P`. -/
theorem existsUnique_mkₐ_comp_eq_and_semiconj [IsAdicComplete (Ideal.span {(p : R)}) R]
    [Algebra.FormallySmooth R A] (hσ : IsFrobeniusLift p σ) {F : R ≃+* R}
    (hσF : Semiconj (algebraMap R A) F σ) (a : A →ₐ[R] R ⧸ Ideal.span {(p : R)}) :
    ∃! P : A →ₐ[R] R, (Ideal.Quotient.mkₐ R _).comp P = a ∧ Semiconj P σ F := by
  have hF : IsFrobeniusLift p (F : R →+* R) := hσ.of_semiconj_algebraMap hσF a
  obtain ⟨P₀, hP₀⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete a
  -- Modulo `p`, both `P₀ (σ x)` and `F (P₀ x)` are `P₀ x ^ p`.
  have h₀ (x : A) : (p : R) ∣ P₀ (σ x) - F (P₀ x) := by
    have h₁ := map_dvd (P₀ : A →+* R) (hσ.dvd_sub_pow x)
    have h₂ := hF.dvd_sub_pow (P₀ x)
    simp only [RingHom.coe_coe, map_sub, map_pow, map_natCast] at h₁ h₂
    simpa using dvd_sub h₁ h₂
  obtain ⟨P, hPP₀, hP⟩ := hσ.exists_dvd_sub_and_semiconj hσF h₀
  have hred : (Ideal.Quotient.mkₐ R (Ideal.span {(p : R)})).comp P =
      (Ideal.Quotient.mkₐ R _).comp P₀ := by
    ext x
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact hPP₀ x
  refine ⟨P, ⟨hred.trans hP₀, hP⟩, fun P' ⟨hP'₀, hP'⟩ ↦ ?_⟩
  refine AlgHom.toRingHom_injective (hσ.ringHom_eq_of_semiconj hP' hP fun x ↦ ?_)
  have := congr($(hP'₀.trans (hred.trans hP₀).symm) x)
  simpa [Ideal.Quotient.eq, Ideal.mem_span_singleton] using this

end DeltaRing.IsFrobeniusLift

open DeltaRing

variable [Algebra R A] [IsAdicComplete (Ideal.span {(p : R)}) R] [Algebra.FormallySmooth R A]
  {σ : A →+* A} {F : R ≃+* R}

/-- The Frobenius-compatible lift of a residue point `a : A →ₐ[R] R ⧸ p`: the unique `R`-point
`P` lifting `a` with `P ∘ σ = F ∘ P`, where `σ` is an `F`-semilinear Frobenius lift on the
formally smooth `R`-algebra `A` and `R` is `p`-adically complete. -/
def frobeniusCompatibleLift (hσ : IsFrobeniusLift p σ) (hσF : Semiconj (algebraMap R A) F σ)
    (a : A →ₐ[R] R ⧸ Ideal.span {(p : R)}) : A →ₐ[R] R :=
  (hσ.existsUnique_mkₐ_comp_eq_and_semiconj hσF a).exists.choose

variable (hσ : IsFrobeniusLift p σ) (hσF : Semiconj (algebraMap R A) F σ)
  (a : A →ₐ[R] R ⧸ Ideal.span {(p : R)})

/-- The Frobenius-compatible lift of `a` reduces to `a` modulo `p`. -/
@[simp]
theorem mkₐ_comp_frobeniusCompatibleLift :
    (Ideal.Quotient.mkₐ R _).comp (frobeniusCompatibleLift hσ hσF a) = a :=
  (hσ.existsUnique_mkₐ_comp_eq_and_semiconj hσF a).exists.choose_spec.1

/-- Pointwise form of `TauCeti.mkₐ_comp_frobeniusCompatibleLift`. -/
@[simp]
theorem mk_frobeniusCompatibleLift (x : A) :
    Ideal.Quotient.mk _ (frobeniusCompatibleLift hσ hσF a x) = a x :=
  congr($(mkₐ_comp_frobeniusCompatibleLift hσ hσF a) x)

/-- The Frobenius-compatible lift intertwines the Frobenius lifts: `P (σ x) = F (P x)`. -/
theorem semiconj_frobeniusCompatibleLift :
    Semiconj (frobeniusCompatibleLift hσ hσF a) σ F :=
  (hσ.existsUnique_mkₐ_comp_eq_and_semiconj hσF a).exists.choose_spec.2

/-- Pointwise form of `TauCeti.semiconj_frobeniusCompatibleLift`. -/
@[simp]
theorem frobeniusCompatibleLift_map (x : A) :
    frobeniusCompatibleLift hσ hσF a (σ x) = F (frobeniusCompatibleLift hσ hσF a x) :=
  semiconj_frobeniusCompatibleLift hσ hσF a x

/-- An `R`-point lifting `a` and intertwining the Frobenius lifts is the Frobenius-compatible
lift of `a`. -/
theorem eq_frobeniusCompatibleLift {P : A →ₐ[R] R} (hPa : (Ideal.Quotient.mkₐ R _).comp P = a)
    (hP : Semiconj P σ F) : P = frobeniusCompatibleLift hσ hσF a :=
  (hσ.existsUnique_mkₐ_comp_eq_and_semiconj hσF a).unique ⟨hPa, hP⟩
    ⟨mkₐ_comp_frobeniusCompatibleLift hσ hσF a, semiconj_frobeniusCompatibleLift hσ hσF a⟩

/-- Naturality of Frobenius-compatible lifts: an `R`-algebra map `f : A →ₐ[R] B` with
`f ∘ σ = τ ∘ f` carries the compatible lift of a residue point `b` of `B` to the compatible lift
of the residue point `b ∘ f` of `A`. -/
theorem frobeniusCompatibleLift_comp {B : Type*} [CommRing B] [Algebra R B]
    [Algebra.FormallySmooth R B] {τ : B →+* B} (hτ : IsFrobeniusLift p τ)
    (hτF : Semiconj (algebraMap R B) F τ) (b : B →ₐ[R] R ⧸ Ideal.span {(p : R)}) (f : A →ₐ[R] B)
    (hf : Semiconj f σ τ) :
    (frobeniusCompatibleLift hτ hτF b).comp f = frobeniusCompatibleLift hσ hσF (b.comp f) :=
  eq_frobeniusCompatibleLift hσ hσF _
    (by rw [← AlgHom.comp_assoc, mkₐ_comp_frobeniusCompatibleLift])
    fun x ↦ by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hf x]
      exact semiconj_frobeniusCompatibleLift hτ hτF b (f x)

end

end TauCeti
