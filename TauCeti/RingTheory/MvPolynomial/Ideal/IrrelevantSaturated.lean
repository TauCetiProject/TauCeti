/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import TauCeti.RingTheory.Ideal.AssociatedPrime.Basic
import TauCeti.RingTheory.MvPolynomial.Quotient.Basic
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Ideals saturated with respect to the variables

An ideal `I` is irrelevant-saturated when membership can be tested after inverting each
variable. In finitely many variables `Ideal.isIrrelevantSaturated_iff_pow_idealOfVars` relates
this to the usual test using powers of the ideal of variables. Such ideals are closed under
intersections and flat coefficient extension in
finitely many variables. Over an infinite field and in finitely many variables, every proper
irrelevant-saturated ideal admits a nonzero linear form that acts injectively on the quotient.
-/

public section

open MvPolynomial
open scoped TensorProduct

namespace Ideal

section CommSemiring

variable {σ R : Type*} [CommSemiring R] {I J : Ideal (MvPolynomial σ R)}

/-- An ideal is saturated with respect to the irrelevant ideal if a polynomial that locally
belongs to it after inverting each variable already belongs to it. -/
def IsIrrelevantSaturated (I : Ideal (MvPolynomial σ R)) : Prop :=
  ∀ f : MvPolynomial σ R, (∀ i : σ, ∃ n : ℕ, X i ^ n * f ∈ I) → f ∈ I

/-- Saturation is equivalent to membership whenever a power of each variable puts a polynomial
in the ideal. -/
theorem isIrrelevantSaturated_iff : I.IsIrrelevantSaturated ↔
    ∀ f : MvPolynomial σ R, (∀ i : σ, ∃ n : ℕ, X i ^ n * f ∈ I) → f ∈ I :=
  Iff.rfl

/-- In finitely many variables, saturation means that if a power of the irrelevant ideal
times a polynomial is contained in `I`, then the polynomial belongs to `I`. -/
theorem isIrrelevantSaturated_iff_pow_idealOfVars [Finite σ] : I.IsIrrelevantSaturated ↔
    ∀ f, (∃ n : ℕ, idealOfVars σ R ^ n * span {f} ≤ I) → f ∈ I := by
  constructor
  · rintro h f ⟨n, hn⟩
    exact h f fun i ↦ ⟨n, hn (Ideal.mul_mem_mul
      (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) n)
      (Ideal.subset_span (Set.mem_singleton f)))⟩
  · intro h f hf
    apply h f
    have hrad : idealOfVars σ R ≤ (I.colon {f}).radical := by
      refine Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)
      obtain ⟨n, hn⟩ := hf i
      exact ⟨n, Submodule.mem_colon_singleton.mpr hn⟩
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (fg_idealOfVars σ R)
    refine ⟨n, Ideal.le_colon_iff.mp ?_⟩
    rwa [Ideal.colon_span]

/-- Cancellation of a fixed variable implies saturation with respect to the irrelevant ideal. -/
theorem isIrrelevantSaturated_of_X_mul_mem (i : σ)
    (hi : ∀ f : MvPolynomial σ R, X i * f ∈ I → f ∈ I) : I.IsIrrelevantSaturated := by
  intro f hf
  obtain ⟨n, hn⟩ := hf i
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    apply ih
    apply hi
    simpa only [pow_succ', mul_assoc] using hn

@[simp]
theorem isIrrelevantSaturated_top : (⊤ : Ideal (MvPolynomial σ R)).IsIrrelevantSaturated :=
  fun _ _ ↦ Submodule.mem_top

/-- The intersection of two irrelevant-saturated ideals is irrelevant-saturated. -/
theorem IsIrrelevantSaturated.inf (hI : I.IsIrrelevantSaturated) (hJ : J.IsIrrelevantSaturated) :
    (I ⊓ J).IsIrrelevantSaturated :=
  fun f hf ↦ ⟨hI f fun i ↦ let ⟨n, hn⟩ := hf i; ⟨n, hn.1⟩,
    hJ f fun i ↦ let ⟨n, hn⟩ := hf i; ⟨n, hn.2⟩⟩

/-- An arbitrary intersection of irrelevant-saturated ideals is irrelevant-saturated. -/
theorem isIrrelevantSaturated_iInf {ι : Sort*} {J : ι → Ideal (MvPolynomial σ R)}
    (h : ∀ j, (J j).IsIrrelevantSaturated) : (⨅ j, J j).IsIrrelevantSaturated := by
  intro f hf
  refine (Submodule.mem_iInf J).2 fun j ↦ h j f fun i ↦ ?_
  obtain ⟨n, hn⟩ := hf i
  exact ⟨n, (Submodule.mem_iInf J).1 hn j⟩

/-- If homogeneous forms of degree at most `N` generate `I`, its degree-`d` piece determines
containment in a saturated ideal `J` for every `d ≥ N`. -/
theorem le_of_forall_isHomogeneous_mem {N d : ℕ}
    (hI : I = span {p | p ∈ I ∧ ∃ n ≤ N, p.IsHomogeneous n})
    (hJ : J.IsIrrelevantSaturated) (hd : N ≤ d)
    (h : ∀ p ∈ I, p.IsHomogeneous d → p ∈ J) : I ≤ J := by
  refine hI.le.trans (span_le.2 fun p ⟨hp, n, hn, hpn⟩ ↦ hJ p fun i ↦ ⟨d - n, ?_⟩)
  refine h _ (I.mul_mem_left _ hp) ?_
  simpa only [one_mul, Nat.sub_add_cancel (hn.trans hd)] using
    (((isHomogeneous_X R i).pow (d - n)).mul hpn)

end CommSemiring

section Field

variable {σ k : Type*} [Finite σ] [Field k]

/-- Over an infinite field and in finitely many variables, the quotient by a proper
irrelevant-saturated ideal admits a nonzero linear form acting injectively. -/
theorem IsIrrelevantSaturated.exists_isHomogeneous_one_forall_mem_of_mul_mem [Infinite k]
    {I : Ideal (MvPolynomial σ k)} (hs : I.IsIrrelevantSaturated) (hI : I ≠ ⊤) :
    ∃ l : MvPolynomial σ k, l.IsHomogeneous 1 ∧ l ≠ 0 ∧
      ∀ f : MvPolynomial σ k, l * f ∈ I → f ∈ I := by
  classical
  let R := MvPolynomial σ k
  let M := R ⧸ I
  let V := homogeneousSubmodule σ k 1
  have : Nontrivial M := Quotient.nontrivial_iff.2 hI
  have hsmul (a f : R) : a • Quotient.mk I f = Quotient.mk I (a * f) := by
    simp only [Quotient.coe_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul]
  have hne (P : Ideal R) (hmem : P ∈ associatedPrimes R M) : ¬ V ≤ P.restrictScalars k := by
    intro hp
    obtain ⟨hP, z, hz⟩ := isAssociatedPrime_iff.1 hmem
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact hP.ne_top (hz.trans Submodule.colon_singleton_zero)
    obtain ⟨f, rfl⟩ := Quotient.mk_surjective z
    apply hz0
    apply Quotient.eq_zero_iff_mem.2
    apply hs f
    intro i
    refine ⟨1, ?_⟩
    have hXi : X i ∈ P := hp (isHomogeneous_X _ _)
    rw [hz, Submodule.mem_colon_singleton, Submodule.mem_bot] at hXi
    exact Quotient.eq_zero_iff_mem.1 (by simpa only [pow_one, ← hsmul] using hXi)
  obtain ⟨l, hl, hreg⟩ := (V.exists_mem_isSMulRegular_iff_of_finite_associatedPrimes
    (associatedPrimes.finite R M)).2 hne
  refine ⟨l, hl, ?_, (isSMulRegular_quotient_iff_mem_of_smul_mem I l).mp hreg⟩
  rintro rfl
  exact zero_ne_one (hreg (a₁ := (0 : M)) (a₂ := 1) (by simp))

end Field

/-- Flat extension of the coefficient ring preserves irrelevant saturation in finitely many
variables. -/
theorem IsIrrelevantSaturated.map_map_algebraMap {σ R S : Type*} [Finite σ] [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S] {I : Ideal (MvPolynomial σ R)}
    (h : I.IsIrrelevantSaturated) :
    (I.map (MvPolynomial.map (algebraMap R S))).IsIrrelevantSaturated := by
  classical
  let A := MvPolynomial σ R
  let M := A ⧸ I
  let J := I.map (MvPolynomial.map (algebraMap R S))
  let e := I.tensorQuotientMvPolynomialEquiv (B := S)
  intro f hf
  choose n hn using hf
  let x (i : σ) := Quotient.mk I (X i ^ n i)
  let q : M →ₗ[R] σ → M := LinearMap.pi fun i ↦ LinearMap.mulLeft R (x i)
  have hq_apply (z : M) (i : σ) : q z i = x i * z := by
    rw [LinearMap.pi_apply, LinearMap.mulLeft_apply]
  have hq : Function.Injective q := by
    refine (injective_iff_map_eq_zero q).2 ?_
    rintro z hz
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
    apply Quotient.eq_zero_iff_mem.2
    apply h
    intro i
    refine ⟨n i, Quotient.eq_zero_iff_mem.1 ?_⟩
    rw [map_mul, ← hq_apply, hz, Pi.zero_apply]
  let qS : S ⊗[R] M →ₗ[R] (σ → S ⊗[R] M) :=
    LinearMap.pi fun i ↦ (LinearMap.mulLeft R (x i)).lTensor S
  have hqS : Function.Injective qS :=
    (TensorProduct.pi_lTensor_injective_iff (N := S) fun i ↦ LinearMap.mulLeft R (x i)).2
      (Module.Flat.lTensor_preserves_injective_linearMap (M := S) q hq)
  have ht (w : S ⊗[R] M) (i : σ) :
      e (qS w i) = Quotient.mk J (X i ^ n i) * e w := by
    simp only [qS, LinearMap.pi_apply]
    induction w with
    | add a b ha hb => simp [ha, hb, mul_add]
    | tmul a z =>
      obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
      simp only [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, x, e, ← map_mul]
      rw [Ideal.tensorQuotientMvPolynomialEquiv_tmul, Ideal.tensorQuotientMvPolynomialEquiv_tmul]
      simp only [map_mul, map_pow, map_X, J, mul_smul_comm]
  let w := e.symm (Quotient.mk J f)
  have hw : qS w = qS 0 := by
    ext i
    apply e.injective
    rw [map_zero qS, Pi.zero_apply, map_zero, ht, e.apply_symm_apply, ← map_mul]
    exact Quotient.eq_zero_iff_mem.2 (hn i)
  apply Quotient.eq_zero_iff_mem.1
  simpa only [w, e.apply_symm_apply, map_zero] using congrArg e (hqS hw)

end Ideal
