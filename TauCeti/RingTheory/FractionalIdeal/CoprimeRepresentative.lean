/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Coprime integral multiples of invertible fractional ideals

Let `R` be a nontrivial commutative ring with total fraction ring `K`, and let `𝔞` be an ideal of
`R` contained in only finitely many maximal ideals, for instance an ideal with finite quotient ring
(`Ideal.finite_setOfPred_isMaximal_and_le`). Every invertible fractional ideal `J` of `R` then has
a nonzero multiple `a J` which is an integral ideal of `R` coprime to `𝔞`.

No domain or Dedekind hypothesis is made, and non-invertible ideals play no role. The motivating
case is a non-maximal order `O` in a number field and the conductor of `O`.

The element `a` is built by the Chinese remainder theorem. At each maximal ideal `P ⊇ 𝔞`, the
equation `J⁻¹ J = R` provides `y_P ∈ J⁻¹` and `x_P ∈ J` with `y_P x_P ∉ P`. Choosing `e_P ∈ R`
congruent to `1` modulo `P` and to `0` modulo the other maximal ideals containing `𝔞`, the element
`a = ∑ e_P y_P` of `J⁻¹` satisfies `a x_P ≡ y_P x_P` modulo `P`, so `a J` lies in none of them.

## Main results

* `FractionalIdeal.exists_mem_inv_exists_mem_mul_notMem`: for an invertible fractional ideal `J`
  and a proper ideal `P`, some product `y * x` with `y ∈ J⁻¹`, `x ∈ J` is an element of `R`
  outside `P`.
* `FractionalIdeal.exists_mem_inv_forall_exists_mem_mul_notMem`: for a finite set `S` of maximal
  ideals, a single `a ∈ J⁻¹` has, for each `P ∈ S`, some `a * x` with `x ∈ J` that is an element
  of `R` outside `P`.
* `FractionalIdeal.exists_coeIdeal_eq_spanSingleton_mul_and_sup_eq_top`: an invertible fractional
  ideal has a nonzero multiple which is an integral ideal coprime to `𝔞`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §7, Corollary 7.17 (orders in quadratic fields).
* G. S. Kopp and J. C. Lagarias, *Class Field Theory for Orders of Number Fields*, §2.
-/

open scoped nonZeroDivisors

public section

namespace FractionalIdeal

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- For an invertible fractional ideal `J`, some product `y * x` with `y ∈ J⁻¹` and `x ∈ J` is
an element of `R` outside a given proper ideal `P`. -/
theorem exists_mem_inv_exists_mem_mul_notMem (J : (FractionalIdeal R⁰ K)ˣ)
    {P : Ideal R} (hP : P ≠ ⊤) :
    ∃ y ∈ (↑J⁻¹ : FractionalIdeal R⁰ K), ∃ x ∈ (J : FractionalIdeal R⁰ K),
      ∃ r : R, algebraMap R K r = y * x ∧ r ∉ P := by
  by_contra! h
  have hle : (↑J⁻¹ : FractionalIdeal R⁰ K) * J ≤ (P : FractionalIdeal R⁰ K) := by
    refine mul_le.mpr fun y hy x hx => ?_
    obtain ⟨r, hr⟩ := (mem_one_iff R⁰).mp (J.inv_mul ▸ mul_mem_mul hy hx)
    exact (mem_coeIdeal R⁰).mpr ⟨r, h y hy x hx r hr, hr⟩
  exact hP (top_le_iff.mp ((coeIdeal_le_coeIdeal K).mp (by simpa using hle)))

/-- For an invertible fractional ideal `J` and a finite set `S` of maximal ideals, a single
`a ∈ J⁻¹` has, for each `P ∈ S`, a product `a * x` with `x ∈ J` that is an element of `R` outside
`P`. -/
theorem exists_mem_inv_forall_exists_mem_mul_notMem (J : (FractionalIdeal R⁰ K)ˣ)
    {S : Set (Ideal R)} (hS : S.Finite) (hmax : ∀ P ∈ S, P.IsMaximal) :
    ∃ a ∈ (↑J⁻¹ : FractionalIdeal R⁰ K), ∀ P ∈ S, ∃ x ∈ (J : FractionalIdeal R⁰ K),
      ∃ s : R, algebraMap R K s = a * x ∧ s ∉ P := by
  classical
  have : Fintype S := hS.fintype
  -- Choose `y P ∈ J⁻¹`, `x P ∈ J` with `y P * x P = r P ∉ P` for each `P ∈ S`.
  choose y hy x hx r hr hrP using fun P : S => exists_mem_inv_exists_mem_mul_notMem J
    (hmax P P.property).ne_top
  -- Chinese remainder theorem: `e P ≡ 1` modulo `P` and `e P ≡ 0` modulo every other `Q`.
  have hcop : Pairwise (Function.onFun IsCoprime fun P : S => (P : Ideal R)) := fun P Q hPQ =>
    Ideal.isCoprime_iff_sup_eq.mpr ((hmax P P.property).coprime_of_ne (hmax Q Q.property)
      (Subtype.coe_injective.ne hPQ))
  choose e he using fun P : S => Ideal.exists_forall_sub_mem_ideal hcop (Pi.single P 1)
  -- The element `a = ∑ e P * y P` of `J⁻¹` satisfies `a * x P ∉ P` for every `P`.
  set a : K := ∑ Q, algebraMap R K (e Q) * y Q
  have ha : a ∈ (↑J⁻¹ : FractionalIdeal R⁰ K) := Submodule.sum_mem _ fun Q _ =>
    Algebra.smul_def (e Q) (y Q) ▸ Submodule.smul_mem _ _ (hy Q)
  refine ⟨a, ha, fun P' hP' => ?_⟩
  set P : S := ⟨P', hP'⟩
  refine ⟨x P, hx P, ?_⟩
  choose t ht using fun Q : S =>
    (mem_one_iff R⁰).mp (J.inv_mul ▸ mul_mem_mul (hy Q) (hx P))
  have htP : t P = r P := IsFractionRing.injective R K (by rw [ht, hr])
  -- `algebraMap (∑ e Q * t Q) = ∑ e Q * (y Q * x P) = a * x P`.
  have hs : algebraMap R K (∑ Q, e Q * t Q) = a * x P := by
    simp only [map_sum, map_mul, ht, a, Finset.sum_mul, mul_assoc]
  refine ⟨∑ Q, e Q * t Q, hs, fun hsP => hrP P ?_⟩
  -- `∑ e Q * t Q - t P = ∑ (e Q - δ_{QP}) * t Q` lies in `P`.
  have hsub : ∑ Q, e Q * t Q - t P ∈ (P : Ideal R) := by
    have : ∑ Q, e Q * t Q - t P = ∑ Q, (e Q - (Pi.single Q 1 : S → R) P) * t Q := by
      simp [sub_mul, Pi.single_apply]
    exact this ▸ sum_mem fun Q _ => Ideal.mul_mem_right _ _ (he Q P)
  simpa [htP] using (P : Ideal R).sub_mem hsP hsub

variable [Nontrivial R]

/-- **Coprime representatives.** Let `J` be an invertible fractional ideal of a nontrivial ring
`R`, and let `𝔞` be an ideal of `R` contained in only finitely many maximal ideals. Then `J` has a
nonzero multiple `a J` which is an integral ideal of `R` coprime to `𝔞`. -/
theorem exists_coeIdeal_eq_spanSingleton_mul_and_sup_eq_top (J : (FractionalIdeal R⁰ K)ˣ)
    {𝔞 : Ideal R} (h𝔞 : {P : Ideal R | P.IsMaximal ∧ 𝔞 ≤ P}.Finite) :
    ∃ a : K, a ≠ 0 ∧ ∃ I : Ideal R,
      (I : FractionalIdeal R⁰ K) = spanSingleton R⁰ a * J ∧ I ⊔ 𝔞 = ⊤ := by
  classical
  -- Every `a ∈ J⁻¹` makes `a J` integral.
  have hint {a : K} (ha : a ∈ (↑J⁻¹ : FractionalIdeal R⁰ K)) :
      ∃ I : Ideal R, (I : FractionalIdeal R⁰ K) = spanSingleton R⁰ a * J :=
    le_one_iff_exists_coeIdeal.mp <| J.inv_mul ▸ mul_le_mul_left
      (spanSingleton_le_iff_mem.mpr ha) _
  -- A product `a * x` which is an element of `R` outside an ideal forces `a ≠ 0`.
  have hne {a x : K} {s : R} {P : Ideal R} (hs : algebraMap R K s = a * x) (hsP : s ∉ P) :
      a ≠ 0 := by
    rintro rfl
    rw [zero_mul, IsFractionRing.to_map_eq_zero_iff] at hs
    exact hsP (hs ▸ P.zero_mem)
  by_cases htop : 𝔞 = ⊤
  · obtain ⟨a, ha, x, _, r, hr, hr0⟩ := exists_mem_inv_exists_mem_mul_notMem J
      (P := ⊥) bot_ne_top
    obtain ⟨I, hI⟩ := hint ha
    exact ⟨a, hne hr hr0, I, hI, by rw [htop, sup_top_eq]⟩
  -- One `a ∈ J⁻¹` works for all the finitely many maximal ideals `P ⊇ 𝔞`.
  obtain ⟨a, ha, hax⟩ := exists_mem_inv_forall_exists_mem_mul_notMem J h𝔞 fun P hP => hP.1
  obtain ⟨I, hI⟩ := hint ha
  obtain ⟨P, hP, h𝔞P⟩ := Ideal.exists_le_maximal 𝔞 htop
  obtain ⟨_, -, s, hs, hsP⟩ := hax P ⟨hP, h𝔞P⟩
  refine ⟨a, hne hs hsP, I, hI, ?_⟩
  -- A maximal ideal `Q ⊇ I ⊔ 𝔞` would contain the element `a * x` of `I`.
  by_contra hI𝔞
  obtain ⟨Q, hQ, hIQ⟩ := Ideal.exists_le_maximal _ hI𝔞
  obtain ⟨x, hx, s, hs, hsQ⟩ := hax Q ⟨hQ, le_sup_right.trans hIQ⟩
  obtain ⟨s', hs', hs's⟩ := (mem_coeIdeal R⁰).mp
    (hI ▸ mul_mem_mul (mem_spanSingleton_self R⁰ a) hx)
  exact hsQ (IsFractionRing.injective R K (hs's.trans hs.symm) ▸ le_sup_left.trans hIQ hs')

end FractionalIdeal
