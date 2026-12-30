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
* `FractionalIdeal.exists_mem_inv_exists_mem_algebraMap_add_mul_eq_one`: a Bézout identity
  `s + a * x = 1` with `s ∈ 𝔞`, `a ∈ J⁻¹` and `x ∈ J`.
* `FractionalIdeal.exists_coeIdeal_eq_spanSingleton_mul_and_sup_eq_top`: an invertible fractional
  ideal has a nonzero multiple which is an integral ideal coprime to `𝔞`.

The first three results hold for any `R`-algebra `K`; only the last one uses that `K` is the total
fraction ring of `R`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §7, Corollary 7.17 (orders in quadratic fields).
* G. S. Kopp and J. C. Lagarias, *Class Field Theory for Orders of Number Fields*, §2.
-/

open scoped nonZeroDivisors

public section

namespace FractionalIdeal

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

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
  -- `1 ∈ J⁻¹ * J ≤ P` gives some `p ∈ P` with the same image as `1`. Taking `y = x = 0` in `h`
  -- puts every element of the kernel of `algebraMap R K`, such as `1 - p`, into `P`.
  obtain ⟨p, hp, hp1⟩ := (mem_coeIdeal R⁰).mp (hle (J.inv_mul ▸ one_mem_one R⁰))
  have hker : 1 - p ∈ P := h 0 (zero_mem _) 0 (zero_mem _) _ (by simp [hp1])
  exact hP ((Ideal.eq_top_iff_one P).mpr (by simpa using P.add_mem hker hp))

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
  -- `∑ e Q * t Q - t P = ∑ (e Q - δ_{QP}) * t Q` lies in `P`.
  have hsub : ∑ Q, e Q * t Q - t P ∈ (P : Ideal R) := by
    have : ∑ Q, e Q * t Q - t P = ∑ Q, (e Q - (Pi.single Q 1 : S → R) P) * t Q := by
      simp [sub_mul, Pi.single_apply]
    exact this ▸ sum_mem fun Q _ => Ideal.mul_mem_right _ _ (he Q P)
  -- `s = ∑ e Q * t Q - t P + r P` maps to `∑ e Q * (y Q * x P) = a * x P`, since `t P` and
  -- `r P` both map to `y P * x P`, and `s ≡ r P` modulo `P`.
  refine ⟨∑ Q, e Q * t Q - t P + r P, ?_, fun hsP => hrP P ?_⟩
  · simp only [map_add, map_sub, map_sum, map_mul, ht, hr, sub_add_cancel, a, Finset.sum_mul,
      mul_assoc]
  · simpa using (P : Ideal R).sub_mem hsP hsub

/-- **Bézout identity for an invertible fractional ideal and its inverse.** Let `J` be an
invertible fractional ideal of `R` and `𝔞` an ideal of `R` contained in only finitely many maximal
ideals. Then `s + a * x = 1` for some `s ∈ 𝔞`, `a ∈ J⁻¹` and `x ∈ J`. -/
theorem exists_mem_inv_exists_mem_algebraMap_add_mul_eq_one (J : (FractionalIdeal R⁰ K)ˣ)
    {𝔞 : Ideal R} (h𝔞 : {P : Ideal R | P.IsMaximal ∧ 𝔞 ≤ P}.Finite) :
    ∃ s ∈ 𝔞, ∃ a ∈ (↑J⁻¹ : FractionalIdeal R⁰ K), ∃ x ∈ (J : FractionalIdeal R⁰ K),
      algebraMap R K s + a * x = 1 := by
  obtain ⟨a, ha, hax⟩ := exists_mem_inv_forall_exists_mem_mul_notMem J h𝔞 fun P hP => hP.1
  -- The ideal `I` of all `r : R` with `r ∈ a J` is coprime to `𝔞`.
  let I : Ideal R := ((J : Submodule R K).map (LinearMap.mulLeft R a)).comap (Algebra.linearMap R K)
  have hI : 𝔞 ⊔ I = ⊤ := by
    by_contra hne
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨x, hx, r, hr, hrQ⟩ := hax Q ⟨hQ, le_sup_left.trans hle⟩
    exact hrQ (hle (Ideal.mem_sup_right ⟨x, hx, hr.symm⟩))
  obtain ⟨s, hs, r, ⟨x, hx, hxr⟩, hsr⟩ :=
    Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hI)
  refine ⟨s, hs, a, ha, x, hx, ?_⟩
  rw [← map_one (algebraMap R K), ← hsr, map_add]
  exact congrArg _ hxr

variable [IsFractionRing R K] [Nontrivial R]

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
  -- The Bézout identity supplies `s ∈ 𝔞`, `a ∈ J⁻¹`, `x ∈ J` with `1 - s = a * x ∈ I \ 𝔞`.
  obtain ⟨s, hs, a, ha, x, hx, hsax⟩ :=
    exists_mem_inv_exists_mem_algebraMap_add_mul_eq_one J h𝔞
  obtain ⟨I, hI⟩ := hint ha
  have h1s : algebraMap R K (1 - s) = a * x := by
    rw [map_sub, map_one, eq_sub_of_add_eq' hsax]
  have h1s_notMem : 1 - s ∉ 𝔞 := fun h ↦
    htop ((Ideal.eq_top_iff_one 𝔞).mpr (by simpa using 𝔞.add_mem h hs))
  refine ⟨a, hne h1s h1s_notMem, I, hI, (Ideal.eq_top_iff_one _).mpr ?_⟩
  obtain ⟨r, hrI, hr⟩ := (mem_coeIdeal R⁰).mp
    (hI ▸ mul_mem_mul (mem_spanSingleton_self R⁰ a) hx)
  have h1sI : 1 - s ∈ I := IsFractionRing.injective R K (hr.trans h1s.symm) ▸ hrI
  simpa using (I ⊔ 𝔞).add_mem (Ideal.mem_sup_left h1sI) (Ideal.mem_sup_right hs)

end FractionalIdeal
