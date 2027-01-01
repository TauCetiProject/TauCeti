/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.ExponentialMap.LocalSlice
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import TauCeti.RingTheory.AlgebraicIndependent.PrimeQuotient
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Nakai's criterion for exponential maps

Let `φ` be an exponential map on a domain `A` with ring of invariants `B = A^φ`. Suppose that the
leading coefficient of a local slice is, up to a unit, a product of elements `p ∈ B` such that
the image of `B` in `A / pA` is algebraically closed in `A / pA`. Then `A` is a polynomial
ring over `B` in another local slice.

As a consequence, if `A` is a unique factorisation domain of transcendence degree at most two
over an algebraically closed field `k`, then for every nontrivial exponential map `φ` on `A`,
the ring `A^φ` is a principal ideal domain and `A` is a polynomial ring in one variable over
`A^φ`. No finite generation is assumed.

## Main results

* `TauCeti.ExponentialMap.IsLocalSlice.exists_bijective_aeval_of_residue`
* `TauCeti.ExponentialMap.exists_bijective_aeval_of_trdeg_le_two`
* `TauCeti.ExponentialMap.isPrincipalIdealRing_invariants_of_trdeg_le_two`

## References

* S. Kuroda, *A generalization of Nakai's theorem on locally finite iterative higher
  derivations*, Osaka J. Math. 54 (2017), 335–341, Theorem 1.1 and the proof of Theorem 2.1.
* A. J. Crachiola and L. G. Makar-Limanov, *On the rigidity of small domains*, J. Algebra 284
  (2005), 1–12, Lemma 2.3.
-/

public section

open Polynomial nonZeroDivisors

namespace TauCeti

namespace ExponentialMap

variable {R A : Type*} [CommRing R] [CommRing A] [IsDomain A] [Algebra R A]
  {φ : ExponentialMap R A} {s : A}

/-- The image of the invariants of `φ` in `A / pA`. -/
private noncomputable abbrev residueImage (φ : ExponentialMap R A) (p : φ.invariants) :
    Subalgebra R (A ⧸ Ideal.span {(p : A)}) :=
  ((Ideal.Quotient.mkₐ R (Ideal.span {(p : A)})).comp φ.invariants.val).range

omit [IsDomain A] in
private theorem coe_ne_zero_of_leadingCoeff {L : List φ.invariants} {u p : φ.invariants}
    (hs : φ.IsLocalSlice s) (hc : φ.leadingCoeff s = ((u * L.prod : φ.invariants) : A))
    (hp : p ∈ L) : (p : A) ≠ 0 := by
  intro h
  apply hs.leadingCoeff_ne_zero
  have hd : p ∣ u * L.prod := (List.dvd_prod hp).mul_left u
  obtain ⟨t, ht⟩ := hd
  rw [hc, ht]
  simp [h]

/-- If `p` satisfies the residue condition and divides `P(s)` but `C p` does not divide `P`,
then `P` reduces to a nonzero relation for `s` modulo `p`, so `s` is congruent to an invariant
modulo `p`. -/
private theorem exists_dvd_sub_of_not_C_dvd (p : φ.invariants)
    (hclosed : ∀ x : A ⧸ Ideal.span {(p : A)},
      IsAlgebraic (residueImage φ p) x → x ∈ residueImage φ p)
    (s : A) (P : φ.invariants[X]) (hd : ¬ C p ∣ P) (hdivA : (p : A) ∣ aeval s P) :
    ∃ μ : φ.invariants, (p : A) ∣ s - μ := by
  let I : Ideal A := Ideal.span {(p : A)}
  let K := residueImage φ p
  let f : φ.invariants →+* K :=
    ((Ideal.Quotient.mkₐ R I).comp φ.invariants.val).rangeRestrict.toRingHom
  have hcomm : (algebraMap K (A ⧸ I)).comp f =
      (Ideal.Quotient.mk I).comp (algebraMap φ.invariants A) := by
    apply RingHom.ext
    intro b
    rw [RingHom.comp_apply, RingHom.comp_apply, Subalgebra.algebraMap_apply,
      Subalgebra.algebraMap_apply]
    simp [f, I, K]
  have hmap : P.map f ≠ 0 := by
    intro h0
    apply hd
    rw [C_dvd_iff_dvd_coeff]
    intro i
    have hi : f (P.coeff i) = 0 := by
      apply_fun (fun Q : K[X] ↦ Q.coeff i) at h0
      simpa using h0
    have hi' : Ideal.Quotient.mk I ((P.coeff i : φ.invariants) : A) = 0 := by
      have h := RingHom.congr_fun hcomm (P.coeff i)
      simpa only [RingHom.comp_apply, Subalgebra.algebraMap_apply, hi, map_zero] using h.symm
    have hdiv : (p : A) ∣ ((P.coeff i : φ.invariants) : A) :=
      Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hi')
    exact φ.isFactoriallyClosed_invariants.coe_dvd_coe_iff.1 hdiv
  have hzero : aeval (Ideal.Quotient.mk I s) (P.map f) = 0 := by
    rw [← Polynomial.map_aeval_eq_aeval_map (φ := f) (ψ := Ideal.Quotient.mk I) hcomm P s,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact hdivA
  obtain ⟨μ, hμ⟩ := hclosed (Ideal.Quotient.mk I s) ⟨P.map f, hmap, hzero⟩
  refine ⟨μ, ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  exact hμ.symm

/-- If some multiple of `a` by factors satisfying the residue condition is a polynomial in `s`,
while `a` itself is not, then modulo one of those factors `s` is congruent to an invariant. -/
private theorem exists_dvd_sub_of_notMem_range
    (L : List φ.invariants)
    (hL : ∀ p ∈ L, (p : A) ≠ 0 ∧
      ∀ x : A ⧸ Ideal.span {(p : A)},
        IsAlgebraic (residueImage φ p) x → x ∈ residueImage φ p)
    (s a : A) (u : φ.invariants) (hu : IsUnit u) (P : φ.invariants[X])
    (hP : aeval s P = ((u * L.prod : φ.invariants) : A) * a)
    (ha : a ∉ Set.range (aeval s : φ.invariants[X] →ₐ[φ.invariants] A)) :
    ∃ p ∈ L, ∃ μ : φ.invariants, (p : A) ∣ s - μ := by
  induction L generalizing P with
  | nil =>
    exfalso
    apply ha
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    refine ⟨C v * P, ?_⟩
    have hv' : (v : A) * (u : A) = 1 := by
      have := congrArg (fun z : φ.invariants ↦ (z : A)) hv
      simpa [mul_comm] using this
    simp only [List.prod_nil, mul_one] at hP
    rw [map_mul, aeval_C, hP]
    rw [Subalgebra.algebraMap_apply,
      ← mul_assoc, hv', one_mul]
  | cons p L ih =>
    by_cases hd : C p ∣ P
    · obtain ⟨P₁, rfl⟩ := hd
      have hp0 : (p : A) ≠ 0 := (hL p (by simp)).1
      have hP₁ : aeval s P₁ = ((u * L.prod : φ.invariants) : A) * a := by
        apply mul_left_cancel₀ hp0
        rw [map_mul, aeval_C] at hP
        refine hP.trans ?_
        simp only [List.prod_cons, MulMemClass.coe_mul]
        ring
      obtain ⟨q, hq, μ, hμ⟩ := ih (fun q hq ↦ hL q (by simp [hq])) P₁ hP₁
      exact ⟨q, by simp [hq], μ, hμ⟩
    · obtain ⟨_, hclosed⟩ := hL p (by simp)
      obtain ⟨μ, hμ⟩ := exists_dvd_sub_of_not_C_dvd p hclosed s P hd (by
        rw [hP]
        apply Dvd.dvd.mul_right
        exact map_dvd (algebraMap φ.invariants A)
          ((List.dvd_prod (by simp : p ∈ p :: L)).mul_left u))
      exact ⟨p, by simp, μ, hμ⟩

omit [IsDomain A] in
private theorem exists_pow_representation {L : List φ.invariants} {u : φ.invariants}
    (hu : IsUnit u) (hc : φ.leadingCoeff s = ((u * L.prod : φ.invariants) : A)) (N : ℕ) :
    ∃ M : List φ.invariants, (∀ q ∈ M, q ∈ L) ∧
      ∃ v : φ.invariants, IsUnit v ∧
        φ.leadingCoeff s ^ N = ((v * M.prod : φ.invariants) : A) := by
  induction N with
  | zero => exact ⟨[], by simp, 1, isUnit_one, by simp⟩
  | succ N ih =>
    obtain ⟨M, hM, v, hv, h⟩ := ih
    refine ⟨L ++ M, ?_, u * v, hu.mul hv, ?_⟩
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact hq
      · exact hM q hq
    · rw [pow_succ', h, hc, List.prod_append]
      simp only [MulMemClass.coe_mul]
      ring

private theorem exists_bijective_aeval_aux (n : ℕ) :
    ∀ (L : List φ.invariants), L.length = n →
      ∀ (s : A), φ.IsLocalSlice s → ∀ (u : φ.invariants), IsUnit u →
      φ.leadingCoeff s = ((u * L.prod : φ.invariants) : A) →
      (∀ p ∈ L,
        ∀ x : A ⧸ Ideal.span {(p : A)},
          IsAlgebraic (residueImage φ p) x → x ∈ residueImage φ p) →
      ∃ s' : A, φ.IsLocalSlice s' ∧
        Function.Bijective (aeval s' : φ.invariants[X] →ₐ[φ.invariants] A) := by
  classical
  induction n with
  | zero =>
    intro L hlen s hs u hu hc _
    have hL : L = [] := List.length_eq_zero_iff.1 hlen
    subst hL
    refine ⟨s, hs, hs.bijective_aeval ?_⟩
    rw [hc, List.prod_nil, mul_one]
    exact hu.map φ.invariants.val
  | succ n ih =>
    intro L hlen s hs u hu hc hL
    by_cases hall : ∀ a : A, a ∈ Set.range (aeval s : φ.invariants[X] →ₐ[φ.invariants] A)
    · exact ⟨s, hs, transcendental_iff_injective.1
        (hs.transcendental hs.leadingCoeff_mem_nonZeroDivisors), hall⟩
    push Not at hall
    obtain ⟨a, ha⟩ := hall
    obtain ⟨N, P, hP⟩ :=
      hs.exists_aeval_eq_leadingCoeff_pow_mul hs.leadingCoeff_mem_nonZeroDivisors a
    obtain ⟨M, hM, v, hv, hpow⟩ := exists_pow_representation hu hc N
    obtain ⟨p, hpM, μ, hμ⟩ := exists_dvd_sub_of_notMem_range M
      (fun q hq ↦ ⟨coe_ne_zero_of_leadingCoeff hs hc (hM q hq), hL q (hM q hq)⟩)
      s a v hv P (by rw [hP, hpow]) ha
    have hpL : p ∈ L := hM p hpM
    have hp0 : (p : A) ≠ 0 := coe_ne_zero_of_leadingCoeff hs hc hpL
    obtain ⟨s₁, hs₁⟩ := hμ
    have hneg : -(μ : A) ∈ φ.invariants := φ.invariants.neg_mem μ.property
    have hsub : s - (μ : A) = s + -(μ : A) := sub_eq_add_neg _ _
    have hpA : (p : A) ∈ A⁰ := mem_nonZeroDivisors_of_ne_zero hp0
    have hs₁loc : φ.IsLocalSlice s₁ :=
      (isLocalSlice_mul_iff p.property hpA).1
        (by rw [← hs₁, hsub]; exact (isLocalSlice_add_iff hneg).2 hs)
    have hlead : φ.leadingCoeff s = (p : A) * φ.leadingCoeff s₁ := by
      rw [← leadingCoeff_mul_of_mem_invariants p.property hpA s₁, ← hs₁, hsub,
        leadingCoeff_add_of_mem_invariants hs.notMem_invariants hneg]
    have hprod : L.prod = p * (L.erase p).prod := by
      simpa using (List.perm_cons_erase hpL).prod_eq
    have hc₁ : φ.leadingCoeff s₁ = ((u * (L.erase p).prod : φ.invariants) : A) := by
      apply mul_left_cancel₀ hp0
      rw [← hlead, hc, hprod]
      simp only [MulMemClass.coe_mul]
      ring
    exact ih (L.erase p) (by rw [List.length_erase_of_mem hpL, hlen, Nat.add_sub_cancel_right])
      s₁ hs₁loc u hu hc₁ (fun q hq ↦ hL q (List.mem_of_mem_erase hq))

/-- **Nakai's criterion in Kuroda's form.** Let `s` be a local slice of an exponential map on a
domain `A`. Suppose that, up to a unit, its leading coefficient is a product of invariants `p` such
that the image of the invariants in `A / pA` is algebraically closed in `A / pA`.
Then `A` is a polynomial ring over the invariants in some local slice. -/
theorem IsLocalSlice.exists_bijective_aeval_of_residue (hs : φ.IsLocalSlice s)
    (L : List φ.invariants)
    (hc : Associated ((L.prod : φ.invariants) : A) (φ.leadingCoeff s))
    (hL : ∀ p ∈ L,
      ∀ x : A ⧸ Ideal.span {(p : A)},
        IsAlgebraic
          (((Ideal.Quotient.mkₐ R (Ideal.span {(p : A)})).comp φ.invariants.val).range) x →
        x ∈ ((Ideal.Quotient.mkₐ R (Ideal.span {(p : A)})).comp φ.invariants.val).range) :
    ∃ s' : A, φ.IsLocalSlice s' ∧
      Function.Bijective (aeval s' : φ.invariants[X] →ₐ[φ.invariants] A) := by
  obtain ⟨u, hu⟩ := hc
  have huinv : (u : A) ∈ φ.invariants := φ.mem_invariants_of_isUnit u.isUnit
  let v : φ.invariants := ⟨u, huinv⟩
  have hv : IsUnit v :=
    (φ.isFactoriallyClosed_invariants.isUnit_coe_iff (x := v)).1 u.isUnit
  refine exists_bijective_aeval_aux L.length L rfl s hs v hv ?_ hL
  rw [← hu]
  simp [v, mul_comm]

section TrdegTwo

variable {k : Type*} [Field k] [IsAlgClosed k] [Algebra k A] [UniqueFactorizationMonoid A]
  {ψ : ExponentialMap k A}

omit [IsAlgClosed k] [UniqueFactorizationMonoid A] in
private theorem trdeg_invariants_le_one_of_trdeg_le_two (hA : Algebra.trdeg k A ≤ 2)
    (hψ : ψ ≠ trivial k A) : Algebra.trdeg k ψ.invariants ≤ 1 := by
  have : FaithfulSMul k A :=
    (faithfulSMul_iff_algebraMap_injective k A).2 (algebraMap k A).injective
  apply Cardinal.add_one_le_add_one_iff.1
  rw [trdeg_invariants_add_one hψ, one_add_one_eq_two]
  exact hA

private theorem mem_residueImage_of_isAlgebraic (hB : Algebra.trdeg k ψ.invariants ≤ 1)
    {p : ψ.invariants} (hprime : Prime p) :
    ∀ x : A ⧸ Ideal.span {(p : A)},
      IsAlgebraic (residueImage ψ p) x → x ∈ residueImage ψ p := by
  have hprimeA : Prime (p : A) :=
    ψ.isFactoriallyClosed_invariants.prime_coe_iff.2 hprime
  let I : Ideal A := Ideal.span {(p : A)}
  have hI : I.IsPrime := (Ideal.span_singleton_prime hprimeA.ne_zero).2 hprimeA
  have : IsDomain (A ⧸ I) := Ideal.Quotient.isDomain I
  have hPB : Ideal.span {p} ≠ ⊥ := by simpa using hprime.ne_zero
  have hPBprime : (Ideal.span {p}).IsPrime :=
    (Ideal.span_singleton_prime hprime.ne_zero).2 hprime
  let K := residueImage ψ p
  -- Every invariant is congruent modulo `p` to an element of `k`.
  have hconst : ∀ b : ψ.invariants,
      ∃ c : k, Ideal.Quotient.mk I (b : A) = algebraMap k (A ⧸ I) c := by
    intro b
    obtain ⟨c, hc⟩ :=
      exists_sub_algebraMap_mem_of_trdeg_le_one hB (Ideal.span {p}) hPB b
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 hc
    refine ⟨c, ?_⟩
    rw [← Ideal.Quotient.mk_algebraMap]
    refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨(t : A), ?_⟩)
    simpa [Subalgebra.coe_algebraMap] using congrArg Subtype.val ht
  have hsurj : Function.Surjective (algebraMap k K) := by
    rintro ⟨y, b, rfl⟩
    obtain ⟨c, hc⟩ := hconst b
    exact ⟨c, Subtype.ext (by simpa [Subalgebra.coe_algebraMap] using hc.symm)⟩
  have hinjK : Function.Injective (algebraMap k K) := by
    intro a b hab
    apply RingHom.injective (algebraMap k (A ⧸ I))
    simpa only [Subalgebra.coe_algebraMap] using congrArg Subtype.val hab
  let E : k ≃+* K := RingEquiv.ofBijective (algebraMap k K) ⟨hinjK, hsurj⟩
  intro x hx
  have hxk : IsAlgebraic k x := by
    refine hx.ringHom_of_comp_eq E.symm (RingEquiv.refl _) E.symm.injective ?_
    ext y
    -- Unfolding: E is induced by algebraMap k K, and the coercion of K into A / I
    -- sends algebraMap k K to algebraMap k (A / I) and is algebraMap K (A / I).
    -- With these definitional identifications, both sides are the coercions of
    -- E (E.symm y) and y, which agree because E.apply_symm_apply.
    exact congrArg Subtype.val (E.apply_symm_apply y)
  obtain ⟨c, hc⟩ := isIntegrallyClosedIn_iff_forall_isAlgebraic.1
    (isIntegrallyClosedIn_of_isAlgClosed (k := k)) x hxk
  rw [← hc]
  exact K.algebraMap_mem c

omit [IsAlgClosed k] in
/-- For a nontrivial exponential map on a unique factorisation domain of transcendence degree
at most two over a field, the ring of invariants is a principal ideal domain. -/
theorem isPrincipalIdealRing_invariants_of_trdeg_le_two (hA : Algebra.trdeg k A ≤ 2)
    (hψ : ψ ≠ trivial k A) : IsPrincipalIdealRing ψ.invariants :=
  isPrincipalIdealRing_of_trdeg_le_one (trdeg_invariants_le_one_of_trdeg_le_two hA hψ)

/-- **Nakai's theorem for factorial domains of transcendence degree at most two.** Let `A` be a
unique factorisation domain of transcendence degree at most two over an algebraically closed
field `k`, and let `ψ` be a nontrivial exponential map on `A`. Then `A` is a polynomial ring
over the invariants of `ψ` in some local slice. -/
theorem exists_bijective_aeval_of_trdeg_le_two (hA : Algebra.trdeg k A ≤ 2)
    (hψ : ψ ≠ trivial k A) :
    ∃ s : A, ψ.IsLocalSlice s ∧
      Function.Bijective (aeval s : ψ.invariants[X] →ₐ[ψ.invariants] A) := by
  obtain ⟨s, hs⟩ := exists_isLocalSlice hψ
  let c : ψ.invariants := ⟨ψ.leadingCoeff s, ψ.leadingCoeff_mem_invariants s⟩
  have hc0 : c ≠ 0 := fun h ↦ hs.leadingCoeff_ne_zero (congrArg Subtype.val h)
  obtain ⟨f, hf, hassoc⟩ := UniqueFactorizationMonoid.exists_prime_factors c hc0
  refine hs.exists_bijective_aeval_of_residue f.toList ?_ ?_
  · have hfc : Associated (f.toList.prod) c := by simpa using hassoc
    exact hfc.map ψ.invariants.val
  · intro p hp
    exact mem_residueImage_of_isAlgebraic
      (trdeg_invariants_le_one_of_trdeg_le_two hA hψ) (hf p (Multiset.mem_toList.1 hp))

end TrdegTwo

end ExponentialMap

end TauCeti

