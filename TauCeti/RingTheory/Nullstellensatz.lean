/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Spectrum.Prime.Defs

/-!
# The weak Nullstellensatz

Let `K` be an algebraically closed extension of a field `k` and `σ` a finite type. An ideal of
`k[X_σ]` whose polynomials have no common zero in `K^σ` is the unit ideal. This is the weak form of
Hilbert's Nullstellensatz, read off from Mathlib's strong form
`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`: the vanishing ideal of the empty set is the unit
ideal, so an ideal with empty zero locus has unit radical. It is the form in which a polynomial
condition checked at the points of `K^σ` gives an identity in `k[X_σ]`.

## Main results

* `MvPolynomial.zeroLocus_radical`: an ideal of `k[X_σ]` and its radical have the same zeros in
  `K^σ`.
* `MvPolynomial.mem_zeroLocus_iff_le_ker_aeval`, `MvPolynomial.mem_zeroLocus_iff_le_ker_eval`: a
  point is a zero of an ideal exactly when the ideal lies in the kernel of evaluation at it.
* `MvPolynomial.zeroLocus_eq_empty_iff`: an ideal of `k[X_σ]` has no zero in `K^σ` exactly when it
  is the unit ideal.
* `MvPolynomial.span_eq_top_iff_forall_exists_aeval_ne_zero`: a set of polynomials generates the
  unit ideal exactly when they have no common zero in `K^σ`.
* `MvPolynomial.mem_of_forall_aeval_eq_zero_of_notMem`: a polynomial vanishing on the part of the
  zero locus of a prime `q` where some `f ∉ q` does not vanish lies in `q`.
* `Ideal.exists_mem_zeroLocus_of_isMaximal`: over an algebraically closed field,
  reduction to an integral residue field is evaluation at a point of the zero locus.
* `Ideal.exists_mem_zeroLocus_comap_eq_vanishingIdeal`: over an algebraically closed field, a
  maximal ideal of `K[X_σ] ⧸ I` with integral residue field pulls back to the ideal of polynomials
  vanishing at a point of the zero locus.
* `MvPolynomial.vanishingIdeal_singleton_injective`: a point of `K^σ` is determined by the ideal
  of polynomials in `K[X_σ]` vanishing at it.
* `MvPolynomial.comap_ker_liftₐ_aeval`: conversely, the kernel of evaluation at a point of the
  zero locus of `I` on `K[X_σ] ⧸ I` pulls back to the ideal of polynomials vanishing at it.
* `MvPolynomial.mk_sub_algebraMap_eval_mem`: modulo an ideal of `K[X_σ] ⧸ I` that pulls back to
  the ideal of polynomials vanishing at `a`, the class of `f` is congruent to the scalar `f(a)`.
* `MvPolynomial.bijOn_zeroLocus_of_comap_eq_vanishingIdeal`: a choice, for each prime ideal of
  `K[X_σ] ⧸ I`, of a point whose vanishing ideal is its preimage is a bijection from the prime
  spectrum of `K[X_σ] ⧸ I` onto the zero locus of `I`.
-/

public section

namespace MvPolynomial

/-- A point of `K^σ` is determined by the ideal of polynomials in `K[X_σ]` vanishing at it:
`X i - C (a i)` vanishes at `b` only when `b i = a i`. -/
theorem vanishingIdeal_singleton_injective {σ K : Type*} [Field K] :
    Function.Injective fun a : σ → K ↦ (vanishingIdeal K {a} : Ideal (MvPolynomial σ K)) := by
  intro a b (h : vanishingIdeal K {a} = vanishingIdeal K {b})
  funext i
  have hi : X i - C (a i) ∈ (vanishingIdeal K {a} : Ideal (MvPolynomial σ K)) := by simp
  rw [h, mem_vanishingIdeal_singleton_iff] at hi
  simpa [sub_eq_zero, eq_comm] using hi

/-- For a point `a` of `I`, the kernel of evaluation at `a` on `MvPolynomial σ K ⧸ I` pulls back
to the ideal of polynomials vanishing at `a`: it is the maximal ideal of `a` in the quotient. -/
theorem comap_ker_liftₐ_aeval {σ K : Type*} [Field K] {I : Ideal (MvPolynomial σ K)} {a : σ → K}
    (ha : a ∈ zeroLocus K I) :
    (RingHom.ker (Ideal.Quotient.liftₐ I (aeval a) (mem_zeroLocus_iff.mp ha) :
      MvPolynomial σ K ⧸ I →+* K)).comap (Ideal.Quotient.mk I) = vanishingIdeal K {a} := by
  ext p
  simp [Ideal.Quotient.liftₐ_apply]

/-- Modulo an ideal `P` of `MvPolynomial σ K ⧸ I` whose preimage in `MvPolynomial σ K` is the
ideal of polynomials vanishing at `a`, the class of `f` is congruent to the scalar `f(a)`. -/
theorem mk_sub_algebraMap_eval_mem {σ K : Type*} [Field K] {I : Ideal (MvPolynomial σ K)}
    {P : Ideal (MvPolynomial σ K ⧸ I)} {a : σ → K}
    (ha : P.comap (Ideal.Quotient.mk I) = vanishingIdeal K {a}) (f : MvPolynomial σ K) :
    Ideal.Quotient.mk I f - algebraMap K _ (eval a f) ∈ P := by
  rw [← Ideal.Quotient.mk_algebraMap, ← map_sub, ← Ideal.mem_comap, ha,
    mem_vanishingIdeal_singleton_iff]
  simp

/-- If `a` assigns to each prime ideal `P` of `MvPolynomial σ K ⧸ I` a point whose ideal of
vanishing polynomials is the preimage of `P` in `MvPolynomial σ K`, then `a` is a bijection from
the prime spectrum of `MvPolynomial σ K ⧸ I` onto the zero locus of `I`. -/
theorem bijOn_zeroLocus_of_comap_eq_vanishingIdeal {σ K : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} {a : PrimeSpectrum (MvPolynomial σ K ⧸ I) → σ → K}
    (ha : ∀ P, P.asIdeal.comap (Ideal.Quotient.mk I) = vanishingIdeal K {a P}) :
    Set.BijOn a Set.univ (zeroLocus K I) := by
  refine ⟨fun P _ ↦ ?_, fun P _ Q _ hPQ ↦ ?_, fun x hx ↦ ?_⟩
  · refine Set.singleton_subset_iff.mp (le_zeroLocus_iff_le_vanishingIdeal.mpr fun p hp ↦ ?_)
    rw [← ha P, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    exact P.asIdeal.zero_mem
  · refine PrimeSpectrum.ext (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective ?_)
    rw [ha, ha, hPQ]
  · have : (RingHom.ker (Ideal.Quotient.liftₐ I (aeval x) (mem_zeroLocus_iff.mp hx) :
        MvPolynomial σ K ⧸ I →+* K)).IsPrime :=
      RingHom.ker_isPrime _
    exact ⟨⟨_, this⟩, Set.mem_univ _,
      vanishingIdeal_singleton_injective ((ha _).symm.trans (comap_ker_liftₐ_aeval hx))⟩

/-- If the residue field at a maximal ideal `M` of the polynomial quotient by `I` is integral
over an algebraically closed field `K`, reduction modulo `M` is evaluation at a point of
`zeroLocus K I` followed by the residue-field algebra map. -/
theorem _root_.Ideal.exists_mem_zeroLocus_of_isMaximal {σ K : Type*} [Field K] [IsAlgClosed K]
    {I : Ideal (MvPolynomial σ K)} (M : Ideal (MvPolynomial σ K ⧸ I)) [M.IsMaximal]
    [Algebra.IsIntegral K ((MvPolynomial σ K ⧸ I) ⧸ M)] :
    ∃ a ∈ zeroLocus K I, ∀ p : MvPolynomial σ K,
      Ideal.Quotient.mk M (Ideal.Quotient.mk I p) =
        algebraMap K _ (self := Ideal.Quotient.algebra K (I := M)) (eval a p) := by
  let := Ideal.Quotient.field M
  let e : K ≃ₐ[K] ((MvPolynomial σ K ⧸ I) ⧸ M) :=
    AlgEquiv.ofBijective (Algebra.ofId K _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let q := (Ideal.Quotient.mkₐ K M).comp (Ideal.Quotient.mkₐ K I)
  let φ := e.symm.toAlgHom.comp q
  have heval : φ = aeval (φ ∘ X) := aeval_unique φ
  have hq (p : MvPolynomial σ K) : e (aeval (φ ∘ X) p) = q p := by
    rw [← heval]
    exact e.apply_symm_apply (q p)
  refine ⟨φ ∘ X, mem_zeroLocus_iff.mpr (fun p hp ↦ ?_), fun p ↦ ?_⟩
  · apply e.injective
    simp only [hq, q, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
  · have he (x : K) : e x = algebraMap K _ x := by
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using e.commutes x
    simpa only [q, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, he, aeval_eq_eval]
      using (hq p).symm

/-- Over an algebraically closed field `K`, a maximal ideal `M` of `MvPolynomial σ K ⧸ I` whose
residue field is integral over `K` pulls back to the ideal of polynomials vanishing at a point of
`zeroLocus K I`. -/
theorem _root_.Ideal.exists_mem_zeroLocus_comap_eq_vanishingIdeal {σ K : Type*} [Field K]
    [IsAlgClosed K] {I : Ideal (MvPolynomial σ K)} (M : Ideal (MvPolynomial σ K ⧸ I)) [M.IsMaximal]
    [Algebra.IsIntegral K ((MvPolynomial σ K ⧸ I) ⧸ M)] :
    ∃ a ∈ zeroLocus K I, M.comap (Ideal.Quotient.mk I) = vanishingIdeal K {a} := by
  let := Ideal.Quotient.field M
  obtain ⟨a, ha, heval⟩ := Ideal.exists_mem_zeroLocus_of_isMaximal M
  refine ⟨a, ha, Ideal.ext fun p ↦ ?_⟩
  rw [Ideal.mem_comap, mem_vanishingIdeal_singleton_iff, aeval_eq_eval,
    ← Ideal.Quotient.eq_zero_iff_mem (I := M), heval p, FaithfulSMul.algebraMap_eq_zero_iff]

/-- An ideal of `k[X_σ]` and its radical have the same zeros in `K^σ`: a polynomial with a power
in the ideal vanishes wherever the ideal does. -/
@[simp]
theorem zeroLocus_radical {k K σ : Type*} [Field k] [Field K] [Algebra k K]
    (I : Ideal (MvPolynomial σ k)) : zeroLocus K I.radical = zeroLocus K I :=
  (zeroLocus_anti_mono Ideal.le_radical).antisymm fun _ hx _ ⟨n, hn⟩ ↦
    IsNilpotent.eq_zero ⟨n, by rw [← map_pow]; exact hx _ hn⟩

/-- A point lies in the zero locus of an ideal exactly when the ideal lies in the kernel of
evaluation at the point. -/
theorem mem_zeroLocus_iff_le_ker_aeval {k K σ : Type*} [Field k] [Field K] [Algebra k K]
    {I : Ideal (MvPolynomial σ k)} {x : σ → K} :
    x ∈ zeroLocus K I ↔ I ≤ RingHom.ker (aeval (R := k) x : MvPolynomial σ k →+* K) :=
  ⟨fun hx p hp ↦ RingHom.mem_ker.mpr (hx p hp), fun h _ hp ↦ RingHom.mem_ker.mp (h hp)⟩

/-- A point of `K^σ` lies in the zero locus of an ideal of `K[X_σ]` exactly when the ideal lies in
the kernel of evaluation at the point. -/
theorem mem_zeroLocus_iff_le_ker_eval {K σ : Type*} [Field K] {I : Ideal (MvPolynomial σ K)}
    {x : σ → K} : x ∈ zeroLocus K I ↔ I ≤ RingHom.ker (eval x) := by
  rw [mem_zeroLocus_iff_le_ker_aeval, coe_aeval_eq_eval]

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed K] [Finite σ]

/-- **The weak Nullstellensatz**: for an algebraically closed extension `K` of `k`, an ideal of
`k[X_σ]` has no zero in `K^σ` exactly when it is the unit ideal. -/
theorem zeroLocus_eq_empty_iff {I : Ideal (MvPolynomial σ k)} :
    zeroLocus K I = ∅ ↔ I = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← I.radical_eq_top, ← vanishingIdeal_zeroLocus_eq_radical (K := K), h, vanishingIdeal_empty]

/-- **The weak Nullstellensatz for generators**: for an algebraically closed extension `K` of
`k`, polynomials in `k[X_σ]` generate the unit ideal exactly when they have no common zero in
`K^σ`. -/
theorem span_eq_top_iff_forall_exists_aeval_ne_zero {S : Set (MvPolynomial σ k)} :
    Ideal.span S = ⊤ ↔ ∀ x : σ → K, ∃ p ∈ S, aeval x p ≠ 0 := by
  rw [← zeroLocus_eq_empty_iff (K := K), zeroLocus_span, Set.eq_empty_iff_forall_notMem]
  simp

/-- **Vanishing on the part of a zero locus off a hypersurface**: for an algebraically closed
extension `K` of `k`, a prime `q` of `k[X_σ]` and `f ∉ q`, a polynomial vanishing at the points of
the zero locus of `q` in `K^σ` where `f` does not vanish lies in `q`. Its product with `f` vanishes
on the whole zero locus, so it lies in `q` by the Nullstellensatz. -/
theorem mem_of_forall_aeval_eq_zero_of_notMem {q : Ideal (MvPolynomial σ k)} [q.IsPrime]
    {f : MvPolynomial σ k} (hf : f ∉ q) {P : MvPolynomial σ k}
    (h : ∀ x ∈ zeroLocus K q, aeval x f ≠ 0 → aeval x P = 0) : P ∈ q := by
  have hmem : f * P ∈ vanishingIdeal k (zeroLocus K q) := fun x hx ↦ by
    rw [map_mul]
    by_cases hx0 : aeval x f = 0
    · rw [hx0, zero_mul]
    · rw [h x hx hx0, mul_zero]
  rw [vanishingIdeal_zeroLocus_eq_radical, Ideal.IsPrime.radical inferInstance] at hmem
  exact (Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_left hf

end MvPolynomial
