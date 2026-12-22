/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CohenMacaulay.AlgebraModification
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.RingTheory.Ideal.CompatibleRoots
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Denominators in Hochster's algebra modifications

Embed an algebra `D` into `L`, typically the localization at a nonzerodivisor. A map
`T → L` can extend across an algebra modification even when the parameters are only
almost regular on `D`. If `c` clears the relation coefficients and `z` kills the relevant
colon quotient, the new variables need only denominator `c * z`. A polynomial of degree
at most `δ` thus costs at most a further factor `(c * z) ^ δ` beyond the denominator
of its coefficients. For a finite sequence of modifications, choosing representatives
backwards gives a uniform exponent for any finite set in the final algebra. Applying this
to a putative expression for `1` rules out bad sequences when the colon quotients are
killed by compatible roots whose ideal survives modulo the maximal ideal.

This is the evaluation argument of M. Hochster, *Big Cohen–Macaulay algebras in dimension
three via Heitmann's theorem*, Lemma 5.1, applied to algebra modifications as in
Y. André, *La conjecture du facteur direct*, Proposition 4.1.2.
-/

public section

open MvPolynomial

namespace TauCeti.AlgebraModification

variable {R T D L ι : Type*} [CommRing R] [CommRing T] [CommRing D] [CommRing L]
  [Algebra R T] [Algebra R D] [Algebra R L] [Fintype ι]

/-- **Hochster's key lemma.** Suppose `x u = ∑ vᵢ aᵢ` in `T` and `z` kills the colon
quotient `((a)D : x)/(a)D`. If `c` clears the images of `u` and all `vᵢ` under `α`,
then `α` extends to the modification with variable images of denominator `c * z`.
The same extension works for every polynomial representative and every coefficient bound. -/
theorem exists_lift_of_mul_mem (j : D →ₐ[R] L) (hj : Function.Injective j)
    (α : T →ₐ[R] L) (a : ι → R) {x : R} {u : T} {v : ι → T}
    (hrel : ∑ i, v i * algebraMap R T (a i) = algebraMap R T x * u)
    {c z : D} (hunit : IsUnit (j (c * z)))
    (hu : j c * α u ∈ j.range) (hv : ∀ i, j c * α (v i) ∈ j.range)
    (hz : ∀ y : D, algebraMap R D x * y ∈ (Ideal.span (Set.range a)).map (algebraMap R D) →
      z * y ∈ (Ideal.span (Set.range a)).map (algebraMap R D)) :
    ∃ β : AlgebraModification (algebraMap R T ∘ a) u →ₐ[R] L,
      β.comp (IsScalarTower.toAlgHom R T _) = α ∧
      (∀ i, j (c * z) * β (var _ _ i) ∈ j.range) ∧
      ∀ (P : MvPolynomial ι T) (δ : ℕ), P.totalDegree ≤ δ → ∀ b : D,
        (∀ m ∈ P.support, j b * α (P.coeff m) ∈ j.range) →
        j (b * (c * z) ^ δ) * β (mk _ _ P) ∈ j.range := by
  obtain ⟨y, hy⟩ := j.mem_range.mp hu
  choose t ht using fun i ↦ j.mem_range.mp (hv i)
  have hxy : algebraMap R D x * y ∈ (Ideal.span (Set.range a)).map (algebraMap R D) := by
    rw [Ideal.map_span, ← Set.range_comp]
    refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨t, hj ?_⟩
    simp only [map_sum, map_mul, Function.comp_apply, ht, hy, AlgHom.commutes]
    have H := congrArg (fun w ↦ j c * α w) hrel
    simp only [map_sum, map_mul, AlgHom.commutes, Finset.mul_sum] at H
    simpa only [mul_assoc, mul_left_comm, mul_comm] using H
  have hzy := hz y hxy
  rw [Ideal.map_span, ← Set.range_comp] at hzy
  obtain ⟨w, hw⟩ := Ideal.mem_span_range_iff_exists_fun.mp hzy
  let d := fun i ↦ ↑(hunit.unit⁻¹) * j (w i)
  have hd (i) : j (c * z) * d i = j (w i) := by simp [d, ← mul_assoc]
  have he : α u = ∑ i, α ((algebraMap R T ∘ a) i) * d i := by
    apply hunit.mul_right_inj.mp
    rw [Finset.mul_sum]
    simp_rw [mul_left_comm (j (c * z)) _ (d _), hd]
    have H := congrArg j hw
    simp only [map_sum, map_mul, Function.comp_apply, AlgHom.commutes, hy] at H ⊢
    simpa only [mul_comm, mul_left_comm, mul_assoc] using H.symm
  have hd' (i) : j (c * z) * d i ∈ j.range := j.mem_range.mpr ⟨w i, (hd i).symm⟩
  refine ⟨lift α d he, lift_comp_toAlgHom _ _ _, by simpa using hd', ?_⟩
  intro P δ hP b hb
  rw [lift_mk, map_mul, map_pow]
  -- The underlying function of aevalTower is eval₂ with the given coefficient map.
  exact mul_pow_mul_eval₂_mem (f := α.toRingHom) hb hP (j.mem_range_self _) hd'

end TauCeti.AlgebraModification

namespace TauCeti.IsModificationSequence

universe u v

variable {R : Type u} [CommRing R] {xs : List R}
  {T T' : Type v} [CommRing T] [CommRing T'] [Algebra R T] [Algebra R T']
  {f : T →ₐ[R] T'} {D L : Type*} [CommRing D] [CommRing L] [Algebra R D] [Algebra R L]

open AlgebraModification

/-- For any finite set in the last algebra there is a uniform exponent clearing its
images under a suitable extension. The exponent is chosen *before* the element killing
the colon quotients, so the latter can be taken arbitrarily far along a root sequence. -/
theorem exists_pow_mul_mem_range (hf : IsModificationSequence xs f) (s : Finset T') :
    ∃ N : ℕ, ∀ (j : D →ₐ[R] L), Function.Injective j → ∀ (α : T →ₐ[R] D) (z : D),
      IsUnit (j z) →
      (∀ k (hk : k < xs.length) (y : D),
        algebraMap R D xs[k] * y ∈ (Ideal.ofList (xs.take k)).map (algebraMap R D) →
        z * y ∈ (Ideal.ofList (xs.take k)).map (algebraMap R D)) →
      ∃ β : T' →ₐ[R] L, β.comp f = j.comp α ∧ ∀ t ∈ s, j (z ^ N) * β t ∈ j.range := by
  classical
  induction hf with
  | refl =>
    refine ⟨0, fun j _ α _ _ _ ↦ ⟨j.comp α, rfl, fun t _ ↦ ?_⟩⟩
    simpa only [pow_zero, map_one, one_mul, AlgHom.comp_apply] using j.mem_range_self (α t)
  | @step A _ _ g _ k hk u hu ih =>
    let a := fun i : Fin (xs.take k).length ↦ (xs.take k)[i]
    rw [Ideal.ofList_eq_span_range_getElem, Ideal.map_span, ← Set.range_comp] at hu
    obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hu
    -- Choose representatives and collect precisely the coefficients needed one stage back.
    choose P hP using mk_surjective (algebraMap R A ∘ a) u
    let coeffs := s.biUnion fun t ↦ (P t).support.image (P t).coeff
    obtain ⟨N, hN⟩ := ih (insert u (Finset.univ.image v ∪ coeffs))
    let δ := s.sup fun t ↦ (P t).totalDegree
    refine ⟨N + (N + 1) * δ, fun j hj α z hz hcolon ↦ ?_⟩
    obtain ⟨β, hβ, hb⟩ := hN j hj α z hz hcolon
    obtain ⟨γ, hγ, -, hbound⟩ := exists_lift_of_mul_mem j hj β a (x := xs[k]) (v := v)
      hv (c := z ^ N) (z := z) (by rw [map_mul, map_pow]; exact (hz.pow N).mul hz)
      (hb u (by simp)) (fun i ↦ hb _ (by simp))
      (by simpa only [Ideal.ofList_eq_span_range_getElem] using hcolon k hk)
    refine ⟨γ, (congrArg (·.comp g) hγ).trans hβ, fun t ht ↦ ?_⟩
    have H := hbound (P t) δ (Finset.le_sup (f := fun t ↦ (P t).totalDegree) ht) (z ^ N)
      fun m hm ↦ hb _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ hm⟩)))
    rwa [pow_add, pow_mul, pow_succ, ← hP t]

/-- **No bad sequence from almost regularity.** Suppose a compatible sequence of roots
of a nonzerodivisor kills all the successive colon quotients on `D`, and the root ideal
survives modulo `I D`. Then `I` stays proper after any sequence of modifications starting
from an algebra mapping to `D`. For the maximal ideal and a system of parameters this is
the no-bad-sequence step of André's Proposition 4.1.2. -/
theorem map_ne_top_of_compatible_roots (hf : IsModificationSequence xs f) (α : T →ₐ[R] D)
    {p : ℕ} (hp : 2 ≤ p) {r : ℕ → D} (hr : ∀ n, r (n + 1) ^ p = r n)
    (hreg : r 0 ∈ nonZeroDivisors D)
    (hcolon : ∀ n k (hk : k < xs.length) (y : D),
      algebraMap R D xs[k] * y ∈ (Ideal.ofList (xs.take k)).map (algebraMap R D) →
      r n * y ∈ (Ideal.ofList (xs.take k)).map (algebraMap R D))
    {I : Ideal R} (hI : ¬ Ideal.span (Set.range r) ≤ I.map (algebraMap R D)) :
    I.map (algebraMap R T') ≠ ⊤ := by
  classical
  intro hbad
  -- Extract a finite equation for 1, without assuming that I is finitely generated.
  rw [Ideal.map, Ideal.span_eq_top_iff_finite] at hbad
  obtain ⟨s, hs, hs'⟩ := hbad
  choose a ha he using fun i : s ↦ hs i.property
  have hone : (1 : T') ∈ Ideal.span (Set.range (Subtype.val : (↑s : Set T') → T')) := by
    rw [Subtype.range_coe, hs']
    exact Submodule.mem_top
  obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hone
  let L := Localization.Away (r 0)
  let j := IsScalarTower.toAlgHom R D L
  have hj : Function.Injective j := IsLocalization.injective L (Submonoid.powers_le.mpr hreg)
  obtain ⟨N, hN⟩ := hf.exists_pow_mul_mem_range (D := D) (L := L) (Finset.univ.image v)
  apply hI
  intro x hx
  obtain ⟨n, hn⟩ := exists_pow_dvd_of_mem_span_range_compatible_roots hp hr hx N
  refine Ideal.mem_of_dvd _ hn ?_
  have hz : IsUnit (j (r n)) := isUnit_of_dvd_unit
    (map_dvd j (dvd_of_compatible_roots hr (Nat.zero_le n)))
    (IsLocalization.Away.algebraMap_isUnit (r 0))
  obtain ⟨β, -, hb⟩ := hN j hj α (r n) hz (hcolon n)
  choose w hw using fun i ↦ j.mem_range.mp (hb (v i) (by simp))
  -- Clearing the equation in the localization puts the root power in I D.
  have hw' : ∑ i, w i * algebraMap R D (a i) = r n ^ N := by
    apply hj
    simp only [map_sum, map_mul, hw, AlgHom.commutes, mul_assoc, ← Finset.mul_sum]
    have H := congrArg β hv
    simp only [map_sum, map_mul, map_one] at H
    simpa only [← he, AlgHom.commutes, mul_one] using
      congrArg (j (r n ^ N) * ·) H
  rw [← hw']
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (ha i))

end TauCeti.IsModificationSequence
