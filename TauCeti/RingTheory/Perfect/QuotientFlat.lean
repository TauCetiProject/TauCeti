/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.Perfect.IsPRadical
import TauCeti.RingTheory.Perfect.PerfectClosure

/-!
# Faithful flatness modulo an element after perfection

Let `R` be perfect of exponential characteristic `p`, let `B` be an `R`-algebra and let `D` be its
perfection. If `R → B` is faithfully flat modulo every positive power of `t`, then `R → D` is
faithfully flat modulo `t`. This is the characteristic-`p` step in passing to the perfection
of a root-adjoining cover.

A finite relation in `D/(t)` lifts after applying a power of Frobenius to a relation in
`B/(t^(p^n))`. We trivialize this relation by flatness and take roots of the resulting
coefficients in `R` and generators in `D`. Faithfulness follows from surjectivity on spectra.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Proposition 7.11.
-/

public section

namespace IsPRadical

variable {R B D : Type*} [CommRing R] [CommRing B] [CommRing D]

-- Express the equational criterion on representatives of the quotient rings.
private theorem flat_quotientMap_iff (f : R →+* D) (t : R) :
    (Ideal.quotientMap ((Ideal.span {t}).map f) f Ideal.le_comap_map).Flat ↔
      ∀ (l : ℕ) (a : Fin l → R) (x : Fin l → D), f t ∣ ∑ k, f (a k) * x k →
        ∃ (m : ℕ) (c : Fin l → Fin m → R) (y : Fin m → D),
          (∀ k, f t ∣ x k - ∑ r, f (c k r) * y r) ∧ ∀ r, t ∣ ∑ k, a k * c k r := by
  let I := Ideal.span {t}
  let J := I.map f
  let q := Ideal.quotientMap J f Ideal.le_comap_map
  let := q.toAlgebra
  have hI := Ideal.Quotient.mk_surjective (I := I)
  have hJ := Ideal.Quotient.mk_surjective (I := J)
  change Module.Flat (R ⧸ I) (D ⧸ J) ↔ _
  rw [Module.Flat.iff_forall_isTrivialRelation]
  simp_rw [hI.comp_left.forall, hJ.comp_left.forall, Module.IsTrivialRelation,
    hI.comp_left.comp_left.exists, hJ.comp_left.exists, Function.comp_apply,
    Algebra.smul_def, RingHom.algebraMap_toAlgebra, q, Ideal.quotientMap_mk, ← map_mul, ← map_sum,
    Ideal.Quotient.eq, Ideal.Quotient.eq_zero_iff_mem]
  simp [J, I, Ideal.map_span, Ideal.mem_span_singleton]

open PrimeSpectrum in
private theorem surjective_comap_quotientMap_comp (i : R →+* B) (j : B →+* D) (I : Ideal R)
    (hj : Function.Surjective (comap j))
    (hi : Function.Surjective (comap (Ideal.quotientMap (I.map i) i Ideal.le_comap_map))) :
    Function.Surjective
      (comap (Ideal.quotientMap (I.map (j.comp i)) (j.comp i) Ideal.le_comap_map)) := by
  intro P
  obtain ⟨Q, rfl⟩ := hi P
  obtain ⟨T, hT⟩ := hj (comap (Ideal.Quotient.mk _) Q)
  have he : T ∈ Set.range (comap (Ideal.Quotient.mk (I.map (j.comp i)))) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      mem_zeroLocus, SetLike.coe_subset_coe, ← Ideal.map_map, Ideal.map_le_iff_le_comap,
      ← comap_asIdeal, hT, comap_asIdeal]
    intro x hx
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact Ideal.zero_mem _
  obtain ⟨T, rfl⟩ := he
  refine ⟨T, comap_injective_of_surjective _ Ideal.Quotient.mk_surjective ?_⟩
  rw [← comap_comp_apply, ← comap_comp_apply, Ideal.quotientMap_comp_mk,
    Ideal.quotientMap_comp_mk, comap_comp_apply, comap_comp_apply, comap_comp_apply, hT]

variable (i : R →+* B) (j : B →+* D) (p : ℕ) [ExpChar R p] [IsPRadical j p]

private theorem exists_pow_relation (t : R) {l : ℕ} (a : Fin l → R)
    (x : Fin l → D) (hx : j (i t) ∣ ∑ k, j (i (a k)) * x k) :
    ∃ (n : ℕ) (b : Fin l → B), (∀ k, j (b k) = x k ^ p ^ n) ∧
      i (t ^ p ^ n) ∣ ∑ k, i (a k ^ p ^ n) * b k := by
  rcases subsingleton_or_nontrivial D with _ | _
  · exact ⟨0, fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _, by simp⟩
  obtain ⟨d, hd⟩ := hx
  -- Lift the witness of divisibility together with all the terms of the relation.
  obtain ⟨n, b, hb⟩ := pow_mem_of_finite j p (fun k : Option (Fin l) ↦ k.elim d x)
  obtain _ | ⟨hp⟩ := ‹ExpChar R p›
  · have hj : Function.Injective j := (RingHom.injective_iff_ker_eq_bot _).mpr <|
      bot_unique ((pNilradical_one (R := B)) ▸ ker_le j 1)
    simp only [one_pow, pow_one] at hb ⊢
    refine ⟨n, fun k ↦ b (some k), fun k ↦ hb _, b none, hj ?_⟩
    simpa only [map_sum, map_mul, hb, Option.elim_some, Option.elim_none] using hd
  have : Fact p.Prime := ⟨hp⟩
  have := j.domain_nontrivial
  have := TauCeti.charP_of_ringHom_of_prime i p
  have := TauCeti.charP_of_ringHom_of_prime (j.comp i) p
  have he : (∑ k, i (a k) ^ p ^ n * b (some k)) - i t ^ p ^ n * b none ∈ pNilradical B p := by
    refine ker_le j p ?_
    rw [RingHom.mem_ker, map_sub, map_sum, sub_eq_zero]
    simp_rw [map_mul, map_pow, hb, Option.elim_some, Option.elim_none, ← mul_pow,
      ← sum_pow_char_pow, hd]
  -- A further Frobenius power kills the error in the kernel of `j`.
  obtain ⟨m, hm⟩ := mem_pNilradical.mp he
  refine ⟨n + m, fun k ↦ b (some k) ^ p ^ m, fun k ↦ ?_, b none ^ p ^ m, ?_⟩
  · rw [map_pow, hb, Option.elim_some, ← pow_mul, ← pow_add]
  · rw [sub_pow_char_pow, sub_eq_zero, sum_pow_char_pow] at hm
    simp_rw [mul_pow, ← pow_mul, ← pow_add] at hm
    simpa only [map_pow] using hm

variable [PerfectRing R p] [PerfectRing D p]

/-- If `R → B` is flat modulo `t^(p^n)` for every `n`, the composite with a `p`-radical
map `B → D` to a perfect ring is flat modulo `t`, provided `R` is perfect. -/
theorem flat_quotientMap (t : R) (h : ∀ n : ℕ,
    (Ideal.quotientMap ((Ideal.span {t ^ p ^ n}).map i) i Ideal.le_comap_map).Flat) :
    (Ideal.quotientMap ((Ideal.span {t}).map (j.comp i)) (j.comp i) Ideal.le_comap_map).Flat := by
  refine (flat_quotientMap_iff _ _).mpr ?_
  intro l a x hx
  rcases subsingleton_or_nontrivial D with _ | _
  · exact ⟨0, fun _ ↦ Fin.elim0, Fin.elim0, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩,
      fun r ↦ Fin.elim0 r⟩
  obtain ⟨n, b, hb, hrel⟩ := exists_pow_relation i j p t a x hx
  obtain ⟨m, c, y, hc, hy⟩ :=
    (flat_quotientMap_iff _ _).mp (h n) l (fun k ↦ a k ^ p ^ n) b hrel
  obtain _ | ⟨hp⟩ := ‹ExpChar R p›
  · simp only [one_pow, pow_one] at hb hy
    refine ⟨m, c, j ∘ y, fun k ↦ ?_, hy⟩
    simpa only [map_sub, map_sum, map_mul, one_pow, pow_one, Function.comp_apply,
      RingHom.comp_apply, hb] using map_dvd j (hc k)
  have : Fact p.Prime := ⟨hp⟩
  have := TauCeti.charP_of_ringHom_of_prime (j.comp i) p
  -- Take roots of a trivialization and check the equations after applying Frobenius.
  refine ⟨m, fun k r ↦ (iterateFrobeniusEquiv R p n).symm (c k r),
    fun r ↦ (iterateFrobeniusEquiv D p n).symm (j (y r)), fun k ↦ ?_, fun r ↦ ?_⟩
  · apply (map_dvd_iff (iterateFrobeniusEquiv D p n)).mp
    simp_rw [iterateFrobeniusEquiv_def, sub_pow_char_pow, sum_pow_char_pow, mul_pow,
      ← map_pow (j.comp i), TauCeti.iterateFrobeniusEquiv_symm_pow, ← hb, RingHom.comp_apply]
    simpa only [map_sub, map_sum, map_mul] using map_dvd j (hc k)
  · apply (map_dvd_iff (iterateFrobeniusEquiv R p n)).mp
    simp_rw [iterateFrobeniusEquiv_def, sum_pow_char_pow, mul_pow,
      TauCeti.iterateFrobeniusEquiv_symm_pow]
    exact hy r

include p in
/-- Over a perfect ring `R` of exponential characteristic `p`, faithful flatness of `R → B` modulo
all positive powers of `t` implies faithful flatness modulo `t` after perfecting `B`. -/
theorem faithfullyFlat_quotientMap (t : R)
    (h : ∀ n : ℕ, 0 < n →
      (Ideal.quotientMap ((Ideal.span {t ^ n}).map i) i Ideal.le_comap_map).FaithfullyFlat) :
    (Ideal.quotientMap ((Ideal.span {t}).map (j.comp i)) (j.comp i)
      Ideal.le_comap_map).FaithfullyFlat := by
  have : NeZero p := ⟨(expChar_pos R p).ne'⟩
  have h₁ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp (h 1 one_pos)).2
  rw [pow_one] at h₁
  refine RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr ⟨?_,
    surjective_comap_quotientMap_comp i j _ (isHomeomorph_comap j p).surjective h₁⟩
  exact flat_quotientMap i j p t fun n ↦ (h _ (expChar_pow_pos R p n)).flat

end IsPRadical
