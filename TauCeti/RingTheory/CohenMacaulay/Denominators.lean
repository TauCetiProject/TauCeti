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

The extension may start from a map that already has denominators on finitely many elements.
This handles double sequences: a sequence over `R` followed by a sequence over an
`R`-algebra `S`. Suppose `D` maps to an `S`-algebra `D'` sending the roots on `D` to divisors
of the roots on `D'`. Then the denominators produced over `D` stay roots of those on `D'`,
and no double sequence is bad.

This is the evaluation argument of M. Hochster, *Big Cohen–Macaulay algebras in dimension
three via Heitmann's theorem*, Lemma 5.1, applied to algebra modifications as in
Y. André, *La conjecture du facteur direct*, Proposition 4.1.2, and to double
sequences as in Proposition 4.4.1 there.
-/

public section

open MvPolynomial TensorProduct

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

universe u v w

variable {R : Type u} [CommRing R] {xs : List R}
  {T T' : Type v} [CommRing T] [CommRing T'] [Algebra R T] [Algebra R T']
  {f : T →ₐ[R] T'} {D L : Type*} [CommRing D] [CommRing L] [Algebra R D] [Algebra R L]

open AlgebraModification

/-- For any finite set in the last algebra there is a uniform exponent clearing its
images under a suitable extension. The extension starts from a map `α : T → L` whose values
on a finite set `s₀`, depending only on `s`, have denominator `c`. The exponent is chosen
*before* `c` and the element `z` killing the colon quotients, so the latter can be taken
arbitrarily far along a root sequence. -/
theorem exists_pow_mul_mem_range (hf : IsModificationSequence xs f) (s : Finset T') :
    ∃ (s₀ : Finset T) (N : ℕ), ∀ (j : D →ₐ[R] L), Function.Injective j →
      ∀ (α : T →ₐ[R] L) (c z : D), IsUnit (j c) → IsUnit (j z) →
      (∀ k (hk : k < xs.length) (y : D),
        algebraMap R D xs[k] * y ∈ (Ideal.ofList (xs.take k)).map (algebraMap R D) →
        z * y ∈ (Ideal.ofList (xs.take k)).map (algebraMap R D)) →
      (∀ t ∈ s₀, j c * α t ∈ j.range) →
      ∃ β : T' →ₐ[R] L, β.comp f = α ∧ ∀ t ∈ s, j ((c * z) ^ N) * β t ∈ j.range := by
  classical
  induction hf with
  | refl =>
    refine ⟨s, 1, fun j _ α c z _ _ _ hα ↦ ⟨α, rfl, fun t ht ↦ ?_⟩⟩
    rw [pow_one, map_mul, mul_right_comm]
    exact Subalgebra.mul_mem _ (hα t ht) (j.mem_range_self z)
  | @step A _ _ g _ k hk u hu ih =>
    let a := fun i : Fin (xs.take k).length ↦ (xs.take k)[i]
    rw [Ideal.ofList_eq_span_range_getElem, Ideal.map_span, ← Set.range_comp] at hu
    obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hu
    -- Choose representatives and collect precisely the coefficients needed one stage back.
    choose P hP using mk_surjective (algebraMap R A ∘ a) u
    let coeffs := s.biUnion fun t ↦ (P t).support.image (P t).coeff
    obtain ⟨s₀, N, hN⟩ := ih (insert u (Finset.univ.image v ∪ coeffs))
    let δ := s.sup fun t ↦ (P t).totalDegree
    refine ⟨s₀, N + (N + 1) * δ, fun j hj α c z hc hz hcolon hα ↦ ?_⟩
    obtain ⟨β, hβ, hb⟩ := hN j hj α c z hc hz hcolon hα
    obtain ⟨γ, hγ, -, hbound⟩ := exists_lift_of_mul_mem j hj β a (x := xs[k]) (v := v)
      hv (c := (c * z) ^ N) (z := z)
      (by rw [map_mul, map_pow, map_mul]; exact ((hc.mul hz).pow N).mul hz)
      (hb u (by simp)) (fun i ↦ hb _ (by simp))
      (by simpa only [Ideal.ofList_eq_span_range_getElem] using hcolon k hk)
    refine ⟨γ, (congrArg (·.comp g) hγ).trans hβ, fun t ht ↦ ?_⟩
    have H := hbound (P t) δ (Finset.le_sup (f := fun t ↦ (P t).totalDegree) ht) ((c * z) ^ N)
      fun m hm ↦ hb _ (Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ hm⟩)))
    rw [hP t] at H
    -- The bound `(c z)ᴺ ((c z)ᴺ z)^δ` divides `(c z)^(N + (N + 1) δ)`, with cofactor `c ^ δ`.
    have he : (c * z) ^ (N + (N + 1) * δ) = c ^ δ * ((c * z) ^ N * ((c * z) ^ N * z) ^ δ) := by
      ring
    rw [he, map_mul, mul_assoc]
    exact Subalgebra.mul_mem _ (j.mem_range_self _) H

/-- If `I B = B`, a finite subset of `B` detects membership in `I D`: an element `e` of `D`
lies in `I D` once `j e` clears the images of this subset under some algebra map `B → L`.
Here `j : D → L` is injective. -/
private theorem exists_finset_forall_mem_map {A B D L : Type*} [CommRing A] [CommRing B]
    [CommRing D] [CommRing L] [Algebra A B] [Algebra A D] [Algebra A L] {I : Ideal A}
    (h : I.map (algebraMap A B) = ⊤) (j : D →ₐ[A] L) (hj : Function.Injective j) :
    ∃ s : Finset B, ∀ (β : B →ₐ[A] L) (e : D), (∀ b ∈ s, j e * β b ∈ j.range) →
      e ∈ I.map (algebraMap A D) := by
  classical
  -- Extract a finite equation for 1, without assuming that I is finitely generated.
  rw [Ideal.map, Ideal.span_eq_top_iff_finite] at h
  obtain ⟨s, hs, hs'⟩ := h
  choose a ha he using fun i : s ↦ hs i.property
  have hone : (1 : B) ∈ Ideal.span (Set.range (Subtype.val : (↑s : Set B) → B)) := by
    rw [Subtype.range_coe, hs']
    exact Submodule.mem_top
  obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp hone
  refine ⟨Finset.univ.image v, fun β e hb ↦ ?_⟩
  choose w hw using fun i ↦ j.mem_range.mp (hb (v i) (by simp))
  -- Clearing the equation in `L` writes `e` as a combination of elements of `I`.
  have hw' : ∑ i, w i * algebraMap A D (a i) = e := by
    apply hj
    simp only [map_sum, map_mul, hw, AlgHom.commutes, mul_assoc, ← Finset.mul_sum]
    have H := congrArg β hv
    simp only [map_sum, map_mul, map_one] at H
    simpa only [← he, AlgHom.commutes, mul_one] using congrArg (j e * ·) H
  rw [← hw']
  exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (ha i))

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
  intro hbad
  let L := Localization.Away (r 0)
  let j := IsScalarTower.toAlgHom R D L
  have hj : Function.Injective j := IsLocalization.injective L (Submonoid.powers_le.mpr hreg)
  obtain ⟨s, hs⟩ := exists_finset_forall_mem_map hbad j hj
  obtain ⟨_, N, hN⟩ := hf.exists_pow_mul_mem_range (D := D) (L := L) s
  apply hI
  intro x hx
  obtain ⟨n, hn⟩ := exists_pow_dvd_of_mem_span_range_compatible_roots hp hr hx N
  refine Ideal.mem_of_dvd _ hn ?_
  have hz : IsUnit (j (r n)) := isUnit_of_dvd_unit
    (map_dvd j (dvd_of_compatible_roots hr (Nat.zero_le n)))
    (IsLocalization.Away.algebraMap_isUnit (r 0))
  obtain ⟨β, -, hb⟩ := hN j hj (j.comp α) 1 (r n) (by simp) hz (hcolon n)
    fun t _ ↦ by simp
  rw [one_mul] at hb
  exact hs β _ hb

section DoubleSequence

variable {S : Type w} [CommRing S] [Algebra R S] {ys : List S}
  {U : Type (max w v)} [CommRing U] [Algebra S U] {g : S ⊗[R] T' →ₐ[S] U}
  {D' : Type*} [CommRing D'] [Algebra S D'] [Algebra R D'] [IsScalarTower R S D']

omit [IsScalarTower R S D'] in
/-- Denominators pass to a base change `S ⊗[R] T'`. Let `β : T' → L` be an algebra map and
`δL : L → L'` a map compatible with `δ : D → D'` and the embeddings `j`, `j'`. If `j e` clears
`β` on the second factors of a sum of pure tensors, then `j' e'` clears the induced map
`S ⊗[R] T' → L'` on that sum, for every multiple `e'` of `δ e`. -/
private theorem mul_lift_sum_tmul_mem_range {L L' : Type*} [CommRing L] [CommRing L']
    [Algebra R L] [Algebra S L'] [Algebra R L'] [IsScalarTower R S L'] (j : D →ₐ[R] L)
    (j' : D' →ₐ[S] L') (δ : D →ₐ[R] D') (δL : L →ₐ[R] L')
    (hδL : ∀ d, δL (j d) = j' (δ d)) (β : T' →ₐ[R] L) {e : D} {e' : D'} (he : δ e ∣ e')
    (P : Finset (S × T')) (hP : ∀ q ∈ P, j e * β q.2 ∈ j.range) :
    j' e' * Algebra.TensorProduct.lift (Algebra.ofId S L') (δL.comp β) (fun _ _ ↦ .all _ _)
      (∑ q ∈ P, q.1 ⊗ₜ q.2) ∈ j'.range := by
  obtain ⟨c, rfl⟩ := he
  rw [map_sum, Finset.mul_sum]
  refine Subalgebra.sum_mem _ fun q hq ↦ ?_
  obtain ⟨d, hd⟩ := j.mem_range.mp (hP q hq)
  have H := congrArg δL hd
  rw [map_mul, hδL, hδL] at H
  have : j' (δ e * c) * Algebra.TensorProduct.lift (Algebra.ofId S L') (δL.comp β)
      (fun _ _ ↦ .all _ _) (q.1 ⊗ₜ q.2) = algebraMap S L' q.1 * j' (c * δ d) := by
    simp only [Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, Algebra.ofId_apply, map_mul,
      H]
    ring
  rw [this]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (j'.mem_range_self _)

/-- **No bad double sequence from almost regularity.** Let `f : T → T'` be a sequence of
algebra modifications over `R` with respect to `xs`, and `g : S ⊗[R] T' → U` one over an
`R`-algebra `S` with respect to `ys`. Suppose `T` maps to an `R`-algebra `D`, and `D` maps to an
`S`-algebra `D'` by `δ`. Suppose compatible roots `r` of a nonzerodivisor of `D` kill the
successive colon quotients of `xs` on `D`, and compatible roots `r'` of a nonzerodivisor of `D'`
those of `ys` on `D'`. If `δ (r n)` divides `r' n` for every `n` and the ideal of the `r'`
survives modulo `J D'`, then `J U ≠ U`. -/
theorem map_ne_top_tensorProduct_of_compatible_roots (hf : IsModificationSequence xs f)
    (hg : IsModificationSequence ys g) (α : T →ₐ[R] D) (δ : D →ₐ[R] D')
    {p : ℕ} (hp : 2 ≤ p) {r : ℕ → D} (hr : ∀ n, r (n + 1) ^ p = r n)
    (hreg : r 0 ∈ nonZeroDivisors D)
    (hcolon : ∀ n k (hk : k < xs.length) (y : D),
      algebraMap R D xs[k] * y ∈ (Ideal.ofList (xs.take k)).map (algebraMap R D) →
      r n * y ∈ (Ideal.ofList (xs.take k)).map (algebraMap R D))
    {r' : ℕ → D'} (hr' : ∀ n, r' (n + 1) ^ p = r' n) (hreg' : r' 0 ∈ nonZeroDivisors D')
    (hcolon' : ∀ n k (hk : k < ys.length) (y : D'),
      algebraMap S D' ys[k] * y ∈ (Ideal.ofList (ys.take k)).map (algebraMap S D') →
      r' n * y ∈ (Ideal.ofList (ys.take k)).map (algebraMap S D'))
    (hdvd : ∀ n, δ (r n) ∣ r' n)
    {J : Ideal S} (hJ : ¬ Ideal.span (Set.range r') ≤ J.map (algebraMap S D')) :
    J.map (algebraMap S U) ≠ ⊤ := by
  classical
  intro hbad
  let L := Localization.Away (r 0)
  let j := IsScalarTower.toAlgHom R D L
  have hj : Function.Injective j := IsLocalization.injective L (Submonoid.powers_le.mpr hreg)
  let L' := Localization.Away (r' 0)
  let j' := IsScalarTower.toAlgHom S D' L'
  have hj' : Function.Injective j' :=
    IsLocalization.injective L' (Submonoid.powers_le.mpr hreg')
  -- `δ` extends to the localizations, since `δ (r 0)` divides `r' 0`.
  let δL : L →ₐ[R] L' := IsLocalization.Away.liftAlgHom (r 0)
    (f := (IsScalarTower.toAlgHom R D' L').comp δ)
    (isUnit_of_dvd_unit (map_dvd (IsScalarTower.toAlgHom R D' L') (hdvd 0))
      (IsLocalization.Away.algebraMap_isUnit (r' 0)))
  have hδL (d : D) : δL (j d) = j' (δ d) := by simp [δL, j, j']
  obtain ⟨s, hs⟩ := exists_finset_forall_mem_map hbad j' hj'
  obtain ⟨s₀, N', hN'⟩ := hg.exists_pow_mul_mem_range (D := D') (L := L') s
  -- Write each element of `s₀` as a sum of pure tensors and collect their factors in `T'`.
  choose P hP using fun y : S ⊗[R] T' ↦ TensorProduct.exists_finset y
  obtain ⟨_, N, hN⟩ := hf.exists_pow_mul_mem_range (D := D) (L := L)
    (s₀.biUnion fun y ↦ (P y).image Prod.snd)
  apply hJ
  intro x hx
  obtain ⟨n, hn⟩ := exists_pow_dvd_of_mem_span_range_compatible_roots hp hr' hx ((N + 1) * N')
  refine Ideal.mem_of_dvd _ hn ?_
  have hz : IsUnit (j (r n)) := isUnit_of_dvd_unit
    (map_dvd j (dvd_of_compatible_roots hr (Nat.zero_le n)))
    (IsLocalization.Away.algebraMap_isUnit (r 0))
  have hz' : IsUnit (j' (r' n)) := isUnit_of_dvd_unit
    (map_dvd j' (dvd_of_compatible_roots hr' (Nat.zero_le n)))
    (IsLocalization.Away.algebraMap_isUnit (r' 0))
  -- Extend along the sequence over `R`, with denominators powers of `r n`.
  obtain ⟨β, -, hβ⟩ := hN j hj (j.comp α) 1 (r n) (by simp) hz (hcolon n) fun t _ ↦ by simp
  rw [one_mul] at hβ
  let γ : S ⊗[R] T' →ₐ[S] L' :=
    Algebra.TensorProduct.lift (Algebra.ofId S L') (δL.comp β) fun _ _ ↦ .all _ _
  -- Since `δ (r n)` divides `r' n`, the denominators of `γ` on `s₀` are powers of `r' n`.
  have hγ (y : S ⊗[R] T') (hy : y ∈ s₀) : j' (r' n ^ N) * γ y ∈ j'.range := by
    rw [hP y]
    exact mul_lift_sum_tmul_mem_range j j' δ δL hδL β
      (by rw [map_pow]; exact pow_dvd_pow_of_dvd (hdvd n) N) (P y) fun q hq ↦
        hβ q.2 (Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image_of_mem _ hq⟩)
  -- Extend along the sequence over `S`, and clear the equation for `1` in `L'`.
  obtain ⟨β', -, hβ'⟩ := hN' j' hj' γ (r' n ^ N) (r' n) (by rw [map_pow]; exact hz'.pow N) hz'
    (hcolon' n) hγ
  rw [← pow_succ, ← pow_mul] at hβ'
  exact hs β' _ hβ'

end DoubleSequence

end TauCeti.IsModificationSequence
