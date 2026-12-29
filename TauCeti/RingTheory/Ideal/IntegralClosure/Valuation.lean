/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.RingTheory.Ideal.IntegralClosure
public import TauCeti.RingTheory.Valuation.Center
import TauCeti.RingTheory.Ideal.IntegralClosure.MinimalPrimes
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Valuation.Ideal.Map
import TauCeti.RingTheory.Valuation.SpanPow
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# The valuative criterion for integral closure of ideals

Let `I` be an ideal of a commutative ring `R`. An element `x` lies in the integral closure `I‾` if
and only if `φ x ∈ I V` for every ring homomorphism `φ` from `R` to a valuation ring `V`
(`Ideal.mem_integralClosure_iff_forall_valuationRing`). It is enough to test the valuation rings
between `R ⧸ P` and its fraction field `κ(P)`, for the minimal primes `P` of `R`
(`Ideal.mem_integralClosure_iff_forall_minimalPrimes_valuationSubring`). When `R` is a subring of a
field `K`, this says that `I‾` is the intersection of the ideals `I V ∩ R` over the valuation
subrings `V` of `K` containing `R` (`Ideal.integralClosure_eq_iInf_valuationSubring`).

Over a valuation ring `V` with valuation `v`, an element `y` lies in `I V` exactly when
`v y ≤ v a` for some `a ∈ I`. The criteria for valuation subrings are stated in this form.

## Method

One direction holds for every valuation `v` of `R`: if `v a < v x` for all `a ∈ I`, then in an
equation `x ^ d + a₁ x ^ (d - 1) + ⋯ + a_d = 0` with `aᵢ ∈ I ^ i` the first term has strictly larger
value than all the others, which is absurd.

Conversely, let `R ⊆ K` and let `x ≠ 0` in `R` satisfy the condition for all valuation subrings
of `K` containing `R`. The elements `p(x⁻¹)`, for `p` in the Rees algebra `R[It] ⊆ R[t]`, form a
subring `S = R[I / x]` of `K`, and those with `p` of constant coefficient `0` form an ideal of `S`.
If this ideal were proper, it would lie in a maximal ideal `Q` of `S`, the centre of a valuation
subring `V ⊇ S`, so that every `a / x` with `a ∈ I` would be a nonunit of `V`, contrary to the
hypothesis. Hence `p(x⁻¹) = 1` for some such `p`, and the reverse of `1 - p` is an equation of `x`
over `I`. The general case follows by testing membership modulo the minimal primes.

The valuation subring `V` can be any one centred at `Q`. Over a Noetherian ring `R` it can be taken
Noetherian, which gives the criterion of
`TauCeti/RingTheory/Ideal/IntegralClosure/DiscreteValuation.lean`.

## Main results

* `Valuation.exists_le_of_mem_integralClosure`: if `x ∈ I‾`, then `v x ≤ v a` for some
  `a ∈ I`, for every valuation `v` of `R`.
* `Ideal.integralClosure_eq_self_of_valuationRing`: every ideal of a valuation domain is integrally
  closed.
* `Ideal.mem_integralClosure_of_aeval_inv_eq_one`: an element `x ≠ 0` of a subring of a field is
  integral over `I` if `p(x⁻¹) = 1` for some `p` in the Rees algebra of `I` with constant
  coefficient `0`.
* `Ideal.exists_subalgebra_isMaximal_forall_valuation_lt`: if `x` is not integral over `I`, then
  some `R`-subalgebra `S` of `K` has a maximal ideal `Q`, with maximal contraction to `R`, such that
  every valuation subring centred at `Q` gives each `a ∈ I` a strictly smaller value than `x`.
* `Ideal.mem_integralClosure_iff_forall_valuationSubring` and
  `Ideal.integralClosure_eq_iInf_valuationSubring`: the criterion for a subring of a field.
* `Ideal.mem_integralClosure_iff_forall_minimalPrimes_valuationSubring`: the criterion through the
  minimal primes of `R`.
* `Ideal.mem_integralClosure_iff_forall_valuationRing`: the criterion through all ring
  homomorphisms to valuation rings.
* `Ideal.integralClosure_mul_colon`: the cancellation law `(J * I)‾ : I = J‾` for a finitely
  generated ideal `I` contained in no minimal prime.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Propositions 6.8.1, 6.8.2 and 6.8.10,
  Theorem 6.8.3 and Corollary 6.8.7.
-/

public section

open Polynomial

universe u

variable {R : Type*} [CommRing R] {I : Ideal R} {x : R}

namespace Valuation

open Ideal

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀)

/-- If `x` is integral over an ideal `I`, then every valuation `v` of the ring has `v x ≤ v a` for
some `a ∈ I` (Huneke–Swanson, Proposition 6.8.10). -/
theorem exists_le_of_mem_integralClosure (hx : x ∈ I.integralClosure) :
    ∃ a ∈ I, v x ≤ v a := by
  by_contra! h
  obtain ⟨p, hp, hpI, hpx⟩ := isIntegralElem_iff.mp (mem_integralClosure_iff.mp hx)
  have hx0 : 0 < v x := by simpa using h 0 I.zero_mem
  -- In `p x = 0` the leading term `x ^ d` has the strictly largest value.
  rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at hpx
  refine (v.map_sum_lt' (g := v x ^ p.natDegree) (pow_pos hx0 _) fun i hi ↦ ?_).ne
    (by rw [eq_neg_of_add_eq_zero_left hpx, v.map_neg, map_pow])
  have hi := Finset.mem_range.mp hi
  rw [map_mul, map_pow, ← Nat.sub_add_cancel hi.le, pow_add]
  simpa using mul_lt_mul_of_pos_right
    (v.map_lt_pow_of_mem_pow h (Nat.sub_ne_zero_of_lt hi) (hpI i)) (pow_pos hx0 i)

end Valuation

namespace Ideal

section ValuationRing

variable {V : Type*} [CommRing V] [IsDomain V] [ValuationRing V]

/-- Every ideal of a valuation domain is integrally closed (Huneke–Swanson, Proposition 6.8.1). -/
@[simp]
theorem integralClosure_eq_self_of_valuationRing (I : Ideal V) : I.integralClosure = I := by
  refine le_antisymm (fun x hx ↦ ?_) (le_integralClosure I)
  obtain ⟨a, ha, hxa⟩ := ((ValuationRing.valuation V (FractionRing V)).comap
    (algebraMap V _)).exists_le_of_mem_integralClosure hx
  exact I.mem_of_dvd ((ValuationRing.integers V (FractionRing V)).dvd_of_le hxa) ha

/-- An ideal and its integral closure have the same extension to a valuation domain
(Huneke–Swanson, Proposition 6.8.1). -/
@[simp]
theorem map_integralClosure_of_valuationRing (φ : R →+* V) (I : Ideal R) :
    I.integralClosure.map φ = I.map φ :=
  le_antisymm ((map_integralClosure_le φ I).trans (integralClosure_eq_self_of_valuationRing _).le)
    (map_mono (le_integralClosure I))

/-- The contraction to `R` of an ideal of a valuation domain is integrally closed. -/
@[simp]
theorem integralClosure_comap_of_valuationRing (φ : R →+* V) (I : Ideal V) :
    (I.comap φ).integralClosure = I.comap φ := by
  refine le_antisymm (map_le_iff_le_comap.mp ?_) (le_integralClosure _)
  rw [map_integralClosure_of_valuationRing]
  exact map_comap_le

end ValuationRing

section Field

variable {K : Type*} [Field K] [Algebra R K]

/-- Let `R` be a subring of a field `K`, and let `x ∈ R` be nonzero in `K`. If a polynomial `p` in
the Rees algebra of `I` has constant coefficient `0` and takes the value `1` at `x⁻¹`, then `x` is
integral over `I`: the reverse of `1 - p` is an integral equation. -/
theorem mem_integralClosure_of_aeval_inv_eq_one [FaithfulSMul R K]
    (hx : algebraMap R K x ≠ 0) {p : R[X]} (hp : p ∈ reesAlgebra I) (hp0 : p.coeff 0 = 0)
    (hpx : aeval (algebraMap R K x)⁻¹ p = 1) : x ∈ I.integralClosure := by
  have : Nontrivial R := ⟨x, 0, fun h ↦ hx (by rw [h, map_zero])⟩
  set q := 1 - p with hq
  have hqI : q ∈ reesAlgebra I := sub_mem (one_mem _) hp
  have hq0 : q.coeff 0 = 1 := by simp [hq, hp0]
  have htrail : q.natTrailingDegree = 0 :=
    natTrailingDegree_eq_zero.mpr (.inr (by simp [hq0]))
  refine mem_integralClosure_iff.mpr (isIntegralElem_iff.mpr ⟨q.reverse, ?_, fun i ↦ ?_, ?_⟩)
  · rw [Monic, reverse_leadingCoeff, trailingCoeff, htrail, hq0]
  · rw [reverse_natDegree, htrail, Nat.sub_zero, coeff_reverse]
    rcases le_or_gt i q.natDegree with hi | hi
    · rw [revAt_le hi]
      exact (mem_reesAlgebra_iff I q).mp hqI _
    · simp [Nat.sub_eq_zero_of_le hi.le]
  · let := invertibleOfNonzero (inv_ne_zero hx)
    have h := (eval₂_reverse_eq_zero_iff (algebraMap R K) (algebraMap R K x)⁻¹ q).mpr
      (by rw [← aeval_def, hq, map_sub, hpx, map_one, sub_self])
    rw [invOf_eq_inv, inv_inv, eval₂_at_apply] at h
    exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R K)).mp h

/-- Let `f : A → S` be a surjective map of `R`-algebras, and `N` an ideal of `A` with `A = R + N`
such that `f` does not take the value `1` on `N`. Then `S` has a maximal ideal `Q` that contains
`f(N)`, and `Q ∩ R` is a maximal ideal of `R`. -/
private theorem exists_isMaximal_of_forall_ne_one {A S : Type*} [CommRing A] [CommRing S]
    [Algebra R A] [Algebra R S] (f : A →ₐ[R] S) (hf : Function.Surjective f) {N : Ideal A}
    (hN : ∀ p, ∃ r, p - algebraMap R A r ∈ N) (h1 : ∀ p ∈ N, f p ≠ 1) :
    ∃ Q : Ideal S, Q.IsMaximal ∧ (Q.under R).IsMaximal ∧ ∀ p ∈ N, f p ∈ Q := by
  have hJ : N.map (f : A →+* S) ≠ ⊤ := by
    rw [ne_eq, eq_top_iff_one, mem_map_iff_of_surjective (f : A →+* S) hf]
    rintro ⟨p, hp, hpx⟩
    exact h1 p hp hpx
  obtain ⟨Q, hQ, hJQ⟩ := exists_le_maximal _ hJ
  have hNQ (p : A) (hp : p ∈ N) : f p ∈ Q := hJQ (mem_map_of_mem _ hp)
  refine ⟨Q, hQ, ?_, hNQ⟩
  -- The composite `R → S → S ⧸ Q` is surjective.
  refine isMaximal_comap_of_surjective_quotient_mk_comp (algebraMap R S)
    ((Quotient.mk_surjective.comp hf).forall.mpr fun p ↦ ?_)
  obtain ⟨r, hr⟩ := hN p
  refine ⟨r, (Quotient.eq.mpr ?_).symm⟩
  simpa using hNQ _ hr

/-- Let `R` be a subring of a field `K`, and let `x ∈ R` not be integral over `I`. There is an
`R`-subalgebra `S` of `K` (in the proof, `R[I / x]`) with a maximal ideal `Q` such that every
valuation subring of `K` centred at `Q` on `S` gives each `a ∈ I` a strictly smaller value than `x`.
Moreover `Q ∩ R` is a maximal ideal of `R`, and `S` is a finitely generated `R`-algebra if `I` is a
finitely generated ideal. -/
theorem exists_subalgebra_isMaximal_forall_valuation_lt [FaithfulSMul R K]
    (hx : x ∉ I.integralClosure) :
    ∃ (S : Subalgebra R K) (Q : Ideal S), (I.FG → S.FG) ∧ Q.IsMaximal ∧ (Q.under R).IsMaximal ∧
      ∀ V : ValuationSubring K, V.IsCenteredAt Q →
        ∀ a ∈ I, V.valuation (algebraMap R K a) < V.valuation (algebraMap R K x) := by
  have hx0 : algebraMap R K x ≠ 0 := fun h ↦ hx <| by
    rw [(map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R K)).mp h]
    exact zero_mem _
  -- `S` is the image of `f : R[It] → K`, the evaluation at `x⁻¹`, and `Q` contains the image of the
  -- ideal `N` of the elements of `R[It]` with constant coefficient `0`.
  let f : reesAlgebra I →ₐ[R] K := (aeval (algebraMap R K x)⁻¹).comp (reesAlgebra I).val
  let N : Ideal (reesAlgebra I) :=
    RingHom.ker ((constantCoeff : R[X] →+* R).comp (algebraMap (reesAlgebra I) R[X]))
  have hN (p : reesAlgebra I) : p ∈ N ↔ (p : R[X]).coeff 0 = 0 := by simp [N]
  obtain ⟨Q, hQ, hQR, hNQ⟩ := exists_isMaximal_of_forall_ne_one f.rangeRestrict
    f.rangeRestrict_surjective (N := N) (fun p ↦ ⟨(p : R[X]).coeff 0, (hN _).mpr (by simp)⟩)
    fun p hp hpx ↦ hx (mem_integralClosure_of_aeval_inv_eq_one hx0 p.property ((hN p).mp hp)
      (by simpa [f] using congr(($hpx : K))))
  refine ⟨f.range, Q, fun hI ↦ ?_, hQ, hQR, fun V hV a ha ↦ ?_⟩
  · rw [← Algebra.map_top]
    exact ((reesAlgebra I).fg_top.mpr (reesAlgebra.fg hI)).map f
  · have hmem := (hV.algebraMap_mem_nonunits_iff _).mpr
      (hNQ ⟨monomial 1 a, reesAlgebra.monomial_mem.mpr (by simpa)⟩ (by simp [hN, coeff_monomial]))
    replace hmem : algebraMap R K a * (algebraMap R K x)⁻¹ ∈ V.nonunits := by
      simpa [f, aeval_monomial] using hmem
    rwa [V.mem_nonunits_iff, map_mul, map_inv₀,
      mul_inv_lt_iff₀ (pos_iff_ne_zero.mpr (V.valuation.ne_zero_iff.mpr hx0)), one_mul] at hmem

variable (K) in
/-- **Valuative criterion for a subring of a field.** Let `R` be a subring of a field `K`. An
element `x` of `R` is integral over an ideal `I` if and only if, for every valuation subring `V` of
`K` containing `R`, the value of `x` is at most that of some element of `I`, that is, `x ∈ I V`
(Huneke–Swanson, Proposition 6.8.2). -/
theorem mem_integralClosure_iff_forall_valuationSubring [FaithfulSMul R K] :
    x ∈ I.integralClosure ↔ ∀ V : ValuationSubring K, (∀ r, algebraMap R K r ∈ V) →
      ∃ a ∈ I, V.valuation (algebraMap R K x) ≤ V.valuation (algebraMap R K a) := by
  refine ⟨fun hx V _ ↦
    (V.valuation.comap (algebraMap R K)).exists_le_of_mem_integralClosure hx, fun h ↦ ?_⟩
  by_contra hx
  obtain ⟨S, Q, -, hQ, -, hV⟩ := exists_subalgebra_isMaximal_forall_valuation_lt (K := K) hx
  obtain ⟨V, hmem, hnon⟩ := (algebraMap S K).exists_valuationSubring_mem_and_mem_nonunits_iff Q
    ((FaithfulSMul.ker_algebraMap_eq_bot S K).trans_le bot_le)
  obtain ⟨a, ha, hxa⟩ := h V fun r ↦ hmem (algebraMap R S r)
  exact (hV V ⟨hmem, hnon⟩ a ha).not_ge hxa

variable (K) in
/-- **Valuative criterion for a subring of a field**, in terms of ideals: if `R` is a subring of a
field `K`, then the integral closure of an ideal `I` of `R` is the intersection of the ideals
`I V ∩ R`, for `V` a valuation subring of `K` containing `R` (Huneke–Swanson,
Proposition 6.8.2). -/
theorem integralClosure_eq_iInf_valuationSubring [FaithfulSMul R K] (I : Ideal R) :
    I.integralClosure = ⨅ V : {V : ValuationSubring K // ∀ r, algebraMap R K r ∈ V},
      (I.map ((algebraMap R K).codRestrict V.val V.property)).comap
        ((algebraMap R K).codRestrict V.val V.property) := by
  ext x
  simp only [mem_iInf, mem_comap, Subtype.forall,
    ValuationSubring.codRestrict_mem_map_iff_exists_valuation_le]
  exact mem_integralClosure_iff_forall_valuationSubring K

end Field

/-- **Valuative criterion through the minimal primes.** An element `x` of a commutative ring `R` is
integral over an ideal `I` if and only if, for every minimal prime `P` of `R` and every valuation
subring `V` of the field `κ(P)` containing the image of `R`, the value of `x` is at most that of
some element of `I`, that is, the image of `x` lies in `I V` (Huneke–Swanson, Theorem 6.8.3). -/
theorem mem_integralClosure_iff_forall_minimalPrimes_valuationSubring :
    x ∈ I.integralClosure ↔ ∀ (P : Ideal R) [P.IsPrime], P ∈ minimalPrimes R →
      ∀ V : ValuationSubring P.ResidueField, (∀ r, algebraMap R P.ResidueField r ∈ V) →
        ∃ a ∈ I, V.valuation (algebraMap R P.ResidueField x) ≤
          V.valuation (algebraMap R P.ResidueField a) := by
  refine ⟨fun hx P _ _ V _ ↦
    (V.valuation.comap (algebraMap R P.ResidueField)).exists_le_of_mem_integralClosure hx,
    fun h ↦ mem_integralClosure_iff_forall_minimalPrimes.mpr fun P hP ↦ ?_⟩
  have : P.IsPrime := hP.1.1
  refine (mem_integralClosure_iff_forall_valuationSubring P.ResidueField).mpr fun V hV ↦ ?_
  obtain ⟨a, ha, hxa⟩ := h P hP V fun r ↦ by simpa using hV (Quotient.mk P r)
  exact ⟨Quotient.mk P a, mem_map_of_mem _ ha, by simpa using hxa⟩

/-- **Valuative criterion.** An element `x` of a commutative ring `R` is integral over an ideal `I`
if and only if `φ x ∈ I V` for every ring homomorphism `φ` from `R` to a valuation domain `V`.
Huneke–Swanson, Theorem 6.8.3, tests only the valuation rings between `R ⧸ P` and `κ(P)` for the
minimal primes `P` of `R`; see
`Ideal.mem_integralClosure_iff_forall_minimalPrimes_valuationSubring`. -/
theorem mem_integralClosure_iff_forall_valuationRing {R : Type u} [CommRing R] {I : Ideal R}
    {x : R} :
    x ∈ I.integralClosure ↔
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] (φ : R →+* V),
        φ x ∈ I.map φ := by
  refine ⟨fun hx V _ _ _ φ ↦ map_integralClosure_of_valuationRing φ I ▸ mem_map_of_mem φ hx,
    fun h ↦ mem_integralClosure_iff_forall_minimalPrimes_valuationSubring.mpr fun P _ _ V hV ↦ ?_⟩
  exact (V.codRestrict_mem_map_iff_exists_valuation_le hV).mp (h V _)

/-- **Cancellation.** If `I` is a finitely generated ideal contained in no minimal prime of `R`, for
instance a nonzero finitely generated ideal of a domain, then `(J * I)‾ : I = J‾` for every ideal
`J` (Huneke–Swanson, Corollary 6.8.7, for domains). -/
theorem integralClosure_mul_colon (J : Ideal R) (hI : I.FG)
    (hmin : ∀ P ∈ minimalPrimes R, ¬ I ≤ P) :
    (J * I).integralClosure.colon (I : Set R) = J.integralClosure := by
  refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ Submodule.mem_colon.mpr fun a ha ↦
    integralClosure_mul_integralClosure_le J I (mul_mem_mul hx (le_integralClosure I ha))
  refine mem_integralClosure_iff_forall_minimalPrimes_valuationSubring.mpr fun P _ hP V hV ↦ ?_
  rw [← V.codRestrict_mem_map_iff_exists_valuation_le hV]
  set φ := (algebraMap R P.ResidueField).codRestrict V hV
  -- `I V` is generated by the image of a single `a ∈ I`, which is not zero as `I` is not in `P`.
  obtain ⟨a, ha, hdvd⟩ := exists_mem_forall_dvd_map_of_fg φ hI
  have hIa : I.map φ ≤ span {φ a} :=
    map_le_iff_le_comap.mpr fun b hb ↦ mem_comap.mpr (mem_span_singleton.mpr (hdvd b hb))
  have ha0 : φ a ≠ 0 := fun h0 ↦ hmin P hP fun b hb ↦ by
    have hb0 : φ b = 0 := by simpa [h0] using hdvd b hb
    exact algebraMap_residueField_eq_zero.mp
      (by simpa [φ] using congr(($hb0 : P.ResidueField)))
  have hmem : φ x * φ a ∈ J.map φ * span {φ a} := by
    have := mem_map_of_mem φ (Submodule.mem_colon.mp hx a ha)
    rw [map_integralClosure_of_valuationRing, Ideal.map_mul, smul_eq_mul, map_mul] at this
    exact mul_mono_right hIa this
  obtain ⟨z, hz, hzx⟩ := mem_mul_span_singleton.mp hmem
  exact mul_right_cancel₀ ha0 hzx ▸ hz

end Ideal

end
