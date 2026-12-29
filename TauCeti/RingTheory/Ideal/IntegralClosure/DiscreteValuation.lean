/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.EssentialFiniteness
public import TauCeti.RingTheory.Ideal.IntegralClosure.Valuation
import TauCeti.RingTheory.DiscreteValuationRing.Domination
import TauCeti.RingTheory.Ideal.IntegralClosure.MinimalPrimes
import TauCeti.RingTheory.Valuation.Ideal.Map

/-!
# The valuative criterion for integral closure over a Noetherian ring

Let `I` be an ideal of a Noetherian ring `R`. An element `x` lies in the integral closure `I‾` if
and only if `φ x ∈ I V` for every ring homomorphism `φ` from `R` to a Noetherian valuation ring
`V`, that is, to a field or a discrete valuation ring
(`Ideal.mem_integralClosure_iff_forall_isNoetherianRing_valuationRing`). It is enough to test the
Noetherian valuation rings between `R ⧸ P` and its fraction field `κ(P)`, for the minimal primes `P`
of `R`. If `R` is a domain with fraction field `K` and is not a field, then `I‾` is the intersection
of the ideals `I V ∩ R` over the discrete valuation rings `V` of `K` that contain `R` with centre a
maximal ideal of `R` (`Ideal.integralClosure_eq_iInf_isDiscreteValuationRing`).

The fields cannot be left out in general: over a field `k` the element `1` is not integral over the
zero ideal, but `k` has no discrete valuation ring between it and its fraction field `k`.

## Method

Let `R` be a Noetherian subring of a field `K` that is finitely generated as a field over `R`, and
let `x ∈ R` not be integral over `I`. By `Ideal.exists_subalgebra_isMaximal_forall_valuation_lt`
there is a finitely generated `R`-subalgebra `S` of `K` (in the proof, `R[I / x]`) with a maximal
ideal `Q` such that `Q ∩ R` is maximal in `R`, and `x ∉ I V` for every valuation subring `V` of `K`
centred at `Q` on `S`. As `S` is Noetherian, some such `V` is Noetherian, and it is centred at
`Q ∩ R` on `R`. If `R` is not a field, then `Q ≠ 0`, and `V` can be taken to be a discrete valuation
ring.

## Main results

* `Ideal.mem_integralClosure_iff_forall_isNoetherianRing_valuationSubring`: the criterion for a
  Noetherian subring of a finitely generated field extension.
* `Ideal.mem_integralClosure_iff_forall_isDiscreteValuationRing` and
  `Ideal.integralClosure_eq_iInf_isDiscreteValuationRing`: the criterion through discrete valuation
  rings centred at maximal ideals.
* `Ideal.mem_integralClosure_iff_forall_minimalPrimes_isNoetherianRing_valuationSubring`: the
  criterion through the minimal primes of `R`.
* `Ideal.mem_integralClosure_iff_forall_isNoetherianRing_valuationRing` and
  `Ideal.le_integralClosure_iff_forall_isNoetherianRing_valuationRing`: the criterion through all
  ring homomorphisms to Noetherian valuation rings, for elements and for ideals.

## References

* I. Swanson and C. Huneke, *Integral Closure of Ideals, Rings, and Modules*, London Math. Soc.
  Lecture Note Ser. 336, Cambridge Univ. Press, 2006: Theorem 6.8.3 (3) and Proposition 6.8.4. The
  printed statements use discrete valuation rings only, and fail for a field `R`, `I = 0` and
  `x = 1`. Here the field `κ(P)` is included in the first, and `R` is assumed not to be a field in
  the second.
-/

public section

universe u

namespace Ideal

section Field

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {I : Ideal R} {x : R}
  (K : Type*) [Field K] [Algebra R K] [FaithfulSMul R K] [Algebra.EssFiniteType R K]

/-- The Noetherian case of `Ideal.exists_subalgebra_isMaximal_forall_valuation_lt`: if `R` is
Noetherian and the field `K` is finitely generated over `R`, then the subalgebra `S` can be taken
Noetherian and such that `K` is finitely generated as a field over `S`. -/
private theorem exists_isNoetherianRing_subalgebra_isMaximal (hx : x ∉ I.integralClosure) :
    ∃ (S : Subalgebra R K) (Q : Ideal S), IsNoetherianRing S ∧ Algebra.EssFiniteType S K ∧
      Q.IsMaximal ∧ (Q.under R).IsMaximal ∧ ∀ V : ValuationSubring K, V.IsCenteredAt Q →
        ∀ a ∈ I, V.valuation (algebraMap R K a) < V.valuation (algebraMap R K x) := by
  obtain ⟨S, Q, hS, h⟩ := exists_subalgebra_isMaximal_forall_valuation_lt (K := K) hx
  have : Algebra.FiniteType R S := S.fg_iff_finiteType.mp (hS (IsNoetherian.noetherian I))
  exact ⟨S, Q, Algebra.FiniteType.isNoetherianRing R S, .of_comp R S K, h⟩

/-- **Noetherian valuative criterion for a subring of a field.** Let `R` be a Noetherian subring of
a field `K` that is finitely generated as a field over `R`. An element `x` of `R` is integral over
an ideal `I` if and only if `x ∈ I V` for every Noetherian valuation subring `V` of `K` containing
`R`. -/
theorem mem_integralClosure_iff_forall_isNoetherianRing_valuationSubring :
    x ∈ I.integralClosure ↔ ∀ V : ValuationSubring K, IsNoetherianRing V →
      (∀ r, algebraMap R K r ∈ V) →
        ∃ a ∈ I, V.valuation (algebraMap R K x) ≤ V.valuation (algebraMap R K a) := by
  refine ⟨fun hx V _ ↦ (mem_integralClosure_iff_forall_valuationSubring K).mp hx V, fun h ↦ ?_⟩
  by_contra hx
  obtain ⟨S, Q, _, _, hQ, -, hV⟩ := exists_isNoetherianRing_subalgebra_isMaximal K hx
  obtain ⟨V, hVQ, hVN⟩ := TauCeti.exists_isCenteredAt_isNoetherianRing K Q
  obtain ⟨a, ha, hxa⟩ := h V hVN hVQ.under.algebraMap_mem
  exact (hV V hVQ a ha).not_ge hxa

/-- **Valuative criterion for discrete valuation rings.** Let `R` be a Noetherian domain that is not
a field, embedded in a field `K` that is finitely generated over `R`, for instance the fraction
field of `R`. An element `x` of `R` is integral over an ideal `I` if and only if `x ∈ I V` for every
discrete valuation ring `V` of `K` that contains `R` with centre a maximal ideal of `R`
(Huneke–Swanson, Proposition 6.8.4). -/
theorem mem_integralClosure_iff_forall_isDiscreteValuationRing (hR : ¬ IsField R) :
    x ∈ I.integralClosure ↔ ∀ V : ValuationSubring K, IsDiscreteValuationRing V →
      ∀ m : Ideal R, m.IsMaximal → V.IsCenteredAt m →
        ∃ a ∈ I, V.valuation (algebraMap R K x) ≤ V.valuation (algebraMap R K a) := by
  refine ⟨fun hx V _ m _ hVm ↦
    (mem_integralClosure_iff_forall_valuationSubring K).mp hx V hVm.algebraMap_mem, fun h ↦ ?_⟩
  by_contra hx
  obtain ⟨S, Q, _, _, hQ, hQR, hV⟩ := exists_isNoetherianRing_subalgebra_isMaximal K hx
  have : IsDomain R := (FaithfulSMul.algebraMap_injective R K).isDomain _
  have hQ0 : Q ≠ ⊥ := by
    rintro rfl
    exact Ring.ne_bot_of_isMaximal_of_not_isField hQR hR (under_bot R S)
  obtain ⟨V, hVQ, hVD⟩ := TauCeti.exists_isCenteredAt_isDiscreteValuationRing K hQ0
  obtain ⟨a, ha, hxa⟩ := h V hVD _ hQR hVQ.under
  exact (hV V hVQ a ha).not_ge hxa

/-- **Valuative criterion for discrete valuation rings**, in terms of ideals: let `R` be a
Noetherian domain that is not a field, embedded in a field `K` that is finitely generated over `R`.
The integral closure of an ideal `I` of `R` is the intersection of the ideals `I V ∩ R`, for `V` a
discrete valuation ring of `K` that contains `R` with centre a maximal ideal of `R`
(Huneke–Swanson, Proposition 6.8.4). -/
theorem integralClosure_eq_iInf_isDiscreteValuationRing (hR : ¬ IsField R) (I : Ideal R) :
    I.integralClosure = ⨅ V : {V : ValuationSubring K // IsDiscreteValuationRing V ∧
        ∃ m : Ideal R, m.IsMaximal ∧ V.IsCenteredAt m},
      (I.map ((algebraMap R K).codRestrict V.val fun r ↦
        V.property.right.elim fun _ h ↦ h.right.algebraMap_mem r)).comap
          ((algebraMap R K).codRestrict V.val fun r ↦
            V.property.right.elim fun _ h ↦ h.right.algebraMap_mem r) := by
  ext x
  simp only [mem_iInf, mem_comap, Subtype.forall,
    ValuationSubring.codRestrict_mem_map_iff_exists_valuation_le]
  exact (mem_integralClosure_iff_forall_isDiscreteValuationRing K hR).trans
    ⟨fun h V ⟨hVD, m, hm, hVm⟩ ↦ h V hVD m hm hVm, fun h V hVD m hm hVm ↦ h V ⟨hVD, m, hm, hVm⟩⟩

end Field

/-- **Noetherian valuative criterion through the minimal primes.** An element `x` of a Noetherian
ring `R` is integral over an ideal `I` if and only if, for every minimal prime `P` of `R` and every
Noetherian valuation subring `V` of the field `κ(P)` containing the image of `R`, the image of `x`
lies in `I V`. These valuation subrings are `κ(P)` itself and the discrete valuation rings of `κ(P)`
containing `R ⧸ P` (Huneke–Swanson, Theorem 6.8.3 (3), with the fields `κ(P)` included). -/
theorem mem_integralClosure_iff_forall_minimalPrimes_isNoetherianRing_valuationSubring
    {R : Type*} [CommRing R] [IsNoetherianRing R] {I : Ideal R} {x : R} :
    x ∈ I.integralClosure ↔ ∀ (P : Ideal R) [P.IsPrime], P ∈ minimalPrimes R →
      ∀ V : ValuationSubring P.ResidueField, IsNoetherianRing V →
        (∀ r, algebraMap R P.ResidueField r ∈ V) →
          ∃ a ∈ I, V.valuation (algebraMap R P.ResidueField x) ≤
            V.valuation (algebraMap R P.ResidueField a) := by
  refine ⟨fun hx P _ hP V _ ↦
    mem_integralClosure_iff_forall_minimalPrimes_valuationSubring.mp hx P hP V,
    fun h ↦ mem_integralClosure_iff_forall_minimalPrimes.mpr fun P hP ↦ ?_⟩
  have : P.IsPrime := hP.1.1
  have : Algebra.EssFiniteType (R ⧸ P) P.ResidueField := .of_comp R _ _
  refine (mem_integralClosure_iff_forall_isNoetherianRing_valuationSubring P.ResidueField).mpr
    fun V hVN hV ↦ ?_
  obtain ⟨a, ha, hxa⟩ := h P hP V hVN fun r ↦ by simpa using hV (Quotient.mk P r)
  exact ⟨Quotient.mk P a, mem_map_of_mem _ ha, by simpa using hxa⟩

section RingHom

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {I J : Ideal R} {x : R}

/-- **Noetherian valuative criterion.** An element `x` of a Noetherian ring `R` is integral over an
ideal `I` if and only if `φ x ∈ I V` for every ring homomorphism `φ` from `R` to a Noetherian
valuation domain `V`, that is, to a field or a discrete valuation ring (Huneke–Swanson,
Theorem 6.8.3). -/
theorem mem_integralClosure_iff_forall_isNoetherianRing_valuationRing :
    x ∈ I.integralClosure ↔
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [IsNoetherianRing V]
        (φ : R →+* V), φ x ∈ I.map φ := by
  refine ⟨fun hx V _ _ _ _ ↦ mem_integralClosure_iff_forall_valuationRing.mp hx V, fun h ↦
    mem_integralClosure_iff_forall_minimalPrimes_isNoetherianRing_valuationSubring.mpr
      fun P _ _ V _ hV ↦ ?_⟩
  exact (V.codRestrict_mem_map_iff_exists_valuation_le hV).mp (h V _)

/-- **Noetherian valuative criterion for ideals.** An ideal `J` of a Noetherian ring `R` is
contained in the integral closure of `I` if and only if `J V ⊆ I V` for every ring homomorphism from
`R` to a Noetherian valuation domain `V`, that is, to a field or a discrete valuation ring. -/
theorem le_integralClosure_iff_forall_isNoetherianRing_valuationRing :
    J ≤ I.integralClosure ↔
      ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [IsNoetherianRing V]
        (φ : R →+* V), J.map φ ≤ I.map φ := by
  refine ⟨fun h V _ _ _ _ φ ↦ map_le_iff_le_comap.mpr fun x hx ↦
    mem_integralClosure_iff_forall_isNoetherianRing_valuationRing.mp (h hx) V φ,
    fun h x hx ↦ mem_integralClosure_iff_forall_isNoetherianRing_valuationRing.mpr
      fun V _ _ _ _ φ ↦ h V φ (mem_map_of_mem φ hx)⟩

end RingHom

end Ideal
