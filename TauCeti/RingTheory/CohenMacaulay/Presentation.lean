/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CohenMacaulay.Quotient
public import TauCeti.RingTheory.CohenMacaulay.Localization
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.KrullDimension.Presentation
import TauCeti.RingTheory.CohenMacaulay.Flat
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# Cohen–Macaulay local rings of complete intersections

A global complete intersection over a field has Cohen–Macaulay local rings. At a closed point,
localize its polynomial presentation: the ambient regular local ring has dimension the number
of variables, and the quotient has dimension the number of variables minus the number of
relations. The equations therefore form a regular sequence. Localization gives the assertion
at arbitrary primes. The step from the heights to the Cohen–Macaulay property holds for each
presentation with a Cohen–Macaulay polynomial ring
(`Algebra.Presentation.isCohenMacaulay_localization_of_height_add_natCard_eq`). Over a
Cohen–Macaulay ring it applies to the maximal ideals if the fibres have the expected dimension
(`Algebra.Presentation.isCohenMacaulay_localization_of_ringKrullDim_fiber_le`).

## References

* The Stacks Project, Section 10.135, *Local complete intersections* (Tag 00S8).
* The Stacks Project, Proposition 10.103.4 (Tag 00N6).
-/

public section

open IsLocalRing

namespace Algebra.Presentation

/-- Let `A` have a presentation `P` with `c` relations over a ring `R` such that the polynomial ring
of `P` is Cohen–Macaulay. Let `q` be a prime of `A`, and `Q` its contraction to the polynomial ring.
If `ht q + c = ht Q`, then the local ring `A_q` is Cohen–Macaulay. -/
theorem isCohenMacaulay_localization_of_height_add_natCard_eq {R A ι σ : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Finite σ] (P : Presentation R A ι σ)
    [TauCeti.Ring.IsCohenMacaulay P.Ring] (q : Ideal A) [q.IsPrime]
    (h : q.height + Nat.card σ = (q.under P.Ring).height) :
    Module.IsCohenMacaulay (Localization.AtPrime q) (Localization.AtPrime q) := by
  classical
  let : Fintype σ := Fintype.ofFinite σ
  let Q := q.under P.Ring
  let S := Localization.AtPrime Q
  let B := Localization.AtPrime q
  have hT : Q.primeCompl.map (algebraMap P.Ring A) = q.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective _ P.algebraMap_surjective q
  have : IsLocalization (Q.primeCompl.map (algebraMap P.Ring A)) B := by
    rw [hT]
    infer_instance
  let ψ : S →+* B := IsLocalization.map B (algebraMap P.Ring A)
    Q.primeCompl.le_comap_map
  let : Algebra S B := ψ.toAlgebra
  have hsurj : Function.Surjective (algebraMap S B) := by
    rw [RingHom.algebraMap_toAlgebra ψ]
    exact IsLocalization.map_surjective_of_surjective _ _ _ P.algebraMap_surjective
  let rs : List S := Finset.univ.toList.map (algebraMap P.Ring S ∘ P.relation)
  have hrel : RingHom.ker (algebraMap P.Ring A) = Ideal.span (Set.range P.relation) :=
    P.span_range_relation_eq_ker.symm
  have hker : RingHom.ker (algebraMap S B) = Ideal.ofList rs := by
    rw [RingHom.algebraMap_toAlgebra ψ, IsLocalization.ker_map (S := S) B (algebraMap P.Ring A) rfl,
      hrel, Ideal.map_span]
    congr 1
    ext x
    simp [rs]
  apply Module.IsCohenMacaulay.of_surjective_of_ringKrullDim_add_length_eq
    (TauCeti.Ring.IsCohenMacaulay.isCohenMacaulay_localization Q) hsurj rs hker
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q B,
    IsLocalization.AtPrime.ringKrullDim_eq_height Q S, ← h]
  simp [rs, Nat.card_eq_fintype_card]

/-- Let `A` be presented over a Cohen–Macaulay ring `R` by `n + c` generators and `c` relations. Let
`q` be a maximal ideal of `A` such that the fibre of `A` over `q ∩ R` has dimension at most `n`.
Then the local ring `A_q` is Cohen–Macaulay. -/
theorem isCohenMacaulay_localization_of_ringKrullDim_fiber_le {n : ℕ} {R A ι σ : Type*} [CommRing R]
    [CommRing A] [Algebra R A] [Finite ι] [Finite σ] (P : Presentation R A ι σ)
    [TauCeti.Ring.IsCohenMacaulay R] (hP : Nat.card ι = n + Nat.card σ) (q : Ideal A) [q.IsMaximal]
    (hfib : ringKrullDim ((q.under R).Fiber A) ≤ n) :
    Module.IsCohenMacaulay (Localization.AtPrime q) (Localization.AtPrime q) := by
  have hR := (TauCeti.Ring.isCohenMacaulay_iff_forall_localization (R := R)).mp inferInstance
  have : TauCeti.Ring.IsCohenMacaulay P.Ring :=
    TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr
      (MvPolynomial.isCohenMacaulay_localization_atPrime hR)
  refine P.isCohenMacaulay_localization_of_height_add_natCard_eq q ?_
  rw [P.height_eq_height_under_add_of_isMaximal hP q hfib, P.height_under_ring_of_isMaximal q, hP,
    Nat.cast_add, add_assoc]

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
variable {ι σ : Type*} [Finite ι] [Finite σ] (P : Presentation k A ι σ)

/-- The local ring at a closed point of a global complete intersection over a field is
Cohen–Macaulay. The dimension condition is an upper bound: the opposite inequality follows
from Krull's height theorem. -/
theorem isCohenMacaulay_localization_atMaximal (hcard : Nat.card σ ≤ Nat.card ι)
    (hdim : ringKrullDim A ≤ P.dimension) (m : Ideal A) [m.IsMaximal] :
    Module.IsCohenMacaulay (Localization.AtPrime m) (Localization.AtPrime m) := by
  have : (m.under P.Ring).IsMaximal :=
    Ideal.comap_isMaximal_of_surjective _ P.algebraMap_surjective
  have : IsRegularRing P.Ring := inferInstanceAs (IsRegularRing (MvPolynomial ι k))
  have hm : m.height = P.dimension := le_antisymm
    (WithBot.coe_le_coe.mp (Ideal.height_le_ringKrullDim_of_isPrime.trans hdim))
    (P.dimension_le_height_of_isMaximal m)
  refine P.isCohenMacaulay_localization_of_height_add_natCard_eq m ?_
  rw [hm, MvPolynomial.height_eq_natCard_of_isMaximal (m.under P.Ring), dimension]
  exact_mod_cast Nat.sub_add_cancel hcard

/-- Every local ring of a global complete intersection over a field is Cohen–Macaulay. -/
theorem isCohenMacaulay_localization (hcard : Nat.card σ ≤ Nat.card ι)
    (hdim : ringKrullDim A ≤ P.dimension) (p : Ideal A) [p.IsPrime] :
    Module.IsCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p) := by
  have := P.finitePresentation_of_isFinite
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p (Ideal.IsPrime.ne_top inferInstance)
  have : m.IsMaximal := hm
  let B := Localization.AtPrime m
  let q := p.map (algebraMap A B)
  have : q.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime m hpm
  have hq : q.comap (algebraMap A B) = p :=
    Ideal.under_map_of_isLocalizationAtPrime m hpm
  have hB := P.isCohenMacaulay_localization_atMaximal hcard hdim m
  have : IsLocalization.AtPrime (Localization.AtPrime q) p := by
    have hloc : IsLocalization.AtPrime (Localization.AtPrime q)
        (q.comap (algebraMap A B)) := inferInstance
    simpa only [hq] using hloc
  exact (IsLocalization.AtPrime.isCohenMacaulay_self_iff p (Localization.AtPrime q)).1
    (hB.localization_atPrime q)

end Algebra.Presentation
