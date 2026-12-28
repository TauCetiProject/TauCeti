/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.FreeAlgebra.CoefficientFrobenius
public import TauCeti.RingTheory.MvPolynomial.PushoutKernel
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Base change of polynomial relations inside a free delta algebra

When a coefficient map is followed by a quotient, there are two kinds of
relations: those coming from the quotient on coefficients, and the images of
the old polynomial relations. This also describes the Frobenius twist followed
by reduction modulo p.
-/

public section

open CategoryTheory

universe u

variable {A B D R S σ : Type u} [CommRing A] [CommRing B] [CommRing D] [CommRing R]
  [CommRing S] [Algebra A R] [Algebra D S] {s : σ → R} {f : A →+* B} {k : R →+* S}

namespace MvPolynomial

/-- Relations over a lift of the coefficient ring of a pushout. -/
theorem ker_aeval_of_isPushout_quotient {q : B →+* D} (hq : Function.Surjective q)
    (hp : IsPushout (CommRingCat.ofHom (algebraMap A R)) (CommRingCat.ofHom (q.comp f))
      (CommRingCat.ofHom k) (CommRingCat.ofHom (algebraMap D S)))
    (hs : Function.Surjective (aeval (R := A) s)) :
    letI := ((algebraMap D S).comp q).toAlgebra
    RingHom.ker (aeval (R := B) (k ∘ s)).toRingHom =
      (RingHom.ker q).map C ⊔ (RingHom.ker (aeval (R := A) s).toRingHom).map (map f) := by
  let := ((algebraMap D S).comp q).toAlgebra
  have he : (aeval (R := B) (k ∘ s)).toRingHom =
      (aeval (R := D) (k ∘ s)).toRingHom.comp (map q) := by
    apply ringHom_ext
    · intro b
      simp
      rfl
    · intro i
      simp
  have hm : map (σ := σ) (q.comp f) = (map q).comp (map f) :=
    RingHom.ext fun x ↦ (map_map f q x).symm
  rw [he, ← RingHom.comap_ker, ker_aeval_of_isPushout hp hs, hm, ← Ideal.map_map,
    Ideal.comap_map_of_surjective _ (map_surjective q hq), ← RingHom.ker_eq_comap_bot,
    ker_map, sup_comm]

end MvPolynomial

namespace TauCeti.FreeDeltaAlgebra

variable (p : ℕ)

/-- Include the ordinary polynomial ring using the generators of order zero. -/
noncomputable def ofPolynomial : MvPolynomial σ A →+* FreeDeltaAlgebra p A σ :=
  (MvPolynomial.aeval (R := A) (fun i : σ ↦ (X i 0 : FreeDeltaAlgebra p A σ))).toRingHom

@[simp]
theorem ofPolynomial_X (i : σ) :
    ofPolynomial p (A := A) (MvPolynomial.X i) = X i 0 := by
  simp [ofPolynomial]

@[simp]
theorem ofPolynomial_C (a : A) :
    ofPolynomial p (σ := σ) (MvPolynomial.C a) =
      algebraMap A (FreeDeltaAlgebra p A σ) a := by
  simp [ofPolynomial]

theorem ofPolynomial_comp_map (f : A →+* B) :
    (ofPolynomial p (σ := σ)).comp (MvPolynomial.map f) =
      (map p f id).comp (ofPolynomial p) := by
  apply MvPolynomial.ringHom_ext <;> intros <;> simp

local notation "K" Λ:max s:max => RingHom.ker (AlgHom.toRingHom (MvPolynomial.aeval (R := Λ) s))

/-- Forming the ideal of polynomial relations in the free delta algebra commutes
with changing coefficients, including the extra relations from a final quotient. -/
theorem map_relations_of_isPushout_quotient {q : B →+* D} (hq : Function.Surjective q)
    (hp : IsPushout (CommRingCat.ofHom (algebraMap A R)) (CommRingCat.ofHom (q.comp f))
      (CommRingCat.ofHom k) (CommRingCat.ofHom (algebraMap D S)))
    (hs : Function.Surjective (MvPolynomial.aeval (R := A) s)) :
    letI := ((algebraMap D S).comp q).toAlgebra
    (K B (k ∘ s)).map (ofPolynomial p) =
      (RingHom.ker q).map (algebraMap B (FreeDeltaAlgebra p B σ)) ⊔
        ((K A s).map (ofPolynomial p)).map (map p f id) := by
  let := ((algebraMap D S).comp q).toAlgebra
  have hc : (ofPolynomial p (σ := σ)).comp MvPolynomial.C =
      algebraMap B (FreeDeltaAlgebra p B σ) :=
    RingHom.ext (ofPolynomial_C p)
  rw [MvPolynomial.ker_aeval_of_isPushout_quotient hq hp hs, Ideal.map_sup,
    Ideal.map_map, hc, Ideal.map_map, ofPolynomial_comp_map, Ideal.map_map]

variable [Fact p.Prime] [DeltaRing p A]

local notation "F" => FreeDeltaAlgebra p A σ
local notation "M" X:max => Ideal.span {(p : X)}
local notation "q" => Ideal.Quotient.mk (M A)

variable [Algebra (A ⧸ Ideal.span {(p : A)}) S]

/-- Presentation of the Frobenius twist over the special fibre. In particular,
when the old relations include p the new ones are exactly the coefficient twist. -/
theorem relations_frobeniusTwist
    (hp : IsPushout (CommRingCat.ofHom (algebraMap A R))
      (CommRingCat.ofHom ((q).comp (DeltaRing.frobenius p A)))
      (CommRingCat.ofHom k) (CommRingCat.ofHom (algebraMap (A ⧸ M A) S)))
    (hs : Function.Surjective (MvPolynomial.aeval (R := A) s)) :
    letI := ((algebraMap (A ⧸ M A) S).comp (q)).toAlgebra
    (K A (k ∘ s)).map (ofPolynomial p) =
      ((M F) ⊔ (K A s).map (ofPolynomial p)).map (coefficientFrobenius p A σ) := by
  let := ((algebraMap (A ⧸ M A) S).comp (q)).toAlgebra
  have hf : map p (DeltaRing.frobenius p A) (@id σ) = coefficientFrobenius p A σ := by
    apply ringHom_ext <;> intros <;> simp
  rw [map_relations_of_isPushout_quotient p Ideal.Quotient.mk_surjective hp hs,
    Ideal.mk_ker, Ideal.map_sup, hf]
  simp only [Ideal.map_span, Set.image_singleton, map_natCast]

end TauCeti.FreeDeltaAlgebra
