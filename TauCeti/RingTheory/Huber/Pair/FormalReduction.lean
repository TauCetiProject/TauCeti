/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.Pair

/-!
# Reduction of a formal affine Huber pair

For the formal complement in DiamondsAndVStacks D6.6, take the quotient pair itself
as the model on `A ⧸ I`. The ring equivalence is the identity and the map is
`Pair.quotientHom`. The full plus ring descends along this surjection.
-/

@[expose] public section

namespace TauCeti.Huber.Pair

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C]
  [IsHuberRing A] [IsHuberRing B] [IsHuberRing C]
  {S : Pair A} {T : Pair B} {U : Pair C} {I : Ideal A} {J : Ideal B} {K : Ideal C}

/-- For a formal affine pair with full plus ring, the quotient by an ideal of
definition is the discrete pair on the first reduction. -/
theorem quotient_eq_discrete (hS : S.plus = ⊤) (hI : IsAdic I) :
    letI := hI.discreteTopology_quotient
    S.quotient I = discrete (A ⧸ I) := by
  let _ := hI.discreteTopology_quotient
  apply Pair.ext
  rw [discrete_plus, eq_top_iff]
  intro x _
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← Hom.toRingHom_quotientHom]
  exact (S.quotientHom I).map_mem_plus a (by rw [hS]; exact Subring.mem_top _)

/-- The map of quotient pairs induced by a morphism carrying `I` into `J`. -/
noncomputable def Hom.mapQuotient (f : Hom S T) (h : I ≤ J.comap f.toRingHom) :
    Hom (S.quotient I) (T.quotient J) :=
  ((T.quotientHom J).comp f).quotientLift I fun a ha => by
    rw [RingHom.mem_ker, Hom.toRingHom_comp, RingHom.comp_apply, Hom.toRingHom_quotientHom]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h ha)

/-- The induced map commutes with the quotient maps. -/
@[simp]
theorem Hom.mapQuotient_comp (f : Hom S T) (h : I ≤ J.comap f.toRingHom) :
    (f.mapQuotient h).comp (S.quotientHom I) = (T.quotientHom J).comp f :=
  Hom.quotientLift_comp_quotientHom I ((T.quotientHom J).comp f) _

/-- The induced map acts on representatives by the original ring homomorphism. -/
@[simp]
theorem Hom.mapQuotient_mk (f : Hom S T) (h : I ≤ J.comap f.toRingHom) (a : A) :
    (f.mapQuotient h).toRingHom (Ideal.Quotient.mk I a) = Ideal.Quotient.mk J (f.toRingHom a) := by
  have e := congrArg (fun g => g.toRingHom a) (f.mapQuotient_comp h)
  simpa only [Hom.toRingHom_comp, RingHom.comp_apply, Hom.toRingHom_quotientHom] using e

/-- The identity induces the identity on the quotient pair. -/
@[simp]
theorem Hom.mapQuotient_id (h : I ≤ I.comap (Hom.id S).toRingHom) :
    (Hom.id S).mapQuotient h = Hom.id (S.quotient I) := by
  apply Hom.ext
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [Hom.mapQuotient_mk, Hom.toRingHom_id, RingHom.id_apply]

/-- Passing to quotient pairs preserves composition. -/
theorem Hom.mapQuotient_comp_mapQuotient (f : Hom S T) (g : Hom T U)
    (hf : I ≤ J.comap f.toRingHom) (hg : J ≤ K.comap g.toRingHom) :
    (g.mapQuotient hg).comp (f.mapQuotient hf) =
      (g.comp f).mapQuotient (J := K) (fun _ ha => by
        rw [Ideal.mem_comap, Hom.toRingHom_comp, RingHom.comp_apply]
        exact hg (hf ha)) := by
  apply Hom.ext
  apply RingHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [Hom.toRingHom_comp, RingHom.comp_apply, Hom.mapQuotient_mk]

end TauCeti.Huber.Pair
