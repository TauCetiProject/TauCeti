/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.OpenMapping
public import TauCeti.RingTheory.Huber.Pair.StronglyZariskiClosed
public import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# Quotient mappings of Huber pairs

A quotient mapping of Huber pairs is an open surjection on the underlying topological rings,
with target plus ring the integral closure of the image of the source plus ring. These are the
quotient maps used in presentations of affinoid algebras topologically of finite type.

`Pair.Hom.IsQuotientMapping` records both conditions. Canonical quotient-pair maps are quotient
mappings, quotient mappings compose, and a morphism with a right inverse morphism of Huber pairs is
a quotient mapping. The first isomorphism theorem identifies the target
with the quotient pair by the kernel: `IsQuotientMapping.quotientKerInverse` is inverse to the
canonical factorisation, as a continuous morphism preserving the plus rings in both directions.
Hence a quotient mapping has the universal property of the quotient by its kernel: the morphisms
that kill the kernel factor uniquely through it
(`IsQuotientMapping.existsUnique_comp_eq_of_ker_le`).
No completeness or separation hypothesis is needed for these statements. If `A` is a complete Tate
ring and `B` is a `T₀` Baire space, the open mapping theorem shows that a strongly Zariski closed
morphism is a quotient mapping: `IsStronglyZariskiClosed.isQuotientMapping`. The inverse uses
Mathlib's `RingHom.quotientKerEquivOfSurjective` and the topological refinement
`RingHom.isHomeomorph_kerLift`; the new content is preservation of the quotient plus ring.

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Definitions 7.22 and 8.42.
-/

public section

open Topology

namespace TauCeti.Huber.Pair.Hom

variable {A B C : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsHuberRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  {S : Pair A} {T : Pair B} {U : Pair C}

/-- A quotient mapping of Huber pairs is an open quotient map of underlying rings whose target
plus ring is the integral closure of the image of the source plus ring. -/
structure IsQuotientMapping (f : Hom S T) : Prop where
  /-- The underlying ring map is continuous, open and surjective. -/
  isOpenQuotientMap : IsOpenQuotientMap f.toRingHom
  /-- The plus ring has the quotient-pair integral closure. -/
  plus_eq : T.plus = (integralClosure (S.plus.map f.toRingHom) B).toSubring

/-- A quotient mapping of Huber pairs is strongly Zariski closed. -/
theorem IsQuotientMapping.isStronglyZariskiClosed {f : Hom S T} (hf : IsQuotientMapping f) :
    IsStronglyZariskiClosed f :=
  ⟨hf.isOpenQuotientMap.surjective, hf.plus_eq⟩

/-- A quotient mapping is the same as a strongly Zariski closed morphism with open ring map. -/
theorem isQuotientMapping_iff (f : Hom S T) :
    IsQuotientMapping f ↔ IsStronglyZariskiClosed f ∧ IsOpenMap f.toRingHom :=
  ⟨fun hf ↦ ⟨hf.isStronglyZariskiClosed, hf.isOpenQuotientMap.isOpenMap⟩, fun ⟨h, hopen⟩ ↦
    ⟨⟨h.surjective, f.continuous_toRingHom, hopen⟩, h.plus_eq⟩⟩

/-- Membership in the target plus ring is integrality over the image of the source plus ring. -/
theorem IsQuotientMapping.mem_plus_iff {f : Hom S T} (hf : IsQuotientMapping f) {b : B} :
    b ∈ T.plus ↔ IsIntegral (S.plus.map f.toRingHom) b :=
  hf.isStronglyZariskiClosed.mem_plus_iff

/-- A pair morphism that is an open quotient map is a quotient mapping if every target plus
ring element is integral over the image plus ring. The other inclusion is automatic. -/
theorem isQuotientMapping_iff_isOpenQuotientMap_and_isIntegral (f : Hom S T) :
    IsQuotientMapping f ↔ IsOpenQuotientMap f.toRingHom ∧
      ∀ b ∈ T.plus, IsIntegral (S.plus.map f.toRingHom) b := by
  constructor
  · intro hf
    exact ⟨hf.isOpenQuotientMap, fun _ hb ↦ hf.mem_plus_iff.mp hb⟩
  · rintro ⟨hopen, hint⟩
    exact ⟨hopen, ((isStronglyZariskiClosed_iff_surjective_and_isIntegral f).mpr
      ⟨hopen.surjective, hint⟩).plus_eq⟩

/-- The identity of a Huber pair is a quotient mapping. -/
@[simp]
theorem isQuotientMapping_id (S : Pair A) : IsQuotientMapping (id S) := by
  apply (isQuotientMapping_iff_isOpenQuotientMap_and_isIntegral _).mpr
  refine ⟨?_, fun a ha ↦ ?_⟩
  · simpa only [toRingHom_id, RingHom.coe_id] using (IsOpenQuotientMap.id (X := A))
  · rw [toRingHom_id, Subring.map_id]
    exact isIntegral_algebraMap (R := S.plus) (x := ⟨a, ha⟩)

/-- The canonical map to a quotient Huber pair is a quotient mapping, even when the ideal
is not closed. -/
@[simp]
theorem isQuotientMapping_quotientHom (S : Pair A) (J : Ideal A) :
    IsQuotientMapping (Pair.quotientHom S J) := by
  refine ⟨?_, ?_⟩
  · rw [toRingHom_quotientHom]
    exact QuotientRing.isOpenQuotientMap_mk J
  · rw [toRingHom_quotientHom, Pair.quotient_plus]

/-- Quotient mappings of Huber pairs compose. In particular, successive quotient presentations
have the same integral closure condition as their composite presentation. -/
theorem IsQuotientMapping.comp {f : Hom S T} {g : Hom T U}
    (hg : IsQuotientMapping g) (hf : IsQuotientMapping f) : IsQuotientMapping (g.comp f) := by
  refine ⟨?_, (hg.isStronglyZariskiClosed.comp hf.isStronglyZariskiClosed).plus_eq⟩
  simpa only [toRingHom_comp, RingHom.coe_comp] using
    hg.isOpenQuotientMap.comp hf.isOpenQuotientMap

/-- The identity of a Huber pair is strongly Zariski closed. -/
@[simp]
theorem isStronglyZariskiClosed_id (S : Pair A) : IsStronglyZariskiClosed (id S) :=
  (isQuotientMapping_id S).isStronglyZariskiClosed

/-- The canonical map to a quotient Huber pair is strongly Zariski closed, for every ideal. -/
@[simp]
theorem isStronglyZariskiClosed_quotientHom (S : Pair A) (J : Ideal A) :
    IsStronglyZariskiClosed (Pair.quotientHom S J) :=
  (isQuotientMapping_quotientHom S J).isStronglyZariskiClosed

/-- For a quotient mapping, the inverse of the first-isomorphism-theorem ring equivalence
is a continuous morphism of Huber pairs. The source of the inverse is the target pair, and its
target is the canonical quotient pair by the kernel. -/
noncomputable def IsQuotientMapping.quotientKerInverse {f : Hom S T}
    (hf : IsQuotientMapping f) : Hom T (S.quotient (RingHom.ker f.toRingHom)) where
  toRingHom := (RingHom.quotientKerEquivOfSurjective hf.isOpenQuotientMap.surjective).symm
  continuous_toRingHom := by
    let e := RingHom.quotientKerEquivOfSurjective hf.isOpenQuotientMap.surjective
    have he : (e : A ⧸ RingHom.ker f.toRingHom → B) = RingHom.kerLift f.toRingHom := by
      funext x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      simp only [e, RingHom.quotientKerEquivOfSurjective_apply_mk, RingHom.kerLift_mk]
    have hhome : IsHomeomorph e := he ▸
      f.toRingHom.isHomeomorph_kerLift hf.isOpenQuotientMap.isQuotientMap
    exact e.toEquiv.toHomeomorphOfContinuousOpen hhome.continuous hhome.isOpenMap
      |>.symm.continuous
  map_mem_plus := by
    intro b hb
    let e := RingHom.quotientKerEquivOfSurjective hf.isOpenQuotientMap.surjective
    let R := S.plus.map f.toRingHom
    let Q := S.plus.map (Ideal.Quotient.mk (RingHom.ker f.toRingHom))
    let φ : R →+* Q := e.symm.toRingHom.restrict R Q fun b hb ↦ by
      obtain ⟨a, ha, rfl⟩ := Subring.mem_map.mp hb
      simp only [e, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        RingHom.quotientKerEquivOfSurjective_symm_apply]
      exact Subring.mem_map.mpr ⟨a, ha, rfl⟩
    rw [Pair.quotient_plus, Subalgebra.mem_toSubring, mem_integralClosure_iff]
    exact (hf.mem_plus_iff.mp hb).map_of_comp_eq φ e.symm.toRingHom (by ext; rfl)

/-- The underlying ring homomorphism of the inverse is the inverse first-isomorphism-theorem
ring equivalence. -/
@[simp]
theorem IsQuotientMapping.toRingHom_quotientKerInverse {f : Hom S T}
    (hf : IsQuotientMapping f) :
    hf.quotientKerInverse.toRingHom =
      (RingHom.quotientKerEquivOfSurjective hf.isOpenQuotientMap.surjective).symm.toRingHom :=
  (rfl)

/-- The factorisation through the kernel quotient followed by its inverse is the identity. -/
@[simp]
theorem IsQuotientMapping.quotientKerInverse_comp_quotientLift {f : Hom S T}
    (hf : IsQuotientMapping f) :
    hf.quotientKerInverse.comp (f.quotientLift (RingHom.ker f.toRingHom) le_rfl) =
      id (S.quotient (RingHom.ker f.toRingHom)) := by
  apply Hom.ext
  apply Ideal.Quotient.ringHom_ext
  ext a
  simp

/-- The inverse followed by the factorisation through the kernel quotient is the identity. -/
@[simp]
theorem IsQuotientMapping.quotientLift_comp_quotientKerInverse {f : Hom S T}
    (hf : IsQuotientMapping f) :
    (f.quotientLift (RingHom.ker f.toRingHom) le_rfl).comp hf.quotientKerInverse = id T := by
  apply Hom.ext
  ext b
  obtain ⟨a, rfl⟩ := hf.isOpenQuotientMap.surjective b
  simp

/-- A quotient mapping followed by the inverse of the first isomorphism theorem is the canonical map
to the quotient by the kernel. -/
@[simp]
theorem IsQuotientMapping.quotientKerInverse_comp {f : Hom S T} (hf : IsQuotientMapping f) :
    hf.quotientKerInverse.comp f = S.quotientHom (RingHom.ker f.toRingHom) := by
  calc hf.quotientKerInverse.comp f
      = hf.quotientKerInverse.comp ((f.quotientLift (RingHom.ker f.toRingHom) le_rfl).comp
          (S.quotientHom (RingHom.ker f.toRingHom))) := by rw [quotientLift_comp_quotientHom]
    _ = S.quotientHom (RingHom.ker f.toRingHom) := by
      rw [← comp_assoc, hf.quotientKerInverse_comp_quotientLift, id_comp]

/-- Two morphisms out of the target of a quotient mapping are equal if they agree after composing
with it. -/
theorem IsQuotientMapping.hom_ext {f : Hom S T} (hf : IsQuotientMapping f) {g₁ g₂ : Hom T U}
    (h : g₁.comp f = g₂.comp f) : g₁ = g₂ := by
  refine Hom.ext (RingHom.cancel_right hf.isOpenQuotientMap.surjective |>.mp ?_)
  simpa only [toRingHom_comp] using congrArg Hom.toRingHom h

/-- **Universal property of a quotient mapping**: a morphism of Huber pairs that kills the kernel of
a quotient mapping factors uniquely through it. -/
theorem IsQuotientMapping.existsUnique_comp_eq_of_ker_le {f : Hom S T} (hf : IsQuotientMapping f)
    (g : Hom S U) (hg : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom) :
    ∃! k : Hom T U, k.comp f = g := by
  have h : ((g.quotientLift _ hg).comp hf.quotientKerInverse).comp f = g := by
    rw [comp_assoc, hf.quotientKerInverse_comp, quotientLift_comp_quotientHom]
  exact ⟨_, h, fun _ hk ↦ hf.hom_ext (hk.trans h.symm)⟩

/-- Pointwise, the factorisation through the kernel quotient followed by its inverse is the
identity. -/
theorem IsQuotientMapping.quotientKerInverse_toRingHom_quotientLift {f : Hom S T}
    (hf : IsQuotientMapping f) (x : A ⧸ RingHom.ker f.toRingHom) :
    hf.quotientKerInverse.toRingHom
      ((f.quotientLift (RingHom.ker f.toRingHom) le_rfl).toRingHom x) = x := by
  simpa only [toRingHom_comp, RingHom.comp_apply, toRingHom_id, RingHom.id_apply] using
    DFunLike.congr_fun (congrArg Hom.toRingHom hf.quotientKerInverse_comp_quotientLift) x

/-- Pointwise, the inverse followed by the factorisation through the kernel quotient is the
identity. -/
theorem IsQuotientMapping.quotientLift_toRingHom_quotientKerInverse {f : Hom S T}
    (hf : IsQuotientMapping f) (b : B) :
    (f.quotientLift (RingHom.ker f.toRingHom) le_rfl).toRingHom
      (hf.quotientKerInverse.toRingHom b) = b := by
  simpa only [toRingHom_comp, RingHom.comp_apply, toRingHom_id, RingHom.id_apply] using
    DFunLike.congr_fun (congrArg Hom.toRingHom hf.quotientLift_comp_quotientKerInverse) b

/-- A morphism of Huber pairs that admits a right inverse as a morphism of Huber pairs is a
quotient mapping. -/
theorem isQuotientMapping_of_comp_eq_id {f : Hom S T} {g : Hom T S} (hfg : f.comp g = id T) :
    IsQuotientMapping f := by
  have hfg' (b : B) : f.toRingHom (g.toRingHom b) = b := by
    simpa only [toRingHom_comp, RingHom.comp_apply, toRingHom_id, RingHom.id_apply] using
      congrArg (fun k : Hom T T ↦ k.toRingHom b) hfg
  refine (isQuotientMapping_iff_isOpenQuotientMap_and_isIntegral f).mpr ⟨?_, fun b hb ↦ ?_⟩
  · -- the right inverse is a continuous section, so `f` is a quotient map of additive groups
    exact AddMonoidHom.isOpenQuotientMap_of_isQuotientMap
      (Topology.IsQuotientMap.of_inverse g.continuous_toRingHom f.continuous_toRingHom hfg')
  · have hmem : b ∈ S.plus.map f.toRingHom := ⟨g.toRingHom b, g.map_mem_plus b hb, hfg' b⟩
    exact isIntegral_algebraMap (R := S.plus.map f.toRingHom) (x := ⟨b, hmem⟩)

end TauCeti.Huber.Pair.Hom

namespace TauCeti.Huber.Pair.Hom

section Tate

variable {A B : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B] [T0Space B]
  [BaireSpace B] {S : Pair A} {T : Pair B}

/-- A strongly Zariski closed morphism from a complete Tate pair to a pair on a `T₀` Baire
ring is a quotient mapping: its ring map is open. -/
theorem IsStronglyZariskiClosed.isQuotientMapping {f : Hom S T}
    (hf : IsStronglyZariskiClosed f) : IsQuotientMapping f := by
  algebraize [f.toRingHom]
  exact (isQuotientMapping_iff f).mpr ⟨hf, (Algebra.linearMap A B).isOpenMap_of_isTateRing
    hf.surjective f.continuous_toRingHom.continuousAt⟩

/-- On a complete Tate pair with a `T₀` Baire target, the strongly Zariski closed
morphisms are the quotient mappings. -/
theorem isStronglyZariskiClosed_iff_isQuotientMapping (f : Hom S T) :
    IsStronglyZariskiClosed f ↔ IsQuotientMapping f :=
  ⟨fun hf ↦ hf.isQuotientMapping, fun hf ↦ hf.isStronglyZariskiClosed⟩

end Tate

end TauCeti.Huber.Pair.Hom
