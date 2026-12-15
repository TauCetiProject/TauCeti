/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Biserial.Basic
public import TauCeti.RingTheory.Jacobson.Semiprimary

/-!
# Biserial radicals in an ambient module

An embedding identifies a submodule and all its branches with their images. Thus for a
submodule `U` over a semilocal ring, we may test its radical inside the ambient module:
`Submodule.map_subtype_jacobson_eq_jacobson_smul` identifies this radical with `J • U`.
In particular the branches for a projective left ideal can be given as ideals in the ring.
-/

public section

namespace Submodule

section Map

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The branches of a submodule can be taken in the ambient module. -/
@[simp]
theorem isBiserial_map_subtype_iff {P : Submodule R M} (W : Submodule R P) :
    (W.map P.subtype).IsBiserial ↔ W.IsBiserial := by
  let f := P.subtype
  have hf := P.subtype_injective
  let e (U : Submodule R P) := orderIsoMapComapOfBijective (f.submoduleMap U)
    ⟨LinearMap.submoduleMap_injective hf U, f.submoduleMap_surjective U⟩
  have htotal (U : Submodule R P) :
      Std.Total (α := Submodule R (U.map f)) (· ≤ ·) ↔
        Std.Total (α := Submodule R U) (· ≤ ·) :=
    ⟨fun _ ↦ (e U).toRelEmbedding.total, fun _ ↦ (e U).symm.toRelEmbedding.total⟩
  have hatom (U : Submodule R P) : IsAtom (U.map f) ↔ IsAtom U := by
    rw [← Set.isSimpleOrder_Iic_iff_isAtom, ← Set.isSimpleOrder_Iic_iff_isAtom]
    exact ((U.map f).mapIic.symm.trans ((e U).symm.trans U.mapIic)).isSimpleOrder_iff
  have hinj := map_injective_of_injective hf
  have hoverlap (U V : Submodule R P) :
      (U.map f ⊓ V.map f = ⊥ ∨ IsAtom (U.map f ⊓ V.map f)) ↔
        (U ⊓ V = ⊥ ∨ IsAtom (U ⊓ V)) := by
    rw [← map_inf f hf, hatom, ← map_bot f, hinj.eq_iff]
  rw [isBiserial_iff, isBiserial_iff]
  constructor
  · rintro ⟨U, V, hU, hV, hsum, hinter⟩
    have hle : U ⊔ V ≤ LinearMap.range f := hsum.le.trans LinearMap.map_le_range
    obtain ⟨h₁, h₂⟩ := sup_le_iff.mp hle
    obtain ⟨U, rfl⟩ : ∃ L : Submodule R P, L.map f = U := ⟨_, map_comap_eq_of_le h₁⟩
    obtain ⟨V, rfl⟩ : ∃ L : Submodule R P, L.map f = V := ⟨_, map_comap_eq_of_le h₂⟩
    exact ⟨U, V, (htotal _).mp hU, (htotal _).mp hV,
      hinj ((map_sup _ _ _).trans hsum), (hoverlap _ _).mp hinter⟩
  · rintro ⟨U, V, hU, hV, rfl, hinter⟩
    exact ⟨U.map f, V.map f, (htotal _).mpr hU, (htotal _).mpr hV, (map_sup _ _ _).symm,
      (hoverlap _ _).mpr hinter⟩

/-- A submodule has a biserial decomposition precisely when its own top submodule does. -/
@[simp]
theorem isBiserial_top_iff (W : Submodule R M) :
    (⊤ : Submodule R W).IsBiserial ↔ W.IsBiserial := by
  simpa only [map_subtype_top] using (isBiserial_map_subtype_iff (P := W) ⊤).symm

variable {S N : Type*} [Semiring S] [AddCommMonoid N] [Module S N]
  {σ : R →+* S} [RingHomSurjective σ]

/-- A semilinear map over a surjective scalar map preserves and reflects biserial
decompositions if it is injective on the submodule being decomposed. -/
theorem isBiserial_map_iff_of_injOn {f : M →ₛₗ[σ] N} {W : Submodule R M} (hf : Set.InjOn f W) :
    (W.map f).IsBiserial ↔ W.IsBiserial := by
  let e := orderIsoMapComapOfBijective (f.submoduleMap W)
    ⟨LinearMap.submoduleMap_injective_of_injOn hf, f.submoduleMap_surjective W⟩
  simpa only [e.map_top, isBiserial_top_iff] using e.isBiserial_iff ⊤

end Map

/-- Over a ring with semisimple radical quotient, test the biserial radical of `U` by
decomposing `J • U` into branches of the ambient module. -/
theorem hasBiserialRadical_iff {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] (U : Submodule R M) :
    TauCeti.HasBiserialRadical R U ↔ (Ring.jacobson R • U).IsBiserial := by
  rw [TauCeti.hasBiserialRadical_def, ← map_subtype_jacobson_eq_jacobson_smul,
    isBiserial_map_subtype_iff]

end Submodule
