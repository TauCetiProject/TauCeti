/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Subrepresentation.Comap

/-!
# Images of subrepresentations

The image of a subrepresentation under an intertwining map `f` is a subrepresentation
(`Subrepresentation.map`), as for submodules, and taking images is left adjoint to taking inverse
images (`Subrepresentation.gc_map_comap`).

An intertwining map restricts to a map from the inverse image of a subrepresentation, and to a map
onto the image of one: `Representation.IntertwiningMap.subrepresentationComap` and
`Representation.IntertwiningMap.subrepresentationMap`, the counterparts of
`LinearMap.submoduleComap` and `LinearMap.submoduleMap`. For an exact pair `f, g` and a
subrepresentation `S` of the middle term, the restrictions `S.comap f → S → S.map g` are again an
exact pair. If moreover `f` is injective, then so is its restriction, and `S → S.map g` is always
surjective: a subrepresentation of the middle term of a short exact sequence of representations
gives a short exact sequence of subrepresentations.

## Main definitions

* `Subrepresentation.map f S`: the image of the subrepresentation `S` under `f`.
* `Representation.IntertwiningMap.subrepresentationComap f S`: the restriction `S.comap f → S`.
* `Representation.IntertwiningMap.subrepresentationMap f S`: the restriction `S → S.map f`.

## Main results

* `Subrepresentation.map_le_iff_le_comap` and `Subrepresentation.gc_map_comap`: images are left
  adjoint to inverse images.
* `Representation.IntertwiningMap.subrepresentationComap_injective`,
  `Representation.IntertwiningMap.exact_subrepresentationComap_subrepresentationMap` and
  `Representation.IntertwiningMap.subrepresentationMap_surjective`: the restrictions of a short
  exact sequence to a subrepresentation of its middle term form a short exact sequence.
-/

public section

open Representation

variable {A G U V W : Type*} [Semiring A] [Monoid G] [AddCommMonoid U] [Module A U]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  {τ : Representation A G U} {ρ : Representation A G V} {σ : Representation A G W}

namespace Subrepresentation

/-- The image of a subrepresentation under an intertwining map. -/
def map (f : ρ.IntertwiningMap σ) (S : Subrepresentation ρ) : Subrepresentation σ where
  toSubmodule := S.toSubmodule.map f.toLinearMap
  apply_mem_toSubmodule g := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨ρ g v, S.apply_mem_toSubmodule g hv, f.isIntertwining _ _ g v⟩

@[simp]
theorem toSubmodule_map (f : ρ.IntertwiningMap σ) (S : Subrepresentation ρ) :
    (S.map f).toSubmodule = S.toSubmodule.map f.toLinearMap :=
  (rfl)

@[simp]
theorem mem_map {f : ρ.IntertwiningMap σ} {S : Subrepresentation ρ} {w : W} :
    w ∈ S.map f ↔ ∃ v ∈ S, f v = w :=
  Submodule.mem_map

@[simp]
theorem map_id (S : Subrepresentation ρ) : S.map (.id ρ) = S :=
  SetLike.ext fun _ ↦ by simp

theorem map_comp (g : ρ.IntertwiningMap σ) (f : τ.IntertwiningMap ρ) (S : Subrepresentation τ) :
    S.map (g.comp f) = (S.map f).map g :=
  SetLike.ext fun _ ↦ by simp

@[simp]
theorem map_bot (f : ρ.IntertwiningMap σ) : (⊥ : Subrepresentation ρ).map f = ⊥ :=
  SetLike.ext fun _ ↦ by simp [eq_comm]

/-- The image of the whole representation is the range. -/
@[simp]
theorem map_top (f : ρ.IntertwiningMap σ) : (⊤ : Subrepresentation ρ).map f = f.range :=
  SetLike.ext fun _ ↦ by simp

/-- The image of `S` is contained in `T` exactly when `S` is contained in the inverse image of
`T`. -/
theorem map_le_iff_le_comap {f : ρ.IntertwiningMap σ} {S : Subrepresentation ρ}
    {T : Subrepresentation σ} : S.map f ≤ T ↔ S ≤ T.comap f := by
  simp [IsMemLE.le_iff_mem_imp_mem]

/-- Images and inverse images of subrepresentations form a Galois connection. -/
theorem gc_map_comap (f : ρ.IntertwiningMap σ) : GaloisConnection (map f) (comap f) :=
  fun _ _ ↦ map_le_iff_le_comap

/-- Images preserve inclusions. -/
theorem map_mono (f : ρ.IntertwiningMap σ) : Monotone (map f) :=
  (gc_map_comap f).monotone_l

end Subrepresentation

namespace Representation.IntertwiningMap

/-- **Restriction of an intertwining map to an inverse image.** The restriction of `f` to
`S.comap f`, corestricted to `S`: the counterpart of `LinearMap.submoduleComap`.

Ported from PaperLib's `fdRepShortExact_latticeMaps` in
`PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Map.lean` in
google-deepmind/formal-papers (commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`), Apache 2.0. -/
def subrepresentationComap (f : ρ.IntertwiningMap σ) (S : Subrepresentation σ) :
    (S.comap f).toRepresentation.IntertwiningMap S.toRepresentation :=
  (f.comp (S.comap f).subtype).codRestrict S fun v ↦ by
    simpa using Subrepresentation.mem_comap.mp (Subrepresentation.mem_toSubmodule.mp v.property)

/-- **Restriction of an intertwining map onto an image.** The restriction of `f` to `S`,
corestricted to `S.map f`: the counterpart of `LinearMap.submoduleMap`.

Ported from PaperLib's `fdRepShortExact_latticeMaps` in
`PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Map.lean` in
google-deepmind/formal-papers (commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`), Apache 2.0. -/
def subrepresentationMap (f : ρ.IntertwiningMap σ) (S : Subrepresentation ρ) :
    S.toRepresentation.IntertwiningMap (S.map f).toRepresentation :=
  (f.comp S.subtype).codRestrict (S.map f) fun v ↦
    Subrepresentation.mem_map.mpr ⟨v, v.property, by simp⟩

/-- `f.subrepresentationComap S` sends a vector of the inverse image to its image under `f`. -/
@[simp]
theorem subrepresentationComap_apply_coe (f : ρ.IntertwiningMap σ) (S : Subrepresentation σ)
    (v : (S.comap f).toSubmodule) : (f.subrepresentationComap S v : W) = f v := by
  simp [subrepresentationComap]

/-- `f.subrepresentationMap S` sends a vector of `S` to its image under `f`. -/
@[simp]
theorem subrepresentationMap_apply_coe (f : ρ.IntertwiningMap σ) (S : Subrepresentation ρ)
    (v : S.toSubmodule) : (f.subrepresentationMap S v : W) = f v := by
  simp [subrepresentationMap]

/-- The restriction of an injective intertwining map to an inverse image is injective. -/
theorem subrepresentationComap_injective {f : ρ.IntertwiningMap σ} (hf : Function.Injective f)
    (S : Subrepresentation σ) : Function.Injective (f.subrepresentationComap S) := fun v w hvw ↦
  Subtype.ext <| hf <| by simpa using congrArg Subtype.val hvw

/-- An intertwining map sends a subrepresentation onto its image. -/
theorem subrepresentationMap_surjective (f : ρ.IntertwiningMap σ) (S : Subrepresentation ρ) :
    Function.Surjective (f.subrepresentationMap S) := by
  rintro ⟨_, v, hv, rfl⟩
  exact ⟨⟨v, hv⟩, Subtype.ext (by simp)⟩

/-- **A subrepresentation of the middle term of an exact pair gives an exact pair.** If `f, g` is
an exact pair of intertwining maps and `S` is a subrepresentation of the middle term, then the
restrictions `S.comap f → S → S.map g` form an exact pair.

Ported from PaperLib's `fdRepShortExact_latticeMaps` in
`PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Map.lean` in
google-deepmind/formal-papers (commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`), Apache 2.0. -/
theorem exact_subrepresentationComap_subrepresentationMap {f : τ.IntertwiningMap ρ}
    {g : ρ.IntertwiningMap σ} (h : Function.Exact f g) (S : Subrepresentation ρ) :
    Function.Exact (f.subrepresentationComap S) (g.subrepresentationMap S) := by
  intro v
  constructor
  · intro hv
    obtain ⟨u, hu⟩ := (h v).mp (by simpa using congrArg Subtype.val hv)
    exact ⟨⟨u, Subrepresentation.mem_comap.mpr (hu ▸ v.property)⟩,
      Subtype.ext (by simpa using hu)⟩
  · rintro ⟨u, rfl⟩
    exact Subtype.ext (by simpa using h.apply_apply_eq_zero u.val)

end Representation.IntertwiningMap
