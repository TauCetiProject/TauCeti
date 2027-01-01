/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Isotypic
import TauCeti.RepresentationTheory.Intertwining.Subgroup
import TauCeti.RepresentationTheory.Irreducible.CharacterTwist

/-!
# Isotypic components of the restriction to a normal subgroup

Let `N` be a normal subgroup of a group `G`, and let `ρ` and `σ` be representations of `G`. The
isotypic component and the reject of the restriction `σ|_N` in `ρ|_N` are stable under `G`, because
`σ` is a representation of `G` and not only of `N`. This file records them as subrepresentations of
`ρ`. They depend only on `σ|_N`, so they do not change if `σ` is twisted by a character of `G` that
is trivial on `N`. Suppose that the field of coefficients is algebraically closed, `σ` and `ρ` are
irreducible, `G ⧸ N` is commutative, and `N` has finite index modulo a subgroup which acts by
scalars. Then `ρ` is its own isotypic component for `σ|_N` exactly when it is a twist of `σ` by such
a character.

## Main definitions

* `Representation.isotypicComponentSubrepOfNormal ρ σ N`: the isotypic component of `σ|_N` in
  `ρ|_N`, as a subrepresentation of `ρ`.
* `Representation.rejectOfNormal ρ σ N`: the reject of `σ|_N` in `ρ|_N`, as a subrepresentation of
  `ρ`.

## Main results

* `Representation.apply_mem_isotypicComponent_comp_subtype_of_mem`,
  `Representation.apply_mem_reject_comp_subtype_of_mem`: the isotypic component and the reject of
  `σ|_N` in `ρ|_N` are stable under `G`.
* `Representation.isotypicComponentSubrepOfNormal_charTwist`,
  `Representation.rejectOfNormal_charTwist`: they are the same for the twists of `σ` by the
  characters that are trivial on `N`.
* `Representation.rejectOfNormal_eq_top_iff`: the reject is everything exactly when there is no
  nonzero `N`-equivariant map from `ρ` to `σ`.
* `Representation.isotypicComponentSubrepOfNormal_eq_top_iff_exists_equiv_charTwist`: an irreducible
  representation is its own isotypic component for `σ|_N` exactly when it is a twist of `σ` by a
  character that is trivial on `N`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter II, §3.
-/

public section

namespace Representation

section CommSemiring

variable {k G V W : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W]

section Stable

variable {ρ : Representation k G V} {σ : Representation k G W} {N : Subgroup G} [N.Normal]

/-- **Isotypic components of the restriction to a normal subgroup are stable under the group.** Let
`σ` and `ρ` be representations of `G` and `N` a normal subgroup. The isotypic component of `σ|_N` in
`ρ|_N` is stable under `G`. For a representation of `N` that does not extend to `G` this can fail,
since an element of `G` carries its isotypic component to that of a conjugate. -/
theorem apply_mem_isotypicComponent_comp_subtype_of_mem (g : G) {v : V}
    (hv : v ∈ isotypicComponent (ρ.comp N.subtype) (σ.comp N.subtype)) :
    ρ g v ∈ isotypicComponent (ρ.comp N.subtype) (σ.comp N.subtype) := by
  suffices h : isotypicComponent (ρ.comp N.subtype) (σ.comp N.subtype) ≤
      (isotypicComponent (ρ.comp N.subtype) (σ.comp N.subtype)).comap (ρ g) from h hv
  rw [isotypicComponent_le_iff]
  rintro f _ ⟨w, rfl⟩
  obtain ⟨f', hf'⟩ := f.exists_forall_apply_eq_of_normal g
  simpa [hf'] using apply_mem_isotypicComponent f' (σ g w)

/-- **The reject of the restriction to a normal subgroup is stable under the group.** Let `σ` and
`ρ` be representations of `G` and `N` a normal subgroup. The reject of `σ|_N` in `ρ|_N` is stable
under `G`. -/
theorem apply_mem_reject_comp_subtype_of_mem (g : G) {v : V}
    (hv : v ∈ reject (ρ.comp N.subtype) (σ.comp N.subtype)) :
    ρ g v ∈ reject (ρ.comp N.subtype) (σ.comp N.subtype) := by
  refine mem_reject_iff.2 fun f ↦ ?_
  obtain ⟨f', hf'⟩ := f.exists_forall_apply_eq_of_normal g⁻¹
  have h := hf' v
  rw [mem_reject_iff.1 hv f', inv_inv] at h
  simpa using congr(σ g $h.symm)

end Stable

variable (ρ : Representation k G V) (σ : Representation k G W) (N : Subgroup G) [N.Normal]

/-- For representations `ρ` and `σ` of `G` and a normal subgroup `N`, the isotypic component of the
restriction of `σ` to `N` in the restriction of `ρ`, as a subrepresentation of `ρ`. -/
def isotypicComponentSubrepOfNormal : Subrepresentation ρ where
  toSubmodule := isotypicComponent (ρ.comp N.subtype) (σ.comp N.subtype)
  apply_mem_toSubmodule g _ := apply_mem_isotypicComponent_comp_subtype_of_mem g

@[simp]
theorem mem_isotypicComponentSubrepOfNormal {v : V} :
    v ∈ ρ.isotypicComponentSubrepOfNormal σ N ↔
      v ∈ isotypicComponent (ρ.comp N.subtype) (σ.comp N.subtype) :=
  (Iff.rfl)

@[simp]
theorem toSubmodule_isotypicComponentSubrepOfNormal :
    (ρ.isotypicComponentSubrepOfNormal σ N).toSubmodule =
      isotypicComponent (ρ.comp N.subtype) (σ.comp N.subtype) :=
  (rfl)

/-- For representations `ρ` and `σ` of `G` and a normal subgroup `N`, the reject of the restriction
of `σ` to `N` in the restriction of `ρ`, as a subrepresentation of `ρ`. -/
noncomputable def rejectOfNormal : Subrepresentation ρ where
  toSubmodule := (reject (ρ.comp N.subtype) (σ.comp N.subtype)).toSubmodule
  apply_mem_toSubmodule g _ := apply_mem_reject_comp_subtype_of_mem g

@[simp]
theorem mem_rejectOfNormal {v : V} :
    v ∈ ρ.rejectOfNormal σ N ↔ v ∈ reject (ρ.comp N.subtype) (σ.comp N.subtype) :=
  (Iff.rfl)

@[simp]
theorem toSubmodule_rejectOfNormal :
    (ρ.rejectOfNormal σ N).toSubmodule =
      (reject (ρ.comp N.subtype) (σ.comp N.subtype)).toSubmodule :=
  (rfl)

variable {σ N}

/-- The isotypic component depends only on the restriction of `σ` to `N`. -/
theorem isotypicComponentSubrepOfNormal_eq_of_equiv {W' : Type*} [AddCommMonoid W'] [Module k W']
    {σ' : Representation k G W'} (e : Representation.Equiv (σ.comp N.subtype) (σ'.comp N.subtype)) :
    ρ.isotypicComponentSubrepOfNormal σ N = ρ.isotypicComponentSubrepOfNormal σ' N :=
  Subrepresentation.toSubmodule_injective (isotypicComponent_congr _ e)

/-- The reject depends only on the restriction of `σ` to `N`. -/
theorem rejectOfNormal_eq_of_equiv {W' : Type*} [AddCommMonoid W'] [Module k W']
    {σ' : Representation k G W'} (e : Representation.Equiv (σ.comp N.subtype) (σ'.comp N.subtype)) :
    ρ.rejectOfNormal σ N = ρ.rejectOfNormal σ' N :=
  Subrepresentation.toSubmodule_injective congr(($(reject_eq_of_equiv _ e)).toSubmodule)

/-- Twisting `σ` by a character that is trivial on `N` does not change the isotypic component. -/
@[simp]
theorem isotypicComponentSubrepOfNormal_charTwist {χ : G →* kˣ} (hχ : N ≤ χ.ker) :
    ρ.isotypicComponentSubrepOfNormal (charTwist χ σ) N = ρ.isotypicComponentSubrepOfNormal σ N :=
  ρ.isotypicComponentSubrepOfNormal_eq_of_equiv (.ofEq (charTwist_comp_subtype_of_le_ker χ σ hχ))

/-- Twisting `σ` by a character that is trivial on `N` does not change the reject. -/
@[simp]
theorem rejectOfNormal_charTwist {χ : G →* kˣ} (hχ : N ≤ χ.ker) :
    ρ.rejectOfNormal (charTwist χ σ) N = ρ.rejectOfNormal σ N :=
  ρ.rejectOfNormal_eq_of_equiv (.ofEq (charTwist_comp_subtype_of_le_ker χ σ hχ))

variable {ρ} in
/-- The reject is everything exactly when there is no nonzero `N`-equivariant map from `ρ` to
`σ`. -/
theorem rejectOfNormal_eq_top_iff :
    ρ.rejectOfNormal σ N = ⊤ ↔
      ∀ f : IntertwiningMap (ρ.comp N.subtype) (σ.comp N.subtype), f = 0 := by
  simp [← reject_eq_top_iff, SetLike.ext_iff]

variable {ρ} in
/-- An irreducible representation `ρ` is its own isotypic component for the restriction of `σ` to
`N` exactly when there is a nonzero `N`-equivariant map from `σ` to `ρ`. Over a semiring,
irreducible means that `ρ` has exactly two subrepresentations. -/
theorem isotypicComponentSubrepOfNormal_eq_top_iff [IsSimpleOrder (Subrepresentation ρ)] :
    ρ.isotypicComponentSubrepOfNormal σ N = ⊤ ↔
      ∃ f : IntertwiningMap (σ.comp N.subtype) (ρ.comp N.subtype), f ≠ 0 := by
  have hbot : ρ.isotypicComponentSubrepOfNormal σ N = ⊥ ↔
      ∀ f : IntertwiningMap (σ.comp N.subtype) (ρ.comp N.subtype), f = 0 := by
    rw [← Subrepresentation.toSubmodule_injective.eq_iff,
      toSubmodule_isotypicComponentSubrepOfNormal, Subrepresentation.toSubmodule_bot,
      ← le_bot_iff, isotypicComponent_le_iff]
    simp [IntertwiningMap.ext_iff, LinearMap.range_eq_bot]
  have htop : ρ.isotypicComponentSubrepOfNormal σ N = ⊤ ↔
      ρ.isotypicComponentSubrepOfNormal σ N ≠ ⊥ :=
    ⟨fun h ↦ h ▸ top_ne_bot, (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left⟩
  rw [htop, Ne, hbot, not_forall]

end CommSemiring

section Irreducible

variable {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {ρ : Representation k G V} {σ : Representation k G W} {N : Subgroup G} [N.Normal]

/-- **The irreducible representations in the component of `σ` are its twists.** Let `N` be a normal
subgroup of `G` with commutative quotient, and `σ` and `ρ` irreducible representations over an
algebraically closed field on which a subgroup `Z`, such as the centre, acts by scalars, with
`N ⊔ Z` of finite index in `G`. Then `ρ` is its own isotypic component for the restriction of `σ` to
`N` exactly when it is equivalent to the twist of `σ` by a character that is trivial on `N`. -/
theorem isotypicComponentSubrepOfNormal_eq_top_iff_exists_equiv_charTwist [IsAlgClosed k]
    [σ.IsIrreducible] [ρ.IsIrreducible] {Z : Subgroup G} [IsMulCommutative (G ⧸ N)]
    [(N ⊔ Z).FiniteIndex] (hσ : ∀ z ∈ Z, ∃ c : k, ∀ w, σ z w = c • w)
    (hρ : ∀ z ∈ Z, ∃ c : k, ∀ v, ρ z v = c • v) :
    ρ.isotypicComponentSubrepOfNormal σ N = ⊤ ↔
      ∃ χ : G →* kˣ, N ≤ χ.ker ∧ Nonempty ((charTwist χ σ).Equiv ρ) :=
  isotypicComponentSubrepOfNormal_eq_top_iff.trans
    (exists_ne_zero_comp_subtype_iff_exists_equiv_charTwist hσ hρ)

end Irreducible

end Representation
