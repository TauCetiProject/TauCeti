/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import TauCeti.RepresentationTheory.Whittaker.Basic

/-!
# Whittaker functionals and generic representations

Let `π` be a continuous representation of a topological group `G` on a complex vector space `E`,
and `(V, ϑ)` a subgroup of `G` with a continuous unitary character. A *Whittaker functional* of `π`
for `(V, ϑ)` is a continuous linear functional `l` on `E` with `l (π x v) = ϑ x • l v` for `x ∈ V`.
Conjugating `(V, ϑ)` by `g` replaces `l` by `l ∘ π g⁻¹`, so the existence of a nonzero Whittaker
functional only depends on the conjugacy class of `(V, ϑ)`. For a Whittaker datum this is the
notion of a *generic* representation.

Over an archimedean field `E` is meant to be a globalization with its topology. Over a
nonarchimedean field the functionals on a smooth representation carry no continuity condition,
which is the case of the discrete topology on `E`. For representations of `GLₙ` these functionals
without a continuity condition are `Representation.whittakerFunctionals`.

## Main declarations

* `TauCeti.SubgroupCharacter.whittakerFunctionals`: the space of Whittaker functionals.
* `TauCeti.SubgroupCharacter.whittakerFunctionalsSMulEquiv`: the functionals for `(V, ϑ)` and for
  its conjugate by `g` correspond under `l ↦ l ∘ π g⁻¹`.
* `TauCeti.WhittakerDatum.IsGeneric`: genericity of a representation for a Whittaker datum, with
  `TauCeti.WhittakerDatum.isGeneric_ofPair_iff` for any representing pair.

## References

* W. T. Gan, B. H. Gross, D. Prasad, *Symplectic local root numbers, central critical L-values,
  and restriction problems in the representation theory of classical groups*, Astérisque 346
  (2012), §9.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]

namespace SubgroupCharacter

/-- The space of continuous **Whittaker functionals** of `π` for `(V, ϑ)`: the continuous linear
functionals `l` with `l (π x v) = ϑ x • l v` for all `x ∈ V`. -/
def whittakerFunctionals (π : ContRepresentation ℂ G E) (p : SubgroupCharacter G) :
    Submodule ℂ (E →L[ℂ] ℂ) where
  carrier := {l | ∀ (x : p.toSubgroup) (v : E), l (π x v) = p.char x • l v}
  add_mem' h h' x v := by simp [h x v, h' x v]
  zero_mem' x v := by simp
  smul_mem' c l h x v := by simp [h x v, mul_smul_comm]

@[simp]
theorem mem_whittakerFunctionals_iff {π : ContRepresentation ℂ G E} {p : SubgroupCharacter G}
    {l : E →L[ℂ] ℂ} : l ∈ p.whittakerFunctionals π ↔
      ∀ (x : p.toSubgroup) (v : E), l (π x v) = p.char x • l v :=
  Iff.rfl

variable [IsTopologicalGroup G]

/-- A functional `l` is a Whittaker functional for `(V, ϑ)` exactly when `l ∘ π g⁻¹` is one for
the conjugate of `(V, ϑ)` by `g`. -/
theorem comp_inv_mem_whittakerFunctionals_smul_iff {π : ContRepresentation ℂ G E}
    {p : SubgroupCharacter G} {g : G} {l : E →L[ℂ] ℂ} :
    l.comp (π g⁻¹) ∈ (g • p).whittakerFunctionals π ↔ l ∈ p.whittakerFunctionals π := by
  have hπ (a b : G) (v : E) : π a (π b v) = π (a * b) v := by
    rw [map_mul, mul_apply_eq_comp]
  simp only [mem_whittakerFunctionals_iff, ContinuousLinearMap.comp_apply, smul_char_apply, hπ]
  constructor
  · intro h x v
    have hx : g⁻¹ * (g * x * g⁻¹) * g = x := by simp [mul_assoc]
    have key := h ⟨g * x * g⁻¹, mem_smul_toSubgroup_iff.2 (hx.symm ▸ x.property)⟩ (π g v)
    simpa only [hπ, hx, inv_mul_cancel, map_one, one_apply_eq_self] using key
  · intro h x v
    have key := h ⟨g⁻¹ * x * g, mem_smul_toSubgroup_iff.1 x.property⟩ (π g⁻¹ v)
    simpa only [hπ, mul_inv_cancel_right] using key

/-- The Whittaker functionals for `(V, ϑ)` correspond to those for its conjugate by `g` under
`l ↦ l ∘ π g⁻¹`. -/
noncomputable def whittakerFunctionalsSMulEquiv (π : ContRepresentation ℂ G E)
    (p : SubgroupCharacter G) (g : G) :
    p.whittakerFunctionals π ≃ₗ[ℂ] (g • p).whittakerFunctionals π where
  toFun l := ⟨l.val.comp (π g⁻¹), comp_inv_mem_whittakerFunctionals_smul_iff.2 l.property⟩
  map_add' l l' := by ext; simp
  map_smul' c l := by ext; simp
  invFun l := ⟨l.val.comp (π g), by
    rw [← comp_inv_mem_whittakerFunctionals_smul_iff (g := g)]
    convert l.property using 1
    ext v
    simp⟩
  left_inv l := by
    ext v
    simpa using congrArg l.val (ContRepresentation.apply_inv_apply _ _ π g⁻¹ v)
  right_inv l := by ext; simp

@[simp]
theorem whittakerFunctionalsSMulEquiv_apply_apply (π : ContRepresentation ℂ G E)
    (p : SubgroupCharacter G) (g : G) (l : p.whittakerFunctionals π) (v : E) :
    (whittakerFunctionalsSMulEquiv π p g l : E →L[ℂ] ℂ) v = (l : E →L[ℂ] ℂ) (π g⁻¹ v) :=
  (rfl)

@[simp]
theorem whittakerFunctionalsSMulEquiv_symm_apply_apply (π : ContRepresentation ℂ G E)
    (p : SubgroupCharacter G) (g : G) (l : (g • p).whittakerFunctionals π) (v : E) :
    ((whittakerFunctionalsSMulEquiv π p g).symm l : E →L[ℂ] ℂ) v = (l : E →L[ℂ] ℂ) (π g v) :=
  (rfl)

end SubgroupCharacter

namespace WhittakerDatum

variable [IsTopologicalGroup G] {ι : Type*} {U : Subgroup G} {S : ι → Subgroup G}

/-- A representation is **generic** for a Whittaker datum if it has a nonzero Whittaker functional
for the pairs `(V, ϑ)` in the datum. By `isGeneric_ofPair_iff` one pair is enough. -/
def IsGeneric (w : WhittakerDatum U S) (π : ContRepresentation ℂ G E) : Prop :=
  ∃ p : genericCharacters U S, ofPair p = w ∧
    (p : SubgroupCharacter G).whittakerFunctionals π ≠ ⊥

/-- Genericity can be tested on any pair representing the Whittaker datum. -/
@[simp]
theorem isGeneric_ofPair_iff {π : ContRepresentation ℂ G E} {p : genericCharacters U S} :
    (ofPair p).IsGeneric π ↔ (p : SubgroupCharacter G).whittakerFunctionals π ≠ ⊥ := by
  refine ⟨?_, fun h ↦ ⟨p, rfl, h⟩⟩
  rintro ⟨q, hq, h⟩
  obtain ⟨g, hg⟩ := ofPair_eq_ofPair_iff.1 hq
  rw [← hg, ← Submodule.nontrivial_iff_ne_bot]
  have := Submodule.nontrivial_iff_ne_bot.2 h
  exact (SubgroupCharacter.whittakerFunctionalsSMulEquiv π q g).toEquiv.symm.nontrivial

/-- A representation is generic for the Whittaker datum of a generic character `ϑ` of `U` exactly
when it has a nonzero Whittaker functional for `ϑ`. -/
@[simp]
theorem isGeneric_mk_iff {π : ContRepresentation ℂ G E} {ϑ : U →ₜ* Circle}
    {hϑ : (SubgroupCharacter.mk U ϑ).IsGeneric S} :
    (mk ϑ hϑ).IsGeneric π ↔ (SubgroupCharacter.mk U ϑ).whittakerFunctionals π ≠ ⊥ := by
  rw [mk_def, isGeneric_ofPair_iff]

end WhittakerDatum

end TauCeti
