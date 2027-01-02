/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CentralCharacter.Unitary
public import TauCeti.RepresentationTheory.Continuous.Char.Twist
public import TauCeti.RepresentationTheory.Continuous.Irreducible
import TauCeti.Analysis.RCLike.Basic
import TauCeti.RepresentationTheory.Continuous.Basic
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Subgroups acting through a unitary character

Let `π` be a representation of a group `G` on an inner product space and `Z` a subgroup of `G`, in
practice a central one. This file treats the condition that `Z` acts through a unitary character
`ψ`, that is `π(z) v = ψ(z) v` with `|ψ(z)| = 1`. Then the products `⟪a, π(g) v⟫ ⟪π(g) v, b⟫` and
the absolute values `|⟪π(g) v, w⟫|` do not change when `g` is multiplied on the right by an element
of `Z`.

## Main definitions

* `ContRepresentation.HasUnitaryCentralCharacter π Z`: `Z` acts through a unitary character.

## Main statements

* `ContRepresentation.IsUnitary.hasUnitaryCentralCharacter`: in a unitary representation it is
  enough that every element of `Z` acts by a scalar.
* `ContRepresentation.IsTopologicallyIrreducible.hasUnitaryCentralCharacter`: central subgroups act
  through unitary characters in topologically irreducible unitary representations on complex Hilbert
  spaces.
* `ContRepresentation.hasUnitaryCentralCharacter_iff_toRepresentation`: comparison with
  `Representation.HasIotaUnitaryCentralCharacter` for the underlying algebraic representation.
* `ContRepresentation.HasUnitaryCentralCharacter.inner_mul_inner_mul_right`,
  `ContRepresentation.HasUnitaryCentralCharacter.norm_inner_mul_right`: invariance under `Z`.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, Proc. Sympos. Pure Math. 55,
  Part 2 (1994), pp. 393–410, §§1–2, pp. 395–401.
-/

public section

open scoped InnerProductSpace

namespace ContRepresentation

variable {𝕜 G V W : Type*} [RCLike 𝕜] [Group G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W} {Z : Subgroup G}

/-- The subgroup `Z` acts in `π` through a **unitary character**: `π(z) v = ψ(z) v` for a
homomorphism `ψ` from `Z` to the scalars of absolute value one. The subgroup is not required to be
central. -/
def HasUnitaryCentralCharacter (π : ContRepresentation 𝕜 G V) (Z : Subgroup G) : Prop :=
  ∃ ψ : Z →* unitary 𝕜, ∀ (z : Z) (v : V), π z v = (ψ z : 𝕜) • v

theorem hasUnitaryCentralCharacter_iff : π.HasUnitaryCentralCharacter Z ↔
    ∃ ψ : Z →* unitary 𝕜, ∀ (z : Z) (v : V), π z v = (ψ z : 𝕜) • v :=
  Iff.rfl

/-- If every element of `Z` acts by a scalar in a unitary representation, then `Z` acts through a
unitary character. -/
theorem IsUnitary.hasUnitaryCentralCharacter (hπ : π.IsUnitary)
    (h : ∀ z ∈ Z, ∃ c : 𝕜, ∀ v, π z v = c • v) : π.HasUnitaryCentralCharacter Z := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨1, fun z v ↦ Subsingleton.elim _ _⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  choose c hc using fun z : Z ↦ h z z.property
  have hnorm (z : Z) : ‖c z‖ = 1 := by
    refine mul_right_cancel₀ (norm_ne_zero_iff.2 hv₀) ?_
    rw [← norm_smul, ← hc, hπ.norm_map, one_mul]
  let ψ : Z →* 𝕜 :=
    { toFun := c
      map_one' := Representation.map_one_of_forall_apply_eq_smul
        (π.restrict Z.subtype).toRepresentation hc
      map_mul' := Representation.map_mul_of_forall_apply_eq_smul
        (π.restrict Z.subtype).toRepresentation hc }
  exact ⟨ψ.codRestrict (unitary 𝕜) fun z ↦
    TauCeti.RCLike.mem_unitary_iff_norm_eq_one.mpr (hnorm z), hc⟩

namespace HasUnitaryCentralCharacter

/-- The trivial subgroup acts through a unitary character. -/
protected theorem bot : π.HasUnitaryCentralCharacter ⊥ :=
  ⟨1, fun z v ↦ by simp [Subgroup.mem_bot.1 z.property]⟩

/-- A subgroup of a group acting through a unitary character does so too. -/
theorem mono (h : π.HasUnitaryCentralCharacter Z) {Z' : Subgroup G} (hZ : Z' ≤ Z) :
    π.HasUnitaryCentralCharacter Z' := by
  obtain ⟨ψ, hψ⟩ := h
  exact ⟨ψ.comp (Subgroup.inclusion hZ), fun z v ↦ hψ (Subgroup.inclusion hZ z) v⟩

/-- The central character passes to the target of a surjective intertwining map. -/
theorem of_surjective (h : π.HasUnitaryCentralCharacter Z) (T : ContIntertwiningMap π ρ)
    (hT : Function.Surjective T) : ρ.HasUnitaryCentralCharacter Z := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨ψ, fun z w ↦ ?_⟩
  obtain ⟨v, rfl⟩ := hT w
  rw [← T.isIntertwining, hψ, map_smul]

/-- Twisting by a character with values of absolute value one multiplies the central character by
the restriction of that character. -/
theorem charTwist (h : π.HasUnitaryCentralCharacter Z) {χ : G →* 𝕜ˣ} (hχ : ∀ g, ‖(χ g : 𝕜)‖ = 1) :
    (charTwist χ π).HasUnitaryCentralCharacter Z := by
  obtain ⟨ψ, hψ⟩ := h
  let χ' : Z →* unitary 𝕜 := (((Units.coeHom 𝕜).comp χ).codRestrict (unitary 𝕜) fun g ↦
    TauCeti.RCLike.mem_unitary_iff_norm_eq_one.mpr (hχ g)).comp Z.subtype
  have hχ' (z : Z) : (χ' z : 𝕜) = χ z := by simp [χ', MonoidHom.codRestrict_apply]
  exact ⟨χ' * ψ, fun z v ↦ by
    rw [charTwist_apply_apply, hψ, smul_smul, mul_apply, Submonoid.coe_mul, hχ']⟩

/-- Products of two coefficients, one of them conjugated, are invariant under `Z`. -/
theorem inner_mul_inner_mul_right (h : π.HasUnitaryCentralCharacter Z) (a b v : V) (g : G) {z : G}
    (hz : z ∈ Z) : ⟪a, π (g * z) v⟫_𝕜 * ⟪π (g * z) v, b⟫_𝕜 = ⟪a, π g v⟫_𝕜 * ⟪π g v, b⟫_𝕜 := by
  obtain ⟨ψ, hψ⟩ := h
  have h1 : (starRingEnd 𝕜) (ψ ⟨z, hz⟩ : 𝕜) * (ψ ⟨z, hz⟩ : 𝕜) = 1 :=
    Unitary.star_mul_self_of_mem (ψ ⟨z, hz⟩).property
  rw [map_mul, mul_apply_eq_comp, hψ ⟨z, hz⟩, map_smul, inner_smul_left, inner_smul_right]
  linear_combination ⟪a, π g v⟫_𝕜 * ⟪π g v, b⟫_𝕜 * h1

/-- The absolute value of a coefficient is invariant under `Z`. -/
theorem norm_inner_mul_right (h : π.HasUnitaryCentralCharacter Z) (v w : V) (g : G) {z : G}
    (hz : z ∈ Z) : ‖⟪π (g * z) v, w⟫_𝕜‖ = ‖⟪π g v, w⟫_𝕜‖ := by
  have h1 := congrArg norm (h.inner_mul_inner_mul_right w w v g hz)
  rw [norm_mul, norm_mul, norm_inner_symm w, norm_inner_symm w, ← sq, ← sq] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

end HasUnitaryCentralCharacter

/-- In a topologically irreducible unitary representation on a complex Hilbert space, every central
subgroup acts through a unitary character, by Schur's lemma. -/
theorem IsTopologicallyIrreducible.hasUnitaryCentralCharacter {G V : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V] {π : ContRepresentation ℂ G V}
    {Z : Subgroup G} (hirr : π.IsTopologicallyIrreducible) (hu : π.IsUnitary)
    (hZ : Z ≤ Subgroup.center G) : π.HasUnitaryCentralCharacter Z := by
  refine hu.hasUnitaryCentralCharacter fun z hz ↦ ?_
  obtain ⟨c, hc⟩ := hirr.exists_eq_smul_one hu (T := π z) fun g ↦ by
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.1 (hZ hz) g]
  exact ⟨c, fun v ↦ by simp [hc]⟩

/-- A subgroup acts through a unitary character in a complex representation exactly when it does so
in the underlying algebraic representation. -/
theorem hasUnitaryCentralCharacter_iff_toRepresentation {G V : Type*} [Group G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] {π : ContRepresentation ℂ G V} {Z : Subgroup G} :
    π.HasUnitaryCentralCharacter Z ↔
      π.toRepresentation.HasIotaUnitaryCentralCharacter (RingHom.id ℂ) Z.subtype := by
  rw [Representation.hasIotaUnitaryCentralCharacter_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨Unitary.toUnits.comp ψ, fun z v ↦ ?_, fun z ↦ ?_⟩
    · rw [toRepresentation_apply, Subgroup.subtype_apply, MonoidHom.comp_apply,
        Unitary.val_toUnits_apply, hψ]
    · rw [MonoidHom.comp_apply, Unitary.val_toUnits_apply, RingHom.id_apply,
        CStarRing.norm_coe_unitary]
  · rintro ⟨ω, hω, hω1⟩
    let ψ : Z →* unitary ℂ := ((Units.coeHom ℂ).comp ω).codRestrict (unitary ℂ) fun z ↦
      TauCeti.RCLike.mem_unitary_iff_norm_eq_one.2 (by simpa using hω1 z)
    have hψ (z : Z) : (ψ z : ℂ) = ω z := by simp [ψ, MonoidHom.codRestrict_apply]
    exact ⟨ψ, fun z v ↦ by rw [hψ, ← hω, toRepresentation_apply, Subgroup.subtype_apply]⟩

end ContRepresentation
