/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.RepresentationTheory.IotaBounded.GroupValued
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.EssentiallyTempered
import TauCeti.RepresentationTheory.IotaBounded.Reductive

/-!
# Tempered Weil–Deligne parameters and their central characters

Let `G` be an affine group over a field `E`, for example the dual group of a reductive group over a
local field, and let `ι : E → ℂ` be an embedding. A Weil–Deligne parameter `D = (φ, N)` with values
in `G` is *tempered at `ι`* (`TauCeti.GroupWeilDeligneParameter.IsTempered`) if it is associated
with a homomorphism `ψ` from `W × SL₂` to `G` whose restriction to `W` is bounded at `ι`. For
*essentially tempered* parameters
(`TauCeti.GroupWeilDeligneParameter.IsEssentiallyTempered`) only `Ad ∘ ψ|_W` is required to be
bounded.

Essential temperedness does not change under twists by homomorphisms to the center of `G`, and
temperedness does. This file determines the difference for a reductive group `G` over an
algebraically closed field: a parameter `(φ, N)` is tempered at `ι` if and only if it is essentially
tempered at `ι` and `|ι(η(φ w))| = 1` for all characters `η` of `G` and all `w`
(`TauCeti.GroupWeilDeligneParameter.isTempered_iff_isEssentiallyTempered_and_forall_norm_eq_one`).
The second condition is on `φ` itself and does not mention `ψ`, because characters of `G` are
trivial on the image of `SL₂`. When `G` is the dual group of a split reductive group `G'`, its
characters are the cocharacters of the center of `G'`, so the condition concerns the central
character of the representations of `G'` with parameter `(φ, N)`. If the Lie algebra of `G` has
trivial center, for instance if `G` is semisimple, there is no condition
(`TauCeti.GroupWeilDeligneParameter.isTempered_iff_isEssentiallyTempered_of_center_eq_bot`).

## Main definitions

* `TauCeti.GroupWeilDeligneParameter.IsTempered`: temperedness at `ι`.

## Main results

* `TauCeti.GroupWeilDeligneParameter.isTempered_iff_isEssentiallyTempered_and_forall_norm_eq_one`:
  a parameter with values in a reductive group over an algebraically closed field is tempered
  exactly when it is essentially tempered and the characters of the group have absolute value one
  on it.
* `TauCeti.GroupWeilDeligneParameter.isTempered_iff_isEssentiallyTempered_of_center_eq_bot`: the
  two conditions agree if `G` is of finite type and its Lie algebra has trivial center.
* `TauCeti.GroupWeilDeligneParameter.IsTempered.isTempered_centralTwist_iff`: the central twists of
  a tempered parameter that are tempered, for `G` reductive over an algebraically closed field.
* `TauCeti.GroupWeilDeligneParameter.isTempered_conj_iff`,
  `TauCeti.GroupWeilDeligneParameter.IsTempered.map`: invariance under conjugation, and
  functoriality in `G`.
* `TauCeti.GroupWeilDeligneParameter.isTempered_iff_of_N_eq_zero`: without monodromy, temperedness
  says that `φ` is bounded at `ι`, if the character `w ↦ q ^ deg w` has a square root.

## References

* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1.
* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.
-/

public section

open Module TauCeti.HopfAlgebra TauCeti.Langlands WithConv

attribute [local instance] Derivation.adjointComodule

namespace TauCeti.GroupWeilDeligneParameter

universe u

variable {E : Type u} [Field E] {W : Type*} [Group W] [TopologicalSpace W]
  {deg : W →* Multiplicative ℤ} {q : ℕ} {ι : E →+* ℂ}

section General

variable {H : CommHopfAlgCat.{u} E} {D : GroupWeilDeligneParameter E W H deg q}

/-- A Weil–Deligne parameter `(φ, N)` with values in `G` is **tempered at the embedding**
`ι : E → ℂ` if it is associated with a homomorphism `ψ` from `W × SL₂` to `G`, for some square root
`χ` of the character `w ↦ q ^ deg w`, such that the restriction of `ψ` to `W` is bounded at `ι`. -/
def IsTempered (ι : E →+* ℂ) (D : GroupWeilDeligneParameter E W H deg q) : Prop :=
  ∃ (ψ : ArthurHom W H) (χ : W →* Eˣ) (hχ : ∀ w, (χ w : E) ^ 2 = (q : E) ^ (deg w).toAdd)
    (hψ : IsOpen ((ψ.langlandsHom χ).ker : Set W)), D = ofArthurHom ψ χ hχ hψ ∧
      IsIotaBoundedHom ι ψ.weil

/-- Unfolding lemma for `TauCeti.GroupWeilDeligneParameter.IsTempered`. -/
theorem isTempered_iff_exists :
    D.IsTempered ι ↔
      ∃ (ψ : ArthurHom W H) (χ : W →* Eˣ) (hχ : ∀ w, (χ w : E) ^ 2 = (q : E) ^ (deg w).toAdd)
        (hψ : IsOpen ((ψ.langlandsHom χ).ker : Set W)), D = ofArthurHom ψ χ hχ hψ ∧
          IsIotaBoundedHom ι ψ.weil :=
  Iff.rfl

/-- A tempered parameter is essentially tempered. -/
theorem IsTempered.isEssentiallyTempered [Module.Finite E (Bialgebra.CotangentSpace E H)]
    (h : D.IsTempered ι) : D.IsEssentiallyTempered ι := by
  obtain ⟨ψ, χ, hχ, hψ, rfl, hb⟩ := h
  exact isEssentiallyTempered_iff_exists.2
    ⟨ψ, χ, hχ, hψ, rfl, hb.basePointsRepresentation_comp _⟩

/-- The characters of `G` have absolute value one under `ι` on a parameter that is tempered at
`ι`. -/
theorem IsTempered.norm_characterValue_eq_one (h : D.IsTempered ι) (η : GroupLike E H) (w : W) :
    ‖ι (η.characterValue E (D.φ w))‖ = 1 := by
  obtain ⟨ψ, χ, hχ, hψ, rfl, hb⟩ := h
  rw [ofArthurHom_φ, ψ.characterValue_langlandsHom]
  exact hb.norm_characterValue_eq_one η w

/-- For a parameter without monodromy, temperedness at `ι` says that `φ` is bounded at `ι`, if the
character `w ↦ q ^ deg w` has a square root `χ`. This `χ` exists if `E` is algebraically closed and
`q ≠ 0`, by `TauCeti.WeilDeligneParameter.exists_sq_eq_omega`. -/
theorem isTempered_iff_of_N_eq_zero (hN : D.N = 0) (χ : W →* Eˣ)
    (hχ : ∀ w, (χ w : E) ^ 2 = (q : E) ^ (deg w).toAdd) :
    D.IsTempered ι ↔ IsIotaBoundedHom ι D.φ := by
  have := ι.charZero
  refine ⟨?_, fun h ↦ ⟨_, χ, hχ, _, eq_ofArthurHom_ofWeil χ hχ hN, by simpa using h⟩⟩
  rintro ⟨ψ, χ, hχ, hψ, rfl, hb⟩
  rw [ofArthurHom_N, ψ.nilpotent_eq_zero_iff] at hN
  rwa [ofArthurHom_φ, hN, ArthurHom.langlandsHom_ofWeil]

/-- **Temperedness and essential temperedness agree if the Lie algebra has trivial center**, for a
group of finite type, for instance for a semisimple group. -/
theorem isTempered_iff_isEssentiallyTempered_of_center_eq_bot [Algebra.FiniteType E H]
    (hZ : LieAlgebra.center E (Dual E (Bialgebra.CotangentSpace E H)) = ⊥) :
    D.IsTempered ι ↔ D.IsEssentiallyTempered ι := by
  simp only [isTempered_iff_exists, isEssentiallyTempered_iff_exists,
    isIotaBoundedHom_iff_adjoint_of_center_eq_bot hZ,
    isIotaBounded_basePointsRepresentation_comp_iff]

variable [SeparatelyContinuousMul W]

/-- A conjugate of a tempered parameter is tempered. -/
theorem IsTempered.conj (h : D.IsTempered ι) (g : WithConv (H →ₐ[E] E)) :
    (D.conj g).IsTempered ι := by
  obtain ⟨ψ, χ, hχ, hψ, rfl, hb⟩ := h
  refine ⟨g • ψ, χ, hχ, _, conj_ofArthurHom ψ χ hχ hψ g, ?_⟩
  convert (isIotaBoundedHom_conj_comp_iff g).2 hb using 1
  exact MonoidHom.ext fun w ↦ by simp

/-- Temperedness is invariant under conjugation by the points of the group. -/
@[simp]
theorem isTempered_conj_iff (g : WithConv (H →ₐ[E] E)) :
    (D.conj g).IsTempered ι ↔ D.IsTempered ι :=
  ⟨fun h ↦ by simpa [← conj_mul] using h.conj g⁻¹, fun h ↦ h.conj g⟩

/-- The image of a tempered parameter under a homomorphism of affine groups is tempered. The
corresponding statement for essentially tempered parameters fails: a central torus of the source can
have an image that is not central. -/
theorem IsTempered.map {H' : CommHopfAlgCat.{u} E} (h : D.IsTempered ι) (f : H' ⟶ H) :
    (D.map f.hom).IsTempered ι := by
  obtain ⟨ψ, χ, hχ, hψ, rfl, hb⟩ := h
  exact ⟨ψ.map f, χ, hχ, _, map_ofArthurHom ψ χ hχ hψ f, ψ.weil_map f ▸ hb.mapDomain f.hom⟩

end General

section Reductive

variable [IsAlgClosed E] {H : FiniteTypeCommHopfAlgCat.{u, u} E}
  {D : GroupWeilDeligneParameter E W H deg q}

/-- **Temperedness and the central character.** A parameter `(φ, N)` with values in a reductive
group `G` over an algebraically closed field is tempered at `ι` exactly when it is essentially
tempered at `ι` and `η(φ w)` has absolute value one under `ι` for all characters `η` of `G` and all
`w`. -/
theorem isTempered_iff_isEssentiallyTempered_and_forall_norm_eq_one
    (hH : reductiveCommHopfAlgProperty E H) :
    D.IsTempered ι ↔ D.IsEssentiallyTempered ι ∧
      ∀ (η : GroupLike E H) (w : W), ‖ι (η.characterValue E (D.φ w))‖ = 1 := by
  have := ι.charZero
  refine ⟨fun h ↦ ⟨h.isEssentiallyTempered, h.norm_characterValue_eq_one⟩, fun ⟨h, hη⟩ ↦ ?_⟩
  obtain ⟨ψ, χ, hχ, hψ, rfl, hb⟩ := isEssentiallyTempered_iff_exists.1 h
  refine ⟨ψ, χ, hχ, hψ, rfl, (isIotaBoundedHom_iff_of_reductive hH).2
    ⟨(isIotaBounded_basePointsRepresentation_comp_iff _).1 hb, fun η w ↦ ?_⟩⟩
  simpa only [ofArthurHom_φ, ψ.characterValue_langlandsHom] using hη η w

/-- **Tempered central twists.** Let `(φ, N)` be a tempered parameter with values in a reductive
group `G` over an algebraically closed field. Its twist by a homomorphism `z` to the center of `G`,
which is always essentially tempered, is tempered exactly when `η(z w)` has absolute value one under
`ι` for all characters `η` of `G` and all `w`. -/
theorem IsTempered.isTempered_centralTwist_iff [SeparatelyContinuousMul W]
    (h : D.IsTempered ι) (hH : reductiveCommHopfAlgProperty E H)
    (z : W →* HopfAlgebra.center E H E) (hz : IsOpen (z.ker : Set W)) :
    (D.centralTwist z hz).IsTempered ι ↔
      ∀ (η : GroupLike E H) (w : W), ‖ι (η.characterValue E (z w : WithConv (H →ₐ[E] E)))‖ = 1 := by
  rw [isTempered_iff_isEssentiallyTempered_and_forall_norm_eq_one hH,
    isEssentiallyTempered_centralTwist_iff, and_iff_right h.isEssentiallyTempered]
  refine forall₂_congr fun η w ↦ ?_
  rw [centralTwist_φ, map_mul, Units.val_mul, map_mul, norm_mul, h.norm_characterValue_eq_one,
    mul_one]

end Reductive

end TauCeti.GroupWeilDeligneParameter
