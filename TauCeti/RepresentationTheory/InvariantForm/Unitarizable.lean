/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PairingSpace
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
import TauCeti.LinearAlgebra.SesquilinearForm.Basic

/-!
# Unitarizable representations

A representation `ρ` over `𝕜 = ℝ` or `ℂ`, on a space without a chosen norm, is **unitarizable**
(`Representation.IsUnitarizable`) if it has an invariant positive definite Hermitian form. No
topology on the group or the space enters, and the space need not be complete for the norm of the
form. For smooth representations of reductive groups over local fields this is the usual meaning of
"unitary".

## Main definitions

* `Representation.IsUnitarizable`: existence of an invariant positive definite Hermitian form.

## Main results

* `Representation.IsUnitarizable.of_injective`: unitarizability passes to representations with an
  injective intertwining map to a unitarizable one, such as subrepresentations
  (`Representation.IsUnitarizable.toRepresentation`).
* `Representation.Equiv.isUnitarizable_iff`: it is invariant under equivalence.
* `Representation.IsUnitarizable.comp`: it is preserved by pullback along homomorphisms.
* `Representation.IsUnitarizable.norm_eq_one`: an eigenvalue of a unitarizable representation has
  absolute value `1`.
* `Representation.isUnitarizable_trivial`: trivial representations are unitarizable.
* `Representation.isUnitarizable_ofLinearCharacter_iff`: a linear character is unitarizable exactly
  when its values have absolute value `1`.
* `Representation.isUnitarizable_charTwist_iff`: twists by such characters preserve and reflect
  unitarizability.
* `Representation.isUnitarizable_of_finite`: representations of finite groups over `ℝ` or `ℂ` are
  unitarizable.
-/

public section

namespace Representation

variable {𝕜 G V W : Type*} [RCLike 𝕜]

section Monoid

variable [Monoid G] [AddCommMonoid V] [Module 𝕜 V] [AddCommMonoid W] [Module 𝕜 W]
  {ρ : Representation 𝕜 G V} {σ : Representation 𝕜 G W}

variable (ρ) in
/-- A representation over `ℝ` or `ℂ` is **unitarizable** if it has an invariant positive definite
Hermitian form. -/
def IsUnitarizable : Prop :=
  ∃ B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜, B.IsPosDef ∧ IsInvariantSesqForm ρ B

theorem isUnitarizable_iff :
    ρ.IsUnitarizable ↔ ∃ B : V →ₗ⋆[𝕜] V →ₗ[𝕜] 𝕜, B.IsPosDef ∧ IsInvariantSesqForm ρ B :=
  (Iff.rfl)

/-- A representation with an injective intertwining map to a unitarizable representation is
unitarizable. -/
theorem IsUnitarizable.of_injective (hσ : σ.IsUnitarizable) (f : IntertwiningMap ρ σ)
    (hf : Function.Injective f) : ρ.IsUnitarizable := by
  obtain ⟨B, hB, hinv⟩ := hσ
  refine ⟨(B.comp f.toLinearMap).compl₂ f.toLinearMap,
    ⟨hB.isSymm.comp_compl₂ f.toLinearMap, fun v hv ↦ ?_⟩, hinv.comp_compl₂ f⟩
  rw [LinearMap.compl₂_apply, LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply]
  exact hB.re_apply_self_pos (f v) ((map_ne_zero_iff f hf).2 hv)

/-- Unitarizability is invariant under equivalence of representations. -/
theorem Equiv.isUnitarizable_iff (e : ρ.Equiv σ) : ρ.IsUnitarizable ↔ σ.IsUnitarizable :=
  ⟨fun h ↦ h.of_injective e.symm.toIntertwiningMap e.symm.injective,
    fun h ↦ h.of_injective e.toIntertwiningMap e.injective⟩

/-- A subrepresentation of a unitarizable representation is unitarizable. -/
theorem IsUnitarizable.toRepresentation (hρ : ρ.IsUnitarizable) (S : Subrepresentation ρ) :
    S.toRepresentation.IsUnitarizable :=
  hρ.of_injective S.subtype S.subtype_injective

/-- The pullback of a unitarizable representation along a homomorphism is unitarizable. -/
theorem IsUnitarizable.comp {H : Type*} [Monoid H] (hρ : ρ.IsUnitarizable) (f : H →* G) :
    IsUnitarizable (ρ.comp f) :=
  let ⟨B, hB, hinv⟩ := hρ
  ⟨B, hB, hinv.comp f⟩

/-- Unitarizability can be tested after pullback along a surjective homomorphism. -/
theorem isUnitarizable_comp_iff_of_surjective {H : Type*} [Monoid H] {f : H →* G}
    (hf : Function.Surjective f) : IsUnitarizable (ρ.comp f) ↔ ρ.IsUnitarizable :=
  ⟨fun ⟨B, hB, hinv⟩ ↦ ⟨B, hB, isInvariantSesqForm_iff.2 <| hf.forall.2 fun g x y ↦ by
    simpa using hinv.apply g x y⟩, (·.comp f)⟩

/-- An eigenvalue of an operator of a unitarizable representation has absolute value `1`. -/
theorem IsUnitarizable.norm_eq_one (hρ : ρ.IsUnitarizable) {g : G} {c : 𝕜} {v : V} (hv : v ≠ 0)
    (h : ρ g v = c • v) : ‖c‖ = 1 := by
  obtain ⟨B, hB, hinv⟩ := hρ
  have h0 : B v v ≠ 0 := fun h0 ↦ by simpa [h0] using hB.re_apply_self_pos v hv
  have h1 := hinv.apply g v v
  rw [h, LinearMap.map_smulₛₗ₂, map_smul, smul_smul, smul_eq_mul, mul_eq_right₀ h0,
    RCLike.conj_mul] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) two_ne_zero).1 (by exact_mod_cast h1)

/-- The twist of a unitarizable representation by a character with values of absolute value `1` is
unitarizable. -/
theorem IsUnitarizable.charTwist (hρ : ρ.IsUnitarizable) {χ : G →* 𝕜ˣ}
    (hχ : ∀ g, ‖(χ g : 𝕜)‖ = 1) : (Representation.charTwist χ ρ).IsUnitarizable :=
  let ⟨B, hB, hinv⟩ := hρ
  ⟨B, hB, hinv.charTwist fun g ↦ by simp [RCLike.conj_mul, hχ]⟩

/-- Twisting by a character with values of absolute value `1` preserves and reflects
unitarizability. -/
@[simp]
theorem isUnitarizable_charTwist_iff {χ : G →* 𝕜ˣ} (hχ : ∀ g, ‖(χ g : 𝕜)‖ = 1) :
    (Representation.charTwist χ ρ).IsUnitarizable ↔ ρ.IsUnitarizable := by
  refine ⟨fun h ↦ ?_, (·.charTwist hχ)⟩
  simpa using h.charTwist (χ := χ⁻¹) (by simpa using hχ)

end Monoid

/-- **The unitarian trick for a finite group**: every representation of a finite group over `ℝ` or
`ℂ` is unitarizable. -/
theorem isUnitarizable_of_finite [Group G] [Finite G] [AddCommGroup V] [Module 𝕜 V]
    (ρ : Representation 𝕜 G V) : ρ.IsUnitarizable := by
  open scoped ComplexOrder in
  obtain ⟨B, hinv, hB, h0⟩ := exists_isInvariantSesqForm_isPosSemidef_apply_self_ne_zero ρ
  exact ⟨B, ⟨hB.isSymm, fun v hv ↦ (RCLike.pos_iff.1 ((hB.nonneg v).lt_of_ne' (h0 v hv))).1⟩, hinv⟩

/-- Trivial representations are unitarizable. -/
@[simp]
theorem isUnitarizable_trivial [Monoid G] [AddCommGroup V] [Module 𝕜 V] :
    (trivial 𝕜 G V).IsUnitarizable := by
  -- The trivial representation is pulled back from the trivial group.
  have h : (trivial 𝕜 Unit V).comp (1 : G →* Unit) = trivial 𝕜 G V :=
    MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ by simp
  exact h ▸ (isUnitarizable_of_finite (trivial 𝕜 Unit V)).comp 1

/-- A linear character is unitarizable exactly when its values have absolute value `1`. -/
@[simp]
theorem isUnitarizable_ofLinearCharacter_iff {𝕜 G : Type*} [RCLike 𝕜] [Monoid G] {χ : G →* 𝕜ˣ} :
    (ofLinearCharacter χ).IsUnitarizable ↔ ∀ g, ‖(χ g : 𝕜)‖ = 1 := by
  refine ⟨fun h g ↦ h.norm_eq_one (one_ne_zero (α := 𝕜)) (ofLinearCharacter_apply χ g 1),
    fun hχ ↦ ?_⟩
  -- The character is the twist of the trivial representation.
  exact charTwist_trivial χ ▸ isUnitarizable_trivial.charTwist hχ

end Representation
