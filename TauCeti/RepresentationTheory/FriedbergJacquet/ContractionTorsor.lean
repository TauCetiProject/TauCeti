/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Twist
public import TauCeti.RepresentationTheory.FriedbergJacquet.SymmetricRepresentation

/-!
# The contraction torsor of the unitary Friedberg–Jacquet pair

Let `(W₁, h₁)` and `(W₂, h₂)` be finite-dimensional signed hermitian spaces of the same sign over
a field `K` with involution, for instance hermitian spaces over a quadratic extension `E/F`, and
let `r₁(X) = -X X^τ` be the signed contraction of `X : W₂ → W₁`
(`TauCeti.FriedbergJacquet.leftContraction`). On the invertible maps `X : W₂ ≃ W₁`, this file
shows that `r₁` is a torsor under the right action `X ↦ X u` of the unitary group `U(W₂)`,
describes its image, and identifies the stabilizers of the symmetric representation with
centralizers in `U(W₁)`. All statements are about points over `K`.

* **Fibres.** `r₁` is constant on right `U(W₂)`-orbits, and two invertible maps `X`, `Y` have the
  same contraction exactly when `X⁻¹ Y` lies in `U(W₂)`. So the orbit map `u ↦ X u` is a bijection
  from `U(W₂)` onto the invertible part of the fibre of `r₁` through `X`
  (`TauCeti.FriedbergJacquet.leftContractionFiberEquiv`).
* **Image.** The contraction of an invertible map is invertible and self-adjoint. An invertible
  self-adjoint `y` is the contraction of an invertible map exactly when the hermitian form
  `-h₁(·, y⁻¹ ·)`, the twist of `h₁` by `-y⁻¹`, is isometric to `h₂`
  (`TauCeti.FriedbergJacquet.exists_leftContraction_eq_neg_symm_iff_equivalent`). No surjectivity
  onto all invertible self-adjoint endomorphisms holds in general: over an unramified quadratic
  extension of local fields, with `h₁ = h₂` the norm form `(v, w) ↦ σ(v) w` in rank one, `-π` is
  not the contraction `-N(z)` of any `z`.
* **Stabilizers.** For invertible `X`, the projection `(g₁, g₂) ↦ g₁` is an isomorphism from the
  stabilizer `H_X` of `X` in `U(W₁) × U(W₂)` onto the centralizer of `r₁(X)` in `U(W₁)`, with
  inverse `t ↦ (t, X⁻¹ t X)`
  (`TauCeti.FriedbergJacquet.stabilizerEquivStabilizerLeftContraction`). The centralizer is the
  stabilizer of `r₁(X)` for the conjugation representation of `U(W₁)` on `End(W₁)`
  (`TauCeti.FriedbergJacquet.conjRepresentation`).

## Main definitions

* `TauCeti.FriedbergJacquet.conjRepresentation`: the conjugation representation
  `g • a = g a g⁻¹` of `U(W)` on `End(W)`.
* `TauCeti.FriedbergJacquet.leftContractionFiberEquiv`: the bijection `u ↦ X u` from `U(W₂)` onto
  the invertible maps with the same contraction as `X`.
* `TauCeti.FriedbergJacquet.stabilizerEquivStabilizerLeftContraction`: the isomorphism
  `H_X ≃ T_{r₁(X)}`, `(g₁, g₂) ↦ g₁`.

## References

* S. Leslie, *The endoscopic fundamental lemma for unitary Friedberg–Jacquet periods*,
  Ann. of Math. 201 (2025), 551–645, arXiv:1911.07907, §2.1, Lemma 2.3.
* S. Leslie, *Endoscopy for unitary symmetric spaces*, arXiv:1910.09685, §3, Lemma 3.6.
-/

public section

open Module

namespace TauCeti.FriedbergJacquet

variable {K V V₁ V₂ : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V₁]
  [Module K V₁] [AddCommGroup V₂] [Module K V₂] {σ : K →+* K} {ε : ℤˣ}

/-! ### The conjugation representation -/

section Conj

variable (H : SignedHermitianSpace K V σ ε)

/-- The **conjugation representation** of the unitary group `U(W)` of a signed hermitian space on
`End(W)`: `g • a = g a g⁻¹`. It is Mathlib's representation `Representation.linHom` on linear maps,
for the tautological action of `U(W)` on both sides. -/
noncomputable def conjRepresentation : Representation K H.form.isometryGroup (Module.End K V) :=
  Representation.linHom
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp H.form.isometryGroup.subtype)
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp H.form.isometryGroup.subtype)

/-- The conjugation representation acts by `g • a = g a g⁻¹`. -/
@[simp]
theorem conjRepresentation_apply (g : H.form.isometryGroup) (a : Module.End K V) :
    conjRepresentation H g a = (g : V ≃ₗ[K] V).conj a :=
  LinearMap.ext fun _ ↦ by
    simp [conjRepresentation, Representation.linHom_apply, LinearEquiv.conj_apply]

variable {H} in
/-- An element of `U(W)` stabilizes `a` under conjugation exactly when it commutes with `a`: the
stabilizer of `a` is the centralizer of `a` in `U(W)`. -/
theorem mem_stabilizer_conjRepresentation_iff {g : H.form.isometryGroup} {a : Module.End K V} :
    g ∈ (conjRepresentation H).stabilizer a ↔ Commute ((g : V ≃ₗ[K] V) : Module.End K V) a := by
  rw [Representation.mem_stabilizer, conjRepresentation_apply, commute_iff_eq,
    LinearEquiv.conj_apply]
  constructor
  · intro h
    refine LinearMap.ext fun v ↦ ?_
    simpa using LinearMap.congr_fun h ((g : V ≃ₗ[K] V) v)
  · intro h
    refine LinearMap.ext fun v ↦ ?_
    simpa using LinearMap.congr_fun h ((g : V ≃ₗ[K] V).symm v)

end Conj

variable (H₁ : SignedHermitianSpace K V₁ σ ε) (H₂ : SignedHermitianSpace K V₂ σ ε)
  [FiniteDimensional K V₂]

/-! ### The fibres of the contraction -/

/-- The contraction is invariant under the right action of `U(W₂)`: `r₁(X u) = r₁(X)`. -/
@[simp]
theorem leftContraction_comp_isometryGroup (X : V₂ →ₗ[K] V₁) (u : H₂.form.isometryGroup) :
    leftContraction H₁ H₂ (X ∘ₗ (u : V₂ ≃ₗ[K] V₂).toLinearMap) = leftContraction H₁ H₂ X := by
  -- `X u = 1 X (u⁻¹)⁻¹` is the action of `(1, u⁻¹)`, which conjugates `r₁(X)` by `1`; the
  -- inverse in the automorphism group is `LinearEquiv.symm`, so `(u⁻¹)⁻¹ = u` holds by `rfl`.
  have hX : X ∘ₗ (u : V₂ ≃ₗ[K] V₂).toLinearMap = homRepresentation H₁ H₂ (1, u⁻¹) X := by
    rw [homRepresentation_apply]
    rfl
  rw [hX, leftContraction_homRepresentation]
  simp [LinearEquiv.one_eq_refl]

/-- Two invertible maps `X, Y : W₂ ≃ W₁` have the same contraction exactly when `X⁻¹ Y` lies in
the unitary group `U(W₂)`. -/
theorem leftContraction_eq_leftContraction_iff (X Y : V₂ ≃ₗ[K] V₁) :
    leftContraction H₁ H₂ X = leftContraction H₁ H₂ Y ↔
      Y.trans X.symm ∈ H₂.form.isometryGroup := by
  have := X.finiteDimensional
  refine ⟨fun h ↦ ?_, fun hu ↦ ?_⟩
  · -- `X X^τ = Y Y^τ` gives `(X⁻¹ Y)^τ = Y^τ (X⁻¹)^τ = Y⁻¹ X`.
    rw [SignedHermitianSpace.mem_isometryGroup_iff_signedHermitianAdjoint_eq_symm,
      ← signedHermitianHomAdjoint_self, LinearEquiv.coe_trans,
      signedHermitianHomAdjoint_comp H₂ H₁ H₂]
    refine LinearMap.ext fun v ↦ Y.injective ?_
    have hv := LinearMap.congr_fun h (signedHermitianHomAdjoint H₁ H₂ X.symm v)
    simp only [leftContraction_apply, neg_inj,
      signedHermitianHomAdjoint_apply_signedHermitianHomAdjoint_symm_apply] at hv
    simpa using hv.symm
  · have hY : (Y : V₂ →ₗ[K] V₁) =
        (X : V₂ →ₗ[K] V₁) ∘ₗ ((⟨_, hu⟩ : H₂.form.isometryGroup) : V₂ ≃ₗ[K] V₂).toLinearMap :=
      LinearMap.ext fun v ↦ by simp
    rw [hY, leftContraction_comp_isometryGroup]

/-- **The contraction torsor.** For an invertible map `X : W₂ ≃ W₁`, the orbit map `u ↦ X u` is a
bijection from the unitary group `U(W₂)` onto the invertible maps with the same contraction as
`X`: the right action of `U(W₂)` on each fibre of `r₁` over the invertible maps is free and
transitive. -/
noncomputable def leftContractionFiberEquiv (X : V₂ ≃ₗ[K] V₁) :
    H₂.form.isometryGroup ≃
      {Y : V₂ ≃ₗ[K] V₁ // leftContraction H₁ H₂ Y = leftContraction H₁ H₂ X} where
  toFun u := ⟨(u : V₂ ≃ₗ[K] V₂).trans X, by
    rw [LinearEquiv.coe_trans, leftContraction_comp_isometryGroup]⟩
  invFun Y := ⟨Y.val.trans X.symm,
    (leftContraction_eq_leftContraction_iff H₁ H₂ X Y).1 Y.property.symm⟩
  left_inv u := Subtype.ext <| LinearEquiv.ext fun v ↦ by simp
  right_inv Y := Subtype.ext <| LinearEquiv.ext fun v ↦ by simp

@[simp]
theorem coe_leftContractionFiberEquiv_apply (X : V₂ ≃ₗ[K] V₁) (u : H₂.form.isometryGroup) :
    (leftContractionFiberEquiv H₁ H₂ X u : V₂ ≃ₗ[K] V₁) = (u : V₂ ≃ₗ[K] V₂).trans X :=
  (rfl)

@[simp]
theorem coe_leftContractionFiberEquiv_symm_apply (X : V₂ ≃ₗ[K] V₁)
    (Y : {Y : V₂ ≃ₗ[K] V₁ // leftContraction H₁ H₂ Y = leftContraction H₁ H₂ X}) :
    ((leftContractionFiberEquiv H₁ H₂ X).symm Y : V₂ ≃ₗ[K] V₂) = (Y : V₂ ≃ₗ[K] V₁).trans X.symm :=
  (rfl)

/-! ### The image of the contraction -/

/-- The contraction `r₁(X)` of an invertible map `X : W₂ ≃ W₁` is invertible. -/
theorem bijective_leftContraction (X : V₂ ≃ₗ[K] V₁) :
    Function.Bijective (leftContraction H₁ H₂ X) := by
  have := X.finiteDimensional
  refine Function.bijective_iff_has_inverse.2
    ⟨fun v ↦ -signedHermitianHomAdjoint H₁ H₂ X.symm (X.symm v), fun v ↦ ?_, fun v ↦ ?_⟩
  · simp
  · simp

/-- **The image of the contraction.** Let `a` be a self-adjoint automorphism of `W₁` and
`y = -a⁻¹`. Then `y` is the contraction `r₁(X)` of an invertible map `X : W₂ ≃ W₁` exactly when
`h₂` is isometric to the twist `h₁(·, a ·) = -h₁(·, y⁻¹ ·)` of `h₁`; such an `X` is then an
isometry from `h₂` onto that twist. Every invertible self-adjoint `y` is of this form, with
`a = -y⁻¹` self-adjoint since the adjoint is linear and the inverse of a self-adjoint automorphism
is self-adjoint (`TauCeti.signedHermitianAdjoint_symm_of_signedHermitianAdjoint_eq`). -/
theorem exists_leftContraction_eq_neg_symm_iff_equivalent [FiniteDimensional K V₁]
    (a : V₁ ≃ₗ[K] V₁)
    (ha : signedHermitianAdjoint H₁ a = a) :
    (∃ X : V₂ ≃ₗ[K] V₁, leftContraction H₁ H₂ X = -(a.symm : Module.End K V₁)) ↔
      H₂.Equivalent (H₁.twist a ha) := by
  refine ⟨fun ⟨X, hX⟩ ↦ (⟨X, fun v w ↦ ?_⟩ : SignedHermitianSpace.IsometryEquiv _ _).equivalent,
    fun h ↦ ?_⟩
  · -- `X X^τ = a⁻¹` gives `X^τ a X = 1`.
    have hw : signedHermitianHomAdjoint H₂ H₁ X (a (X w)) = w := X.injective <| by
      simpa using LinearMap.congr_fun hX (a (X w))
    have h := signedHermitianHomAdjoint_form_right H₂ H₁ (X : V₂ →ₗ[K] V₁) v (a (X w))
    rw [hw] at h
    simpa using h.symm
  · -- An isometry `f : h₂ ≃ h₁(·, a ·)` has adjoint `f^τ = f⁻¹ a⁻¹` for `h₁`.
    obtain ⟨f⟩ := h.nonempty
    refine ⟨f.toLinearEquiv, ?_⟩
    have hadj : signedHermitianHomAdjoint H₂ H₁ f.toLinearEquiv =
        (f.toLinearEquiv.symm : V₁ →ₗ[K] V₂) ∘ₗ (a.symm : Module.End K V₁) := by
      refine signedHermitianHomAdjoint_unique H₂ H₁ fun v w ↦ ?_
      have h := f.map_app v (f.symm (a.symm w))
      simp only [SignedHermitianSpace.twist_form_apply,
        SignedHermitianSpace.IsometryEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
      simpa using h
    refine LinearMap.ext fun v ↦ ?_
    simp [leftContraction_apply, hadj]

/-! ### Stabilizers -/

/-- An element `t ∈ U(W₁)` stabilizes `r₁(X)` under conjugation exactly when `r₁(t X) = r₁(X)`. -/
private theorem leftContraction_trans_eq_iff (X : V₂ ≃ₗ[K] V₁) (t : H₁.form.isometryGroup) :
    leftContraction H₁ H₂ (X.trans (t : V₁ ≃ₗ[K] V₁)) = leftContraction H₁ H₂ X ↔
      t ∈ (conjRepresentation H₁).stabilizer (leftContraction H₁ H₂ X) := by
  have hX : ((X.trans (t : V₁ ≃ₗ[K] V₁) : V₂ ≃ₗ[K] V₁) : V₂ →ₗ[K] V₁) =
      homRepresentation H₁ H₂ (t, 1) X :=
    LinearMap.ext fun v ↦ by simp [homRepresentation_apply, LinearEquiv.one_eq_refl]
  rw [hX, leftContraction_homRepresentation, Representation.mem_stabilizer,
    conjRepresentation_apply]

/-- **Stabilizers and centralizers.** For an invertible map `X : W₂ ≃ W₁`, the projection
`(g₁, g₂) ↦ g₁` is an isomorphism from the stabilizer `H_X` of `X` in `U(W₁) × U(W₂)` onto the
centralizer of `r₁(X)` in `U(W₁)`, the stabilizer of `r₁(X)` under conjugation. Its inverse is
`t ↦ (t, X⁻¹ t X)`. -/
noncomputable def stabilizerEquivStabilizerLeftContraction (X : V₂ ≃ₗ[K] V₁) :
    (homRepresentation H₁ H₂).stabilizer (X : V₂ →ₗ[K] V₁) ≃*
      (conjRepresentation H₁).stabilizer (leftContraction H₁ H₂ X) where
  toFun g := ⟨g.val.fst, by
    rw [Representation.mem_stabilizer, conjRepresentation_apply,
      ← leftContraction_homRepresentation, Representation.mem_stabilizer.1 g.property]⟩
  invFun t := ⟨(t, ⟨(X.trans (t : V₁ ≃ₗ[K] V₁)).trans X.symm,
      (leftContraction_eq_leftContraction_iff H₁ H₂ X _).1
        ((leftContraction_trans_eq_iff H₁ H₂ X t).2 t.property).symm⟩),
    Representation.mem_stabilizer.2 <| LinearMap.ext fun v ↦ by simp⟩
  left_inv g := by
    obtain ⟨⟨g₁, g₂⟩, hg⟩ := g
    -- `g₁ X g₂⁻¹ = X` gives `X⁻¹ g₁ X = g₂`.
    refine Subtype.ext <| Prod.ext rfl <| Subtype.ext <| LinearEquiv.ext fun v ↦ ?_
    have h := LinearMap.congr_fun (Representation.mem_stabilizer.1 hg) ((g₂ : V₂ ≃ₗ[K] V₂) v)
    simp only [homRepresentation_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply] at h
    simp [h]
  right_inv t := rfl
  map_mul' _ _ := rfl

@[simp]
theorem coe_stabilizerEquivStabilizerLeftContraction_apply (X : V₂ ≃ₗ[K] V₁)
    (g : (homRepresentation H₁ H₂).stabilizer (X : V₂ →ₗ[K] V₁)) :
    (stabilizerEquivStabilizerLeftContraction H₁ H₂ X g : H₁.form.isometryGroup) = g.val.fst :=
  (rfl)

@[simp]
theorem fst_stabilizerEquivStabilizerLeftContraction_symm_apply (X : V₂ ≃ₗ[K] V₁)
    (t : (conjRepresentation H₁).stabilizer (leftContraction H₁ H₂ X)) :
    ((stabilizerEquivStabilizerLeftContraction H₁ H₂ X).symm t).val.fst = t :=
  (rfl)

/-- The second component of the inverse of `H_X ≃ T_{r₁(X)}` is `X⁻¹ t X`. -/
@[simp]
theorem coe_snd_stabilizerEquivStabilizerLeftContraction_symm_apply (X : V₂ ≃ₗ[K] V₁)
    (t : (conjRepresentation H₁).stabilizer (leftContraction H₁ H₂ X)) :
    (((stabilizerEquivStabilizerLeftContraction H₁ H₂ X).symm t).val.snd : V₂ ≃ₗ[K] V₂) =
      (X.trans ((t : H₁.form.isometryGroup) : V₁ ≃ₗ[K] V₁)).trans X.symm :=
  (rfl)

end TauCeti.FriedbergJacquet
