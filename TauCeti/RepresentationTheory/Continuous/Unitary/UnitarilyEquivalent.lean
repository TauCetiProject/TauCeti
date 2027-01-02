/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Transport
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Unitary equivalence of representations

Two continuous representations `π` and `ρ` of a monoid on inner product spaces are *unitarily
equivalent* when some linear isometry equivalence `e` transports one onto the other,
`ContinuousLinearEquiv.congr e π = ρ`; equivalently `e (π g v) = ρ g (e v)` for all `g` and `v`.
This is the equivalence relation of the unitary dual: an equivalence of continuous
representations (`ContRepresentation.Equiv`) need only be a continuous linear equivalence, so it
can fail to preserve inner products.

Unitary equivalence is reflexive, symmetric and transitive, between representations on spaces in
arbitrary universes. It preserves unitarity, strong continuity (continuity of every orbit map
`g ↦ π g v`) and topological irreducibility, and it carries each coefficient `g ↦ ⟪v, π g v⟫`
to a coefficient of a vector of the same norm.

## Main declarations

* `ContRepresentation.UnitarilyEquivalent`: unitary equivalence, with
  `ContRepresentation.unitarilyEquivalent_iff_exists_congr_eq` restating the definition and
  `ContRepresentation.unitarilyEquivalent_iff` in terms of intertwining isometries.
* `ContRepresentation.UnitarilyEquivalent.refl`, `.symm` and `.trans`.
* `ContRepresentation.UnitarilyEquivalent.nonempty_equiv`: unitarily equivalent representations
  are equivalent as continuous representations.
* `ContRepresentation.UnitarilyEquivalent.finrank_contIntertwiningMap_eq`: a representation has the
  same multiplicity in unitarily equivalent representations.
* `ContRepresentation.UnitarilyEquivalent.restrict`: unitary equivalence is preserved by restriction
  along a monoid homomorphism.
* `ContRepresentation.UnitarilyEquivalent.isUnitary_iff`,
  `ContRepresentation.UnitarilyEquivalent.continuous_apply_iff` and
  `ContRepresentation.UnitarilyEquivalent.isTopologicallyIrreducible_iff`: the invariance of
  unitarity, strong continuity and topological irreducibility.
* `ContRepresentation.UnitarilyEquivalent.exists_norm_eq_and_inner_eq`: unitarily equivalent
  representations have the same coefficients.

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Definition A.1.1.
-/

public section

open scoped InnerProductSpace ContRepresentation

namespace ContRepresentation

variable {𝕜 G V W X : Type*} [RCLike 𝕜] [Monoid G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  {π : ContRepresentation 𝕜 G V} {ρ : ContRepresentation 𝕜 G W} {σ : ContRepresentation 𝕜 G X}

/-- Two representations on inner product spaces are *unitarily equivalent* when some linear
isometry equivalence `e` transports the first onto the second,
`ContinuousLinearEquiv.congr e π = ρ`. -/
def UnitarilyEquivalent (π : ContRepresentation 𝕜 G V) (ρ : ContRepresentation 𝕜 G W) : Prop :=
  ∃ e : V ≃ₗᵢ[𝕜] W, ContinuousLinearEquiv.congr e.toContinuousLinearEquiv π = ρ

/-- Unitary equivalence is the existence of a linear isometry equivalence transporting the first
representation onto the second. -/
theorem unitarilyEquivalent_iff_exists_congr_eq :
    π.UnitarilyEquivalent ρ ↔
      ∃ e : V ≃ₗᵢ[𝕜] W, ContinuousLinearEquiv.congr e.toContinuousLinearEquiv π = ρ :=
  Iff.rfl

/-- Unitary equivalence is the existence of a linear isometry equivalence intertwining the two
representations. -/
theorem unitarilyEquivalent_iff :
    π.UnitarilyEquivalent ρ ↔ ∃ e : V ≃ₗᵢ[𝕜] W, ∀ g v, e (π g v) = ρ g (e v) := by
  refine exists_congr fun e ↦ ⟨?_, fun he ↦ ?_⟩
  · rintro rfl g v
    simp
  · refine DFunLike.ext _ _ fun g ↦ ContinuousLinearMap.ext fun w ↦ ?_
    simp [he]

namespace UnitarilyEquivalent

/-- Unitary equivalence is reflexive. -/
@[refl]
protected theorem refl (π : ContRepresentation 𝕜 G V) : π.UnitarilyEquivalent π :=
  ⟨LinearIsometryEquiv.refl 𝕜 V, by simp⟩

/-- Unitary equivalence is symmetric. -/
@[symm]
protected theorem symm (h : π.UnitarilyEquivalent ρ) : ρ.UnitarilyEquivalent π := by
  obtain ⟨e, he⟩ := unitarilyEquivalent_iff.1 h
  exact unitarilyEquivalent_iff.2 ⟨e.symm, fun g w ↦ e.injective (by simp [he])⟩

/-- Unitary equivalence is transitive. -/
@[trans]
protected theorem trans (h : π.UnitarilyEquivalent ρ) (h' : ρ.UnitarilyEquivalent σ) :
    π.UnitarilyEquivalent σ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact ⟨e.trans f, by
    rw [← hf, ← he, ContinuousLinearEquiv.congr_congr,
      LinearIsometryEquiv.toContinuousLinearEquiv_trans]⟩

/-- Unitary equivalence is a symmetric relation. -/
protected theorem comm : π.UnitarilyEquivalent ρ ↔ ρ.UnitarilyEquivalent π :=
  ⟨.symm, .symm⟩

/-- Unitarily equivalent representations are equivalent as continuous representations. -/
theorem nonempty_equiv (h : π.UnitarilyEquivalent ρ) : Nonempty (π.Equiv ρ) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨π.congrEquiv e.toContinuousLinearEquiv⟩

/-- **Multiplicities are invariant**: a representation `τ` has the same multiplicity, the dimension
of the space of continuous intertwining maps from `τ`, in unitarily equivalent representations. -/
theorem finrank_contIntertwiningMap_eq {U : Type*} [AddCommGroup U] [TopologicalSpace U]
    [IsTopologicalAddGroup U] [Module 𝕜 U] (h : π.UnitarilyEquivalent ρ)
    (τ : ContRepresentation 𝕜 G U) :
    Module.finrank 𝕜 (τ →ⁱL π) = Module.finrank 𝕜 (τ →ⁱL ρ) := by
  obtain ⟨e⟩ := h.nonempty_equiv
  exact LinearEquiv.finrank_eq
    { toFun T := e.toContIntertwiningMap.comp T
      invFun T := e.symm.toContIntertwiningMap.comp T
      map_add' _ _ := ContIntertwiningMap.comp_add _ _ _
      map_smul' _ _ := ContIntertwiningMap.comp_smul _ _ _
      left_inv T := DFunLike.ext _ _ fun v ↦ e.symm_apply_apply (T v)
      right_inv T := DFunLike.ext _ _ fun v ↦ e.apply_symm_apply (T v) }

/-- Unitary equivalence is preserved by restriction along a monoid homomorphism. -/
theorem restrict {H : Type*} [Monoid H] (h : π.UnitarilyEquivalent ρ) (φ : H →* G) :
    (π.restrict φ).UnitarilyEquivalent (ρ.restrict φ) := by
  obtain ⟨e, he⟩ := unitarilyEquivalent_iff.1 h
  exact unitarilyEquivalent_iff.2 ⟨e, fun g ↦ by simpa using he (φ g)⟩

/-- Unitarily equivalent representations are unitary simultaneously. -/
theorem isUnitary_iff (h : π.UnitarilyEquivalent ρ) : π.IsUnitary ↔ ρ.IsUnitary := by
  obtain ⟨e, he⟩ := unitarilyEquivalent_iff.1 h
  obtain ⟨f, hf⟩ := unitarilyEquivalent_iff.1 h.symm
  exact ⟨fun hπ ↦ hπ.of_linearIsometryEquiv_apply_eq e he,
    fun hρ ↦ hρ.of_linearIsometryEquiv_apply_eq f hf⟩

/-- If every orbit map `g ↦ π g v` is continuous and `π` is unitarily equivalent to `ρ`, then
every orbit map `g ↦ ρ g w` is continuous. -/
theorem continuous_apply [TopologicalSpace G] (h : π.UnitarilyEquivalent ρ)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (w : W) : Continuous fun g ↦ ρ g w := by
  obtain ⟨e, rfl⟩ := h
  exact (π.congrEquiv e.toContinuousLinearEquiv).continuous_apply hπ w

/-- Unitarily equivalent representations are strongly continuous simultaneously: every orbit map
of one is continuous exactly when every orbit map of the other is. -/
theorem continuous_apply_iff [TopologicalSpace G] (h : π.UnitarilyEquivalent ρ) :
    (∀ v, Continuous fun g ↦ π g v) ↔ ∀ w, Continuous fun g ↦ ρ g w :=
  ⟨h.continuous_apply, h.symm.continuous_apply⟩

/-- Unitarily equivalent representations are topologically irreducible simultaneously. -/
theorem isTopologicallyIrreducible_iff (h : π.UnitarilyEquivalent ρ) :
    π.IsTopologicallyIrreducible ↔ ρ.IsTopologicallyIrreducible := by
  obtain ⟨e, rfl⟩ := h
  exact (π.congrEquiv e.toContinuousLinearEquiv).isTopologicallyIrreducible_iff

/-- **Unitary equivalence preserves coefficients.** Every coefficient `g ↦ ⟪v, π g v⟫` of a
representation is the coefficient of a vector of the same norm in every unitarily equivalent
representation. -/
theorem exists_norm_eq_and_inner_eq (h : π.UnitarilyEquivalent ρ) (v : V) :
    ∃ w : W, ‖w‖ = ‖v‖ ∧ ∀ g, ⟪w, ρ g w⟫_𝕜 = ⟪v, π g v⟫_𝕜 := by
  obtain ⟨e, he⟩ := unitarilyEquivalent_iff.1 h
  exact ⟨e v, e.norm_map v, fun g ↦ by rw [← he, e.inner_map_map]⟩

end UnitarilyEquivalent

end ContRepresentation
