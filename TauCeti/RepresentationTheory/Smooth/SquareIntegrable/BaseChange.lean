/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.SquareIntegrable.Unitary
import TauCeti.RepresentationTheory.BaseChange.MatrixCoefficients
import TauCeti.RepresentationTheory.CentralCharacter
import TauCeti.RepresentationTheory.Smooth.Admissible.IntertwiningMap
import TauCeti.RepresentationTheory.Smooth.BaseChange
import TauCeti.RepresentationTheory.Smooth.CentralCharacter.CompactQuotient
import TauCeti.RepresentationTheory.Smooth.Dual.BaseChange
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality

/-!
# Square-integrability and the complex embeddings of the coefficient field

Let `ρ` be a representation of a topological group `G` over a field `E`, for instance an algebraic
closure of `ℚ`, and let `Z` be a subgroup of `G`. For a field embedding `ι : E →+* ℂ`, the condition
`Representation.IsIotaSquareIntegrableMod ι ρ Z μ` is stated with the smooth linear forms of `ρ`
over `E`. This file shows that it says that the complex representation `ℂ ⊗[E, ι] ρ` is
square-integrable modulo `Z`, although this complex representation has more smooth linear forms.
More generally, extending the coefficient field along `φ` replaces the embedding `ι` by `ι ∘ φ`. The
representation is **absolutely square-integrable** if the condition holds for every `ι`.

If `ρ` is irreducible and `ι`-square-integrable, for a normal subgroup `Z` and a right-invariant
measure `μ` that is positive on open sets, then `ℂ ⊗[E, ι] ρ` carries a positive definite invariant
Hermitian form. This result and those on extensions of the coefficient field assume that the compact
open subgroups of `G` of pro-order invertible in `E` form a neighbourhood basis of `1`
(`TauCeti.HasCofinalUnitProOrder E G`). If `E` has a complex embedding, this holds for every locally
profinite group `G`.

If `G` is compact and `Z` is central, every irreducible smooth representation of `G` over an
algebraically closed field is absolutely square-integrable. In general the condition depends on `ι`,
as it does for the characters of the multiplicative group of a local field.

## Main definitions

* `Representation.IsAbsolutelySquareIntegrableMod ρ Z μ`: `ρ` is `ι`-square-integrable modulo `Z`
  for every `ι`.

## Main results

* `Representation.isIotaSquareIntegrableMod_baseChange_iff`,
  `Representation.isIotaSquareIntegrableMod_baseChangeAlong_iff`: extension of the coefficient
  field.
* `Representation.isIotaSquareIntegrableMod_id_baseChangeAlong_iff`: `ρ` is `ι`-square-integrable
  exactly when `ℂ ⊗[E, ι] ρ` is square-integrable.
* `exists_isInvariantSesqForm_baseChangeAlong_isPosSemidef_apply_self_ne_zero`, in the namespace
  `Representation.IsIotaSquareIntegrableMod`: the positive definite invariant Hermitian form on
  `ℂ ⊗[E, ι] ρ` for irreducible `ρ`.
* `Representation.IsIrreducible.isAbsolutelySquareIntegrableMod_of_compactSpace`: irreducible
  representations of compact groups.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300v1 (2023), §4.1, Definition 4.1.
-/

public section

open MeasureTheory Module TauCeti
open scoped ComplexOrder TensorProduct

namespace Representation

variable {E G V W : Type*} [Field E] [Group G] [AddCommGroup V] [Module E V] [AddCommGroup W]
  [Module E W] {ρ : Representation E G V} {σ : Representation E G W} {Z : Subgroup G}
  [TopologicalSpace G] [SeparatelyContinuousMul G] [MeasurableSpace G] {μ : Measure (G ⧸ Z)}

section BaseChange

variable [OpensMeasurableSpace (G ⧸ Z)] {L : Type*} [Field L]

/-- Square-integrability modulo `Z` of `L ⊗[E] ρ` at `ι`, for an extension of fields `L` of `E`, is
square-integrability of `ρ` at the restriction of `ι` to `E`, if the compact open subgroups of `G`
of pro-order invertible in `E` form a neighbourhood basis of `1`. The form for a homomorphism of
fields is `Representation.isIotaSquareIntegrableMod_baseChangeAlong_iff`. -/
theorem isIotaSquareIntegrableMod_baseChange_iff [Algebra E L] {ι : L →+* ℂ}
    (hG : HasCofinalUnitProOrder E G) :
    IsIotaSquareIntegrableMod ι (ρ.baseChange L) Z μ ↔
      IsIotaSquareIntegrableMod (ι.comp (algebraMap E L)) ρ Z μ := by
  have hω : HasIotaUnitaryCentralCharacter ι (ρ.baseChange L) Z.subtype ↔
      HasIotaUnitaryCentralCharacter (ι.comp (algebraMap E L)) ρ Z.subtype :=
    ρ.baseChangeEquivBaseChangeAlongAlgebraMap.hasIotaUnitaryCentralCharacter_iff.trans
      hasIotaUnitaryCentralCharacter_baseChangeAlong_iff
  -- The coefficient at the base change of `l` and `b ⊗ v` is `b` times the coefficient at `l`, `v`.
  have hcoeff (h : HasIotaUnitaryCentralCharacter ι (ρ.baseChange L) Z.subtype) (l : Dual E V)
      (b : L) (v : V) :
      h.normCoeffMod (l.baseChange L) (b ⊗ₜ v) = ‖ι b‖ • (hω.1 h).normCoeffMod l v := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H g => simp
  constructor
  · intro h
    refine ⟨(isAdmissible_baseChange_iff L ρ).1 h.toIsAdmissible,
      hω.1 h.hasIotaUnitaryCentralCharacter, fun {l} hl v ↦ ?_⟩
    simpa [hcoeff] using h.memLp (baseChange_mem_smoothVectors_dual L hl) (1 ⊗ₜ v)
  · intro h
    have := h.toIsAdmissible
    have h' := hω.2 h.hasIotaUnitaryCentralCharacter
    refine ⟨(isAdmissible_baseChange_iff L ρ).2 this, h', fun {l} hl x ↦ ?_⟩
    rw [← Subrepresentation.mem_toSubmodule, smoothVectors_dual_baseChange_eq_span L hG] at hl
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨l, hl, rfl⟩ := hl
      induction x with
      | tmul b v => rw [hcoeff]; exact (h.memLp hl v).const_smul _
      | add x y hx hy => exact h'.memLp_normCoeffMod_add_right hx hy
    | zero => simp
    | add l l' _ _ hl hl' => exact h'.memLp_normCoeffMod_add_left hl hl'
    | smul c l _ hl => rw [h'.normCoeffMod_smul_left]; exact hl.const_smul _

/-- **Square-integrability after an extension of the coefficient field.** For a homomorphism of
fields `φ : E →+* L`, the representation `L ⊗[E, φ] ρ` is square-integrable modulo `Z` at `ι`
exactly when `ρ` is so at `ι ∘ φ`. The compact open subgroups of `G` of pro-order invertible in `E`
are assumed to form a neighbourhood basis of `1`, as they do in every locally profinite group if `E`
has characteristic zero. -/
theorem isIotaSquareIntegrableMod_baseChangeAlong_iff {φ : E →+* L} {ι : L →+* ℂ}
    (hG : HasCofinalUnitProOrder E G) :
    IsIotaSquareIntegrableMod ι (ρ.baseChangeAlong φ) Z μ ↔
      IsIotaSquareIntegrableMod (ι.comp φ) ρ Z μ :=
  -- The structure homomorphism of the `E`-algebra `L` is `φ` by definition.
  letI := φ.toAlgebra
  (ρ.baseChangeEquivBaseChangeAlongAlgebraMap (B := L)).isIotaSquareIntegrableMod_iff.symm.trans
    (isIotaSquareIntegrableMod_baseChange_iff hG)

/-- **Square-integrability at an embedding.** The representation `ρ` is `ι`-square-integrable modulo
`Z` exactly when the complex representation `ℂ ⊗[E, ι] ρ` is square-integrable modulo `Z`, if the
compact open subgroups of `G` of pro-order invertible in `E` form a neighbourhood basis of `1`. -/
theorem isIotaSquareIntegrableMod_id_baseChangeAlong_iff {ι : E →+* ℂ}
    (hG : HasCofinalUnitProOrder E G) :
    IsIotaSquareIntegrableMod (RingHom.id ℂ) (ρ.baseChangeAlong ι) Z μ ↔
      IsIotaSquareIntegrableMod ι ρ Z μ := by
  rw [isIotaSquareIntegrableMod_baseChangeAlong_iff hG, RingHom.id_comp]

namespace IsIotaSquareIntegrableMod

/-- **Irreducible `ι`-square-integrable representations are unitary at `ι`.** Let `ρ` be an
irreducible representation over a field `E` which is `ι`-square-integrable modulo a normal subgroup
`Z`, for a right-invariant measure on `G ⧸ Z` that is positive on open sets. If the compact open
subgroups of `G` of pro-order invertible in `E` form a neighbourhood basis of `1`, then
`ℂ ⊗[E, ι] ρ` carries a positive definite invariant Hermitian form. The representation
`ℂ ⊗[E, ι] ρ` need not be irreducible: the form is the one attached to a nonzero smooth linear form
over `E`. -/
theorem exists_isInvariantSesqForm_baseChangeAlong_isPosSemidef_apply_self_ne_zero
    {ι : E →+* ℂ} [Z.Normal] [MeasurableMul G] [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
    [ρ.IsIrreducible]
    (h : IsIotaSquareIntegrableMod ι ρ Z μ) (hG : HasCofinalUnitProOrder E G) :
    ∃ H : TensorAlong ι V →ₗ⋆[ℂ] TensorAlong ι V →ₗ[ℂ] ℂ,
      IsInvariantSesqForm (ρ.baseChangeAlong ι) H ∧ H.IsPosSemidef ∧ ∀ v, v ≠ 0 → H v v ≠ 0 := by
  have := h.toIsSmooth
  have : Nontrivial V := IsIrreducible.nontrivial ‹_›
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨l, hl, hlv⟩ := ρ.exists_mem_smoothVectors_dual_apply_ne_zero hG hv
  have hl0 : l ≠ 0 := fun h0 ↦ hlv (by simp [h0])
  -- The structure homomorphism of the `E`-algebra `ℂ` is `ι` by definition.
  let := ι.toAlgebra
  let f : (ρ.baseChangeAlong ι).Equiv (ρ.baseChange ℂ) :=
    (ρ.baseChangeEquivBaseChangeAlongAlgebraMap (B := ℂ)).symm
  have hl' := f.toIntertwiningMap.dualMap_mem_smoothVectors (baseChange_mem_smoothVectors_dual ℂ hl)
  have h' := (isIotaSquareIntegrableMod_id_baseChangeAlong_iff hG).2 h
  refine ⟨h'.coeffForm hl', h'.isInvariantSesqForm_coeffForm _, h'.isPosSemidef_coeffForm _,
    fun x hx h0 ↦ hx ?_⟩
  rw [IsIotaSquareIntegrableMod.coeffForm_apply_self_eq_zero_iff] at h0
  have hfx : f.toIntertwiningMap x = 0 :=
    eq_zero_of_matrixCoefficient_baseChange_eq_zero ℂ
      (fun _ ↦ IsIrreducible.eq_zero_of_matrixCoefficient_eq_zero (ρ := ρ) hl0) <| by
        rwa [← IntertwiningMap.matrixCoefficient_dualMap]
  exact f.injective (hfx.trans (map_zero f.toIntertwiningMap).symm)

end IsIotaSquareIntegrableMod

end BaseChange

/-! ### Square-integrability at every embedding -/

/-- A representation `ρ` of `G` over a field `E` is **absolutely square-integrable modulo `Z`** if
it is `ι`-square-integrable modulo `Z` for every field embedding `ι : E →+* ℂ`. -/
def IsAbsolutelySquareIntegrableMod (ρ : Representation E G V) (Z : Subgroup G)
    (μ : Measure (G ⧸ Z)) : Prop :=
  ∀ ι : E →+* ℂ, IsIotaSquareIntegrableMod ι ρ Z μ

/-- Unfolding of `Representation.IsAbsolutelySquareIntegrableMod`. -/
theorem isAbsolutelySquareIntegrableMod_def :
    IsAbsolutelySquareIntegrableMod ρ Z μ ↔ ∀ ι : E →+* ℂ, IsIotaSquareIntegrableMod ι ρ Z μ :=
  .rfl

/-- Equivalent representations are absolutely square-integrable together. -/
theorem Equiv.isAbsolutelySquareIntegrableMod_iff (e : ρ.Equiv σ) :
    IsAbsolutelySquareIntegrableMod ρ Z μ ↔ IsAbsolutelySquareIntegrableMod σ Z μ :=
  forall_congr' fun _ ↦ e.isIotaSquareIntegrableMod_iff

/-- Absolute square-integrability is preserved by an extension of the coefficient field, if the
compact open subgroups of `G` of pro-order invertible in `E` form a neighbourhood basis of `1`. -/
theorem IsAbsolutelySquareIntegrableMod.baseChangeAlong [OpensMeasurableSpace (G ⧸ Z)] {L : Type*}
    [Field L] (h : IsAbsolutelySquareIntegrableMod ρ Z μ) (hG : HasCofinalUnitProOrder E G)
    (φ : E →+* L) : IsAbsolutelySquareIntegrableMod (ρ.baseChangeAlong φ) Z μ :=
  fun ι ↦ (isIotaSquareIntegrableMod_baseChangeAlong_iff hG).2 (h (ι.comp φ))

section Compact

variable [CompactSpace G] [OpensMeasurableSpace (G ⧸ Z)] [IsFiniteMeasureOnCompacts μ]

/-- **Compact groups.** An admissible representation of a compact group in which `Z` acts through a
character is absolutely square-integrable modulo `Z`, for a measure that is finite on compact
sets. -/
theorem isAbsolutelySquareIntegrableMod_of_compactSpace [IsAdmissible ρ] {ω : Z →* Eˣ}
    (hω : ∀ (z : Z) v, ρ z v = (ω z : E) • v) : IsAbsolutelySquareIntegrableMod ρ Z μ := fun _ ↦
  have : CompactSpace (G ⧸ Z) := Quotient.compactSpace
  isIotaSquareIntegrableMod_iff_of_compactSpace.2
    ⟨‹_›, hasIotaUnitaryCentralCharacter_of_compactSpace hω⟩

/-- **Irreducible representations of compact groups.** Over an algebraically closed field, every
irreducible smooth representation of a compact group is absolutely square-integrable modulo every
central subgroup, for a measure that is finite on compact sets. This applies to the
group of points of an anisotropic reductive group over a nonarchimedean local field. -/
theorem IsIrreducible.isAbsolutelySquareIntegrableMod_of_compactSpace [IsAlgClosed E] [IsSmooth ρ]
    (hρ : ρ.IsIrreducible) (hZ : Z ≤ Subgroup.center G) :
    IsAbsolutelySquareIntegrableMod ρ Z μ := by
  have : CompactSpace (G ⧸ (⊥ : Subgroup G)) := Quotient.compactSpace
  have : FiniteDimensional E V :=
    hρ.finiteDimensional_of_forall_exists_apply_eq_smul (Z := ⊥) fun z hz ↦
      ⟨1, fun w ↦ by simp [Subgroup.mem_bot.1 hz]⟩
  have hs := hρ.algebraMap_intertwiningMap_bijective_of_isAdmissible (ρ := ρ)
    ⟨⊤, isCompact_univ⟩
  exact Representation.isAbsolutelySquareIntegrableMod_of_compactSpace
    (ω := (ρ.centralCharacterOfBijectiveAlgebraMap hs).comp (Subgroup.inclusion hZ))
    fun z v ↦ apply_eq_centralCharacterOfBijectiveAlgebraMap_smul hs (Subgroup.inclusion hZ z) v

end Compact

end Representation
