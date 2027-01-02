/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.RepresentationTheory.Smooth.Character
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GeneralLinear
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.FinTwo
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.RepresentationTheory.Smooth.CompactInduction
import TauCeti.RepresentationTheory.Smooth.Induction.Spherical

/-!
# The normalized smooth principal series of `GL₂` over a local field

Let `F` be a nonarchimedean local field with residue field of order `q`, let `A` be a commutative
semiring and `r` a unit of `A`. For characters `χ₁`, `χ₂` of `Fˣ` with values in `Aˣ`, the
**principal series** `I(χ₁, χ₂)` consists of the smooth functions `φ : GL₂(F) → A` with

`φ(!![a, b; 0, d] g) = χ₁(a) χ₂(d) r ^ (v(d) - v(a)) φ(g)`,

and `GL₂(F)` acts by right translation. For `A = ℂ` and `r = √q` the factor `r ^ (v(d) - v(a))` is
`|a/d|^{1/2}`, the positive square root of the modulus character of the Borel subgroup, and
`I(χ₁, χ₂)` is the usual normalized induction of `χ₁ ⊗ χ₂`. For the other square root `r = -√q` the
factor is `ε(a) ε(d) |a/d|^{1/2}`, where `ε` is the unramified character of `Fˣ` with the value `-1`
at the uniformizers, and `I(χ₁, χ₂)` is the usual normalized induction of `ε χ₁ ⊗ ε χ₂`.

The definition is for `A` and `F` in arbitrary universes. For a ring `A` in the universe of `F`,
`TauCeti.gl2SmoothPrincipalSeriesIso` identifies `I(χ₁, χ₂)` with the value of the functor
`TauCeti.SmoothRep.normalizedParabolicIndGL` at the character `χ₁ ⊗ χ₂` of the diagonal torus.

## Main definitions

* `TauCeti.gl2InducingChar`: the character `!![a, b; 0, d] ↦ χ₁(a) χ₂(d) r ^ (v(d) - v(a))`.
* `TauCeti.GL2SmoothPrincipalSeriesSpace` and `TauCeti.gl2SmoothPrincipalSeries`: the principal
  series, as a module and as a representation.
* `TauCeti.gl2SmoothPrincipalSeriesMk`: the vector given by a smooth function with the covariance
  under the Borel subgroup.
* `TauCeti.gl2SmoothPrincipalSeriesOfDet`: the vector `η ∘ det` of `I(η |·|^{-1/2}, η |·|^{1/2})`,
  which spans a stable line.
* `TauCeti.gl2SmoothPrincipalSeriesIso`: the comparison with normalized parabolic induction.

## Main results

* `TauCeti.mem_coindV_gl2InducingChar_iff`: the functions coinduced from the inducing character are
  those with the covariance under the Borel subgroup in terms of matrix entries, and
  `TauCeti.gl2SmoothPrincipalSeries_val_val_mk_mul` is this covariance for a vector of `I(χ₁, χ₂)`.
* `TauCeti.gl2SmoothPrincipalSeries_scalar_apply`: the central character of `I(χ₁, χ₂)` is `χ₁ χ₂`.
* `TauCeti.existsUnique_gl2SmoothPrincipalSeries_spherical`: for unramified `χ₁` and `χ₂` there is
  exactly one vector of `I(χ₁, χ₂)` fixed by `GL₂(𝒪[F])` with a given value at `1`.
* `TauCeti.unitFiltration_zero_le_ker_of_gl2SmoothPrincipalSeries_spherical`: conversely, if
  `A` is a domain and `I(χ₁, χ₂)` has a nonzero vector fixed by `GL₂(𝒪[F])`, then `χ₁` and `χ₂` are
  unramified.

## References

* D. Bump, *Automorphic Forms and Representations*, Cambridge Studies in Advanced Mathematics 55,
  Cambridge University Press, 1997, §§4.5–4.6.
* C. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.
-/

public section

noncomputable section

open HeckeRing.GLn Representation ValuativeRel
open scoped MatrixGroups

namespace TauCeti

/-! ### The inducing character -/

section InducingCharacter

variable {A F : Type*} [CommMonoid A] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The character `!![a, b; 0, d] ↦ χ₁(a) χ₂(d) r ^ (v(d) - v(a))` of the Borel subgroup of
`GL₂(F)`: the product of `χ₁ ⊗ χ₂` on the diagonal and the modulus character for the unit `r`. -/
def gl2InducingChar (r : Aˣ) (χ₁ χ₂ : Fˣ →* Aˣ) : GL2Borel F →* Aˣ :=
  GL2Borel.linearChar χ₁ χ₂ * (blockModulusChar F (id : Fin 2 → Fin 2) r).comp
    (Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id))

variable {r : Aˣ} {χ₁ χ₂ : Fˣ →* Aˣ}

/-- The inducing character in terms of the diagonal entries and the modulus character. -/
theorem gl2InducingChar_apply (p : GL2Borel F) :
    gl2InducingChar r χ₁ χ₂ p = χ₁ (GL2Borel.diag p).1 * χ₂ (GL2Borel.diag p).2 *
      blockModulusChar F (id : Fin 2 → Fin 2) r
        (Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) p) := by
  rw [gl2InducingChar, mul_apply, GL2Borel.linearChar_apply, MonoidHom.comp_apply]

/-- The inducing character in terms of matrix entries. -/
@[simp]
theorem gl2InducingChar_mk (a d : Fˣ) (b : F) :
    gl2InducingChar r χ₁ χ₂ ⟨GL2Borel.mk a d b, GL2Borel.mk_mem a d b⟩ =
      χ₁ a * χ₂ d * r ^ ((normalizedValuation F d).toAdd - (normalizedValuation F a).toAdd) := by
  have h : UpperTriangularGroup.diag ⟨GL2Borel.mk a d b, GL2Borel.mk_mem a d b⟩ = ![a, d] := by
    have := GL2Borel.diag_mk a d b
    rw [GL2Borel.diag_eq, Prod.mk.injEq] at this
    ext i
    fin_cases i <;> simp [this]
  have h' : (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p ↦ p.1 < p.2) = {(0, 1)} := by
    decide
  rw [gl2InducingChar_apply, Units.blockModulusChar_id, GL2Borel.diag_mk, h,
    borelModulusChar_apply, h', Finset.prod_singleton]
  simp [zpow_sub, mul_comm]

/-- The inducing character is smooth if `χ₁` and `χ₂` are. -/
theorem isSmoothCharacter_gl2InducingChar (h₁ : IsSmoothCharacter χ₁) (h₂ : IsSmoothCharacter χ₂) :
    IsSmoothCharacter (gl2InducingChar r χ₁ χ₂) :=
  (GL2Borel.isSmoothCharacter_linearChar h₁ h₂).mul
    ((Units.isSmoothCharacter_blockModulusChar r).comp (continuous_subtypeVal.subtype_mk _))

/-- If `χ₁` and `χ₂` are unramified, then the inducing character is trivial on the upper triangular
matrices in `GL₂(𝒪[F])`. -/
theorem gl2InducingChar_eq_one_of_mem_integralGL (h₁ : unitFiltration F 0 ≤ χ₁.ker)
    (h₂ : unitFiltration F 0 ≤ χ₂.ker) {p : GL2Borel F}
    (hp : (p : GL (Fin 2) F) ∈ integralGL 𝒪[F] F (Fin 2)) : gl2InducingChar r χ₁ χ₂ p = 1 := by
  obtain ⟨p, hpB⟩ := p
  obtain ⟨a, d, b, rfl⟩ := GL2Borel.mem_iff_exists_mk.1 hpB
  have ha : valuation F (a : F) = 1 := by
    simpa using
      map_apply_self_eq_one_of_mem_upperTriangularGroup_of_mem_integralGL_integer hpB hp 0
  have hd : valuation F (d : F) = 1 := by
    simpa using
      map_apply_self_eq_one_of_mem_upperTriangularGroup_of_mem_integralGL_integer hpB hp 1
  rw [gl2InducingChar_mk, h₁ ((mem_unitFiltration_zero a).2 ha),
    h₂ ((mem_unitFiltration_zero d).2 hd), (normalizedValuation_eq_one_iff a).2 ha,
    (normalizedValuation_eq_one_iff d).2 hd]
  simp

end InducingCharacter

/-! ### The principal series -/

variable {A F : Type*} [CommSemiring A] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : Aˣ} {χ₁ χ₂ : Fˣ →* Aˣ}

/-- A function on `GL₂(F)` is coinduced from the inducing character exactly when
`f(!![a, b; 0, d] g) = χ₁(a) χ₂(d) r ^ (v(d) - v(a)) f(g)`. -/
theorem mem_coindV_gl2InducingChar_iff {f : GL (Fin 2) F → A} :
    f ∈ coindV (GL2Borel F).subtype (ofLinearCharacter (gl2InducingChar r χ₁ χ₂)) ↔
      ∀ (a d : Fˣ) (b : F) (g : GL (Fin 2) F), f (GL2Borel.mk a d b * g) = ((χ₁ a * χ₂ d *
        r ^ ((normalizedValuation F d).toAdd - (normalizedValuation F a).toAdd) : Aˣ) : A) *
          f g := by
  rw [mem_coindV]
  refine ⟨fun h a d b g ↦ ?_, fun h p g ↦ ?_⟩
  · simpa only [ofLinearCharacter_apply, gl2InducingChar_mk, Subgroup.subtype_apply] using
      h ⟨GL2Borel.mk a d b, GL2Borel.mk_mem a d b⟩ g
  · obtain ⟨p, hp⟩ := p
    obtain ⟨a, d, b, rfl⟩ := GL2Borel.mem_iff_exists_mk.1 hp
    simpa only [ofLinearCharacter_apply, gl2InducingChar_mk, Subgroup.subtype_apply] using h a d b g

variable (r χ₁ χ₂) in
/-- The space of the principal series `I(χ₁, χ₂)`: the smooth functions `φ` on `GL₂(F)` with
`φ(p g) = η(p) φ(g)` for `p` upper triangular, where `η` is `TauCeti.gl2InducingChar r χ₁ χ₂`. The
function underlying `φ` is `φ.val.val`. -/
abbrev GL2SmoothPrincipalSeriesSpace : Type _ :=
  ((ofLinearCharacter (gl2InducingChar r χ₁ χ₂)).coind
    (GL2Borel F).subtype).smoothVectors.toSubmodule

variable (r χ₁ χ₂) in
/-- **The normalized principal series** `I(χ₁, χ₂)` of `GL₂(F)`: the action of `GL₂(F)` on
`TauCeti.GL2SmoothPrincipalSeriesSpace r χ₁ χ₂` by right translation. The normalization is the usual
one if `r` is the positive square root of the order of the residue field. The negative square root
twists `χ₁` and `χ₂` by the unramified character with the value `-1` at the uniformizers. -/
abbrev gl2SmoothPrincipalSeries : Representation A (GL (Fin 2) F)
    (GL2SmoothPrincipalSeriesSpace r χ₁ χ₂) :=
  ((ofLinearCharacter (gl2InducingChar r χ₁ χ₂)).coind
    (GL2Borel F).subtype).smoothVectors.toRepresentation

/-- The group acts on the principal series by right translation. -/
theorem gl2SmoothPrincipalSeries_apply_val_val (g : GL (Fin 2) F)
    (φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂) (x : GL (Fin 2) F) :
    (gl2SmoothPrincipalSeries r χ₁ χ₂ g φ).val.val x = φ.val.val (x * g) := by
  simp

/-- The covariance of a vector of the principal series:
`φ(!![a, b; 0, d] g) = χ₁(a) χ₂(d) r ^ (v(d) - v(a)) φ(g)`. -/
theorem gl2SmoothPrincipalSeries_val_val_mk_mul (φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂)
    (a d : Fˣ) (b : F) (g : GL (Fin 2) F) :
    φ.val.val (GL2Borel.mk a d b * g) = ((χ₁ a * χ₂ d *
      r ^ ((normalizedValuation F d).toAdd - (normalizedValuation F a).toAdd) : Aˣ) : A) *
        φ.val.val g :=
  mem_coindV_gl2InducingChar_iff.1 φ.val.property a d b g

/-- **The central character of the principal series `I(χ₁, χ₂)` is `χ₁ χ₂`.** -/
theorem gl2SmoothPrincipalSeries_scalar_apply (z : Fˣ) (φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂) :
    gl2SmoothPrincipalSeries r χ₁ χ₂ (Matrix.GeneralLinearGroup.scalar (Fin 2) z) φ =
      ((χ₁ z * χ₂ z : Aˣ) : A) • φ := by
  have hz : Matrix.GeneralLinearGroup.scalar (Fin 2) z = GL2Borel.mk z z 0 :=
    Matrix.GeneralLinearGroup.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
  rw [gl2SmoothPrincipalSeries_apply_val_val, ← Matrix.GeneralLinearGroup.scalar_commute, hz,
    gl2SmoothPrincipalSeries_val_val_mk_mul, sub_self, zpow_zero, mul_one]
  simp

/-- **Construction of vectors of the principal series.** A function `f` on `GL₂(F)` with
`f(!![a, b; 0, d] g) = χ₁(a) χ₂(d) r ^ (v(d) - v(a)) f(g)` which is right invariant under an open
subgroup is a vector of `I(χ₁, χ₂)`. -/
def gl2SmoothPrincipalSeriesMk (f : GL (Fin 2) F → A)
    (hf : ∀ (a d : Fˣ) (b : F) (g : GL (Fin 2) F), f (GL2Borel.mk a d b * g) = ((χ₁ a * χ₂ d *
      r ^ ((normalizedValuation F d).toAdd - (normalizedValuation F a).toAdd) : Aˣ) : A) * f g)
    (hf' : IsOpen (rightTranslationStabilizer f : Set (GL (Fin 2) F))) :
    GL2SmoothPrincipalSeriesSpace r χ₁ χ₂ :=
  ⟨⟨f, mem_coindV_gl2InducingChar_iff.2 hf⟩,
    Subrepresentation.mem_toSubmodule.2 (mem_smoothVectors_coind_iff.2 hf')⟩

/-- The function underlying `gl2SmoothPrincipalSeriesMk f hf hf'` is `f`. -/
@[simp]
theorem gl2SmoothPrincipalSeriesMk_val_val (f : GL (Fin 2) F → A)
    (hf : ∀ (a d : Fˣ) (b : F) (g : GL (Fin 2) F), f (GL2Borel.mk a d b * g) = ((χ₁ a * χ₂ d *
      r ^ ((normalizedValuation F d).toAdd - (normalizedValuation F a).toAdd) : Aˣ) : A) * f g)
    (hf' : IsOpen (rightTranslationStabilizer f : Set (GL (Fin 2) F))) :
    (gl2SmoothPrincipalSeriesMk f hf hf').val.val = f :=
  (rfl)

/-- A vector of the principal series is right invariant under an open subgroup. -/
theorem isOpen_rightTranslationStabilizer_gl2SmoothPrincipalSeries
    (φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂) :
    IsOpen (rightTranslationStabilizer φ.val.val : Set (GL (Fin 2) F)) :=
  mem_smoothVectors_coind_iff.1 (Subrepresentation.mem_toSubmodule.1 φ.property)

/-- The vectors of the principal series are locally constant functions. -/
theorem isLocallyConstant_gl2SmoothPrincipalSeries
    (φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂) : IsLocallyConstant φ.val.val :=
  isLocallyConstant_of_isOpen_rightTranslationStabilizer
    (isOpen_rightTranslationStabilizer_gl2SmoothPrincipalSeries φ)

/-! ### The line of a character of the determinant -/

section OfDet

variable {η : Fˣ →* Aˣ} (hη : IsSmoothCharacter η)
  (h₁ : ∀ a, χ₁ a = η a * r ^ (normalizedValuation F a).toAdd)
  (h₂ : ∀ d, χ₂ d = η d * (r ^ (normalizedValuation F d).toAdd)⁻¹)

/-- **The function `η ∘ det` as a vector of the principal series** `I(χ₁, χ₂)`, for a smooth
character `η` with `χ₁(a) = η(a) r ^ v(a)` and `χ₂(d) = η(d) r ^ (-v(d))`. For `A = ℂ` and `r = √q`
these are the characters `χ₁ = η |·|^{-1/2}` and `χ₂ = η |·|^{1/2}`. -/
def gl2SmoothPrincipalSeriesOfDet : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂ :=
  gl2SmoothPrincipalSeriesMk (fun g ↦ (η (Matrix.GeneralLinearGroup.det g) : A))
    (fun a d b g ↦ by
      rw [map_mul, GL2Borel.det_mk, map_mul, map_mul, Units.val_mul, h₁, h₂, zpow_sub]
      congr 2
      rw [mul_assoc (η a * _), mul_assoc (η d), inv_mul_cancel_left, mul_mul_mul_comm,
        mul_inv_cancel, mul_one])
    (Subgroup.isOpen_mono (fun k hk ↦ mem_rightTranslationStabilizer.2 fun x ↦ by
      rw [map_mul, map_mul, ← MonoidHom.comp_apply η _ k, MonoidHom.mem_ker.1 hk, mul_one])
      (isSmoothCharacter_iff.1 (hη.comp Matrix.GeneralLinearGroup.continuous_det)))

/-- The value of `gl2SmoothPrincipalSeriesOfDet hη h₁ h₂` at `g` is `η (det g)`. -/
@[simp]
theorem gl2SmoothPrincipalSeriesOfDet_val_val (g : GL (Fin 2) F) :
    (gl2SmoothPrincipalSeriesOfDet hη h₁ h₂).val.val g =
      (η (Matrix.GeneralLinearGroup.det g) : A) := by
  rw [gl2SmoothPrincipalSeriesOfDet, gl2SmoothPrincipalSeriesMk_val_val]

/-- The vector `η ∘ det` is not zero. -/
theorem gl2SmoothPrincipalSeriesOfDet_ne_zero [Nontrivial A] :
    gl2SmoothPrincipalSeriesOfDet hη h₁ h₂ ≠ 0 := fun h ↦
  (η (Matrix.GeneralLinearGroup.det 1)).ne_zero <| by
    rw [← gl2SmoothPrincipalSeriesOfDet_val_val hη h₁ h₂, h]
    simp

/-- **The vector `η ∘ det` spans a stable line**, on which `GL₂(F)` acts by `η ∘ det`. -/
theorem gl2SmoothPrincipalSeries_apply_ofDet (g : GL (Fin 2) F) :
    gl2SmoothPrincipalSeries r χ₁ χ₂ g (gl2SmoothPrincipalSeriesOfDet hη h₁ h₂) =
      (η (Matrix.GeneralLinearGroup.det g) : A) • gl2SmoothPrincipalSeriesOfDet hη h₁ h₂ := by
  refine Subtype.ext (Subtype.ext (funext fun x ↦ ?_))
  rw [gl2SmoothPrincipalSeries_apply_val_val, gl2SmoothPrincipalSeriesOfDet_val_val, map_mul,
    map_mul, mul_comm, Units.val_mul, ← gl2SmoothPrincipalSeriesOfDet_val_val hη h₁ h₂ x]
  simp

end OfDet

/-! ### The spherical vector -/

/-- **The spherical vector of an unramified principal series.** If `χ₁` and `χ₂` are trivial on
`𝒪[F]ˣ`, then for every `a` there is exactly one vector of `I(χ₁, χ₂)` which is fixed by `GL₂(𝒪[F])`
and has the value `a` at `1`. -/
theorem existsUnique_gl2SmoothPrincipalSeries_spherical (h₁ : unitFiltration F 0 ≤ χ₁.ker)
    (h₂ : unitFiltration F 0 ≤ χ₂.ker) (a : A) :
    ∃! φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂,
      integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ ∧
        φ.val.val 1 = a :=
  existsUnique_smoothVectors_coind_le_stabilizer_val_one_eq _
    exists_mem_upperTriangularGroup_mul_mem_integralGL
    (isOpen_integralGL_integer F (Fin 2)) fun p hp ↦ by
      simp [gl2InducingChar_eq_one_of_mem_integralGL h₁ h₂ hp]

/-- A vector of the principal series fixed by `GL₂(𝒪[F])` is determined by its value at `1`. This
holds for all `χ₁` and `χ₂`. -/
theorem gl2SmoothPrincipalSeries_ext_of_spherical {φ φ' : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂}
    (hφ : integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ)
    (hφ' : integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ')
    (h : φ.val.val 1 = φ'.val.val 1) : φ = φ' := by
  rw [Subrepresentation.stabilizer_toRepresentation] at hφ hφ'
  exact Subtype.ext
    (coindV_eq_of_val_one_eq _ exists_mem_upperTriangularGroup_mul_mem_integralGL hφ hφ' h)

/-- A vector of the principal series fixed by `GL₂(𝒪[F])` takes the same value on `GL₂(𝒪[F])` as at
`1`. -/
theorem gl2SmoothPrincipalSeries_val_val_eq_of_mem_integralGL
    {φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂}
    (hφ : integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ)
    {k : GL (Fin 2) F} (hk : k ∈ integralGL 𝒪[F] F (Fin 2)) : φ.val.val k = φ.val.val 1 := by
  rw [Subrepresentation.stabilizer_toRepresentation] at hφ
  simpa using coindV_val_mul_of_le_stabilizer _ hφ 1 hk

/-- If `φ` is a vector of the principal series fixed by `GL₂(𝒪[F])`, then `χ₁(a) χ₂(d)` fixes `φ(1)`
for all `a, d ∈ 𝒪[F]ˣ`. -/
theorem gl2SmoothPrincipalSeries_mul_val_val_one_of_spherical
    {φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂}
    (hφ : integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ) {a d : Fˣ}
    (ha : a ∈ unitFiltration F 0) (hd : d ∈ unitFiltration F 0) :
    ((χ₁ a * χ₂ d : Aˣ) : A) * φ.val.val 1 = φ.val.val 1 := by
  rw [mem_unitFiltration_zero] at ha hd
  have hk : GL2Borel.mk a d 0 ∈ integralGL 𝒪[F] F (Fin 2) := by
    rw [← GL2Borel.coe_torusHom (a, d), GL2Borel.coe_torusHom_eq_diagonal]
    exact diagGL_mem_integralGL_integer_iff.2 (Fin.forall_fin_two.2 ⟨ha, hd⟩)
  rw [Subrepresentation.stabilizer_toRepresentation] at hφ
  have h := coindV_apply_val_of_le_stabilizer _ hφ 1
    (h := ⟨GL2Borel.mk a d 0, GL2Borel.mk_mem a d 0⟩) (by simpa using hk)
  rw [ofLinearCharacter_apply, gl2InducingChar_mk, (normalizedValuation_eq_one_iff a).2 ha,
    (normalizedValuation_eq_one_iff d).2 hd] at h
  simpa using h

/-- **A principal series with a nonzero spherical vector is unramified.** If `I(χ₁, χ₂)` has a
nonzero vector fixed by `GL₂(𝒪[F])` and nonzero elements of `A` can be cancelled, as in a domain,
then `χ₁` and `χ₂` are trivial on `𝒪[F]ˣ`. This is the converse of
`TauCeti.existsUnique_gl2SmoothPrincipalSeries_spherical`. -/
theorem unitFiltration_zero_le_ker_of_gl2SmoothPrincipalSeries_spherical [IsRightCancelMulZero A]
    {φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂}
    (hφ : integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ)
    (h : φ ≠ 0) : unitFiltration F 0 ≤ χ₁.ker ∧ unitFiltration F 0 ≤ χ₂.ker := by
  have h1 : φ.val.val 1 ≠ 0 := fun h1 ↦ h <|
    gl2SmoothPrincipalSeries_ext_of_spherical hφ (fun k _ ↦ mem_stabilizer.2 (map_zero _))
      (by simpa using h1)
  have key {a d : Fˣ} (ha : a ∈ unitFiltration F 0) (hd : d ∈ unitFiltration F 0) :
      χ₁ a * χ₂ d = 1 :=
    Units.val_eq_one.1 <| (mul_eq_right₀ h1).1 <|
      gl2SmoothPrincipalSeries_mul_val_val_one_of_spherical hφ ha hd
  exact ⟨fun u hu ↦ by simpa using key hu (one_mem _), fun u hu ↦ by simpa using key (one_mem _) hu⟩

/-! ### Comparison with normalized parabolic induction -/

section LeviCharacter

variable {A : Type*} [CommMonoid A]

/-- The character `χ₁ ⊗ χ₂` of the diagonal torus of `GL₂(F)`, written as the Levi subgroup of the
upper triangular Borel subgroup. -/
def gl2LeviChar {F : Type*} [CommRing F] (χ₁ χ₂ : Fˣ →* Aˣ) :
    leviSubgroup (id : Fin 2 → Fin 2) F →* Aˣ :=
  (GL2Borel.linearChar χ₁ χ₂).comp <| Subgroup.inclusion <|
    leviSubgroup_le_blockTriangularGroup.trans
      (blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id).le

/-- The character `χ₁ ⊗ χ₂` is smooth if `χ₁` and `χ₂` are. -/
theorem isSmoothCharacter_gl2LeviChar {F : Type*} [CommRing F] [TopologicalSpace F]
    [IsTopologicalRing F] {χ₁ χ₂ : Fˣ →* Aˣ} (h₁ : IsSmoothCharacter χ₁)
    (h₂ : IsSmoothCharacter χ₂) :
    IsSmoothCharacter (gl2LeviChar χ₁ χ₂) :=
  (GL2Borel.isSmoothCharacter_linearChar h₁ h₂).comp (continuous_subtypeVal.subtype_mk _)

/-- The inverse of `χ₁ ⊗ χ₂` is `χ₁⁻¹ ⊗ χ₂⁻¹`. -/
@[simp]
theorem gl2LeviChar_inv {F : Type*} [CommRing F] (χ₁ χ₂ : Fˣ →* Aˣ) :
    (gl2LeviChar χ₁ χ₂)⁻¹ = gl2LeviChar χ₁⁻¹ χ₂⁻¹ := by
  ext1 t
  simp [gl2LeviChar, mul_comm]

/-- The inflation of `χ₁ ⊗ χ₂` to the Borel subgroup is `!![a, b; 0, d] ↦ χ₁(a) χ₂(d)`. -/
@[simp]
theorem gl2LeviChar_leviProjection {F : Type*} [CommRing F] {χ₁ χ₂ : Fˣ →* Aˣ}
    (p : blockTriangularGroup F (id : Fin 2 → Fin 2)) :
    gl2LeviChar χ₁ χ₂ (leviProjection id F p) = GL2Borel.linearChar χ₁ χ₂ (Subgroup.inclusion
      (blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id).le p) := by
  rw [gl2LeviChar, MonoidHom.comp_apply, GL2Borel.linearChar_apply, GL2Borel.linearChar_apply]
  congr 2 <;> ext <;> simp [coe_leviProjection]

/-- The inducing character of the principal series is the modulus character times the inflation of
the character of the Levi subgroup. -/
theorem gl2InducingChar_inclusion {r : Aˣ} {χ₁ χ₂ : Fˣ →* Aˣ}
    (p : blockTriangularGroup F (id : Fin 2 → Fin 2)) :
    gl2InducingChar r χ₁ χ₂ (Subgroup.inclusion
        (blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id).le p) =
      blockModulusChar F id r p * gl2LeviChar χ₁ χ₂ (leviProjection id F p) := by
  have hp : Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id)
      (Subgroup.inclusion (blockTriangularGroup_eq_upperTriangularGroup_of_strictMono
        strictMono_id).le p) = p :=
    Subtype.ext (by rw [Subgroup.coe_inclusion, Subgroup.coe_inclusion])
  rw [gl2InducingChar_apply, gl2LeviChar_leviProjection, GL2Borel.linearChar_apply, hp, mul_comm]

end LeviCharacter

/-- The action of `!![a, b; 0, d]` on the coefficients of normalized parabolic induction is
multiplication by the value of the inducing character. -/
private theorem blockModulusChar_smul_ofLinearCharacter
    {p : blockTriangularGroup F (id : Fin 2 → Fin 2)} {a d : Fˣ} {b : F}
    (hp : (p : GL (Fin 2) F) = GL2Borel.mk a d b) (x : A) :
    blockModulusChar F id r p • ofLinearCharacter (gl2LeviChar χ₁ χ₂) (leviProjection id F p) x =
      ((χ₁ a * χ₂ d * r ^ ((normalizedValuation F d).toAdd - (normalizedValuation F a).toAdd) :
        Aˣ) : A) * x := by
  have hp' : Subgroup.inclusion (blockTriangularGroup_eq_upperTriangularGroup_of_strictMono
      strictMono_id).le p = ⟨GL2Borel.mk a d b, GL2Borel.mk_mem a d b⟩ :=
    Subtype.ext ((Subgroup.coe_inclusion _ p).trans hp)
  rw [← gl2InducingChar_mk a d b, ← hp', gl2InducingChar_inclusion, ofLinearCharacter_apply,
    Units.val_mul, mul_assoc, Units.smul_def, smul_eq_mul]

section Comparison

universe u

variable {A F : Type u} [CommRing A] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : Aˣ} {χ₁ χ₂ : Fˣ →* Aˣ}

/-- **The principal series is a normalized parabolic induction.** For smooth `χ₁` and `χ₂`, the
representation `I(χ₁, χ₂)` is the normalized parabolic induction of the character `χ₁ ⊗ χ₂` of the
diagonal torus. The isomorphism is the identity on functions. -/
def gl2SmoothPrincipalSeriesIso (h₁ : IsSmoothCharacter χ₁) (h₂ : IsSmoothCharacter χ₂) :
    SmoothRep.of (V := GL2SmoothPrincipalSeriesSpace r χ₁ χ₂) (gl2SmoothPrincipalSeries r χ₁ χ₂) ≅
      (SmoothRep.normalizedParabolicIndGL.{u, u, 0, u} A (id : Fin 2 → Fin 2) r).obj
        (isSmoothCharacter_gl2LeviChar h₁ h₂).smoothRep :=
  -- Both directions keep the underlying function. This gives linearity and the inverse laws.
  CategoryTheory.Iso.symm <| SmoothRep.mkIso
    { toFun φ := gl2SmoothPrincipalSeriesMk φ.val.val
        (fun a d b g ↦ (SmoothRep.normalizedParabolicIndGL_obj_apply_mul.{u, u, 0, u} r _ φ
          ⟨GL2Borel.mk a d b, upperTriangularGroup_le_blockTriangularGroup monotone_id
            (GL2Borel.mk_mem a d b)⟩ g).trans
          (blockModulusChar_smul_ofLinearCharacter (A := A) rfl (φ.val.val g)))
        (SmoothRep.isOpen_rightTranslationStabilizer_normalizedParabolicIndGL_obj.{u, u, 0, u}
          r _ φ)
      invFun φ := SmoothRep.normalizedParabolicIndGLMk.{u, u, 0, u} r
        (isSmoothCharacter_gl2LeviChar h₁ h₂).smoothRep φ.val.val (fun p g ↦ by
        obtain ⟨a, d, b, hp⟩ := GL2Borel.mem_iff_exists_mk.1
          ((blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id).le p.property)
        rw [hp, gl2SmoothPrincipalSeries_val_val_mk_mul]
        exact (blockModulusChar_smul_ofLinearCharacter hp (φ.val.val g)).symm)
        (isOpen_rightTranslationStabilizer_gl2SmoothPrincipalSeries φ)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := Subtype.ext <| Subtype.ext <|
        SmoothRep.normalizedParabolicIndGLMk_val_val.{u, u, 0, u} ..
      right_inv _ := Subtype.ext <| Subtype.ext <|
        SmoothRep.normalizedParabolicIndGLMk_val_val.{u, u, 0, u} .. }
    fun g ↦ LinearMap.ext fun φ ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦ by
      -- On both sides `g` acts by right translation.
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      refine Eq.trans ?_ (gl2SmoothPrincipalSeries_apply_val_val g _ x).symm
      exact SmoothRep.normalizedParabolicIndGL_obj_ρ_apply_val_val.{u, u, 0, u} r _ g φ x

/-- The comparison with normalized parabolic induction is the identity on functions. Not tagged
`@[simp]`, because `simp` rewrites the objects in the type of the left-hand side (`simpNF`). -/
theorem gl2SmoothPrincipalSeriesIso_hom_hom_hom_apply_val_val (h₁ : IsSmoothCharacter χ₁)
    (h₂ : IsSmoothCharacter χ₂) (φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂) (g : GL (Fin 2) F) :
    ((gl2SmoothPrincipalSeriesIso h₁ h₂).hom.hom.hom φ).val.val g = φ.val.val g := by
  rw [gl2SmoothPrincipalSeriesIso, CategoryTheory.Iso.symm_hom, SmoothRep.mkIso_inv_hom_hom_apply]
  -- The inverse of the linear equivalence in the definition is `normalizedParabolicIndGLMk`.
  exact congrFun (SmoothRep.normalizedParabolicIndGLMk_val_val.{u, u, 0, u} ..) g

/-- The inverse of the comparison with normalized parabolic induction is the identity on
functions. Not tagged `@[simp]`, for the same reason as
`TauCeti.gl2SmoothPrincipalSeriesIso_hom_hom_hom_apply_val_val`. -/
theorem gl2SmoothPrincipalSeriesIso_inv_hom_hom_apply_val_val (h₁ : IsSmoothCharacter χ₁)
    (h₂ : IsSmoothCharacter χ₂)
    (φ : ((SmoothRep.normalizedParabolicIndGL.{u, u, 0, u} A (id : Fin 2 → Fin 2) r).obj
      (isSmoothCharacter_gl2LeviChar h₁ h₂).smoothRep).obj) (g : GL (Fin 2) F) :
    ((gl2SmoothPrincipalSeriesIso h₁ h₂).inv.hom.hom φ).val.val g = φ.val.val g := by
  rw [gl2SmoothPrincipalSeriesIso, CategoryTheory.Iso.symm_inv, SmoothRep.mkIso_hom_hom_hom_apply]
  -- What remains is the evaluation at `φ` of the linear equivalence in the definition.
  rfl

end Comparison

end TauCeti
