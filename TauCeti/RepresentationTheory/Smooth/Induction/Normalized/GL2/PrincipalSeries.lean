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
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.RepresentationTheory.Smooth.CompactInduction
import TauCeti.RepresentationTheory.Smooth.Induction.Spherical

/-!
# The normalized smooth principal series of `GL₂` over a local field

Let `F` be a nonarchimedean local field with residue field of order `q`, let `A` be a commutative
semiring and `r` a unit of `A`. For characters `χ₁`, `χ₂` of `Fˣ` with values in `Aˣ`, the
**principal series** `I(χ₁, χ₂)` consists of the smooth functions `φ : GL₂(F) → A` with

`φ(!![a, b; 0, d] g) = χ₁(a) χ₂(d) r ^ (v(d) - v(a)) φ(g)`,

and `GL₂(F)` acts by right translation. For `r ^ 2 = q` the factor `r ^ (v(d) - v(a))` is
`|a/d|^{1/2}`, the square root of the modulus character of the Borel subgroup, and `I(χ₁, χ₂)` is
the normalized induction of `χ₁ ⊗ χ₂`.

The definition is for `A` and `F` in arbitrary universes. For a ring `A` in the universe of `F`,
`TauCeti.gl2SmoothPrincipalSeriesIso` identifies `I(χ₁, χ₂)` with the value of the functor
`TauCeti.SmoothRep.normalizedParabolicIndGL` at the character `χ₁ ⊗ χ₂` of the diagonal torus.

## Main definitions

* `TauCeti.gl2InducingChar`: the character `!![a, b; 0, d] ↦ χ₁(a) χ₂(d) r ^ (v(d) - v(a))`.
* `TauCeti.GL2SmoothPrincipalSeriesSpace` and `TauCeti.gl2SmoothPrincipalSeries`: the principal
  series, as a module and as a representation.
* `TauCeti.gl2SmoothPrincipalSeriesIso`: the comparison with normalized parabolic induction.

## Main results

* `TauCeti.gl2SmoothPrincipalSeries_val_val_mk_mul`: the covariance under the Borel subgroup.
* `TauCeti.existsUnique_gl2SmoothPrincipalSeries_spherical`: for unramified `χ₁` and `χ₂` there is
  exactly one vector of `I(χ₁, χ₂)` fixed by `GL₂(𝒪[F])` with a given value at `1`.
* `TauCeti.gl2SmoothPrincipalSeries_mul_val_val_one_of_spherical`: conversely, if `φ` is fixed by
  `GL₂(𝒪[F])`, then `χ₁(a) χ₂(d) φ(1) = φ(1)` for all `a, d ∈ 𝒪[F]ˣ`.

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

variable {A F : Type*} [CommSemiring A] [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-! ### The inducing character -/

/-- The character `!![a, b; 0, d] ↦ χ₁(a) χ₂(d) r ^ (v(d) - v(a))` of the Borel subgroup of
`GL₂(F)`: the product of `χ₁ ⊗ χ₂` on the diagonal and the modulus character for the unit `r`. -/
def gl2InducingChar (r : Aˣ) (χ₁ χ₂ : Fˣ →* Aˣ) : GL2Borel F →* Aˣ :=
  (χ₁.coprod χ₂).comp GL2Borel.diag * (blockModulusChar F (id : Fin 2 → Fin 2) r).comp
    (Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id))

variable {r : Aˣ} {χ₁ χ₂ : Fˣ →* Aˣ}

/-- The inducing character in terms of the diagonal entries and the modulus character. -/
theorem gl2InducingChar_apply (p : GL2Borel F) :
    gl2InducingChar r χ₁ χ₂ p = χ₁ (GL2Borel.diag p).1 * χ₂ (GL2Borel.diag p).2 *
      blockModulusChar F (id : Fin 2 → Fin 2) r
        (Subgroup.inclusion (upperTriangularGroup_le_blockTriangularGroup monotone_id) p) :=
  (rfl)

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

/-- For smooth characters `χ₁` and `χ₂` of `Fˣ`, the character `!![a, b; 0, d] ↦ χ₁(a) χ₂(d)` of the
Borel subgroup is smooth. -/
theorem IsSmoothCharacter.coprod_comp_diag (h₁ : IsSmoothCharacter χ₁)
    (h₂ : IsSmoothCharacter χ₂) :
    IsSmoothCharacter ((χ₁.coprod χ₂).comp (GL2Borel.diag (R := F))) := by
  have h (i : Fin 2) : Continuous
      ((Pi.evalMonoidHom _ i).comp (UpperTriangularGroup.diag (m := Fin 2) (R := F))) :=
    (continuous_apply i).comp UpperTriangularGroup.continuous_diag
  convert (h₁.comp (h 0)).mul (h₂.comp (h 1)) using 1
  ext p
  simp [GL2Borel.diag_eq]

/-- The inducing character is smooth if `χ₁` and `χ₂` are. -/
theorem isSmoothCharacter_gl2InducingChar (h₁ : IsSmoothCharacter χ₁) (h₂ : IsSmoothCharacter χ₂) :
    IsSmoothCharacter (gl2InducingChar r χ₁ χ₂) :=
  (h₁.coprod_comp_diag h₂).mul
    ((Units.isSmoothCharacter_blockModulusChar r).comp (continuous_subtypeVal.subtype_mk _))

/-! ### The principal series -/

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
one if `r ^ 2` is the order of the residue field. -/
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
        φ.val.val g := by
  have h := mem_coindV.1 φ.val.property ⟨GL2Borel.mk a d b, GL2Borel.mk_mem a d b⟩ g
  rw [ofLinearCharacter_apply, gl2InducingChar_mk] at h
  simpa using h

/-- The vectors of the principal series are locally constant functions. -/
theorem isLocallyConstant_gl2SmoothPrincipalSeries
    (φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂) : IsLocallyConstant φ.val.val :=
  isLocallyConstant_coindV_of_mem_smoothVectors φ.property

/-! ### The spherical vector -/

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The diagonal entries of an upper triangular matrix in `GL₂(𝒪[F])` are units of `𝒪[F]`. -/
private theorem valuation_eq_one_of_mk_mem_integralGL {a d : Fˣ} {b : F}
    (hp : GL2Borel.mk a d b ∈ integralGL 𝒪[F] F (Fin 2)) :
    valuation F (a : F) = 1 ∧ valuation F (d : F) = 1 := by
  have h {g : GL (Fin 2) F} (hg : g ∈ integralGL 𝒪[F] F (Fin 2)) (i : Fin 2) :
      valuation F (g.val i i) ≤ 1 := by
    obtain ⟨M, -, hM⟩ := mem_integralGL_iff.1 hg
    rw [← hM]
    exact (M i i).property
  have h' := inv_mem hp
  rw [GL2Borel.inv_mk] at h'
  have h₀ := h hp 0
  have h₁ := h hp 1
  have h₀' := h h' 0
  have h₁' := h h' 1
  simp only [GL2Borel.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Units.val_inv_eq_inv_val, map_inv₀] at h₀ h₁ h₀' h₁'
  exact ⟨h₀.antisymm ((inv_le_one₀ (by simp [pos_iff_ne_zero])).1 h₀'),
    h₁.antisymm ((inv_le_one₀ (by simp [pos_iff_ne_zero])).1 h₁')⟩

/-- If `χ₁` and `χ₂` are unramified, then the inducing character is trivial on the upper triangular
matrices in `GL₂(𝒪[F])`. -/
theorem gl2InducingChar_eq_one_of_mem_integralGL (h₁ : unitFiltration F 0 ≤ χ₁.ker)
    (h₂ : unitFiltration F 0 ≤ χ₂.ker) {p : GL2Borel F}
    (hp : (p : GL (Fin 2) F) ∈ integralGL 𝒪[F] F (Fin 2)) : gl2InducingChar r χ₁ χ₂ p = 1 := by
  obtain ⟨p, hpB⟩ := p
  obtain ⟨a, d, b, rfl⟩ := GL2Borel.mem_iff_exists_mk.1 hpB
  obtain ⟨ha, hd⟩ := valuation_eq_one_of_mk_mem_integralGL hp
  rw [gl2InducingChar_mk, h₁ ((mem_unitFiltration_zero a).2 ha),
    h₂ ((mem_unitFiltration_zero d).2 hd), (normalizedValuation_eq_one_iff a).2 ha,
    (normalizedValuation_eq_one_iff d).2 hd]
  simp

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The Iwasawa decomposition of `GL₂(F)`. -/
private theorem exists_mem_GL2Borel_mul_mem_integralGL (g : GL (Fin 2) F) :
    ∃ h ∈ GL2Borel F, ∃ k ∈ integralGL 𝒪[F] F (Fin 2), g = h * k := by
  have h := exists_mem_blockTriangularGroup_mul_mem_integralGL (id : Fin 2 → Fin 2) g
  rwa [blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id] at h

/-- **The spherical vector of an unramified principal series.** If `χ₁` and `χ₂` are trivial on
`𝒪[F]ˣ`, then for every `a` there is exactly one vector of `I(χ₁, χ₂)` which is fixed by `GL₂(𝒪[F])`
and has the value `a` at `1`. -/
theorem existsUnique_gl2SmoothPrincipalSeries_spherical (h₁ : unitFiltration F 0 ≤ χ₁.ker)
    (h₂ : unitFiltration F 0 ≤ χ₂.ker) (a : A) :
    ∃! φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂,
      integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ ∧
        φ.val.val 1 = a :=
  existsUnique_smoothVectors_coind_le_stabilizer_val_one_eq _
    exists_mem_GL2Borel_mul_mem_integralGL (isOpen_integralGL_integer F (Fin 2)) fun p hp ↦ by
      simp [gl2InducingChar_eq_one_of_mem_integralGL h₁ h₂ hp]

/-- A vector of the principal series fixed by `GL₂(𝒪[F])` is determined by its value at `1`. This
holds for all `χ₁` and `χ₂`. -/
theorem gl2SmoothPrincipalSeries_ext_of_spherical {φ φ' : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂}
    (hφ : integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ)
    (hφ' : integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ')
    (h : φ.val.val 1 = φ'.val.val 1) : φ = φ' := by
  rw [Subrepresentation.stabilizer_toRepresentation] at hφ hφ'
  exact Subtype.ext (coindV_eq_of_val_one_eq _ exists_mem_GL2Borel_mul_mem_integralGL hφ hφ' h)

/-- A vector of the principal series fixed by `GL₂(𝒪[F])` takes the same value on `GL₂(𝒪[F])` as at
`1`. -/
theorem gl2SmoothPrincipalSeries_val_val_eq_of_mem_integralGL
    {φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂}
    (hφ : integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ)
    {k : GL (Fin 2) F} (hk : k ∈ integralGL 𝒪[F] F (Fin 2)) : φ.val.val k = φ.val.val 1 := by
  have h := gl2SmoothPrincipalSeries_apply_val_val k φ 1
  rwa [mem_stabilizer.1 (hφ hk), one_mul, eq_comm] at h

/-- If `φ` is a vector of the principal series fixed by `GL₂(𝒪[F])`, then `χ₁(a) χ₂(d)` fixes `φ(1)`
for all `a, d ∈ 𝒪[F]ˣ`. In particular, over a field `χ₁` and `χ₂` are unramified if `φ ≠ 0`. -/
theorem gl2SmoothPrincipalSeries_mul_val_val_one_of_spherical
    {φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂}
    (hφ : integralGL 𝒪[F] F (Fin 2) ≤ (gl2SmoothPrincipalSeries r χ₁ χ₂).stabilizer φ) {a d : Fˣ}
    (ha : a ∈ unitFiltration F 0) (hd : d ∈ unitFiltration F 0) :
    ((χ₁ a * χ₂ d : Aˣ) : A) * φ.val.val 1 = φ.val.val 1 := by
  rw [mem_unitFiltration_zero] at ha hd
  have ha' : algebraMap 𝒪[F] F ⟨a, ha.le⟩ = a := rfl
  have hd' : algebraMap 𝒪[F] F ⟨d, hd.le⟩ = d := rfl
  have hk : GL2Borel.mk a d 0 ∈ integralGL 𝒪[F] F (Fin 2) := by
    refine mem_integralGL_iff.2 ⟨!![⟨a, ha.le⟩, 0; 0, ⟨d, hd.le⟩], ?_, ?_⟩
    · rw [Matrix.det_fin_two_of, mul_zero, sub_zero, Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers (valuation F)), map_mul, map_mul]
      exact (congrArg₂ _ ha hd).trans (one_mul 1)
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [ha', hd']
  have h := gl2SmoothPrincipalSeries_val_val_mk_mul φ a d 0 1
  rw [mul_one, gl2SmoothPrincipalSeries_val_val_eq_of_mem_integralGL hφ hk,
    (normalizedValuation_eq_one_iff a).2 ha, (normalizedValuation_eq_one_iff d).2 hd, sub_self,
    zpow_zero, mul_one] at h
  exact h.symm

/-! ### Comparison with normalized parabolic induction -/

variable (χ₁ χ₂) in
/-- The character `χ₁ ⊗ χ₂` of the diagonal torus of `GL₂(F)`, written as the Levi subgroup of the
upper triangular Borel subgroup. -/
def gl2LeviChar : leviSubgroup (id : Fin 2 → Fin 2) F →* Aˣ :=
  (χ₁.coprod χ₂).comp <| GL2Borel.diag.comp <| Subgroup.inclusion <|
    leviSubgroup_le_blockTriangularGroup.trans
      (blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id).le

/-- The character `χ₁ ⊗ χ₂` is smooth if `χ₁` and `χ₂` are. -/
theorem isSmoothCharacter_gl2LeviChar (h₁ : IsSmoothCharacter χ₁) (h₂ : IsSmoothCharacter χ₂) :
    IsSmoothCharacter (gl2LeviChar χ₁ χ₂) :=
  (h₁.coprod_comp_diag h₂).comp (continuous_subtypeVal.subtype_mk _)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The inflation of `χ₁ ⊗ χ₂` to the Borel subgroup is `!![a, b; 0, d] ↦ χ₁(a) χ₂(d)`. -/
@[simp]
theorem gl2LeviChar_leviProjection (p : blockTriangularGroup F (id : Fin 2 → Fin 2)) :
    gl2LeviChar χ₁ χ₂ (leviProjection id F p) = (χ₁.coprod χ₂) (GL2Borel.diag (Subgroup.inclusion
      (blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id).le p)) := by
  rw [gl2LeviChar, MonoidHom.comp_apply, MonoidHom.comp_apply]
  congr 1
  ext <;> simp [coe_leviProjection]

/-- The inducing character of the principal series is the modulus character times the inflation of
the character of the Levi subgroup. -/
theorem gl2InducingChar_inclusion (p : blockTriangularGroup F (id : Fin 2 → Fin 2)) :
    gl2InducingChar r χ₁ χ₂ (Subgroup.inclusion
        (blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id).le p) =
      blockModulusChar F id r p * gl2LeviChar χ₁ χ₂ (leviProjection id F p) := by
  rw [gl2InducingChar_apply, gl2LeviChar_leviProjection, MonoidHom.coprod_apply, mul_comm]
  -- The two inclusions of `p` compose to the identity.
  rfl

/-- The action of the parabolic subgroup on the coefficients of normalized parabolic induction, as
the action through the inducing character. -/
private theorem blockModulusChar_smul_ofLinearCharacter
    (p : blockTriangularGroup F (id : Fin 2 → Fin 2)) (a : A) :
    blockModulusChar F id r p • ofLinearCharacter (gl2LeviChar χ₁ χ₂) (leviProjection id F p) a =
      ofLinearCharacter (gl2InducingChar r χ₁ χ₂) (Subgroup.inclusion
        (blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id).le p) a := by
  rw [ofLinearCharacter_apply, ofLinearCharacter_apply, gl2InducingChar_inclusion, Units.val_mul,
    mul_assoc, Units.smul_def, smul_eq_mul]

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
  SmoothRep.mkIso
    { toFun φ := ⟨⟨φ.val.val, mem_coindV.2 fun p g ↦ by
        have h := (mem_coindV.1 φ.val.property (Subgroup.inclusion
          (blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id).le p) g).trans
          (blockModulusChar_smul_ofLinearCharacter p (φ.val.val g)).symm
        rw [Units.blockModulusChar_def, ← continuousLeviProjection_apply] at h
        exact h.trans (SmoothRep.twist_obj_obj_ρ_apply _ _
          ((SmoothRep.resFunctor A (continuousLeviProjection id F)).obj
            (isSmoothCharacter_gl2LeviChar h₁ h₂).smoothRep) p (φ.val.val g)).symm⟩, by
        have h := φ.property
        rw [Subrepresentation.mem_toSubmodule, mem_smoothVectors_iff, stabilizer_coind_eq] at h ⊢
        exact h⟩
      invFun φ := ⟨⟨φ.val.val, mem_coindV.2 fun p g ↦
        (SmoothRep.normalizedParabolicIndGL_obj_apply_mul.{u, u, 0, u} r _ φ (Subgroup.inclusion
          (upperTriangularGroup_le_blockTriangularGroup monotone_id) p) g).trans
          (blockModulusChar_smul_ofLinearCharacter (A := A) _ (φ.val.val g))⟩, by
        have h := φ.property
        rw [Subrepresentation.mem_toSubmodule, mem_smoothVectors_iff, stabilizer_coind_eq] at h ⊢
        exact h⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }
    fun g ↦ by ext; rfl

/-- The comparison with normalized parabolic induction is the identity on functions. -/
theorem gl2SmoothPrincipalSeriesIso_hom_hom_hom_apply_val_val (h₁ : IsSmoothCharacter χ₁)
    (h₂ : IsSmoothCharacter χ₂) (φ : GL2SmoothPrincipalSeriesSpace r χ₁ χ₂) (g : GL (Fin 2) F) :
    ((gl2SmoothPrincipalSeriesIso h₁ h₂).hom.hom.hom φ).val.val g = φ.val.val g :=
  (rfl)

end Comparison

end TauCeti
