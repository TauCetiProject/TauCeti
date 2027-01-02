/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.AbsDet
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.RepresentationTheory.Whittaker.Model
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import Mathlib.NumberTheory.LocalField.Basic
import TauCeti.Analysis.RCLike.SesquilinearForm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.LocalField.AddChar.StableIntegral
import TauCeti.NumberTheory.LocalField.Haar.AbsDet
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.InvariantForm.Hermitian
import TauCeti.RepresentationTheory.Smooth.Averaging.Integral
import TauCeti.RepresentationTheory.Smooth.Character
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Corner
import TauCeti.Topology.Instances.Matrix

/-!
# A semidefinite form on a representation of `GLₙ₊₂` with values in Whittaker functionals

Let `F` be a nonarchimedean local field with residue field of `q` elements, `ψ` a nontrivial
additive character of `F`, and `ρ` a smooth representation of `GLₙ₊₂(F)` with a positive
semidefinite form `B` that is invariant under the matrices `[[a, x], [0, 1]]`. This file constructs
a second positive semidefinite form `H` for which every partial evaluation `H v` is a Whittaker
functional. The main estimate is that

`∑ₘ q ^ (m n) H (ρ(dₘ) v, ρ(dₘ) v) < ∞`, where `dₘ = diag(ϖ ^ m, 1, …, 1)`,

for every vector `v` fixed by `GLₙ₊₂(𝒪)`. It is the unitarity input in the bounds of Jacquet and
Shalika for the Satake parameters of generic unitary representations.

## The construction

Let `B` be a form that is multiplied by `|det a| ^ s` under `[[a, x], [0, 1]]`. The **stable form**

`S (v, w) = ∫ ψ(xₙ)⁻¹ B (v, ρ [[1, x], [0, 1]] w) dx`, over a large compact subgroup of `Fⁿ⁺¹`,

does not depend on the subgroup (`TauCeti.setIntegral_addChar_mul_eq_setIntegral_inter`). The
integral over a compact subgroup is its volume times `B (e v, e w)`, for the projector `e` that
averages the action of the subgroup twisted by `ψ⁻¹`. Hence `S` is again positive semidefinite, and
it transforms by `ψ(xₙ)` under the last column. A change of variables shows that `S` is multiplied
by `|det a| ^ (s + 1)` under the matrices `[[a, x], [0, 1]]` of the next smaller general linear
group. Iterating this over the columns gives `H`, which is the integral of `ψ(u)⁻¹ B (v, ρ(u) w)`
over the unitriangular matrices, taken one column at a time.

The last step takes place on `GL₂`. Up to a constant, `q ^ (m s) S (ρ(dₘ) v, ρ(dₘ) v)` is
`B (eₘ v, eₘ v)`, where `eₘ` projects to the eigenvectors of a character of the last column whose
conductor depends on `m`. These vectors are pairwise orthogonal, and the sum over `m` is at most a
multiple of `B (v, v)` by Bessel's inequality.

## Main results

* `Representation.exists_isPosSemidef_mem_whittakerFunctionals_summable`: the form `H` and its
  properties.

## References

* E. Lapid, Z. Mao, *A conjecture on Whittaker–Fourier coefficients of cusp forms*, J. Number
  Theory 146 (2015), 448–505, §2 (stable integrals of matrix coefficients).
* H. Jacquet, J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), 499–558.
* J. Bernstein, *`P`-invariant distributions on `GL(N)` and the classification of unitary
  representations of `GL(N)`*, Lie Group Representations II, Lecture Notes in Math. 1041 (1984),
  50–102 (the invariant inner product on the Whittaker model).
-/

public section

open Filter HeckeRing.GLn Matrix Matrix.GeneralLinearGroup MeasureTheory TauCeti Topology
  ValuativeRel

open scoped ComplexOrder

namespace Representation

variable {F V : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V] {n : ℕ}

/-! ### The twisted action of the last column -/

/-- The character `x ↦ ψ(xₙ)⁻¹` of the last column. -/
private noncomputable def columnChar (n : ℕ) (ψ : AddChar F Circle) :
    Multiplicative (Fin (n + 1) → F) →* ℂˣ where
  toFun x := Circle.toUnits (ψ⁻¹ (x.toAdd (Fin.last n)))
  map_one' := by rw [toAdd_one, Pi.zero_apply, AddChar.map_zero_eq_one, map_one]
  map_mul' x y := by rw [toAdd_mul, Pi.add_apply, AddChar.map_add_eq_mul, map_mul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem coe_columnChar_apply (ψ : AddChar F Circle) (x : Multiplicative (Fin (n + 1) → F)) :
    (columnChar n ψ x : ℂ) = (ψ⁻¹ (x.toAdd (Fin.last n)) : Circle) :=
  rfl

/-- The homomorphism `x ↦ [[1, A x], [0, 1]]`. -/
private noncomputable def columnHom (A : GL (Fin n) F) :
    Multiplicative (Fin n → F) →* GL (Fin (n + 1)) F where
  toFun x := leftCornerGL 1 (A • x.toAdd)
  map_one' := by rw [toAdd_one, smul_zero, leftCornerGL_one_zero]
  map_mul' x y := by
    rw [toAdd_mul, leftCornerGL_mul_leftCornerGL, mul_one, Units.val_one, one_mulVec, smul_add,
      add_comm (A • x.toAdd)]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem columnHom_apply (A : GL (Fin n) F) (x : Multiplicative (Fin n → F)) :
    columnHom A x = leftCornerGL 1 (A • x.toAdd) :=
  rfl

/-- The action `x ↦ ψ(xₙ)⁻¹ ρ [[1, A x], [0, 1]]` of the last column. -/
private noncomputable def columnRep (ρ : Representation ℂ (GL (Fin (n + 2)) F) V)
    (ψ : AddChar F Circle) (A : GL (Fin (n + 1)) F) :
    Representation ℂ (Multiplicative (Fin (n + 1) → F)) V :=
  charTwist (columnChar n ψ) (ρ.comp (columnHom A))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem columnRep_apply (ρ : Representation ℂ (GL (Fin (n + 2)) F) V)
    (ψ : AddChar F Circle) (A : GL (Fin (n + 1)) F) (x : Fin (n + 1) → F) (v : V) :
    columnRep ρ ψ A (.ofAdd x) v =
      ((ψ⁻¹ (x (Fin.last n)) : Circle) : ℂ) • ρ (leftCornerGL 1 (A • x)) v := by
  rw [columnRep, charTwist_apply_apply, coe_columnChar_apply, MonoidHom.comp_apply, columnHom_apply,
    toAdd_ofAdd]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The fixed vectors of `columnRep` are the eigenvectors of the last column for `ψ(xₙ)`. -/
private theorem columnRep_apply_eq_self_iff {ρ : Representation ℂ (GL (Fin (n + 2)) F) V}
    {ψ : AddChar F Circle} {A : GL (Fin (n + 1)) F} {x : Fin (n + 1) → F} {v : V} :
    columnRep ρ ψ A (.ofAdd x) v = v ↔
      ρ (leftCornerGL 1 (A • x)) v = (ψ (x (Fin.last n)) : ℂ) • v := by
  rw [columnRep_apply, AddChar.inv_apply', Circle.coe_inv, inv_smul_eq_iff₀ (Circle.coe_ne_zero _)]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A form that is invariant under the last column is invariant under `columnRep`. -/
private theorem apply_columnRep_columnRep {ρ : Representation ℂ (GL (Fin (n + 2)) F) V}
    {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hB : ∀ x v w, B (ρ (leftCornerGL 1 x) v) (ρ (leftCornerGL 1 x) w) = B v w)
    (ψ : AddChar F Circle) (A : GL (Fin (n + 1)) F) (x : Fin (n + 1) → F) (v w : V) :
    B (columnRep ρ ψ A (.ofAdd x) v) (columnRep ρ ψ A (.ofAdd x) w) = B v w := by
  have h : IsInvariantSesqForm (ρ.comp (columnHom A)) B := isInvariantSesqForm_iff.2 fun x v w ↦ by
    rw [MonoidHom.comp_apply, columnHom_apply, hB]
  refine (h.charTwist (χ := columnChar n ψ) fun x ↦ ?_).apply (.ofAdd x) v w
  rw [coe_columnChar_apply, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel,
    Circle.coe_one]

private theorem isSmooth_columnRep (ρ : Representation ℂ (GL (Fin (n + 2)) F) V) [ρ.IsSmooth]
    {ψ : AddChar F Circle} (hψ : Continuous ψ) (A : GL (Fin (n + 1)) F) :
    (columnRep ρ ψ A).IsSmooth := by
  have h1 : Representation.IsSmooth (ρ.comp (columnHom A)) := IsSmooth.comp
    ((Continuous.leftCornerGL (f := fun _ ↦ 1) continuous_const
      (continuous_toAdd.const_smul A)).congr fun x ↦ (columnHom_apply A x).symm)
  refine IsSmoothCharacter.isSmooth_charTwist ?_ _
  rw [isSmoothCharacter_iff]
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h := AddChar.setOf_eq_one_mem_nhds_zero hψ
  have h2 : Tendsto (fun x : Multiplicative (Fin (n + 1) → F) ↦ x.toAdd (Fin.last n)) (𝓝 1)
      (𝓝 0) := ((_root_.continuous_apply _).comp continuous_toAdd).tendsto' _ _ rfl
  filter_upwards [h2 h] with x hx
  rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, coe_columnChar_apply, AddChar.inv_apply',
    Set.mem_ofPred.1 hx, inv_one, Circle.coe_one, Units.val_one]

variable [MeasurableSpace F] [BorelSpace F]

/-- The averaging projector for the action `columnRep` of a compact open subgroup. -/
private theorem exists_average (μ : Measure (Fin (n + 1) → F)) [μ.IsAddHaarMeasure]
    (ρ : Representation ℂ (GL (Fin (n + 2)) F) V) [ρ.IsSmooth]
    {ψ : AddChar F Circle} (hψ : Continuous ψ) (A : GL (Fin (n + 1)) F) (r : ℤ) :
    ∃ e : V →ₗ[ℂ] V,
      (∀ x ∈ valuationBox F (Fin (n + 1)) r, ∀ v, columnRep ρ ψ A (.ofAdd x) (e v) = e v) ∧
      (∀ (φ : V →ₗ[ℂ] ℂ) (v : V),
        ∫ x in (valuationBox F (Fin (n + 1)) r : Set (Fin (n + 1) → F)),
            φ (columnRep ρ ψ A (.ofAdd x) v) ∂μ =
          (μ.real (valuationBox F (Fin (n + 1)) r) : ℂ) * φ (e v)) ∧
      (∀ (φ : V →ₗ[ℂ] ℂ) (v : V), (∀ x ∈ valuationBox F (Fin (n + 1)) r,
        φ (columnRep ρ ψ A (.ofAdd x) v) = φ v) → φ (e v) = φ v) ∧
      (∀ v, e (e v) = e v) ∧
      ∀ B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, (∀ x v w, B (columnRep ρ ψ A (.ofAdd x) v)
        (columnRep ρ ψ A (.ofAdd x) w) = B v w) → ∀ v w, B v (e w) = B (e v) w := by
  have := isSmooth_columnRep ρ hψ A
  let K : Subgroup (Multiplicative (Fin (n + 1) → F)) :=
    AddSubgroup.toSubgroup (valuationBox F (Fin (n + 1)) r)
  have hKmem (x : Multiplicative (Fin (n + 1) → F)) :
      x ∈ K ↔ x.toAdd ∈ valuationBox F (Fin (n + 1)) r := Multiplicative.mem_toSubgroup _ _
  -- `K` is compact because its underlying set and topology are those of the box
  have : CompactSpace K := isCompact_iff_compactSpace.1
    (isCompact_valuationBox (K := F) (ι := Fin (n + 1)) r)
  -- `μ` is a measure on `Fⁿ⁺¹`, so instance search does not find its invariance for the type tag
  have : Measure.IsMulRightInvariant (G := Multiplicative (Fin (n + 1) → F)) μ :=
    ⟨fun g ↦ map_add_right_eq_self μ g.toAdd⟩
  have hK : HasUnitProOrder ℂ K := hasUnitProOrder_of_algebra ℂ
  refine ⟨smoothAverage ((columnRep ρ ψ A).comp K.subtype) hK, fun x hx v ↦ ?_, fun φ v ↦ ?_,
    fun φ v hφ ↦ ?_, smoothAverage_smoothAverage _ hK, fun B hB v w ↦ ?_⟩
  · exact apply_smoothAverage_apply ((columnRep ρ ψ A).comp K.subtype) hK
      ⟨.ofAdd x, (hKmem _).2 hx⟩ v
  · -- the integral over `Fⁿ⁺¹` is read on its type tag `Multiplicative (Fⁿ⁺¹)`
    rw [← Complex.real_smul]
    exact (columnRep ρ ψ A).setIntegral_apply_apply_eq_measureReal_smul_smoothAverage
      (G := Multiplicative (Fin (n + 1) → F)) μ K hK φ v
  · exact map_smoothAverage_of_forall_apply_eq _ hK φ fun k ↦
      hφ k.val.toAdd ((hKmem _).1 k.property)
  · exact isSelfAdjoint_smoothAverage ((columnRep ρ ψ A).comp K.subtype) hK B
      (fun k ↦ hB k.val.toAdd) w v

/-- **The average of an invariant form.** With the projector `e` of `exists_average`, the integral
of `B (v, τ x w)` is the volume of the box times `B (e v, e w)`. -/
private theorem exists_average_apply (μ : Measure (Fin (n + 1) → F)) [μ.IsAddHaarMeasure]
    (ρ : Representation ℂ (GL (Fin (n + 2)) F) V) [ρ.IsSmooth] {ψ : AddChar F Circle}
    (hψ : Continuous ψ) (A : GL (Fin (n + 1)) F) {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hB : ∀ x v w, B (ρ (leftCornerGL 1 x) v) (ρ (leftCornerGL 1 x) w) = B v w) (r : ℤ) :
    ∃ e : V →ₗ[ℂ] V,
      (∀ x ∈ valuationBox F (Fin (n + 1)) r, ∀ v, columnRep ρ ψ A (.ofAdd x) (e v) = e v) ∧
      (∀ v w, ∫ x in (valuationBox F (Fin (n + 1)) r : Set (Fin (n + 1) → F)),
          B v (columnRep ρ ψ A (.ofAdd x) w) ∂μ =
            (μ.real (valuationBox F (Fin (n + 1)) r) : ℂ) * B (e v) (e w)) ∧
      (∀ v w, B (e v) (e w) = B (e v) w) ∧
      ∀ (φ : V →ₗ[ℂ] ℂ) (v : V), (∀ x ∈ valuationBox F (Fin (n + 1)) r,
        φ (columnRep ρ ψ A (.ofAdd x) v) = φ v) → φ (e v) = φ v := by
  obtain ⟨e, he, hint, hφ, hidem, hadj⟩ := exists_average μ ρ hψ A r
  replace hadj := hadj B (apply_columnRep_columnRep hB ψ A)
  refine ⟨e, he, fun v w ↦ ?_, fun v w ↦ by rw [hadj, hidem], hφ⟩
  rw [hint, ← hadj, hidem]

/-! ### Stability -/

/-- `B` is multiplied by `|det a| ^ s` under the matrices `[[a, x], [0, 1]]`. -/
private def IsCornerScaled (ρ : Representation ℂ (GL (Fin (n + 1)) F) V)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (s : ℕ) : Prop :=
  ∀ (a : GL (Fin n) F) (x : Fin n → F) (v w : V),
    B (ρ (leftCornerGL a x) v) (ρ (leftCornerGL a x) w) = ((absDet a : ℝ) : ℂ) ^ s * B v w

omit [MeasurableSpace F] [BorelSpace F] in
private theorem IsCornerScaled.apply_leftCornerGL_one
    {ρ : Representation ℂ (GL (Fin (n + 1)) F) V} {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {s : ℕ}
    (hB : IsCornerScaled ρ B s) (x : Fin n → F) (v w : V) :
    B (ρ (leftCornerGL 1 x) v) (ρ (leftCornerGL 1 x) w) = B v w := by
  simpa using hB 1 x v w

omit [MeasurableSpace F] [BorelSpace F] in
/-- Moving `[[a, 0], [0, 1]]` past the last column replaces `a x` by `x`. -/
private theorem IsCornerScaled.apply_leftCornerGL_one_smul
    {ρ : Representation ℂ (GL (Fin (n + 1)) F) V} {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {s : ℕ}
    (hB : IsCornerScaled ρ B s) (a : GL (Fin n) F) (x : Fin n → F) (v w : V) :
    B (ρ (leftCornerGL a 0) v) (ρ (leftCornerGL 1 (a • x)) (ρ (leftCornerGL a 0) w)) =
      ((absDet a : ℝ) : ℂ) ^ s * B v (ρ (leftCornerGL 1 x) w) := by
  have hcomm : leftCornerGL 1 (a • x) * leftCornerGL a 0 =
      leftCornerGL a 0 * leftCornerGL 1 x := by
    simp [Units.smul_def]
  rw [← mul_apply_eq_comp, ← map_mul, hcomm, map_mul, mul_apply_eq_comp, hB]

omit [MeasurableSpace F] [BorelSpace F] in
/-- The same for `columnRep`: moving `[[a, 0], [0, 1]]` past it rescales the column by `a⁻¹`. -/
private theorem IsCornerScaled.apply_columnRep_one
    {ρ : Representation ℂ (GL (Fin (n + 2)) F) V} {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {s : ℕ}
    (hB : IsCornerScaled ρ B s) (ψ : AddChar F Circle) (a : GL (Fin (n + 1)) F)
    (x : Fin (n + 1) → F) (v w : V) :
    B (ρ (leftCornerGL a 0) v) (columnRep ρ ψ 1 (.ofAdd x) (ρ (leftCornerGL a 0) w)) =
      ((absDet a : ℝ) : ℂ) ^ s * B v (columnRep ρ ψ a⁻¹ (.ofAdd x) w) := by
  have h := hB.apply_leftCornerGL_one_smul a (a⁻¹ • x) v w
  rw [smul_inv_smul] at h
  rw [columnRep_apply, columnRep_apply, one_smul, map_smul, h, map_smul, smul_eq_mul, smul_eq_mul,
    mul_left_comm]

variable (μ : Measure (Fin (n + 1) → F)) [μ.IsAddHaarMeasure]
  {ρ : Representation ℂ (GL (Fin (n + 2)) F) V} [ρ.IsSmooth] {ψ : AddChar F Circle}
  {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {s : ℕ}

omit [MeasurableSpace F] [BorelSpace F] in
private theorem continuous_apply_columnRep (φ : V →ₗ[ℂ] ℂ) (hψ : Continuous ψ)
    (A : GL (Fin (n + 1)) F) (v : V) :
    Continuous fun x ↦ φ (columnRep ρ ψ A (.ofAdd x) v) := by
  have := isSmooth_columnRep ρ hψ A
  exact (((columnRep ρ ψ A).isLocallyConstant_orbit v).comp φ).continuous.comp continuous_ofAdd

/-- The integral over `A⁻¹ (P ^ R)ⁿ⁺¹` only sees the points in the box `(P ^ (-ν - r))ⁿ⁺¹`. -/
private theorem setIntegral_apply_columnRep_eq (hB : IsCornerScaled ρ B s) (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) (A : GL (Fin (n + 1)) F) {r : ℤ} {v w : V}
    (h : ∀ c ∈ valuationBox F (Fin (n + 1)) r, ∃ g ∈ integralGL 𝒪[F] F (Fin (n + 1)),
      (∀ x, g • x = x + Pi.single (M := fun _ ↦ F) (Fin.last n) (c ⬝ᵥ x)) ∧
        A * g * A⁻¹ ∈ integralGL 𝒪[F] F (Fin (n + 1)) ∧
          ρ (leftCornerGL g 0) v = v ∧ ρ (leftCornerGL g 0) w = w) (R : ℤ) :
    ∫ x in (A • ·) ⁻¹' (valuationBox F (Fin (n + 1)) R : Set (Fin (n + 1) → F)),
        B v (columnRep ρ ψ 1 (.ofAdd x) w) ∂μ =
      ∫ x in ((A • ·) ⁻¹' (valuationBox F (Fin (n + 1)) R : Set (Fin (n + 1) → F))) ∩
        valuationBox F (Fin (n + 1)) (-ψ.conductorExponent - r),
          B v (columnRep ρ ψ 1 (.ofAdd x) w) ∂μ := by
  let L : AddSubgroup (Fin (n + 1) → F) :=
    (valuationBox F (Fin (n + 1)) R).comap (DistribSMul.toAddMonoidHom (Fin (n + 1) → F) A)
  have hLcoe : (L : Set (Fin (n + 1) → F)) =
      (A • ·) ⁻¹' (valuationBox F (Fin (n + 1)) R : Set (Fin (n + 1) → F)) := by
    ext x
    simp [L]
  have hL : IsCompact ((A • ·) ⁻¹' (valuationBox F (Fin (n + 1)) R : Set (Fin (n + 1) → F))) :=
    (Homeomorph.smul A).isClosedEmbedding.isCompact_preimage (isCompact_valuationBox R)
  have hc : Continuous fun x ↦ B v (ρ (leftCornerGL 1 x) w) :=
    ((ρ.isLocallyConstant_orbit w).comp (B v)).continuous.comp
      (Continuous.leftCornerGL (f := fun _ ↦ 1) continuous_const continuous_id)
  have key := setIntegral_addChar_mul_eq_setIntegral_inter μ (ψ := ψ⁻¹)
    (AddChar.continuous_inv hψ) (by simpa)
    (Fin.last n) r (L := L) (hLcoe ▸ hL.measurableSet)
    (hLcoe ▸ hc.continuousOn.integrableOn_compact hL) ?_
  · simp only [columnRep_apply, map_smul, smul_eq_mul, one_smul]
    rwa [AddChar.conductorExponent_inv, hLcoe] at key
  · intro c hc
    obtain ⟨g, hg, hgx, hgA, hgv, hgw⟩ := h c hc
    refine ⟨g, absDet_eq_one_of_mem_integralGL hg, hgx, fun x ↦ ?_, fun x _ ↦ ?_⟩
    · have : A • g • x = (A * g * A⁻¹) • A • x := by simp [mul_smul]
      simp only [L, AddSubgroup.mem_comap, DistribSMul.toAddMonoidHom_apply, this]
      exact smul_mem_valuationBox_iff hgA
    · simpa [hgv, hgw, absDet_eq_one_of_mem_integralGL hg] using
        hB.apply_leftCornerGL_one_smul g x v w

/-- The integral over `A⁻¹ (P ^ (-m))ⁿ⁺¹` has the same value for all `A` and all large `m`. -/
private theorem exists_eventually_setIntegral_eq (hB : IsCornerScaled ρ B s) (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) (v w : V) :
    ∃ I : ℂ, ∀ A : GL (Fin (n + 1)) F, ∀ᶠ m : ℕ in atTop,
      ∫ x in (A • ·) ⁻¹' (valuationBox F (Fin (n + 1)) (-m) : Set (Fin (n + 1) → F)),
        B v (columnRep ρ ψ 1 (.ofAdd x) w) ∂μ = I := by
  let J (r : ℤ) : ℂ := ∫ x in (valuationBox F (Fin (n + 1)) (-ψ.conductorExponent - r) :
    Set (Fin (n + 1) → F)), B v (columnRep ρ ψ 1 (.ofAdd x) w) ∂μ
  have key (A : GL (Fin (n + 1)) F) : ∃ r₀ : ℤ, ∀ r ≥ r₀, ∀ᶠ m : ℕ in atTop,
      ∫ x in (A • ·) ⁻¹' (valuationBox F (Fin (n + 1)) (-m) : Set (Fin (n + 1) → F)),
        B v (columnRep ρ ψ 1 (.ofAdd x) w) ∂μ = J r := by
    have hK := isOpen_integralGL_integer F (Fin (n + 1))
    have hst (u : V) : ∀ᶠ g : GL (Fin (n + 1)) F in 𝓝 1, ρ (leftCornerGL g 0) u = u := by
      have hc : Continuous fun g : GL (Fin (n + 1)) F ↦ leftCornerGL g 0 :=
        continuous_id.leftCornerGL continuous_const
      exact hc.continuousAt.preimage_mem_nhds
        ((IsSmooth.isOpen_stabilizer (ρ := ρ) u).mem_nhds (by simp))
    have hconj : ∀ᶠ g : GL (Fin (n + 1)) F in 𝓝 1, A * g * A⁻¹ ∈ integralGL 𝒪[F] F _ := by
      have hc : Continuous fun g : GL (Fin (n + 1)) F ↦ A * g * A⁻¹ := by fun_prop
      exact hc.continuousAt.preimage_mem_nhds
        (hK.mem_nhds (by rw [mul_one, mul_inv_cancel]; exact one_mem _))
    have hK1 : ∀ᶠ g : GL (Fin (n + 1)) F in 𝓝 1, g ∈ integralGL 𝒪[F] F _ :=
      hK.mem_nhds (one_mem _)
    obtain ⟨r₀, hr₀⟩ := exists_valuationBox_forall_exists_mem_smul_eq_add_single_dotProduct
      (Fin.last n) (hK1.and (hconj.and ((hst v).and (hst w))))
    refine ⟨r₀, fun r hr ↦ ?_⟩
    obtain ⟨m₀, hm₀⟩ := ((isCompact_valuationBox (K := F) (ι := Fin (n + 1))
      (-ψ.conductorExponent - r)).image (continuous_const_smul A)).exists_subset_valuationBox
    filter_upwards [eventually_ge_atTop (-m₀).toNat] with m hm
    rw [setIntegral_apply_columnRep_eq μ hB hψ hψ1 A (r := r) fun c hc ↦ ?_]
    · rw [Set.inter_eq_self_of_subset_right]
      exact fun x hx ↦ valuationBox_anti (by omega) (hm₀ ⟨x, hx, rfl⟩)
    · obtain ⟨g, ⟨hg, hg1, hg2, hg3⟩, hgx⟩ := hr₀ c (valuationBox_anti hr hc)
      exact ⟨g, hg, hgx, hg1, hg2, hg3⟩
  obtain ⟨r₁, h₁⟩ := key 1
  refine ⟨J r₁, fun A ↦ ?_⟩
  obtain ⟨r, hr⟩ := key A
  obtain ⟨m, hm, hm'⟩ := ((h₁ r₁ le_rfl).and (h₁ (max r r₁) (le_max_right _ _))).exists
  exact (hm.symm.trans hm').symm ▸ hr (max r r₁) (le_max_left _ _)

/-- `S` is the form of the stable integrals of `ψ(xₙ)⁻¹ B (v, ρ [[1, x], [0, 1]] w)`. -/
private def IsStableForm (ρ : Representation ℂ (GL (Fin (n + 2)) F) V) (ψ : AddChar F Circle)
    (B S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  ∀ (v w : V) (A : GL (Fin (n + 1)) F), ∀ᶠ m : ℕ in atTop,
    ∫ x in (A • ·) ⁻¹' (valuationBox F (Fin (n + 1)) (-m) : Set (Fin (n + 1) → F)),
      B v (columnRep ρ ψ 1 (.ofAdd x) w) ∂μ = S v w

private theorem exists_isStableForm (hB : IsCornerScaled ρ B s) (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) : ∃ S, IsStableForm μ ρ ψ B S := by
  choose S hS using exists_eventually_setIntegral_eq μ hB hψ hψ1
  have hint (v w : V) (m : ℕ) : IntegrableOn (fun x ↦ B v (columnRep ρ ψ 1 (.ofAdd x) w))
      (((1 : GL (Fin (n + 1)) F) • ·) ⁻¹'
        (valuationBox F (Fin (n + 1)) (-m) : Set (Fin (n + 1) → F))) μ := by
    refine (continuous_apply_columnRep (B v) hψ 1 w).continuousOn.integrableOn_compact ?_
    simpa using isCompact_valuationBox (K := F) (ι := Fin (n + 1)) (-m)
  refine ⟨LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) S (fun v v' w ↦ ?_) (fun c v w ↦ ?_)
    (fun v w w' ↦ ?_) fun c v w ↦ ?_, hS⟩
  · obtain ⟨m, h1, h2, h3⟩ := ((hS (v + v') w 1).and ((hS v w 1).and (hS v' w 1))).exists
    rw [← h1, ← h2, ← h3, ← integral_add (hint v w m) (hint v' w m)]
    simp
  · obtain ⟨m, h1, h2⟩ := ((hS (c • v) w 1).and (hS v w 1)).exists
    rw [← h1, ← h2, smul_eq_mul, ← integral_const_mul]
    simp
  · obtain ⟨m, h1, h2, h3⟩ := ((hS v (w + w') 1).and ((hS v w 1).and (hS v w' 1))).exists
    rw [← h1, ← h2, ← h3, ← integral_add (hint v w m) (hint v w' m)]
    simp
  · obtain ⟨m, h1, h2⟩ := ((hS v (c • w) 1).and (hS v w 1)).exists
    rw [← h1, ← h2, smul_eq_mul, ← integral_const_mul]
    simp

/-! ### Properties of the stable form -/

/-- **The values of a stable form are averages over a large box.** With the projector `eₘ` that
averages over the box `(P ^ (-m))ⁿ⁺¹`, and `cₘ` its volume, `S (v, w) = cₘ B (eₘ v, eₘ w)` for all
large `m`. -/
private theorem IsStableForm.exists_average {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hS : IsStableForm μ ρ ψ B S) (hB : IsCornerScaled ρ B s) (hψ : Continuous ψ) :
    ∃ (e : ℕ → V →ₗ[ℂ] V) (c : ℕ → ℝ), (∀ m, 0 < c m) ∧
      (∀ v w, ∀ᶠ m in atTop, S v w = c m * B (e m v) (e m w)) ∧
      (∀ y, ∀ᶠ m in atTop, ∀ v, columnRep ρ ψ 1 (.ofAdd y) (e m v) = e m v) ∧
      (∀ m v w, B (e m v) (e m w) = B (e m v) w) ∧
      ∀ m (φ : V →ₗ[ℂ] ℂ) (v : V), (∀ x, φ (ρ (leftCornerGL 1 x) v) =
        (ψ (x (Fin.last n)) : ℂ) * φ v) → φ (e m v) = φ v := by
  choose e he hint heB hφ using fun m : ℕ ↦
    exists_average_apply μ ρ hψ 1 hB.apply_leftCornerGL_one (-m)
  refine ⟨e, fun m ↦ μ.real (valuationBox F (Fin (n + 1)) (-m)), fun m ↦ ?_, fun v w ↦ ?_,
    fun y ↦ ?_, heB, fun m φ v hv ↦ hφ m φ v fun x _ ↦ ?_⟩
  · exact ENNReal.toReal_pos ((isOpen_valuationBox _).measure_pos μ ⟨0, zero_mem _⟩).ne'
      (isCompact_valuationBox _).measure_lt_top.ne
  · filter_upwards [hS v w 1] with m hm
    simpa only [one_smul, Set.preimage_id', hint] using hm.symm
  · obtain ⟨m₀, hm₀⟩ := (isCompact_singleton (x := y)).exists_subset_valuationBox
    filter_upwards [eventually_ge_atTop (-m₀).toNat] with m hm
    exact he m y (valuationBox_anti (by omega) (hm₀ rfl))
  · rw [columnRep_apply, one_smul, map_smul, hv, smul_eq_mul, AddChar.inv_apply', Circle.coe_inv,
      inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]

private theorem IsStableForm.isPosSemidef {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hS : IsStableForm μ ρ ψ B S) (hB : IsCornerScaled ρ B s) (hBs : B.IsPosSemidef)
    (hψ : Continuous ψ) : S.IsPosSemidef where
  eq v w := by
    obtain ⟨e, c, -, hSe, -⟩ := hS.exists_average μ hB hψ
    obtain ⟨m, h1, h2⟩ := ((hSe v w).and (hSe w v)).exists
    rw [h1, h2, map_mul, hBs.isSymm.eq, Complex.conj_ofReal]
  nonneg v := by
    obtain ⟨e, c, hc, hSe, -⟩ := hS.exists_average μ hB hψ
    obtain ⟨m, hm⟩ := (hSe v v).exists
    rw [hm]
    exact mul_nonneg (by exact_mod_cast (hc m).le) (hBs.nonneg _)

/-- The stable form transforms under the last column by `ψ(yₙ)`. -/
private theorem IsStableForm.apply_leftCornerGL_one {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hS : IsStableForm μ ρ ψ B S) (hB : IsCornerScaled ρ B s) (hψ : Continuous ψ) (v w : V)
    (y : Fin (n + 1) → F) :
    S v (ρ (leftCornerGL 1 y) w) = (ψ (y (Fin.last n)) : ℂ) * S v w := by
  obtain ⟨e, c, -, hSe, he, heB, -⟩ := hS.exists_average μ hB hψ
  obtain ⟨m, h1, h2, hy⟩ :=
    ((hSe v w).and ((hSe v (ρ (leftCornerGL 1 y) w)).and (he y))).exists
  have h3 := apply_columnRep_columnRep hB.apply_leftCornerGL_one ψ 1 y (e m v) w
  rw [hy, columnRep_apply, one_smul, map_smul, smul_eq_mul, AddChar.inv_apply', Circle.coe_inv,
    inv_mul_eq_iff_eq_mul₀ (Circle.coe_ne_zero _)] at h3
  rw [h2, h1, heB, heB, h3, mul_left_comm]

/-- Null vectors of `B` are null vectors of the stable form. -/
private theorem IsStableForm.apply_self_eq_zero {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hS : IsStableForm μ ρ ψ B S) (hB : IsCornerScaled ρ B s) (hBs : B.IsPosSemidef)
    (hψ : Continuous ψ) {v : V} (hv : B v v = 0) : S v v = 0 := by
  obtain ⟨e, c, -, hSe, -, heB, -⟩ := hS.exists_average μ hB hψ
  obtain ⟨m, hm⟩ := (hSe v v).exists
  rw [hm, heB, hBs.apply_eq_zero_of_apply_self_eq_zero hv, mul_zero]

/-- A linear form that transforms under the last column by `ψ(xₙ)` and vanishes on the null vectors
of `B` vanishes on those of the stable form. -/
private theorem IsStableForm.apply_eq_zero {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hS : IsStableForm μ ρ ψ B S) (hB : IsCornerScaled ρ B s)
    (hψ : Continuous ψ) {φ : V →ₗ[ℂ] ℂ} (hφ : ∀ x v, φ (ρ (leftCornerGL 1 x) v) =
      (ψ (x (Fin.last n)) : ℂ) * φ v) (hφB : ∀ v, B v v = 0 → φ v = 0) {v : V} (hv : S v v = 0) :
    φ v = 0 := by
  obtain ⟨e, c, hc, hSe, -, -, he⟩ := hS.exists_average μ hB hψ
  obtain ⟨m, hm⟩ := (hSe v v).exists
  rw [← he m φ v fun x ↦ hφ x v]
  refine hφB _ ((mul_eq_zero.1 (hm.symm.trans hv)).resolve_left ?_)
  exact_mod_cast (hc m).ne'

omit [ρ.IsSmooth] in
/-- The stable form scales by one more power of the determinant on the next smaller group. -/
private theorem IsStableForm.isCornerScaled {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hS : IsStableForm μ ρ ψ B S) (hB : IsCornerScaled ρ B s) :
    IsCornerScaled (ρ.comp (stabilizeGL F (Nat.le_succ (n + 1)))) S (s + 1) := by
  intro a y v w
  let A := leftCornerGL a y
  obtain ⟨m, h1, h2⟩ := ((hS (ρ (leftCornerGL A 0) v) (ρ (leftCornerGL A 0) w) 1).and
    (hS v w A)).exists
  have hlast (x : Fin (n + 1) → F) : (A • x) (Fin.last n) = x (Fin.last n) := by
    rw [Units.smul_def, smul_eq_mulVec, mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp [A]
  have hpt (x : Fin (n + 1) → F) : B (ρ (leftCornerGL A 0) v)
      (columnRep ρ ψ 1 (.ofAdd (A • x)) (ρ (leftCornerGL A 0) w)) =
        ((absDet A : ℝ) : ℂ) ^ s * B v (columnRep ρ ψ 1 (.ofAdd x) w) := by
    rw [hB.apply_columnRep_one, columnRep_apply, columnRep_apply, inv_smul_smul, one_smul, hlast]
  have hdet : ((absDet A : ℝ) : ℂ) ≠ 0 := coe_absDet_ne_zero A
  have hsub := setIntegral_comp_smul_addHaar A μ (fun x ↦ B (ρ (leftCornerGL A 0) v)
    (columnRep ρ ψ 1 (.ofAdd x) (ρ (leftCornerGL A 0) w))) (valuationBox F (Fin (n + 1)) (-m))
  simp only [one_smul, Set.preimage_id'] at h1
  simp only [hpt] at hsub
  rw [h1, integral_const_mul, h2, ← absDet_apply] at hsub
  simp only [NNReal.smul_def, Complex.real_smul] at hsub
  push_cast at hsub
  rw [eq_inv_mul_iff_mul_eq₀ hdet] at hsub
  have hdetA : absDet A = absDet a := by rw [absDet_apply, det_leftCornerGL, absDet_apply]
  rw [MonoidHom.comp_apply, ← leftCornerGL_zero, ← hsub, hdetA]
  ring

/-! ### Summability for `GL₂` -/

section GL2

variable {σ : Representation ℂ (GL (Fin 2) F) V} [σ.IsSmooth]

/-- The matrix `(ϖ ^ m)` of size one. -/
private noncomputable def powGL (ϖ : Fˣ) (m : ℕ) : GL (Fin 1) F :=
  GeneralLinearGroup.diagonal (Pi.mulSingle 0 (ϖ ^ m))

omit [MeasurableSpace F] [BorelSpace F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] in
private theorem powGL_smul_apply (ϖ : Fˣ) (m : ℕ) (x : Fin 1 → F) (i : Fin 1) :
    (powGL ϖ m • x) i = ϖ ^ m * x i := by
  obtain rfl := Subsingleton.elim i 0
  simp [powGL, Units.smul_def, GeneralLinearGroup.coe_diagonal_apply, mulVec_diagonal]

omit [MeasurableSpace F] [BorelSpace F] [σ.IsSmooth] in
/-- The averages of `v` under the last column, rescaled by different powers of `ϖ`, are
orthogonal. -/
private theorem apply_eq_zero_of_columnRep_eq_self (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
    (hB : IsCornerScaled σ B s) {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) {m m' : ℕ} (hm : m < m')
    {a b : V}
    (ha : ∀ x ∈ valuationBox F (Fin 1) (-ψ.conductorExponent - 1),
      columnRep σ ψ (powGL ϖ m)⁻¹ (.ofAdd x) a = a)
    (hb : ∀ x ∈ valuationBox F (Fin 1) (-ψ.conductorExponent - 1),
      columnRep σ ψ (powGL ϖ m')⁻¹ (.ofAdd x) b = b) : B a b = 0 := by
  have h0 := AddChar.setOf_eq_one_mem_nhds_zero hψ
  obtain ⟨y, hy, hy1⟩ := AddChar.exists_valuation_le_ne_one h0 hψ1
  let x : Fin 1 → F := fun _ ↦ y
  let x' : Fin 1 → F := powGL ϖ m' • (powGL ϖ m)⁻¹ • x
  have hx' : x' 0 = ϖ ^ (m' - m) * y := by
    have h1 : x 0 = ϖ ^ m * ((powGL ϖ m)⁻¹ • x) 0 := by rw [← powGL_smul_apply, smul_inv_smul]
    have h2 : (ϖ : F) ^ m ≠ 0 := pow_ne_zero _ ϖ.ne_zero
    refine mul_left_cancel₀ h2 ?_
    have h3 : x' 0 = ϖ ^ m' * ((powGL ϖ m)⁻¹ • x) 0 := powGL_smul_apply ϖ m' _ 0
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hm.le, h3, mul_left_comm, ← h1]
  have hval : valuation F (x' 0) ≤ uniformizer F ^ (-ψ.conductorExponent) := by
    rw [hx', map_mul, map_pow, hϖ.valuation_eq, ← zpow_natCast]
    refine (mul_le_mul_right hy _).trans ?_
    rw [← zpow_add₀ uniformizer_ne_zero]
    exact uniformizer_zpow_anti (by omega)
  have hax := ha x (mem_valuationBox.2 fun _ ↦ hy)
  have hbx := hb x' (mem_valuationBox.2 fun i ↦ by
    obtain rfl := Subsingleton.elim i 0
    exact hval.trans (uniformizer_zpow_anti (by omega)))
  rw [columnRep_apply_eq_self_iff] at hax hbx
  rw [inv_smul_smul, Fin.last_zero, AddChar.eq_one_of_valuation_le h0 hψ1 hval, Circle.coe_one,
    one_smul] at hbx
  have h := hB.apply_leftCornerGL_one ((powGL ϖ m)⁻¹ • x) a b
  rw [hbx, hax, LinearMap.map_smulₛₗ₂, smul_eq_mul, ← sub_eq_zero, ← sub_one_mul] at h
  refine (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 fun h1 ↦ hy1 ?_)
  exact Circle.coe_eq_one.1 (by simpa using congrArg (starRingEnd ℂ) h1)

/-- The value of the stable form of `GL₂` at `ρ(diag(ϖ ^ m, 1)) v` for `v` spherical. -/
private theorem IsStableForm.apply_leftCornerGL_powGL {μ : Measure (Fin 1 → F)}
    [μ.IsAddHaarMeasure] {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hS : IsStableForm μ σ ψ B S)
    (hB : IsCornerScaled σ B s) (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {ϖ : Fˣ}
    (hϖ : IsUniformizer F ϖ) {v : V} (hv : ∀ k ∈ integralGL 𝒪[F] F (Fin 2), σ k v = v) (m : ℕ) :
    S (σ (leftCornerGL (powGL ϖ m) 0) v) (σ (leftCornerGL (powGL ϖ m) 0) v) =
      ((Nat.card 𝓀[F] : ℂ) ^ (m * s))⁻¹ *
        ∫ x in (valuationBox F (Fin 1) (-ψ.conductorExponent - 1) : Set (Fin 1 → F)),
          B v (columnRep σ ψ (powGL ϖ m)⁻¹ (.ofAdd x) v) ∂μ := by
  set w := σ (leftCornerGL (powGL ϖ m) 0) v
  have hfix (g : GL (Fin 1) F) (hg : g ∈ integralGL 𝒪[F] F (Fin 1)) :
      σ (leftCornerGL g 0) w = w := by
    have hcomm := (GeneralLinearGroup.commute_of_subsingleton g (powGL ϖ m)).eq
    have hmul : leftCornerGL g 0 * leftCornerGL (powGL ϖ m) 0 =
        leftCornerGL (powGL ϖ m) 0 * leftCornerGL g 0 := by
      simp [hcomm]
    rw [← mul_apply_eq_comp, ← map_mul, hmul, map_mul, mul_apply_eq_comp,
      hv _ (by simpa using leftCornerGL_mem_integralGL hg 0)]
  obtain ⟨m', hm', h1⟩ :=
    ((eventually_ge_atTop (ψ.conductorExponent + 1).toNat).and (hS w w 1)).exists
  rw [setIntegral_apply_columnRep_eq μ hB hψ hψ1 1 (r := 1) fun c hc ↦ ?_] at h1
  · simp only [one_smul, Set.preimage_id'] at h1
    rw [Set.inter_eq_self_of_subset_right (fun x hx ↦ valuationBox_anti (by omega) hx)] at h1
    rw [← h1, ← integral_const_mul]
    congr 1 with x
    have hdet : ((absDet (powGL ϖ m) : ℝ) : ℂ) ^ s = ((Nat.card 𝓀[F] : ℂ) ^ (m * s))⁻¹ := by
      rw [powGL, absDet_diagonal_mulSingle_pow hϖ, pow_mul]
      simp
    rw [hB.apply_columnRep_one, hdet]
  · obtain ⟨g, hg, hgx⟩ :=
      exists_mem_integralGL_smul_eq_add_single_dotProduct (F := F) (Fin.last 0) hc
    exact ⟨g, hg, hgx, by simpa using hg, hfix g hg, hfix g hg⟩

/-- **Summability for `GL₂`.** -/
private theorem IsStableForm.summable {μ : Measure (Fin 1 → F)} [μ.IsAddHaarMeasure]
    {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hS : IsStableForm μ σ ψ B S) (hB : IsCornerScaled σ B s)
    (hBs : B.IsPosSemidef) (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ)
    {v : V} (hv : ∀ k ∈ integralGL 𝒪[F] F (Fin 2), σ k v = v) :
    Summable fun m : ℕ ↦ (Nat.card 𝓀[F] : ℝ) ^ (m * s) *
      (S (σ (leftCornerGL (powGL ϖ m) 0) v) (σ (leftCornerGL (powGL ϖ m) 0) v)).re := by
  choose e he hint heB _ using fun m : ℕ ↦ exists_average_apply μ σ hψ (powGL ϖ m)⁻¹
    hB.apply_leftCornerGL_one (-ψ.conductorExponent - 1)
  have hq : (Nat.card 𝓀[F] : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hval (m : ℕ) : S (σ (leftCornerGL (powGL ϖ m) 0) v) (σ (leftCornerGL (powGL ϖ m) 0) v) =
      ((Nat.card 𝓀[F] : ℂ) ^ (m * s))⁻¹ *
        ((μ.real (valuationBox F (Fin 1) (-ψ.conductorExponent - 1)) : ℂ) *
          B (e m v) (e m v)) := by
    rw [hS.apply_leftCornerGL_powGL hB hψ hψ1 hϖ hv m, hint]
  have horth : Pairwise fun m m' ↦ B (e m v) (e m' v) = 0 := by
    intro m m' hm
    rcases lt_or_gt_of_ne hm with hm | hm
    · exact apply_eq_zero_of_columnRep_eq_self hψ hψ1 hB hϖ hm (fun x hx ↦ he m x hx v)
        fun x hx ↦ he m' x hx v
    · rw [← hBs.isSymm.eq, apply_eq_zero_of_columnRep_eq_self hψ hψ1 hB hϖ hm
        (fun x hx ↦ he m' x hx v) fun x hx ↦ he m x hx v, map_zero]
  have hterm (m : ℕ) : (Nat.card 𝓀[F] : ℝ) ^ (m * s) *
      (S (σ (leftCornerGL (powGL ϖ m) 0) v) (σ (leftCornerGL (powGL ϖ m) 0) v)).re =
        μ.real (valuationBox F (Fin 1) (-ψ.conductorExponent - 1)) * (B (e m v) (e m v)).re := by
    rw [← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, hval]
    push_cast
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ hq)]
  simp only [hterm]
  refine Summable.mul_left _ (summable_of_sum_le (c := (B v v).re)
    (fun m ↦ (Complex.nonneg_iff.1 (hBs.nonneg _)).1) fun t ↦ ?_)
  exact B.sum_re_apply_self_le_re_apply_self (fun u v ↦ (hBs.isSymm.eq v u).symm)
    (fun u ↦ (Complex.nonneg_iff.1 (hBs.nonneg u)).1) horth (fun m ↦ heB m v v) t

end GL2

/-! ### The general case -/

omit [MeasurableSpace F] [BorelSpace F] [ρ.IsSmooth] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] in
/-- `mem_whittakerFunctionals_iff_comp_stabilizeGL` for a character with values in the unit
circle. -/
private theorem mem_whittakerFunctionals_circle_iff {φ : V →ₗ[ℂ] ℂ} :
    φ ∈ ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ) ↔
      (∀ x v, φ (ρ (leftCornerGL 1 x) v) = (ψ (x (Fin.last n)) : ℂ) * φ v) ∧
        φ ∈ whittakerFunctionals (n := n) (ρ.comp (stabilizeGL F (Nat.le_succ (n + 1))))
          (Circle.toUnits.compAddChar ψ) := by
  simpa only [MonoidHom.coe_compAddChar, Function.comp_apply, Circle.toUnits_apply,
    Units.val_mk0] using mem_whittakerFunctionals_iff_comp_stabilizeGL (ρ := ρ) (ℓ := φ)
      (ψ := Circle.toUnits.compAddChar ψ)

/-- The inductive form of the main theorem, for semidefinite forms that scale by `|det a| ^ s`. -/
private theorem exists_form_of_isCornerScaled (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {ϖ : Fˣ}
    (hϖ : IsUniformizer F ϖ) (hBs : B.IsPosSemidef) (hB : IsCornerScaled ρ B s) :
    ∃ H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, H.IsPosSemidef ∧
      (∀ v, H v ∈ ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ)) ∧
      (∀ v, B v v = 0 → H v v = 0) ∧
      (∀ φ ∈ ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ),
        (∀ v, B v v = 0 → φ v = 0) → ∀ v, H v v = 0 → φ v = 0) ∧
      ∀ v, (∀ k ∈ integralGL 𝒪[F] F (Fin (n + 2)), ρ k v = v) →
        Summable fun m : ℕ ↦ (Nat.card 𝓀[F] : ℝ) ^ (m * (s + n)) *
          (H (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle 0 (ϖ ^ m))) v)
            (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle 0 (ϖ ^ m))) v)).re := by
  induction n generalizing B s with
  | zero =>
    let μ : Measure (Fin 1 → F) := Measure.addHaar
    obtain ⟨S, hS⟩ := exists_isStableForm μ hB hψ hψ1
    have hSs := hS.isPosSemidef μ hB hBs hψ
    refine ⟨S, hSs, fun v ↦ mem_whittakerFunctionals_circle_iff.2
      ⟨fun x w ↦ hS.apply_leftCornerGL_one μ hB hψ v w x, ?_⟩,
      fun v ↦ hS.apply_self_eq_zero μ hB hBs hψ, fun φ hφ hφB v ↦ hS.apply_eq_zero μ hB hψ
        (mem_whittakerFunctionals_circle_iff.1 hφ).1 hφB, fun v hv ↦ ?_⟩
    · rw [whittakerFunctionals_fin_one]
      exact Submodule.mem_top
    · simpa only [powGL, leftCornerGL_diagGL_mulSingle, Fin.castSucc_zero, add_zero] using
        hS.summable hB hBs hψ hψ1 hϖ hv
  | succ n ih =>
    let μ : Measure (Fin (n + 2) → F) := Measure.addHaar
    obtain ⟨S, hS⟩ := exists_isStableForm μ hB hψ hψ1
    have hSs := hS.isPosSemidef μ hB hBs hψ
    have hS1 := hS.apply_leftCornerGL_one μ hB hψ
    have : IsSmooth (ρ.comp (stabilizeGL F (Nat.le_succ (n + 2)))) := IsSmooth.comp
      ((continuous_id.leftCornerGL continuous_const).congr fun g ↦ leftCornerGL_zero g)
    obtain ⟨H, hHs, hHW, hHB, hHφ, hH⟩ := ih (ρ := ρ.comp (stabilizeGL F (Nat.le_succ (n + 2))))
      hSs (hS.isCornerScaled μ hB)
    have hH1 (v : V) (x : Fin (n + 2) → F) (w : V) :
        H v (ρ (leftCornerGL 1 x) w) = (ψ (x (Fin.last (n + 1))) : ℂ) * H v w := by
      have hz : S (ρ (leftCornerGL 1 x) w - (ψ (x (Fin.last (n + 1))) : ℂ) • w)
          (ρ (leftCornerGL 1 x) w - (ψ (x (Fin.last (n + 1))) : ℂ) • w) = 0 := by
        rw [map_sub, hS1, map_smul, smul_eq_mul, sub_self]
      have h := hHs.apply_eq_zero_of_apply_self_eq_zero (hHB _ hz) v
      rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
    refine ⟨H, hHs, fun v ↦ mem_whittakerFunctionals_circle_iff.2 ⟨hH1 v, hHW v⟩,
      fun v hv ↦ hHB v (hS.apply_self_eq_zero μ hB hBs hψ hv), fun φ hφ hφB ↦ ?_, fun v hv ↦ ?_⟩
    · have h := mem_whittakerFunctionals_circle_iff.1 hφ
      exact hHφ φ h.2 fun v ↦ hS.apply_eq_zero μ hB hψ h.1 hφB
    · have h := hH v fun k hk ↦ by
        rw [MonoidHom.comp_apply, ← leftCornerGL_zero]
        exact hv _ (by simpa using leftCornerGL_mem_integralGL hk 0)
      simpa only [MonoidHom.comp_apply, ← leftCornerGL_zero, leftCornerGL_diagGL_mulSingle,
        Fin.castSucc_zero, add_right_comm s 1 n, add_assoc] using h

omit [MeasurableSpace F] [BorelSpace F] in
/-- **A positive semidefinite form whose partial evaluations are Whittaker functionals.** Let `ρ`
be a smooth representation of `GLₙ₊₂(F)` and `B` a positive semidefinite form that is invariant
under the matrices `[[a, x], [0, 1]]`, for instance a `ρ`-invariant one. Then there is a positive
semidefinite form `H` with the following properties:

* every `H v` is a Whittaker functional for `ψ`;
* null vectors of `B` are null vectors of `H`;
* a Whittaker functional that vanishes on the null vectors of `B` vanishes on those of `H`;
* if `v` is fixed by `GLₙ₊₂(𝒪)`, then `∑ₘ q ^ (m n) H (ρ(dₘ) v, ρ(dₘ) v)` converges, where
  `dₘ = diag(ϖ ^ m, 1, …, 1)`. -/
theorem exists_isPosSemidef_mem_whittakerFunctionals_summable (hψ1 : ψ ≠ 1)
    {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) (hBs : B.IsPosSemidef)
    (hB : ∀ (a : GL (Fin (n + 1)) F) (x : Fin (n + 1) → F) (v w : V),
      B (ρ (leftCornerGL a x) v) (ρ (leftCornerGL a x) w) = B v w) :
    ∃ H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ, H.IsPosSemidef ∧
      (∀ v, H v ∈ ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ)) ∧
      (∀ v, B v v = 0 → H v v = 0) ∧
      (∀ φ ∈ ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ),
        (∀ v, B v v = 0 → φ v = 0) → ∀ v, H v v = 0 → φ v = 0) ∧
      ∀ v, (∀ k ∈ integralGL 𝒪[F] F (Fin (n + 2)), ρ k v = v) →
        Summable fun m : ℕ ↦ (Nat.card 𝓀[F] : ℝ) ^ (m * n) *
          (H (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle 0 (ϖ ^ m))) v)
            (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle 0 (ϖ ^ m))) v)).re := by
  by_cases hρ : ρ.IsWhittakerGeneric (Circle.toUnits.compAddChar ψ)
  swap
  · have hW := not_not.1 (isWhittakerGeneric_iff_ne_bot.not.1 hρ)
    exact ⟨0, LinearMap.isPosSemidef_zero, fun _ ↦ zero_mem _, fun _ _ ↦ rfl,
      fun φ hφ _ _ _ ↦ by simp [(Submodule.eq_bot_iff _).1 hW φ hφ], fun _ _ ↦ by simp⟩
  have hψ := hρ.continuous_addChar
  borelize F
  simpa only [zero_add] using exists_form_of_isCornerScaled (s := 0) hψ hψ1 hϖ hBs
    fun a x v w ↦ by rw [hB, pow_zero, one_mul]

end Representation
