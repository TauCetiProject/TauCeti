/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.AbsDet
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.RepresentationTheory.Whittaker.Model
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import Mathlib.NumberTheory.LocalField.Basic
import TauCeti.Analysis.RCLike.SesquilinearForm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.LastColumn
import TauCeti.MeasureTheory.Group.TypeTags
import TauCeti.MeasureTheory.Measure.Haar.DistribChar.LinearEquiv
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.LocalField.AddChar.StableIntegral
import TauCeti.NumberTheory.LocalField.Haar.AbsDet
import TauCeti.NumberTheory.LocalField.Haar.Character
import TauCeti.RepresentationTheory.Smooth.Averaging.Integral
import TauCeti.RepresentationTheory.Smooth.Character
import TauCeti.RepresentationTheory.Whittaker.LocalField
import TauCeti.Topology.Algebra.AddChar
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Corner
import TauCeti.Topology.Instances.Matrix

/-!
# An inner product on the Whittaker model of a unitary representation of `GLₙ`

Let `F` be a nonarchimedean local field with residue field of `q` elements, `ψ` a nontrivial
additive character of `F`, and `ρ` a smooth representation of `GLₙ₊₂(F)` with a positive
semidefinite form `B` that is invariant under the matrices `[[a, x], [0, 1]]`. This file constructs
a second positive semidefinite form `H` for which every `H v` is a Whittaker functional. So `H` is
an inner product on the Whittaker model. The main estimate is that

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

/-- The homomorphism `x ↦ [[1, A x], [0, 1]]`. -/
private noncomputable def columnHom (A : GL (Fin n) F) :
    Multiplicative (Fin n → F) →* GL (Fin (n + 1)) F where
  toFun x := leftCornerGL 1 (A • x.toAdd)
  map_one' := by rw [toAdd_one, smul_zero, leftCornerGL_one_zero]
  map_mul' x y := by
    rw [toAdd_mul, leftCornerGL_mul_leftCornerGL, mul_one, Units.val_one, one_mulVec, smul_add,
      add_comm (A • x.toAdd)]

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
  rw [columnRep, charTwist_apply_apply]
  rfl

private theorem isSmooth_columnRep (ρ : Representation ℂ (GL (Fin (n + 2)) F) V) [ρ.IsSmooth]
    {ψ : AddChar F Circle} (hψ : Continuous ψ) (A : GL (Fin (n + 1)) F) :
    (columnRep ρ ψ A).IsSmooth := by
  have h1 : Representation.IsSmooth (ρ.comp (columnHom A)) := IsSmooth.comp
    (Continuous.leftCornerGL (f := fun _ ↦ 1) continuous_const (continuous_toAdd.const_smul A))
  refine IsSmoothCharacter.isSmooth_charTwist ?_ _
  rw [isSmoothCharacter_iff]
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h := AddChar.setOf_eq_one_mem_nhds_zero hψ
  have h2 : Tendsto (fun x : Multiplicative (Fin (n + 1) → F) ↦ x.toAdd (Fin.last n)) (𝓝 1)
      (𝓝 0) := ((_root_.continuous_apply _).comp continuous_toAdd).tendsto' _ _ rfl
  filter_upwards [h2 h] with x hx
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  simp_all [columnChar, AddChar.map_neg_eq_inv]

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
      ∀ (φ : V →ₗ[ℂ] ℂ) (v : V), (∀ x ∈ valuationBox F (Fin (n + 1)) r,
        φ (columnRep ρ ψ A (.ofAdd x) v) = φ v) → φ (e v) = φ v := by
  have := isSmooth_columnRep ρ hψ A
  let K : Subgroup (Multiplicative (Fin (n + 1) → F)) :=
    AddSubgroup.toSubgroup (valuationBox F (Fin (n + 1)) r)
  have : CompactSpace K := isCompact_iff_compactSpace.1
    (isCompact_valuationBox (K := F) (ι := Fin (n + 1)) r)
  have : Measure.IsMulRightInvariant (G := Multiplicative (Fin (n + 1) → F)) μ :=
    ⟨fun g ↦ map_add_right_eq_self μ g.toAdd⟩
  have hK : HasUnitProOrder ℂ K := hasUnitProOrder_of_algebra ℂ
  refine ⟨smoothAverage ((columnRep ρ ψ A).comp K.subtype) hK, fun x hx v ↦ ?_, fun φ v ↦ ?_,
    fun φ v hφ ↦ ?_⟩
  · exact apply_smoothAverage_apply ((columnRep ρ ψ A).comp K.subtype) hK ⟨.ofAdd x, hx⟩ v
  · exact (columnRep ρ ψ A).setIntegral_apply_apply_eq_measureReal_smul_smoothAverage
      (G := Multiplicative (Fin (n + 1) → F)) μ K hK φ v
  · exact map_smoothAverage_of_forall_apply_eq _ hK φ fun k ↦ hφ k.val.toAdd k.property

/-- **The average of a semidefinite form.** With the projector `e` of `exists_average`, the integral
of `B (v, τ x w)` is the volume of the box times `B (e v, e w)`. -/
private theorem exists_average_apply (μ : Measure (Fin (n + 1) → F)) [μ.IsAddHaarMeasure]
    (ρ : Representation ℂ (GL (Fin (n + 2)) F) V) [ρ.IsSmooth] {ψ : AddChar F Circle}
    (hψ : Continuous ψ) (A : GL (Fin (n + 1)) F) {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hBs : B.IsSymm)
    (hB : ∀ x v w, B (ρ (leftCornerGL 1 x) v) (ρ (leftCornerGL 1 x) w) = B v w) (r : ℤ) :
    ∃ e : V →ₗ[ℂ] V,
      (∀ x ∈ valuationBox F (Fin (n + 1)) r, ∀ v, columnRep ρ ψ A (.ofAdd x) (e v) = e v) ∧
      (∀ v w, ∫ x in (valuationBox F (Fin (n + 1)) r : Set (Fin (n + 1) → F)),
          B v (columnRep ρ ψ A (.ofAdd x) w) ∂μ =
            (μ.real (valuationBox F (Fin (n + 1)) r) : ℂ) * B (e v) (e w)) ∧
      (∀ v w, B (e v) (e w) = B (e v) w) ∧
      ∀ (φ : V →ₗ[ℂ] ℂ) (v : V), (∀ x ∈ valuationBox F (Fin (n + 1)) r,
        φ (columnRep ρ ψ A (.ofAdd x) v) = φ v) → φ (e v) = φ v := by
  obtain ⟨e, he, hint, hφ⟩ := exists_average μ ρ hψ A r
  have hB' (x : Fin (n + 1) → F) (v w : V) :
      B (columnRep ρ ψ A (.ofAdd x) v) (columnRep ρ ψ A (.ofAdd x) w) = B v w := by
    rw [columnRep_apply, columnRep_apply, map_smul, LinearMap.map_smulₛₗ₂, hB, smul_smul,
      ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]
  have h1 (v w : V) : B (e v) (e w) = B (e v) w := hφ (B (e v)) w fun x hx ↦ by
    conv_lhs => rw [← he x hx v]
    exact hB' x _ _
  refine ⟨e, he, fun v w ↦ ?_, h1, hφ⟩
  rw [hint, ← hBs.eq, ← h1, hBs.eq]

/-! ### Stability -/

/-- `B` is multiplied by `|det a| ^ s` under the matrices `[[a, x], [0, 1]]`. -/
private def IsCornerScaled (ρ : Representation ℂ (GL (Fin (n + 1)) F) V)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (s : ℕ) : Prop :=
  ∀ (a : GL (Fin n) F) (x : Fin n → F) (v w : V),
    B (ρ (leftCornerGL a x) v) (ρ (leftCornerGL a x) w) = ((absDet a : ℝ) : ℂ) ^ s * B v w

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
  have key := setIntegral_addChar_mul_eq_setIntegral_inter μ (ψ := ψ⁻¹)
    (hψ.inv.congr fun x ↦ (AddChar.inv_apply' ψ x).symm) (by simpa)
    (Fin.last n) r (L := (valuationBox F (Fin (n + 1)) R).comap
      (DistribSMul.toAddMonoidHom (Fin (n + 1) → F) A))
    ((Homeomorph.smul A).isClosedEmbedding.isCompact_preimage (isCompact_valuationBox R))
    (f := fun x ↦ B v (ρ (leftCornerGL 1 x) w)) ?_ ?_
  · simp only [columnRep_apply, map_smul, smul_eq_mul, one_smul]
    rwa [AddChar.conductorExponent_inv] at key
  · exact ((ρ.isLocallyConstant_orbit w).comp (B v)).continuous.comp
      (Continuous.leftCornerGL (f := fun _ ↦ 1) continuous_const continuous_id)
  · intro c hc
    obtain ⟨g, hg, hgx, hgA, hgv, hgw⟩ := h c hc
    refine ⟨g, absDet_eq_one_of_mem_integralGL hg, hgx, fun x ↦ ?_, fun x _ ↦ ?_⟩
    · have : A • g • x = (A * g * A⁻¹) • A • x := by simp [mul_smul]
      simp only [AddSubgroup.mem_comap, DistribSMul.toAddMonoidHom_apply, this]
      exact smul_mem_valuationBox_iff hgA
    · have hcomm : leftCornerGL 1 (g • x) * leftCornerGL g 0 =
          leftCornerGL g 0 * leftCornerGL 1 x := by
        simp [Units.smul_def]
      have h2 := hB g 0 v (ρ (leftCornerGL 1 x) w)
      rw [absDet_eq_one_of_mem_integralGL hg, hgv, ← mul_apply_eq_comp, ← map_mul, ← hcomm,
        map_mul, mul_apply_eq_comp, hgw] at h2
      simpa using h2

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

/-- The values of a stable form are given by averages over a large box. -/
private theorem IsStableForm.exists_average {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hS : IsStableForm μ ρ ψ B S) (hB : IsCornerScaled ρ B s) (hBs : B.IsSymm)
    (hψ : Continuous ψ) (v w : V) (y : Fin (n + 1) → F) :
    ∃ (e : V →ₗ[ℂ] V) (c : ℝ), 0 < c ∧ S v w = c * B (e v) (e w) ∧ S w v = c * B (e w) (e v) ∧
      S v v = c * B (e v) (e v) ∧ S v (ρ (leftCornerGL 1 y) w) =
        c * B (e v) (e (ρ (leftCornerGL 1 y) w)) ∧
      (∀ u, ρ (leftCornerGL 1 y) (e u) = (ψ (y (Fin.last n)) : ℂ) • e u) ∧
      (∀ v w, B (e v) (e w) = B (e v) w) ∧
      ∀ (φ : V →ₗ[ℂ] ℂ) (v : V), (∀ x, φ (ρ (leftCornerGL 1 x) v) =
        (ψ (x (Fin.last n)) : ℂ) * φ v) → φ (e v) = φ v := by
  obtain ⟨m₀, hm₀⟩ := (isCompact_singleton (x := y)).exists_subset_valuationBox
  obtain ⟨m, hm, h1, h2, h3, h4⟩ := ((eventually_ge_atTop (-m₀).toNat).and ((hS v w 1).and
    ((hS w v 1).and ((hS v v 1).and (hS v (ρ (leftCornerGL 1 y) w) 1))))).exists
  have hy : y ∈ valuationBox F (Fin (n + 1)) (-m) := valuationBox_anti (by omega) (hm₀ rfl)
  obtain ⟨e, he, hint, heB, hφ⟩ := exists_average_apply μ ρ hψ 1 hBs
    (fun x v w ↦ by simpa using hB 1 x v w) (-m)
  simp only [one_smul, Set.preimage_id', hint] at h1 h2 h3 h4
  refine ⟨e, _, ?_, h1.symm, h2.symm, h3.symm, h4.symm, fun u ↦ ?_, heB, fun φ u hu ↦ ?_⟩
  · exact ENNReal.toReal_pos ((isOpen_valuationBox _).measure_pos μ ⟨0, zero_mem _⟩).ne'
      (isCompact_valuationBox _).measure_lt_top.ne
  · conv_rhs => rw [← he y hy u, columnRep_apply, one_smul, smul_smul, ← Circle.coe_mul,
      AddChar.inv_apply', mul_inv_cancel, Circle.coe_one, one_smul]
  · refine hφ φ u fun x _ ↦ ?_
    rw [columnRep_apply, one_smul, map_smul, hu, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
      AddChar.inv_apply', inv_mul_cancel, Circle.coe_one, one_mul]

omit [MeasurableSpace F] [BorelSpace F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] in
/-- A semidefinite form vanishes against its null vectors. -/
private theorem apply_eq_zero_of_apply_self_eq_zero {H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hH : H.IsPosSemidef) {w : V} (hw : H w w = 0) (v : V) : H v w = 0 := by
  rw [← hH.isSymm.eq, (H.forall_apply_eq_zero_iff_re_apply_self_eq_zero
    (fun u v ↦ (hH.isSymm.eq v u).symm) fun u ↦ (Complex.nonneg_iff.1 (hH.nonneg u)).1).2
      (by rw [hw, map_zero]) v, map_zero]

private theorem IsStableForm.isPosSemidef {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hS : IsStableForm μ ρ ψ B S) (hB : IsCornerScaled ρ B s) (hBs : B.IsPosSemidef)
    (hψ : Continuous ψ) : S.IsPosSemidef where
  eq v w := by
    obtain ⟨e, c, -, h1, h2, -⟩ := hS.exists_average μ hB hBs.isSymm hψ v w 0
    rw [h1, h2, map_mul, hBs.isSymm.eq, Complex.conj_ofReal]
  nonneg v := by
    obtain ⟨e, c, hc, h1, -⟩ := hS.exists_average μ hB hBs.isSymm hψ v v 0
    rw [h1]
    exact mul_nonneg (by exact_mod_cast hc.le) (hBs.nonneg _)

/-- The stable form transforms under the last column by `ψ(yₙ)`. -/
private theorem IsStableForm.apply_leftCornerGL_one {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hS : IsStableForm μ ρ ψ B S) (hB : IsCornerScaled ρ B s) (hBs : B.IsPosSemidef)
    (hψ : Continuous ψ) (v w : V) (y : Fin (n + 1) → F) :
    S v (ρ (leftCornerGL 1 y) w) = (ψ (y (Fin.last n)) : ℂ) * S v w := by
  obtain ⟨e, c, -, h1, -, -, h2, he, heB, -⟩ := hS.exists_average μ hB hBs.isSymm hψ v w y
  have h3 := hB 1 y (e v) w
  rw [he, LinearMap.map_smulₛₗ₂, map_one, NNReal.coe_one, Complex.ofReal_one, one_pow, one_mul,
    ← Circle.coe_inv_eq_conj, smul_eq_mul] at h3
  rw [h2, h1, heB, heB, ← h3, mul_left_comm, ← mul_assoc (ψ _ : ℂ), ← Circle.coe_mul,
    mul_inv_cancel, Circle.coe_one, one_mul]

/-- Null vectors of `B` are null vectors of the stable form. -/
private theorem IsStableForm.apply_self_eq_zero {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hS : IsStableForm μ ρ ψ B S) (hB : IsCornerScaled ρ B s) (hBs : B.IsPosSemidef)
    (hψ : Continuous ψ) {v : V} (hv : B v v = 0) : S v v = 0 := by
  obtain ⟨e, c, -, h1, -, -, -, -, heB, -⟩ := hS.exists_average μ hB hBs.isSymm hψ v v 0
  rw [h1, heB, apply_eq_zero_of_apply_self_eq_zero hBs hv, mul_zero]

/-- A linear form that transforms under the last column by `ψ(xₙ)` and vanishes on the null vectors
of `B` vanishes on those of the stable form. -/
private theorem IsStableForm.apply_eq_zero {S : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    (hS : IsStableForm μ ρ ψ B S) (hB : IsCornerScaled ρ B s) (hBs : B.IsPosSemidef)
    (hψ : Continuous ψ) {φ : V →ₗ[ℂ] ℂ} (hφ : ∀ x v, φ (ρ (leftCornerGL 1 x) v) =
      (ψ (x (Fin.last n)) : ℂ) * φ v) (hφB : ∀ v, B v v = 0 → φ v = 0) {v : V} (hv : S v v = 0) :
    φ v = 0 := by
  obtain ⟨e, c, hc, h1, -, -, -, -, -, he⟩ := hS.exists_average μ hB hBs.isSymm hψ v v 0
  rw [← he φ v fun x ↦ hφ x v]
  refine hφB _ ((mul_eq_zero.1 (h1.symm.trans hv)).resolve_left ?_)
  exact_mod_cast hc.ne'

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
  have hm : MeasurableSet (valuationBox F (Fin (n + 1)) (-m) : Set (Fin (n + 1) → F)) :=
    (isOpen_valuationBox _).measurableSet
  have hm' : MeasurableSet ((A • ·) ⁻¹' (valuationBox F (Fin (n + 1)) (-m) :
      Set (Fin (n + 1) → F))) := (continuous_const_smul A).measurable hm
  have hpt (x : Fin (n + 1) → F) : B (ρ (leftCornerGL A 0) v)
      (columnRep ρ ψ 1 (.ofAdd (A • x)) (ρ (leftCornerGL A 0) w)) =
        ((absDet A : ℝ) : ℂ) ^ s * B v (columnRep ρ ψ 1 (.ofAdd x) w) := by
    have hcomm : leftCornerGL 1 (A • x) * leftCornerGL A 0 =
        leftCornerGL A 0 * leftCornerGL 1 x := by
      simp [Units.smul_def]
    rw [columnRep_apply, columnRep_apply, one_smul, one_smul, hlast, ← mul_apply_eq_comp, ← map_mul,
      hcomm, map_mul, mul_apply_eq_comp, map_smul, hB, map_smul, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
  have hdet : ((absDet A : ℝ) : ℂ) ≠ 0 := coe_absDet_ne_zero A
  have hsub := integral_comp_smul_addHaar A μ ((valuationBox F (Fin (n + 1)) (-m) :
    Set (Fin (n + 1) → F)).indicator fun x ↦ B (ρ (leftCornerGL A 0) v)
      (columnRep ρ ψ 1 (.ofAdd x) (ρ (leftCornerGL A 0) w)))
  simp only [one_smul, Set.preimage_id'] at h1
  rw [integral_indicator hm, h1] at hsub
  have hind : ∀ x, (valuationBox F (Fin (n + 1)) (-m) : Set (Fin (n + 1) → F)).indicator
      (fun x ↦ B (ρ (leftCornerGL A 0) v) (columnRep ρ ψ 1 (.ofAdd x) (ρ (leftCornerGL A 0) w)))
        (A • x) = ((A • ·) ⁻¹' (valuationBox F (Fin (n + 1)) (-m) :
          Set (Fin (n + 1) → F))).indicator
            (fun x ↦ ((absDet A : ℝ) : ℂ) ^ s * B v (columnRep ρ ψ 1 (.ofAdd x) w)) x := by
    intro x
    by_cases hx : A • x ∈ valuationBox F (Fin (n + 1)) (-m)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (s := (A • ·) ⁻¹' _) hx, hpt]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (s := (A • ·) ⁻¹' _) hx]
  simp only [hind] at hsub
  rw [integral_indicator hm', integral_const_mul, h2, ← absDet_apply, NNReal.smul_def,
    Complex.real_smul, NNReal.coe_inv, Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ hdet] at hsub
  have hdetA : absDet A = absDet a := by rw [absDet_apply, det_leftCornerGL, absDet_apply]
  rw [MonoidHom.comp_apply, ← leftCornerGL_zero, ← hsub, hdetA]
  ring

/-! ### Summability for `GL₂` -/

omit [MeasurableSpace F] [BorelSpace F] in
/-- The modulus of `diag(ϖ ^ m, 1, …, 1)`. -/
private theorem absDet_diagonal_mulSingle {ϖ : Fˣ} (hϖ : IsUniformizer F ϖ) (n m : ℕ) :
    ((absDet (GeneralLinearGroup.diagonal
      (Pi.mulSingle 0 (ϖ ^ m) : Fin (n + 1) → Fˣ)) : ℝ) : ℂ) =
        ((Nat.card 𝓀[F] : ℂ) ^ m)⁻¹ := by
  rw [absDet_diagGL, Finset.prod_eq_single 0 (fun i _ hi ↦ by
    rw [Pi.mulSingle_eq_of_ne hi, map_one]) (by simp), Pi.mulSingle_eq_same, map_pow,
    distribHaarChar_of_isUniformizer hϖ]
  simp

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
  simp [powGL, Units.smul_def, GeneralLinearGroup.diagonal, mulVec_diagonal]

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
  rw [columnRep_apply, inv_smul_smul, AddChar.inv_apply', Fin.last_zero,
    AddChar.eq_one_of_valuation_le h0 hψ1 hval, inv_one, Circle.coe_one, one_smul] at hbx
  rw [columnRep_apply, AddChar.inv_apply'] at hax
  have hax' : σ (leftCornerGL 1 ((powGL ϖ m)⁻¹ • x)) a = (ψ y : ℂ) • a := by
    conv_rhs => rw [← hax, smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]
  have h := hB 1 ((powGL ϖ m)⁻¹ • x) a b
  rw [map_one, NNReal.coe_one, Complex.ofReal_one, one_pow, one_mul, hbx, hax',
    LinearMap.map_smulₛₗ₂, smul_eq_mul, ← sub_eq_zero, ← sub_one_mul] at h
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
    have hcomm : g * powGL ϖ m = powGL ϖ m * g := by
      ext i j
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      simp [Matrix.mul_apply, mul_comm]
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
    have hcomm : leftCornerGL 1 x * leftCornerGL (powGL ϖ m) 0 =
        leftCornerGL (powGL ϖ m) 0 * leftCornerGL 1 ((powGL ϖ m)⁻¹ • x) := by
      rw [leftCornerGL_mul_leftCornerGL, leftCornerGL_mul_leftCornerGL, one_mul, mul_one,
        mulVec_zero, zero_add x, ← smul_eq_mulVec, ← Units.smul_def, smul_inv_smul, add_zero x]
    have hdet : ((absDet (powGL ϖ m) : ℝ) : ℂ) ^ s = ((Nat.card 𝓀[F] : ℂ) ^ (m * s))⁻¹ := by
      rw [powGL, absDet_diagonal_mulSingle hϖ 0 m, inv_pow, pow_mul]
    rw [columnRep_apply, columnRep_apply, one_smul, ← mul_apply_eq_comp, ← map_mul, hcomm, map_mul,
      mul_apply_eq_comp, map_smul, hB, map_smul, hdet, smul_eq_mul, smul_eq_mul, mul_left_comm]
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
  choose e he hint heB _ using fun m : ℕ ↦ exists_average_apply μ σ hψ (powGL ϖ m)⁻¹ hBs.isSymm
    (fun x v w ↦ by simpa using hB 1 x v w) (-ψ.conductorExponent - 1)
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

omit [MeasurableSpace F] [BorelSpace F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [ρ.IsSmooth] in
/-- A linear form is a Whittaker functional if it is one for the next smaller group and transforms
by `ψ` under the last column. -/
private theorem mem_whittakerFunctionals_of_comp_stabilizeGL {φ : V →ₗ[ℂ] ℂ}
    (h1 : ∀ x v, φ (ρ (leftCornerGL 1 x) v) = (ψ (x (Fin.last n)) : ℂ) * φ v)
    (h2 : φ ∈ whittakerFunctionals (n := n) (ρ.comp (stabilizeGL F (Nat.le_succ (n + 1))))
      (Circle.toUnits.compAddChar ψ)) :
    φ ∈ ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ) := by
  rw [mem_whittakerFunctionals_iff] at h2 ⊢
  intro u hu v
  obtain ⟨⟨u', y⟩, h⟩ := UpperUnitriangularGroup.lastColumnEquiv.surjective ⟨u, hu⟩
  have hu' : u = leftCornerGL 1 y * leftCornerGL (u' : GL (Fin (n + 1)) F) 0 := by
    have := congrArg Subtype.val h
    simpa using this.symm
  have h3 := h2 u' u'.property v
  rw [MonoidHom.comp_apply, ← leftCornerGL_zero] at h3
  rw [hu', map_mul, mul_apply_eq_comp, h1, h3, Fin.sum_univ_castSucc]
  simp [AddChar.map_add_eq_mul, ← Fin.castSucc_succ, mul_left_comm, mul_assoc]

omit [MeasurableSpace F] [BorelSpace F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [ρ.IsSmooth] in
/-- A Whittaker functional is one for the next smaller group, and transforms by `ψ` under the last
column. -/
private theorem apply_leftCornerGL_of_mem_whittakerFunctionals {φ : V →ₗ[ℂ] ℂ}
    (h : φ ∈ ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ)) :
    (∀ x v, φ (ρ (leftCornerGL 1 x) v) = (ψ (x (Fin.last n)) : ℂ) * φ v) ∧
      φ ∈ whittakerFunctionals (n := n) (ρ.comp (stabilizeGL F (Nat.le_succ (n + 1))))
        (Circle.toUnits.compAddChar ψ) := by
  rw [mem_whittakerFunctionals_iff] at h ⊢
  refine ⟨fun x v ↦ ?_, fun u hu v ↦ ?_⟩
  · rw [h _ (leftCornerGL_mem_upperUnitriangularGroup_iff.2 (one_mem _)), Fin.sum_univ_castSucc]
    simp [← Fin.castSucc_succ, Fin.ext_iff]
  · rw [MonoidHom.comp_apply, ← leftCornerGL_zero,
      h _ (leftCornerGL_mem_upperUnitriangularGroup_iff.2 hu), Fin.sum_univ_castSucc]
    simp [← Fin.castSucc_succ]

omit [MeasurableSpace F] [BorelSpace F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] in
private theorem leftCornerGL_diagonal_mulSingle (ϖ : Fˣ) (n m : ℕ) :
    leftCornerGL (GeneralLinearGroup.diagonal (Pi.mulSingle 0 (ϖ ^ m) : Fin (n + 1) → Fˣ)) 0 =
      GeneralLinearGroup.diagonal (Pi.mulSingle 0 (ϖ ^ m) : Fin (n + 2) → Fˣ) := by
  rw [leftCornerGL_diagGL]
  congr 1
  ext i
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last, Pi.mulSingle_eq_of_ne (Fin.last_pos.ne')]
  | cast i =>
    rw [Fin.snoc_castSucc]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Pi.mulSingle_eq_same, Fin.castSucc_zero, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hi, Pi.mulSingle_eq_of_ne (Fin.castSucc_ne_zero_iff.2 hi)]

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
    refine ⟨S, hSs, fun v ↦ mem_whittakerFunctionals_of_comp_stabilizeGL
      (fun x w ↦ hS.apply_leftCornerGL_one μ hB hBs hψ v w x) ?_,
      fun v ↦ hS.apply_self_eq_zero μ hB hBs hψ, fun φ hφ hφB v ↦ hS.apply_eq_zero μ hB hBs hψ
        (apply_leftCornerGL_of_mem_whittakerFunctionals hφ).1 hφB, fun v hv ↦ ?_⟩
    · rw [mem_whittakerFunctionals_iff]
      intro u hu w
      have : u = 1 := by
        ext (i : Fin 1) (j : Fin 1)
        obtain rfl := Subsingleton.elim i 0
        obtain rfl := Subsingleton.elim j 0
        simpa using UpperUnitriangularGroup.apply_diag ⟨u, hu⟩ 0
      simp [this]
    · simpa only [powGL, leftCornerGL_diagonal_mulSingle, add_zero] using
        hS.summable hB hBs hψ hψ1 hϖ hv
  | succ n ih =>
    let μ : Measure (Fin (n + 2) → F) := Measure.addHaar
    obtain ⟨S, hS⟩ := exists_isStableForm μ hB hψ hψ1
    have hSs := hS.isPosSemidef μ hB hBs hψ
    have hS1 := hS.apply_leftCornerGL_one μ hB hBs hψ
    have : IsSmooth (ρ.comp (stabilizeGL F (Nat.le_succ (n + 2)))) := IsSmooth.comp
      ((continuous_id.leftCornerGL continuous_const).congr fun g ↦ leftCornerGL_zero g)
    obtain ⟨H, hHs, hHW, hHB, hHφ, hH⟩ := ih (ρ := ρ.comp (stabilizeGL F (Nat.le_succ (n + 2))))
      hSs (hS.isCornerScaled μ hB)
    have hH1 (v : V) (x : Fin (n + 2) → F) (w : V) :
        H v (ρ (leftCornerGL 1 x) w) = (ψ (x (Fin.last (n + 1))) : ℂ) * H v w := by
      have hz : S (ρ (leftCornerGL 1 x) w - (ψ (x (Fin.last (n + 1))) : ℂ) • w)
          (ρ (leftCornerGL 1 x) w - (ψ (x (Fin.last (n + 1))) : ℂ) • w) = 0 := by
        rw [map_sub, hS1, map_smul, smul_eq_mul, sub_self]
      have h := apply_eq_zero_of_apply_self_eq_zero hHs (hHB _ hz) v
      rwa [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
    refine ⟨H, hHs, fun v ↦ mem_whittakerFunctionals_of_comp_stabilizeGL (hH1 v) (hHW v),
      fun v hv ↦ hHB v (hS.apply_self_eq_zero μ hB hBs hψ hv), fun φ hφ hφB ↦ ?_, fun v hv ↦ ?_⟩
    · have h := apply_leftCornerGL_of_mem_whittakerFunctionals hφ
      exact hHφ φ h.2 fun v ↦ hS.apply_eq_zero μ hB hBs hψ h.1 hφB
    · have h := hH v fun k hk ↦ by
        rw [MonoidHom.comp_apply, ← leftCornerGL_zero]
        exact hv _ (by simpa using leftCornerGL_mem_integralGL hk 0)
      simpa only [MonoidHom.comp_apply, ← leftCornerGL_zero, leftCornerGL_diagonal_mulSingle,
        add_right_comm s 1 n, add_assoc] using h

omit [MeasurableSpace F] [BorelSpace F] in
/-- **An inner product on the Whittaker model.** Let `ρ` be a smooth representation of `GLₙ₊₂(F)`
and `B` a positive semidefinite form that is invariant under the matrices `[[a, x], [0, 1]]`, for
instance a `ρ`-invariant one. Then there is a positive semidefinite form `H` with the following
properties:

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
  have hψ := hρ.continuous
  borelize F
  simpa only [zero_add] using exists_form_of_isCornerScaled (s := 0) hψ hψ1 hϖ hBs
    fun a x v w ↦ by rw [hB, pow_zero, one_mul]

end Representation
