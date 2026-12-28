/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Node.DualPresentation
import TauCeti.RingTheory.Regular.LinearMap

/-!
# Residue of the dual of the section ideal at a pointed node

Write `R = A[Y][X] ⧸ (q(X,Y) - q(s,t))`, where `q(X,Y) = X² + γXY + δY²`. Let `J` be the
ideal of the section `(s,t)` and `D = Hom_R(J,R)`. The multiplication map embeds `R` into `D`.
Its cokernel is the residue line of the section, trivialized by the class of Knudsen's
generator `ε = sectionDualGenerator γ δ s t`.

* `sectionDualEquiv` gives each form unique coordinates `(r, α) : R × A` over the base.
  The form sends `j` to `rj + α ε(j)`. In particular the dual is free over `A`.
* `sectionDualEquiv_smul` describes the action of the node ring in these coordinates.
  Its first component involves the correction `K(z) = ε(z - ev(z))`.
* `sectionDualResidueEquiv` identifies the quotient by multiplication maps with `A`.
  The node ring acts on the quotient through section evaluation. For nonzero `A`, the
  residue sequence splits over `A` and admits no `R`-linear splitting.

The argument works over every commutative base. The syzygy description in
`exact_sectionIdealSyzygy_sectionDualPresentation` lets us read off the residue directly.
In a relation between the inclusion and `ε`, the coefficient of `ε` lies in `J`.

## References

* F. F. Knudsen, *A closer look at the stacks of stable pointed curves*, arXiv:1106.1588v2
  (2012), §3, pp. 11–12, Key Example and Proposition 3.1.
-/

public section

noncomputable section

namespace TauCeti.PointedNodeRing

variable {A : Type*} [CommRing A] (γ δ s t : A)

local notation "R" => PointedNodeRing γ δ s t
local notation "J" => sectionIdeal γ δ s t
local notation "D" => Module.Dual R J
local notation "ε" => sectionDualGenerator γ δ s t
local notation "ev" => sectionEval γ δ s t
local notation "a" => (algebraMap A R δ * coordY γ δ s t + algebraMap A R δ * algebraMap A R t +
  algebraMap A R γ * coordX γ δ s t)
local notation "b" => (coordX γ δ s t + algebraMap A R s + algebraMap A R γ * algebraMap A R t)
local notation "c" => (coordX γ δ s t - algebraMap A R s)
local notation "d" => (coordY γ δ s t - algebraMap A R t)

/-! ### Multiplication maps and the action on the second generator -/

/-- Multiplication on the section ideal, regarded as an element of its dual. -/
def sectionDualMul : R →ₗ[R] D :=
  LinearMap.toSpanSingleton R D (J).subtype

theorem sectionDualMul_eq (r : R) : sectionDualMul γ δ s t r = r • (J).subtype :=
  LinearMap.toSpanSingleton_apply _ _ _ _

@[simp]
theorem sectionDualMul_apply (r : R) (j : J) :
    sectionDualMul γ δ s t r j = r * (j : R) := by
  simp [sectionDualMul_eq]

@[simp]
theorem sectionDualMul_one : sectionDualMul γ δ s t 1 = (J).subtype := by
  simp [sectionDualMul_eq]

/-- Multiplication on the ideal detects elements of the node ring. -/
theorem sectionDualMul_injective : Function.Injective (sectionDualMul γ δ s t) := by
  intro r z h
  apply (isRegular_coordY_sub γ δ s t).right
  simpa only [sectionDualMul_apply] using
    LinearMap.congr_fun h ⟨d, coordY_sub_mem_sectionIdeal γ δ s t⟩

/-- The augmentation projection with values in the coordinate ideal `J = (u-s,v-t)`. -/
def sectionIdealProjection : R →ₗ[A] J :=
  ((LinearEquiv.ofEq _ _ (ker_sectionEval γ δ s t)).toLinearMap.restrictScalars A) ∘ₗ
    (ev).augmentationProjection

@[simp]
theorem coe_sectionIdealProjection (z : R) :
    (sectionIdealProjection γ δ s t z : R) = z - algebraMap A R (ev z) := by
  simp [sectionIdealProjection]

@[simp]
theorem sectionIdealProjection_coe (j : J) : sectionIdealProjection γ δ s t j = j := by
  ext
  simp [(mem_sectionIdeal_iff γ δ s t).mp j.property]

@[simp]
theorem sectionIdealProjection_algebraMap (α : A) :
    sectionIdealProjection γ δ s t (algebraMap A R α) = 0 := by
  simp [sectionIdealProjection]

/-- The multiplication term in the decomposition of `z • ε`, obtained by applying `ε`
to the part of `z` vanishing on the section. -/
def sectionDualCorrection : R →ₗ[A] R :=
  ((ε).restrictScalars A) ∘ₗ sectionIdealProjection γ δ s t

local notation "K" => sectionDualCorrection γ δ s t

theorem sectionDualCorrection_apply (z : R) : K z = ε (sectionIdealProjection γ δ s t z) :=
  (rfl)

@[simp]
theorem sectionDualCorrection_coe (j : J) : K j = ε j := by
  simp [sectionDualCorrection_apply]

@[simp]
theorem sectionDualCorrection_algebraMap (α : A) : K (algebraMap A R α) = 0 := by
  simp [sectionDualCorrection_apply]

@[simp]
theorem sectionDualCorrection_coordX_sub : K c = -a :=
  (sectionDualCorrection_coe γ δ s t ⟨c, coordX_sub_mem_sectionIdeal γ δ s t⟩).trans
    (sectionDualGenerator_coordX_sub γ δ s t)

@[simp]
theorem sectionDualCorrection_coordY_sub : K d = b :=
  (sectionDualCorrection_coe γ δ s t ⟨d, coordY_sub_mem_sectionIdeal γ δ s t⟩).trans
    (sectionDualGenerator_coordY_sub γ δ s t)

/-- The correction identity with the regular denominator cleared. -/
@[simp]
theorem coordY_sub_mul_sectionDualCorrection (z : R) :
    d * K z = b * (z - algebraMap A R (ev z)) := by
  simp [sectionDualCorrection_apply]

/-- The denominator-free identity determines the correction uniquely. -/
theorem eq_sectionDualCorrection_iff (f : R →ₗ[A] R) :
    f = K ↔ ∀ z, d * f z = b * (z - algebraMap A R (ev z)) := by
  refine ⟨fun h ↦ h.symm ▸ coordY_sub_mul_sectionDualCorrection γ δ s t, fun h ↦ ?_⟩
  exact LinearMap.ext fun z ↦ (isRegular_coordY_sub γ δ s t).left
    ((h z).trans (coordY_sub_mul_sectionDualCorrection γ δ s t z).symm)

/-- The correction obeys a product rule twisted by the section in the second factor. -/
theorem sectionDualCorrection_mul (r z : R) :
    K (r * z) = r * K z + algebraMap A R (ev z) * K r := by
  apply (isRegular_coordY_sub γ δ s t).left
  dsimp only
  rw [coordY_sub_mul_sectionDualCorrection, map_mul, map_mul]
  linear_combination -r * coordY_sub_mul_sectionDualCorrection γ δ s t z -
    algebraMap A R (ev z) * coordY_sub_mul_sectionDualCorrection γ δ s t r

/-- Multiplying the dual generator by a node-ring element contributes a multiplication
map and scales the remaining generator by the value on the section. -/
theorem smul_sectionDualGenerator (z : R) :
    z • ε = sectionDualMul γ δ s t (K z) + ev z • ε := by
  ext j
  have h := (J).smul_linearMap_apply (ε) (sectionIdealProjection γ δ s t z).property j
  simp only [smul_eq_mul, Subtype.coe_eta] at h
  rw [coe_sectionIdealProjection, sub_mul] at h
  simp only [LinearMap.smul_apply, LinearMap.add_apply, sectionDualMul_apply, smul_eq_mul,
    Algebra.smul_def, sectionDualCorrection_apply]
  rw [mul_comm (ε _), ← h, sub_add_cancel]

/-! ### Normal coordinates over the coefficient ring -/

private def ofCoords : R × A →ₗ[A] D :=
  ((sectionDualMul γ δ s t).restrictScalars A).coprod (LinearMap.toSpanSingleton A D (ε))

private theorem ofCoords_apply (p : R × A) :
    ofCoords γ δ s t p = sectionDualMul γ δ s t p.1 + p.2 • ε := by
  simp [ofCoords]

private theorem ofCoords_surjective : Function.Surjective (ofCoords γ δ s t) := by
  intro h
  obtain ⟨z, rfl⟩ := sectionDualPresentation_surjective γ δ s t h
  refine ⟨(z 0 - K (z 1), -ev (z 1)), ?_⟩
  rw [sectionDualPresentation_def, smul_sectionDualGenerator, ofCoords_apply]
  ext j
  simp only [map_sub, LinearMap.add_apply, LinearMap.sub_apply, sectionDualMul_apply,
    LinearMap.smul_apply, Submodule.subtype_apply, smul_eq_mul, Algebra.smul_def, map_neg, neg_mul]
  abel

private theorem ofCoords_injective : Function.Injective (ofCoords γ δ s t) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨r, α⟩ h
  -- The signed presentation uses minus the generator in the second column.
  have hz : sectionDualPresentation γ δ s t ![r, -algebraMap A R α] = 0 := by
    ext j
    simpa [ofCoords_apply, Algebra.smul_def] using LinearMap.congr_fun h j
  obtain ⟨j, hj⟩ := (exact_sectionIdealSyzygy_sectionDualPresentation γ δ s t _).mp hz
  have hj' : (j : R) = algebraMap A R α := by
    simpa using congrFun hj 1
  have hα : α = 0 := by
    simpa [hj'] using (mem_sectionIdeal_iff γ δ s t).mp j.property
  subst α
  exact Prod.ext (sectionDualMul_injective γ δ s t (by simpa [ofCoords_apply] using h)) rfl

/-- The unique normal coordinates of a form on the section ideal. The first coordinate
multiplies the inclusion and the second is the coefficient of Knudsen's generator. -/
def sectionDualEquiv : D ≃ₗ[A] R × A :=
  (LinearEquiv.ofBijective (ofCoords γ δ s t)
    ⟨ofCoords_injective γ δ s t, ofCoords_surjective γ δ s t⟩).symm

local notation "E" => sectionDualEquiv γ δ s t

theorem sectionDualEquiv_symm_apply (p : R × A) :
    (E).symm p = sectionDualMul γ δ s t p.1 + p.2 • ε :=
  ofCoords_apply γ δ s t p

@[simp]
theorem sectionDualEquiv_symm_apply_apply (p : R × A) (j : J) :
    (E).symm p j = p.1 * (j : R) + algebraMap A R p.2 * ε j := by
  simp [sectionDualEquiv_symm_apply, Algebra.smul_def]

/-- Normal coordinates are characterized by the values of the form on the ideal. -/
theorem sectionDualEquiv_eq_iff (h : D) (p : R × A) :
    E h = p ↔ ∀ j : J, h j = p.1 * (j : R) + algebraMap A R p.2 * ε j := by
  rw [← LinearEquiv.eq_symm_apply, LinearMap.ext_iff]
  simp only [sectionDualEquiv_symm_apply_apply]

@[simp]
theorem sectionDualEquiv_sectionDualMul (r : R) :
    E (sectionDualMul γ δ s t r) = (r, 0) := by
  simp [sectionDualEquiv_eq_iff]

@[simp]
theorem sectionDualEquiv_subtype : E (J).subtype = (1, 0) := by
  simp [sectionDualEquiv_eq_iff]

@[simp]
theorem sectionDualEquiv_sectionDualGenerator : E (ε) = (0, 1) := by
  simp [sectionDualEquiv_eq_iff]

/-- The section dual is free over the coefficient ring, even for a degenerate quadratic. -/
instance instFreeSectionDual : Module.Free A D :=
  Module.Free.of_equiv (E).symm

/-- In normal coordinates the action of the node ring is triangular, with the correction
in the multiplication component and the section action in the residue component. -/
theorem sectionDualEquiv_smul (z : R) (h : D) :
    E (z • h) = (z * (E h).1 + algebraMap A R (E h).2 * K z, ev z * (E h).2) := by
  obtain ⟨⟨r, α⟩, rfl⟩ := (E).symm.surjective h
  rw [LinearEquiv.apply_symm_apply, sectionDualEquiv_symm_apply]
  rw [smul_add, ← map_smul, smul_comm z α, smul_sectionDualGenerator]
  simp [smul_add, Algebra.smul_def, mul_comm α]

/-! ### The residue sequence -/

/-- The residue of a form on the ideal is its second normal coordinate. -/
def sectionDualResidue : D →ₗ[A] A :=
  LinearMap.snd A R A ∘ₗ (E).toLinearMap

local notation "ρ" => sectionDualResidue γ δ s t

theorem sectionDualResidue_apply (h : D) : ρ h = (E h).2 := (rfl)

@[simp]
theorem sectionDualResidue_sectionDualEquiv_symm (p : R × A) :
    ρ ((E).symm p) = p.2 := by
  simp [sectionDualResidue_apply]

@[simp]
theorem sectionDualResidue_sectionDualGenerator : ρ (ε) = 1 := by
  simp [sectionDualResidue_apply]

@[simp]
theorem sectionDualResidue_sectionDualMul (r : R) : ρ (sectionDualMul γ δ s t r) = 0 := by
  simp [sectionDualResidue_apply]

@[simp]
theorem sectionDualResidue_subtype : ρ (J).subtype = 0 := by
  simp [sectionDualResidue_apply]

/-- The residue sees the action of the node ring through the section. -/
@[simp]
theorem sectionDualResidue_smul (z : R) (h : D) : ρ (z • h) = ev z * ρ h := by
  simp [sectionDualResidue_apply, sectionDualEquiv_smul]

/-- The residue of a presented form is the negative of the second coefficient
evaluated along the section. -/
@[simp]
theorem sectionDualResidue_sectionDualPresentation (z : Fin 2 → R) :
    ρ (sectionDualPresentation γ δ s t z) = -ev (z 1) := by
  simp [sectionDualPresentation_def]

/-- The residue is characterized by vanishing on multiplication maps and taking
Knudsen's generator to one. -/
theorem eq_sectionDualResidue_iff (f : D →ₗ[A] A) :
    f = ρ ↔ (∀ r, f (sectionDualMul γ δ s t r) = 0) ∧ f (ε) = 1 := by
  constructor
  · rintro rfl
    exact ⟨sectionDualResidue_sectionDualMul γ δ s t,
      sectionDualResidue_sectionDualGenerator γ δ s t⟩
  · rintro ⟨hm, hε⟩
    ext h
    obtain ⟨p, rfl⟩ := (E).symm.surjective h
    simp [sectionDualEquiv_symm_apply, hm, hε]

/-- Every scalar occurs as a residue. -/
theorem sectionDualResidue_surjective : Function.Surjective (ρ) :=
  fun α ↦ ⟨α • ε, by simp⟩

/-- The forms of residue zero are exactly the multiplication maps. -/
theorem exact_sectionDualMul_sectionDualResidue :
    Function.Exact ((sectionDualMul γ δ s t).restrictScalars A) (ρ) := by
  intro h
  constructor
  · intro hh
    refine ⟨(E h).1, ?_⟩
    rw [LinearMap.restrictScalars_apply]
    apply (E).injective
    rw [sectionDualEquiv_sectionDualMul]
    rw [sectionDualResidue_apply] at hh
    exact Prod.ext rfl hh.symm
  · rintro ⟨r, rfl⟩
    exact sectionDualResidue_sectionDualMul γ δ s t r

/-- Over a nonzero base there is no section of the residue respecting the node-ring
action. The element `v-t` kills the residue and acts injectively on the dual. -/
theorem not_exists_sectionDualResidue_rightInverse_smul [Nontrivial A] :
    ¬ ∃ σ : A → D, Function.RightInverse σ (ρ) ∧ ∀ (z : R) (α : A), σ (ev z * α) = z • σ α := by
  rintro ⟨σ, hσ, h⟩
  have hzero : σ 0 = 0 := by simpa using h 0 1
  have hreg : IsSMulRegular D d := (isRegular_coordY_sub γ δ s t).left.isSMulRegular.linearMap
  have hone : σ 1 = 0 := hreg (by simpa [hzero] using (h d 1).symm)
  simpa [hone] using hσ 1

/-! ### The actual quotient by multiplication maps -/

local notation "Q" => D ⧸ LinearMap.range (sectionDualMul γ δ s t)

/-- The residue line of the polynomial section, trivialized by the dual generator. -/
def sectionDualResidueEquiv : Q ≃ₗ[A] A :=
  (exact_sectionDualMul_sectionDualResidue γ δ s t).linearEquivOfSurjective
    (sectionDualResidue_surjective γ δ s t)

@[simp]
theorem sectionDualResidueEquiv_mk (h : D) :
    sectionDualResidueEquiv γ δ s t (Submodule.Quotient.mk h) = ρ h := by
  rw [← LinearEquiv.eq_symm_apply]
  exact ((exact_sectionDualMul_sectionDualResidue γ δ s t).linearEquivOfSurjective_symm_apply
    (sectionDualResidue_surjective γ δ s t) h).symm

@[simp]
theorem sectionDualResidueEquiv_symm_apply (α : A) :
    (sectionDualResidueEquiv γ δ s t).symm α = Submodule.Quotient.mk (α • ε) := by
  rw [LinearEquiv.symm_apply_eq]
  simp

/-- The inherited action on the quotient is the section action. -/
@[simp]
theorem sectionDualResidueEquiv_smul (z : R) (x : Q) :
    sectionDualResidueEquiv γ δ s t (z • x) = ev z * sectionDualResidueEquiv γ δ s t x := by
  obtain ⟨h, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [← Submodule.Quotient.mk_smul]
  simp only [sectionDualResidueEquiv_mk, sectionDualResidue_smul]

end TauCeti.PointedNodeRing
