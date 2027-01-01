/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Analysis.InnerProductSpace.StrongUnitary.Basic
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Unitary.StronglyContinuous
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# Strongly continuous projective unitary lifts and their conjugation action

A **strongly continuous projective unitary lift** of a topological group `G` on a complex Hilbert
space `H` (`TauCeti.ProjectiveUnitaryLift G H`) is a strongly continuous map
`U : G → U(H)_s = TauCeti.StrongUnitary ℂ H` together with a continuous circle-valued
**multiplier** `m : G → G → 𝕋` such that

`U 1 = 1`,  `U x * U y = m x y • U (x * y)`,

and `m` is a normalized multiplicative `2`-cocycle. On the underlying linear equivalences and the
complex units this is exactly `TauCeti.IsProjectiveRep`. Such lifts are the continuous projective
representations of `G` together with a chosen continuous representative of each projective
operator; the representatives may be changed by a continuous phase `c : G → 𝕋` with `c 1 = 1`
(`TauCeti.ProjectiveUnitaryLift.rephase`), which multiplies the multiplier by the coboundary of
`c`. Strongly continuous unitary representations are the lifts with trivial multiplier
(`TauCeti.ProjectiveUnitaryLift.ofContinuousMonoidHom`,
`TauCeti.ProjectiveUnitaryLift.ofContRepresentation`).

Although `x ↦ U x` is only multiplicative up to phases, the **conjugation action**

`α x A = U x * A * (U x)⋆`

on bounded operators `A : H →L[ℂ] H` is an honest left action of `G` by isometric
`⋆`-algebra automorphisms (`TauCeti.ProjectiveUnitaryLift.conjStarAlgAut`), since conjugation by a
scalar unitary is trivial. It does not see the choice of phases
(`TauCeti.ProjectiveUnitaryLift.conjStarAlgAut_rephase`), it moves rank-one operators by moving
both vectors (`TauCeti.ProjectiveUnitaryLift.conjStarAlgAut_rankOne`), and each orbit
`x ↦ α x A` is strongly continuous
(`TauCeti.ProjectiveUnitaryLift.continuous_conjStarAlgAut_apply`).
This is the translation of operators underlying quantum harmonic analysis: averaging the
translates `α x T` of a trace-class operator against functions on `G` produces the operator
convolutions of Werner.

A lift is topologically irreducible
(`TauCeti.ProjectiveUnitaryLift.IsTopologicallyIrreducible`) when `H ≠ 0` and the only closed
subspaces invariant under all `U x` are `⊥` and `⊤`. For honest representations this is
`ContRepresentation.IsTopologicallyIrreducible`, and it is insensitive to rephasing.

## Main definitions

* `TauCeti.ProjectiveUnitaryLift G H`: strongly continuous projective unitary lifts.
* `TauCeti.ProjectiveUnitaryLift.ofProjectiveLaw`: the lift determined by continuous normalized
  data satisfying the projective law, on a nonzero Hilbert space.
* `TauCeti.ProjectiveUnitaryLift.ofContinuousMonoidHom`,
  `TauCeti.ProjectiveUnitaryLift.ofContRepresentation`: honest strongly continuous unitary
  representations as lifts with trivial multiplier.
* `TauCeti.ProjectiveUnitaryLift.rephase`: rephasing a lift by a continuous normalized phase.
* `TauCeti.ProjectiveUnitaryLift.conjStarAlgAut`: the conjugation action of `G` on `H →L[ℂ] H`.
* `TauCeti.ProjectiveUnitaryLift.IsTopologicallyIrreducible`: topological irreducibility.

## Main statements

* `TauCeti.ProjectiveUnitaryLift.mul_eq`, `TauCeti.ProjectiveUnitaryLift.inv_eq`,
  `TauCeti.ProjectiveUnitaryLift.star_toCLM`: the projective law and the adjoint
  `(U x)⋆ = conj (m x x⁻¹) • U x⁻¹`.
* `TauCeti.ProjectiveUnitaryLift.multiplier_mul_mul`: the cocycle identity.
* `TauCeti.ProjectiveUnitaryLift.multiplier_rephase`: the effect of rephasing on the multiplier.
* `TauCeti.ProjectiveUnitaryLift.norm_conjStarAlgAut_apply`,
  `TauCeti.ProjectiveUnitaryLift.isPositive_conjStarAlgAut_apply_iff`: the conjugation action is
  isometric and preserves positivity in both directions.
* `TauCeti.ProjectiveUnitaryLift.isTopologicallyIrreducible_ofContRepresentation_iff`:
  irreducibility of an honest representation, read as a lift.

## References

* F. Luef and E. Skrettingland, *Convolutions for localization operators*, J. Math. Pures Appl. 118
  (2018), 288–316, Lemma 3.1.
* R. F. Werner, *Quantum harmonic analysis on phase space*, J. Math. Phys. 25 (1984), 1404–1411.
-/

public noncomputable section

open Topology
open scoped InnerProductSpace ComplexConjugate

namespace TauCeti

/-- A **strongly continuous projective unitary lift** of a topological group `G` on a complex
Hilbert space `H`: a strongly continuous map `U : G → TauCeti.StrongUnitary ℂ H` and a continuous
circle-valued multiplier `m`, such that the underlying linear equivalences form a projective
representation with factor set `m` (read in the complex units). Thus `U 1 = 1`,
`U x * U y = m x y • U (x * y)` and `m` is a normalized `2`-cocycle.

On a nonzero `H` the multiplier is determined by `U`
(`TauCeti.ProjectiveUnitaryLift.ext_of_nontrivial`); on the zero space it is the extra datum of a
continuous normalized cocycle. -/
structure ProjectiveUnitaryLift (G H : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  /-- The unitary operators `U x`. -/
  toFun : G → StrongUnitary ℂ H
  /-- The multiplier `m`, with `U x * U y = m x y • U (x * y)`. -/
  multiplier : G → G → Circle
  /-- The lift is continuous into the strong unitary group. -/
  continuous_toFun : Continuous toFun
  /-- The multiplier is jointly continuous. -/
  continuous_multiplier : Continuous (Function.uncurry multiplier)
  /-- The underlying linear equivalences form a projective representation with factor set `m`. -/
  isProjectiveRep : IsProjectiveRep
    (fun x => (StrongUnitary.linearIsometryEquiv (toFun x)).toLinearEquiv)
    (fun x y => Circle.toUnits (multiplier x y))

namespace ProjectiveUnitaryLift

variable {G H : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A lift is applied as the map `x ↦ U x`. -/
instance : CoeFun (ProjectiveUnitaryLift G H) fun _ => G → StrongUnitary ℂ H :=
  ⟨toFun⟩

variable (D : ProjectiveUnitaryLift G H)

@[ext]
theorem ext {D D' : ProjectiveUnitaryLift G H} (h : ∀ x, D x = D' x)
    (hm : ∀ x y, D.multiplier x y = D'.multiplier x y) : D = D' := by
  cases D
  cases D'
  congr
  exacts [funext h, funext₂ hm]

@[fun_prop]
theorem continuous : Continuous D :=
  D.continuous_toFun

/-- Each orbit `x ↦ U x v` is continuous. -/
@[fun_prop]
theorem continuous_apply (v : H) : Continuous fun x => D x v :=
  StrongUnitary.continuous_iff_forall_continuous.1 D.continuous v

/-! ### The projective law -/

/-- The lift is normalized. -/
@[simp]
theorem map_one : D 1 = 1 :=
  StrongUnitary.ext fun v => by simpa using congr($(D.isProjectiveRep.map_one) v)

/-- The **projective law** `U x * U y = m x y • U (x * y)`. -/
theorem mul_eq (x y : G) : D x * D y = D.multiplier x y • D (x * y) :=
  StrongUnitary.ext fun v => by
    simpa using D.isProjectiveRep.mul_apply x y v

/-- The projective law evaluated on a vector. -/
theorem apply_apply (x y : G) (v : H) :
    D x (D y v) = (D.multiplier x y : ℂ) • D (x * y) v := by
  rw [← StrongUnitary.mul_apply, mul_eq, StrongUnitary.circle_smul_apply]

/-- The **cocycle identity** of the multiplier. -/
theorem multiplier_mul_mul (x y z : G) :
    D.multiplier (x * y) z * D.multiplier x y = D.multiplier y z * D.multiplier x (y * z) :=
  Circle.ext <| by simpa using congr(Units.val $(D.isProjectiveRep.isFactorSet.cocycle x y z))

@[simp]
theorem multiplier_one_left (x : G) : D.multiplier 1 x = 1 :=
  Circle.ext <| by simpa using congr(Units.val $(D.isProjectiveRep.isFactorSet.one_left x))

@[simp]
theorem multiplier_one_right (x : G) : D.multiplier x 1 = 1 :=
  have := D.isProjectiveRep.isFactorSet
  Circle.ext <| by
    simpa using congr(Units.val
      $(IsFactorSet.one_right (α := fun x y => Circle.toUnits (D.multiplier x y)) x))

/-- The multiplier takes the same value on `(x, x⁻¹)` and `(x⁻¹, x)`. -/
theorem multiplier_self_inv_comm (x : G) : D.multiplier x x⁻¹ = D.multiplier x⁻¹ x :=
  have := D.isProjectiveRep.isFactorSet
  Circle.ext <| by
    simpa using congr(Units.val
      $(IsFactorSet.apply_inv_eq_inv_apply (fun x y => Circle.toUnits (D.multiplier x y)) x))

/-- The inverse of `U x` is `(m x x⁻¹)⁻¹ • U x⁻¹`. -/
theorem inv_eq (x : G) : (D x)⁻¹ = (D.multiplier x x⁻¹)⁻¹ • D x⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, mul_smul_comm, mul_eq, mul_inv_cancel, map_one, smul_smul,
    inv_mul_cancel, one_smul]

/-- The adjoint of `U x` is `conj (m x x⁻¹) • U x⁻¹`. -/
theorem star_toCLM (x : G) :
    star (D x).toCLM = conj (D.multiplier x x⁻¹ : ℂ) • (D x⁻¹).toCLM := by
  rw [StrongUnitary.star_toCLM, inv_eq, StrongUnitary.toCLM_circle_smul, Circle.coe_inv_eq_conj]

/-! ### Constructors -/

section Constructors

/-- On a nonzero Hilbert space, a continuous normalized lift with a continuous circle-valued
multiplier satisfying the projective law is a projective unitary lift: the cocycle identity and the
normalization of the multiplier are forced by associativity. -/
def ofProjectiveLaw [Nontrivial H] (U : G → StrongUnitary ℂ H) (m : G → G → Circle)
    (hU : Continuous U) (hm : Continuous (Function.uncurry m)) (h₁ : U 1 = 1)
    (hmul : ∀ x y, U x * U y = m x y • U (x * y)) : ProjectiveUnitaryLift G H where
  toFun := U
  multiplier := m
  continuous_toFun := hU
  continuous_multiplier := hm
  isProjectiveRep := IsProjectiveRep.of_map_one_mul_apply
    (LinearEquiv.ext fun v => by simp [h₁])
    fun x y v => by simpa using congr($(hmul x y) v)

@[simp]
theorem coe_ofProjectiveLaw [Nontrivial H] (U : G → StrongUnitary ℂ H) (m : G → G → Circle)
    (hU : Continuous U) (hm : Continuous (Function.uncurry m)) (h₁ : U 1 = 1)
    (hmul : ∀ x y, U x * U y = m x y • U (x * y)) :
    ⇑(ofProjectiveLaw U m hU hm h₁ hmul) = U :=
  (rfl)

@[simp]
theorem multiplier_ofProjectiveLaw [Nontrivial H] (U : G → StrongUnitary ℂ H)
    (m : G → G → Circle) (hU : Continuous U) (hm : Continuous (Function.uncurry m))
    (h₁ : U 1 = 1) (hmul : ∀ x y, U x * U y = m x y • U (x * y)) :
    (ofProjectiveLaw U m hU hm h₁ hmul).multiplier = m :=
  (rfl)

/-- On a nonzero Hilbert space the multiplier of a lift is determined by its unitaries. -/
theorem multiplier_eq_of_coe_eq [Nontrivial H] {D D' : ProjectiveUnitaryLift G H}
    (h : ⇑D = ⇑D') : D.multiplier = D'.multiplier := by
  have := D'.isProjectiveRep
  rw [← h] at this
  funext x y
  exact Circle.ext congr(Units.val $(congr_fun₂ (D.isProjectiveRep.factorSet_eq this) x y))

/-- On a nonzero Hilbert space two lifts with the same unitaries are equal. -/
theorem ext_of_nontrivial [Nontrivial H] {D D' : ProjectiveUnitaryLift G H}
    (h : ∀ x, D x = D' x) : D = D' :=
  ext h (congr_fun₂ (multiplier_eq_of_coe_eq (funext h)))

/-- A strongly continuous unitary representation, as a continuous homomorphism into the strong
unitary group, is a projective unitary lift with trivial multiplier. -/
def ofContinuousMonoidHom (φ : G →ₜ* StrongUnitary ℂ H) : ProjectiveUnitaryLift G H where
  toFun := φ
  multiplier := 1
  continuous_toFun := φ.continuous
  continuous_multiplier := continuous_const
  isProjectiveRep :=
    { isFactorSet := ⟨fun _ _ _ => by simp, fun _ => by simp⟩
      map_one := LinearEquiv.ext fun v => by simp
      mul_apply x y v := by simp }

@[simp]
theorem coe_ofContinuousMonoidHom (φ : G →ₜ* StrongUnitary ℂ H) :
    ⇑(ofContinuousMonoidHom φ) = ⇑φ :=
  (rfl)

@[simp]
theorem multiplier_ofContinuousMonoidHom (φ : G →ₜ* StrongUnitary ℂ H) :
    (ofContinuousMonoidHom φ).multiplier = 1 :=
  (rfl)

/-- A lift with trivial multiplier is a strongly continuous unitary representation. -/
def toContinuousMonoidHom (hD : D.multiplier = 1) :
    G →ₜ* StrongUnitary ℂ H where
  toFun := D
  map_one' := D.map_one
  map_mul' x y := by simpa [hD] using (D.mul_eq x y).symm
  continuous_toFun := D.continuous

@[simp]
theorem coe_toContinuousMonoidHom (hD : D.multiplier = 1) : ⇑(D.toContinuousMonoidHom hD) = ⇑D :=
  (rfl)

@[simp]
theorem ofContinuousMonoidHom_toContinuousMonoidHom (hD : D.multiplier = 1) :
    ofContinuousMonoidHom (D.toContinuousMonoidHom hD) = D :=
  ext (fun _ => rfl) fun x y => by simp [hD]

@[simp]
theorem toContinuousMonoidHom_ofContinuousMonoidHom (φ : G →ₜ* StrongUnitary ℂ H) :
    (ofContinuousMonoidHom φ).toContinuousMonoidHom (multiplier_ofContinuousMonoidHom φ) = φ :=
  (rfl)

/-- A strongly continuous unitary representation `π` is a projective unitary lift with trivial
multiplier. -/
def ofContRepresentation (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : ∀ v, Continuous fun g => π g v) : ProjectiveUnitaryLift G H :=
  ofContinuousMonoidHom ⟨hπ.toStrongUnitaryHom, hπ.continuous_toStrongUnitaryHom_iff.2 hcont⟩

@[simp]
theorem ofContRepresentation_apply (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : ∀ v, Continuous fun g => π g v) (g : G) (v : H) :
    ofContRepresentation π hπ hcont g v = π g v :=
  hπ.toStrongUnitaryHom_apply g v

@[simp]
theorem multiplier_ofContRepresentation (π : ContRepresentation ℂ G H) (hπ : π.IsUnitary)
    (hcont : ∀ v, Continuous fun g => π g v) : (ofContRepresentation π hπ hcont).multiplier = 1 :=
  (rfl)

end Constructors

/-! ### Rephasing -/

section Rephase

variable [ContinuousMul G]

/-- **Rephasing** a lift by a continuous normalized phase `c : G → 𝕋`: the lift `x ↦ c x • U x`,
whose multiplier is `c x * c y * (c (x * y))⁻¹ * m x y`. -/
def rephase (c : G → Circle) (hc : Continuous c) (hc₁ : c 1 = 1) : ProjectiveUnitaryLift G H where
  toFun x := c x • D x
  multiplier x y := c x * c y * (c (x * y))⁻¹ * D.multiplier x y
  continuous_toFun := hc.smul D.continuous
  continuous_multiplier :=
    (((hc.comp continuous_fst).mul (hc.comp continuous_snd)).mul
      (hc.comp continuous_mul).inv).mul D.continuous_multiplier
  isProjectiveRep := by
    convert D.isProjectiveRep.rescale (fun x => Circle.toUnits (c x)) (by simp [hc₁]) using 1
    · funext x
      ext v
      simp
    · funext x y
      simp only [map_mul, map_inv]

@[simp]
theorem rephase_apply (c : G → Circle) (hc : Continuous c) (hc₁ : c 1 = 1) (x : G) :
    D.rephase c hc hc₁ x = c x • D x :=
  (rfl)

/-- Rephasing by `c` multiplies the multiplier by the coboundary of `c`: the new multiplier is
`c x * c y * (c (x * y))⁻¹ * m x y`. -/
@[simp]
theorem multiplier_rephase (c : G → Circle) (hc : Continuous c) (hc₁ : c 1 = 1) (x y : G) :
    (D.rephase c hc hc₁).multiplier x y = c x * c y * (c (x * y))⁻¹ * D.multiplier x y :=
  (rfl)

end Rephase

/-! ### The conjugation action on bounded operators -/

section Conjugation

/-- The **conjugation action** `α x A = U x * A * (U x)⋆` of `G` on bounded operators, by
`⋆`-algebra automorphisms. The phases of the lift cancel, so this is a homomorphism. -/
def conjStarAlgAut : G →* ((H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)) where
  toFun x := Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (D x).toUnitary
  map_one' := by simp
  map_mul' x y := by
    -- Conjugation by `m x y • U (x * y)` is conjugation by `U (x * y)`.
    rw [← map_mul, ← StrongUnitary.toUnitary_mul, mul_eq]
    exact ((Unitary.conjStarAlgAut_ext_iff _ _).2 ⟨(D.multiplier x y : ℂ), by simp⟩).symm

theorem conjStarAlgAut_def (x : G) :
    D.conjStarAlgAut x = Unitary.conjStarAlgAut ℂ (H →L[ℂ] H) (D x).toUnitary :=
  (rfl)

theorem conjStarAlgAut_apply (x : G) (A : H →L[ℂ] H) :
    D.conjStarAlgAut x A = (D x).toCLM * A * (D x)⁻¹.toCLM := by
  simp [conjStarAlgAut_def, StrongUnitary.coe_toUnitary, StrongUnitary.star_toCLM]

@[simp]
theorem conjStarAlgAut_apply_apply (x : G) (A : H →L[ℂ] H) (v : H) :
    D.conjStarAlgAut x A v = D x (A ((D x)⁻¹ v)) := by
  simp [conjStarAlgAut_apply]

/-- The conjugation action is a left action. -/
theorem conjStarAlgAut_mul_apply (x y : G) (A : H →L[ℂ] H) :
    D.conjStarAlgAut (x * y) A = D.conjStarAlgAut x (D.conjStarAlgAut y A) := by
  rw [map_mul, StarAlgEquiv.mul_apply]

@[simp]
theorem symm_conjStarAlgAut (x : G) : (D.conjStarAlgAut x).symm = D.conjStarAlgAut x⁻¹ := by
  rw [map_inv, StarAlgEquiv.aut_inv]

theorem conjStarAlgAut_inv_apply (x : G) (A : H →L[ℂ] H) :
    D.conjStarAlgAut x⁻¹ A = (D x)⁻¹.toCLM * A * (D x).toCLM := by
  rw [← symm_conjStarAlgAut, StarAlgEquiv.symm_apply_eq]
  ext v
  simp

/-- The conjugation action commutes with taking adjoints. -/
theorem conjStarAlgAut_adjoint (x : G) (A : H →L[ℂ] H) :
    D.conjStarAlgAut x (ContinuousLinearMap.adjoint A) =
      ContinuousLinearMap.adjoint (D.conjStarAlgAut x A) := by
  simp only [← ContinuousLinearMap.star_eq_adjoint, map_star]

/-- The conjugation action is isometric. -/
@[simp]
theorem norm_conjStarAlgAut_apply (x : G) (A : H →L[ℂ] H) : ‖D.conjStarAlgAut x A‖ = ‖A‖ :=
  StarAlgEquiv.norm_map (D.conjStarAlgAut x) A

/-- The conjugation action preserves and reflects positivity. -/
@[simp]
theorem isPositive_conjStarAlgAut_apply_iff (x : G) (A : H →L[ℂ] H) :
    (D.conjStarAlgAut x A).IsPositive ↔ A.IsPositive := by
  rw [← ContinuousLinearMap.nonneg_iff_isPositive, ← ContinuousLinearMap.nonneg_iff_isPositive]
  conv_rhs => rw [← map_le_map_iff (D.conjStarAlgAut x), map_zero]

/-- Conjugating a rank-one operator moves both of its vectors: `α x (u ⊗ v) = U x u ⊗ U x v`. -/
@[simp]
theorem conjStarAlgAut_rankOne (x : G) (u v : H) :
    D.conjStarAlgAut x (InnerProductSpace.rankOne ℂ u v) =
      InnerProductSpace.rankOne ℂ (D x u) (D x v) := by
  ext w
  simp [StrongUnitary.inner_map_right]

/-- Each orbit of the conjugation action is strongly continuous: `x ↦ α x A v` is continuous. -/
@[fun_prop]
theorem continuous_conjStarAlgAut_apply (A : H →L[ℂ] H) (v : H) :
    Continuous fun x => D.conjStarAlgAut x A v := by
  simp only [conjStarAlgAut_apply_apply]
  fun_prop

/-- Rephasing does not change the conjugation action. -/
@[simp]
theorem conjStarAlgAut_rephase [ContinuousMul G] (c : G → Circle) (hc : Continuous c)
    (hc₁ : c 1 = 1) : (D.rephase c hc hc₁).conjStarAlgAut = D.conjStarAlgAut := by
  ext x : 1
  exact (Unitary.conjStarAlgAut_ext_iff _ _).2 ⟨c x, by simp⟩

end Conjugation

/-! ### Topological irreducibility -/

section Irreducible

/-- A lift is **topologically irreducible** when `H` is nonzero and the only closed subspaces
invariant under every `U x` are `⊥` and `⊤`. Invariance of a subspace does not see the phases of
the lift (`TauCeti.ProjectiveUnitaryLift.isTopologicallyIrreducible_rephase_iff`). -/
def IsTopologicallyIrreducible : Prop :=
  Nontrivial H ∧ ∀ V : Submodule ℂ H, IsClosed (V : Set H) →
    (∀ x, ∀ v ∈ V, D x v ∈ V) → V = ⊥ ∨ V = ⊤

/-- The defining characterization of topological irreducibility. -/
theorem isTopologicallyIrreducible_iff :
    D.IsTopologicallyIrreducible ↔ Nontrivial H ∧ ∀ V : Submodule ℂ H, IsClosed (V : Set H) →
      (∀ x, ∀ v ∈ V, D x v ∈ V) → V = ⊥ ∨ V = ⊤ :=
  Iff.rfl

variable {D} in
/-- Construct topological irreducibility from the closed invariant subspace criterion. -/
theorem IsTopologicallyIrreducible.mk [Nontrivial H]
    (h : ∀ V : Submodule ℂ H, IsClosed (V : Set H) →
      (∀ x, ∀ v ∈ V, D x v ∈ V) → V = ⊥ ∨ V = ⊤) :
    D.IsTopologicallyIrreducible :=
  D.isTopologicallyIrreducible_iff.2 ⟨inferInstance, h⟩

variable {D} in
/-- A topologically irreducible lift acts on a nonzero Hilbert space. -/
theorem IsTopologicallyIrreducible.nontrivial (h : D.IsTopologicallyIrreducible) :
    Nontrivial H :=
  (D.isTopologicallyIrreducible_iff.mp h).1

variable {D} in
/-- Every closed invariant subspace of a topologically irreducible lift is trivial. -/
theorem IsTopologicallyIrreducible.eq_bot_or_eq_top (h : D.IsTopologicallyIrreducible)
    (V : Submodule ℂ H) (hV : IsClosed (V : Set H)) (hinv : ∀ x, ∀ v ∈ V, D x v ∈ V) :
    V = ⊥ ∨ V = ⊤ :=
  (D.isTopologicallyIrreducible_iff.mp h).2 V hV hinv

/-- For an honest strongly continuous unitary representation, topological irreducibility of the
lift is topological irreducibility of the representation. -/
@[simp]
theorem isTopologicallyIrreducible_ofContRepresentation_iff (π : ContRepresentation ℂ G H)
    (hπ : π.IsUnitary) (hcont : ∀ v, Continuous fun g => π g v) :
    (ofContRepresentation π hπ hcont).IsTopologicallyIrreducible ↔
      π.IsTopologicallyIrreducible := by
  simp [isTopologicallyIrreducible_iff,
    ContRepresentation.isTopologicallyIrreducible_iff_forall_closed_invariant]

/-- Rephasing a lift does not change its invariant subspaces, so it preserves and reflects
topological irreducibility. -/
@[simp]
theorem isTopologicallyIrreducible_rephase_iff [ContinuousMul G] (c : G → Circle)
    (hc : Continuous c) (hc₁ : c 1 = 1) :
    (D.rephase c hc hc₁).IsTopologicallyIrreducible ↔ D.IsTopologicallyIrreducible := by
  rw [isTopologicallyIrreducible_iff, isTopologicallyIrreducible_iff]
  refine and_congr_right fun _ => forall₂_congr fun V _ => imp_congr_left ?_
  refine forall₂_congr fun x v => imp_congr_right fun _ => ?_
  rw [rephase_apply, StrongUnitary.circle_smul_apply]
  exact V.smul_mem_iff (Circle.coe_ne_zero (c x))

end Irreducible

end ProjectiveUnitaryLift

end TauCeti
