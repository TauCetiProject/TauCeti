/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary
import TauCeti.GroupTheory.Commutator
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Center
import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.GenusOne

/-!
# Surface relations in `SO(3)` and their second Stiefel–Whitney class

A tuple `(a₁, b₁, …, a_g, b_g)` in `SO(3)` with `⁅a₁, b₁⁆ ⋯ ⁅a_g, b_g⁆ = 1` is the holonomy of a
flat `SO(3)`-connection on a closed oriented surface of genus `g`. Lifting the entries along the
double cover `SU(2) → SO(3)` (`TauCeti.SU2.toSO3`), whose kernel `{1, -1}` is central, the ordered
commutator product of the lifts is `1` or `-1`, independently of the chosen lifts. It is `1`
exactly when the holonomy lifts to `SU(2)`, that is, when the flat `SO(3)`-bundle has
`w₂ = 0`; it is `-1` for the bundle with `w₂ ≠ 0`. This file records the two classes as the images
`TauCeti.relationSetSO3 1 g` and `TauCeti.relationSetSO3 (-1) g` of the twisted `SU(2)` relation
sets `TauCeti.relationSet 2 1 g` and `TauCeti.relationSet 2 (-1) g`:

* a tuple of `SO(3)` satisfies the surface relation exactly when it lies in one of the two classes
  (`TauCeti.commutatorProductSO3_eq_one_iff`), and the classes are disjoint
  (`TauCeti.disjoint_relationSetSO3_one_neg_one`);
* membership can be tested on any lift (`TauCeti.toSO3Tuple_mem_relationSetSO3_iff`), two lifts
  of the same tuple differing by a central twist (`TauCeti.toSO3Tuple_eq_toSO3Tuple_iff`);
* both classes are invariant under simultaneous conjugation
  (`TauCeti.conjAct_smul_mem_relationSetSO3`).

**Stabilizers in the class `w₂ ≠ 0`.** Let `x ∈ relationSet 2 (-1) g` and let `R ∈ SO(3)` fix the
image of `x` under simultaneous conjugation. A lift `u ∈ SU(2)` of `R` conjugates each entry `A`
of `x` to `±A`, so the commutators `⁅u, A⁆` are central; they do not depend on the lift, and
`R ↦ (⁅u, A_j⁆, ⁅u, B_j⁆)_j` is a group homomorphism from the stabilizer to the central-twist
group `(Z(SU(2)) × Z(SU(2)))^g` (`TauCeti.stabilizerCenterTwist`); conversely a rotation fixes the
image of `x` as soon as a lift of it has central commutators with all entries
(`TauCeti.toConjAct_toSO3_mem_stabilizer_toSO3Tuple_iff`). The homomorphism is injective
(`TauCeti.injective_stabilizerCenterTwist`): an element in its kernel lifts to an element of
`SU(2)` commuting with every entry of `x`, which is central because `-1` is a primitive square root
of unity (`TauCeti.relationSet_stabilizer_central`). Hence every stabilizer in the class
`w₂ ≠ 0` is a finite group (`TauCeti.finite_stabilizer_toSO3Tuple`) in which every element squares
to `1` (`TauCeti.sq_eq_one_of_mem_stabilizer_toSO3Tuple`), so it is commutative
(`TauCeti.commute_of_mem_stabilizer_toSO3Tuple`).

**Deformations.** The double cover is the adjoint action of `SU(2)` on its Lie algebra, read
through the Pauli map (`TauCeti.pauli_pauliRotation_mulVec`), so the deformation complex of a
tuple of `SO(3)` is that of a lift, with coefficients in `𝔰𝔲(2)`. Central twists change neither
the coboundary nor the linearized relation of the deformation complex of a tuple of `SU(2)`
(`TauCeti.commutatorProductCoboundary_center_mul`,
`TauCeti.commutatorProductLinearizationSpecialUnitary_center_mul`), so all lifts of a tuple of
`SO(3)` have the same deformation complex. In the class `w₂ ≠ 0` its infinitesimal stabilizer
vanishes (`TauCeti.ker_commutatorProductCoboundary_eq_bot` with
`TauCeti.eq_zero_of_commute_relationSet_of_trace_eq_zero`), so these flat connections are
irreducible, and its first cohomology has dimension `6g - 6`
(`TauCeti.finrank_ker_quotient_range_commutatorProductCoboundary_of_isPrimitiveRoot`).

The stabilizer need not be trivial. For the quaternion pair `A = diag(i, -i)`,
`B = !![0, 1; -1, 0]` (`TauCeti.SU2.binaryDihedralRotation 2` and `TauCeti.SU2.weylElement⁻¹`),
with `⁅A, B⁆ = -1`, followed by `g` pairs `(1, 1)`, the twist homomorphism is onto the twists
supported on the first pair, and the stabilizer of the image in `SO(3)` is isomorphic to
`Z(SU(2)) × Z(SU(2))`, a Klein four-group
(`TauCeti.exists_mem_relationSetSO3_neg_one_nonempty_stabilizer_mulEquiv`). So in every genus
`g + 1 ≥ 1` the class `w₂ ≠ 0` contains points with nontrivial finite stabilizer.

## Main definitions

* `TauCeti.toSO3Tuple`: the entrywise double cover `(SU(2) × SU(2))^g →* (SO(3) × SO(3))^g`.
* `TauCeti.commutatorProductSO3`: the ordered commutator product of a tuple of `SO(3)`.
* `TauCeti.relationSetSO3`: the image of `relationSet 2 ζ g` in `(SO(3) × SO(3))^g`.
* `TauCeti.stabilizerCenterTwist`: the central twist by which lifts of stabilizer elements
  conjugate a tuple of `SU(2)`.

## References

* J. Huebschmann, *Symplectic and Poisson structures of certain moduli spaces*, Duke
  Mathematical Journal 80 (1995), 737–756, §§1–2.
* W. M. Goldman, *Topological components of spaces of representations*, Inventiones
  Mathematicae 93 (1988), 557–607, §§2–3 (the obstruction class `w₂` of an `SO(3)`
  representation).
-/

public section

open Matrix
open scoped commutatorElement

namespace TauCeti

local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

variable {g : ℕ}

/-! ### Lifting tuples along the double cover -/

/-- The entrywise double cover `(SU(2) × SU(2))^g →* (SO(3) × SO(3))^g`, applying
`TauCeti.SU2.toSO3` to every entry of a tuple `(A₁, B₁, …, A_g, B_g)`. -/
noncomputable def toSO3Tuple (g : ℕ) : (Fin g → SU2 × SU2) →* (Fin g → SO3 × SO3) :=
  (SU2.toSO3.prodMap SU2.toSO3).compLeft (Fin g)

@[simp]
theorem toSO3Tuple_apply (x : Fin g → SU2 × SU2) (j : Fin g) :
    toSO3Tuple g x j = (SU2.toSO3 (x j).1, SU2.toSO3 (x j).2) :=
  (rfl)

/-- Every tuple of `SO(3)` lifts to a tuple of `SU(2)`. -/
theorem toSO3Tuple_surjective (g : ℕ) : Function.Surjective (toSO3Tuple g) := fun y ↦
  ⟨fun j ↦ (Function.surjInv SU2.toSO3_surjective (y j).1,
      Function.surjInv SU2.toSO3_surjective (y j).2),
    funext fun j ↦ by simp [Function.surjInv_eq SU2.toSO3_surjective]⟩

/-- Two tuples of `SU(2)` have the same image in `SO(3)` exactly when they differ by a central
twist, entrywise multiplication by elements of `Z(SU(2)) = {1, -1}`. -/
theorem toSO3Tuple_eq_toSO3Tuple_iff {x x' : Fin g → SU2 × SU2} :
    toSO3Tuple g x = toSO3Tuple g x' ↔
      ∃ ε : Fin g → Subgroup.center SU2 × Subgroup.center SU2,
        x' = fun j ↦ ((ε j).1.val * (x j).1, (ε j).2.val * (x j).2) := by
  have hker {a b : SU2} : SU2.toSO3 a = SU2.toSO3 b ↔ b * a⁻¹ ∈ Subgroup.center SU2 := by
    rw [← SU2.ker_toSO3, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one, eq_comm]
  constructor
  · intro h
    have hj (j : Fin g) : SU2.toSO3 (x j).1 = SU2.toSO3 (x' j).1 ∧
        SU2.toSO3 (x j).2 = SU2.toSO3 (x' j).2 := by
      simpa [Prod.ext_iff] using congrFun h j
    exact ⟨fun j ↦ (⟨_, hker.mp (hj j).1⟩, ⟨_, hker.mp (hj j).2⟩), funext fun j ↦ by simp⟩
  · rintro ⟨ε, rfl⟩
    funext j
    have hε (c : Subgroup.center SU2) (a : SU2) : SU2.toSO3 a = SU2.toSO3 (c.val * a) :=
      hker.mpr (by simp)
    simp only [toSO3Tuple_apply, ← hε]

/-- Simultaneous conjugation commutes with the entrywise double cover. -/
theorem toSO3Tuple_conjAct_smul (u : SU2) (x : Fin g → SU2 × SU2) :
    toSO3Tuple g (ConjAct.toConjAct u • x) = ConjAct.toConjAct (SU2.toSO3 u) • toSO3Tuple g x := by
  funext j
  simp [ConjAct.smul_def]

/-! ### The commutator product in `SO(3)` and the two classes -/

/-- The ordered commutator product `(a₁, b₁, …, a_g, b_g) ↦ ⁅a₁, b₁⁆ ⋯ ⁅a_g, b_g⁆` in `SO(3)`.
A tuple with product `1` is the holonomy of a flat `SO(3)`-connection on a closed oriented surface
of genus `g`. -/
def commutatorProductSO3 (g : ℕ) (y : Fin g → SO3 × SO3) : SO3 :=
  (List.ofFn fun j ↦ ⁅(y j).1, (y j).2⁆).prod

theorem commutatorProductSO3_def (y : Fin g → SO3 × SO3) :
    commutatorProductSO3 g y = (List.ofFn fun j ↦ ⁅(y j).1, (y j).2⁆).prod :=
  (rfl)

/-- The double cover carries the commutator product of a tuple of `SU(2)` to the commutator
product of its image. -/
@[simp]
theorem commutatorProductSO3_toSO3Tuple (x : Fin g → SU2 × SU2) :
    commutatorProductSO3 g (toSO3Tuple g x) = SU2.toSO3 (commutatorProduct 2 g x) := by
  rw [commutatorProductSO3_def, commutatorProduct_apply, map_list_prod, List.map_ofFn]
  simp [Function.comp_def, map_commutatorElement]

/-- Simultaneous conjugation in `SO(3)` commutes with the ordered commutator product. -/
@[simp]
theorem commutatorProductSO3_conjAct_smul (R : ConjAct SO3) (y : Fin g → SO3 × SO3) :
    commutatorProductSO3 g (R • y) = R • commutatorProductSO3 g y := by
  obtain ⟨x, rfl⟩ := toSO3Tuple_surjective g y
  obtain ⟨u, hu⟩ := SU2.toSO3_surjective (ConjAct.ofConjAct R)
  obtain rfl : ConjAct.toConjAct (SU2.toSO3 u) = R := by rw [hu, ConjAct.toConjAct_ofConjAct]
  rw [← toSO3Tuple_conjAct_smul, commutatorProductSO3_toSO3Tuple, commutatorProductSO3_toSO3Tuple,
    commutatorProduct_conjAct_smul]
  simp [ConjAct.smul_def]

/-- **The `SO(3)` relation set of class `ζ`.** The images under the double cover of the tuples of
the twisted relation set `relationSet 2 ζ g`. For `ζ = 1` these are the holonomies of the flat
`SO(3)`-connections whose bundle has `w₂ = 0`, those that lift to `SU(2)`; for `ζ = -1` they are
the holonomies of the flat connections on the bundle with `w₂ ≠ 0`. -/
noncomputable def relationSetSO3 (ζ : ℂ) (g : ℕ) : Set (Fin g → SO3 × SO3) :=
  toSO3Tuple g '' relationSet 2 ζ g

/-- A tuple of `SO(3)` lies in the relation set of class `ζ` exactly when it has a lift in
`relationSet 2 ζ g`. -/
theorem mem_relationSetSO3 {ζ : ℂ} {y : Fin g → SO3 × SO3} :
    y ∈ relationSetSO3 ζ g ↔ ∃ x ∈ relationSet 2 ζ g, toSO3Tuple g x = y :=
  Iff.rfl

/-- Membership of a tuple of `SO(3)` in the relation set of class `ζ` can be tested on any of its
lifts to `SU(2)`. -/
@[simp]
theorem toSO3Tuple_mem_relationSetSO3_iff {ζ : ℂ} {x : Fin g → SU2 × SU2} :
    toSO3Tuple g x ∈ relationSetSO3 ζ g ↔ x ∈ relationSet 2 ζ g := by
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨x', hx', h⟩
  obtain ⟨ε, rfl⟩ := toSO3Tuple_eq_toSO3Tuple_iff.mp h
  exact center_mul_mem_relationSet ε hx'

/-- A tuple of `SO(3)` lies in the relation set of class `ζ` exactly when every lift of it lies
in `relationSet 2 ζ g`. -/
theorem mem_relationSetSO3_iff_forall {ζ : ℂ} {y : Fin g → SO3 × SO3} :
    y ∈ relationSetSO3 ζ g ↔ ∀ x, toSO3Tuple g x = y → x ∈ relationSet 2 ζ g := by
  refine ⟨fun hy x hx ↦ toSO3Tuple_mem_relationSetSO3_iff.mp (hx ▸ hy), fun h ↦ ?_⟩
  obtain ⟨x, rfl⟩ := toSO3Tuple_surjective g y
  exact ⟨x, h x rfl, rfl⟩

/-- **The two classes of flat `SO(3)`-connections.** A tuple of `SO(3)` satisfies the surface
relation `⁅a₁, b₁⁆ ⋯ ⁅a_g, b_g⁆ = 1` exactly when it lies in the class `w₂ = 0` or in the class
`w₂ ≠ 0`: the commutator product of any lift to `SU(2)` lies in the kernel `{1, -1}` of the double
cover. -/
theorem commutatorProductSO3_eq_one_iff {y : Fin g → SO3 × SO3} :
    commutatorProductSO3 g y = 1 ↔ y ∈ relationSetSO3 1 g ∨ y ∈ relationSetSO3 (-1) g := by
  obtain ⟨x, rfl⟩ := toSO3Tuple_surjective g y
  simp [SU2.toSO3_eq_one_iff]

/-- The classes `w₂ = 0` and `w₂ ≠ 0` of flat `SO(3)`-connections are disjoint. -/
theorem disjoint_relationSetSO3_one_neg_one (g : ℕ) :
    Disjoint (relationSetSO3 1 g) (relationSetSO3 (-1) g) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hx'
  rw [toSO3Tuple_mem_relationSetSO3_iff, mem_relationSet] at hx'
  rw [mem_relationSet] at hx
  have h := congrFun (congrFun (hx.symm.trans hx') 0) 0
  norm_num at h

/-- Simultaneous conjugation in `SO(3)` preserves the relation set of class `ζ`. -/
theorem conjAct_smul_mem_relationSetSO3 {ζ : ℂ} (R : ConjAct SO3) {y : Fin g → SO3 × SO3}
    (hy : y ∈ relationSetSO3 ζ g) : R • y ∈ relationSetSO3 ζ g := by
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨u, hu⟩ := SU2.toSO3_surjective (ConjAct.ofConjAct R)
  refine ⟨ConjAct.toConjAct u • x, conjAct_smul_mem_relationSet _ hx, ?_⟩
  rw [toSO3Tuple_conjAct_smul, hu, ConjAct.toConjAct_ofConjAct]

/-! ### Stabilizers and central twists -/

section Stabilizer

variable (x : Fin g → SU2 × SU2)

/-- Two lifts of the same rotation have the same commutator with every element of `SU(2)`. -/
private theorem commutatorElement_eq_of_toSO3_eq {u u' : SU2}
    (hu : SU2.toSO3 u = SU2.toSO3 u') (a : SU2) : ⁅u', a⁆ = ⁅u, a⁆ := by
  have hc : u⁻¹ * u' ∈ Subgroup.center SU2 := by
    rw [← SU2.ker_toSO3, MonoidHom.mem_ker, map_mul, map_inv, hu, inv_mul_cancel]
  simpa using commutatorElement_mul_mul_of_mem_center (a := u) (c := a) hc
    (Subgroup.one_mem _)

/-- A lift of an element of the stabilizer of `toSO3Tuple g x` has central commutators with all
entries of `x`. -/
private theorem commutatorElement_mem_center {R : ConjAct SO3}
    (hR : R ∈ MulAction.stabilizer (ConjAct SO3) (toSO3Tuple g x)) {u : SU2}
    (hu : SU2.toSO3 u = ConjAct.ofConjAct R) (j : Fin g) :
    ⁅u, (x j).1⁆ ∈ Subgroup.center SU2 ∧ ⁅u, (x j).2⁆ ∈ Subgroup.center SU2 := by
  have h := congrFun (MulAction.mem_stabilizer_iff.mp hR) j
  simp only [toSO3Tuple_apply, Pi.smul_apply, Prod.smul_mk, Prod.mk.injEq,
    ConjAct.smul_def] at h
  simp only [← SU2.ker_toSO3, MonoidHom.mem_ker, map_commutatorElement]
  rw [hu, commutatorElement_def, commutatorElement_def, h.1, h.2, mul_inv_cancel, mul_inv_cancel]
  exact ⟨rfl, rfl⟩

/-- The chosen lift to `SU(2)` of an element of `ConjAct SO(3)`. -/
private noncomputable def liftSU2 (R : ConjAct SO3) : SU2 :=
  Function.surjInv SU2.toSO3_surjective (ConjAct.ofConjAct R)

private theorem toSO3_liftSU2 (R : ConjAct SO3) : SU2.toSO3 (liftSU2 R) = ConjAct.ofConjAct R :=
  Function.surjInv_eq SU2.toSO3_surjective _

/-- **The central twist of a stabilizer element.** Let `R ∈ SO(3)` fix the image of a tuple
`x = (A₁, B₁, …, A_g, B_g)` of `SU(2)` under simultaneous conjugation, and let `u ∈ SU(2)` lift
`R`. Then `u` conjugates every entry `A` of `x` to `⁅u, A⁆ A`, and the commutators `⁅u, A⁆` are
central and independent of the lift
(`TauCeti.coe_fst_stabilizerCenterTwist_apply`, `TauCeti.coe_snd_stabilizerCenterTwist_apply`).
This is the homomorphism `R ↦ (⁅u, A_j⁆, ⁅u, B_j⁆)_j` to the central-twist group, by which a lift
of `R` acts on `x` (`TauCeti.conjAct_smul_eq_stabilizerCenterTwist`). -/
noncomputable def stabilizerCenterTwist :
    MulAction.stabilizer (ConjAct SO3) (toSO3Tuple g x) →*
      (Fin g → Subgroup.center SU2 × Subgroup.center SU2) where
  toFun R j :=
    (⟨_, (commutatorElement_mem_center x R.property (toSO3_liftSU2 R) j).1⟩,
      ⟨_, (commutatorElement_mem_center x R.property (toSO3_liftSU2 R) j).2⟩)
  map_one' := by
    have h := toSO3_liftSU2 1
    rw [ConjAct.ofConjAct_one, ← map_one SU2.toSO3] at h
    funext j
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
      simp [← commutatorElement_eq_of_toSO3_eq h]
  map_mul' R S := by
    have h : SU2.toSO3 (liftSU2 R * liftSU2 S) = SU2.toSO3 (liftSU2 (R * S : ConjAct SO3)) := by
      rw [map_mul, toSO3_liftSU2, toSO3_liftSU2, toSO3_liftSU2, ConjAct.ofConjAct_mul]
    have hmul {a : SU2} (ha : ⁅liftSU2 S, a⁆ ∈ Subgroup.center SU2) :
        ⁅liftSU2 (R * S : ConjAct SO3), a⁆ = ⁅liftSU2 R, a⁆ * ⁅liftSU2 S, a⁆ := by
      rw [commutatorElement_eq_of_toSO3_eq h, commutatorElement_mul_left_of_commute
        (Subgroup.mem_center_iff.mp ha _)]
      exact (Subgroup.mem_center_iff.mp ha _).symm
    funext j
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact hmul (commutatorElement_mem_center x S.property (toSO3_liftSU2 S) j).1
    · exact hmul (commutatorElement_mem_center x S.property (toSO3_liftSU2 S) j).2

variable {x}

/-- **The stabilizer of the image of a tuple.** A rotation lifting to `u ∈ SU(2)` fixes the image
in `SO(3)` of a tuple `x` of `SU(2)` under simultaneous conjugation exactly when the commutators of
`u` with all entries of `x` are central, that is, when `u` conjugates every entry to `±` itself. -/
theorem toConjAct_toSO3_mem_stabilizer_toSO3Tuple_iff {u : SU2} :
    ConjAct.toConjAct (SU2.toSO3 u) ∈ MulAction.stabilizer (ConjAct SO3) (toSO3Tuple g x) ↔
      ∀ j, ⁅u, (x j).1⁆ ∈ Subgroup.center SU2 ∧ ⁅u, (x j).2⁆ ∈ Subgroup.center SU2 := by
  refine ⟨fun hR ↦ commutatorElement_mem_center x hR (ConjAct.ofConjAct_toConjAct _).symm,
    fun h ↦ ?_⟩
  have hfix {a : SU2} (ha : ⁅u, a⁆ ∈ Subgroup.center SU2) :
      SU2.toSO3 (u * a * u⁻¹) = SU2.toSO3 a := by
    rw [← SU2.ker_toSO3, MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def,
      mul_inv_eq_one] at ha
    simpa using ha
  rw [MulAction.mem_stabilizer_iff, ← toSO3Tuple_conjAct_smul]
  funext j
  simp [ConjAct.smul_def, hfix (h j).1, hfix (h j).2]

/-- The first coordinates of the central twist of `R` are the commutators of any lift of `R`
with the entries `A_j`. -/
theorem coe_fst_stabilizerCenterTwist_apply
    (R : MulAction.stabilizer (ConjAct SO3) (toSO3Tuple g x)) {u : SU2}
    (hu : SU2.toSO3 u = ConjAct.ofConjAct (R : ConjAct SO3)) (j : Fin g) :
    ((stabilizerCenterTwist x R j).1 : SU2) = ⁅u, (x j).1⁆ := by
  rw [← commutatorElement_eq_of_toSO3_eq (hu.trans (toSO3_liftSU2 _).symm)]
  rfl

/-- The second coordinates of the central twist of `R` are the commutators of any lift of `R`
with the entries `B_j`. -/
theorem coe_snd_stabilizerCenterTwist_apply
    (R : MulAction.stabilizer (ConjAct SO3) (toSO3Tuple g x)) {u : SU2}
    (hu : SU2.toSO3 u = ConjAct.ofConjAct (R : ConjAct SO3)) (j : Fin g) :
    ((stabilizerCenterTwist x R j).2 : SU2) = ⁅u, (x j).2⁆ := by
  rw [← commutatorElement_eq_of_toSO3_eq (hu.trans (toSO3_liftSU2 _).symm)]
  rfl

/-- A lift `u` of an element `R` of the stabilizer of `toSO3Tuple g x` conjugates `x` to its
central twist by `stabilizerCenterTwist x R`. -/
theorem conjAct_smul_eq_stabilizerCenterTwist
    (R : MulAction.stabilizer (ConjAct SO3) (toSO3Tuple g x)) {u : SU2}
    (hu : SU2.toSO3 u = ConjAct.ofConjAct (R : ConjAct SO3)) :
    ConjAct.toConjAct u • x = fun j ↦
      ((stabilizerCenterTwist x R j).1.val * (x j).1,
        (stabilizerCenterTwist x R j).2.val * (x j).2) := by
  funext j
  refine Prod.ext ?_ ?_ <;>
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, ConjAct.smul_def,
      ConjAct.ofConjAct_toConjAct, coe_fst_stabilizerCenterTwist_apply R hu,
      coe_snd_stabilizerCenterTwist_apply R hu, commutatorElement_def, inv_mul_cancel_right]

/-- **Stabilizers in the class `w₂ ≠ 0` embed in the central-twist group.** For
`x ∈ relationSet 2 (-1) g`, the central twist is an injective homomorphism from the
`SO(3)`-stabilizer of the image of `x` to `(Z(SU(2)) × Z(SU(2)))^g`. -/
theorem injective_stabilizerCenterTwist (hx : x ∈ relationSet 2 (-1) g) :
    Function.Injective (stabilizerCenterTwist x) := by
  rw [injective_iff_map_eq_one]
  intro R hR
  obtain ⟨u, hu⟩ := SU2.toSO3_surjective (ConjAct.ofConjAct (R : ConjAct SO3))
  have hcomm (j : Fin g) : Commute u (x j).1 ∧ Commute u (x j).2 := by
    have h₁ := congrArg (fun ε ↦ ((ε j).1 : SU2)) hR
    have h₂ := congrArg (fun ε ↦ ((ε j).2 : SU2)) hR
    simp only [coe_fst_stabilizerCenterTwist_apply R hu, coe_snd_stabilizerCenterTwist_apply R hu,
      Pi.one_apply, Prod.fst_one, Prod.snd_one, OneMemClass.coe_one] at h₁ h₂
    exact ⟨commutatorElement_eq_one_iff_commute.mp h₁, commutatorElement_eq_one_iff_commute.mp h₂⟩
  have hu' := relationSet_stabilizer_central (IsPrimitiveRoot.neg_one 0 (by norm_num)) hx hcomm
  rw [← SU2.ker_toSO3, MonoidHom.mem_ker, hu] at hu'
  exact Subtype.ext (by simpa using congrArg ConjAct.toConjAct hu')

/-- **Stabilizers in the class `w₂ ≠ 0` are finite.** -/
theorem finite_stabilizer_toSO3Tuple (hx : x ∈ relationSet 2 (-1) g) :
    Finite (MulAction.stabilizer (ConjAct SO3) (toSO3Tuple g x)) := by
  have : Finite (Subgroup.center SU2) :=
    Finite.of_equiv _ (specialUnitaryGroup.centerEquivRootsOfUnity (n := Fin 2)).toEquiv.symm
  exact Finite.of_injective _ (injective_stabilizerCenterTwist hx)

/-- **Stabilizers in the class `w₂ ≠ 0` have exponent two.** Every element of the
`SO(3)`-stabilizer of the image of `x ∈ relationSet 2 (-1) g` squares to `1`. -/
theorem sq_eq_one_of_mem_stabilizer_toSO3Tuple (hx : x ∈ relationSet 2 (-1) g)
    (R : MulAction.stabilizer (ConjAct SO3) (toSO3Tuple g x)) : R ^ 2 = 1 := by
  refine injective_stabilizerCenterTwist hx ?_
  rw [map_pow, map_one]
  funext j
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · rw [Pi.pow_apply, Prod.pow_fst, SubgroupClass.coe_pow, Pi.one_apply, Prod.fst_one,
      OneMemClass.coe_one]
    exact SU2.sq_eq_one_iff_mem_center.mpr (stabilizerCenterTwist x R j).1.property
  · rw [Pi.pow_apply, Prod.pow_snd, SubgroupClass.coe_pow, Pi.one_apply, Prod.snd_one,
      OneMemClass.coe_one]
    exact SU2.sq_eq_one_iff_mem_center.mpr (stabilizerCenterTwist x R j).2.property

/-- **Stabilizers in the class `w₂ ≠ 0` are commutative.** -/
theorem commute_of_mem_stabilizer_toSO3Tuple (hx : x ∈ relationSet 2 (-1) g)
    (R S : MulAction.stabilizer (ConjAct SO3) (toSO3Tuple g x)) : Commute R S :=
  injective_stabilizerCenterTwist hx <| by
    rw [map_mul, map_mul]
    funext j
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
      simp only [Pi.mul_apply, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul] <;>
      exact Subgroup.mem_center_iff.mp (Subtype.property _) _

end Stabilizer

/-! ### A point of the class `w₂ ≠ 0` with stabilizer the Klein four-group -/

section KleinFour

/-- The quaternion pair `(diag(i, -i), !![0, 1; -1, 0])` followed by `g` pairs `(1, 1)`. -/
private noncomputable def quaternionTuple (g : ℕ) : Fin (g + 1) → SU2 × SU2 :=
  Fin.cons (SU2.binaryDihedralRotation 2, SU2.weylElement⁻¹) fun _ ↦ (1, 1)

/-- The commutator of the quaternion pair is `-1`. -/
private theorem coe_commutatorElement_quaternion :
    ((⁅SU2.binaryDihedralRotation 2, SU2.weylElement⁻¹⁆ : SU2) : Matrix (Fin 2) (Fin 2) ℂ) =
      -1 := by
  simpa using mem_relationSet_one_iff.mp binaryDihedralRotation_two_weylElement_inv_mem_relationSet

private theorem commutatorElement_quaternion_mem_center :
    ⁅SU2.binaryDihedralRotation 2, SU2.weylElement⁻¹⁆ ∈ Subgroup.center SU2 :=
  SU2.mem_center_iff.mpr (Or.inr coe_commutatorElement_quaternion)

private theorem quaternionTuple_mem_relationSet (g : ℕ) :
    quaternionTuple g ∈ relationSet 2 (-1) (g + 1) := by
  rw [mem_relationSet, commutatorProduct_apply, List.ofFn_succ, List.prod_cons]
  simp [quaternionTuple, List.ofFn_const, coe_commutatorElement_quaternion]

/-- **A point of the class `w₂ ≠ 0` with stabilizer the Klein four-group.** In every genus
`g + 1`, the image in `SO(3)` of the quaternion pair `(A, B) = (diag(i, -i), !![0, 1; -1, 0])`,
with `⁅A, B⁆ = -1`, followed by `g` pairs `(1, 1)` lies in the class `w₂ ≠ 0`, and its
`SO(3)`-stabilizer is isomorphic to `Z(SU(2)) × Z(SU(2))`: the first-pair component of the central
twist is an isomorphism, the images of `A` and `B` being sent to `(1, -1)` and `(-1, 1)`. So the
flat `SO(3)`-connections of class `w₂ ≠ 0` do not all have trivial stabilizer. -/
theorem exists_mem_relationSetSO3_neg_one_nonempty_stabilizer_mulEquiv (g : ℕ) :
    ∃ y ∈ relationSetSO3 (-1) (g + 1), Nonempty (MulAction.stabilizer (ConjAct SO3) y ≃*
      Subgroup.center SU2 × Subgroup.center SU2) := by
  set A := SU2.binaryDihedralRotation 2
  set B := SU2.weylElement⁻¹
  set x := quaternionTuple g
  have hx := quaternionTuple_mem_relationSet g
  let c : Subgroup.center SU2 := ⟨⁅A, B⁆, commutatorElement_quaternion_mem_center⟩
  -- The center of `SU(2)` is `{1, c}`, and `c⁻¹ = c`.
  have hcases (a : Subgroup.center SU2) : a = 1 ∨ a = c := by
    rcases SU2.mem_center_iff.mp a.property with h | h
    · exact Or.inl (Subtype.ext (Subtype.ext h))
    · exact Or.inr (Subtype.ext (Subtype.ext (h.trans coe_commutatorElement_quaternion.symm)))
  have hc : c⁻¹ = c := inv_eq_of_mul_eq_one_right <| Subtype.ext <| by
    simpa [sq] using SU2.sq_eq_one_iff_mem_center.mpr c.property
  let φ := (Pi.evalMonoidHom (fun _ : Fin (g + 1) ↦ Subgroup.center SU2 × Subgroup.center SU2)
    0).comp (stabilizerCenterTwist x)
  -- The rotations of `A` and `B` fix the image of `x`, with twists `(1, c)` and `(c⁻¹, 1)`.
  have hmem (u : SU2) (hu₀ : ⁅u, A⁆ ∈ Subgroup.center SU2 ∧ ⁅u, B⁆ ∈ Subgroup.center SU2) :
      ConjAct.toConjAct (SU2.toSO3 u) ∈ MulAction.stabilizer (ConjAct SO3) (toSO3Tuple _ x) :=
    toConjAct_toSO3_mem_stabilizer_toSO3Tuple_iff.mpr fun j ↦ Fin.cases hu₀
      (fun _ ↦ by simp [x, quaternionTuple]) j
  have hφ (u : SU2) (hu₀) : φ ⟨_, hmem u hu₀⟩ = (⟨⁅u, A⁆, hu₀.1⟩, ⟨⁅u, B⁆, hu₀.2⟩) :=
    Prod.ext (Subtype.ext (coe_fst_stabilizerCenterTwist_apply _ rfl 0))
      (Subtype.ext (coe_snd_stabilizerCenterTwist_apply _ rfl 0))
  obtain ⟨RA, hRA⟩ : ∃ R, φ R = (1, c) := ⟨_, (hφ A ⟨by simp, c.property⟩).trans <| by
    simp [c, A, B]⟩
  obtain ⟨RB, hRB⟩ : ∃ R, φ R = (c⁻¹, 1) := ⟨_, (hφ B ⟨by
    rw [← commutatorElement_inv]; exact Subgroup.inv_mem _ c.property, by simp⟩).trans <|
    Prod.ext (Subtype.ext (commutatorElement_inv _ _).symm) (Subtype.ext (by simp))⟩
  refine ⟨_, ⟨x, hx, rfl⟩, ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩⟩⟩
  · -- Twists vanish automatically on the trivial pairs, so `φ` loses no information.
    rw [injective_iff_map_eq_one]
    intro R hR
    obtain ⟨u, hu⟩ := SU2.toSO3_surjective (ConjAct.ofConjAct (R : ConjAct SO3))
    refine (injective_iff_map_eq_one _).mp (injective_stabilizerCenterTwist hx) R <|
      funext fun j ↦ Fin.cases hR (fun k ↦ ?_) j
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · rw [coe_fst_stabilizerCenterTwist_apply R hu]
      simp [x, quaternionTuple]
    · rw [coe_snd_stabilizerCenterTwist_apply R hu]
      simp [x, quaternionTuple]
  · rintro ⟨a, b⟩
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl
    · exact ⟨1, map_one φ⟩
    · exact ⟨RA, hRA⟩
    · exact ⟨RB, hRB.trans (by rw [hc])⟩
    · exact ⟨RB * RA, by rw [map_mul, hRB, hRA, hc, Prod.mk_mul_mk, mul_one, one_mul]⟩

end KleinFour

end TauCeti
