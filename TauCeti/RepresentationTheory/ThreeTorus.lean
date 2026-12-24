/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.GenusOne
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.RepresentationTheory.SU2.Adjoint
import TauCeti.LinearAlgebra.Matrix.SpecialUnitaryGroup.Center

/-!
# Projective holonomies on the three-torus

Consider lifts to SU(r) of the three circle holonomies. The first commutes with the other
two and the transverse commutator is scalar. For a primitive scalar the transverse pair
has a single conjugacy class with central stabilizer, by the twisted genus-one results of
`TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary.GenusOne` and
`TauCeti.RepresentationTheory.SurfaceGroup.SpecialUnitary`. Thus the first holonomy is
central and completely classifies triples up to simultaneous conjugation.

In rank two with transverse commutator −1 this gives the two classes of the odd torus
model in Kronheimer–Mrowka, *Knots, sutures and excision*, §7.1, and Scaduto,
*Instantons and odd Khovanov homology*, §7.6. Twisting the first lift exchanges the
classes, whereas both transverse sign changes stabilize each class. This calculation
concerns the representation space and its orbit set, before comparison with connections.
-/

public section

namespace TauCeti

open _root_.Matrix (specialUnitaryGroup)

local notation "SU" r:max => specialUnitaryGroup (Fin r) ℂ
local notation "Z" r:max => Subgroup.center (SU r)

/-- A lifted projective holonomy triple on the three-torus. The transverse pair has
commutator `ζ • 1`, and conjugating both entries by the longitudinal holonomy fixes them. -/
@[ext]
structure ThreeTorusHolonomy (r : ℕ) (ζ : ℂ) where
  /-- The lift along the distinguished circle. -/
  longitudinal : SU r
  /-- The two lifts along the transverse torus, with prescribed scalar commutator. -/
  transverse : relationSet r ζ 1
  /-- The distinguished lift commutes with both transverse lifts. -/
  fixed : ConjAct.toConjAct longitudinal • transverse = transverse

namespace ThreeTorusHolonomy

variable {r : ℕ} {ζ : ℂ}

/-- Simultaneous change of frame on the three lifts. -/
instance : MulAction (ConjAct (SU r)) (ThreeTorusHolonomy r ζ) where
  smul u x := ⟨u • x.longitudinal, u • x.transverse, by
    simp only [ConjAct.smul_def, map_mul, map_inv, ConjAct.toConjAct_ofConjAct]
    rw [mul_smul, inv_smul_smul, mul_smul, x.fixed]⟩
  one_smul x := ThreeTorusHolonomy.ext (one_smul _ x.longitudinal) (one_smul _ x.transverse)
  mul_smul u v x := ThreeTorusHolonomy.ext (mul_smul u v x.longitudinal)
    (mul_smul u v x.transverse)

@[simp]
theorem longitudinal_conjAct_smul (u : ConjAct (SU r)) (x : ThreeTorusHolonomy r ζ) :
    (u • x).longitudinal = u • x.longitudinal := (rfl)

@[simp]
theorem transverse_conjAct_smul (u : ConjAct (SU r)) (x : ThreeTorusHolonomy r ζ) :
    (u • x).transverse = u • x.transverse := (rfl)

/-- Independent central changes of the three lifts, in longitudinal and transverse order. -/
abbrev Twist (r : ℕ) := Z r × (Fin 1 → Z r × Z r)

/-- Central twists act on lifts even for nonprimitive commutator. -/
instance : MulAction (Twist r) (ThreeTorusHolonomy r ζ) where
  smul ε x := ⟨ε.1.val * x.longitudinal, ε.2 • x.transverse, by
    rw [map_mul, mul_smul, ← smul_comm ε.2, x.fixed,
      conjAct_smul_relationSet_eq_self_of_mem_center ε.1.property]⟩
  one_smul x := ThreeTorusHolonomy.ext (one_mul _) (one_smul _ x.transverse)
  mul_smul ε δ x := ThreeTorusHolonomy.ext (mul_assoc _ _ _) (mul_smul ε.2 δ.2 x.transverse)

@[simp]
theorem longitudinal_twist_smul (ε : Twist r) (x : ThreeTorusHolonomy r ζ) :
    (ε • x).longitudinal = ε.1.val * x.longitudinal := (rfl)

@[simp]
theorem transverse_twist_smul (ε : Twist r) (x : ThreeTorusHolonomy r ζ) :
    (ε • x).transverse = ε.2 • x.transverse := (rfl)

instance : SMulCommClass (Twist r) (ConjAct (SU r)) (ThreeTorusHolonomy r ζ) where
  smul_comm ε u x := by
    apply ThreeTorusHolonomy.ext
    · simp only [longitudinal_twist_smul, longitudinal_conjAct_smul, smul_mul']
      have hz : ε.1.val ∈ MulAction.fixedPoints (ConjAct (SU r)) (SU r) := by
        rw [ConjAct.fixedPoints_eq_center]
        exact ε.1.property
      rw [MulAction.mem_fixedPoints.mp hz u]
    · simp only [transverse_twist_smul, transverse_conjAct_smul, smul_comm ε.2]

/-- Lifted triples modulo simultaneous conjugation, retaining central changes of lifts. -/
abbrev Classes (r : ℕ) (ζ : ℂ) :=
  MulAction.orbitRel.Quotient (ConjAct (SU r)) (ThreeTorusHolonomy r ζ)

/-- For primitive transverse commutator the longitudinal holonomy is central. -/
theorem longitudinal_mem_center (x : ThreeTorusHolonomy r ζ) (hζ : IsPrimitiveRoot ζ r) :
    x.longitudinal ∈ Z r :=
  (conjAct_smul_relationSet_eq_self_iff hζ x.transverse _).mp x.fixed

/-- The longitudinal component is unchanged by a change of frame in the primitive case. -/
theorem conjAct_smul_longitudinal (x : ThreeTorusHolonomy r ζ) (hζ : IsPrimitiveRoot ζ r)
    (u : ConjAct (SU r)) : u • x.longitudinal = x.longitudinal := by
  have hx := x.longitudinal_mem_center hζ
  rw [← SetLike.mem_coe, ← ConjAct.fixedPoints_eq_center] at hx
  exact MulAction.mem_fixedPoints.mp hx u

/-- For primitive commutator the entire triple has exactly the central stabilizer. -/
theorem stabilizer_conjAct (x : ThreeTorusHolonomy r ζ) (hζ : IsPrimitiveRoot ζ r) :
    MulAction.stabilizer (ConjAct (SU r)) x = Subgroup.center (ConjAct (SU r)) := by
  rw [← stabilizer_conjAct_relationSet_eq_center hζ x.transverse]
  ext u
  simp [MulAction.mem_stabilizer_iff, ThreeTorusHolonomy.ext_iff, x.conjAct_smul_longitudinal hζ u]

/-- Equality of longitudinal holonomies detects simultaneous conjugacy. -/
theorem mk_eq_mk_iff (hζ : IsPrimitiveRoot ζ r) (x y : ThreeTorusHolonomy r ζ) :
    (Quotient.mk _ x : Classes r ζ) = Quotient.mk _ y ↔ x.longitudinal = y.longitudinal := by
  rw [eq_comm, MulAction.quotientMk_eq_quotientMk_iff_exists_smul_eq]
  constructor
  · rintro ⟨u, rfl⟩
    rw [longitudinal_conjAct_smul, y.conjAct_smul_longitudinal hζ u]
  · intro h
    have := isPretransitive_conjAct_relationSet_genus_one hζ
    obtain ⟨u, hu⟩ := MulAction.exists_smul_eq (ConjAct (SU r)) y.transverse x.transverse
    exact ⟨u, ThreeTorusHolonomy.ext ((y.conjAct_smul_longitudinal hζ u).trans h.symm) hu⟩

/-- Classify triples by the longitudinal lift. The inverse pairs any central lift
with any solution of the transverse relation. -/
noncomputable def classesEquivCenter (hζ : IsPrimitiveRoot ζ r) : Classes r ζ ≃ Z r :=
  Setoid.surjectiveKerEqEquiv _ ⟨fun x => ⟨x.longitudinal, x.longitudinal_mem_center hζ⟩, by
    intro z
    obtain ⟨p⟩ := nonempty_relationSet_genus_one r ζ hζ
    exact ⟨⟨z.val, p, conjAct_smul_relationSet_eq_self_of_mem_center z.property p⟩, rfl⟩, by
    ext x y
    rw [Setoid.ker_def, Subtype.mk.injEq, ← mk_eq_mk_iff hζ, Quotient.eq]⟩

@[simp]
theorem classesEquivCenter_mk (hζ : IsPrimitiveRoot ζ r) (x : ThreeTorusHolonomy r ζ) :
    classesEquivCenter hζ (Quotient.mk _ x) =
      ⟨x.longitudinal, x.longitudinal_mem_center hζ⟩ := by
  simp [classesEquivCenter]

/-- Compute a representative of the inverse with a prescribed transverse pair. -/
theorem classesEquivCenter_symm_apply (hζ : IsPrimitiveRoot ζ r) (z : Z r)
    (p : relationSet r ζ 1) :
    (classesEquivCenter hζ).symm z =
      Quotient.mk _ ⟨z.val, p, conjAct_smul_relationSet_eq_self_of_mem_center z.property p⟩ := by
  apply (classesEquivCenter hζ).injective
  rw [Equiv.apply_symm_apply, classesEquivCenter_mk]

/-- Only the longitudinal twist survives passage to conjugacy classes. -/
@[simp]
theorem classesEquivCenter_smul (hζ : IsPrimitiveRoot ζ r) (ε : Twist r) (q : Classes r ζ) :
    classesEquivCenter hζ (ε • q) = ε.1 * classesEquivCenter hζ q := by
  induction q using Quotient.inductionOn with
  | _ x =>
    rw [MulAction.orbitRel.Quotient.smul_mk, classesEquivCenter_mk, classesEquivCenter_mk]
    exact Subtype.ext (longitudinal_twist_smul ε x)

/-- A twist fixes a class precisely when it is purely transverse. -/
theorem twist_smul_eq_self_iff (hζ : IsPrimitiveRoot ζ r) (ε : Twist r) (q : Classes r ζ) :
    ε • q = q ↔ ε.1 = 1 := by
  rw [← (classesEquivCenter hζ).injective.eq_iff, classesEquivCenter_smul, mul_eq_right]

/-- The longitudinal twists act simply transitively on the classes. -/
theorem existsUnique_longitudinal_twist (hζ : IsPrimitiveRoot ζ r) (p q : Classes r ζ) :
    ∃! z : Z r, ((z, 1) : Twist r) • p = q := by
  simp only [← (classesEquivCenter hζ).injective.eq_iff, classesEquivCenter_smul]
  exact ⟨_, div_mul_cancel _ _, fun _ h => eq_div_iff_mul_eq'.mpr h⟩

/-- The order of the class set for a primitive transverse commutator.
In particular the odd rank-two model has two classes. -/
theorem natCard_classes [NeZero r] (hζ : IsPrimitiveRoot ζ r) :
    Nat.card (Classes r ζ) = r := by
  let e := _root_.Matrix.specialUnitaryGroup.centerEquivRootsOfUnity (n := Fin r)
  rw [Nat.card_congr (classesEquivCenter hζ), Nat.card_congr e.toEquiv, Fintype.card_fin]
  exact hζ.card_rootsOfUnity

/-- All transverse twists, and only those, form the stabilizer. -/
theorem stabilizer_twist (hζ : IsPrimitiveRoot ζ r) (q : Classes r ζ) :
    MulAction.stabilizer (Twist r) q =
      (⊥ : Subgroup (Z r)).prod (⊤ : Subgroup (Fin 1 → Z r × Z r)) := by
  ext ε
  simp [MulAction.mem_stabilizer_iff, twist_smul_eq_self_iff hζ, Subgroup.mem_prod]

/-- There are three independent central twists, giving eight sign changes in rank two. -/
theorem natCard_twist (r : ℕ) [NeZero r] : Nat.card (Twist r) = r ^ 3 := by
  let e := _root_.Matrix.specialUnitaryGroup.centerEquivRootsOfUnity (n := Fin r)
  have hc := (Nat.card_congr e.toEquiv).trans (Complex.card_rootsOfUnity _)
  simp [Twist, Nat.card_prod, Nat.card_fun, hc, pow_succ, mul_assoc]

/-- Every class has a stabilizer of order `r²`, hence four in the odd rank-two case. -/
theorem natCard_stabilizer_twist [NeZero r] (hζ : IsPrimitiveRoot ζ r) (q : Classes r ζ) :
    Nat.card (MulAction.stabilizer (Twist r) q) = r ^ 2 := by
  rw [stabilizer_twist hζ, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv]
  have hc := (Nat.card_congr (classesEquivCenter hζ).symm).trans (natCard_classes hζ)
  simp [Nat.card_prod, Nat.card_fun, hc, sq]

/-- Every odd rank-two triple is conjugate to a quaternion pair with first lift `±1`. -/
theorem exists_conjAct_smul_eq_quaternion (x : ThreeTorusHolonomy 2 (-1)) :
    ∃ u : ConjAct (SU 2),
      ((u • x).longitudinal = 1 ∨ (u • x).longitudinal = SU2.torusHom (-1)) ∧
      (u • x).transverse.val 0 = (SU2.binaryDihedralRotation 2, SU2.weylElement⁻¹) := by
  have hζ : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
  have := isPretransitive_conjAct_relationSet_genus_one hζ
  obtain ⟨u, hu⟩ := MulAction.exists_smul_eq (ConjAct (SU 2)) x.transverse
    ⟨_, binaryDihedralRotation_two_weylElement_inv_mem_relationSet⟩
  refine ⟨u, ?_, ?_⟩
  · have h := (u • x).longitudinal_mem_center hζ
    rwa [← SetLike.mem_coe, SU2.coe_center, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  · rw [transverse_conjAct_smul, hu]

end ThreeTorusHolonomy

end TauCeti
