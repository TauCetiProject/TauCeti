/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import TauCeti.RepresentationTheory.KLR.Parameters.Basic
public import TauCeti.Algebra.MonoidAlgebra.Units

/-!
# Universal coefficients for quiver Hecke algebras

For a symmetrizable Cartan matrix, the leading coefficients of the quiver Hecke
parameters are units, shared between opposite ordered pairs only at disconnected
colours. Lower coefficients are shared after exchanging both colours and exponents.
This module constructs the integer Laurent polynomial ring with exactly these
independent parameters. Its universal property specializes the parameters to any
commutative ring, including rings with zero divisors.

`TauCeti.KLR.UniversalCoefficients` is a polynomial ring in the lower parameters
with invertible monomials indexed by the leading parameters. The symmetry relations
are imposed on the variable indices, so the universal coefficient ring is a domain.
`TauCeti.KLR.UniversalCoefficients.specialize` and its uniqueness theorem express
that every admissible coefficient family comes from this ring.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §§3.2.2 and 3.3.3.
* J. Brundan, *On the definition of Kac–Moody 2-category*, §1.
-/

public section

namespace TauCeti.KLR

variable {I : Type*} (D : SymmetrizableDatum I)

/-- An oriented lower-coefficient position, with both exponents in their allowed ranges. -/
@[ext]
structure LowerSlot where
  /-- The first colour. -/
  left : I
  /-- The second colour. -/
  right : I
  /-- Lower coefficients occur only at distinct colours. -/
  distinct : left ≠ right
  /-- The exponent of the first variable. -/
  leftPower : Fin (-D.cartan left right).toNat
  /-- The exponent of the second variable. -/
  rightPower : Fin (-D.cartan right left).toNat

namespace LowerSlot

variable {D}

/-- Exchange the two colours and their exponents. -/
def swap (a : LowerSlot D) : LowerSlot D :=
  ⟨a.right, a.left, a.distinct.symm, a.rightPower, a.leftPower⟩

/-- Swapping an explicit lower-coefficient position exchanges its colours and exponents. -/
@[simp]
theorem swap_mk (i j : I) (h : i ≠ j)
    (p : Fin (-D.cartan i j).toNat) (q : Fin (-D.cartan j i).toNat) :
    (⟨i, j, h, p, q⟩ : LowerSlot D).swap = ⟨j, i, h.symm, q, p⟩ := (rfl)

@[simp]
theorem swap_left (a : LowerSlot D) : a.swap.left = a.right := (rfl)

@[simp]
theorem swap_right (a : LowerSlot D) : a.swap.right = a.left := (rfl)

@[simp]
theorem swap_leftPower (a : LowerSlot D) : (a.swap.leftPower : ℕ) = a.rightPower := (rfl)

@[simp]
theorem swap_rightPower (a : LowerSlot D) : (a.swap.rightPower : ℕ) = a.leftPower := (rfl)

@[simp]
theorem swap_swap (a : LowerSlot D) : a.swap.swap = a := (rfl)

end LowerSlot

/-- Identify opposite leading positions only when their Cartan entry is zero. -/
def leadingSetoid : Setoid {ij : I × I // ij.1 ≠ ij.2} where
  r a b := a = b ∨ (D.cartan a.val.1 a.val.2 = 0 ∧ a.val.swap = b.val)
  iseqv := ⟨fun _ ↦ Or.inl rfl, by
    rintro a b (rfl | ⟨h, hab⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨by simpa [← hab] using (D.zero_comm _ _).mp h, by simp [← hab]⟩,
    by
    rintro a b c (rfl | ⟨ha, hab⟩) hbc
    · exact hbc
    · rcases hbc with rfl | ⟨_, hbc⟩
      · exact Or.inr ⟨ha, hab⟩
      · exact Or.inl (Subtype.ext (by simpa [← hab] using hbc))⟩

/-- Identify lower positions under simultaneous exchange of colours and exponents. -/
def lowerSetoid : Setoid (LowerSlot D) where
  r a b := a = b ∨ a.swap = b
  iseqv := ⟨fun _ ↦ Or.inl rfl, by
    rintro a b (rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr a.swap_swap,
    by
    rintro a b c (rfl | rfl) hbc
    · exact hbc
    · rcases hbc with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl a.swap_swap.symm⟩

/-- Indices of independent leading units: opposite orientations coincide precisely
at disconnected colours. -/
abbrev LeadingIndex : Type _ := Quotient (leadingSetoid D)

/-- Indices of independent lower coefficients, modulo exchanging colours and exponents. -/
abbrev LowerIndex : Type _ := Quotient (lowerSetoid D)

/-- The leading-unit index attached to an ordered pair of distinct colours. -/
def leadingIndex (i j : I) (h : i ≠ j) : LeadingIndex D :=
  Quotient.mk _ ⟨(i, j), h⟩

/-- The lower-coefficient index attached to an oriented exponent position. -/
def lowerIndex (a : LowerSlot D) : LowerIndex D := Quotient.mk _ a

namespace LowerIndex

variable {D}

/-- Twice the missing symmetrizer weight of a lower parameter. For filtered indices the
subtraction is exact; on unrestricted indices above the weight bound it is truncated. -/
def coefficientDegree (a : LowerIndex D) : ℕ :=
  Quotient.lift (fun b : LowerSlot D =>
    KLR.coefficientDegree D b.left b.right b.leftPower b.rightPower) (by
    intro a b h
    rcases h with rfl | rfl
    · rfl
    · simp only [LowerSlot.swap_left, LowerSlot.swap_right, LowerSlot.swap_leftPower,
        LowerSlot.swap_rightPower]
      exact (coefficientDegree_symm D a.left a.right a.leftPower a.rightPower).symm) a

/-- The degree formula on an oriented lower-coefficient position. -/
@[simp]
theorem coefficientDegree_lowerIndex (a : LowerSlot D) :
    (lowerIndex D a).coefficientDegree =
      KLR.coefficientDegree D a.left a.right a.leftPower a.rightPower := (rfl)

end LowerIndex

/-- Every leading index is represented by an ordered pair of distinct colours. -/
theorem leadingIndex_surjective :
    Function.Surjective (fun ij : {ij : I × I // ij.1 ≠ ij.2} ↦
      leadingIndex D ij.val.1 ij.val.2 ij.property) := by
  intro a
  induction a using Quotient.inductionOn with
  | _ a => exact ⟨a, rfl⟩

/-- Every lower index is represented by an oriented lower-coefficient position. -/
theorem lowerIndex_surjective : Function.Surjective (lowerIndex D) := by
  intro a
  induction a using Quotient.inductionOn with
  | _ a => exact ⟨a, rfl⟩

/-- Equality of leading indices introduces no relations other than the disconnected swap. -/
theorem leadingIndex_eq_iff (i j k l : I) (hij : i ≠ j) (hkl : k ≠ l) :
    leadingIndex D i j hij = leadingIndex D k l hkl ↔
      (i = k ∧ j = l) ∨ (D.cartan i j = 0 ∧ j = k ∧ i = l) := by
  refine (Quotient.eq (r := leadingSetoid D) (x := ⟨(i, j), hij⟩)
    (y := ⟨(k, l), hkl⟩)).trans ?_
  constructor
  · rintro (h | ⟨hz, h⟩)
    · exact Or.inl (Prod.mk.inj (congrArg Subtype.val h))
    · exact Or.inr ⟨hz, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨hz, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hz, rfl⟩

/-- Equality of lower indices means equality or simultaneous reversal. -/
theorem lowerIndex_eq_iff (a b : LowerSlot D) :
    lowerIndex D a = lowerIndex D b ↔ a = b ∨ a.swap = b :=
  Quotient.eq

/-- Opposite leading indices coincide at disconnected colours. -/
theorem leadingIndex_swap {i j : I} (h : i ≠ j) (hz : D.cartan i j = 0) :
    leadingIndex D i j h = leadingIndex D j i h.symm :=
  (leadingIndex_eq_iff D _ _ _ _ _ _).2 (Or.inr ⟨hz, rfl, rfl⟩)

@[simp]
theorem lowerIndex_swap (a : LowerSlot D) : lowerIndex D a.swap = lowerIndex D a :=
  (lowerIndex_eq_iff D _ _).2 (Or.inr a.swap_swap)

/-- The universal quiver Hecke coefficient ring `ℤ[tᵢⱼ^(±1), sᵢⱼ^(pq)]`. Its group-algebra
exponents record the finitely supported integer powers of the leading parameters. -/
abbrev UniversalCoefficients :=
  AddMonoidAlgebra (MvPolynomial (LowerIndex D) ℤ) (LeadingIndex D →₀ ℤ)

namespace UniversalCoefficients

noncomputable section

/-- The universal invertible leading coefficient at a variable index. -/
def unit (a : LeadingIndex D) : (UniversalCoefficients D)ˣ :=
  groupAlgebraUnit (MvPolynomial (LowerIndex D) ℤ) (Finsupp.single a 1)

/-- The leading unit is the monomial with exponent one at its index. -/
-- An explicit rewrite preserves `unit` arguments for the evaluation simp lemmas.
theorem coe_unit (a : LeadingIndex D) :
    (unit D a : UniversalCoefficients D) = AddMonoidAlgebra.single (Finsupp.single a 1) 1 := by
  simp [unit]

/-- The universal lower generator at a variable index. -/
def lowerVar (a : LowerIndex D) : UniversalCoefficients D :=
  AddMonoidAlgebra.single 0 (MvPolynomial.X a)

/-- The leading coefficient `tᵢⱼ` of the universal family. -/
def t (i j : I) (h : i ≠ j) : (UniversalCoefficients D)ˣ := unit D (leadingIndex D i j h)

/-- The lower coefficient `sᵢⱼ^(pq)` of the universal family. -/
def s (a : LowerSlot D) : UniversalCoefficients D := lowerVar D (lowerIndex D a)

/-- The oriented leading coefficient is the unit at its leading index. -/
theorem t_def (i j : I) (h : i ≠ j) :
    t D i j h = unit D (leadingIndex D i j h) := (rfl)

/-- The oriented lower coefficient is the generator at its lower index. -/
theorem s_def (a : LowerSlot D) : s D a = lowerVar D (lowerIndex D a) := (rfl)

/-- The universal leading coefficients obey the disconnected-colour symmetry. -/
theorem t_swap {i j : I} (h : i ≠ j) (hz : D.cartan i j = 0) :
    t D i j h = t D j i h.symm := by rw [t, t, leadingIndex_swap D h hz]

@[simp]
theorem s_swap (a : LowerSlot D) : s D a.swap = s D a := by simp [s]

variable {R : Type*} [CommRing R]

/-- Evaluate the universal Laurent polynomial ring at arbitrary units and lower scalars. -/
def lift (u : LeadingIndex D → Rˣ) (c : LowerIndex D → R) : UniversalCoefficients D →+* R :=
  AddMonoidAlgebra.liftNCRingHom
    (MvPolynomial.eval₂Hom (Int.castRingHom R) c)
    ((Units.coeHom R).comp
      ((FreeAddCommGroup.lift (fun a ↦ Additive.ofMul (u a))).comp
        (FreeAddCommGroup.equivFinsupp (LeadingIndex D)).symm.toAddMonoidHom).toMultiplicativeLeft)
    (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem lift_unit (u : LeadingIndex D → Rˣ) (c : LowerIndex D → R) (a : LeadingIndex D) :
    lift D u c (unit D a) = u a := by
  rw [coe_unit]
  simp [lift, ← FreeAddCommGroup.toFinsupp_of]

@[simp]
theorem lift_lowerVar (u : LeadingIndex D → Rˣ) (c : LowerIndex D → R) (a : LowerIndex D) :
    lift D u c (lowerVar D a) = c a := by simp [lift, lowerVar]

@[simp]
theorem lift_t (u : LeadingIndex D → Rˣ) (c : LowerIndex D → R)
    (i j : I) (h : i ≠ j) :
    lift D u c (t D i j h) = u (leadingIndex D i j h) := by
  rw [t_def, lift_unit]

@[simp]
theorem lift_s (u : LeadingIndex D → Rˣ) (c : LowerIndex D → R) (a : LowerSlot D) :
    lift D u c (s D a) = c (lowerIndex D a) := by
  rw [s_def, lift_lowerVar]

/-- A homomorphism from the universal coefficient ring is determined by its values
on the leading units and lower coefficients. -/
@[ext high + 1]
theorem hom_ext {f g : UniversalCoefficients D →+* R}
    (hu : ∀ a, f (unit D a) = g (unit D a))
    (hc : ∀ a, f (lowerVar D a) = g (lowerVar D a)) : f = g := by
  apply AddMonoidAlgebra.ringHom_ext'
  · exact MvPolynomial.ringHom_ext (by simp) hc
  · have h : (f.toMonoidHom.comp (AddMonoidAlgebra.of _ _)).toHomUnits =
        (g.toMonoidHom.comp (AddMonoidAlgebra.of _ _)).toHomUnits := by
      apply MonoidHom.toAdditiveRight.injective
      apply Finsupp.addHom_ext'
      intro a
      apply AddMonoidHom.ext_int
      apply Additive.toMul.injective
      apply Units.ext
      simpa [MonoidHom.coe_toAdditiveRight, coe_unit] using hu a
    apply MonoidHom.ext
    intro m
    simpa only [MonoidHom.coe_toHomUnits, MonoidHom.comp_apply,
      RingHom.toMonoidHom_eq_coe] using congrArg (fun k ↦ (k m : R)) h

/-- Every evaluation is the unique map with its prescribed generator values. -/
theorem lift_unique (u : LeadingIndex D → Rˣ) (c : LowerIndex D → R)
    (f : UniversalCoefficients D →+* R)
    (hu : ∀ a, f (unit D a) = u a) (hc : ∀ a, f (lowerVar D a) = c a) :
    f = lift D u c :=
  hom_ext D (fun a ↦ (hu a).trans (lift_unit D u c a).symm)
    (fun a ↦ (hc a).trans (lift_lowerVar D u c a).symm)

/-- Evaluating the generators at themselves is the identity. -/
@[simp]
theorem lift_self : lift D (unit D) (lowerVar D) = RingHom.id _ := by
  apply hom_ext D <;> intro a <;> simp

/-- Evaluation commutes with change of coefficient ring. -/
theorem comp_lift {S : Type*} [CommRing S] (f : R →+* S)
    (u : LeadingIndex D → Rˣ) (c : LowerIndex D → R) :
    f.comp (lift D u c) = lift D (fun a ↦ Units.map f (u a)) (fun a ↦ f (c a)) := by
  apply hom_ext D <;> intro a <;> simp

/-- Specialize to oriented parameters satisfying exactly the quiver Hecke symmetries. -/
def specialize (u : ∀ i j : I, i ≠ j → Rˣ)
    (hu : ∀ i j h, D.cartan i j = 0 → u i j h = u j i h.symm)
    (c : LowerSlot D → R) (hc : ∀ a, c a.swap = c a) : UniversalCoefficients D →+* R :=
  lift D
    (Quotient.lift (fun a ↦ u a.val.1 a.val.2 a.property) (by
      rintro a b (rfl | ⟨hz, hab⟩)
      · rfl
      · have hb : b = ⟨a.val.swap, a.property.symm⟩ := Subtype.ext hab.symm
        subst b
        exact hu _ _ _ hz))
    (Quotient.lift c (by
      rintro a b (rfl | rfl)
      · rfl
      · exact (hc a).symm))

@[simp]
theorem specialize_t (u : ∀ i j : I, i ≠ j → Rˣ) (hu)
    (c : LowerSlot D → R) (hc) (i j : I) (h : i ≠ j) :
    specialize D u hu c hc (t D i j h) = u i j h := by
  simp [specialize, t, leadingIndex]

@[simp]
theorem specialize_s (u : ∀ i j : I, i ≠ j → Rˣ) (hu)
    (c : LowerSlot D → R) (hc) (a : LowerSlot D) :
    specialize D u hu c hc (s D a) = c a := by
  simp [specialize, s, lowerIndex]

/-- Ring homomorphisms agreeing on the oriented leading units and lower coefficients are equal. -/
theorem hom_ext_parameters {f g : UniversalCoefficients D →+* R}
    (ht : ∀ i j h, f (t D i j h) = g (t D i j h))
    (hs : ∀ a, f (s D a) = g (s D a)) : f = g := by
  apply hom_ext D
  · intro a
    obtain ⟨a, rfl⟩ := leadingIndex_surjective D a
    simpa only [t_def] using ht a.val.1 a.val.2 a.property
  · intro a
    obtain ⟨a, rfl⟩ := lowerIndex_surjective D a
    simpa only [s_def] using hs a

/-- Specializing the oriented parameters to themselves is the identity. -/
@[simp]
theorem specialize_self :
    specialize D (t D) (fun _ _ h hz ↦ t_swap D h hz) (s D) (s_swap D) = RingHom.id _ := by
  apply hom_ext_parameters D <;> intros <;> simp

/-- Specialization commutes with change of coefficient ring. -/
theorem comp_specialize {S : Type*} [CommRing S] (f : R →+* S)
    (u : ∀ i j : I, i ≠ j → Rˣ)
    (hu : ∀ i j h, D.cartan i j = 0 → u i j h = u j i h.symm)
    (c : LowerSlot D → R) (hc : ∀ a, c a.swap = c a) :
    f.comp (specialize D u hu c hc) =
      specialize D (fun i j h ↦ Units.map f (u i j h))
        (fun i j h hz ↦ congrArg (Units.map f.toMonoidHom) (hu i j h hz))
        (fun a ↦ f (c a)) (fun a ↦ congrArg f (hc a)) := by
  apply hom_ext_parameters D <;> intros <;> simp

/-- Every admissible oriented coefficient family has a unique specialization map. -/
theorem existsUnique_specialize (u : ∀ i j : I, i ≠ j → Rˣ)
    (hu : ∀ i j h, D.cartan i j = 0 → u i j h = u j i h.symm)
    (c : LowerSlot D → R) (hc : ∀ a, c a.swap = c a) :
    ∃! f : UniversalCoefficients D →+* R,
      (∀ i j h, f (t D i j h) = u i j h) ∧ (∀ a, f (s D a) = c a) := by
  refine ⟨specialize D u hu c hc, ⟨specialize_t D u hu c hc, specialize_s D u hu c hc⟩, ?_⟩
  intro f hf
  exact hom_ext_parameters D (fun i j h ↦ (hf.1 i j h).trans (specialize_t D u hu c hc i j h).symm)
    (fun a ↦ (hf.2 a).trans (specialize_s D u hu c hc a).symm)

end

end UniversalCoefficients

end TauCeti.KLR
