/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Steps

/-!
# Overlap components of two words

The vertices of the overlap graph are pairs of positions, so repeated visits to a
quiver vertex remain distinct. A simultaneous step with the same label identifies
the coefficients at its endpoints. A component contributes one free coefficient
precisely when every pair satisfies the vertex and boundary conditions. Isolated
pairs are included.

This is the coefficient description for the string case of W. Crawley-Boevey,
*Maps between representations of zero-relation algebras* (1989). Compare also
H. Krause, *Maps between tree and band modules* (1991), pp. 189–193.
-/

public section

namespace TauCeti.PathAlgebra.Position

open _root_.Quiver
open _root_.Quiver.Path (Position)

universe u v t

variable (k : Type t) [Semiring k]
variable {Q : Type u} [Quiver.{v} Q] {a b c d : Symmetrify Q}
variable {w : Path a b} {w' : Path c d}

/-- A directed edge in the overlap graph. Passing to the quotient identifies its
endpoints independently of the direction. -/
def MatchingStep (p q : Position w × Position w') : Prop :=
  ∃ (i j : Q) (e : i ⟶ j), Step e p.1 q.1 ∧ Step e p.2 q.2

theorem matchingStep_iff {p q : Position w × Position w'} :
    MatchingStep p q ↔ ∃ (i j : Q) (e : i ⟶ j), Step e p.1 q.1 ∧ Step e p.2 q.2 :=
  Iff.rfl

/-- At each pair, the vertices agree, every incoming step on the source lifts on the
target, and every outgoing step on the target lifts on the source. -/
def IsAdmissible (C : Quot (MatchingStep (w := w) (w' := w'))) : Prop :=
  ∀ p : Position w × Position w', Quot.mk MatchingStep p = C →
    p.1.vertex = p.2.vertex ∧
    (∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃x⦄, Step e x p.1 → ∃ y, Step e y p.2) ∧
    (∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃y⦄, Step e p.2 y → ∃ x, Step e p.1 x)

theorem isAdmissible_iff {C : Quot (MatchingStep (w := w) (w' := w'))} :
    IsAdmissible C ↔ ∀ p : Position w × Position w', Quot.mk MatchingStep p = C →
      p.1.vertex = p.2.vertex ∧
      (∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃x⦄, Step e x p.1 → ∃ y, Step e y p.2) ∧
      (∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃y⦄, Step e p.2 y → ∃ x, Step e p.1 x) :=
  Iff.rfl

/-- A connected component on which a graph map can be supported. -/
abbrev AdmissibleComponent (w : Path a b) (w' : Path c d) :=
  {C : Quot (MatchingStep (w := w) (w' := w')) // IsAdmissible C}

/-- Matrices with the vertex, propagation and boundary conditions for string maps.
The source position comes first. -/
def overlapMatrices (w : Path a b) (w' : Path c d) :
    Submodule k (Position w × Position w' → k) where
  carrier := {M |
    (∀ ⦃x y⦄, M (x, y) ≠ 0 → x.vertex = y.vertex) ∧
    (∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃x z y t⦄, Step e x z → Step e y t →
      M (x, y) = M (z, t)) ∧
    (∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃x z t⦄, Step e x z → M (z, t) ≠ 0 → ∃ y, Step e y t) ∧
    (∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃x y t⦄, Step e y t → M (x, y) ≠ 0 → ∃ z, Step e x z)}
  zero_mem' := by simp
  add_mem' := by
    intro M N hM hN
    have aux (p : Position w × Position w') (h : (M + N) p ≠ 0) : M p ≠ 0 ∨ N p ≠ 0 := by
      by_cases hp : M p = 0
      · exact Or.inr fun hq => h (by simp [hp, hq])
      · exact Or.inl hp
    exact ⟨fun _ _ h => (aux _ h).elim (fun hm => hM.1 hm) (fun hn => hN.1 hn),
      fun _ _ _ _ _ _ _ hx hy => congrArg₂ (· + ·) (hM.2.1 hx hy) (hN.2.1 hx hy),
      fun _ _ _ _ _ _ hx h => (aux _ h).elim (hM.2.2.1 hx) (hN.2.2.1 hx),
      fun _ _ _ _ _ _ hy h => (aux _ h).elim (hM.2.2.2 hy) (hN.2.2.2 hy)⟩
  smul_mem' := by
    intro r M hM
    have aux (p : Position w × Position w') (h : (r • M) p ≠ 0) : M p ≠ 0 :=
      right_ne_zero_of_smul (a := r) h
    exact ⟨fun _ _ h => hM.1 (aux _ h),
      fun _ _ _ _ _ _ _ hx hy => congrArg (r • ·) (hM.2.1 hx hy),
      fun _ _ _ _ _ _ hx h => hM.2.2.1 hx (aux _ h),
      fun _ _ _ _ _ _ hy h => hM.2.2.2 hy (aux _ h)⟩

variable {k}

theorem mem_overlapMatrices_iff {M : Position w × Position w' → k} :
    M ∈ overlapMatrices k w w' ↔
      (∀ ⦃x y⦄, M (x, y) ≠ 0 → x.vertex = y.vertex) ∧
      (∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃x z y t⦄, Step e x z → Step e y t →
        M (x, y) = M (z, t)) ∧
      (∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃x z t⦄, Step e x z → M (z, t) ≠ 0 → ∃ y, Step e y t) ∧
      (∀ ⦃i j : Q⦄ ⦃e : i ⟶ j⦄ ⦃x y t⦄, Step e y t → M (x, y) ≠ 0 → ∃ z, Step e x z) :=
  Iff.rfl

private def componentValue (M : overlapMatrices k w w') :
    Quot (MatchingStep (w := w) (w' := w')) → k :=
  Quot.lift M.val fun _ _ ⟨_, _, _, hx, hy⟩ => M.property.2.1 hx hy

private theorem admissible_of_ne_zero (M : overlapMatrices k w w')
    {C : Quot (MatchingStep (w := w) (w' := w'))} (h : componentValue M C ≠ 0) :
    IsAdmissible C := by
  rintro ⟨x, y⟩ rfl
  -- The quotient lift evaluates to the entry at this representative.
  change M.val (x, y) ≠ 0 at h
  exact ⟨M.property.1 h, fun _ _ _ _ hx => M.property.2.2.1 hx h,
    fun _ _ _ _ hy => M.property.2.2.2 hy h⟩

private noncomputable def extendCoeff (f : AdmissibleComponent w w' → k)
    (C : Quot (MatchingStep (w := w) (w' := w'))) : k := by
  classical
  exact if h : IsAdmissible C then f ⟨C, h⟩ else 0

private theorem extendCoeff_subtype (f : AdmissibleComponent w w' → k)
    (C : AdmissibleComponent w w') : extendCoeff f C.val = f C := by
  simp [extendCoeff, C.property]

private noncomputable def reconstruct (f : AdmissibleComponent w w' → k) :
    overlapMatrices k w w' := by
  refine ⟨fun p => extendCoeff f (Quot.mk MatchingStep p), ?_⟩
  have aux (p : Position w × Position w') (h : extendCoeff f (Quot.mk MatchingStep p) ≠ 0) :
      IsAdmissible (Quot.mk MatchingStep p) := by
    by_contra hn
    exact h (by simp [extendCoeff, hn])
  exact ⟨fun ⦃x y⦄ h => (aux (x, y) h _ rfl).1,
    fun ⦃i j e x z y t⦄ hx hy => congrArg (extendCoeff f)
      (Quot.sound (show MatchingStep (x, y) (z, t) from ⟨i, j, e, hx, hy⟩)),
    fun ⦃_ _ _ _ z t⦄ hx h => (aux (z, t) h _ rfl).2.1 hx,
    fun ⦃_ _ _ x y _⦄ hy h => (aux (x, y) h _ rfl).2.2 hy⟩

variable (k w w')

/-- Extract one coefficient on each admissible component. The inverse extends it by
zero on all other components. -/
noncomputable def overlapEquiv :
    overlapMatrices k w w' ≃ₗ[k] (AdmissibleComponent w w' → k) where
  toFun M C := componentValue M C.val
  invFun := reconstruct
  left_inv M := by
    apply Subtype.ext
    funext p
    -- Reconstruction reads the coefficient of the component containing the pair.
    change extendCoeff (fun C => componentValue M C.val) (Quot.mk MatchingStep p) = M.val p
    by_cases h : IsAdmissible (Quot.mk MatchingStep p)
    · exact extendCoeff_subtype (fun C => componentValue M C.val) ⟨_, h⟩
    · have hp : M.val p = 0 := by
        by_contra hn
        exact h (admissible_of_ne_zero M hn)
      simp [extendCoeff, h, hp]
  right_inv f := by
    funext C
    -- At a representative, the quotient lift reads the extended coefficient.
    change componentValue (reconstruct f) C.val = f C
    rw [← extendCoeff_subtype f C]
    obtain ⟨_, hp⟩ := Quot.exists_rep C.val
    rw [← hp]
    rfl
  map_add' M N := by
    funext C
    change componentValue (M + N) C.val = componentValue M C.val + componentValue N C.val
    obtain ⟨_, hp⟩ := Quot.exists_rep C.val
    rw [← hp]
    rfl
  map_smul' r M := by
    funext C
    change componentValue (r • M) C.val = r • componentValue M C.val
    obtain ⟨_, hp⟩ := Quot.exists_rep C.val
    rw [← hp]
    rfl

/-- Evaluate a component coefficient using any representative. -/
theorem overlapEquiv_apply (M : overlapMatrices k w w')
    (p : Position w × Position w') (C : AdmissibleComponent w w')
    (h : Quot.mk MatchingStep p = C.val) :
    overlapEquiv k w w' M C = M.val p := by
  change componentValue M C.val = M.val p
  rw [← h]
  rfl

theorem overlapEquiv_symm_apply (f : AdmissibleComponent w w' → k)
    (p : Position w × Position w') (C : AdmissibleComponent w w')
    (h : Quot.mk MatchingStep p = C.val) :
    ((overlapEquiv k w w').symm f).val p = f C := by
  change extendCoeff f (Quot.mk MatchingStep p) = f C
  rw [h, extendCoeff_subtype]

/-- The matrix of a single coefficient is constant on its component and zero elsewhere. -/
theorem overlapEquiv_symm_single [DecidableEq (AdmissibleComponent w w')]
    (C : AdmissibleComponent w w') (r : k) (p : Position w × Position w')
    [Decidable (Quot.mk MatchingStep p = C.val)] :
    ((overlapEquiv k w w').symm (Pi.single C r)).val p =
      if Quot.mk MatchingStep p = C.val then r else 0 := by
  split
  next h => rw [overlapEquiv_symm_apply k w w' _ p C h, Pi.single_eq_same]
  next h =>
    by_cases ha : IsAdmissible (Quot.mk MatchingStep p)
    · let D : AdmissibleComponent w w' := ⟨_, ha⟩
      have hne : D ≠ C := fun he => h (congrArg Subtype.val he)
      rw [overlapEquiv_symm_apply k w w' _ p D rfl, Pi.single_eq_of_ne hne]
    · change extendCoeff (Pi.single C r) (Quot.mk MatchingStep p) = 0
      simp [extendCoeff, ha]

end TauCeti.PathAlgebra.Position
