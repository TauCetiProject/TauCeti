/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.RepresentationTheory.Quiver.String.Steps

/-!
# Overlap components of two words

The vertices of the overlap graph are pairs of positions, so repeated visits to a
quiver vertex remain distinct. A simultaneous step with the same label identifies
the coefficients at its endpoints. A component contributes one free coefficient
precisely when every pair satisfies the vertex and boundary conditions. Isolated
pairs are included. For two admissible components, a middle witness propagates
across matching steps of the outer words and gives an admissible outer component.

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

section

variable {p q : Position w × Position w'}

/-- Exchanging the two words preserves simultaneous steps. -/
theorem MatchingStep.swap (h : MatchingStep p q) : MatchingStep p.swap q.swap := by
  obtain ⟨i, j, e, h₁, h₂⟩ := h
  exact ⟨i, j, e, h₂, h₁⟩

/-- Exchanging the words preserves undirected overlap edges. -/
theorem _root_.Relation.SymmGen.matchingStep_swap (h : Relation.SymmGen MatchingStep p q) :
    Relation.SymmGen MatchingStep p.swap q.swap :=
  Or.imp MatchingStep.swap MatchingStep.swap h

/-- Exchanging the words takes a connected pair of cuts to another connected pair. -/
theorem quot_mk_swap_eq_quot_mk_swap (h : Quot.mk MatchingStep p = Quot.mk MatchingStep q) :
    Quot.mk MatchingStep p.swap = Quot.mk MatchingStep q.swap :=
  congrArg (Quot.map Prod.swap (fun _ _ => MatchingStep.swap)) h

end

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

section

variable {f g : Symmetrify Q} {w'' : Path f g}
variable (C : AdmissibleComponent w w') (D : AdmissibleComponent w' w'')

/-- The composite relation on cuts, through a common middle position. -/
def Through (p : Position w × Position w'') : Prop :=
  Relation.Comp (fun x y => Quot.mk MatchingStep (x, y) = C.val)
    (fun y z => Quot.mk MatchingStep (y, z) = D.val) p.1 p.2

theorem through_iff {p : Position w × Position w''} :
    Through C D p ↔ ∃ y : Position w', Quot.mk MatchingStep (p.1, y) = C.val ∧
      Quot.mk MatchingStep (y, p.2) = D.val := Iff.rfl

private theorem through_step {p q : Position w × Position w''} (h : MatchingStep p q) :
    Through C D p ↔ Through C D q := by
  rw [through_iff, through_iff]
  obtain ⟨i, j, e, hx, hz⟩ := matchingStep_iff.mp h
  constructor
  · rintro ⟨y, hy, ht⟩
    obtain ⟨t, he⟩ := ((isAdmissible_iff.mp D.property) (y, p.2) ht).2.2 hz
    have hc : MatchingStep (p.1, y) (q.1, t) := matchingStep_iff.mpr ⟨i, j, e, hx, he⟩
    have hd : MatchingStep (y, p.2) (t, q.2) := matchingStep_iff.mpr ⟨i, j, e, he, hz⟩
    exact ⟨t, (Quot.sound hc).symm.trans hy, (Quot.sound hd).symm.trans ht⟩
  · rintro ⟨t, ht, hu⟩
    obtain ⟨y, he⟩ := ((isAdmissible_iff.mp C.property) (q.1, t) ht).2.1 hx
    have hc : MatchingStep (p.1, y) (q.1, t) := matchingStep_iff.mpr ⟨i, j, e, hx, he⟩
    have hd : MatchingStep (y, p.2) (t, q.2) := matchingStep_iff.mpr ⟨i, j, e, he, hz⟩
    exact ⟨y, (Quot.sound hc).trans ht, (Quot.sound hd).trans hu⟩

/-- Existence of a middle witness is constant on outer components. -/
theorem through_congr {p q : Position w × Position w''}
    (h : Quot.mk MatchingStep p = Quot.mk MatchingStep q) :
    Through C D p ↔ Through C D q :=
  iff_of_eq (congrArg (Quot.lift (Through C D)
    (fun _ _ he => propext (through_step C D he))) h)

/-- Outer cuts matched through a common middle cut form a pair in an admissible component. -/
theorem isAdmissible_of_through {p : Position w × Position w''} (h : Through C D p) :
    IsAdmissible (Quot.mk MatchingStep p) := by
  apply isAdmissible_iff.mpr
  intro q hq
  obtain ⟨y, hy, ht⟩ := (through_iff C D).mp ((through_congr C D hq).mpr h)
  obtain ⟨hv, hi, ho⟩ := (isAdmissible_iff.mp C.property) (q.1, y) hy
  obtain ⟨hv', hi', ho'⟩ := (isAdmissible_iff.mp D.property) (y, q.2) ht
  refine ⟨hv.trans hv', ?_, ?_⟩
  · intro i j e x hx
    obtain ⟨t, he⟩ := hi hx
    exact hi' he
  · intro i j e z hz
    obtain ⟨t, he⟩ := ho' hz
    exact ho he

end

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

private theorem componentValue_mk (M : overlapMatrices k w w') (p : Position w × Position w') :
    componentValue M (Quot.mk MatchingStep p) = M.val p := rfl

private theorem admissible_of_ne_zero (M : overlapMatrices k w w')
    {C : Quot (MatchingStep (w := w) (w' := w'))} (h : componentValue M C ≠ 0) :
    IsAdmissible C := by
  rintro ⟨x, y⟩ rfl
  rw [componentValue_mk] at h
  exact ⟨M.property.1 h, fun _ _ _ _ hx => M.property.2.2.1 hx h,
    fun _ _ _ _ hy => M.property.2.2.2 hy h⟩

/-- Every nonzero matrix entry belongs to an admissible component. -/
theorem isAdmissible_of_ne_zero (M : overlapMatrices k w w') {p : Position w × Position w'}
    (h : M.val p ≠ 0) : IsAdmissible (Quot.mk MatchingStep p) :=
  admissible_of_ne_zero M (by rwa [componentValue_mk])

private noncomputable def reconstruct (f : AdmissibleComponent w w' → k) :
    overlapMatrices k w w' := by
  refine ⟨fun p => Function.extend Subtype.val f 0 (Quot.mk MatchingStep p), ?_⟩
  have aux (p : Position w × Position w')
      (h : Function.extend Subtype.val f 0 (Quot.mk MatchingStep p) ≠ 0) :
      IsAdmissible (Quot.mk MatchingStep p) := by
    by_contra hn
    exact h (by rw [Function.extend_val_apply' hn, Pi.zero_apply])
  exact ⟨fun ⦃x y⦄ h => (aux (x, y) h _ rfl).1,
    fun ⦃i j e x z y t⦄ hx hy => congrArg (Function.extend Subtype.val f 0)
      (Quot.sound (show MatchingStep (x, y) (z, t) from ⟨i, j, e, hx, hy⟩)),
    fun ⦃_ _ _ _ z t⦄ hx h => (aux (z, t) h _ rfl).2.1 hx,
    fun ⦃_ _ _ x y _⦄ hy h => (aux (x, y) h _ rfl).2.2 hy⟩

private theorem reconstruct_val (f : AdmissibleComponent w w' → k) (p : Position w × Position w') :
    (reconstruct f).val p = Function.extend Subtype.val f 0 (Quot.mk MatchingStep p) := rfl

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
    rw [reconstruct_val]
    by_cases h : IsAdmissible (Quot.mk MatchingStep p)
    · rw [Function.extend_val_apply h]
      exact componentValue_mk M p
    · rw [Function.extend_val_apply' h, Pi.zero_apply]
      exact (not_ne_iff.mp (mt (isAdmissible_of_ne_zero M) h)).symm
  right_inv f := by
    funext C
    -- Expose the forward function of the equivalence under construction.
    change componentValue (reconstruct f) C.val = f C
    rw [← Subtype.val_injective.extend_apply f 0 C]
    obtain ⟨_, hp⟩ := Quot.exists_rep C.val
    rw [← hp, componentValue_mk, reconstruct_val]
  map_add' M N := by
    funext C
    -- Expose the quotient lifts before choosing a common representative.
    change componentValue (M + N) C.val = componentValue M C.val + componentValue N C.val
    obtain ⟨_, hp⟩ := Quot.exists_rep C.val
    rw [← hp, componentValue_mk, componentValue_mk, componentValue_mk]
    exact Pi.add_apply M.val N.val _
  map_smul' r M := by
    funext C
    -- Expose the quotient lifts before choosing a common representative.
    change componentValue (r • M) C.val = r • componentValue M C.val
    obtain ⟨_, hp⟩ := Quot.exists_rep C.val
    rw [← hp, componentValue_mk, componentValue_mk]
    exact Pi.smul_apply r M.val _

private theorem overlapEquiv_eq (M : overlapMatrices k w w') (C : AdmissibleComponent w w') :
    overlapEquiv k w w' M C = componentValue M C.val := rfl

private theorem overlapEquiv_symm_eq (f : AdmissibleComponent w w' → k) :
    (overlapEquiv k w w').symm f = reconstruct f := rfl

/-- Evaluate a component coefficient using any representative. -/
theorem overlapEquiv_apply (M : overlapMatrices k w w')
    (p : Position w × Position w') (C : AdmissibleComponent w w')
    (h : Quot.mk MatchingStep p = C.val) :
    overlapEquiv k w w' M C = M.val p := by
  rw [overlapEquiv_eq, ← h, componentValue_mk]

theorem overlapEquiv_symm_apply (f : AdmissibleComponent w w' → k)
    (p : Position w × Position w') (C : AdmissibleComponent w w')
    (h : Quot.mk MatchingStep p = C.val) :
    ((overlapEquiv k w w').symm f).val p = f C := by
  rw [overlapEquiv_symm_eq, reconstruct_val, h, Subtype.val_injective.extend_apply]

/-- Reconstruction vanishes off the admissible components. -/
theorem overlapEquiv_symm_apply_eq_zero (f : AdmissibleComponent w w' → k)
    (p : Position w × Position w') (h : ¬ IsAdmissible (Quot.mk MatchingStep p)) :
    ((overlapEquiv k w w').symm f).val p = 0 :=
  not_ne_iff.mp (mt (isAdmissible_of_ne_zero _) h)

/-- The matrix of a single coefficient is constant on its component and zero elsewhere. -/
@[simp]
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
    · exact overlapEquiv_symm_apply_eq_zero k w w' _ p ha

end TauCeti.PathAlgebra.Position
