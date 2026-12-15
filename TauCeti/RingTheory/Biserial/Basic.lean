/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
public import TauCeti.RingTheory.Uniserial.Basic
import Mathlib.RingTheory.Finiteness.Small
import TauCeti.RingTheory.Jacobson.Module

/-!
# Biserial radicals and biserial rings

An indecomposable projective has a biserial radical if its radical is a sum of two uniserial
submodules with zero or simple intersection. Either branch may vanish. The condition on
finitely generated indecomposable projectives on both sides defines a biserial ring.

We formulate the branch condition for a submodule of an ambient module. In particular it
can be applied to left ideals in the ring itself. Totality of lower intervals, the join of
the branches and their intersection can all be read from the submodule lattice. The same
holds for the radical, so a lattice isomorphism preserves the whole condition.

## References

* R. Vila-Freyer and W. Crawley-Boevey, *The structure of biserial algebras*, J. London
  Math. Soc. (2) 57 (1998), 41–54, introduction.
-/

public section

namespace Submodule

variable {R S M N : Type*} [Semiring R] [Semiring S] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module S N]

/-- A sum of two uniserial submodules meeting in zero or an atom. Over a ring the
latter means that the intersection is simple. -/
def IsBiserial (W : Submodule R M) : Prop :=
  ∃ U V : Submodule R M, Std.Total (α := Submodule R U) (· ≤ ·) ∧
    Std.Total (α := Submodule R V) (· ≤ ·) ∧ U ⊔ V = W ∧
    (U ⊓ V = ⊥ ∨ IsAtom (U ⊓ V))

/-- A biserial decomposition in the ambient lattice. -/
theorem isBiserial_iff {W : Submodule R M} :
    W.IsBiserial ↔ ∃ U V : Submodule R M, Std.Total (α := Submodule R U) (· ≤ ·) ∧
      Std.Total (α := Submodule R V) (· ≤ ·) ∧ U ⊔ V = W ∧
      (U ⊓ V = ⊥ ∨ IsAtom (U ⊓ V)) :=
  Iff.rfl

/-- A uniserial submodule is biserial, with zero as its second branch. -/
theorem isBiserial_of_total (W : Submodule R M) [Std.Total (α := Submodule R W) (· ≤ ·)] :
    W.IsBiserial :=
  ⟨W, ⊥, inferInstance, inferInstance, sup_bot_eq W, Or.inl (inf_bot_eq W)⟩

/-- The zero submodule has a decomposition with two zero branches. -/
@[simp]
theorem isBiserial_bot : (⊥ : Submodule R M).IsBiserial :=
  isBiserial_of_total _

/-- A sum of at most two uniserial submodules is biserial if distinct indices give
branches meeting in zero or an atom. The empty sum and a single branch are allowed. -/
theorem isBiserial_iSup_of_card_le_two {ι : Type*} {U : ι → Submodule R M}
    (hι : ENat.card ι ≤ 2) (hU : ∀ i, Std.Total (α := Submodule R (U i)) (· ≤ ·))
    (hUV : Pairwise fun i j ↦ U i ⊓ U j = ⊥ ∨ IsAtom (U i ⊓ U j)) :
    (⨆ i, U i).IsBiserial := by
  rcases hι.eq_or_lt with h | h
  · have hn : Nat.card ι = 2 := by rw [← ENat.toNat_card, h, ENat.toNat_ofNat]
    obtain ⟨i, j, hij, he⟩ := Nat.card_eq_two_iff.mp hn
    refine ⟨U i, U j, hU i, hU j, ?_, hUV hij⟩
    rw [← iSup_univ (f := U), ← he, iSup_pair]
  · have : Subsingleton ι := (ENat.card_le_one_iff_subsingleton ι).mp
      (Order.le_of_lt_succ h)
    rcases isEmpty_or_nonempty ι with hι | hne
    · simp
    · obtain ⟨i⟩ := hne
      rw [ciSup_subsingleton i]
      have := hU i
      exact (U i).isBiserial_of_total

/-- Transport both branches of a biserial submodule along a lattice isomorphism. -/
theorem IsBiserial.orderIso {W : Submodule R M} (h : W.IsBiserial)
    (e : Submodule R M ≃o Submodule S N) : (e W).IsBiserial := by
  obtain ⟨U, V, hU, hV, rfl, h⟩ := h
  refine ⟨e U, e V, (e.submodule_le_total_iff U).2 hU, (e.submodule_le_total_iff V).2 hV,
    (e.map_sup U V).symm, ?_⟩
  rw [← e.map_inf, e.isAtom_iff]
  exact h.imp_left fun hUV ↦ by rw [hUV, e.map_bot]

/-- Biseriality of a submodule is determined by the submodule lattice. -/
@[simp]
theorem _root_.OrderIso.isBiserial_iff (e : Submodule R M ≃o Submodule S N) (W : Submodule R M) :
    (e W).IsBiserial ↔ W.IsBiserial :=
  ⟨fun h ↦ by simpa only [e.symm_apply_apply] using h.orderIso e.symm, (·.orderIso e)⟩

end Submodule

namespace TauCeti

section Module

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N]

/-- The Jacobson radical of the module admits a biserial decomposition. -/
def HasBiserialRadical (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  (Module.jacobson R M).IsBiserial

/-- Read the radical condition as a decomposition of a submodule of `M`. -/
theorem hasBiserialRadical_def :
    HasBiserialRadical R M ↔ (Module.jacobson R M).IsBiserial :=
  Iff.rfl

/-- The two branches lie in the original module and sum to its radical. -/
theorem hasBiserialRadical_iff :
    HasBiserialRadical R M ↔ ∃ U V : Submodule R M,
      Std.Total (α := Submodule R U) (· ≤ ·) ∧ Std.Total (α := Submodule R V) (· ≤ ·) ∧
      U ⊔ V = Module.jacobson R M ∧
      (U ⊓ V = ⊥ ∨ IsSimpleModule R ↥(U ⊓ V : Submodule R M)) := by
  simp only [HasBiserialRadical, Submodule.isBiserial_iff, isSimpleModule_iff_isAtom]

/-- A uniserial module has biserial radical, including when the module is zero. -/
theorem hasBiserialRadical_of_total (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]
    [Std.Total (α := Submodule R M) (· ≤ ·)] : HasBiserialRadical R M :=
  (Module.jacobson R M).isBiserial_of_total

/-- An isomorphism of submodule lattices preserves and reflects the biserial radical condition. -/
theorem _root_.OrderIso.hasBiserialRadical_iff (e : Submodule R M ≃o Submodule S N) :
    HasBiserialRadical S N ↔ HasBiserialRadical R M := by
  rw [HasBiserialRadical, HasBiserialRadical, Module.jacobson_eq_radical,
    Module.jacobson_eq_radical, ← e.map_radical, e.isBiserial_iff]

/-- A semilinear equivalence preserves and reflects the biserial radical condition. -/
theorem _root_.LinearEquiv.hasBiserialRadical_iff {σ : R →+* S} {τ : S →+* R}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : M ≃ₛₗ[σ] N) :
    HasBiserialRadical S N ↔ HasBiserialRadical R M :=
  (Submodule.orderIsoMapComap e).hasBiserialRadical_iff

end Module

universe u v

/-- Every finitely generated indecomposable projective left module has biserial radical. -/
def IsLeftBiserial (R : Type u) [Ring R] : Prop :=
  ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P],
    IsIndecomposableModule R P → HasBiserialRadical R P

/-- A ring is biserial if the left and right projective conditions both hold. -/
def IsBiserial (R : Type u) [Ring R] : Prop := IsLeftBiserial R ∧ IsLeftBiserial Rᵐᵒᵖ

/-- The left projective test in the universe of the ring. -/
theorem isLeftBiserial_iff (R : Type u) [Ring R] :
    IsLeftBiserial R ↔ ∀ (P : Type u) [AddCommGroup P] [Module R P] [Module.Finite R P]
      [Module.Projective R P], IsIndecomposableModule R P → HasBiserialRadical R P :=
  Iff.rfl

/-- Test the left projective condition for the ring and its opposite. -/
theorem isBiserial_iff (R : Type u) [Ring R] :
    IsBiserial R ↔ IsLeftBiserial R ∧ IsLeftBiserial Rᵐᵒᵖ :=
  Iff.rfl

variable {R : Type u} [Ring R]

/-- The left condition for a biserial ring. -/
theorem IsBiserial.isLeftBiserial (h : IsBiserial R) : IsLeftBiserial R := h.1

/-- The right condition for a biserial ring. -/
theorem IsBiserial.isLeftBiserial_op (h : IsBiserial R) : IsLeftBiserial Rᵐᵒᵖ := h.2

private theorem hasBiserialRadical_of_small [Small.{v} R]
    (h : ∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.Finite R P]
      [Module.Projective R P], IsIndecomposableModule R P → HasBiserialRadical R P)
    {P : Type*} [AddCommGroup P] [Module R P] [Module.Finite R P] [Module.Projective R P]
    (hP : IsIndecomposableModule R P) : HasBiserialRadical R P := by
  have : Small.{v} P := Module.Finite.small R P
  let e := Shrink.linearEquiv.{v} R P
  exact e.hasBiserialRadical_iff.mpr (h _ (hP.of_linearEquiv e.symm))

/-- The left projective test applies to modules in any universe. -/
theorem IsLeftBiserial.hasBiserialRadical (h : IsLeftBiserial R) {P : Type v} [AddCommGroup P]
    [Module R P] [Module.Finite R P] [Module.Projective R P] (hP : IsIndecomposableModule R P) :
    HasBiserialRadical R P :=
  hasBiserialRadical_of_small ((isLeftBiserial_iff R).mp h) hP

/-- It suffices to test projectives in any universe in which the ring is small. -/
theorem isLeftBiserial_iff_of_small (R : Type u) [Ring R] [Small.{v} R] :
    IsLeftBiserial R ↔ ∀ (P : Type v) [AddCommGroup P] [Module R P] [Module.Finite R P]
      [Module.Projective R P], IsIndecomposableModule R P → HasBiserialRadical R P :=
  ⟨fun h _ _ _ _ _ ↦ h.hasBiserialRadical, fun h _ _ _ _ _ ↦ hasBiserialRadical_of_small h⟩

end TauCeti
