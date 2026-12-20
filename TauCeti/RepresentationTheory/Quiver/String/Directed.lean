/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Basic
public import TauCeti.RepresentationTheory.Quiver.Symmetrify
import Mathlib.Combinatorics.Quiver.Covering

/-!
# Directed strings

Embedding an ordinary path into the double preserves and reflects contiguous factors.
Its reverse-arrow count is zero, excluding cancellations and nontrivial inverse factors.
Consequently a nonempty directed word is a string precisely when its path survives
modulo the ideal, even for relations of length greater than two.

See M. C. R. Butler and C. M. Ringel, *Auslander–Reiten sequences with few middle terms
and applications to string algebras* (1987), §3.
-/

public section

open _root_.Quiver

universe u v w

variable {Q : Type u} [Quiver.{v} Q] {a b i j : Q}

namespace TauCeti.PathAlgebra

/-- The inclusion into the doubled quiver is injective on paths with fixed endpoints. -/
theorem _root_.Quiver.Symmetrify.of_mapPath_injective :
    Function.Injective (Symmetrify.of.mapPath (a := a) (b := b)) := by
  have hs : ∀ i : Q, Function.Injective (Symmetrify.of.star i) := by
    intro i p q h
    exact Sum.inl.inj (congrArg (symmetrifyStar i) h)
  intro p q h
  have he : PathStar.mk p = PathStar.mk q :=
    Symmetrify.of.pathStar_injective hs a (congrArg PathStar.mk h)
  exact (Sigma.mk.inj he).2.eq

private theorem factor_weights {x y : Symmetrify Q} {q : Path x y} {p : Path a b}
    {l : Path (Symmetrify.of.obj a) x} {r : Path y (Symmetrify.of.obj b)}
    (h : Symmetrify.of.mapPath p = (l.comp q).comp r) :
    (l.addWeight reverseArrowWeight = 0 ∧ q.addWeight reverseArrowWeight = 0) ∧
      r.addWeight reverseArrowWeight = 0 := by
  have hw := (Path.addWeight_reverseArrowWeight_eq_zero_iff
    (Symmetrify.of.mapPath p)).mpr ⟨p, rfl⟩
  rwa [h, Path.addWeight_comp, Path.addWeight_comp, Nat.add_eq_zero_iff,
    Nat.add_eq_zero_iff] at hw

/-- All factors of a directed path have reverse-arrow count zero. -/
theorem _root_.TauCeti.IsWordFactor.addWeight_reverseArrowWeight_eq_zero {x y : Symmetrify Q}
    {q : Path x y} {p : Path a b} (h : IsWordFactor q (Symmetrify.of.mapPath p)) :
    q.addWeight reverseArrowWeight = 0 := by
  obtain ⟨l, r, he⟩ := h
  exact (factor_weights he).1.2

/-- An occurrence of a directed path in another directed path in the double
is already an occurrence in the original quiver. -/
theorem isWordFactor_mapPath_iff (q : Path i j) (p : Path a b) :
    IsWordFactor (Symmetrify.of.mapPath q) (Symmetrify.of.mapPath p) ↔ IsWordFactor q p := by
  constructor
  · rintro ⟨l, r, h⟩
    obtain ⟨⟨hl, _⟩, hr⟩ := factor_weights h
    obtain ⟨l', rfl⟩ := l.addWeight_reverseArrowWeight_eq_zero_iff.mp hl
    obtain ⟨r', rfl⟩ := r.addWeight_reverseArrowWeight_eq_zero_iff.mp hr
    change Path a i at l'
    change Path j b at r'
    refine ⟨l', r', Symmetrify.of_mapPath_injective ?_⟩
    rwa [Prefunctor.mapPath_comp, Prefunctor.mapPath_comp]
  · rintro ⟨l, r, rfl⟩
    exact ⟨Symmetrify.of.mapPath l, Symmetrify.of.mapPath r, by simp only [Prefunctor.mapPath_comp]⟩

private theorem weight_reverse_mapPath (p : Path a b) :
    (Symmetrify.of.mapPath p).reverse.addWeight reverseArrowWeight = p.length := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Prefunctor.mapPath_cons, Path.reverse, Path.addWeight_comp, Path.addWeight_toPath,
      reverseArrowWeight_reverse_of_map, ih, Nat.add_comm, Path.length_cons]

variable {k : Type w} [Semiring k] [Finite Q]

/-- Without two-sidedness, test each nontrivial directed factor individually. -/
theorem isString_mapPath_iff_forall_factor (I : Ideal (pathAlgebra k Q)) (p : Path a b) :
    IsString I (Symmetrify.of.mapPath p) ↔
      ∀ {i j : Q} (q : Path i j), q.length ≠ 0 → IsWordFactor q p →
        (ofPath ⟨i, j, q⟩ : pathAlgebra k Q) ∉ I := by
  constructor
  · intro h i j q hn hq
    exact h.direct q hn ((isWordFactor_mapPath_iff q p).mpr hq)
  intro h
  constructor
  · intro x y e he
    have hw := he.addWeight_reverseArrowWeight_eq_zero
    cases e <;> simp [Path.addWeight_cons] at hw
  · intro x y q hn hq
    exact h q hn ((isWordFactor_mapPath_iff q p).mp hq)
  · intro x y q hq he
    have hw := he.addWeight_reverseArrowWeight_eq_zero
    exact (hq ((weight_reverse_mapPath q).symm.trans hw)).elim

/-- Single-letter strings are precisely the arrows surviving the relations. -/
theorem isString_toPos_iff (I : Ideal (pathAlgebra k Q)) (u : a ⟶ b) :
    IsString I u.toPos.toPath ↔ (ofArrow u : pathAlgebra k Q) ∉ I := by
  change IsString I (Symmetrify.of.mapPath u.toPath) ↔ _
  rw [isString_mapPath_iff_forall_factor, ofArrow_eq_ofPath]
  constructor
  · exact fun h => h u.toPath (by simp) (.prefix _ .nil)
  intro h i j q hn hq
  have hl := hq.length_le
  have he := hq.eq_totalPath_of_length_eq (by simp at hl ⊢; omega)
  rw [he]
  exact h

/-- Every nonempty directed word is a string exactly when the corresponding path survives.
Two-sidedness propagates vanishing of a factor to the whole path. -/
theorem isString_mapPath_iff (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided]
    (p : Path a b) (hp : p.length ≠ 0) :
    IsString I (Symmetrify.of.mapPath p) ↔ (ofPath ⟨a, b, p⟩ : pathAlgebra k Q) ∉ I := by
  constructor
  · exact fun h => h.direct p hp ⟨.nil, .nil, by rw [Path.nil_comp, Path.comp_nil]⟩
  rw [isString_mapPath_iff_forall_factor]
  intro h x y q _ hq hmem
  obtain ⟨l, r, rfl⟩ := hq
  apply h
  rw [← ofPath_mul_ofPath_of_comp, ← ofPath_mul_ofPath_of_comp]
  exact I.mul_mem_left _ (I.mul_mem_right _ hmem)

end TauCeti.PathAlgebra
