/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Branch.Socle
import TauCeti.RepresentationTheory.Quiver.FirstArrow

/-!
# Binomial relations between surviving paths

We keep both paths in the path algebra, before passing to the quotient. Their
initial arrows distinguish the two branches. Survival and proportionality force
the terminal vertices to coincide. See Wald and Waschbüsch (1985), §1.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v w

variable {k : Type w} [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  (I : Ideal (pathAlgebra k Q))

/-- Two surviving paths on different branches at the same vertex that become
proportional in the quotient. -/
def IsBinomialPair (x y : pathAlgebra k Q) : Prop :=
  ∃ (i j l : Q) (a : i ⟶ j) (b : i ⟶ l) (p : ArrowTail I a) (q : ArrowTail I b),
    (⟨i, j, a⟩ : Σ s t : Q, s ⟶ t) ≠ ⟨i, l, b⟩ ∧ x = p.fullPath ∧ y = q.fullPath ∧
      ∃ c : kˣ, x - (c : k) • y ∈ I

/-- Normalized relations between surviving paths on distinct initial-arrow branches. -/
def binomialRelations : Set (pathAlgebra k Q) :=
  {z | ∃ x y, IsBinomialPair I x y ∧ ∃ c : kˣ, z = x - (c : k) • y ∧ z ∈ I}

variable {I} {x y : pathAlgebra k Q}

/-- A binomial pair consists of two proportional surviving paths on distinct branches. -/
theorem isBinomialPair_iff : IsBinomialPair I x y ↔
  ∃ (i j l : Q) (a : i ⟶ j) (b : i ⟶ l) (p : ArrowTail I a) (q : ArrowTail I b),
    (⟨i, j, a⟩ : Σ s t : Q, s ⟶ t) ≠ ⟨i, l, b⟩ ∧ x = p.fullPath ∧ y = q.fullPath ∧
      ∃ c : kˣ, x - (c : k) • y ∈ I := Iff.rfl

@[simp]
theorem mem_binomialRelations_iff {z : pathAlgebra k Q} :
    z ∈ binomialRelations I ↔
      ∃ x y, IsBinomialPair I x y ∧ ∃ c : kˣ, z = x - (c : k) • y ∧ z ∈ I := Iff.rfl

theorem binomialRelations_subset (I : Ideal (pathAlgebra k Q)) : binomialRelations I ⊆ I := by
  intro z hz
  obtain ⟨_, _, _, _, _, hi⟩ := mem_binomialRelations_iff.mp hz
  exact hi

theorem IsBinomialPair.exists_unit (h : IsBinomialPair I x y) :
    ∃ c : kˣ, x - (c : k) • y ∈ I := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hc⟩ := isBinomialPair_iff.mp h
  exact hc

theorem IsBinomialPair.symm (h : IsBinomialPair I x y) : IsBinomialPair I y x := by
  obtain ⟨i, j, l, a, b, p, q, hab, rfl, rfl, c, hc⟩ := h
  refine ⟨i, l, j, b, a, q, p, hab.symm, rfl, rfl, c⁻¹, ?_⟩
  simpa only [smul_sub, smul_smul, Units.inv_mul, one_smul, neg_sub] using
    I.neg_mem (Submodule.smul_of_tower_mem I (↑c⁻¹ : k) hc)

/-- The first path survives modulo the relations. -/
theorem IsBinomialPair.left_notMem (h : IsBinomialPair I x y) : x ∉ I := by
  obtain ⟨_, _, _, _, _, p, _, _, rfl, _⟩ := isBinomialPair_iff.mp h
  exact p.property

/-- The second path survives modulo the relations. -/
theorem IsBinomialPair.right_notMem (h : IsBinomialPair I x y) : y ∉ I :=
  h.symm.left_notMem

/-- The two paths of a binomial pair have the same endpoints. -/
theorem IsBinomialPair.parallel (h : IsBinomialPair I x y) :
    ∃ (i t : Q) (p q : _root_.Quiver.Path i t),
      x = ofPath ⟨i, t, p⟩ ∧ y = ofPath ⟨i, t, q⟩ := by
  obtain ⟨i, j, l, a, b, p, q, _, rfl, rfl, c, hc⟩ := h
  have ht := ArrowTail.target_eq_of_sub_smul_mem hc
  obtain ⟨⟨t, p⟩, hp⟩ := p
  obtain ⟨⟨u, q⟩, hq⟩ := q
  change t = u at ht
  subst u
  refine ⟨i, t, a.toPath.comp p, b.toPath.comp q, ?_, ?_⟩ <;>
    simp only [ArrowTail.fullPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]

/-- The first member is a single path. -/
theorem IsBinomialPair.exists_path (h : IsBinomialPair I x y) :
    ∃ p : Quiver.TotalPath Q, x = ofPath p := by
  obtain ⟨i, t, p, _, hx, _⟩ := h.parallel
  exact ⟨⟨i, t, p⟩, hx⟩

/-- A surviving term rules out the zero coefficient ring. -/
theorem IsBinomialPair.nontrivial (h : IsBinomialPair I x y) : Nontrivial k := by
  refine nontrivial_of_ne 1 0 fun he ↦ h.left_notMem ?_
  have hx : x = 0 := by
    calc
      x = (1 : k) • x := (one_smul k x).symm
      _ = 0 := by rw [he, zero_smul]
  rw [hx]
  exact I.zero_mem

theorem IsBinomialPair.ne (h : IsBinomialPair I x y) : x ≠ y := by
  have := h.nontrivial
  obtain ⟨i, j, l, a, b, p, q, hab, rfl, rfl, _⟩ := h
  intro he
  simp only [ArrowTail.fullPath, ofArrow_eq_ofPath,
    ofPath_mul_ofPath_of_comp] at he
  simp only [← coe_pathAlgebraBasis] at he
  have he' := (Quiver.TotalPath.mk_toPath_comp_eq_mk_toPath_comp_iff.mp
    ((pathAlgebraBasis k Q).injective he)).2
  exact hab (congrArg (fun z : Σ t, i ⟶ t ↦ (⟨i, z⟩ : Σ s t : Q, s ⟶ t)) he')

end TauCeti.PathAlgebra
