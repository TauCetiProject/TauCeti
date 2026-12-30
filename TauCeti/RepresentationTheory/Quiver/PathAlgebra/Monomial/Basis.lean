/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Fintype.Lattice
import Mathlib.RingTheory.Finiteness.Cardinality
import TauCeti.Combinatorics.Quiver.Path.Factor
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Coordinates
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Basic

/-!
# The basis of a monomial path algebra quotient

The classes of paths outside a monomial ideal form a basis of the quotient. The quotient
coordinates of a representative are its original path coordinates restricted to these paths.
-/

public section

open _root_.Quiver

namespace TauCeti.PathAlgebra

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- A path that survives in the quotient by the ideal `I`. -/
abbrev SurvivingPath [Semiring k] (I : Ideal (pathAlgebra k Q)) :=
  {p : Quiver.TotalPath Q // (ofPath p : pathAlgebra k Q) ∉ I}

/-- No strictly longer surviving path contains this one. This includes the trivial
path of an isolated surviving vertex. -/
def SurvivingPath.IsMaximal [Semiring k] {I : Ideal (pathAlgebra k Q)}
    (p : SurvivingPath I) : Prop :=
  ∀ m : SurvivingPath I, m.val ∈ Quiver.TotalPath.pathsContaining {p.val} →
    m.val.2.2.length ≤ p.val.2.2.length

/-- Maximality means that containment cannot increase the length of a surviving path. -/
theorem SurvivingPath.isMaximal_def [Semiring k] {I : Ideal (pathAlgebra k Q)}
    (p : SurvivingPath I) :
    p.IsMaximal ↔ ∀ m : SurvivingPath I, m.val ∈ Quiver.TotalPath.pathsContaining {p.val} →
      m.val.2.2.length ≤ p.val.2.2.length :=
  Iff.rfl

/-- A surviving path is maximal precisely when both flanking paths in every
surviving extension have length zero. -/
theorem SurvivingPath.isMaximal_iff [Semiring k] {I : Ideal (pathAlgebra k Q)}
    (p : SurvivingPath I) :
    p.IsMaximal ↔ ∀ (m : SurvivingPath I) (l : _root_.Quiver.Path m.val.1 p.val.1)
      (r : _root_.Quiver.Path p.val.2.1 m.val.2.1),
      m.val.2.2 = (l.comp p.val.2.2).comp r → l.length = 0 ∧ r.length = 0 := by
  simp only [SurvivingPath.isMaximal_def, Quiver.TotalPath.mem_pathsContaining_iff,
    Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro h m l r he
    have hl := h m ⟨l, r, he⟩
    rw [he, Path.length_comp, Path.length_comp] at hl
    omega
  · rintro h m ⟨l, r, he⟩
    obtain ⟨hl, hr⟩ := h m l r he
    simp [he, Path.length_comp, hl, hr]

/-- Every surviving path occurs in a maximal one when the surviving set is finite. -/
theorem SurvivingPath.exists_isMaximal [Semiring k] {I : Ideal (pathAlgebra k Q)}
    [Finite (SurvivingPath I)] (p : SurvivingPath I) :
    ∃ m : SurvivingPath I, m.IsMaximal ∧
      m.val ∈ Quiver.TotalPath.pathsContaining {p.val} := by
  let S := {m : SurvivingPath I | m.val ∈ Quiver.TotalPath.pathsContaining {p.val}}
  have hp : p ∈ S := Path.isInfix_iff_mem_pathsContaining.mp (.refl p.val.2.2)
  have : Nonempty S := ⟨⟨p, hp⟩⟩
  obtain ⟨⟨m, hm⟩, hmax⟩ := Finite.exists_max (fun q : S => q.val.val.2.2.length)
  refine ⟨m, ?_, hm⟩
  intro n hn
  have hpm : Path.IsInfix p.val.2.2 m.val.2.2 := Path.isInfix_iff_mem_pathsContaining.mpr hm
  have hmn : Path.IsInfix m.val.2.2 n.val.2.2 := Path.isInfix_iff_mem_pathsContaining.mpr hn
  exact hmax ⟨n, Path.isInfix_iff_mem_pathsContaining.mp (hpm.trans hmn)⟩

variable [Ring k] {I : Ideal (pathAlgebra k Q)}

/-- The quotient by a monomial ideal has the surviving paths as a basis. -/
noncomputable def IsMonomialIdeal.quotientBasis (h : IsMonomialIdeal I) :
    Module.Basis (SurvivingPath I) k (pathAlgebra k Q ⧸ I) :=
  pathQuotientBasis (s := {p : Quiver.TotalPath Q | ofPath p ∉ I}) (by
    ext x
    rw [mem_ker_pathCoords_iff, Submodule.restrictScalars_mem, h.mem_iff]
    simp only [Set.mem_ofPred_eq, not_not])

/-- A module-finite monomial quotient has only finitely many surviving paths.
Over the zero ring no path survives. -/
theorem IsMonomialIdeal.finite_survivingPath (h : IsMonomialIdeal I)
    [Module.Finite k (pathAlgebra k Q ⧸ I)] : Finite (SurvivingPath I) := by
  cases subsingleton_or_nontrivial k with
  | inl hk =>
    have := Module.subsingleton k (pathAlgebra k Q)
    have : IsEmpty (SurvivingPath I) :=
      ⟨fun p => p.property (by rw [Subsingleton.elim (ofPath p.val) 0]; exact I.zero_mem)⟩
    infer_instance
  | inr hk => exact Module.Finite.finite_basis h.quotientBasis

/-- The surviving-path basis reads the original coordinate of a quotient representative. -/
@[simp]
theorem IsMonomialIdeal.quotientBasis_repr_mk (h : IsMonomialIdeal I)
    (x : pathAlgebra k Q) (p : SurvivingPath I) :
    h.quotientBasis.repr (Submodule.Quotient.mk x) p = (pathAlgebraBasis k Q).repr x p.val := by
  rw [IsMonomialIdeal.quotientBasis, pathQuotientBasis_repr_mk, pathCoords_apply,
    Finsupp.subtypeDomain_apply]

/-- For a two-sided ideal, `Ideal.Quotient.mk_eq_mk` makes the ring quotient map the
simp normal form of the representative. Its coordinates are the same path coefficients. -/
@[simp]
theorem IsMonomialIdeal.quotientBasis_repr_ideal_mk [I.IsTwoSided] (h : IsMonomialIdeal I)
    (x : pathAlgebra k Q) (p : SurvivingPath I) :
    h.quotientBasis.repr (Ideal.Quotient.mk I x) p = (pathAlgebraBasis k Q).repr x p.val := by
  rw [IsMonomialIdeal.quotientBasis, pathQuotientBasis_repr_ideal_mk, pathCoords_apply,
    Finsupp.subtypeDomain_apply]

/-- A dual path tests whether the product of two path classes is the given path.
A noncomposable pair and a product killed by the ideal both give zero. -/
theorem IsMonomialIdeal.coord_mul_mk_ofPath [I.IsTwoSided] (h : IsMonomialIdeal I)
    (m : SurvivingPath I)
    (x y : Quiver.TotalPath Q) [Decidable (x.mul? y = some m.val)] :
    h.quotientBasis.coord m (Ideal.Quotient.mk I (ofPath x) * Ideal.Quotient.mk I (ofPath y)) =
      if x.mul? y = some m.val then 1 else 0 := by
  classical
  rw [← map_mul, Module.Basis.coord_apply, h.quotientBasis_repr_ideal_mk, ofPath_mul_ofPath]
  split
  next he => rw [he, Option.elim_some, ofPath_eq_single, pathAlgebraBasis_repr_single,
      Finsupp.single_eq_same]
  next he =>
    cases heq : x.mul? y with
    | none => simp
    | some z =>
      rw [Option.elim_some, ofPath_eq_single, pathAlgebraBasis_repr_single,
        Finsupp.single_eq_of_ne]
      exact fun hz => he (heq.trans (congrArg some hz.symm))

/-- A surviving path represents its corresponding basis vector in the quotient. -/
@[simp]
theorem IsMonomialIdeal.quotientBasis_apply (h : IsMonomialIdeal I) (p : SurvivingPath I) :
    h.quotientBasis p = Submodule.Quotient.mk (ofPath p.val) := by
  rw [IsMonomialIdeal.quotientBasis, pathQuotientBasis_apply]

/-- The finite rank of the monomial quotient is the number of surviving paths. If there are
infinitely many surviving paths, both sides are zero. -/
theorem IsMonomialIdeal.finrank_quotient [StrongRankCondition k] (h : IsMonomialIdeal I) :
    Module.finrank k (pathAlgebra k Q ⧸ I) = Nat.card (SurvivingPath I) :=
  Module.finrank_eq_nat_card_basis h.quotientBasis

end TauCeti.PathAlgebra
