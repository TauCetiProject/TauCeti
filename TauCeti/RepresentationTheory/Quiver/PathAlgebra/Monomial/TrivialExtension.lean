/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TrivSqZeroExt.Dual.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Basis
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.PathCoordinates
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Return arrows of a monomial algebra

For a monomial quotient with finitely many surviving paths, the vertex idempotents,
arrows and duals of maximal surviving paths generate its trivial extension. We follow
E. L. Green and S. Schroll, *Almost gentle algebras and their trivial extensions*,
[Lemma 4.1(1), (2), (4) and Proposition 4.2](https://arxiv.org/abs/1603.03587), retaining the vertex
idempotents explicitly for generation as a base algebra. For the application see S. Schroll,
*Brauer graph algebras*, [Theorem 3.7](https://arxiv.org/abs/1612.00061).

Paths compose in traversal order with `Path.comp`, and multiply in the opposite order.
Multiplication on the left of a dual path removes a prefix, and on the right a suffix.
-/

public section

open scoped TauCeti.DualBimodule
open TrivSqZeroExt Module
open _root_.Quiver

namespace TauCeti.PathAlgebra

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q]

variable [Finite Q]

/-- No strictly longer surviving path contains this one. This includes the trivial
path of an isolated surviving vertex. -/
def SurvivingPath.IsMaximal [Semiring k] {I : Ideal (pathAlgebra k Q)}
    (p : SurvivingPath I) : Prop :=
  ∀ m : SurvivingPath I, m.val ∈ Quiver.TotalPath.pathsContaining {p.val} →
    m.val.2.2.length ≤ p.val.2.2.length

/-- A surviving path is maximal precisely when both flanking paths in every
surviving extension have length zero. -/
theorem SurvivingPath.isMaximal_iff [Semiring k] {I : Ideal (pathAlgebra k Q)}
    (p : SurvivingPath I) :
    p.IsMaximal ↔ ∀ (m : SurvivingPath I) (l : _root_.Quiver.Path m.val.1 p.val.1)
      (r : _root_.Quiver.Path p.val.2.1 m.val.2.1),
      m.val.2.2 = (l.comp p.val.2.2).comp r → l.length = 0 ∧ r.length = 0 := by
  simp only [SurvivingPath.IsMaximal, Quiver.TotalPath.mem_pathsContaining_iff,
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
  classical
  let S := {m : SurvivingPath I | m.val ∈ Quiver.TotalPath.pathsContaining {p.val}}
  have hp : p ∈ S := Quiver.TotalPath.mem_pathsContaining_iff.mpr
    ⟨p.val, rfl, .nil, .nil, by simp⟩
  let := Fintype.ofFinite S
  obtain ⟨⟨m, hm⟩, _, hmax⟩ := Finset.univ.exists_max_image
    (fun q : S => q.val.val.2.2.length) ⟨⟨p, hp⟩, Finset.mem_univ _⟩
  have longest (n : SurvivingPath I) (hn : n ∈ S) : n.val.2.2.length ≤ m.val.2.2.length :=
    hmax ⟨n, hn⟩ (Finset.mem_univ _)
  refine ⟨m, ?_, hm⟩
  obtain ⟨_, rfl, l, r, h⟩ := Quiver.TotalPath.mem_pathsContaining_iff.mp hm
  intro n hn
  obtain ⟨_, rfl, u, v, he⟩ := Quiver.TotalPath.mem_pathsContaining_iff.mp hn
  exact longest n (Quiver.TotalPath.mem_pathsContaining_iff.mpr
    ⟨p.val, rfl, u.comp l, r.comp v, by rw [he, h]; simp [Path.comp_assoc]⟩)

section Product

variable [Ring k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- A dual path tests whether the product of two path classes is the given path.
A noncomposable pair and a product killed by the ideal both give zero. -/
theorem IsMonomialIdeal.coord_mul_mk_ofPath (h : IsMonomialIdeal I) (m : SurvivingPath I)
    (x y : Quiver.TotalPath Q) [Decidable (x.mul? y = some m.val)] :
    h.quotientBasis.coord m (Ideal.Quotient.mk I (ofPath x) * Ideal.Quotient.mk I (ofPath y)) =
      if x.mul? y = some m.val then 1 else 0 := by
  classical
  rw [← map_mul, Basis.coord_apply, h.quotientBasis_repr_ideal_mk, ofPath_mul_ofPath]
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

end Product

variable [CommRing k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

local notation "A" => pathAlgebra k Q ⧸ I

/-- The left action on a dual path tests for a prescribed prefix. -/
theorem IsMonomialIdeal.inl_mul_inr_coord_apply (h : IsMonomialIdeal I) (m : SurvivingPath I)
    (l x : Quiver.TotalPath Q) [Decidable (x.mul? l = some m.val)] :
    (inl (Ideal.Quotient.mk I (ofPath l)) * inr (h.quotientBasis.coord m) :
      TrivSqZeroExt A (Dual k A)).snd (Ideal.Quotient.mk I (ofPath x)) =
      if x.mul? l = some m.val then 1 else 0 := by
  rw [inl_mul_inr, snd_inr, TauCeti.DualBimodule.smul_linearMap_apply,
    h.coord_mul_mk_ofPath]

/-- The right action on a dual path tests for a prescribed suffix. -/
theorem IsMonomialIdeal.inr_coord_mul_inl_apply (h : IsMonomialIdeal I) (m : SurvivingPath I)
    (r x : Quiver.TotalPath Q) [Decidable (r.mul? x = some m.val)] :
    (inr (h.quotientBasis.coord m) * inl (Ideal.Quotient.mk I (ofPath r)) :
      TrivSqZeroExt A (Dual k A)).snd (Ideal.Quotient.mk I (ofPath x)) =
      if r.mul? x = some m.val then 1 else 0 := by
  rw [inr_mul_inl, snd_inr, TauCeti.DualBimodule.op_smul_linearMap_apply,
    MulOpposite.unop_op, h.coord_mul_mk_ofPath]

/-- If `m` traverses `l`, then `p`, then `r`, multiplying its dual by the classes of
`l` on the left and `r` on the right gives the dual of `p`. -/
theorem IsMonomialIdeal.inl_mul_inr_coord_mul_inl (h : IsMonomialIdeal I)
    (p m : SurvivingPath I) (l : _root_.Quiver.Path m.val.1 p.val.1)
    (r : _root_.Quiver.Path p.val.2.1 m.val.2.1)
    (hm : m.val.2.2 = (l.comp p.val.2.2).comp r) :
    inl (Ideal.Quotient.mk I (ofPath ⟨_, _, l⟩)) * inr (h.quotientBasis.coord m) *
      inl (Ideal.Quotient.mk I (ofPath ⟨_, _, r⟩)) =
        (inr (h.quotientBasis.coord p) : TrivSqZeroExt A (Dual k A)) := by
  rw [inl_mul_inr, inr_mul_inl]
  congr 1
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [TauCeti.DualBimodule.op_smul_linearMap_apply, TauCeti.DualBimodule.smul_linearMap_apply,
    MulOpposite.unop_op, ← map_mul, ← map_mul, Basis.coord_apply, Basis.coord_apply,
    h.quotientBasis_repr_ideal_mk, h.quotientBasis_repr_ideal_mk]
  obtain ⟨⟨_, _, _⟩, _⟩ := m
  dsimp only at hm ⊢
  rw [hm]
  rw [mul_assoc, pathAlgebraBasis_repr_ofPath_mul_comp, pathAlgebraBasis_repr_mul_ofPath_comp]

/-- For a module-finite monomial quotient, the old vertices and arrows together with
one return arrow per maximal surviving path generate the trivial extension. -/
theorem IsMonomialIdeal.adjoin_returnArrows (h : IsMonomialIdeal I) [Module.Finite k A] :
    Algebra.adjoin k
      (((inlAlgHom k A (Dual k A)).comp (Ideal.Quotient.mkₐ k I)) ''
          (Set.range (vertexIdempotent k) ∪
            Set.range fun e : Σ a b : Q, a ⟶ b => ofArrow e.2.2) ∪
        (fun p => inr (h.quotientBasis.coord p)) '' {p | SurvivingPath.IsMaximal p}) =
      ⊤ := by
  classical
  let φ := (inlAlgHom k A (Dual k A)).comp (Ideal.Quotient.mkₐ k I)
  let X := Set.range (vertexIdempotent k (Q := Q)) ∪
    Set.range fun e : Σ a b : Q, a ⟶ b => (ofArrow e.2.2 : pathAlgebra k Q)
  let S := Algebra.adjoin k (φ '' X ∪
    (fun p => inr (h.quotientBasis.coord p)) '' {p | SurvivingPath.IsMaximal p})
  have hX : Algebra.adjoin k X ≤ S.comap φ :=
    Algebra.adjoin_le fun x hx => Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)
  have old (x : A) : inl x ∈ S := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine hX (show f ∈ Algebra.adjoin k X from ?_)
    unfold X
    rw [adjoin_vertexIdempotents_union_arrows]
    exact Set.mem_univ f
  have : Finite (SurvivingPath I) := by
    cases subsingleton_or_nontrivial k with
    | inl hk =>
      have := Module.subsingleton k (pathAlgebra k Q)
      have : IsEmpty (SurvivingPath I) :=
        ⟨fun p => p.property (by rw [Subsingleton.elim (ofPath p.val) 0]; exact I.zero_mem)⟩
      infer_instance
    | inr hk => exact Module.Finite.finite_basis h.quotientBasis
  have coord (p : SurvivingPath I) : inr (h.quotientBasis.coord p) ∈ S := by
    obtain ⟨m, hm, hp⟩ := p.exists_isMaximal
    obtain ⟨_, rfl, l, r, he⟩ := Quiver.TotalPath.mem_pathsContaining_iff.mp hp
    rw [← h.inl_mul_inr_coord_mul_inl p m l r he]
    exact S.mul_mem (S.mul_mem (old _) (Algebra.subset_adjoin (Or.inr ⟨m, hm, rfl⟩))) (old _)
  apply top_unique
  intro x _
  rw [← inl_fst_add_inr_snd_eq x]
  refine S.add_mem (old _) ?_
  let := Fintype.ofFinite (SurvivingPath I)
  rw [← h.quotientBasis.sum_dual_apply_smul_coord x.snd, inr_sum]
  refine S.sum_mem fun p _ => ?_
  rw [inr_smul]
  exact S.smul_mem (coord p) _

end TauCeti.PathAlgebra
