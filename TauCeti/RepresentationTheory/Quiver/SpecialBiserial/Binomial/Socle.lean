/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.Basic
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Basic

/-!
# The binomial socle ideal

For a special biserial presentation the paths in binomial pairs span a two-sided
ideal killed on both sides by the Jacobson radical. The two annihilation arguments
are asymmetric: the two initial arrows force the right products to vanish by
unique succession, while the left products use the branch intersection theorem.

See Assem, Bustamante and Le Meur, *Special biserial algebras with no outer
derivations*, §1.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v w

variable {k : Type w} [Field k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

/-- The span of the surviving paths occurring in binomial pairs. Symmetry of the
pair predicate means that both paths contribute to this span. -/
@[expose] noncomputable def binomialSocle (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] :
    Submodule k (pathAlgebra k Q ⧸ I) :=
  Submodule.span k {z | ∃ x y, IsBinomialPair I x y ∧ Ideal.Quotient.mk I x = z}

/-- Either branch of a binomial relation maps into the binomial socle. -/
theorem IsBinomialPair.mk_mem_binomialSocle {x y : pathAlgebra k Q}
    (h : IsBinomialPair I x y) : Ideal.Quotient.mk I x ∈ binomialSocle I :=
  Submodule.subset_span ⟨x, y, h, rfl⟩

private theorem mul_arrow_eq_zero_of_mem_branch {i j s t : Q} {a : i ⟶ j} {d : s ⟶ t}
    {z : pathAlgebra k Q ⧸ I} (hz : z ∈ Ideal.span {Ideal.Quotient.mk I (ofArrow a)})
    (ha : (ofArrow a : pathAlgebra k Q) * ofArrow d ∈ I) :
    z * Ideal.Quotient.mk I (ofArrow d) = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  rw [mul_assoc, ← map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr ha, mul_zero]

/-- Each arrow kills a path from a binomial pair on both sides. -/
theorem IsBinomialPair.arrow_mul_and_mul_arrow_eq_zero {x y : pathAlgebra k Q}
    (h : IsBinomialPair I x y) (hu : HasUniqueContinuation I) {s t : Q} (d : s ⟶ t) :
    Ideal.Quotient.mk I (ofArrow d) * Ideal.Quotient.mk I x = 0 ∧
      Ideal.Quotient.mk I x * Ideal.Quotient.mk I (ofArrow d) = 0 := by
  obtain ⟨i, j, l, a, b, p, q, hab, rfl, rfl, c, hc⟩ := h
  have hp : Ideal.Quotient.mk I p.fullPath ∈ Ideal.span {Ideal.Quotient.mk I (ofArrow a)} := by
    rw [← p.vector_val]
    exact p.vector.property
  have hq : Ideal.Quotient.mk I p.fullPath ∈ Ideal.span {Ideal.Quotient.mk I (ofArrow b)} := by
    rw [Ideal.Quotient.eq.mpr hc, Ideal.Quotient.mk_smul, ← q.vector_val]
    exact Submodule.smul_of_tower_mem _ _ q.vector.property
  refine ⟨hu.ofArrow_mul_eq_zero_of_mem_inf hab ⟨hp, hq⟩ d, ?_⟩
  by_cases ht : t = i
  · subst t
    by_cases ha : (ofArrow a : pathAlgebra k Q) * ofArrow d ∈ I
    · exact mul_arrow_eq_zero_of_mem_branch hp ha
    refine mul_arrow_eq_zero_of_mem_branch hq ?_
    by_contra hb
    exact hab (congrArg (Sigma.mk i) (congrArg Subtype.val
      ((hu.successor d).allEq ⟨⟨j, a⟩, ha⟩ ⟨⟨l, b⟩, hb⟩)))
  · apply mul_arrow_eq_zero_of_mem_branch hp
    rw [ofArrow_eq_ofPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable ht]
    exact I.zero_mem

namespace IsSpecialBiserialPresentation

variable (h : IsSpecialBiserialPresentation I)

include h

private theorem radical_mul_pair {x y : pathAlgebra k Q} (hp : IsBinomialPair I x y)
    {r : pathAlgebra k Q ⧸ I} (hr : r ∈ Ring.jacobson (pathAlgebra k Q ⧸ I)) :
    r * Ideal.Quotient.mk I x = 0 ∧ Ideal.Quotient.mk I x * r = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  have hm : r ∈ pathSpan k Q 1 := by
    rw [← restrictScalars_arrowIdeal_pow, Submodule.pow_one, Submodule.restrictScalars_mem]
    exact (h.isAdmissibleIdeal.mk_mem_jacobson_iff r).mp hr
  rw [pathSpan_eq_span_image_basis] at hm
  clear hr
  induction hm using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb => simp only [map_add, add_mul, mul_add, ha.1, ha.2, hb.1, hb.2,
      add_zero, and_self]
  | smul c a _ ha => simp only [Ideal.Quotient.mk_smul, smul_mul_assoc, mul_smul_comm,
      ha.1, ha.2, smul_zero, and_self]
  | mem u hu =>
    obtain ⟨⟨s, t, p⟩, hlen, rfl⟩ := hu
    simp only [coe_pathAlgebraBasis]
    constructor
    · obtain ⟨j, a, q, rfl, -⟩ :=
        p.length_ne_zero_iff_eq_comp.mp (Nat.one_le_iff_ne_zero.mp hlen)
      rw [← ofPath_mul_ofPath_of_comp q a.toPath, ← ofArrow_eq_ofPath, map_mul, mul_assoc,
        (hp.arrow_mul_and_mul_arrow_eq_zero h.hasUniqueContinuation a).1, mul_zero]
    · cases p with
      | nil => simp at hlen
      | cons q a =>
        rw [← ofArrow_mul_ofPath, map_mul, ← mul_assoc,
          (hp.arrow_mul_and_mul_arrow_eq_zero h.hasUniqueContinuation a).2, zero_mul]

/-- The binomial socle is annihilated on both sides by the radical. -/
theorem radical_mul_binomialSocle {z r : pathAlgebra k Q ⧸ I} (hz : z ∈ binomialSocle I)
    (hr : r ∈ Ring.jacobson (pathAlgebra k Q ⧸ I)) : r * z = 0 ∧ z * r = 0 := by
  unfold binomialSocle at hz
  induction hz using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨x, y, hp, rfl⟩ := hu
    exact h.radical_mul_pair hp hr
  | zero => simp
  | add _ _ _ _ ha hb => simp only [add_mul, mul_add, ha.1, ha.2, hb.1, hb.2, add_zero, and_self]
  | smul c a _ ha =>
    simp only [smul_mul_assoc, mul_smul_comm, ha.1, ha.2, smul_zero, and_self]

omit h in
private theorem vertex_mul_binomialSocle {z : pathAlgebra k Q ⧸ I} (hz : z ∈ binomialSocle I)
    (i : Q) :
    Ideal.Quotient.mk I (vertexIdempotent k i) * z ∈ binomialSocle I ∧
      z * Ideal.Quotient.mk I (vertexIdempotent k i) ∈ binomialSocle I := by
  unfold binomialSocle at hz
  induction hz using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ ha hb =>
    rw [add_mul, mul_add]
    exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
  | smul c a _ ha =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact ⟨Submodule.smul_mem _ c ha.1, Submodule.smul_mem _ c ha.2⟩
  | mem _ hu =>
    obtain ⟨x, y, hp, rfl⟩ := hu
    obtain ⟨⟨s, t, p⟩, rfl⟩ := hp.exists_path
    rw [← map_mul, ← map_mul]
    constructor
    · by_cases ht : i = t
      · subst i
        rw [vertexIdempotent_mul_ofPath]
        exact hp.mk_mem_binomialSocle
      · rw [vertexIdempotent_mul_ofPath_of_ne _ ht, map_zero]
        exact Submodule.zero_mem _
    · by_cases hs : i = s
      · subst i
        rw [ofPath_mul_vertexIdempotent]
        exact hp.mk_mem_binomialSocle
      · rw [ofPath_mul_vertexIdempotent_of_ne _ hs, map_zero]
        exact Submodule.zero_mem _

private theorem mul_binomialSocle {z : pathAlgebra k Q ⧸ I} (hz : z ∈ binomialSocle I)
    (r : pathAlgebra k Q ⧸ I) :
    r * z ∈ binomialSocle I ∧ z * r ∈ binomialSocle I := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction r using induction_linear with
  | zero => simp
  | add _ _ ha hb =>
    rw [map_add, add_mul, mul_add]
    exact ⟨Submodule.add_mem _ ha.1 hb.1, Submodule.add_mem _ ha.2 hb.2⟩
  | single x c =>
    rw [single_eq_smul_ofPath, Ideal.Quotient.mk_smul, smul_mul_assoc, mul_smul_comm]
    suffices Ideal.Quotient.mk I (ofPath x) * z ∈ binomialSocle I ∧
        z * Ideal.Quotient.mk I (ofPath x) ∈ binomialSocle I from
      ⟨Submodule.smul_mem _ c this.1, Submodule.smul_mem _ c this.2⟩
    obtain ⟨s, t, p⟩ := x
    cases p with
    | nil =>
      rw [← vertexIdempotent_eq_ofPath]
      exact vertex_mul_binomialSocle hz s
    | cons p a =>
      have hr := (h.isAdmissibleIdeal.mk_mem_jacobson_iff _).mpr
        (ofPath_mem_arrowIdeal (x := ⟨s, t, p.cons a⟩) (by simp))
      obtain ⟨hl, hr⟩ := h.radical_mul_binomialSocle hz hr
      rw [hl, hr]
      exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

/-- The two-sided ideal whose underlying vector space is the binomial socle. -/
noncomputable def binomialSocleIdeal (h : IsSpecialBiserialPresentation I) :
    Ideal (pathAlgebra k Q ⧸ I) where
  __ := (binomialSocle I).toAddSubmonoid
  smul_mem' r _ hz := (h.mul_binomialSocle hz r).1

instance binomialSocleIdeal_isTwoSided : h.binomialSocleIdeal.IsTwoSided :=
  ⟨fun r hz ↦ (h.mul_binomialSocle hz r).2⟩

/-- Forgetting multiplication recovers the original span of the path classes. -/
theorem restrictScalars_binomialSocleIdeal :
    h.binomialSocleIdeal.restrictScalars k = binomialSocle I := by
  ext
  rfl

theorem mem_binomialSocleIdeal {z : pathAlgebra k Q ⧸ I} :
    z ∈ h.binomialSocleIdeal ↔ z ∈ binomialSocle I := Iff.rfl

/-- The radical annihilates the binomial socle ideal on the left. -/
theorem jacobson_mul_binomialSocleIdeal :
    Ring.jacobson (pathAlgebra k Q ⧸ I) * h.binomialSocleIdeal = ⊥ :=
  eq_bot_iff.mpr (Ideal.mul_le.mpr fun _ hr _ hz ↦
    Ideal.mem_bot.mpr (h.radical_mul_binomialSocle hz hr).1)

/-- The radical annihilates the binomial socle ideal on the right. -/
theorem binomialSocleIdeal_mul_jacobson :
    h.binomialSocleIdeal * Ring.jacobson (pathAlgebra k Q ⧸ I) = ⊥ :=
  eq_bot_iff.mpr (Ideal.mul_le.mpr fun _ hz _ hr ↦
    Ideal.mem_bot.mpr (h.radical_mul_binomialSocle hz hr).2)

end IsSpecialBiserialPresentation

end TauCeti.PathAlgebra
