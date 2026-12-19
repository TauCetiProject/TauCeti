/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Branch.Continuation

/-!
# Path bases for arrow ideals

In a path algebra quotient, the surviving paths starting with an arrow span its left
ideal. With unique successors, multiply a putative dependence on the left by the suffix
completing its shortest term to a longest path. All longer terms vanish. This works
branch by branch even for nonmonomial relations, without a global bound on path lengths.

The index of a basis vector records the tail after the initial arrow. Its length is
one less than the length of the full path, so a longest tail of length `n` gives
dimension `n + 1`.

See Wald and Waschbüsch, *Tame biserial algebras* (1985), §1, for the special biserial
setting.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v w

namespace ArrowTail

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

section Ring

/-- The full path, including the initial arrow, in the path algebra. -/
noncomputable abbrev fullPath [Semiring k] {I : Ideal (pathAlgebra k Q)}
    {i j : Q} {a : i ⟶ j} (p : ArrowTail I a) : pathAlgebra k Q :=
  ofPath ⟨j, p.val.1, p.val.2⟩ * ofArrow a

variable [Ring k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] {i j : Q} {a : i ⟶ j}

/-- The nonzero class of a surviving path as an element of its arrow ideal. -/
noncomputable def vector (p : ArrowTail I a) :
    Ideal.span {Ideal.Quotient.mk I (ofArrow a)} :=
  ⟨Ideal.Quotient.mk I p.fullPath, Ideal.mem_span_singleton'.mpr ⟨_, (map_mul _ _ _).symm⟩⟩

@[simp]
theorem vector_val (p : ArrowTail I a) : p.vector.val = Ideal.Quotient.mk I p.fullPath := by rfl

/-- Multiplication by a path class on the left multiplies the tail before reduction
modulo `I`, with zero product for incompatible endpoints. -/
theorem mk_ofPath_mul_vector_val (x : Quiver.TotalPath Q) (q : ArrowTail I a) :
    Ideal.Quotient.mk I (ofPath x) * q.vector.val =
      Ideal.Quotient.mk I (ofPath x * ofPath ⟨j, q.val.1, q.val.2⟩ * ofArrow a) := by
  rw [vector_val, ← map_mul, fullPath, ← mul_assoc]

/-- Survival means the branch vector is nonzero. -/
theorem vector_ne_zero (p : ArrowTail I a) : p.vector ≠ 0 :=
  fun h ↦ p.property (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val h))

/-- The underlying class of a surviving path is nonzero in the quotient. -/
theorem vector_val_ne_zero (p : ArrowTail I a) : p.vector.val ≠ 0 :=
  fun h ↦ p.vector_ne_zero (Subtype.ext h)

end Ring

section Span

variable [CommRing k] {i j : Q} (a : i ⟶ j)

/-- Surviving paths starting with a fixed arrow span its branch even without uniqueness. -/
theorem span_range_vector_eq_top (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided] :
    Submodule.span k (Set.range (vector (I := I) (a := a))) = ⊤ := by
  apply top_unique
  rintro ⟨x, hx⟩ -
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  let B := Ideal.span {Ideal.Quotient.mk I (ofArrow a)}
  let f : pathAlgebra k Q →ₗ[k] (B.restrictScalars k) :=
    ((LinearMap.mulRight k (Ideal.Quotient.mk I (ofArrow a))).comp
      (Ideal.Quotient.mkₐ k I).toLinearMap).codRestrict (B.restrictScalars k)
        (fun y ↦ Ideal.mem_span_singleton'.mpr ⟨Ideal.Quotient.mk I y, rfl⟩)
  have hf (y : pathAlgebra k Q) :
      (f y).val = Ideal.Quotient.mk I y * Ideal.Quotient.mk I (ofArrow a) := by
    simp [f]
  rw [show (⟨_, hx⟩ : B) = f r from Subtype.ext (hf r).symm]
  clear hx
  induction r using induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single p c =>
    rw [single_eq_smul_ofPath, map_smul]
    apply Submodule.smul_mem
    obtain ⟨s, t, p⟩ := p
    by_cases h : (ofPath ⟨s, t, p⟩ : pathAlgebra k Q) * ofArrow a ∈ I
    · have he : f (ofPath ⟨s, t, p⟩) = 0 := by
        apply Subtype.ext
        rw [hf, ← map_mul]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr h
      rw [he]
      exact Submodule.zero_mem _
    have hjs : j = s := by
      by_contra hne
      apply h
      rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable hne]
      exact I.zero_mem
    subst s
    refine Submodule.subset_span ⟨⟨⟨t, p⟩, h⟩, ?_⟩
    apply Subtype.ext
    rw [vector_val, fullPath, hf, map_mul]

end Span

section Length

variable [Semiring k] {I : Ideal (pathAlgebra k Q)} {i j : Q} {a : i ⟶ j}

/-- A longest surviving path on the branch of `a`, measured after the initial arrow. -/
abbrev IsLongest (p : ArrowTail I a) : Prop :=
  ∀ q : ArrowTail I a, q.val.2.length ≤ p.val.2.length

/-- A surviving arrow has a longest continuation when sufficiently long paths vanish. -/
theorem exists_isLongest (ha : (ofArrow a : pathAlgebra k Q) ∉ I)
    (hb : ∃ N, ∀ x : Quiver.TotalPath Q, N ≤ x.2.2.length → ofPath x ∈ I) :
    ∃ p : ArrowTail I a, p.IsLongest := by
  classical
  obtain ⟨N, hN⟩ := hb
  have bound (p : ArrowTail I a) : p.val.2.length ≤ N := by
    by_contra! h
    obtain ⟨⟨t, p⟩, hp⟩ := p
    apply hp
    rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
    apply hN
    rw [Path.length_comp]
    exact h.le.trans (Nat.le_add_left _ _)
  let P (n : ℕ) := ∃ p : ArrowTail I a, p.val.2.length = n
  have h0 : P 0 := by
    refine ⟨⟨⟨j, .nil⟩, ?_⟩, Path.length_nil⟩
    rwa [← vertexIdempotent_eq_ofPath, vertexIdempotent_mul_ofArrow_self]
  obtain ⟨p, hp⟩ := Nat.findGreatest_spec (Nat.zero_le N) h0
  refine ⟨p, fun q ↦ ?_⟩
  rw [hp]
  exact le_of_not_gt fun h ↦ Nat.findGreatest_is_greatest h (bound q) ⟨q, rfl⟩

end Length

/-- Left multiplication by a path that would exceed the branch length gives zero. -/
theorem IsLongest.smul_vector_eq_zero [Ring k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
    {i j : Q} {a : i ⟶ j} {p : ArrowTail I a}
    (hp : p.IsLongest) (x : Quiver.TotalPath Q)
    (q : ArrowTail I a) (h : p.val.2.length < q.val.2.length + x.2.2.length) :
    Ideal.Quotient.mk I (ofPath x) • q.vector = 0 := by
  apply Subtype.ext
  rw [Submodule.coe_smul, smul_eq_mul, Submodule.coe_zero]
  rw [mk_ofPath_mul_vector_val, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨s, t, x⟩ := x
  by_cases he : q.val.1 = s
  · subst s
    rw [ofPath_mul_ofPath_of_comp]
    by_contra hn
    have hl := hp ⟨⟨t, q.val.2.comp x⟩, hn⟩
    exact h.not_ge ((Path.length_comp _ _).symm.le.trans hl)
  · rw [ofPath_mul_ofPath_of_not_composable he, zero_mul]
    exact I.zero_mem

section Basis

variable [Field k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
  (hs : HasUniqueSuccessor I)
  {i j : Q} {a : i ⟶ j} {p : ArrowTail I a}

include hs in
/-- With unique successors, every nonzero formal `k`-linear combination of branch vectors
has a left multiple equal to the longest surviving path vector `p.vector`. -/
theorem IsLongest.exists_smul_linearCombination (hp : p.IsLongest)
    {l : ArrowTail I a →₀ k} (hn : l ≠ 0) :
    ∃ r : pathAlgebra k Q ⧸ I, r • Finsupp.linearCombination k vector l = p.vector := by
  classical
  -- Complete the shortest term to the longest path to isolate its coefficient.
  obtain ⟨q, hq, hmin⟩ := l.support.exists_min_image (fun q ↦ q.val.2.length)
    (Finsupp.support_nonempty_iff.mpr hn)
  obtain ⟨r, hr⟩ := exists_suffix hs (p := q) (q := p) (hp q)
  let x : Quiver.TotalPath Q := ⟨q.val.1, p.val.1, r⟩
  have he : Ideal.Quotient.mk I (ofPath x) • q.vector = p.vector := by
    apply Subtype.ext
    rw [Submodule.coe_smul, smul_eq_mul]
    rw [mk_ofPath_mul_vector_val, vector_val, fullPath]
    unfold x
    rw [ofPath_mul_ofPath_of_comp, hr]
  refine ⟨(l q)⁻¹ • Ideal.Quotient.mk I (ofPath x), ?_⟩
  rw [smul_assoc, Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum,
    Finset.sum_eq_single_of_mem q hq]
  · rw [smul_comm (Ideal.Quotient.mk I _), he, inv_smul_smul₀ (Finsupp.mem_support_iff.mp hq)]
  · intro t ht htq
    have hlt : q.val.2.length < t.val.2.length :=
      lt_of_le_of_ne (hmin t ht) (fun h ↦ htq (length_injective hs h.symm))
    have hl : p.val.2.length < t.val.2.length + x.2.2.length := by
      rw [hr, Path.length_comp]
      exact Nat.add_lt_add_right hlt _
    rw [smul_comm (Ideal.Quotient.mk I _), hp.smul_vector_eq_zero x t hl, smul_zero]

include hs in
/-- With unique successors and a longest surviving path on the branch of `a`, the surviving
path classes starting with `a` are linearly independent over `k`, even for nonmonomial `I`. -/
theorem IsLongest.linearIndependent_vector (hp : p.IsLongest) :
    LinearIndependent k (vector (I := I) (a := a)) := by
  refine linearIndependent_iff.mpr fun l hl ↦ ?_
  by_contra hn
  obtain ⟨r, hr⟩ := hp.exists_smul_linearCombination hs hn
  exact p.vector_ne_zero (hr.symm.trans (by rw [hl, smul_zero]))

/-- Path basis of the left ideal generated by an arrow class. -/
noncomputable def IsLongest.basis (hp : p.IsLongest) :
    Module.Basis (ArrowTail I a) k (Ideal.span {Ideal.Quotient.mk I (ofArrow a)}) :=
  Module.Basis.mk (hp.linearIndependent_vector hs) (span_range_vector_eq_top a I).ge

@[simp]
theorem IsLongest.basis_apply (hp : p.IsLongest) (q : ArrowTail I a) :
    hp.basis hs q = q.vector := Module.Basis.mk_apply _ _ _

include hs in
/-- The dimension of a branch is the full length of its longest surviving path. -/
theorem IsLongest.finrank_span_eq (hp : p.IsLongest) :
    Module.finrank k (Ideal.span {Ideal.Quotient.mk I (ofArrow a)}) = p.val.2.length + 1 := by
  let f : ArrowTail I a → Fin (p.val.2.length + 1) :=
    fun q ↦ ⟨q.val.2.length, Nat.lt_succ_of_le (hp q)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun q r h ↦ length_injective hs (congrArg Fin.val h), fun n ↦ ?_⟩
    obtain ⟨q, hq⟩ := exists_length p (Nat.le_of_lt_succ n.isLt)
    exact ⟨q, Fin.ext hq⟩
  rw [Module.finrank_eq_nat_card_basis (hp.basis hs),
    Nat.card_congr (Equiv.ofBijective f hf), Nat.card_fin]

end Basis

end ArrowTail

end TauCeti.PathAlgebra
