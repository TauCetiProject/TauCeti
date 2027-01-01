/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Branch.Basis
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.Expansion

/-!
# The two longest paths on a branch

Fix an arrow `a` with a longest surviving path `p` and assume that surviving successors are
unique. Left multiplication by an arrow shifts the path coordinates on the branch of `a` by one
step. Hence an element which every arrow multiplies into the line of `p` is a linear combination
of `p` and the path obtained from `p` by removing its last arrow.

This is the calculation on a single branch behind the socles of the vertex projectives of a
special biserial algebra. See Wald and Waschbüsch, *Tame biserial algebras* (1985), §1.
-/

public section

namespace TauCeti.PathAlgebra.ArrowTail

open _root_.Quiver

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q] {i j : Q} {a : i ⟶ j}

section Semiring

variable [Semiring k] {I : Ideal (pathAlgebra k Q)}

/-- An arrow whose product with a path on a branch survives starts at the end of the path. -/
private theorem target_eq_of_ofArrow_mul_notMem (q : ArrowTail I a) {s t : Q} {d : s ⟶ t}
    (h : ofArrow d * q.fullPath ∉ I) : q.val.1 = s := by
  by_contra hne
  refine h ?_
  rw [fullPath, ← mul_assoc, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_not_composable
    (x := ⟨s, t, d.toPath⟩) (y := ⟨j, q.val.1, q.val.2⟩) hne, zero_mul]
  exact I.zero_mem

/-- On a branch with unique successors, at most one arrow extends a path to a surviving path,
even if its source is not prescribed. -/
theorem eq_of_ofArrow_mul_fullPath_notMem [I.IsTwoSided] (hs : HasUniqueSuccessor I)
    (q : ArrowTail I a) {s₁ s₂ t₁ t₂ : Q} {d₁ : s₁ ⟶ t₁} {d₂ : s₂ ⟶ t₂}
    (h₁ : ofArrow d₁ * q.fullPath ∉ I) (h₂ : ofArrow d₂ * q.fullPath ∉ I) :
    (⟨s₁, t₁, d₁⟩ : Σ s t : Q, s ⟶ t) = ⟨s₂, t₂, d₂⟩ := by
  obtain rfl := q.target_eq_of_ofArrow_mul_notMem h₁
  obtain rfl := q.target_eq_of_ofArrow_mul_notMem h₂
  exact congrArg (Sigma.mk q.val.1) (next_eq hs q.val.2 d₁ d₂ h₁ h₂)

/-- If an arrow times a path on a branch survives, the product is the next path on the branch. -/
theorem exists_fullPath_eq_ofArrow_mul (q : ArrowTail I a) {s t : Q} {d : s ⟶ t}
    (h : ofArrow d * q.fullPath ∉ I) :
    ∃ r : ArrowTail I a, r.fullPath = ofArrow d * q.fullPath ∧
      r.val.2.length = q.val.2.length + 1 := by
  obtain rfl := q.target_eq_of_ofArrow_mul_notMem h
  have he : ofPath ⟨j, t, q.val.2.cons d⟩ * ofArrow a = ofArrow d * q.fullPath := by
    rw [fullPath, ← mul_assoc, ofArrow_mul_ofPath]
  exact ⟨⟨⟨t, q.val.2.cons d⟩, he ▸ h⟩, he, Path.length_cons _ _ _ _ _⟩

/-- On a branch with unique successors, a path which is one step longer than another is obtained
from it by multiplication by an arrow. -/
theorem exists_fullPath_eq_of_length_eq_succ [I.IsTwoSided] (hs : HasUniqueSuccessor I)
    {q r : ArrowTail I a} (h : r.val.2.length = q.val.2.length + 1) :
    ∃ d : q.val.1 ⟶ r.val.1, r.fullPath = ofArrow d * q.fullPath := by
  obtain ⟨s, hr⟩ := exists_suffix hs (p := q) (q := r) (by omega)
  have hlen : s.length = 1 := by
    have := congrArg Path.length hr
    rw [Path.length_comp] at this
    omega
  obtain ⟨_, d, s, rfl, hs0⟩ := s.length_ne_zero_iff_eq_comp.mp (by omega)
  cases s with
  | cons _ _ => simp [Path.length_comp] at hlen
  | nil =>
    exact ⟨d, by rw [fullPath, hr, Path.comp_nil, Path.comp_toPath_eq_cons, ← ofArrow_mul_ofPath,
      mul_assoc]⟩

end Semiring

variable [Field k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] {p : ArrowTail I a}

/-- Left multiplication by an arrow moves the coordinate at a path `q` to the coordinate at its
extension `r` by that arrow. -/
private theorem IsLongest.repr_ofArrow_smul (hp : p.IsLongest) (hs : HasUniqueSuccessor I)
    {s t : Q} {d : s ⟶ t} {q r : ArrowTail I a} (hr : r.fullPath = ofArrow d * q.fullPath)
    (hlen : r.val.2.length = q.val.2.length + 1)
    (x : Ideal.span {Ideal.Quotient.mk I (ofArrow a)}) :
    (hp.basis hs).repr (Ideal.Quotient.mk I (ofArrow d) • x) r = (hp.basis hs).repr x q := by
  classical
  let B := hp.basis hs
  suffices h : (B.coord r).comp (Algebra.lsmul k k _ (Ideal.Quotient.mk I (ofArrow d))) =
      B.coord q from LinearMap.congr_fun h x
  refine B.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, Algebra.lsmul_coe, B.coord_apply]
  have hval : (Ideal.Quotient.mk I (ofArrow d) • B c).val =
      Ideal.Quotient.mk I (ofArrow d * c.fullPath) := by
    simp only [B, IsLongest.basis_apply, Submodule.coe_smul, smul_eq_mul, vector_val, map_mul]
  by_cases hc : ofArrow d * c.fullPath ∈ I
  · have hcq : c ≠ q := by
      rintro rfl
      exact r.property (show r.fullPath ∈ I from hr ▸ hc)
    rw [show Ideal.Quotient.mk I (ofArrow d) • B c = 0 from
      Subtype.ext (hval.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hc)), map_zero, B.repr_self,
      Finsupp.single_eq_of_ne hcq.symm, zero_apply]
  · obtain ⟨c', hc', hlen'⟩ := c.exists_fullPath_eq_ofArrow_mul hc
    rw [show Ideal.Quotient.mk I (ofArrow d) • B c = B c' from Subtype.ext (by
      rw [hval, ← hc', IsLongest.basis_apply, vector_val]), B.repr_self, B.repr_self,
      Finsupp.single_apply, Finsupp.single_apply]
    have hiff : r = c' ↔ q = c := by
      rw [← (length_injective hs).eq_iff, ← (length_injective hs).eq_iff (a := q)]
      omega
    exact if_congr hiff rfl rfl

/-- Suppose every arrow multiplies an element `x` of the branch of `a` into the line of the
longest path `p`. Then `x` lies in this line, or `x` has a nonzero term at the path obtained
from `p` by removing its last arrow, and no further terms outside the line of `p`. -/
theorem IsLongest.mem_span_or_exists_penultimate (hp : p.IsLongest) (hs : HasUniqueSuccessor I)
    {x : pathAlgebra k Q ⧸ I} (hx : x ∈ Ideal.span {Ideal.Quotient.mk I (ofArrow a)})
    (hkill : ∀ {s t : Q} (d : s ⟶ t),
      Ideal.Quotient.mk I (ofArrow d) * x ∈ Submodule.span k {p.vector.val}) :
    x ∈ Submodule.span k {p.vector.val} ∨
      ∃ (q : ArrowTail I a) (d : q.val.1 ⟶ p.val.1) (α β : k), α ≠ 0 ∧
        p.fullPath = ofArrow d * q.fullPath ∧ x = α • q.vector.val + β • p.vector.val := by
  classical
  let B := hp.basis hs
  let u : Ideal.span {Ideal.Quotient.mk I (ofArrow a)} := ⟨x, hx⟩
  -- The coordinates at least two steps below the top vanish.
  have hsupp {q : ArrowTail I a} (hq : q ∈ (B.repr u).support) :
      q = p ∨ q.val.2.length + 1 = p.val.2.length := by
    rw [← (length_injective hs).eq_iff]
    have hle := hp q
    by_contra! hne
    obtain ⟨r, hr⟩ := p.exists_length (n := q.val.2.length + 1) (by omega)
    obtain ⟨d, hd⟩ := exists_fullPath_eq_of_length_eq_succ hs hr
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hkill d)
    have hdu : Ideal.Quotient.mk I (ofArrow d) • u = c • B p :=
      Subtype.ext (by simpa [B, u] using hc.symm)
    have hrp : r ≠ p := fun h ↦ hne.2 (by rw [← hr, h])
    refine Finsupp.mem_support_iff.mp hq ((hp.repr_ofArrow_smul hs hd hr u).symm.trans ?_)
    rw [hdu, map_smul, B.repr_self, smul_apply, Finsupp.single_eq_of_ne hrp, smul_zero]
  by_cases h : ∃ q : ArrowTail I a, q.val.2.length + 1 = p.val.2.length ∧ B.repr u q ≠ 0
  · obtain ⟨q, hq, hq0⟩ := h
    obtain ⟨d, hd⟩ := exists_fullPath_eq_of_length_eq_succ hs hq.symm
    have hsub : (B.repr u).support ⊆ {q, p} := fun r hr ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact (hsupp hr).symm.imp_left fun h ↦ length_injective hs (by dsimp only; omega)
    have hqp : q ≠ p := by
      rintro rfl
      omega
    have hu := B.sum_coord_smul_of_support_subset hsub
    rw [Finset.sum_pair hqp] at hu
    exact Or.inr ⟨q, d, B.repr u q, B.repr u p, hq0, hd, by
      simpa [B, u] using (congrArg Subtype.val hu).symm⟩
  · have hsub : (B.repr u).support ⊆ {p} := fun r hr ↦ Finset.mem_singleton.mpr
      ((hsupp hr).resolve_right fun hr' ↦ h ⟨r, hr', Finsupp.mem_support_iff.mp hr⟩)
    exact Or.inl (Submodule.mem_span_singleton.mpr ⟨B.repr u p, by
      simpa [B, u] using
        (congrArg Subtype.val (B.eq_smul_of_repr_support_subset_singleton hsub)).symm⟩)

end TauCeti.PathAlgebra.ArrowTail
