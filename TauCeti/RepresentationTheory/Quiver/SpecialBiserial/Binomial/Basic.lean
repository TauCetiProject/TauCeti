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
the terminal vertices to coincide. If long paths vanish and surviving predecessors are
unique, the two paths also have distinct last arrows: otherwise one would be a suffix of the
other, and nilpotence of cycles would force the shorter path into `I`. The source of a binomial
pair is called a binomial vertex. See Wald and Waschbüsch (1985), §1.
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

/-- A relation between surviving paths on distinct branches gives a binomial pair. -/
theorem ArrowTail.isBinomialPair {i j l : Q} {a : i ⟶ j} {b : i ⟶ l} {p : ArrowTail I a}
    {q : ArrowTail I b} (hab : (⟨i, j, a⟩ : Σ s t : Q, s ⟶ t) ≠ ⟨i, l, b⟩) {c : kˣ}
    (hc : p.fullPath - (c : k) • q.fullPath ∈ I) : IsBinomialPair I p.fullPath q.fullPath :=
  isBinomialPair_iff.mpr ⟨i, j, l, a, b, p, q, hab, rfl, rfl, c, hc⟩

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

section LastArrow

variable [I.IsTwoSided]

/-- When long paths vanish, neither path of a binomial pair extends the other by a cycle at the
common source. -/
private theorem IsBinomialPair.ne_comp (hI : ∃ N, arrowIdeal k Q ^ N ≤ I)
    (h : IsBinomialPair I x y) {i t : Q} {p q : _root_.Quiver.Path i t}
    (hx : x = ofPath ⟨i, t, p⟩) (hy : y = ofPath ⟨i, t, q⟩) (r : _root_.Quiver.Path i i) :
    q ≠ r.comp p := by
  intro hqr
  have hr : 0 < r.length := Nat.pos_of_ne_zero fun h0 ↦ h.ne (by
    rw [hx, hy, hqr, r.eq_nil_of_length_zero h0, Path.nil_comp])
  have hxy : y = x * ofPath ⟨i, i, r⟩ := by rw [hx, hy, hqr, ofPath_mul_ofPath_of_comp]
  obtain ⟨c, hc⟩ := h.exists_unit
  obtain ⟨N, hN⟩ := hI
  have hnil : IsNilpotent (Ideal.Quotient.mk I (ofPath ⟨i, i, r⟩)) := ⟨N, by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact hN (Ideal.pow_mem_pow (ofPath_mem_arrowIdeal hr) N)⟩
  -- The relation makes `x` a zero divisor for a unit of the quotient.
  have hunit := (hnil.smul (c : k)).isUnit_one_sub
  refine h.left_notMem (Ideal.Quotient.eq_zero_iff_mem.mp (hunit.mul_left_eq_zero.mp ?_))
  rw [mul_sub, mul_one, mul_smul_comm, ← map_mul, ← hxy, ← Ideal.Quotient.mk_smul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hc

/-- The two paths of a binomial pair have distinct last arrows when surviving predecessors are
unique and long paths vanish. -/
theorem IsBinomialPair.last_arrow_ne (hI : ∃ N, arrowIdeal k Q ^ N ≤ I)
    (hp : HasUniquePredecessor I) (h : IsBinomialPair I x y) {i u₁ u₂ t₁ t₂ : Q}
    {p : _root_.Quiver.Path i u₁} {q : _root_.Quiver.Path i u₂} {d₁ : u₁ ⟶ t₁} {d₂ : u₂ ⟶ t₂}
    (hx : x = ofPath ⟨i, t₁, p.cons d₁⟩) (hy : y = ofPath ⟨i, t₂, q.cons d₂⟩) :
    (⟨u₁, t₁, d₁⟩ : Σ s t : Q, s ⟶ t) ≠ ⟨u₂, t₂, d₂⟩ := by
  intro he
  cases he
  rcases HasUniquePredecessor.exists_eq_comp_or_exists_eq_comp hp p q d₁
    (hx ▸ h.left_notMem) (hy ▸ h.right_notMem) with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact h.ne_comp hI hx hy r (by rw [hr, Path.comp_cons])
  · exact h.symm.ne_comp hI hy hx r (by rw [hr, Path.comp_cons])

end LastArrow

end TauCeti.PathAlgebra

namespace Ideal

open TauCeti TauCeti.PathAlgebra

universe u v w

variable {k : Type w} [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]

/-- A vertex `i` is a binomial vertex for `I` when two distinct arrows leaving `i` admit
surviving paths that become proportional modulo `I`. -/
def IsBinomialVertex (I : Ideal (pathAlgebra k Q)) (i : Q) : Prop :=
  ∃ (j l : Q) (a : i ⟶ j) (b : i ⟶ l) (p : ArrowTail I a) (q : ArrowTail I b),
    (⟨i, j, a⟩ : Σ s t : Q, s ⟶ t) ≠ ⟨i, l, b⟩ ∧
      ∃ c : kˣ, p.fullPath - (c : k) • q.fullPath ∈ I

theorem isBinomialVertex_iff {I : Ideal (pathAlgebra k Q)} {i : Q} :
    I.IsBinomialVertex i ↔
      ∃ (j l : Q) (a : i ⟶ j) (b : i ⟶ l) (p : ArrowTail I a) (q : ArrowTail I b),
        (⟨i, j, a⟩ : Σ s t : Q, s ⟶ t) ≠ ⟨i, l, b⟩ ∧
          ∃ c : kˣ, p.fullPath - (c : k) • q.fullPath ∈ I := Iff.rfl

end Ideal
