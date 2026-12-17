/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Branch.Basis
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.ArrowIdeal
public import TauCeti.RingTheory.SimpleModule.Socle

/-!
# Branch socles and binomial relations

A longest surviving path generates a line stable under left multiplication. With
unique successors this line is the socle. Thus two branches meet nontrivially exactly
when their longest paths are proportional. Unique predecessors are only needed for
the further assertion that the entire intersection of distinct branches is this line.

This is the path calculation for the binomial relations in the special biserial
reduction of Assem, Bustamante and Le Meur, *Special biserial algebras with no
outer derivations*, §1. The coefficient is a unit of the original field.
-/

public section

namespace TauCeti.PathAlgebra.ArrowTail

open _root_.Quiver

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

section Stable

variable [CommRing k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
  {i j : Q} {a : i ⟶ j} {p : ArrowTail I a}

private theorem IsLongest.path_mul (hp : p.IsLongest) (x : Quiver.TotalPath Q) :
    ∃ c : k, Ideal.Quotient.mk I (ofPath x) * p.vector.val = c • p.vector.val := by
  obtain ⟨s, t, x⟩ := x
  cases x with
  | cons x b =>
    refine ⟨0, ?_⟩
    rw [zero_smul]
    exact congrArg Subtype.val (hp.mul_vector_eq_zero ⟨s, t, x.cons b⟩ p
      (Nat.lt_add_of_pos_right (by simp)))
  | nil =>
    rw [vector_val, ← map_mul, fullPath, ← mul_assoc, ← vertexIdempotent_eq_ofPath]
    by_cases h : s = p.val.1
    · subst s
      rw [vertexIdempotent_mul_ofPath]
      exact ⟨1, (one_smul _ _).symm⟩
    · refine ⟨0, ?_⟩
      rw [vertexIdempotent_mul_ofPath_of_ne _ h, zero_mul, map_zero, zero_smul]

/-- Every left multiple of a longest surviving path is a scalar multiple. -/
theorem IsLongest.exists_smul (hp : p.IsLongest) (r : pathAlgebra k Q ⧸ I) :
    ∃ c : k, r * p.vector.val = c • p.vector.val := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction r using induction_linear with
  | zero => exact ⟨0, by rw [map_zero, zero_mul, zero_smul]⟩
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [map_add, add_mul, hc, hd, add_smul]⟩
  | single x c =>
    obtain ⟨d, hd⟩ := hp.path_mul x
    refine ⟨c * d, ?_⟩
    have hm : Ideal.Quotient.mk I (c • ofPath x) = c • Ideal.Quotient.mk I (ofPath x) :=
      map_smul (Ideal.Quotient.mkₐ k I) c _
    rw [single_eq_smul_ofPath, hm,
      smul_mul_assoc, hd, mul_smul]

end Stable

section Socle

variable [Field k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
  {i j : Q} {a : i ⟶ j} {p : ArrowTail I a}

/-- The line of a longest path is simple, independently of any continuation bound. -/
theorem IsLongest.isAtom_span (hp : p.IsLongest) :
    IsAtom (Submodule.span (pathAlgebra k Q ⧸ I) {p.vector}) := by
  refine ⟨mt Submodule.span_singleton_eq_bot.mp p.vector_ne_zero, fun U hU ↦ ?_⟩
  by_contra hn
  obtain ⟨x, hx, hx0⟩ := U.ne_bot_iff.mp hn
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hU.le hx)
  obtain ⟨c, hc⟩ := hp.exists_smul r
  have he : r • p.vector = c • p.vector := Subtype.ext hc
  rw [he] at hx hx0
  have hne : c ≠ 0 := fun h ↦ hx0 (by rw [h, zero_smul])
  exact hU.not_ge ((Submodule.span_singleton_le_iff_mem _ _).mpr ((U.smul_mem_iff hne).mp hx))

variable (hs : ∀ {s t : Q} (b : s ⟶ t), Subsingleton {c : Σ l : Q, t ⟶ l |
    (ofArrow c.2 : pathAlgebra k Q) * ofArrow b ∉ I})

include hs

private theorem IsLongest.span_le (hp : p.IsLongest)
    {U : Submodule (pathAlgebra k Q ⧸ I) (Ideal.span {Ideal.Quotient.mk I (ofArrow a)})}
    (hu : U ≠ ⊥) : Submodule.span (pathAlgebra k Q ⧸ I) {p.vector} ≤ U := by
  obtain ⟨x, hx, hx0⟩ := U.ne_bot_iff.mp hu
  have htop := span_vector a I
  rw [← Finsupp.range_linearCombination] at htop
  obtain ⟨l, rfl⟩ := LinearMap.range_eq_top.mp htop x
  have hn : l ≠ 0 := fun h ↦ hx0 (by rw [h, map_zero])
  obtain ⟨r, hr⟩ := hp.exists_smul_linearCombination hs hn
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr (hr ▸ U.smul_mem r hx)

/-- The socle of the arrow ideal is the line of its longest surviving path. -/
theorem IsLongest.socle_eq (hp : p.IsLongest) :
    (socle (pathAlgebra k Q ⧸ I) (Ideal.span {Ideal.Quotient.mk I (ofArrow a)})).restrictScalars k =
      Submodule.span k {p.vector} := by
  have he : socle (pathAlgebra k Q ⧸ I) (Ideal.span {Ideal.Quotient.mk I (ofArrow a)}) =
      Submodule.span (pathAlgebra k Q ⧸ I) {p.vector} := by
    refine le_antisymm (socle_le fun U hU ↦ ?_)
      (le_socle (isSimpleModule_iff_isAtom.mpr hp.isAtom_span))
    have hu := isSimpleModule_iff_isAtom.mp hU
    exact ((hu.le_iff_eq hp.isAtom_span.ne_bot).mp (hp.span_le hs hu.ne_bot)).ge
  rw [he]
  refine le_antisymm (fun x hx ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (Submodule.mem_span_singleton_self _))
  rw [Submodule.restrictScalars_mem, Submodule.mem_span_singleton] at hx
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨c, hc⟩ := hp.exists_smul r
  exact Submodule.mem_span_singleton.mpr ⟨c, Subtype.ext hc.symm⟩

private theorem IsLongest.mem_of_mem_branch (hp : p.IsLongest)
    {U : Ideal (pathAlgebra k Q ⧸ I)} {x : pathAlgebra k Q ⧸ I}
    (hx : x ∈ Ideal.span {Ideal.Quotient.mk I (ofArrow a)}) (hu : x ∈ U) (hne : x ≠ 0) :
    p.vector.val ∈ U := by
  let B := Ideal.span {Ideal.Quotient.mk I (ofArrow a)}
  have hn : Submodule.comap B.subtype U ≠ ⊥ := by
    exact (Submodule.ne_bot_iff _).mpr ⟨⟨x, hx⟩, hu, fun h ↦ hne (congrArg Subtype.val h)⟩
  exact hp.span_le hs hn (Submodule.mem_span_singleton_self _)

variable {l : Q} {b : i ⟶ l} {q : ArrowTail I b}

/-- Two branches out of one vertex have nonzero intersection exactly when their
longest paths give a binomial relation, with coefficient in the ground field.
For distinct initial arrows the two paths are distinct. -/
theorem IsLongest.inf_ne_bot_iff (hp : p.IsLongest) (hq : q.IsLongest) :
    Ideal.span {Ideal.Quotient.mk I (ofArrow a)} ⊓
      Ideal.span {Ideal.Quotient.mk I (ofArrow b)} ≠ ⊥ ↔
      ∃ c : kˣ, p.fullPath - (c : k) • q.fullPath ∈ I := by
  have hm (c : k) : Ideal.Quotient.mk I (c • q.fullPath) = c • Ideal.Quotient.mk I q.fullPath :=
    map_smul (Ideal.Quotient.mkₐ k I) c _
  simp only [← Ideal.Quotient.eq, hm, ← vector_val]
  have hne : p.vector.val ≠ 0 := fun h ↦ p.vector_ne_zero (Subtype.ext h)
  constructor
  · intro hn
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hn
    have hq' := hq.mem_of_mem_branch hs hx.2 hx.1 hx0
    have hq0 : q.vector.val ≠ 0 := fun h ↦ q.vector_ne_zero (Subtype.ext h)
    have hqp : p.vector.val ∈ Ideal.span {q.vector.val} :=
      hp.mem_of_mem_branch hs hq' (Submodule.mem_span_singleton_self _) hq0
    obtain ⟨r, hr'⟩ := Ideal.mem_span_singleton'.mp hqp
    obtain ⟨c, hc⟩ := hq.exists_smul r
    rw [hr'] at hc
    exact ⟨Units.mk0 c (fun h ↦ hne (by rw [hc, h, zero_smul])), hc⟩
  · rintro ⟨c, hc⟩
    refine (Submodule.ne_bot_iff _).mpr ⟨p.vector.val, ⟨p.vector.property, ?_⟩, hne⟩
    rw [hc]
    exact Submodule.smul_of_tower_mem _ _ q.vector.property

end Socle

section Endpoints

variable [CommRing k] {I : Ideal (pathAlgebra k Q)}
  {i j l : Q} {a : i ⟶ j} {b : i ⟶ l} {p : ArrowTail I a} {q : ArrowTail I b}

/-- The two surviving terms of a binomial relation end at the same vertex. -/
theorem target_eq_of_sub_smul_mem {c : k} (h : p.fullPath - c • q.fullPath ∈ I) :
    p.val.1 = q.val.1 := by
  by_contra hn
  have he := I.mul_mem_left (vertexIdempotent k p.val.1) h
  rw [mul_sub, mul_smul_comm, fullPath, fullPath, ← mul_assoc, ← mul_assoc,
    vertexIdempotent_mul_ofPath, vertexIdempotent_mul_ofPath_of_ne _ hn,
    zero_mul, smul_zero, sub_zero] at he
  exact p.property he

end Endpoints

section Intersection

variable [Field k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
  {i j l : Q} {a : i ⟶ j} {b : i ⟶ l} {p : ArrowTail I a}

/-- Under both continuation conditions, a nonzero intersection of distinct branches
is exactly the line of the longest path in the first branch. -/
theorem IsLongest.inf_eq_span (hp : p.IsLongest) (h : HasUniqueContinuation I)
    (hab : (⟨i, j, a⟩ : Σ s t : Q, s ⟶ t) ≠ ⟨i, l, b⟩)
    (hn : Ideal.span {Ideal.Quotient.mk I (ofArrow a)} ⊓
      Ideal.span {Ideal.Quotient.mk I (ofArrow b)} ≠ ⊥) :
    (Ideal.span {Ideal.Quotient.mk I (ofArrow a)} ⊓
      Ideal.span {Ideal.Quotient.mk I (ofArrow b)}).restrictScalars k =
        Submodule.span k {p.vector.val} := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hn
  have hm := hp.mem_of_mem_branch h.successor hx.1 hx.2 hx0
  have ha := (h.inf_span_ofArrow_eq_bot_or_isAtom hab).resolve_left hn
  have hne : Ideal.span {p.vector.val} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp fun he ↦ p.vector_ne_zero (Subtype.ext he)
  have he := (ha.le_iff_eq hne).mp ((Submodule.span_singleton_le_iff_mem _ _).mpr
    ⟨p.vector.property, hm⟩)
  rw [← he]
  refine le_antisymm (fun y hy ↦ ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (Submodule.mem_span_singleton_self _))
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
  obtain ⟨c, hc⟩ := hp.exists_smul r
  exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩

end Intersection

end TauCeti.PathAlgebra.ArrowTail
