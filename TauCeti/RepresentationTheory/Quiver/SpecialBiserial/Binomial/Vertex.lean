/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.Basic
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Branch.Vertex
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Arrow

/-!
# Vertex socles at a binomial relation

Suppose two paths from `i` to `j` starting along distinct arrows survive and become
proportional in an admissible presentation with unique continuation over a field.
If at most two arrows leave `i` and at most two enter `j`, their common line is the
socle of the left projective at `i` and of the right projective at `j`. These socles
are viewed in the regular modules by the inclusions of the principal ideals.

Multiplication by any arrow separates the two initial branches, so the two paths
also end along distinct arrows. The calculation of the socle from a nonzero
intersection of two branches therefore applies at each endpoint.

See Assem, Bustamante and Le Meur, *Special biserial algebras with no outer
derivations*, §1, for the correspondence with projective-injective modules.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver MulOpposite

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

namespace IsBinomialPair

variable [CommRing k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

local notation "A" => pathAlgebra k Q ⧸ I
local notation "π" => Ideal.Quotient.mk I

/-- If all relations lie in the square of the arrow ideal, the projective at the
source of a binomial pair is nonuniserial. The two outgoing arrow ideals are
incomparable already modulo the square of the arrow ideal. -/
theorem not_submodule_le_total {r : Quiver.TotalPath Q} {y : pathAlgebra k Q}
    (hp : IsBinomialPair I (ofPath r) y) (ha : I ≤ arrowIdeal k Q ^ 2) :
    ¬ Std.Total (α := Submodule A (Ideal.span {π (vertexIdempotent k r.1)})) (· ≤ ·) := by
  have := hp.nontrivial
  obtain ⟨i, j, l, a, b, p, _, hab, hr, _⟩ := isBinomialPair_iff.mp hp
  rw [ArrowTail.eq_of_ofPath_eq_fullPath hr]
  exact not_submodule_le_total_span_vertexIdempotent ha (a := ⟨j, a⟩) (b := ⟨l, b⟩)
    (fun e ↦ hab (congrArg (Sigma.mk i) e))

-- The path cannot be a single arrow, since then its branch would be contained
-- in the other one. Removing the last arrow thus preserves the first.
private theorem exists_last {i j l : Q} {a : i ⟶ j} {b : i ⟶ l}
    (ha : I ≤ arrowIdeal k Q ^ 2)
    (hab : (⟨j, a⟩ : Σ r : Q, i ⟶ r) ≠ ⟨l, b⟩)
    (p : ArrowTail I a) (hp : π p.fullPath ∈ Ideal.span {π (ofArrow b)}) :
    ∃ d : Σ r : Q, r ⟶ p.val.1, ∃ u ∈ Ideal.span {π (ofArrow a)},
      π p.fullPath = π (ofArrow d.2) * u := by
  have : Nontrivial A := nontrivial_of_ne _ _ p.vector_val_ne_zero
  have := Module.nontrivial k A
  obtain ⟨⟨t, p⟩, h⟩ := p
  cases p with
  | nil =>
    simp only [ArrowTail.fullPath, ← vertexIdempotent_eq_ofPath,
      vertexIdempotent_mul_ofArrow_self] at hp
    exact (hab ((span_mk_ofArrow_le_iff ha ⟨_, a⟩ ⟨_, b⟩).mp
      ((Ideal.span_singleton_le_iff_mem _).mpr hp))).elim
  | @cons s _ p d =>
    refine ⟨⟨s, d⟩, π (ofPath ⟨j, s, p⟩) * π (ofArrow a),
      Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩, ?_⟩
    simp only [ArrowTail.fullPath, ← ofArrow_mul_ofPath, map_mul, mul_assoc]

-- If the two last arrows coincided, their common product would vanish
-- by separation of the two initial branches.
private theorem exists_incoming {i j l : Q} {a : i ⟶ j} {b : i ⟶ l}
    (ha : I ≤ arrowIdeal k Q ^ 2)
    (hab : (⟨i, j, a⟩ : Σ s t : Q, s ⟶ t) ≠ ⟨i, l, b⟩)
    {p : ArrowTail I a} {q : ArrowTail I b} {c : kˣ}
    (hc : p.fullPath - (c : k) • q.fullPath ∈ I)
    (hsep : ∀ {x y : A}, x ∈ Ideal.span {π (ofArrow a)} → y ∈ Ideal.span {π (ofArrow b)} →
      ∀ {s : Q} (d : s ⟶ p.val.1), π (ofArrow d) * x = π (ofArrow d) * y →
        π (ofArrow d) * x = 0) :
    ∃ d f : Σ r : Q, r ⟶ p.val.1, d ≠ f ∧
      op (π p.fullPath) ∈ Ideal.span {op (π (ofArrow d.2))} ⊓
        Ideal.span {op (π (ofArrow f.2))} := by
  have he := Ideal.Quotient.eq.mpr hc
  rw [Ideal.Quotient.mk_smul] at he
  have hne : (⟨j, a⟩ : Σ r : Q, i ⟶ r) ≠ ⟨l, b⟩ :=
    fun e ↦ hab (congrArg (Sigma.mk i) e)
  have hpq := ArrowTail.mk_fullPath_mem_inf_of_sub_smul_mem hc
  obtain ⟨d, u, hu, hd⟩ := exists_last ha hne p hpq.2
  have hq := exists_last ha hne.symm q (by
    rw [← one_smul k (π q.fullPath), ← Units.inv_mul c, mul_smul, ← he]
    exact Submodule.smul_of_tower_mem _ _ hpq.1)
  rw [← ArrowTail.target_eq_of_sub_smul_mem hc] at hq
  obtain ⟨f, v, hv, hf⟩ := hq
  rw [hf, ← mul_smul_comm] at he
  refine ⟨d, f, ?_, Ideal.mem_span_singleton'.mpr ⟨op u, by rw [← op_mul, hd]⟩,
    Ideal.mem_span_singleton'.mpr ⟨op ((c : k) • v), by rw [← op_mul, he]⟩⟩
  rintro rfl
  have hz := hsep hu (Submodule.smul_of_tower_mem _ (c : k) hv) d.2 (hd.symm.trans he)
  exact p.vector_val_ne_zero (p.vector_val.trans (hd.trans hz))

end IsBinomialPair

variable [Field k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

local notation "A" => pathAlgebra k Q ⧸ I
local notation "π" => Ideal.Quotient.mk I

namespace IsBinomialPair

variable {r : Quiver.TotalPath Q} {y : pathAlgebra k Q}

/-- In an admissible presentation over a field with unique continuation, suppose
at most two arrows leave the source of a binomial pair and at most two enter its
target. Either path spans the socle of the left projective at the source and of
the right projective at the target, viewed in the respective regular modules. -/
theorem restrictScalars_map_socle_eq_span_and_op (hp : IsBinomialPair I (ofPath r) y)
    (ha : IsAdmissibleIdeal I) (hu : HasUniqueContinuation I)
    (hout : ENat.card (Σ j : Q, r.1 ⟶ j) ≤ 2)
    (hin : ENat.card (Σ i : Q, i ⟶ r.2.1) ≤ 2) :
    let P : Ideal A := Ideal.span {π (vertexIdempotent k r.1)}
    let N : Ideal Aᵐᵒᵖ := Ideal.span {op (π (vertexIdempotent k r.2.1))}
    ((socle A P).map P.subtype).restrictScalars k = Submodule.span k {π (ofPath r)} ∧
    ((socle Aᵐᵒᵖ N).map N.subtype).restrictScalars k = Submodule.span k {op (π (ofPath r))} := by
  obtain ⟨i, j, l, a, b, p, q, hab, hr, rfl, c, hc⟩ := isBinomialPair_iff.mp hp
  have er := ArrowTail.eq_of_ofPath_eq_fullPath hr
  subst r
  dsimp only
  rw [hr] at hc ⊢
  have hne : π p.fullPath ≠ 0 := by
    simpa only [ArrowTail.vector_val] using p.vector_val_ne_zero
  constructor
  · have hd : (⟨j, a⟩ : Σ t : Q, i ⟶ t) ≠ ⟨l, b⟩ := fun e ↦ hab (congrArg (Sigma.mk i) e)
    exact hu.restrictScalars_map_socle_eq_span ha hout hd
      (ArrowTail.mk_fullPath_mem_inf_of_sub_smul_mem hc) hne
  · obtain ⟨d, f, hd, hz⟩ := exists_incoming ha.le_arrowIdeal_sq hab hc
      (fun {_ _} hx hy {_} d ↦ hu.ofArrow_mul_eq_zero_of_eq hab hx hy d)
    exact hu.restrictScalars_map_socle_eq_span_op ha hin hd hz ((op_ne_zero_iff _).mpr hne)

end IsBinomialPair

end TauCeti.PathAlgebra
