/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.Basic
import TauCeti.Algebra.Module.Projective.Jacobson
import TauCeti.Algebra.Module.Projective.Local
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Arrow
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Radical.Vertex
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Vertex
import TauCeti.RingTheory.Idempotents.Corner.Local
import TauCeti.RingTheory.Idempotents.Corner.Opposite
import TauCeti.RingTheory.Idempotents.Projective
import TauCeti.RingTheory.Uniserial.Submodule
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Vertex socles at a binomial relation

Suppose two paths from `i` to `j` starting along distinct arrows survive and become
proportional in a special biserial presentation over a field. Their common line is the
socle of the left projective at `i` and of the right projective at `j`. These socles
are viewed in the regular modules by the inclusions of the principal ideals.

The two branches of each radical meet in this line. Multiplying by any arrow
separates the branches, so their sum has no further socle vectors. The same
separation forces the paths to end along distinct arrows.

See Assem, Bustamante and Le Meur, *Special biserial algebras with no outer
derivations*, §1, for the correspondence with projective-injective modules.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver MulOpposite

universe u v w

-- The same argument applies to the outgoing branches in the algebra and to the
-- incoming branches in the opposite algebra.
private theorem socle_of_two_branches {k R ι : Type*} [CommSemiring k]
    [Ring R] [Algebra k R]
    {e : R} (he : IsIdempotentElem e) [IsLocalRing he.Corner]
    {B : ι → Ideal R} (hrad : Ring.jacobson R • Ideal.span {e} = ⨆ i, B i)
    (hc : ENat.card ι ≤ 2) {a b : ι} (hab : a ≠ b) {z : R}
    (hz : z ∈ B a ⊓ B b) (hne : z ≠ 0) (hi : B a ⊓ B b = ⊥ ∨ IsAtom (B a ⊓ B b))
    (hline : ∀ x ∈ B a ⊔ B b, (∀ r ∈ Ring.jacobson R, r * x = 0) →
      x ∈ Submodule.span k {z}) :
    let P : Ideal R := Ideal.span {e}
    ((socle R P).map P.subtype).restrictScalars k = Submodule.span k {z} := by
  let P : Ideal R := Ideal.span {e}
  have hle : B a ⊓ B b ≤ Ring.jacobson R • P :=
    hrad.symm ▸ (inf_le_left.trans (le_iSup B a))
  have hzp := hle hz
  have hne' : B a ⊓ B b ≠ ⊥ := (Submodule.ne_bot_iff _).mpr ⟨z, hz, hne⟩
  have hsub : B a ⊓ B b ≤ P := hle.trans Submodule.smul_le_right
  have : Module.Projective R P := he.projective_span_singleton
  have hj : (Module.jacobson R P).map P.subtype = Ring.jacobson R • P := by
    rw [jacobson_eq_jacobson_smul_top_of_projective, Submodule.map_smul'',
      Submodule.map_subtype_top]
  have : IsLocalRing (Module.End R P) := he.isLocalRing_end_of_isLocalRing_corner
  have hproper : socle R P ≠ ⊤ := by
    intro ht
    have := socle_eq_top_iff.mp ht
    rw [IsSemisimpleModule.jacobson_eq_bot, Submodule.map_bot] at hj
    exact hne (Ideal.mem_bot.mp (hj.symm ▸ hzp))
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have hr : x.val ∈ Ring.jacobson R • P := by
      rw [← hj]
      exact ⟨x, Module.Projective.le_jacobson_of_isLocalRing_end hproper hx, rfl⟩
    have : Finite ι := ENat.card_lt_top.mp (hc.trans_lt (ENat.natCast_lt_top 2))
    rw [ENat.card_eq_coe_natCard] at hc
    rw [hrad] at hr
    refine hline x.val (iSup_le (f := B) (fun i ↦ ?_) hr) ?_
    · rcases Finite.eq_or_eq_of_card_le_two (ENat.natCast_le_natCast.mp hc) hab i with rfl | rfl
      · exact le_sup_left
      · exact le_sup_right
    · intro r hr
      have h := Module.mem_annihilator.mp
        (IsSemisimpleModule.jacobson_le_annihilator R (socle R P) hr) ⟨x, hx⟩
      exact congrArg (fun y : socle R P ↦ y.val.val) h
  · have hs := (Submodule.comapSubtypeEquivOfLe hsub).isSimpleModule_iff.mpr
      (isSimpleModule_iff_isAtom.mpr (hi.resolve_left hne'))
    exact ⟨⟨z, hsub hz⟩, le_socle hs hz, rfl⟩

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

namespace IsBinomialPair

variable [CommRing k] {I : Ideal (pathAlgebra k Q)}

private theorem eq_of_ofPath_eq_fullPath {i j : Q} {a : i ⟶ j} {p : ArrowTail I a}
    {r : Quiver.TotalPath Q} (hr : ofPath r = p.fullPath) :
    r = ⟨i, p.val.1, a.toPath.comp p.val.2⟩ := by
  have : Nontrivial (pathAlgebra k Q) := nontrivial_of_ne p.fullPath 0
    (fun h ↦ p.property ((congrArg (· ∈ I) h).mpr I.zero_mem))
  have := Module.nontrivial k (pathAlgebra k Q)
  apply (pathAlgebraBasis k Q).injective
  simp only [coe_pathAlgebraBasis, hr, ArrowTail.fullPath, ofArrow_eq_ofPath,
    ofPath_mul_ofPath_of_comp]

variable [I.IsTwoSided]

local notation "A" => pathAlgebra k Q ⧸ I
local notation "π" => Ideal.Quotient.mk I

/-- The projective at the common source is not uniserial. The two outgoing
arrow ideals are incomparable already modulo the square of the arrow ideal. -/
theorem not_submodule_le_total {r : Quiver.TotalPath Q} {y : pathAlgebra k Q}
    (hp : IsBinomialPair I (ofPath r) y) (ha : I ≤ arrowIdeal k Q ^ 2) :
    ¬ Std.Total (α := Submodule A (Ideal.span {π (vertexIdempotent k r.1)})) (· ≤ ·) := by
  have := hp.nontrivial
  obtain ⟨i, j, l, a, b, p, _, hab, hr, _⟩ := isBinomialPair_iff.mp hp
  rw [eq_of_ofPath_eq_fullPath hr]
  intro ht
  have hle (d : Σ t : Q, i ⟶ t) :
      Ideal.span {π (ofArrow d.2)} ≤ Ideal.span {π (vertexIdempotent k i)} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr
      ⟨π (ofArrow d.2), by rw [← map_mul, ofArrow_mul_vertexIdempotent_self]⟩)
  apply hab
  apply congrArg (Sigma.mk i)
  rcases Submodule.le_total_of_le (hle ⟨j, a⟩) (hle ⟨l, b⟩) with h | h
  · exact (span_mk_ofArrow_le_iff ha ⟨j, a⟩ ⟨l, b⟩).mp h
  · exact ((span_mk_ofArrow_le_iff ha ⟨l, b⟩ ⟨j, a⟩).mp h).symm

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
  obtain ⟨d, u, hu, hd⟩ := exists_last ha hne p (by
    rw [he, ← q.vector_val]
    exact Submodule.smul_of_tower_mem _ _ q.vector.property)
  have hq := exists_last ha hne.symm q (by
    rw [← one_smul k (π q.fullPath), ← Units.inv_mul c, mul_smul, ← he, ← p.vector_val]
    exact Submodule.smul_of_tower_mem _ _ p.vector.property)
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

namespace IsSpecialBiserialPresentation

variable (h : IsSpecialBiserialPresentation I)

include h

/-- A nonzero intersection of distinct outgoing branches spans the socle of the
left vertex projective, viewed inside the algebra. -/
theorem restrictScalars_map_socle_eq_span {i : Q} {a b : Σ j : Q, i ⟶ j} (hab : a ≠ b)
    {z : A} (hz : z ∈ Ideal.span {π (ofArrow a.2)} ⊓ Ideal.span {π (ofArrow b.2)})
    (hne : z ≠ 0) :
    let P : Ideal A := Ideal.span {π (vertexIdempotent k i)}
    ((socle A P).map P.subtype).restrictScalars k = Submodule.span k {z} := by
  have ha := h.isAdmissibleIdeal
  have hu := h.hasUniqueContinuation
  have he := IsIdempotentElem.map (vertexIdempotent_mul_self (k := k) i) π
  have : IsLocalRing he.Corner := (ha.isLocalRing_corner_mk_vertexIdempotent_iff i).mpr
    inferInstance
  have hd : (⟨i, a⟩ : Σ s t : Q, s ⟶ t) ≠ ⟨i, b⟩ := sigma_mk_injective.ne hab
  have hi := hu.inf_span_ofArrow_eq_bot_or_isAtom hd
  refine socle_of_two_branches he
    (ha.jacobson_smul_span_vertexIdempotent (IsSemisimpleRing.jacobson_eq_bot k) i)
    (h.hasTwoBranches.outgoing i) hab hz hne hi ?_
  intro x hx hk
  exact hu.mem_span_of_mem_sup_of_forall_ofArrow_mul_eq_zero hd hz hne hx
    (fun c ↦ hk _ ((ha.mk_mem_jacobson_iff _).mpr (ofArrow_mem_arrowIdeal c)))

/-- A nonzero intersection of distinct incoming branches spans the socle of the
right vertex projective, viewed inside the opposite algebra. -/
theorem restrictScalars_map_socle_eq_span_op {j : Q} {a b : Σ i : Q, i ⟶ j} (hab : a ≠ b)
    {z : Aᵐᵒᵖ} (hz : z ∈ Ideal.span {op (π (ofArrow a.2))} ⊓ Ideal.span {op (π (ofArrow b.2))})
    (hne : z ≠ 0) :
    let P : Ideal Aᵐᵒᵖ := Ideal.span {op (π (vertexIdempotent k j))}
    ((socle Aᵐᵒᵖ P).map P.subtype).restrictScalars k = Submodule.span k {z} := by
  have ha := h.isAdmissibleIdeal
  have hu := h.hasUniqueContinuation
  have he := IsIdempotentElem.map (vertexIdempotent_mul_self (k := k) j) π
  have : IsLocalRing he.Corner := (ha.isLocalRing_corner_mk_vertexIdempotent_iff j).mpr
    inferInstance
  have := he.isLocalRing_corner_op
  have hd : (⟨a.1, j, a.2⟩ : Σ s t : Q, s ⟶ t) ≠ ⟨b.1, j, b.2⟩ := by
    rintro h'
    cases a
    cases b
    cases h'
    exact hab rfl
  have hi := hu.inf_span_ofArrow_eq_bot_or_isAtom_op hd
  refine socle_of_two_branches he.op
    (ha.jacobson_smul_span_vertexIdempotent_op (IsSemisimpleRing.jacobson_eq_bot k) j)
    (h.hasTwoBranches.incoming j) hab hz hne hi ?_
  intro x hx hk
  exact hu.mem_span_of_mem_sup_of_forall_ofArrow_mul_eq_zero_op hd hz hne hx
    (fun c ↦ hk _ (Ring.op_mem_jacobson_mulOpposite_iff.mpr
      ((ha.mk_mem_jacobson_iff _).mpr (ofArrow_mem_arrowIdeal c))))

end IsSpecialBiserialPresentation

namespace IsBinomialPair

variable {r : Quiver.TotalPath Q} {y : pathAlgebra k Q}

/-- A path in a binomial pair spans the left socle at its source and the right
socle at its target. The two inclusions place both lines in the regular modules. -/
theorem vertex_socles (hp : IsBinomialPair I (ofPath r) y)
    (h : IsSpecialBiserialPresentation I) :
    let P : Ideal A := Ideal.span {π (vertexIdempotent k r.1)}
    let N : Ideal Aᵐᵒᵖ := Ideal.span {op (π (vertexIdempotent k r.2.1))}
    ((socle A P).map P.subtype).restrictScalars k = Submodule.span k {π (ofPath r)} ∧
    ((socle Aᵐᵒᵖ N).map N.subtype).restrictScalars k = Submodule.span k {op (π (ofPath r))} := by
  obtain ⟨i, j, l, a, b, p, q, hab, hr, rfl, c, hc⟩ := isBinomialPair_iff.mp hp
  have er := eq_of_ofPath_eq_fullPath hr
  subst r
  dsimp only
  rw [hr] at hc ⊢
  have hne : π p.fullPath ≠ 0 := Ideal.Quotient.eq_zero_iff_mem.not.mpr p.property
  constructor
  · have hd : (⟨j, a⟩ : Σ t : Q, i ⟶ t) ≠ ⟨l, b⟩ := fun e ↦ hab (congrArg (Sigma.mk i) e)
    refine h.restrictScalars_map_socle_eq_span hd ⟨?_, ?_⟩ hne
    · rw [← p.vector_val]
      exact p.vector.property
    · rw [Ideal.Quotient.eq.mpr hc, Ideal.Quotient.mk_smul, ← q.vector_val]
      exact Submodule.smul_of_tower_mem _ _ q.vector.property
  · obtain ⟨d, f, hd, hz⟩ := exists_incoming h.isAdmissibleIdeal.le_arrowIdeal_sq
      hab hc (fun {_ _} hx hy {_} d ↦ h.hasUniqueContinuation.ofArrow_mul_eq_zero_of_eq hab hx hy d)
    exact h.restrictScalars_map_socle_eq_span_op hd hz ((op_ne_zero_iff _).mpr hne)

end IsBinomialPair

end TauCeti.PathAlgebra
