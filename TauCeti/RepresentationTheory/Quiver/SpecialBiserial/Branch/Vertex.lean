/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.ArrowIdeal
public import TauCeti.RingTheory.SimpleModule.Socle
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
# Vertex projectives with two branches

Two distinct arrows out of a vertex give incomparable submodules of its left
projective whenever the relations are supported in length at least two.

For admissible relations over a field with unique continuation, assume that at
most two arrows leave the vertex. If their branches meet in a nonzero vector,
it spans the socle of the projective. Indeed, the socle lies in the radical,
and multiplication by any arrow separates the two branches of the radical.
The same argument in the opposite ring applies to the incoming branches at
a vertex. Neither calculation bounds the number of arrows at other vertices.

See Assem, Bustamante and Le Meur, *Special biserial algebras with no outer
derivations*, §1, for the case of branches joined by a binomial relation.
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

section Uniserial

variable [CommRing k] [Nontrivial k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

local notation "A" => pathAlgebra k Q ⧸ I
local notation "π" => Ideal.Quotient.mk I

/-- Two distinct outgoing arrows make the left vertex projective nonuniserial,
even when the two branches have zero intersection. -/
theorem not_submodule_le_total_span_vertexIdempotent (ha : I ≤ arrowIdeal k Q ^ 2)
    {i : Q} {a b : Σ j : Q, i ⟶ j} (hab : a ≠ b) :
    ¬ Std.Total (α := Submodule A (Ideal.span {π (vertexIdempotent k i)})) (· ≤ ·) := by
  intro ht
  have hle (d : Σ t : Q, i ⟶ t) :
      Ideal.span {π (ofArrow d.2)} ≤ Ideal.span {π (vertexIdempotent k i)} :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton'.mpr
      ⟨π (ofArrow d.2), by rw [← map_mul, ofArrow_mul_vertexIdempotent_self]⟩)
  apply hab
  rcases Submodule.le_total_of_le (hle a) (hle b) with h | h
  · exact (span_mk_ofArrow_le_iff ha a b).mp h
  · exact ((span_mk_ofArrow_le_iff ha b a).mp h).symm

end Uniserial

variable [Field k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

local notation "A" => pathAlgebra k Q ⧸ I
local notation "π" => Ideal.Quotient.mk I

namespace HasUniqueContinuation

variable (hu : HasUniqueContinuation I) (ha : IsAdmissibleIdeal I)

include hu ha

/-- A nonzero intersection of distinct outgoing branches spans the socle of the
left vertex projective, viewed inside the algebra. -/
theorem restrictScalars_map_socle_eq_span {i : Q}
    (hout : ENat.card (Σ j : Q, i ⟶ j) ≤ 2) {a b : Σ j : Q, i ⟶ j} (hab : a ≠ b)
    {z : A} (hz : z ∈ Ideal.span {π (ofArrow a.2)} ⊓ Ideal.span {π (ofArrow b.2)})
    (hne : z ≠ 0) :
    let P : Ideal A := Ideal.span {π (vertexIdempotent k i)}
    ((socle A P).map P.subtype).restrictScalars k = Submodule.span k {z} := by
  have he := IsIdempotentElem.map (vertexIdempotent_mul_self (k := k) i) π
  have : IsLocalRing he.Corner := (ha.isLocalRing_corner_mk_vertexIdempotent_iff i).mpr
    inferInstance
  have hd : (⟨i, a⟩ : Σ s t : Q, s ⟶ t) ≠ ⟨i, b⟩ := sigma_mk_injective.ne hab
  have hi := hu.inf_span_ofArrow_eq_bot_or_isAtom hd
  refine socle_of_two_branches he
    (ha.jacobson_smul_span_vertexIdempotent (IsSemisimpleRing.jacobson_eq_bot k) i)
    hout hab hz hne hi ?_
  intro x hx hk
  exact hu.mem_span_of_mem_sup_of_forall_ofArrow_mul_eq_zero hd hz hne hx
    (fun c ↦ hk _ ((ha.mk_mem_jacobson_iff _).mpr (ofArrow_mem_arrowIdeal c)))

/-- A nonzero intersection of distinct incoming branches spans the socle of the
right vertex projective, viewed inside the opposite algebra. -/
theorem restrictScalars_map_socle_eq_span_op {j : Q}
    (hin : ENat.card (Σ i : Q, i ⟶ j) ≤ 2) {a b : Σ i : Q, i ⟶ j} (hab : a ≠ b)
    {z : Aᵐᵒᵖ} (hz : z ∈ Ideal.span {op (π (ofArrow a.2))} ⊓ Ideal.span {op (π (ofArrow b.2))})
    (hne : z ≠ 0) :
    let P : Ideal Aᵐᵒᵖ := Ideal.span {op (π (vertexIdempotent k j))}
    ((socle Aᵐᵒᵖ P).map P.subtype).restrictScalars k = Submodule.span k {z} := by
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
    hin hab hz hne hi ?_
  intro x hx hk
  exact hu.mem_span_of_mem_sup_of_forall_ofArrow_mul_eq_zero_op hd hz hne hx
    (fun c ↦ hk _ (Ring.op_mem_jacobson_mulOpposite_iff.mpr
      ((ha.mk_mem_jacobson_iff _).mpr (ofArrow_mem_arrowIdeal c))))

end HasUniqueContinuation

end TauCeti.PathAlgebra
