/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.Socle
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Binomial.Vertex
public import TauCeti.RingTheory.Idempotents.Socle
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import TauCeti.Algebra.Module.Injective.Socle
import TauCeti.LinearAlgebra.FiniteDimensional.ScalarTower
import TauCeti.RepresentationTheory.Quiver.AdmissibleIdeal.Vertex
import TauCeti.RingTheory.Idempotents.Corner.Local
import TauCeti.RingTheory.Idempotents.Projective

/-!
# Projective-injectives from binomial relations

In a special biserial presentation over a field, each surviving binomial pair
determines a nonuniserial indecomposable projective-injective at its source.
Multiplication pairs this projective with the right projective at the target,
using their common socle generator.

The binomial socle ideal acts nontrivially on an indecomposable left module
exactly when the module is isomorphic to one of these projectives. Indeed, any
nonisomorphism from such a projective to an indecomposable module kills its
socle. No finiteness hypothesis on the indecomposable module is needed.

See Assem, Bustamante and Le Meur, *Special biserial algebras with no outer
derivations*, §1, pp. 2–3, for the binomial relations and their socle ideal.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v w

variable {k : Type w} [Field k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
  {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]

local notation "A" => pathAlgebra k Q ⧸ I
local notation "π" => Ideal.Quotient.mk I

/-- The projective at the source of a binomial pair is indecomposable,
injective and nonuniserial. -/
theorem IsBinomialPair.projective_injective {r : Quiver.TotalPath Q} {y : pathAlgebra k Q}
    (hp : IsBinomialPair I (ofPath r) y) (h : IsSpecialBiserialPresentation I) :
    let P : Ideal A := Ideal.span {π (vertexIdempotent k r.1)}
    Module.Projective A P ∧ Module.Injective A P ∧ IsIndecomposableModule A P ∧
      ¬ Std.Total (α := Submodule A P) (· ≤ ·) := by
  have ha := h.isAdmissibleIdeal
  have he := IsIdempotentElem.map (vertexIdempotent_mul_self (k := k) r.1) π
  have hf := IsIdempotentElem.map (vertexIdempotent_mul_self (k := k) r.2.1) π
  refine ⟨he.projective_span_singleton, ?_, ?_, hp.not_submodule_le_total ha.le_arrowIdeal_sq⟩
  · have : ∀ i j : Q, Finite (i ⟶ j) := h.hasTwoBranches.finite_hom
    have : FiniteDimensional k A := ha.finiteDimensional_quotient
    have : IsArtinianRing A := IsArtinianRing.of_finite k A
    obtain ⟨hP, hN⟩ := hp.vertex_socles ha h.hasUniqueContinuation
      (h.hasTwoBranches.outgoing _) (h.hasTwoBranches.incoming _)
    exact he.injective_span_singleton_of_socle_eq_span hf hP hN
  · have := (ha.isLocalRing_corner_mk_vertexIdempotent_iff r.1).mpr inferInstance
    have := he.isLocalRing_end_of_isLocalRing_corner
    exact isIndecomposableModule_of_isLocalRing_end

/-- **Binomial socle reduction.** The indecomposables on which the binomial socle
ideal acts nontrivially are exactly the vertex projectives at sources of binomial
pairs, up to isomorphism. -/
theorem IsSpecialBiserialPresentation.binomialSocleIdeal_not_le_annihilator_iff
    (h : IsSpecialBiserialPresentation I) {M : Type*} [AddCommMonoid M] [Module A M]
    (hM : IsIndecomposableModule A M) :
    ¬ h.hasUniqueContinuation.binomialSocleIdeal ≤ Module.annihilator A M ↔
      ∃ (r : Quiver.TotalPath Q) (y : pathAlgebra k Q), IsBinomialPair I (ofPath r) y ∧
        Nonempty (Ideal.span {π (vertexIdempotent k r.1)} ≃ₗ[A] M) := by
  constructor
  · intro hn
    by_contra hne
    apply hn
    rw [← Submodule.restrictScalars_le k,
      h.hasUniqueContinuation.restrictScalars_binomialSocleIdeal, binomialSocle_le_iff]
    intro x y hp
    obtain ⟨r, rfl⟩ := hp.exists_path
    obtain ⟨_, hinj, hind, _⟩ := hp.projective_injective h
    let : AddCommGroup M := Module.addCommMonoidToAddCommGroup A
    apply hM.map_socle_le_annihilator_of_not_linearEquiv hind (fun e ↦ hne ⟨r, y, hp, e⟩)
    have hP := (hp.vertex_socles h.isAdmissibleIdeal h.hasUniqueContinuation
      (h.hasTwoBranches.outgoing _) (h.hasTwoBranches.incoming _)).1
    exact hP.ge (Submodule.mem_span_singleton_self _)
  · rintro ⟨⟨i, j, p⟩, y, hp, ⟨e⟩⟩ hle
    rw [← e.annihilator_eq] at hle
    have hz := hle (h.hasUniqueContinuation.mem_binomialSocleIdeal.mpr hp.mk_mem_binomialSocle)
    have he : π (ofPath ⟨i, j, p⟩) * π (vertexIdempotent k i) = 0 :=
      Submodule.mem_annihilator.mp hz _ (Submodule.mem_span_singleton_self _)
    rw [← map_mul, ofPath_mul_vertexIdempotent, Ideal.Quotient.eq_zero_iff_mem] at he
    exact hp.left_notMem he

end TauCeti.PathAlgebra
