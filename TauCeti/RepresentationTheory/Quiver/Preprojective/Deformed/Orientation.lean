/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Preprojective.Deformed.Basic
public import TauCeti.RepresentationTheory.Quiver.Preprojective.Orientation

/-!
# Orientation independence of the deformed preprojective algebra

Turning around a set of arrows of a finite quiver `Q` does not change its deformed preprojective
algebra `Π^λ(Q)`, for the same weight `λ` on the vertices. Let `Reorient Q σ` be the quiver
obtained by turning around the arrows labelled `true` by `σ`. The doubled path algebras of
`Reorient Q σ` and `Q` are identified by `TauCeti.reorientDoubledEquiv`, which matches the vertex
idempotents and carries the preprojective relator of `Reorient Q σ` to the signed relator of `Q`
with sign `-1` on the turned-around arrows. Rescaling those arrows by `-1`, and fixing their
reverses, carries the signed relator back to the relator of `Q` and fixes the vertex idempotents.
The composite therefore carries the deformed relator of `Reorient Q σ` to that of `Q`, and induces

```text
Π^λ(Reorient Q σ) ≃ₐ[k] Π^λ(Q).
```

On generators, an arrow `a` which `σ` turns around goes to its reverse `a*` in `Q`, and `a*` goes
to `-a`: this is the sign change `a ↦ a*`, `a* ↦ -a` of Crawley-Boevey and Holland, which keeps the
weight. The undeformed case is `TauCeti.reorientPreprojectiveAlgebraEquiv`.

## Main results

* `TauCeti.reorientDoubledEquiv_deformedPreprojectiveRelator`: the doubled-quiver identification
  carries the deformed relator of `Reorient Q σ` to the signed relator of `Q` minus the same
  weighted sum of vertex idempotents.
* `TauCeti.reorientDeformedPreprojectiveAlgebraEquiv`: **orientation independence**,
  `Π^λ(Reorient Q σ) ≃ Π^λ(Q)`, computed on quotient representatives in both directions and on
  every arrow generator.

## References

* W. Crawley-Boevey and M. P. Holland, *Noncommutative deformations of Kleinian singularities*,
  Duke Math. J. 92 (1998), 605–635, Section 2.
-/

public section

namespace TauCeti

open _root_.Quiver PathAlgebra

universe u v w

section SignUnit

variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] (σ : ∀ ⦃i j : Q⦄, (i ⟶ j) → Bool)

/-- The labelling of the doubled quiver by units which is `-1` on the arrows of `Q` that `σ` turns
around and `1` elsewhere, including on every formal reverse. -/
private noncomputable def reorientDoubledSignUnit :
    ∀ ⦃x y : Symmetrify Q⦄, (x ⟶ y) → kˣ :=
  doubledLabelling kˣ (reorientSignUnit k σ)

private theorem coe_reorientDoubledSignUnit ⦃x y : Symmetrify Q⦄ (b : x ⟶ y) :
    ((reorientDoubledSignUnit k σ b : kˣ) : k) =
      doubledLabelling k (fun _ _ a => reorientSign k σ a) b := by
  simp only [reorientDoubledSignUnit, val_doubledLabelling, ← reorientSign_eq_coe_reorientSignUnit]

/-- The sign labelling of the doubled quiver takes values in `{1, -1}`, so it is its own inverse. -/
private theorem coe_inv_reorientDoubledSignUnit ⦃x y : Symmetrify Q⦄ (b : x ⟶ y) :
    (((reorientDoubledSignUnit k σ b)⁻¹ : kˣ) : k) =
      doubledLabelling k (fun _ _ a => reorientSign k σ a) b := by
  rw [← coe_reorientDoubledSignUnit]
  refine congrArg Units.val (inv_eq_of_mul_eq_one_right ?_)
  have hs : ∀ ⦃i j : Q⦄ (a : i ⟶ j), reorientSignUnit k σ a * reorientSignUnit k σ a = 1 :=
    fun _ _ a => by
      nth_rw 1 [← reorientSignUnit_inv]
      exact inv_mul_cancel _
  rw [reorientDoubledSignUnit, ← doubledLabelling_mul]
  simp only [hs, doubledLabelling_one]

end SignUnit

variable (k : Type w) [CommRing k] {Q : Type u} [Quiver.{v} Q] [Fintype Q]
  [∀ i j : Q, Fintype (i ⟶ j)] (σ : ∀ ⦃i j : Q⦄, (i ⟶ j) → Bool)

/-- **The deformed relator of a reorientation is a signed deformed relator of the original
quiver**: under the identification of the two doubled path algebras, the deformed relator of
`Reorient Q σ` for the weight `l` becomes the signed relator `∑_a ε_a (a a* - a* a)` of `Q`, with
`ε` equal to `-1` exactly on the arrows `σ` turns around, minus the same weighted sum `∑_v λ_v e_v`
of vertex idempotents. -/
theorem reorientDoubledEquiv_deformedPreprojectiveRelator (l : Reorient Q σ → k) :
    reorientDoubledEquiv k σ (deformedPreprojectiveRelator k (Reorient Q σ) l) =
      gaugedPreprojectiveRelator k (reorientSign k σ) -
        ∑ v : Q, l (reorientVertex σ v) • doubledVertexIdempotent k v := by
  rw [deformedPreprojectiveRelator_def, map_sub, reorientDoubledEquiv_preprojectiveRelator,
    map_sum, sum_reorientVertex]
  simp only [map_smul, reorientDoubledEquiv_doubledVertexIdempotent]

/-- **Orientation independence of the deformed preprojective algebra.** Turning around any set of
arrows of `Q` gives an isomorphic deformed preprojective algebra, for the same weight: the doubled
quivers are identified, and the resulting change of sign in the relator is undone by rescaling the
turned-around arrows by `-1`. -/
noncomputable def reorientDeformedPreprojectiveAlgebraEquiv (l : Reorient Q σ → k) :
    deformedPreprojectiveAlgebra k (Reorient Q σ) l ≃ₐ[k]
      deformedPreprojectiveAlgebra k Q fun v => l (reorientVertex σ v) :=
  deformedPreprojectiveAlgebraEquivOfAlgEquiv
    ((reorientDoubledEquiv k σ).trans (rescaleEquiv (reorientDoubledSignUnit k σ))) 1 <| by
    rw [AlgEquiv.trans_apply, reorientDoubledEquiv_deformedPreprojectiveRelator, rescaleEquiv_apply,
      rescale_congr _ _ (coe_reorientDoubledSignUnit k σ), map_sub,
      rescale_doubledLabelling_gaugedPreprojectiveRelator, map_sum, Units.val_one, one_smul,
      deformedPreprojectiveRelator_def,
      gaugedPreprojectiveRelator_congr k (ε' := fun _ _ _ => 1) fun _ _ a => by
        by_cases h : σ a <;> simp [h],
      gaugedPreprojectiveRelator_one]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, doubledVertexIdempotent_def, rescale_vertexIdempotent]

/-- **The orientation-independence isomorphism, computed on a quotient representative**: it
identifies the two doubled path algebras and then rescales, by `-1`, exactly the arrows `σ` turns
around. -/
@[simp]
theorem reorientDeformedPreprojectiveAlgebraEquiv_deformedPreprojectiveMk (l : Reorient Q σ → k)
    (x : pathAlgebra k (Symmetrify (Reorient Q σ))) :
    reorientDeformedPreprojectiveAlgebraEquiv k σ l
        (deformedPreprojectiveMk k (Reorient Q σ) l x) =
      deformedPreprojectiveMk k Q (fun v => l (reorientVertex σ v))
        (rescale (doubledLabelling k fun _ _ a => reorientSign k σ a)
          (reorientDoubledEquiv k σ x)) := by
  rw [reorientDeformedPreprojectiveAlgebraEquiv,
    deformedPreprojectiveAlgebraEquivOfAlgEquiv_deformedPreprojectiveMk, AlgEquiv.trans_apply,
    rescaleEquiv_apply, rescale_congr _ _ (coe_reorientDoubledSignUnit k σ)]

/-- **The inverse of the orientation-independence isomorphism, computed on a quotient
representative**: it rescales, by `-1`, exactly the arrows `σ` turns around, and then identifies the
two doubled path algebras. -/
@[simp]
theorem reorientDeformedPreprojectiveAlgebraEquiv_symm_deformedPreprojectiveMk
    (l : Reorient Q σ → k) (x : pathAlgebra k (Symmetrify Q)) :
    (reorientDeformedPreprojectiveAlgebraEquiv k σ l).symm
        (deformedPreprojectiveMk k Q (fun v => l (reorientVertex σ v)) x) =
      deformedPreprojectiveMk k (Reorient Q σ) l ((reorientDoubledEquiv k σ).symm
        (rescale (doubledLabelling k fun _ _ a => reorientSign k σ a) x)) := by
  rw [reorientDeformedPreprojectiveAlgebraEquiv,
    deformedPreprojectiveAlgebraEquivOfAlgEquiv_symm_deformedPreprojectiveMk,
    AlgEquiv.symm_trans_apply, rescaleEquiv_symm_apply,
    rescale_congr _ _ (coe_inv_reorientDoubledSignUnit k σ)]

/-- **The orientation-independence isomorphism matches the vertex idempotents.** -/
theorem reorientDeformedPreprojectiveAlgebraEquiv_deformedPreprojectiveMk_doubledVertexIdempotent
    (l : Reorient Q σ → k) (v : Q) :
    reorientDeformedPreprojectiveAlgebraEquiv k σ l (deformedPreprojectiveMk k (Reorient Q σ) l
        (doubledVertexIdempotent k (reorientVertex σ v))) =
      deformedPreprojectiveMk k Q (fun v => l (reorientVertex σ v))
        (doubledVertexIdempotent k v) := by
  rw [reorientDeformedPreprojectiveAlgebraEquiv_deformedPreprojectiveMk,
    reorientDoubledEquiv_doubledVertexIdempotent, doubledVertexIdempotent_def,
    rescale_vertexIdempotent]

/-! The four equations below compute the isomorphism on the generators of the reoriented algebra,
which are the arrows of `Symmetrify (Reorient Q σ)`. As in the undeformed case
`TauCeti.reorientPreprojectiveAlgebraEquiv_preprojectiveMk_ofArrow_keep`, they are deliberately
not `simp` lemmas, `TauCeti.PathAlgebra.ofArrow_eq_ofPath` and `Quiver.Symmetrify.of_map` already
rewriting their left-hand sides. -/

/-- **The isomorphism fixes an arrow which `σ` leaves alone.** -/
theorem reorientDeformedPreprojectiveAlgebraEquiv_deformedPreprojectiveMk_ofArrow_keep
    (l : Reorient Q σ → k) {i j : Q} (a : i ⟶ j) (ha : ¬ σ a) :
    reorientDeformedPreprojectiveAlgebraEquiv k σ l (deformedPreprojectiveMk k (Reorient Q σ) l
        (ofArrow (Symmetrify.of.map (reorientKeep σ a ha)))) =
      deformedPreprojectiveMk k Q (fun v => l (reorientVertex σ v))
        (ofArrow (Symmetrify.of.map a)) := by
  rw [reorientDeformedPreprojectiveAlgebraEquiv_deformedPreprojectiveMk,
    reorientDoubledEquiv_ofArrow_keep, rescale_ofArrow, doubledLabelling_of,
    reorientSign_of_false k ha, one_smul]

/-- **The isomorphism fixes the formal reverse of an arrow which `σ` leaves alone.** -/
theorem reorientDeformedPreprojectiveAlgebraEquiv_deformedPreprojectiveMk_ofArrow_reverse_keep
    (l : Reorient Q σ → k) {i j : Q} (a : i ⟶ j) (ha : ¬ σ a) :
    reorientDeformedPreprojectiveAlgebraEquiv k σ l (deformedPreprojectiveMk k (Reorient Q σ) l
        (ofArrow (Quiver.reverse (Symmetrify.of.map (reorientKeep σ a ha))))) =
      deformedPreprojectiveMk k Q (fun v => l (reorientVertex σ v))
        (ofArrow (Quiver.reverse (Symmetrify.of.map a))) := by
  rw [reorientDeformedPreprojectiveAlgebraEquiv_deformedPreprojectiveMk,
    reorientDoubledEquiv_ofArrow_reverse_keep, rescale_ofArrow, doubledLabelling_reverse_of,
    one_smul]

/-- **The isomorphism exchanges a turned-around arrow with a formal reverse**, without a sign. -/
theorem reorientDeformedPreprojectiveAlgebraEquiv_deformedPreprojectiveMk_ofArrow_flip
    (l : Reorient Q σ → k) {i j : Q} (a : j ⟶ i) (ha : σ a) :
    reorientDeformedPreprojectiveAlgebraEquiv k σ l (deformedPreprojectiveMk k (Reorient Q σ) l
        (ofArrow (Symmetrify.of.map (reorientFlip σ a ha)))) =
      deformedPreprojectiveMk k Q (fun v => l (reorientVertex σ v))
        (ofArrow (Quiver.reverse (Symmetrify.of.map a))) := by
  rw [reorientDeformedPreprojectiveAlgebraEquiv_deformedPreprojectiveMk,
    reorientDoubledEquiv_ofArrow_flip, rescale_ofArrow, doubledLabelling_reverse_of, one_smul]

/-- **The isomorphism negates the formal reverse of a turned-around arrow.** Together with
`TauCeti.reorientDeformedPreprojectiveAlgebraEquiv_deformedPreprojectiveMk_ofArrow_flip` this is
the substitution `a ↦ a*`, `a* ↦ -a` on a turned-around arrow. -/
theorem reorientDeformedPreprojectiveAlgebraEquiv_deformedPreprojectiveMk_ofArrow_reverse_flip
    (l : Reorient Q σ → k) {i j : Q} (a : j ⟶ i) (ha : σ a) :
    reorientDeformedPreprojectiveAlgebraEquiv k σ l (deformedPreprojectiveMk k (Reorient Q σ) l
        (ofArrow (Quiver.reverse (Symmetrify.of.map (reorientFlip σ a ha))))) =
      -deformedPreprojectiveMk k Q (fun v => l (reorientVertex σ v))
        (ofArrow (Symmetrify.of.map a)) := by
  rw [reorientDeformedPreprojectiveAlgebraEquiv_deformedPreprojectiveMk,
    reorientDoubledEquiv_ofArrow_reverse_flip, rescale_ofArrow, doubledLabelling_of,
    reorientSign_of_true k ha, neg_one_smul, map_neg]

end TauCeti
