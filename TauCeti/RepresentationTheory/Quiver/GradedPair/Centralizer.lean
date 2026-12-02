/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import TauCeti.RepresentationTheory.Quiver.GradedPair.Image

/-!
# Opposite-degree centralizers of graded pairs

For a graded pair `P` in direction `d`, its *opposite-degree centralizer* `P.centralizer` is the
complex subspace of endomorphisms `L` of the underlying space which move every grade by one step
in the opposite direction and commute with the operator of `P`. For a raising operator `N` these
are the lowering operators `L` with `N L = L N` of Zelevinsky's multisegment duality: generic
elements of this subspace define the dual multisegment.

Each element `L` of the centralizer is itself the operator of a pair in the reversed direction,
`P.oppositePair L`, on the same graded space. A graded equivalence of pairs conjugates the
centralizers onto each other, and commutativity makes the actual range of the operator of `P`
stable under every element of its centralizer, so that each element restricts to an element of
the centralizer of any image model of `P`.

## Main definitions

* `TauCeti.GradedPair.centralizer`: the opposite-degree centralizer of a pair.
* `TauCeti.GradedPair.oppositePair`: the pair in the reversed direction given by an element of
  the centralizer.
* `TauCeti.GradedPairEquiv.centralizerEquiv`: conjugation by a graded equivalence, as a linear
  equivalence of centralizers.
* `TauCeti.GradedPair.SubmoduleModel.restrictCentralizer`: restriction of the centralizer of a pair
  to the centralizer of an image model.

## Main results

* `TauCeti.GradedPair.mem_centralizer_iff`: membership is homogeneity of degree `-d.step` together
  with commutation with the operator.
* `TauCeti.GradedPair.SubmoduleModel.embed_restrictCentralizer_apply`: the embedding of an image
  model intertwines a restricted element with the original one.

## References

* H. Atobe, S. Kondo, S. Yasuda, *Local newforms for the general linear groups over a
  non-archimedean local field*, Forum of Mathematics, Pi 10 (2022), e24, §3.1.
* A. Zelevinsky, *Multisegment duality, canonical bases and total positivity*, Documenta
  Mathematica, Extra Volume ICM 1998, III, 409–417, §2.
-/

public section

open Module

namespace TauCeti

namespace GradedPair

variable {S T : GradedCoordSpace} {d : StepDirection}

/-! ### The centralizer -/

/-- The opposite-degree centralizer of a pair `P` in direction `d`: the endomorphisms which are
homogeneous of degree `-d.step` and commute with the operator of `P`. -/
def centralizer (P : GradedPair S d) : Submodule ℂ (Module.End ℂ S.Carrier) :=
  LinearMap.homogeneousSubmodule S.grade S.grade (-d.step) ⊓
    Subalgebra.toSubmodule (Subalgebra.centralizer ℂ {P.operator})

/-- An endomorphism lies in the opposite-degree centralizer of `P` exactly when it has degree
`-d.step` and commutes with the operator of `P`. -/
@[simp]
theorem mem_centralizer_iff {P : GradedPair S d} {L : Module.End ℂ S.Carrier} :
    L ∈ P.centralizer ↔
      LinearMap.IsHomogeneous L S.grade S.grade (-d.step) ∧ Commute L P.operator := by
  simp only [centralizer, Submodule.mem_inf, LinearMap.mem_homogeneousSubmodule,
    Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff,
    forall_eq]
  exact and_congr_right fun _ ↦ eq_comm

/-- An element of the centralizer has degree `-d.step`. -/
theorem isHomogeneous_of_mem_centralizer {P : GradedPair S d} {L : Module.End ℂ S.Carrier}
    (hL : L ∈ P.centralizer) : LinearMap.IsHomogeneous L S.grade S.grade (-d.step) :=
  (mem_centralizer_iff.1 hL).1

/-- An element of the centralizer commutes with the operator. -/
theorem commute_of_mem_centralizer {P : GradedPair S d} {L : Module.End ℂ S.Carrier}
    (hL : L ∈ P.centralizer) : Commute L P.operator :=
  (mem_centralizer_iff.1 hL).2

/-- An element of the centralizer commutes with the operator, pointwise. -/
theorem apply_operator_of_mem_centralizer {P : GradedPair S d} {L : Module.End ℂ S.Carrier}
    (hL : L ∈ P.centralizer) (v : S.Carrier) : L (P.operator v) = P.operator (L v) :=
  LinearMap.congr_fun (commute_of_mem_centralizer hL).eq v

/-! ### The opposite pair -/

/-- The pair in the reversed direction on the same graded space whose operator is an element of
the opposite-degree centralizer of `P`. -/
def oppositePair (P : GradedPair S d) (L : P.centralizer) : GradedPair S d.reverse where
  operator := L
  isHomogeneous := by
    rw [StepDirection.step_reverse]
    exact isHomogeneous_of_mem_centralizer L.property

@[simp]
theorem operator_oppositePair (P : GradedPair S d) (L : P.centralizer) :
    (P.oppositePair L).operator = L :=
  (rfl)

/-- The operators of a pair and of an opposite pair commute. -/
theorem commute_operator_oppositePair (P : GradedPair S d) (L : P.centralizer) :
    Commute (P.oppositePair L).operator P.operator :=
  commute_of_mem_centralizer L.property

end GradedPair

/-! ### Conjugation by graded equivalences -/

namespace GradedPairEquiv

variable {S T : GradedCoordSpace} {d : StepDirection} {P : GradedPair S d} {Q : GradedPair T d}

/-- Conjugation by a graded equivalence maps the centralizer of `P` into that of `Q`. -/
theorem conj_mem_centralizer (e : GradedPairEquiv P Q) {L : Module.End ℂ S.Carrier}
    (hL : L ∈ P.centralizer) : e.toLinearEquiv.conj L ∈ Q.centralizer := by
  obtain ⟨hhom, hcomm⟩ := GradedPair.mem_centralizer_iff.1 hL
  refine GradedPair.mem_centralizer_iff.2
    ⟨LinearMap.isHomogeneous_def.2 fun a w hw ↦ ?_, LinearMap.ext fun w ↦ ?_⟩
  · rw [LinearEquiv.conj_apply_apply, coe_toLinearEquiv, mem_grade_iff, ← toLinearEquiv_symm,
      coe_toLinearEquiv]
    exact hhom.map_mem (by rwa [← e.mem_grade_iff, apply_symm_apply])
  · simp only [mul_apply_eq_comp, LinearEquiv.conj_apply_apply]
    rw [← toLinearEquiv_symm, coe_toLinearEquiv, coe_toLinearEquiv, e.symm.map_operator,
      ← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, map_operator]

/-- Conjugation by a graded equivalence of pairs, as a linear equivalence between their
opposite-degree centralizers. -/
noncomputable def centralizerEquiv (e : GradedPairEquiv P Q) :
    P.centralizer ≃ₗ[ℂ] Q.centralizer where
  toFun L := ⟨e.toLinearEquiv.conj L, e.conj_mem_centralizer L.property⟩
  invFun L := ⟨e.symm.toLinearEquiv.conj L, e.symm.conj_mem_centralizer L.property⟩
  map_add' L L' := Subtype.ext (map_add _ _ _)
  map_smul' c L := Subtype.ext (map_smul _ _ _)
  left_inv L := Subtype.ext <| LinearMap.ext fun v ↦ by simp
  right_inv L := Subtype.ext <| LinearMap.ext fun w ↦ by simp

/-- The conjugate of `L` is `e ∘ L ∘ e⁻¹`. -/
theorem coe_centralizerEquiv_apply (e : GradedPairEquiv P Q) (L : P.centralizer) :
    (e.centralizerEquiv L : Module.End ℂ T.Carrier) = e.toLinearEquiv.conj L :=
  (rfl)

/-- Conjugation is characterized by intertwining: the conjugate of `L` applied to `e v` is `e`
applied to `L v`. -/
@[simp]
theorem centralizerEquiv_apply_apply (e : GradedPairEquiv P Q) (L : P.centralizer)
    (v : S.Carrier) :
    (e.centralizerEquiv L : Module.End ℂ T.Carrier) (e v) = e ((L : Module.End ℂ S.Carrier) v) := by
  rw [coe_centralizerEquiv_apply, LinearEquiv.conj_apply_apply, coe_toLinearEquiv,
    ← toLinearEquiv_symm, coe_toLinearEquiv, symm_apply_apply]

@[simp]
theorem centralizerEquiv_symm (e : GradedPairEquiv P Q) :
    e.centralizerEquiv.symm = e.symm.centralizerEquiv :=
  LinearEquiv.ext fun _ ↦ rfl

end GradedPairEquiv

/-! ### Restriction to image models -/

namespace GradedPair

variable {S : GradedCoordSpace} {d : StepDirection} {P : GradedPair S d}

/-- An element of the centralizer maps the actual range of the operator into itself. -/
theorem apply_mem_range_of_mem_centralizer {L : Module.End ℂ S.Carrier} (hL : L ∈ P.centralizer)
    {w : S.Carrier} (hw : w ∈ LinearMap.range P.operator) : L w ∈ LinearMap.range P.operator := by
  obtain ⟨v, rfl⟩ := hw
  exact ⟨L v, (apply_operator_of_mem_centralizer hL v).symm⟩

namespace SubmoduleModel

/-- The restriction of an element of the centralizer of `P` to an image model `M`: the endomorphism
of the model carrier corresponding to the restriction of `L` to the actual range. -/
private noncomputable def restrictEnd (M : P.ImageModel) (L : P.centralizer) :
    Module.End ℂ M.space.Carrier :=
  M.equiv.symm.toLinearMap ∘ₗ
    ((L : Module.End ℂ S.Carrier).restrict fun _ hw ↦
      apply_mem_range_of_mem_centralizer L.property hw) ∘ₗ
    M.equiv.toLinearMap

private theorem embed_restrictEnd_apply (M : P.ImageModel) (L : P.centralizer)
    (v : M.space.Carrier) :
    M.embed (M.restrictEnd L v) = (L : Module.End ℂ S.Carrier) (M.embed v) := by
  simp [restrictEnd]

private theorem restrictEnd_mem_centralizer (M : P.ImageModel) (L : P.centralizer) :
    M.restrictEnd L ∈ M.pair.centralizer := by
  refine mem_centralizer_iff.2 ⟨LinearMap.isHomogeneous_def.2 fun a v hv ↦ ?_,
    LinearMap.ext fun v ↦ M.embed_injective ?_⟩
  · rw [← M.embed_mem_grade_iff, embed_restrictEnd_apply]
    exact (isHomogeneous_of_mem_centralizer L.property).map_mem (M.embed_mem_grade_iff.2 hv)
  · simp only [mul_apply_eq_comp, embed_restrictEnd_apply, embed_operator]
    exact apply_operator_of_mem_centralizer L.property _

/-- Restriction of the opposite-degree centralizer of `P` to the opposite-degree centralizer of an
image model of `P`. -/
noncomputable def restrictCentralizer (M : P.ImageModel) :
    P.centralizer →ₗ[ℂ] M.pair.centralizer where
  toFun L := ⟨M.restrictEnd L, M.restrictEnd_mem_centralizer L⟩
  map_add' L L' := Subtype.ext <| LinearMap.ext fun v ↦ M.embed_injective <| by
    simp [embed_restrictEnd_apply]
  map_smul' c L := Subtype.ext <| LinearMap.ext fun v ↦ M.embed_injective <| by
    simp [embed_restrictEnd_apply]

/-- The embedding of an image model intertwines the restriction of `L` with `L`. -/
@[simp]
theorem embed_restrictCentralizer_apply (M : P.ImageModel) (L : P.centralizer)
    (v : M.space.Carrier) :
    M.embed ((M.restrictCentralizer L : Module.End ℂ M.space.Carrier) v) =
      (L : Module.End ℂ S.Carrier) (M.embed v) :=
  M.embed_restrictEnd_apply L v

/-- The restriction of `L` is the unique endomorphism of the model carrier intertwined with `L`
by the embedding. -/
theorem restrictCentralizer_eq_iff (M : P.ImageModel) (L : P.centralizer)
    (L' : M.pair.centralizer) :
    M.restrictCentralizer L = L' ↔
      ∀ v, M.embed ((L' : Module.End ℂ M.space.Carrier) v) =
        (L : Module.End ℂ S.Carrier) (M.embed v) := by
  refine ⟨fun h v ↦ h ▸ M.embed_restrictCentralizer_apply L v, fun h ↦ Subtype.ext <|
    LinearMap.ext fun v ↦ M.embed_injective ?_⟩
  rw [embed_restrictCentralizer_apply, h]

end SubmoduleModel

end GradedPair

end TauCeti
