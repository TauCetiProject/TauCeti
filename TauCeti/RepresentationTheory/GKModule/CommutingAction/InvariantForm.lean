/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CompactRealForm.Basic
public import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality
public import TauCeti.Analysis.InnerProductSpace.PairingSpace
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.FixedType
public import TauCeti.RepresentationTheory.GKModule.CommutingAction.Semisimple
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
import TauCeti.Algebra.Lie.UniversalEnveloping.Antipode
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Joint actions with an invariant positive definite form

Let `𝔤` be the complexification of a real Lie algebra `𝔤₀`, let `A` be the joint action of `𝔤`, `K`
and `G` on a `(𝔤, K)`-module `V`, and let `P` be a sesquilinear form on `V`. The form is invariant
if `K` and `G` preserve it and `𝔤₀` acts by skew operators.

The main theorem is that a joint action with an invariant positive definite form is semisimple under
conditions that hold for automorphic forms: `G` is nonarchimedean and locally compact, the action of
`G` is smooth, every vector is finite under the centre of `U(𝔤)`, and the fixed types are finite.
Every stable submodule `U` is complemented by its orthogonal. The space `V` need not be complete, so
this does not follow from the projection theorem of Hilbert spaces, and it need not be admissible.

For the proof let `v` be a vector, `W` the span of its `K`-orbit, `J` a compact open subgroup of `G`
fixing `v` and `I` an ideal of finite codimension in the centre killing `W`. The values at `v` of
the `K`-maps from `W` to the vectors fixed by `J` and killed by `I` form a finite-dimensional space
`F ∋ v`. Every vector of `U` lies in a finite-dimensional subspace `X ⊆ U` stable under `K`, `J` and
the centre. The orthogonal projection to `X` commutes with these three actions, because the centre
is stable under adjoints, and so it preserves `F`. It follows that the component of `v` orthogonal
to `U ∩ F` is orthogonal to `X` for every such `X`, hence to `U`.

## Main definitions

* `TauCeti.GKModule.CommutingAction.IsInvariantSesqForm`: a sesquilinear form is invariant under a
  joint action.
* `TauCeti.GKModule.CommutingAction.IsInvariantSesqForm.orthogonal`: the orthogonal of a
  `(𝔤, K)`-submodule for such a form, a `(𝔤, K)`-submodule.

## Main statements

* `TauCeti.GKModule.CommutingAction.IsInvariantSesqForm.apply_representation`: the formal adjoint of
  an element of `U(𝔤)`.
* `TauCeti.GKModule.CommutingAction.IsInvariantSesqForm.isCompl_orthogonal`: a stable submodule is
  complemented by its orthogonal.
* `TauCeti.GKModule.CommutingAction.IsInvariantSesqForm.isSemisimple`: a joint action with an
  invariant positive definite form is semisimple, under the conditions above.
* `TauCeti.GKModule.CommutingAction.IsInvariantSesqForm.multiplicity_ne_zero_and_lt_top`: an
  irreducible subquotient occurs as a submodule, with finite multiplicity, under the same
  conditions.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.4 and §4.6, pp. 195–196.
-/

public section

namespace TauCeti.GKModule.CommutingAction

open _root_.Representation _root_.TauCeti.UniversalEnvelopingAlgebra
open _root_.UniversalEnvelopingAlgebra (mapSemilinear mapSemilinear_ι mapSemilinear_mem_center)
open scoped TensorProduct

variable {𝔤₀ K : Type*} [LieRing 𝔤₀] [LieAlgebra ℝ 𝔤₀]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (ℂ ⊗[ℝ] 𝔤₀) V]
  [LieModule ℂ (ℂ ⊗[ℝ] 𝔤₀) V]
  {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule (ℂ ⊗[ℝ] 𝔤₀) W]
  [LieModule ℂ (ℂ ⊗[ℝ] 𝔤₀) W]
  {P : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {G : Type*}

local notation "𝔤" => ℂ ⊗[ℝ] 𝔤₀

local notation "Z" => Subalgebra.center ℂ (_root_.UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] 𝔤₀))

section Monoid

variable [Monoid K] {Ad : Representation ℂ K (ℂ ⊗[ℝ] 𝔤₀)} [IsLieAction Ad]
  {M : GKModule Ad V}
  {N : GKModule Ad W} [Monoid G] {A : CommutingAction M G} {B : CommutingAction N G}

/-- Let `𝔤` be the complexification of the real Lie algebra `𝔤₀`. A sesquilinear form is
**invariant** under a joint action of `𝔤`, `K` and `G` if `K` and `G` preserve it and `𝔤₀` acts by
skew operators. -/
structure IsInvariantSesqForm (A : CommutingAction M G) (P : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop where
  /-- The form is invariant under `K`. -/
  isInvariantSesqForm_gkModule_ρ : Representation.IsInvariantSesqForm M.ρ P
  /-- The form is invariant under the additional action. -/
  isInvariantSesqForm_action_ρ : Representation.IsInvariantSesqForm A.ρ P
  /-- The real Lie algebra acts by skew operators. -/
  apply_one_tmul_lie (x : 𝔤₀) (v w : V) :
    P ⁅(1 : ℂ) ⊗ₜ[ℝ] x, v⁆ w = -P v ⁅(1 : ℂ) ⊗ₜ[ℝ] x, w⁆

namespace IsInvariantSesqForm

/-- An invariant form pulls back along a joint intertwiner to an invariant form. -/
theorem comp_compl₂ (h : A.IsInvariantSesqForm P) (q : N.Hom M)
    (hq : B.ρ.IsIntertwiningMap A.ρ q.toLieModuleHom.toLinearMap) :
    B.IsInvariantSesqForm
      ((P.comp q.toLieModuleHom.toLinearMap).compl₂ q.toLieModuleHom.toLinearMap) where
  isInvariantSesqForm_gkModule_ρ := h.isInvariantSesqForm_gkModule_ρ.comp_compl₂
    (q.toLieModuleHom.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ q.map_ρ)
    (q.toLieModuleHom.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ q.map_ρ)
  isInvariantSesqForm_action_ρ := h.isInvariantSesqForm_action_ρ.comp_compl₂
    (q.toLieModuleHom.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ hq.isIntertwining)
    (q.toLieModuleHom.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ hq.isIntertwining)
  apply_one_tmul_lie x v w := by simp [h.apply_one_tmul_lie]

/-- The adjoint of the operator of `x ∈ 𝔤` is the operator of the negative of its complex
conjugate. -/
theorem apply_tmulConj_lie (h : A.IsInvariantSesqForm P) (x : 𝔤) (v w : V) :
    P ⁅tmulConj 𝔤₀ x, v⁆ w = -P v ⁅x, w⁆ := by
  induction x with
  | tmul c x =>
    have hd (d : ℂ) (u : V) : ⁅d ⊗ₜ[ℝ] x, u⁆ = d • ⁅(1 : ℂ) ⊗ₜ[ℝ] x, u⁆ := by
      rw [← smul_lie, ← TensorProduct.tmul_eq_smul_one_tmul]
    rw [tmulConj_tmul, hd, hd c, LinearMap.map_smulₛₗ₂, map_smul, h.apply_one_tmul_lie, smul_neg,
      starRingEnd_self_apply]
  | add x y hx hy => rw [map_add, add_lie, add_lie, map_add, map_add, LinearMap.add_apply, hx, hy,
      neg_add]

/-- **The formal adjoint of an element of the enveloping algebra**: it is the complex conjugate of
its antipode. -/
theorem apply_representation (h : A.IsInvariantSesqForm P)
    (u : _root_.UniversalEnvelopingAlgebra ℂ 𝔤) (v w : V) :
    P (representation ℂ 𝔤 V
        (mapSemilinear (tmulConj 𝔤₀) (isLieConjugation_tmulConj 𝔤₀).map_lie u) v) w =
      P v (representation ℂ 𝔤 V (_root_.UniversalEnvelopingAlgebra.antipode ℂ u) w) := by
  induction u using induction_ι ℂ 𝔤 generalizing v w with
  | ι x =>
    rw [mapSemilinear_ι, _root_.UniversalEnvelopingAlgebra.antipode_ι, representation_ι_apply,
      h.apply_tmulConj_lie, map_neg, LinearMap.neg_apply, representation_ι_apply, map_neg]
  | algebraMap r => simp [Module.algebraMap_end_apply]
  | add a b ha hb => simp [ha, hb]
  | mul a b ha hb => simp [ha, hb]

/-- The operators of the centre of `U(𝔤)` are stable under adjoints for an invariant form. -/
theorem exists_apply_centralAction (h : A.IsInvariantSesqForm P) (z : Z) :
    ∃ z' : Z, ∀ v w, P (centralAction ℂ 𝔤 V z' v) w = P v (centralAction ℂ 𝔤 V z w) := by
  refine ⟨⟨_, mapSemilinear_mem_center _ (isLieConjugation_tmulConj 𝔤₀).map_lie
    (by rw [(tmulConj_involutive 𝔤₀).surjective.range_eq, Submodule.span_univ])
    (_root_.UniversalEnvelopingAlgebra.antipode_mem_center ℂ z.property)⟩, fun v w ↦ ?_⟩
  rw [centralAction_apply, centralAction_apply, h.apply_representation,
    _root_.UniversalEnvelopingAlgebra.antipode_antipode]

end IsInvariantSesqForm

end Monoid

section Group

variable [Group K] {Ad : Representation ℂ K (ℂ ⊗[ℝ] 𝔤₀)} [IsLieAction Ad]
  {M : GKModule Ad V} {N : GKModule Ad W}

namespace IsInvariantSesqForm

section Orthogonal

variable [Monoid G] {A : CommutingAction M G}

/-- The orthogonal of a `(𝔤, K)`-submodule for an invariant form, a `(𝔤, K)`-submodule. It consists
of the `v` with `P u v = 0` for all `u` in the submodule. -/
def orthogonal (h : A.IsInvariantSesqForm P) (U : GKSubmodule M) : GKSubmodule M where
  toLieSubmodule :=
    { U.toLieSubmodule.toSubmodule.orthogonalBilin P with
      lie_mem := fun {x v} hv ↦ Submodule.mem_orthogonalBilin.2 fun u hu ↦ by
        rw [← neg_eq_zero, ← h.apply_tmulConj_lie]
        exact Submodule.mem_orthogonalBilin.1 hv _ (U.toLieSubmodule.lie_mem hu) }
  apply_mem a v hv := Submodule.mem_orthogonalBilin.2 fun u hu ↦ by
    rw [← inv_inv a, ← h.isInvariantSesqForm_gkModule_ρ.apply_left]
    exact Submodule.mem_orthogonalBilin.1 hv _ (U.apply_mem _ hu)

@[simp]
theorem mem_orthogonal {h : A.IsInvariantSesqForm P} {U : GKSubmodule M} {v : V} :
    v ∈ h.orthogonal U ↔ ∀ u ∈ U, P u v = 0 :=
  Submodule.mem_orthogonalBilin

end Orthogonal

variable [Group G] {A : CommutingAction M G} {B : CommutingAction N G}

/-- The orthogonal of a stable submodule is stable. -/
theorem isStable_orthogonal (h : A.IsInvariantSesqForm P) {U : GKSubmodule M}
    (hU : A.IsStable U) : A.IsStable (h.orthogonal U) :=
  A.isStable_iff.2 fun g _ hv ↦ mem_orthogonal.2 fun u hu ↦ by
    rw [← inv_inv g, ← h.isInvariantSesqForm_action_ρ.apply_left]
    exact mem_orthogonal.1 hv _ (A.isStable_iff.1 hU _ hu)

variable [TopologicalSpace G] [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] [A.ρ.IsSmooth]

open LinearMap in
/-- **A stable submodule is complemented by its orthogonal** for an invariant positive definite
form, if `G` is nonarchimedean and locally compact, its action is smooth, every vector is finite
under the centre of `U(𝔤)` and the fixed types are finite. -/
theorem isCompl_orthogonal (h : A.IsInvariantSesqForm P) [P.IsPosDef]
    (hA : A.HasFiniteFixedTypes) (hZ : ∀ v : V, IsCenterFinite ℂ 𝔤 v) {U : GKSubmodule M}
    (hU : A.IsStable U) : IsCompl U (h.orthogonal U) := by
  refine ⟨disjoint_iff.2 (GKSubmodule.eq_bot_iff.2 fun v hv ↦ ?_),
    codisjoint_iff.2 (GKSubmodule.ext fun v ↦ iff_of_true ?_ (GKSubmodule.mem_top v))⟩
  · obtain ⟨hv, hv'⟩ := GKSubmodule.mem_inf.1 hv
    exact Submodule.disjoint_def.1
      (IsPosDef.disjoint_orthogonalBilin P U.toLieSubmodule.toSubmodule) v hv
        (Submodule.mem_orthogonalBilin.2 (mem_orthogonal.1 hv'))
  obtain ⟨J, hJ, I, hI, hvI⟩ := A.exists_isCompact_mem_killedInvariants (fun a ↦ hZ (M.ρ a v))
  -- `F` consists of the values at `v` of the `K`-maps from the span `C` of the orbit of `v`.
  let C := cyclicSubrepresentation M.ρ v
  let v₀ : C.toSubmodule := ⟨v, mem_cyclicSubrepresentation_self v⟩
  have := (M.isGFinite v).finiteDimensional_cyclicSubrepresentation
  have := hA.finiteDimensional_of_finiteDimensional C.toRepresentation J hJ I
  let F := (A.fixedTypeHom C.toRepresentation J.toSubgroup I).map
    (LinearMap.applyₗ v₀ ∘ₗ IntertwiningMap.toLinearMapl C.toRepresentation M.ρ)
  have hF {f : IntertwiningMap C.toRepresentation M.ρ}
      (hf : f ∈ A.fixedTypeHom C.toRepresentation J.toSubgroup I) : f v₀ ∈ F := ⟨f, hf, by simp⟩
  have hvF : v ∈ F := by simpa [v₀] using hF (subtype_cyclicSubrepresentation_mem_fixedTypeHom hvI)
  suffices v ∈ U.toLieSubmodule.toSubmodule ⊔ U.toLieSubmodule.toSubmodule.orthogonalBilin P by
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 this
    exact GKSubmodule.mem_sup.2
      ⟨x, hx, y, mem_orthogonal.2 (Submodule.mem_orthogonalBilin.1 hy), hxy⟩
  refine IsPosDef.mem_sup_orthogonalBilin hvF fun u hu ↦ ?_
  have hJu : IsGFinite (A.ρ.comp J.toSubgroup.subtype) u :=
    (isGFinite_iff _ u).2 <| FiniteDimensional.span_of_finite ℂ <|
      ((A.ρ.isLocallyConstant_orbit u).finite_image_of_isCompact hJ).subset <|
        Set.range_subset_iff.2 fun g ↦ ⟨g, g.property, rfl⟩
  obtain ⟨X, _, huX, hXK, hXJ, hXZ, hXU⟩ := A.exists_finiteDimensional_hull hJu (hZ u)
  refine ⟨X, hXU U hU hu, huX, ?_⟩
  -- The projection `π` to `X` commutes with `K`, `J` and the centre, so it preserves `F`.
  have hX := IsPosDef.isCompl_orthogonalBilin P X
  let π := X.projection _ hX
  have hπK (a : K) : Commute π (M.ρ a) := commute_projection_orthogonalBilin hX
    (fun v w ↦ by rw [h.isInvariantSesqForm_gkModule_ρ.apply_left, inv_inv]) (hXK a) (hXK a⁻¹)
  have hπJ (g : J.toSubgroup) : Commute π (A.ρ g) := commute_projection_orthogonalBilin hX
    (fun v w ↦ by rw [h.isInvariantSesqForm_action_ρ.apply_left, inv_inv]) (hXJ g g.property)
    (hXJ _ (J.toSubgroup.inv_mem g.property))
  have hπZ (z : Z) : Commute π (centralAction ℂ 𝔤 V z) := by
    obtain ⟨z', hz'⟩ := h.exists_apply_centralAction z
    exact commute_projection_orthogonalBilin hX hz' (hXZ z) (hXZ z')
  rintro _ ⟨f, hf, rfl⟩
  let e : IntertwiningMap M.ρ M.ρ := ⟨π, fun a ↦ (hπK a).eq⟩
  have he (w : V) : e w = π w := congrFun (IntertwiningMap.coe_mk ..) w
  have hef : e.comp f ∈ A.fixedTypeHom C.toRepresentation J.toSubgroup I :=
    comp_mem_fixedTypeHom_of_commute
      (fun g hg w ↦ by rw [he, he]; exact LinearMap.congr_fun (hπJ ⟨g, hg⟩).eq w)
      (fun z _ w ↦ by rw [he, he]; exact LinearMap.congr_fun (hπZ z).eq w) hf
  refine ⟨π (f v₀), ⟨Submodule.projection_apply_mem _ _, ?_⟩, ?_⟩
  · simpa [he] using hF hef
  · simpa using Submodule.sub_projection_mem hX (f v₀)

/-- **A joint action with an invariant positive definite form is semisimple** if `G` is
nonarchimedean and locally compact, its action is smooth, every vector is finite under the centre of
`U(𝔤)` and the fixed types are finite. -/
theorem isSemisimple (h : A.IsInvariantSesqForm P) [P.IsPosDef]
    (hA : A.HasFiniteFixedTypes) (hZ : ∀ v : V, IsCenterFinite ℂ 𝔤 v) : A.IsSemisimple :=
  isSemisimple_iff.2 fun _ hU ↦ ⟨_, h.isStable_orthogonal hU, h.isCompl_orthogonal hA hZ hU⟩

/-- **Occurrence in a unitary space.** An irreducible subquotient of a joint action with an
invariant positive definite form occurs in it as a submodule, with finite multiplicity, if `G` is
nonarchimedean and locally compact, its action on the ambient space is smooth, every vector of that
space is finite under the centre of `U(𝔤)` and its fixed types are finite. -/
theorem multiplicity_ne_zero_and_lt_top (h : A.IsInvariantSesqForm P) [P.IsPosDef]
    (hA : A.HasFiniteFixedTypes) (hZ : ∀ v : V, IsCenterFinite ℂ 𝔤 v) (hB : B.IsIrreducible)
    (hBA : B.IsSubquotientOf A) : A.multiplicity B ≠ 0 ∧ A.multiplicity B < ⊤ :=
  ⟨((h.isSemisimple hA hZ).multiplicity_ne_zero_iff hB).2 hBA,
    hA.multiplicity_lt_top_of_forall_isCenterFinite hZ hB⟩

end IsInvariantSesqForm

end Group

end TauCeti.GKModule.CommutingAction
