/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.BaseChange
public import TauCeti.RepresentationTheory.Langlands.LHom.Admissible

/-!
# Base change of L-homomorphisms

Let `E'` be a topological algebra over the topological ring `E`, for example an extension of
topological fields. An L-homomorphism `(f, a)` over `E` gives the L-homomorphism `(f_{E'}, a_{E'})`
over `E'`, where `f_{E'}` is the base change of `f` and `a_{E'}` is `a` followed by the map
`G(E) → G(E')` on points. Its point homomorphism extends that of `(f, a)`. Base change is compatible
with identities, composition, conjugation and pull-back, and it preserves admissible
L-homomorphisms if the target group is of finite type and `E` and `E'` are fields of characteristic
zero.

## Main definitions

* `TauCeti.Langlands.LHom.baseChange`: the base change of an L-homomorphism.

## Main results

* `TauCeti.Langlands.LHom.pointHom_baseChange_apply`: the point homomorphism of the base change
  extends the point homomorphism.
* `TauCeti.Langlands.LHom.baseChange_comp`, `TauCeti.Langlands.LHom.baseChange_smul` and
  `TauCeti.Langlands.LHom.baseChange_comap`: compatibility with composition, conjugation and
  pull-back.
* `TauCeti.Langlands.LHom.IsAdmissible.baseChange`: base change preserves admissibility, if
  the target group is of finite type and `E` and `E'` are fields of characteristic zero.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

section CommRing

variable {E : Type u} [CommRing E] [TopologicalSpace E] {A B C : _root_.CommHopfAlgCat.{u} E}
  {W : Type*} [Group W] [TopologicalSpace W] {σ : W →* Aut A} {τ : W →* Aut B} {υ : W →* Aut C}
  (E' : Type u) [CommRing E'] [TopologicalSpace E'] [Algebra E E'] [ContinuousSMul E E']
  [IsTopologicalSemiring E']

/-- **The base change** `(f_{E'}, a_{E'})` of an L-homomorphism `(f, a)` to a topological algebra
`E'` over `E`. -/
def baseChange (φ : LHom σ τ) :
    LHom (baseChangeAction E' σ) (baseChangeAction E' τ) where
  hom := baseChangeMap (K := E') φ.hom
  cocycle := φ.cocycle.map (AlgHom.pointsBaseChange E') (pointsBaseChange_pointsAction τ)
  continuous_cocycle :=
    CrossedCocycle.continuous_map _ φ.continuous_cocycle AlgHom.continuous_pointsBaseChange
  cocycle_smul w := by
    rw [CrossedCocycle.map_apply, ← map_inv, ← map_inv, baseChangeAction_asIso_hom,
      baseChangeAction_asIso_hom, map_inv, map_inv, ← baseChangeMap_comp, ← baseChangeMap_comp,
      ← φ.cocycle_smul, baseChangeMap_smul, CommHopfAlgCat.smul_hom_def]

@[simp]
theorem baseChange_hom (φ : LHom σ τ) :
    (φ.baseChange E').hom = baseChangeMap (K := E') φ.hom :=
  (rfl)

@[simp]
theorem baseChange_cocycle_apply (φ : LHom σ τ) (w : W) :
    (φ.baseChange E').cocycle w = AlgHom.pointsBaseChange E' (φ.cocycle w) :=
  CrossedCocycle.map_apply _ (pointsBaseChange_pointsAction τ) φ.cocycle w

/-- The point homomorphism of the base change extends the point homomorphism. -/
@[simp]
theorem pointHom_baseChange_apply [IsTopologicalSemiring E] (φ : LHom σ τ) (x : LGroup σ E) :
    (φ.baseChange E').pointHom (LGroup.baseChange σ E' x) =
      LGroup.baseChange τ E' (φ.pointHom x) :=
  SemidirectProduct.ext (by
    rw [pointHom_left, LGroup.baseChange_left, LGroup.baseChange_right, LGroup.baseChange_left,
      baseChange_hom, hom_baseChangeMap, BialgHom.mapDomain_pointsBaseChange, pointHom_left,
      map_mul, baseChange_cocycle_apply]) (by simp)

/-- The base change of the identity is the identity. -/
@[simp]
theorem baseChange_id : (LHom.id σ).baseChange E' = LHom.id (baseChangeAction E' σ) := by
  refine LHom.ext ?_ (CrossedCocycle.ext fun w ↦ ?_)
  · rw [baseChange_hom, id_hom, id_hom, baseChangeMap_id]
  · rw [baseChange_cocycle_apply, id_cocycle, id_cocycle, CrossedCocycle.one_apply,
      CrossedCocycle.one_apply, map_one]

/-- The base change of an equivariant homomorphism, as L-homomorphisms. -/
@[simp]
theorem baseChange_ofEquivariant (f : B ⟶ A)
    (hf : ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom) :
    (ofEquivariant f hf).baseChange E' = ofEquivariant (baseChangeMap (K := E') f)
      (fun w ↦ baseChangeAction_comp_baseChangeMap (hf w)) :=
  LHom.ext (by rw [baseChange_hom, ofEquivariant_hom, ofEquivariant_hom]) <|
    CrossedCocycle.ext fun w ↦ by
      rw [baseChange_cocycle_apply, ofEquivariant_cocycle, ofEquivariant_cocycle,
        CrossedCocycle.one_apply, CrossedCocycle.one_apply, map_one]

/-- The base change of the L-homomorphism of a crossed cocycle is given by the base change of the
values. -/
@[simp]
theorem baseChange_ofCocycle (a : CrossedCocycle (pointsAction τ E)) (ha : Continuous a) :
    (ofCocycle σ a ha).baseChange E' = ofCocycle (baseChangeAction E' σ)
      (a.map (AlgHom.pointsBaseChange E') (pointsBaseChange_pointsAction τ))
      (CrossedCocycle.continuous_map _ ha AlgHom.continuous_pointsBaseChange) :=
  LHom.ext (by rw [baseChange_hom, ofCocycle_hom, ofCocycle_hom, baseChangeMap_unit_comp_counit]) <|
    CrossedCocycle.ext fun w ↦ by
      rw [baseChange_cocycle_apply, ofCocycle_cocycle, ofCocycle_cocycle, CrossedCocycle.map_apply]

/-- Base change is compatible with composition. -/
@[simp]
theorem baseChange_comp [IsTopologicalSemiring E] (ψ : LHom τ υ) (φ : LHom σ τ) :
    (ψ.comp φ).baseChange E' = (ψ.baseChange E').comp (φ.baseChange E') := by
  refine LHom.ext ?_ (CrossedCocycle.ext fun w ↦ ?_)
  · rw [baseChange_hom, comp_hom, comp_hom, baseChange_hom, baseChange_hom, baseChangeMap_comp]
  · rw [baseChange_cocycle_apply, comp_cocycle_apply, comp_cocycle_apply, map_mul, baseChange_hom,
      hom_baseChangeMap, baseChange_cocycle_apply, baseChange_cocycle_apply,
      BialgHom.mapDomain_pointsBaseChange]

/-- The base change of the conjugate by `g` is the conjugate by the base change of `g`. -/
@[simp]
theorem baseChange_smul [IsTopologicalSemiring E] [SeparatelyContinuousMul (LGroup τ E)]
    [SeparatelyContinuousMul (LGroup (baseChangeAction E' τ) E')] (g : WithConv (B →ₐ[E] E))
    (φ : LHom σ τ) :
    (g • φ).baseChange E' = AlgHom.pointsBaseChange E' g • φ.baseChange E' :=
  LHom.ext (by
      rw [baseChange_hom, smul_hom, smul_hom, baseChange_hom]
      -- `rw` does not see that the points of the bundled and the unbundled base change agree.
      exact (baseChangeMap_smul g φ.hom).trans (CommHopfAlgCat.smul_hom_def _ _).symm) <|
    CrossedCocycle.ext fun w ↦ by
      rw [baseChange_cocycle_apply, smul_cocycle, smul_cocycle, CrossedCocycle.smul_apply,
        CrossedCocycle.smul_apply, map_mul, map_mul, map_inv, pointsBaseChange_pointsAction,
        baseChange_cocycle_apply]

/-- Base change is compatible with pull-back. -/
@[simp]
theorem baseChange_comap {W' : Type*} [Group W'] [TopologicalSpace W'] (φ : LHom σ τ)
    (ι : W' →ₜ* W) : (φ.comap ι).baseChange E' = (φ.baseChange E').comap ι :=
  LHom.ext (by rw [baseChange_hom, comap_hom, comap_hom, baseChange_hom]) <|
    CrossedCocycle.ext fun w ↦ by
    rw [baseChange_cocycle_apply, comap_cocycle_apply, comap_cocycle_apply,
      baseChange_cocycle_apply]

end CommRing

section Field

variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalSemiring E] [CharZero E]
  {A B : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E B] {W : Type*} [Group W]
  [TopologicalSpace W] {σ : W →* Aut A} {τ : W →* Aut B} [Finite τ.range]
  (E' : Type u) [Field E'] [CharZero E'] [TopologicalSpace E'] [IsTopologicalSemiring E']
  [Algebra E E'] [ContinuousSMul E E']

/-- **Base change preserves admissible L-homomorphisms**, if the target group is of finite type and
the fields `E` and `E'` have characteristic zero. -/
theorem IsAdmissible.baseChange {φ : LHom σ τ} (hφ : φ.IsAdmissible) :
    (φ.baseChange E').IsAdmissible := isAdmissible_iff.mpr fun w ↦ by
  have h := φ.pointHom_baseChange_apply E' (inr w)
  rw [LGroup.baseChange_inr] at h
  rw [h]
  exact (hφ.isSemisimple_pointHom_inr w).baseChange

end Field

end TauCeti.Langlands.LHom
