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

Let `E` be a topological ring and `E'` an `E`-algebra with a topology. An L-homomorphism `(f, a)`
over `E` gives the L-homomorphism `(f_{E'}, a_{E'})` over `E'`, where `f_{E'}` is the base change of
`f` and `a_{E'}` is `a` followed by the map `G(E) → G(E')` on points, provided that `a_{E'}` is
continuous. There are two main cases.

* `E'` is a topological ring and the map `E → E'` is continuous, for example for an extension of
  topological fields.
* The crossed cocycle `a` is locally constant. Then the map `E → E'` need not be continuous. For
  example it can be an isomorphism of fields from `ℂ` to an algebraic closure of `ℚ_ℓ`, which is
  never continuous. Along it, L-homomorphisms with complex coefficients and locally constant
  crossed cocycle give L-homomorphisms with `ℓ`-adic coefficients.

The point homomorphism of the base change extends that of `(f, a)`. Base change is compatible with
identities, composition, conjugation and pull-back, and it preserves and detects admissible
L-homomorphisms if the target group is of finite type and `E` and `E'` are fields of characteristic
zero. Along an isomorphism `E → E'` it also detects equivalence.

## Main definitions

* `TauCeti.Langlands.LHom.baseChange`: the base change of an L-homomorphism.

## Main results

* `TauCeti.Langlands.LHom.continuous_pointsBaseChange_cocycle_of_isLocallyConstant`: the base change
  exists if the crossed cocycle is locally constant.
* `TauCeti.Langlands.LHom.pointHom_baseChange_apply`: the point homomorphism of the base change
  extends the point homomorphism.
* `TauCeti.Langlands.LHom.baseChange_comp`, `TauCeti.Langlands.LHom.baseChange_smul` and
  `TauCeti.Langlands.LHom.baseChange_comap`: compatibility with composition, conjugation and
  pull-back.
* `TauCeti.Langlands.LHom.baseChange_inj`: base change along an injective map is injective, if
  the source is flat.
* `TauCeti.Langlands.LHom.baseChange_cocycle_apply_eq_one_iff` and
  `TauCeti.Langlands.LHom.isLocallyConstant_baseChange_cocycle_iff`: base change along an injective
  map preserves and detects the vanishing of the crossed cocycle at an element, and its local
  constancy.
* `TauCeti.Langlands.LHom.baseChange_mem_orbit_iff`: base change along an isomorphism preserves and
  detects equivalence.
* `TauCeti.Langlands.LHom.IsAdmissible.baseChange` and
  `TauCeti.Langlands.LHom.isAdmissible_baseChange_iff`: base change preserves and detects
  admissibility, if the target group is of finite type and `E` and `E'` are fields of characteristic
  zero.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.Langlands.LHom

universe u

section CommRing

variable {E : Type u} [CommRing E] [TopologicalSpace E] {A B C : _root_.CommHopfAlgCat.{u} E}
  {W : Type*} [Group W] [TopologicalSpace W] {σ : W →* Aut A} {τ : W →* Aut B} {υ : W →* Aut C}
  (E' : Type u) [CommRing E'] [TopologicalSpace E'] [Algebra E E']

/-- If `E'` is a topological semiring and the map `E → E'` is continuous, then the base change to
`E'` of the crossed cocycle of an L-homomorphism is continuous. This is the default argument of
`TauCeti.Langlands.LHom.baseChange`. -/
@[simp]
theorem continuous_pointsBaseChange_cocycle [ContinuousSMul E E'] [IsTopologicalSemiring E']
    (φ : LHom σ τ) : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w) :=
  AlgHom.continuous_pointsBaseChange.comp φ.continuous_cocycle

/-- If the crossed cocycle of an L-homomorphism is locally constant, then its base change to `E'` is
continuous, even if the map `E → E'` is not. -/
theorem continuous_pointsBaseChange_cocycle_of_isLocallyConstant {φ : LHom σ τ}
    (hφ : IsLocallyConstant φ.cocycle) :
    Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w) :=
  (hφ.comp (AlgHom.pointsBaseChange E')).continuous

/-- **The base change** `(f_{E'}, a_{E'})` of an L-homomorphism `(f, a)` to an algebra `E'` over `E`
with a topology, provided that `a_{E'}` is continuous. This is automatic if `E'` is a topological
semiring and `E → E'` is continuous. It also holds if `a` is locally constant, by
`TauCeti.Langlands.LHom.continuous_pointsBaseChange_cocycle_of_isLocallyConstant`. -/
def baseChange (φ : LHom σ τ)
    (h : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w) := by
      exact TauCeti.Langlands.LHom.continuous_pointsBaseChange_cocycle _ _) :
    LHom (baseChangeAction E' σ) (baseChangeAction E' τ) where
  hom := baseChangeMap (K := E') φ.hom
  cocycle := φ.cocycle.map (AlgHom.pointsBaseChange E') (pointsBaseChange_pointsAction τ)
  continuous_cocycle := h.congr fun w ↦ (CrossedCocycle.map_apply _ _ _ w).symm
  cocycle_smul w := by
    rw [CrossedCocycle.map_apply, ← map_inv, ← map_inv, baseChangeAction_asIso_hom,
      baseChangeAction_asIso_hom, map_inv, map_inv, ← baseChangeMap_comp, ← baseChangeMap_comp,
      ← φ.cocycle_smul, baseChangeMap_smul, CommHopfAlgCat.smul_hom_def]

@[simp]
theorem baseChange_hom (φ : LHom σ τ)
    {h : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)} :
    (φ.baseChange E' h).hom = baseChangeMap (K := E') φ.hom :=
  (rfl)

-- `simp` indexes the type of the points of a base change differently in a lemma and in a goal.
-- Without `no_index` on this type, here and in `isLocallyConstant_baseChange_cocycle_iff`, it never
-- applies the lemma.
@[simp]
theorem baseChange_cocycle_apply (φ : LHom σ τ)
    {h : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)} (w : W) :
    DFunLike.coe (F := no_index _) (φ.baseChange E' h).cocycle w =
      AlgHom.pointsBaseChange E' (φ.cocycle w) :=
  CrossedCocycle.map_apply _ (pointsBaseChange_pointsAction τ) φ.cocycle w

/-- The base change of the identity is the identity. -/
@[simp]
theorem baseChange_id
    {h : Continuous fun w ↦ AlgHom.pointsBaseChange E' ((LHom.id σ).cocycle w)} :
    (LHom.id σ).baseChange E' h = LHom.id (baseChangeAction E' σ) := by
  refine LHom.ext ?_ (CrossedCocycle.ext fun w ↦ ?_)
  · rw [baseChange_hom, id_hom, id_hom, baseChangeMap_id]
  · rw [baseChange_cocycle_apply, id_cocycle, id_cocycle, CrossedCocycle.one_apply,
      CrossedCocycle.one_apply, map_one]

/-- The base change of an equivariant homomorphism, as L-homomorphisms. -/
@[simp]
theorem baseChange_ofEquivariant (f : B ⟶ A)
    (hf : ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom)
    {h : Continuous fun w ↦ AlgHom.pointsBaseChange E' ((ofEquivariant f hf).cocycle w)} :
    (ofEquivariant f hf).baseChange E' h = ofEquivariant (baseChangeMap (K := E') f)
      (fun w ↦ baseChangeAction_comp_baseChangeMap (hf w)) :=
  LHom.ext (by rw [baseChange_hom, ofEquivariant_hom, ofEquivariant_hom]) <|
    CrossedCocycle.ext fun w ↦ by
      rw [baseChange_cocycle_apply, ofEquivariant_cocycle, ofEquivariant_cocycle,
        CrossedCocycle.one_apply, CrossedCocycle.one_apply, map_one]

/-- The base change of the L-homomorphism of a crossed cocycle is given by the base change of the
values. -/
@[simp]
theorem baseChange_ofCocycle (a : CrossedCocycle (pointsAction τ E)) (ha : Continuous a)
    {h : Continuous fun w ↦ AlgHom.pointsBaseChange E' ((ofCocycle σ a ha).cocycle w)} :
    (ofCocycle σ a ha).baseChange E' h = ofCocycle (baseChangeAction E' σ)
      (a.map (AlgHom.pointsBaseChange E') (pointsBaseChange_pointsAction τ))
      (h.congr fun w ↦ by rw [ofCocycle_cocycle, CrossedCocycle.map_apply]) :=
  LHom.ext (by rw [baseChange_hom, ofCocycle_hom, ofCocycle_hom, baseChangeMap_unit_comp_counit]) <|
    CrossedCocycle.ext fun w ↦ by
      refine (baseChange_cocycle_apply ..).trans ?_
      simp only [ofCocycle_cocycle, CrossedCocycle.map_apply]

/-- L-homomorphisms are equal exactly when their base changes are, if the maps `E → E'` and
`A → E' ⊗ A` are injective. The second condition holds if `A` is flat, as in
`TauCeti.Langlands.LHom.baseChange_inj`, and if `E → E'` is bijective. -/
theorem baseChange_inj_of_injective_includeRight [FaithfulSMul E E']
    (hA : Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[E] E' ⊗[E] A))
    {φ ψ : LHom σ τ} {hφ : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)}
    {hψ : Continuous fun w ↦ AlgHom.pointsBaseChange E' (ψ.cocycle w)} :
    φ.baseChange E' hφ = ψ.baseChange E' hψ ↔ φ = ψ := by
  refine ⟨fun h ↦ LHom.ext ?_ <| CrossedCocycle.ext fun w ↦
    AlgHom.pointsBaseChange_injective E' ?_, by rintro rfl; rfl⟩
  · refine baseChangeMap_injective_hom_of_injective_includeRight hA ?_
    rw [← baseChange_hom E' φ (h := hφ), h, baseChange_hom]
  · rw [← baseChange_cocycle_apply E' φ (h := hφ), h, baseChange_cocycle_apply]

/-- **Base change is injective** along an injective map `E → E'`, if the source is flat over `E`. So
an L-homomorphism is determined by its base change along an extension of fields. -/
@[simp]
theorem baseChange_inj [FaithfulSMul E E'] [Module.Flat E A] {φ ψ : LHom σ τ}
    {hφ : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)}
    {hψ : Continuous fun w ↦ AlgHom.pointsBaseChange E' (ψ.cocycle w)} :
    φ.baseChange E' hφ = ψ.baseChange E' hψ ↔ φ = ψ :=
  baseChange_inj_of_injective_includeRight E'
    (Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective E E'))

/-- **Base change along an injective map does not change ramification.** The crossed cocycle of the
base change is trivial at `w` exactly when the original one is. For `w` in the inertia group of a
place this compares the conditions that the two L-homomorphisms are unramified there. -/
theorem baseChange_cocycle_apply_eq_one_iff [FaithfulSMul E E'] {φ : LHom σ τ}
    {h : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)} {w : W} :
    (φ.baseChange E' h).cocycle w = 1 ↔ φ.cocycle w = 1 := by
  rw [baseChange_cocycle_apply, AlgHom.pointsBaseChange_eq_one_iff]

/-- Base change along an injective map preserves and detects locally constant crossed cocycles. -/
@[simp]
theorem isLocallyConstant_baseChange_cocycle_iff [FaithfulSMul E E'] {φ : LHom σ τ}
    {h : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)} :
    IsLocallyConstant (Y := no_index _) (no_index ⇑(φ.baseChange E' h).cocycle) ↔
      IsLocallyConstant φ.cocycle := by
  have heq : ⇑(φ.baseChange E' h).cocycle = AlgHom.pointsBaseChange E' ∘ φ.cocycle :=
    funext fun w ↦ φ.baseChange_cocycle_apply E' w
  rw [heq]
  exact ⟨fun hc ↦ hc.desc _ _ (AlgHom.pointsBaseChange_injective E'), fun hc ↦ hc.comp _⟩

/-- Base change is compatible with pull-back. -/
-- The other direction would leave the continuity hypotheses undetermined for `simp`.
@[simp ←]
theorem baseChange_comap {W' : Type*} [Group W'] [TopologicalSpace W'] (φ : LHom σ τ)
    (ι : W' →ₜ* W) (h : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)) :
    (φ.comap ι).baseChange E' ((h.comp ι.continuous_toFun).congr fun w ↦
      congrArg (AlgHom.pointsBaseChange E') (φ.comap_cocycle_apply ι w).symm) =
        (φ.baseChange E' h).comap ι :=
  LHom.ext (by rw [baseChange_hom, comap_hom, comap_hom, baseChange_hom]) <|
    CrossedCocycle.ext fun w ↦ by
    rw [baseChange_cocycle_apply, comap_cocycle_apply, comap_cocycle_apply,
      baseChange_cocycle_apply]

section IsTopologicalSemiring

variable [IsTopologicalSemiring E] [IsTopologicalSemiring E']

/-- The point homomorphism of the base change extends the point homomorphism. -/
@[simp]
theorem pointHom_baseChange_apply (φ : LHom σ τ)
    {h : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)} (x : LGroup σ E) :
    (φ.baseChange E' h).pointHom (LGroup.baseChange σ E' x) =
      LGroup.baseChange τ E' (φ.pointHom x) :=
  SemidirectProduct.ext (by
    rw [pointHom_left, LGroup.baseChange_left, LGroup.baseChange_right, LGroup.baseChange_left,
      baseChange_hom, hom_baseChangeMap, BialgHom.mapDomain_pointsBaseChange, pointHom_left,
      map_mul, baseChange_cocycle_apply]) (by simp)

/-- The value of the point homomorphism of the base change at `(1, w)`. -/
private theorem pointHom_baseChange_inr {φ : LHom σ τ}
    {h : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)} (w : W) :
    (φ.baseChange E' h).pointHom (inr w) = LGroup.baseChange τ E' (φ.pointHom (inr w)) := by
  rw [← pointHom_baseChange_apply, LGroup.baseChange_inr]

/-- The crossed cocycle of a composite of base changes is the base change of that of the
composite. -/
private theorem comp_baseChange_cocycle_apply {ψ : LHom τ υ} {φ : LHom σ τ}
    (hψ : Continuous fun w ↦ AlgHom.pointsBaseChange E' (ψ.cocycle w))
    (hφ : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)) (w : W) :
    ((ψ.baseChange E' hψ).comp (φ.baseChange E' hφ)).cocycle w =
      AlgHom.pointsBaseChange E' ((ψ.comp φ).cocycle w) := by
  rw [comp_cocycle_apply, comp_cocycle_apply, map_mul, baseChange_hom, hom_baseChangeMap,
    baseChange_cocycle_apply, baseChange_cocycle_apply, BialgHom.mapDomain_pointsBaseChange]

/-- If the base changes of the crossed cocycles of `ψ` and `φ` are continuous, then so is that of
the crossed cocycle of `ψ ∘ φ`. -/
theorem continuous_pointsBaseChange_comp_cocycle {ψ : LHom τ υ} {φ : LHom σ τ}
    (hψ : Continuous fun w ↦ AlgHom.pointsBaseChange E' (ψ.cocycle w))
    (hφ : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)) :
    Continuous fun w ↦ AlgHom.pointsBaseChange E' ((ψ.comp φ).cocycle w) :=
  ((ψ.baseChange E' hψ).comp (φ.baseChange E' hφ)).continuous_cocycle.congr
    (comp_baseChange_cocycle_apply E' hψ hφ)

/-- Base change is compatible with composition. -/
-- The other direction would leave the continuity hypotheses undetermined for `simp`.
@[simp ←]
theorem baseChange_comp (ψ : LHom τ υ) (φ : LHom σ τ)
    (hψ : Continuous fun w ↦ AlgHom.pointsBaseChange E' (ψ.cocycle w))
    (hφ : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)) :
    (ψ.comp φ).baseChange E' (continuous_pointsBaseChange_comp_cocycle E' hψ hφ) =
      (ψ.baseChange E' hψ).comp (φ.baseChange E' hφ) :=
  LHom.ext (by
      rw [baseChange_hom, comp_hom, comp_hom, baseChange_hom, baseChange_hom,
        baseChangeMap_comp]) <|
    CrossedCocycle.ext fun w ↦ by
      rw [baseChange_cocycle_apply, comp_baseChange_cocycle_apply]

section Conj

variable [SeparatelyContinuousMul (LGroup τ E)]
  [SeparatelyContinuousMul (LGroup (baseChangeAction E' τ) E')]

/-- The crossed cocycle of the conjugate of a base change is the base change of that of the
conjugate. -/
private theorem smul_baseChange_cocycle_apply (g : WithConv (B →ₐ[E] E)) {φ : LHom σ τ}
    (h : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)) (w : W) :
    (AlgHom.pointsBaseChange E' g • φ.baseChange E' h).cocycle w =
      AlgHom.pointsBaseChange E' ((g • φ).cocycle w) := by
  rw [smul_cocycle, smul_cocycle, CrossedCocycle.smul_apply, CrossedCocycle.smul_apply, map_mul,
    map_mul, map_inv, pointsBaseChange_pointsAction, baseChange_cocycle_apply]

/-- If the base change of the crossed cocycle of `φ` is continuous, then so is that of the crossed
cocycle of a conjugate of `φ`. -/
theorem continuous_pointsBaseChange_smul_cocycle (g : WithConv (B →ₐ[E] E)) {φ : LHom σ τ}
    (h : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)) :
    Continuous fun w ↦ AlgHom.pointsBaseChange E' ((g • φ).cocycle w) :=
  (AlgHom.pointsBaseChange E' g • φ.baseChange E' h).continuous_cocycle.congr
    (smul_baseChange_cocycle_apply E' g h)

/-- The base change of the conjugate by `g` is the conjugate by the base change of `g`. -/
-- The other direction would leave the continuity hypotheses undetermined for `simp`.
@[simp ←]
theorem baseChange_smul (g : WithConv (B →ₐ[E] E)) (φ : LHom σ τ)
    (h : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)) :
    (g • φ).baseChange E' (continuous_pointsBaseChange_smul_cocycle E' g h) =
      AlgHom.pointsBaseChange E' g • φ.baseChange E' h :=
  LHom.ext (by
      rw [baseChange_hom, smul_hom, smul_hom, baseChange_hom]
      -- `rw` does not see that the points of the bundled and the unbundled base change agree.
      exact (baseChangeMap_smul g φ.hom).trans (CommHopfAlgCat.smul_hom_def _ _).symm) <|
    CrossedCocycle.ext fun w ↦ by
      rw [baseChange_cocycle_apply, smul_baseChange_cocycle_apply]

/-- **Base change along an isomorphism preserves and detects equivalence** of L-homomorphisms: two
L-homomorphisms are conjugate under the points of the target exactly when their base changes are.
The isomorphism `E → E'` need not be continuous. -/
theorem baseChange_mem_orbit_iff (hE : Function.Bijective (algebraMap E E'))
    {φ ψ : LHom σ τ} {hφ : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)}
    {hψ : Continuous fun w ↦ AlgHom.pointsBaseChange E' (ψ.cocycle w)} :
    φ.baseChange E' hφ ∈ MulAction.orbit
        (WithConv (CommHopfAlgCat.baseChange (K := E') B →ₐ[E'] E')) (ψ.baseChange E' hψ) ↔
      φ ∈ MulAction.orbit (WithConv (B →ₐ[E] E)) ψ := by
  have : FaithfulSMul E E' := (faithfulSMul_iff_algebraMap_injective E E').mpr hE.1
  simp only [MulAction.mem_orbit_iff]
  refine ⟨fun ⟨g', hg'⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨AlgHom.pointsBaseChange E' g, ?_⟩⟩
  · obtain ⟨g, rfl⟩ := (AlgHom.pointsBaseChange_bijective E' hE).2 g'
    exact ⟨g, (baseChange_inj_of_injective_includeRight E'
      (Algebra.TensorProduct.includeRight_bijective hE).1).mp
        ((baseChange_smul E' g ψ hψ).trans hg')⟩
  · subst hg
    exact (baseChange_smul E' g ψ hψ).symm

end Conj

end IsTopologicalSemiring

end CommRing

section Field

variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalSemiring E] [CharZero E]
  {A B : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E B] {W : Type*} [Group W]
  [TopologicalSpace W] {σ : W →* Aut A} {τ : W →* Aut B} [Finite τ.range]
  (E' : Type u) [Field E'] [CharZero E'] [TopologicalSpace E'] [IsTopologicalSemiring E']
  [Algebra E E'] {φ : LHom σ τ}
  {h : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)}

/-- **Base change preserves and detects admissible L-homomorphisms**, if the target group is of
finite type and the fields `E` and `E'` have characteristic zero. The map `E → E'` need not be
continuous. -/
@[simp]
theorem isAdmissible_baseChange_iff : (φ.baseChange E' h).IsAdmissible ↔ φ.IsAdmissible := by
  rw [isAdmissible_iff, isAdmissible_iff]
  refine forall_congr' fun w ↦ ?_
  rw [pointHom_baseChange_inr, LGroup.isSemisimple_baseChange_iff]

/-- Base change preserves admissible L-homomorphisms, if the target group is of finite type and the
fields `E` and `E'` have characteristic zero. -/
theorem IsAdmissible.baseChange (hφ : φ.IsAdmissible) : (φ.baseChange E' h).IsAdmissible :=
  (isAdmissible_baseChange_iff E').mpr hφ

end Field

end TauCeti.Langlands.LHom
