/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.ConjClass
import TauCeti.GroupTheory.OrderOfElement.Cauchy

/-!
# L-homomorphisms and isomorphisms of L-groups

Let a topological group `W` act on affine groups `G₁`, `G₁'`, `G₂` and `G₂'`, and let `G₁ ≅ G₁'` and
`G₂ ≅ G₂'` be equivariant isomorphisms. They induce isomorphisms of the L-groups `Gᵢ(E) ⋊ W` and
`Gᵢ'(E) ⋊ W` over `W`. This file transports L-homomorphisms from `G₁(E) ⋊ W` to `G₂(E) ⋊ W` along
these isomorphisms, and shows that all notions for L-homomorphisms are compatible with the
transport: identity and composition, conjugation by points of the target, pull-back, base change,
admissibility, and the map on conjugacy classes.

The L-group of a reductive group is defined only up to such isomorphisms, since it depends on the
choice of a pinned dual group. So these compatibilities are needed to speak of L-homomorphisms
between the L-groups of two reductive groups.

The second topic is the dependence of a pull-back on the homomorphism `ι : W' → W`. If `ι` is
replaced by its conjugate by an element `u` of `W`, then `u` gives isomorphisms of the L-groups over
`W'`, and the two pull-backs of `(f, a)` correspond under these isomorphisms up to conjugation by
`a(u)`. For a place of a number field, the map from the local to the global Weil group depends on an
embedding of algebraic closures, and it is unique up to conjugation. So the restriction of an
L-homomorphism to the place is well defined up to equivalence.

## Main definitions

* `TauCeti.Langlands.LHom.congr`: transport of L-homomorphisms along equivariant isomorphisms of
  the source and the target.

## Main results

* `TauCeti.Langlands.LHom.pointHom_congr_apply`: the point homomorphism of the transport.
* `TauCeti.Langlands.LHom.congr_comp`, `TauCeti.Langlands.LHom.congr_smul`,
  `TauCeti.Langlands.LHom.comap_congr` and `TauCeti.Langlands.LHom.baseChange_congr`: compatibility
  with composition, conjugation, pull-back and base change.
* `TauCeti.Langlands.LHom.isAdmissible_congr_iff`: transport preserves admissibility.
* `TauCeti.Langlands.LHom.comap_eq_smul_congr_comap`: the pull-backs along two conjugate
  homomorphisms.

## References

* A. Borel, *Automorphic L-functions*, §§2 and 15.1.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

open scoped TensorProduct

namespace TauCeti.Langlands.LHom

universe u

section Congr

variable {E : Type u} [CommRing E] [TopologicalSpace E]
  {A A' A'' B B' B'' C C' : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut A} {σ' : W →* Aut A'} {σ'' : W →* Aut A''} {τ : W →* Aut B} {τ' : W →* Aut B'}
  {τ'' : W →* Aut B''} {υ : W →* Aut C} {υ' : W →* Aut C'}
  (e : A ≅ A') (he : ∀ w, (σ w).asIso.hom ≫ e.hom = e.hom ≫ (σ' w).asIso.hom)
  (d : B ≅ B') (hd : ∀ w, (τ w).asIso.hom ≫ d.hom = d.hom ≫ (τ' w).asIso.hom)
  (c : C ≅ C') (hc : ∀ w, (υ w).asIso.hom ≫ c.hom = c.hom ≫ (υ' w).asIso.hom)

omit [TopologicalSpace E] in
/-- On points, an isomorphism of affine groups cancels with its inverse. -/
private theorem mapDomain_inv_mapDomain_hom (x : WithConv (B' →ₐ[E] E)) :
    BialgHom.mapDomain d.inv.hom (BialgHom.mapDomain d.hom.hom x) = x := by
  ext a
  simp

/-- The transport of an L-homomorphism `φ` along two equivariant homomorphisms: if `f` and `g` are
equivariant, this is the composite `g ∘ φ ∘ f`. It is defined without a topological assumption on
the ring, which composition in general needs. -/
private def transport (φ : LHom σ τ) (f : A ⟶ A')
    (hf : ∀ w, (σ w).asIso.hom ≫ f = f ≫ (σ' w).asIso.hom) (g : B' ⟶ B)
    (hg : ∀ w, (τ' w).asIso.hom ≫ g = g ≫ (τ w).asIso.hom) : LHom σ' τ' where
  hom := g ≫ φ.hom ≫ f
  cocycle := φ.cocycle.map
    (BialgHom.mapDomain g.hom : WithConv (B →ₐ[E] E) →* WithConv (B' →ₐ[E] E))
    fun w ↦ CommHopfAlgCat.mapDomain_pointsAction g (hg w)
  continuous_cocycle :=
    CrossedCocycle.continuous_map _ φ.continuous_cocycle (BialgHom.continuous_mapDomain _)
  cocycle_smul w := by
    have hf' := hf w⁻¹
    have hg' := hg w⁻¹
    rw [map_inv, map_inv] at hf' hg'
    rw [CrossedCocycle.map_apply, reassoc_of% hg', ← CommHopfAlgCat.Hom.comp_smul,
      ← Category.assoc (((τ w)⁻¹).asIso.hom), ← CommHopfAlgCat.Hom.smul_comp, φ.cocycle_smul]
    simp only [Category.assoc, hf']

/-- **Transport of L-homomorphisms.** Equivariant isomorphisms `G₁ ≅ G₁'` and `G₂ ≅ G₂'` of affine
groups give a bijection between the L-homomorphisms from `G₁(E) ⋊ W` to `G₂(E) ⋊ W` and those from
`G₁'(E) ⋊ W` to `G₂'(E) ⋊ W`. As in `TauCeti.Langlands.LGroup.congr`, the isomorphisms are given on
coordinate rings. -/
def congr : LHom σ τ ≃ LHom σ' τ' where
  toFun φ := transport φ e.hom he d.inv fun w ↦ (CommSq.mk (hd w).symm).horiz_inv.w.symm
  invFun φ := transport φ e.inv (fun w ↦ (CommSq.mk (he w).symm).horiz_inv.w.symm) d.hom hd
  left_inv φ := LHom.ext (by simp [transport]) <| CrossedCocycle.ext fun w ↦ by
    simp only [transport, CrossedCocycle.map_apply]
    exact mapDomain_inv_mapDomain_hom d.symm _
  right_inv φ := LHom.ext (by simp [transport]) <| CrossedCocycle.ext fun w ↦ by
    simp only [transport, CrossedCocycle.map_apply]
    exact mapDomain_inv_mapDomain_hom d _

@[simp]
theorem congr_hom (φ : LHom σ τ) : (congr e he d hd φ).hom = d.inv ≫ φ.hom ≫ e.hom :=
  (rfl)

@[simp]
theorem congr_cocycle_apply (φ : LHom σ τ) (w : W) :
    (congr e he d hd φ).cocycle w = BialgHom.mapDomain d.inv.hom (φ.cocycle w) :=
  CrossedCocycle.map_apply ..

/-- **Transport does not change ramification**: the crossed cocycles of an L-homomorphism and of its
transport are trivial on the same elements of `W`. -/
@[simp]
theorem ker_congr_cocycle (φ : LHom σ τ) :
    (congr e he d hd φ).cocycle.ker = φ.cocycle.ker := by
  ext w
  rw [CrossedCocycle.mem_ker, CrossedCocycle.mem_ker, congr_cocycle_apply]
  exact (Function.LeftInverse.injective (mapDomain_inv_mapDomain_hom d.symm)).eq_iff' (map_one _)

/-- The identities of both groups give the identity. -/
@[simp]
theorem congr_refl :
    congr (.refl A) (fun _ ↦ by simp) (.refl B) (fun _ ↦ by simp) = .refl (LHom σ τ) :=
  Equiv.ext fun φ ↦ LHom.ext (by simp) <| CrossedCocycle.ext fun w ↦ by
    simp [-BialgHom.mapDomain_apply]

/-- The inverse of the transport is the transport along the inverse isomorphisms. This is not a simp
lemma, because it would prevent the cancellation of the transport with its inverse. -/
theorem congr_symm : (congr e he d hd).symm = congr e.symm
    (fun w ↦ (CommSq.mk (he w).symm).horiz_inv.w.symm) d.symm
    (fun w ↦ (CommSq.mk (hd w).symm).horiz_inv.w.symm) :=
  Equiv.ext fun φ ↦ (Equiv.symm_apply_eq _).mpr <| LHom.ext (by simp) <|
    CrossedCocycle.ext fun w ↦ by
      rw [congr_cocycle_apply, congr_cocycle_apply]
      exact (mapDomain_inv_mapDomain_hom d _).symm

/-- Transports compose. -/
@[simp]
theorem congr_trans (e' : A' ≅ A'') (he' : ∀ w, (σ' w).asIso.hom ≫ e'.hom =
    e'.hom ≫ (σ'' w).asIso.hom) (d' : B' ≅ B'')
    (hd' : ∀ w, (τ' w).asIso.hom ≫ d'.hom = d'.hom ≫ (τ'' w).asIso.hom) :
    (congr e he d hd).trans (congr e' he' d' hd') =
      congr (e ≪≫ e') (fun w ↦ by simp [reassoc_of% (he w), he']) (d ≪≫ d')
        (fun w ↦ by simp [reassoc_of% (hd w), hd']) :=
  Equiv.ext fun φ ↦ LHom.ext (by simp) <| CrossedCocycle.ext fun w ↦ by
    simp [-BialgHom.mapDomain_apply, BialgHom.mapDomain_comp]

/-- The transport of an equivariant homomorphism of affine groups. -/
@[simp]
theorem congr_ofEquivariant (f : B ⟶ A) (hf : ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom) :
    congr e he d hd (ofEquivariant f hf) = ofEquivariant (d.inv ≫ f ≫ e.hom) (fun w ↦ by
      simp [Iso.eq_inv_comp, ← reassoc_of% (hd w), reassoc_of% (hf w), he]) :=
  LHom.ext (by simp) <| CrossedCocycle.ext fun w ↦ by simp [-BialgHom.mapDomain_apply]

/-- The transport of the identity is the identity. -/
@[simp]
theorem congr_id : congr e he e he (LHom.id σ) = LHom.id σ' :=
  LHom.ext (by simp) <| CrossedCocycle.ext fun w ↦ by simp [-BialgHom.mapDomain_apply]

/-- The transport of the L-homomorphism `(1, a)` of a crossed cocycle. -/
@[simp]
theorem congr_ofCocycle (a : CrossedCocycle (pointsAction τ E)) (ha : Continuous a) :
    congr e he d hd (ofCocycle σ a ha) = ofCocycle σ'
      (a.map (BialgHom.mapDomain d.inv.hom : WithConv (B →ₐ[E] E) →* WithConv (B' →ₐ[E] E))
        fun w ↦ CommHopfAlgCat.mapDomain_pointsAction d.inv
          (CommSq.mk (hd w).symm).horiz_inv.w.symm)
      (CrossedCocycle.continuous_map _ ha (BialgHom.continuous_mapDomain _)) := by
  refine LHom.ext (_root_.CommHopfAlgCat.hom_ext ?_) (CrossedCocycle.ext fun w ↦ ?_)
  · rw [congr_hom, ofCocycle_hom, ofCocycle_hom, _root_.CommHopfAlgCat.hom_comp,
      _root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_ofHom,
      _root_.CommHopfAlgCat.hom_ofHom, BialgHom.comp_unitBialgHom_comp_counitBialgHom,
      BialgHom.unitBialgHom_comp_counitBialgHom_comp]
  · simp [-BialgHom.mapDomain_apply]

/-- **Transport is compatible with pull-back** along a continuous homomorphism `W' → W`, for example
with inflation from the Galois form to the Weil form and with restriction to a place. -/
@[simp]
theorem comap_congr {W' : Type*} [Group W'] [TopologicalSpace W'] (φ : LHom σ τ) (ι : W' →ₜ* W) :
    (congr e he d hd φ).comap ι =
      congr e (fun w ↦ by simpa using he (ι w)) d (fun w ↦ by simpa using hd (ι w)) (φ.comap ι) :=
  LHom.ext (by rw [comap_hom, congr_hom, congr_hom, comap_hom]) <| CrossedCocycle.ext fun w ↦ by
    rw [comap_cocycle_apply, congr_cocycle_apply, congr_cocycle_apply]
    exact congrArg _ (comap_cocycle_apply ..).symm

section BaseChange

variable (E' : Type u) [CommRing E'] [TopologicalSpace E'] [Algebra E E'] {φ : LHom σ τ}

omit [TopologicalSpace E'] in
/-- The base change of the crossed cocycle of the transport is the image of that of the original
L-homomorphism. -/
private theorem pointsBaseChange_congr_cocycle_apply (w : W) :
    AlgHom.pointsBaseChange E' ((congr e he d hd φ).cocycle w) =
      BialgHom.mapDomain (baseChangeMap (K := E') d.inv).hom
        (AlgHom.pointsBaseChange E' (φ.cocycle w)) := by
  rw [congr_cocycle_apply, hom_baseChangeMap, BialgHom.mapDomain_pointsBaseChange]

/-- If the base change of the crossed cocycle of an L-homomorphism is continuous, then so is that of
the crossed cocycle of its transport. -/
theorem continuous_pointsBaseChange_congr_cocycle
    (h : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)) :
    Continuous fun w ↦ AlgHom.pointsBaseChange E' ((congr e he d hd φ).cocycle w) :=
  ((BialgHom.continuous_mapDomain _).comp h).congr fun w ↦
    (pointsBaseChange_congr_cocycle_apply e he d hd E' w).symm

/-- **Transport is compatible with base change**: the base change of the transport is the transport
of the base change along the base changes of the isomorphisms. -/
theorem baseChange_congr (h : Continuous fun w ↦ AlgHom.pointsBaseChange E' (φ.cocycle w)) :
    LHom.baseChange E' (congr e he d hd φ)
        (continuous_pointsBaseChange_congr_cocycle e he d hd E' h) =
      -- The base changes of the coordinate rings are given, because unification does not find them.
      congr (A := .of E' (E' ⊗[E] A)) (A' := .of E' (E' ⊗[E] A')) (B := .of E' (E' ⊗[E] B))
        (B' := .of E' (E' ⊗[E] B')) ((baseChangeFunctor (K := E')).mapIso e)
        (fun w ↦ by exact baseChangeAction_comp_baseChangeMap (he w))
        ((baseChangeFunctor (K := E')).mapIso d)
        (fun w ↦ by exact baseChangeAction_comp_baseChangeMap (hd w)) (φ.baseChange E' h) := by
  refine LHom.ext ?_ (CrossedCocycle.ext fun w ↦ ?_)
  · rw [baseChange_hom, congr_hom, congr_hom, baseChange_hom, baseChangeMap_comp,
      baseChangeMap_comp, Functor.mapIso_hom, Functor.mapIso_inv, baseChangeFunctor_map,
      baseChangeFunctor_map]
  · rw [baseChange_cocycle_apply, pointsBaseChange_congr_cocycle_apply, congr_cocycle_apply,
      baseChange_cocycle_apply, Functor.mapIso_inv, baseChangeFunctor_map]

end BaseChange

section IsTopologicalSemiring

variable [IsTopologicalSemiring E]

/-- The transport is the composite with the L-homomorphisms of the equivariant isomorphisms. -/
theorem congr_apply_eq_comp (φ : LHom σ τ) :
    congr e he d hd φ =
      ((ofEquivariant d.inv fun w ↦ (CommSq.mk (hd w).symm).horiz_inv.w.symm).comp φ).comp
        (ofEquivariant e.hom he) :=
  LHom.ext (by simp) <| CrossedCocycle.ext fun w ↦ by simp [-BialgHom.mapDomain_apply]

/-- **The point homomorphism of the transport** corresponds to the original one under the
isomorphisms of L-groups. -/
@[simp]
theorem pointHom_congr_apply (φ : LHom σ τ) (x : LGroup σ E) :
    (congr e he d hd φ).pointHom (LGroup.map e.inv (.id W)
        (fun w ↦ (CommSq.mk (he w).symm).horiz_inv.w.symm) E x) =
      LGroup.map d.inv (.id W) (fun w ↦ (CommSq.mk (hd w).symm).horiz_inv.w.symm) E
        (φ.pointHom x) := by
  rw [← pointHom_ofEquivariant_apply, ← pointHom_ofEquivariant_apply,
    ← ContinuousMonoidHom.comp_toFun, ← ContinuousMonoidHom.comp_toFun, ← pointHom_comp,
    ← pointHom_comp]
  refine DFunLike.congr_fun (congrArg _ ?_) x
  exact LHom.ext (by simp) (CrossedCocycle.ext fun w ↦ by simp [-BialgHom.mapDomain_apply])

/-- **Transport is compatible with composition.** -/
theorem congr_comp (ψ : LHom τ υ) (φ : LHom σ τ) :
    congr e he c hc (ψ.comp φ) = (congr d hd c hc ψ).comp (congr e he d hd φ) :=
  LHom.ext (by simp) <| CrossedCocycle.ext fun w ↦ by
    simp [-BialgHom.mapDomain_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
      ← _root_.CommHopfAlgCat.hom_comp]

/-- The map on conjugacy classes of the transport corresponds to the original one under the
isomorphisms of L-groups. -/
@[simp]
theorem mapConjClass_congr (φ : LHom σ τ) (x : LGroup.ConjClass σ E) :
    (congr e he d hd φ).mapConjClass (InlConjClasses.map (LGroup.map e.inv (.id W)
        (fun w ↦ (CommSq.mk (he w).symm).horiz_inv.w.symm) E) (fun _ ↦ by simp) x) =
      InlConjClasses.map (LGroup.map d.inv (.id W)
        (fun w ↦ (CommSq.mk (hd w).symm).horiz_inv.w.symm) E) (fun _ ↦ by simp)
          (φ.mapConjClass x) := by
  induction x using InlConjClasses.ind with
  | h x => simp only [mapConjClass_mk, InlConjClasses.map_mk, pointHom_congr_apply]

section Conj

variable [SeparatelyContinuousMul (LGroup τ E)] [SeparatelyContinuousMul (LGroup τ' E)]

/-- **Transport is compatible with conjugation** by points of the target. -/
@[simp]
theorem congr_smul (g : WithConv (B →ₐ[E] E)) (φ : LHom σ τ) :
    congr e he d hd (g • φ) = BialgHom.mapDomain d.inv.hom g • congr e he d hd φ := by
  refine LHom.ext ?_ (CrossedCocycle.ext fun w ↦ ?_)
  · rw [smul_hom, congr_hom, congr_hom, smul_hom, CommHopfAlgCat.Hom.smul_comp,
      CommHopfAlgCat.Hom.comp_smul]
  · rw [congr_cocycle_apply, smul_cocycle, smul_cocycle, CrossedCocycle.smul_apply,
      CrossedCocycle.smul_apply, congr_cocycle_apply, map_mul, map_mul, map_inv,
      CommHopfAlgCat.mapDomain_pointsAction d.inv (CommSq.mk (hd w).symm).horiz_inv.w.symm]

/-- **Transport preserves and detects equivalence of L-homomorphisms**, so it induces a bijection of
equivalence classes. -/
@[simp]
theorem congr_mem_orbit_iff {φ ψ : LHom σ τ} :
    congr e he d hd φ ∈ MulAction.orbit (WithConv (B' →ₐ[E] E)) (congr e he d hd ψ) ↔
      φ ∈ MulAction.orbit (WithConv (B →ₐ[E] E)) ψ := by
  simp only [MulAction.mem_orbit_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨BialgHom.mapDomain d.hom.hom g, (congr e he d hd).injective ?_⟩,
    fun ⟨g, hg⟩ ↦ ⟨BialgHom.mapDomain d.inv.hom g, by rw [← congr_smul, hg]⟩⟩
  rw [congr_smul, mapDomain_inv_mapDomain_hom, hg]

end Conj

end IsTopologicalSemiring

end Congr

section Admissible

variable {E : Type u} [Field E] [CharZero E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A A' B B' : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut A} {σ' : W →* Aut A'} {τ : W →* Aut B} {τ' : W →* Aut B'}

/-- **Transport preserves and detects admissible L-homomorphisms.** -/
@[simp]
theorem isAdmissible_congr_iff [Finite τ.range] [Finite τ'.range] (e : A ≅ A')
    (he : ∀ w, (σ w).asIso.hom ≫ e.hom = e.hom ≫ (σ' w).asIso.hom) (d : B ≅ B')
    (hd : ∀ w, (τ w).asIso.hom ≫ d.hom = d.hom ≫ (τ' w).asIso.hom) (φ : LHom σ τ) :
    (congr e he d hd φ).IsAdmissible ↔ φ.IsAdmissible := by
  rw [isAdmissible_iff, isAdmissible_iff]
  refine forall_congr' fun w ↦ ?_
  have h := pointHom_congr_apply e he d hd φ (inr w)
  rw [LGroup.map_inr, MonoidHom.id_apply] at h
  rw [h]
  exact LGroup.isSemisimple_map_iff_of_surjective _
    (ConcreteCategory.bijective_of_isIso d.inv).surjective
    (τ'.range.natCast_orderOf_ne_zero ⟨_, rfl⟩ (NeZero.ne _))

end Admissible

section ConjComap

variable {E : Type u} [CommRing E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B : _root_.CommHopfAlgCat.{u} E} {W W' : Type*} [Group W] [TopologicalSpace W]
  [Group W'] [TopologicalSpace W'] {σ : W →* Aut A} {τ : W →* Aut B}

/-- **Pull-backs along conjugate homomorphisms.** Let `ι` and `ι'` be homomorphisms `W' → W` with
`ι' w = u (ι w) u⁻¹`. The actions of `u` on the two groups are equivariant isomorphisms between the
actions of `W'` through `ι` and through `ι'`. If the pull-back of `(f, a)` along `ι` is transported
along them and conjugated by `a(u)`, the result is the pull-back along `ι'`. -/
theorem comap_eq_smul_congr_comap {ι ι' : W' →ₜ* W}
    [SeparatelyContinuousMul (LGroup (τ.comp (ι' : W' →* W)) E)] {u : W}
    (hι : ∀ w, ι' w = u * ι w * u⁻¹) (φ : LHom σ τ) :
    φ.comap ι' = φ.cocycle u • congr (σ u).asIso (fun w ↦ by simp [hι]) (τ u).asIso
      (fun w ↦ by simp [hι]) (φ.comap ι) := by
  refine LHom.ext ?_ (CrossedCocycle.ext fun w ↦ ?_)
  · have h := φ.cocycle_smul u
    rw [smul_hom, congr_hom, comap_hom, comap_hom, ← Category.assoc, ← CommHopfAlgCat.Hom.smul_comp]
    have h' : (τ u)⁻¹.asIso.hom = (τ u).asIso.inv := by simp
    rw [← h', h]
    simp
  · have h : ι' w * u = u * ι w := by rw [hι, inv_mul_cancel_right]
    rw [smul_cocycle, CrossedCocycle.smul_apply, congr_cocycle_apply, comap_cocycle_apply,
      comap_cocycle_apply, eq_mul_inv_iff_mul_eq, pointsAction_comp]
    have h₁ := φ.cocycle.apply_mul (ι' w) u
    rw [h, φ.cocycle.apply_mul, pointsAction_apply _ u] at h₁
    simpa using h₁.symm

end ConjComap

end TauCeti.Langlands.LHom
