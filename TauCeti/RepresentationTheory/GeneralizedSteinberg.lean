/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Parabolic.Basic
public import TauCeti.RepresentationTheory.Smooth.LocallyConstant

/-!
# Generalized Steinberg representations

Let `(B, N)` be a Tits system of a topological group `G`, with standard parabolic subgroups
`P_J` indexed by the sets `J` of simple reflections, and let `A` be a ring. The *generalized
Steinberg representation* `Sp_J(A)` is the quotient of the translation representation of `G` on
the locally constant functions `LC(G ⧸ P_J, A)` by the sum, over the simple reflections `s ∉ J`,
of the functions pulled back from `G ⧸ P_{J ∪ {s}}` along the projection
`G ⧸ P_J → G ⧸ P_{J ∪ {s}}`.

For `G = GL_{d+1}(K)` with `K` a non-Archimedean local field and its standard Tits system
`TauCeti.glTitsSystem K d`, the representations `Sp_J(A)` are those of Schneider–Stuhler and
Borel–Wallach: `Sp_∅(A)` is the Steinberg representation `LC(G ⧸ B, A) / Σ_s LC(G ⧸ P_s, A)`,
and for `J` the set of all simple reflections, `Sp_J(A) = A` with trivial action
(`TauCeti.TitsSystem.generalizedSteinbergUnivEquiv`). By theorems of Casselman (characteristic
`0`) and Grosse-Klönne (characteristic `p`), not proved here, for `A` a field of characteristic `0`
or `p` they are the irreducible constituents of `LC(G ⧸ B, A)`, each occurring once; through
Schneider–Stuhler they describe the cohomology of Drinfeld's half-spaces.

## Main definitions

* `TauCeti.TitsSystem.parabolicPullback T A h`: for `J ⊆ J'`, pullback of locally constant
  functions along `G ⧸ P_J → G ⧸ P_{J'}`, as an intertwining map.
* `TauCeti.TitsSystem.steinbergRelations T A J`: the submodule of `LC(G ⧸ P_J, A)` spanned by the
  pullbacks from `G ⧸ P_{J ∪ {s}}`, `s ∉ J`.
* `TauCeti.TitsSystem.generalizedSteinberg T A J`: the quotient representation `Sp_J(A)`.
* `TauCeti.TitsSystem.generalizedSteinbergMap T A h`: for `J ⊆ J'`, the map `Sp_{J'}(A) → Sp_J(A)`
  induced by pullback.

## Main results

* `TauCeti.TitsSystem.steinbergRelations_le_comap`: the relations are stable under translation.
* `TauCeti.TitsSystem.steinbergRelations_le_iff`: the relations are the least submodule
  containing the pullbacks from every `G ⧸ P_{J ∪ {s}}`, `s ∉ J`.
* `TauCeti.TitsSystem.steinbergRelations_univ`: there are no relations when `J` contains every
  simple reflection.
* `TauCeti.TitsSystem.isSmooth_generalizedSteinberg`: if `G ⧸ B` is compact, every `Sp_J(A)` is
  smooth.

## References

* P. Schneider, U. Stuhler, *The cohomology of p-adic symmetric spaces*, Invent. Math. 105
  (1991), §4.
* A. Borel, N. Wallach, *Continuous cohomology, discrete subgroups, and representations of
  reductive groups*, second edition (2000), Chapter X, §4.
* P. Colmez, G. Dospinescu, W. Nizioł, *Cohomology of p-adic Stein spaces*, Invent. Math. 219
  (2020), §5.2.1.
-/

public section

noncomputable section

namespace TauCeti.TitsSystem

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  (T : TitsSystem G) (A : Type*) [Ring A]

section Pullback

variable {J J' J'' : Set T.simple}

/-- For `J ⊆ J'`, **pullback along the projection** `G ⧸ P_J → G ⧸ P_{J'}` of locally constant
functions, an intertwining map `LC(G ⧸ P_{J'}, A) → LC(G ⧸ P_J, A)` of translation
representations. -/
def parabolicPullback (h : J ⊆ J') :
    (locallyConstantRep A G (G ⧸ T.standardParabolic J') A).IntertwiningMap
      (locallyConstantRep A G (G ⧸ T.standardParabolic J) A) :=
  locallyConstantRepComap A G A
    ⟨Subgroup.quotientMapOfLE (T.standardParabolic_monotone h),
      (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk⟩
    fun _ x ↦ QuotientGroup.induction_on x fun _ ↦ rfl

variable {T A}

@[simp]
theorem parabolicPullback_apply_mk (h : J ⊆ J') (f : LocallyConstant (G ⧸ T.standardParabolic J') A)
    (g : G) : T.parabolicPullback A h f (g : G ⧸ T.standardParabolic J) = f g :=
  locallyConstantRepComap_apply_apply _ _ f _

/-- Pullback from `G ⧸ P_{J'}` is injective, the projection `G ⧸ P_J → G ⧸ P_{J'}` being
surjective. -/
theorem parabolicPullback_injective (h : J ⊆ J') :
    Function.Injective (T.parabolicPullback A h) :=
  locallyConstantRepComap_injective _ fun x ↦ QuotientGroup.induction_on x fun g ↦ ⟨g, rfl⟩

/-- Pullback along the identity of `G ⧸ P_J` is the identity. -/
@[simp]
theorem parabolicPullback_refl (f : LocallyConstant (G ⧸ T.standardParabolic J) A) :
    T.parabolicPullback A (subset_refl J) f = f :=
  LocallyConstant.ext fun x ↦ QuotientGroup.induction_on x fun _ ↦ by simp

/-- Pullbacks compose: pulling back from `G ⧸ P_{J''}` to `G ⧸ P_{J'}` and then to `G ⧸ P_J` is
pulling back from `G ⧸ P_{J''}` to `G ⧸ P_J`. -/
@[simp]
theorem parabolicPullback_parabolicPullback (h : J ⊆ J') (h' : J' ⊆ J'')
    (f : LocallyConstant (G ⧸ T.standardParabolic J'') A) :
    T.parabolicPullback A h (T.parabolicPullback A h' f) =
      T.parabolicPullback A (h.trans h') f :=
  LocallyConstant.ext fun x ↦ QuotientGroup.induction_on x fun _ ↦ by simp

end Pullback

section Relations

/-- **The Steinberg relations** for a set `J` of simple reflections: the submodule of
`LC(G ⧸ P_J, A)` spanned by the functions pulled back from `G ⧸ P_{J ∪ {s}}` for the simple
reflections `s ∉ J`. -/
def steinbergRelations (J : Set T.simple) :
    Submodule A (LocallyConstant (G ⧸ T.standardParabolic J) A) :=
  ⨆ (s : T.simple) (_ : s ∉ J),
    LinearMap.range (T.parabolicPullback A (Set.subset_insert s J)).toLinearMap

variable {T A} {J : Set T.simple}

/-- A function pulled back from `G ⧸ P_{J ∪ {s}}`, `s ∉ J`, is a Steinberg relation. -/
theorem parabolicPullback_mem_steinbergRelations {s : T.simple} (hs : s ∉ J)
    (f : LocallyConstant (G ⧸ T.standardParabolic (insert s J)) A) :
    T.parabolicPullback A (Set.subset_insert s J) f ∈ T.steinbergRelations A J :=
  (le_iSup₂ (f := fun (s : T.simple) (_ : s ∉ J) ↦
      LinearMap.range (T.parabolicPullback A (Set.subset_insert s J)).toLinearMap) s hs)
    (LinearMap.mem_range_self _ f)

/-- The Steinberg relations are the least submodule containing every function pulled back from
`G ⧸ P_{J ∪ {s}}` with `s ∉ J`. -/
theorem steinbergRelations_le_iff
    {W : Submodule A (LocallyConstant (G ⧸ T.standardParabolic J) A)} :
    T.steinbergRelations A J ≤ W ↔
      ∀ s ∉ J, ∀ f, T.parabolicPullback A (Set.subset_insert s J) f ∈ W := by
  simp only [steinbergRelations, iSup_le_iff, LinearMap.range_le_iff_comap,
    Submodule.eq_top_iff', Submodule.mem_comap, Representation.IntertwiningMap.toLinearMap_apply]

variable (T A J) in
/-- **The Steinberg relations are stable under translation** by `G`: the projections
`G ⧸ P_J → G ⧸ P_{J ∪ {s}}` are `G`-equivariant. -/
theorem steinbergRelations_le_comap (g : G) :
    T.steinbergRelations A J ≤
      (T.steinbergRelations A J).comap (locallyConstantRep A G _ A g) :=
  steinbergRelations_le_iff.2 fun s hs f ↦ by
    rw [Submodule.mem_comap, ← Representation.IntertwiningMap.isIntertwining]
    exact parabolicPullback_mem_steinbergRelations hs _

/-- When `J` contains every simple reflection there are no Steinberg relations. -/
@[simp]
theorem steinbergRelations_univ : T.steinbergRelations A Set.univ = ⊥ :=
  le_bot_iff.1 <| steinbergRelations_le_iff.2 fun _ hs ↦ (hs (Set.mem_univ _)).elim

/-- For `J ⊆ J'`, pullback from `G ⧸ P_{J'}` sends the Steinberg relations for `J'` into those
for `J`: for `s ∉ J'`, pullback from `G ⧸ P_{J' ∪ {s}}` factors through `G ⧸ P_{J ∪ {s}}`. -/
theorem steinbergRelations_le_comap_parabolicPullback {J' : Set T.simple} (h : J ⊆ J') :
    T.steinbergRelations A J' ≤
      (T.steinbergRelations A J).comap (T.parabolicPullback A h).toLinearMap :=
  steinbergRelations_le_iff.2 fun s hs f ↦ by
    rw [Submodule.mem_comap, Representation.IntertwiningMap.toLinearMap_apply,
      parabolicPullback_parabolicPullback,
      ← parabolicPullback_parabolicPullback (Set.subset_insert s J) (Set.insert_subset_insert h)]
    exact parabolicPullback_mem_steinbergRelations (fun hJ ↦ hs (h hJ)) _

end Relations

section Steinberg

/-- **The generalized Steinberg representation** `Sp_J(A)`: the quotient of the translation
representation of `G` on `LC(G ⧸ P_J, A)` by the Steinberg relations, the functions pulled back
from `G ⧸ P_{J ∪ {s}}` for the simple reflections `s ∉ J`. -/
def generalizedSteinberg (J : Set T.simple) :
    Representation A G (LocallyConstant (G ⧸ T.standardParabolic J) A ⧸ T.steinbergRelations A J) :=
  (locallyConstantRep A G _ A).quotient _ (T.steinbergRelations_le_comap A J)

variable {T A} {J J' : Set T.simple}

@[simp]
theorem generalizedSteinberg_apply_mk (g : G) (f : LocallyConstant (G ⧸ T.standardParabolic J) A) :
    T.generalizedSteinberg A J g (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (locallyConstantRep A G _ A g f) :=
  (rfl)

variable (T A) in
/-- For `J ⊆ J'`, the intertwining map `Sp_{J'}(A) → Sp_J(A)` induced by pullback along
`G ⧸ P_J → G ⧸ P_{J'}`. -/
def generalizedSteinbergMap (h : J ⊆ J') :
    (T.generalizedSteinberg A J').IntertwiningMap (T.generalizedSteinberg A J) where
  toLinearMap := Submodule.mapQ _ _ (T.parabolicPullback A h).toLinearMap
    (steinbergRelations_le_comap_parabolicPullback h)
  isIntertwining' g := Submodule.linearMap_qext _ <| LinearMap.ext fun f ↦ by
    simp [← Representation.IntertwiningMap.isIntertwining]

@[simp]
theorem generalizedSteinbergMap_apply_mk (h : J ⊆ J')
    (f : LocallyConstant (G ⧸ T.standardParabolic J') A) :
    T.generalizedSteinbergMap A h (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (T.parabolicPullback A h f) :=
  (rfl)

/-- The map `Sp_J(A) → Sp_J(A)` induced by `J ⊆ J` is the identity. -/
@[simp]
theorem generalizedSteinbergMap_refl (v : LocallyConstant (G ⧸ T.standardParabolic J) A ⧸
    T.steinbergRelations A J) : T.generalizedSteinbergMap A (subset_refl J) v = v :=
  Submodule.Quotient.induction_on _ v fun f ↦ by simp

/-- The maps between generalized Steinberg representations compose. -/
theorem generalizedSteinbergMap_generalizedSteinbergMap {J'' : Set T.simple} (h : J ⊆ J')
    (h' : J' ⊆ J'')
    (v : LocallyConstant (G ⧸ T.standardParabolic J'') A ⧸ T.steinbergRelations A J'') :
    T.generalizedSteinbergMap A h (T.generalizedSteinbergMap A h' v) =
      T.generalizedSteinbergMap A (h.trans h') v :=
  Submodule.Quotient.induction_on _ v fun f ↦ by simp

/-- When `J` contains every simple reflection, `P_J = G`, so `G ⧸ P_J` is a point. -/
instance : Unique (G ⧸ T.standardParabolic Set.univ) where
  default := (1 : G)
  uniq x := QuotientGroup.induction_on x fun g ↦ QuotientGroup.eq.2 <| by
    simp [standardParabolic_univ]

variable (T A) in
/-- When `J` contains every simple reflection, `P_J = G`, and `Sp_J(A)` is `A` with the trivial
action, through evaluation at the unique point of `G ⧸ G`. -/
def generalizedSteinbergUnivEquiv :
    (T.generalizedSteinberg A Set.univ).Equiv (Representation.trivial A G A) :=
  .mk ((Submodule.quotEquivOfEqBot _ steinbergRelations_univ).trans
      { LocallyConstant.evalₗ A (default : G ⧸ T.standardParabolic Set.univ) with
        invFun := LocallyConstant.const _
        left_inv f := LocallyConstant.ext fun x ↦ by simp [Subsingleton.elim x default]
        right_inv _ := rfl })
    fun g ↦ LinearMap.ext fun v ↦ Submodule.Quotient.induction_on _ v fun f ↦ by
      simp [Representation.isTrivial_apply]

@[simp]
theorem generalizedSteinbergUnivEquiv_apply_mk
    (f : LocallyConstant (G ⧸ T.standardParabolic Set.univ) A) :
    T.generalizedSteinbergUnivEquiv A (Submodule.Quotient.mk f) = f default := by
  simp only [generalizedSteinbergUnivEquiv, Representation.Equiv.mk_apply, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEqBot_apply_mk]
  -- The remaining goal applies the linear equivalence built above from `evalₗ` to `f`.
  rfl

omit [SeparatelyContinuousMul G] in
/-- If the flag variety `G ⧸ B` is compact, then so is every `G ⧸ P_J`, and **the generalized
Steinberg representations are smooth**. -/
instance isSmooth_generalizedSteinberg [IsTopologicalGroup G] [CompactSpace (G ⧸ T.subgroupB)]
    (J : Set T.simple) : (T.generalizedSteinberg A J).IsSmooth :=
  have : CompactSpace (G ⧸ T.standardParabolic J) :=
    Function.Surjective.compactSpace (f := Subgroup.quotientMapOfLE
        (T.subgroupB_le_standardParabolic J))
      ((QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr QuotientGroup.continuous_mk)
      fun x ↦ QuotientGroup.induction_on x fun g ↦ ⟨g, rfl⟩
  inferInstanceAs ((locallyConstantRep A G _ A).quotient _ _).IsSmooth

end Steinberg

end TauCeti.TitsSystem
