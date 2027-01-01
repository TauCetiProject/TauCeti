/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.TitsSystem.Parabolic.Basic
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.LocallyConstant
import TauCeti.RepresentationTheory.Subrepresentation.Quotient
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# Generalized Steinberg representations

Let `T` be a Tits system `(B, N)` of a topological group `G`, and for a set `J` of simple
reflections let `P_J` be the standard parabolic subgroup `TauCeti.TitsSystem.standardParabolic`
and `X_J = G ⧸ P_J`. For `J ⊆ J'` the inclusion `P_J ≤ P_{J'}` gives a `G`-equivariant surjection
`X_J → X_{J'}`. The *generalized Steinberg representation* with coefficients in an `R`-module `M`
is the quotient
`Sp_J(M) = LC(X_J, M) / ∑_{s ∉ J} LC(X_{J ∪ {s}}, M)`
of the locally constant functions on `X_J` by the functions pulled back from the larger flag
varieties `X_{J ∪ {s}}`, with `G` acting by left translation `(g • f)(x) = f(g⁻¹ • x)`.

For `G = GL_{d+1}(K)` with its standard Tits system `TauCeti.glTitsSystem K d` (upper triangular
`B`, simple reflections the adjacent transpositions), `J = ∅` gives the Steinberg representation
`LC(G ⧸ B, M) / ∑_s LC(G ⧸ P_{s}, M)`, and `J` the set of all simple reflections gives `M` with
the trivial action. For `d = 1` there is a single simple reflection `s` and `∅ = {s}ᶜ`, so
`Sp_∅(M) = LC(G ⧸ B, M) / M`, where `G ⧸ B` is the projective line over `K`. For `K` a finite
extension of `ℚ_p`, the duals of these representations compute the cohomology of the Drinfeld
half-spaces (Schneider–Stuhler; Colmez–Dospinescu–Nizioł, *Cohomology of p-adic Stein spaces*,
§5.2).

## Main definitions

* `TauCeti.TitsSystem.steinbergRelations T R M J`: the relation submodule
  `∑_{s ∉ J} LC(X_{J ∪ {s}}, M)` of `LC(X_J, M)`.
* `TauCeti.TitsSystem.generalizedSteinberg T R M J`: the quotient representation `Sp_J(M)`.
* `TauCeti.TitsSystem.generalizedSteinbergMk T R M J`: the projection `LC(X_J, M) → Sp_J(M)`.
* `TauCeti.TitsSystem.generalizedSteinbergMap T J φ`: the intertwining map `Sp_J(M) → Sp_J(N)`
  induced by a linear map `φ : M → N` of coefficients.
* `TauCeti.TitsSystem.generalizedSteinbergUnivEquiv T R M`: `Sp_J(M)` for `J` the set of all
  simple reflections is `M` with the trivial action.

## Main results

* `TauCeti.TitsSystem.steinbergRelations_le_comap`: the relations are stable under translation.
* `TauCeti.TitsSystem.locallyConstantRepQuotientComap_mem_steinbergRelations`: for `J ⊂ J'`, every
  function pulled back from `X_{J'}` is a relation for `J`; so the map `Sp_{J'}(M) → Sp_J(M)`
  induced by pullback is zero unless `J = J'`.
* `TauCeti.TitsSystem.const_mem_steinbergRelations`: for `J` not the set of all simple
  reflections, constant functions are relations.
* `TauCeti.TitsSystem.steinbergRelations_compl_singleton`: when a single simple reflection is
  missing from `J`, the relations are exactly the constant functions, so `Sp_J(M) = LC(X_J, M) / M`.
* `TauCeti.TitsSystem.exact_locallyConstantRepConst_generalizedSteinbergMk`: for the same `J`, the
  sequence `0 → M → LC(X_J, M) → Sp_J(M) → 0` is exact in the middle.
* `TauCeti.TitsSystem.generalizedSteinbergMk_empty_eq_zero_iff`: if there is exactly one simple
  reflection, a function vanishes in `Sp_∅(M)` if and only if it is constant.
* `TauCeti.TitsSystem.isTorsionFree_generalizedSteinberg_compl_singleton`,
  `TauCeti.TitsSystem.isTorsionFree_generalizedSteinberg_empty`: in these cases `Sp_J(M)` is
  torsion-free if `M` is.
* `TauCeti.TitsSystem.compactSpace_quotient_standardParabolic`: when `G ⧸ B` is compact, every flag
  variety `G ⧸ P_J` is compact.
* `TauCeti.TitsSystem.isSmooth_generalizedSteinberg`: when `G ⧸ B` is compact, `Sp_J(M)` is a
  smooth representation.
* `TauCeti.TitsSystem.generalizedSteinberg_apply_of_mem_normalCore`: the normal core of `P_J` acts
  trivially on `Sp_J(M)`.
* `TauCeti.TitsSystem.invariants_generalizedSteinberg_eq_bot`: for `J` not the set of all simple
  reflections, a compact subgroup of invertible pro-order which is transitive on `X_J` has no
  nonzero fixed vector in `Sp_J(M)`.

## References

* P. Schneider, U. Stuhler, *The cohomology of p-adic symmetric spaces*, Invent. Math. 105 (1991).
* P. Colmez, G. Dospinescu, W. Nizioł, *Cohomology of p-adic Stein spaces*, Invent. Math. 219
  (2020), §5.2.1.
-/

public section

noncomputable section

namespace TauCeti.TitsSystem

open Function

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  (T : TitsSystem G) (R M : Type*)

section Relations

variable [Semiring R] [AddCommMonoid M] [Module R M]

/-- The relation submodule `∑_{s ∉ J} LC(G ⧸ P_{J ∪ {s}}, M)` of `LC(G ⧸ P_J, M)`: the functions
pulled back along the projections `G ⧸ P_J → G ⧸ P_{J ∪ {s}}` for the simple reflections
`s ∉ J`. -/
def steinbergRelations (J : Set T.simple) :
    Submodule R (LocallyConstant (G ⧸ T.standardParabolic J) M) :=
  ⨆ (s : T.simple) (_ : s ∉ J), LinearMap.range
    (locallyConstantRepQuotientComap R M
      (T.standardParabolic_monotone (Set.subset_insert s J))).toLinearMap

variable {T R M}

/-- The relation submodule is the least submodule containing the pullbacks from
`G ⧸ P_{J ∪ {s}}` for every simple reflection `s ∉ J`. -/
theorem steinbergRelations_le_iff {J : Set T.simple}
    {N : Submodule R (LocallyConstant (G ⧸ T.standardParabolic J) M)} :
    T.steinbergRelations R M J ≤ N ↔ ∀ s ∉ J, ∀ f,
      locallyConstantRepQuotientComap R M
        (T.standardParabolic_monotone (Set.subset_insert s J)) f ∈ N :=
  ⟨fun h s hs f ↦ h (Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hs ⟨f, rfl⟩)),
    fun h ↦ iSup₂_le fun s hs ↦ by
      rintro _ ⟨f, rfl⟩
      exact h s hs f⟩

/-- For `J ⊂ J'`, every function pulled back from `G ⧸ P_{J'}` is a relation for `J`: it is
already pulled back from `G ⧸ P_{J ∪ {s}}` for any `s ∈ J' \ J`. -/
theorem locallyConstantRepQuotientComap_mem_steinbergRelations {J J' : Set T.simple}
    (h : J ⊂ J') (f : LocallyConstant (G ⧸ T.standardParabolic J') M) :
    locallyConstantRepQuotientComap R M (T.standardParabolic_monotone h.subset) f ∈
      T.steinbergRelations R M J := by
  obtain ⟨s, hsJ', hsJ⟩ := Set.exists_of_ssubset h
  have hs : insert s J ⊆ J' := Set.insert_subset hsJ' h.subset
  rw [← locallyConstantRepQuotientComap_comp
    (T.standardParabolic_monotone (Set.subset_insert s J)) (T.standardParabolic_monotone hs)]
  exact Submodule.mem_iSup_of_mem s (Submodule.mem_iSup_of_mem hsJ ⟨_, rfl⟩)

/-- For `J` not the set of all simple reflections, constant functions are relations. -/
theorem const_mem_steinbergRelations {J : Set T.simple} (hJ : J ≠ Set.univ) (m : M) :
    LocallyConstant.const _ m ∈ T.steinbergRelations R M J := by
  simpa using locallyConstantRepQuotientComap_mem_steinbergRelations (R := R)
    (Set.ssubset_univ_iff.2 hJ) (LocallyConstant.const _ m)

/-- For `J` the set of all simple reflections there are no relations. -/
@[simp]
theorem steinbergRelations_univ : T.steinbergRelations R M Set.univ = ⊥ := by
  simp [steinbergRelations]

/-- When a single simple reflection `s` is missing from `J`, the relations are exactly the
constant functions: the only larger flag variety is `G ⧸ P_{J ∪ {s}} = G ⧸ G`, a point. -/
theorem steinbergRelations_compl_singleton (s : T.simple) :
    T.steinbergRelations R M {s}ᶜ = LinearMap.range (LocallyConstant.constₗ R) := by
  refine le_antisymm (steinbergRelations_le_iff.2 fun t ht f ↦ ?_) ?_
  · obtain rfl : t = s := by simpa using ht
    have hJ : insert t ({t}ᶜ : Set T.simple) = Set.univ :=
      Set.eq_univ_of_forall fun u ↦ by by_cases hu : u = t <;> simp [hu]
    refine ⟨f (1 : G), LocallyConstant.ext fun x ↦ ?_⟩
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [locallyConstantRepQuotientComap_apply_mk]
      exact congrArg f (QuotientGroup.eq.2 (by simp [hJ]))
  · rintro _ ⟨m, rfl⟩
    exact const_mem_steinbergRelations (by simp [Set.ext_iff]) m

/-- Composition with an `R`-linear map `φ : M → N` of coefficients sends relations to
relations, since it commutes with pullback. -/
theorem steinbergRelations_le_comap_locallyConstantRepMap {N : Type*} [AddCommMonoid N]
    [Module R N] (J : Set T.simple) (φ : M →ₗ[R] N) :
    T.steinbergRelations R M J ≤
      (T.steinbergRelations R N J).comap (locallyConstantRepMap R G _ φ).toLinearMap :=
  steinbergRelations_le_iff.2 fun s hs f ↦ by
    rw [Submodule.mem_comap, Representation.IntertwiningMap.toLinearMap_apply,
      locallyConstantRepMap_locallyConstantRepQuotientComap]
    exact locallyConstantRepQuotientComap_mem_steinbergRelations (Set.ssubset_insert hs) _

variable (T R M) in
/-- The relations are stable under translation by every `g ∈ G`: the projections
`G ⧸ P_J → G ⧸ P_{J ∪ {s}}` are `G`-equivariant. -/
theorem steinbergRelations_le_comap (J : Set T.simple) (g : G) :
    T.steinbergRelations R M J ≤
      (T.steinbergRelations R M J).comap (locallyConstantRep R G _ M g) :=
  steinbergRelations_le_iff.2 fun s hs f ↦ by
    rw [Submodule.mem_comap, ← Representation.IntertwiningMap.isIntertwining]
    exact locallyConstantRepQuotientComap_mem_steinbergRelations (Set.ssubset_insert hs) _

end Relations

variable [Ring R] [AddCommGroup M] [Module R M]

/-- **The generalized Steinberg representation**
`Sp_J(M) = LC(G ⧸ P_J, M) / ∑_{s ∉ J} LC(G ⧸ P_{J ∪ {s}}, M)`, with `G` acting by left translation.
For `J = ∅` it is the Steinberg representation; for `J` the set of all simple reflections it is
`M` with the trivial action (`TauCeti.TitsSystem.generalizedSteinbergUnivEquiv`). -/
def generalizedSteinberg (J : Set T.simple) :
    Representation R G
      (LocallyConstant (G ⧸ T.standardParabolic J) M ⧸ T.steinbergRelations R M J) :=
  (locallyConstantRep R G _ M).quotient _ (T.steinbergRelations_le_comap R M J)

variable {T R M}

@[simp]
theorem generalizedSteinberg_apply_mk (J : Set T.simple) (g : G)
    (f : LocallyConstant (G ⧸ T.standardParabolic J) M) :
    T.generalizedSteinberg R M J g (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (locallyConstantRep R G _ M g f) :=
  (rfl)

/-- The normal core of `P_J`, which contains the central elements of `G` in `P_J`, acts trivially on
the generalized Steinberg representation `Sp_J(M)`. -/
theorem generalizedSteinberg_apply_of_mem_normalCore {J : Set T.simple} {g : G}
    (hg : g ∈ (T.standardParabolic J).normalCore) (v) : T.generalizedSteinberg R M J g v = v := by
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [generalizedSteinberg_apply_mk, locallyConstantRep_apply_of_mem_normalCore hg]

section Mk

variable (T R M) in
/-- The projection `LC(G ⧸ P_J, M) → Sp_J(M)` onto the generalized Steinberg representation. -/
def generalizedSteinbergMk (J : Set T.simple) :
    (locallyConstantRep R G (G ⧸ T.standardParabolic J) M).IntertwiningMap
      (T.generalizedSteinberg R M J) :=
  Subrepresentation.mkQ
    ⟨T.steinbergRelations R M J, fun g _ h ↦ T.steinbergRelations_le_comap R M J g h⟩

@[simp]
theorem generalizedSteinbergMk_apply (J : Set T.simple)
    (f : LocallyConstant (G ⧸ T.standardParabolic J) M) :
    T.generalizedSteinbergMk R M J f = Submodule.Quotient.mk f :=
  congrFun (Subrepresentation.coe_mkQ _) f

theorem generalizedSteinbergMk_surjective (J : Set T.simple) :
    Surjective (T.generalizedSteinbergMk R M J) :=
  Subrepresentation.mkQ_surjective _

/-- When a single simple reflection `s` is missing from `J`, the kernel of the projection
`LC(G ⧸ P_J, M) → Sp_J(M)` consists of the constant functions. -/
theorem exact_locallyConstantRepConst_generalizedSteinbergMk (s : T.simple) :
    Exact (locallyConstantRepConst R G (G ⧸ T.standardParabolic {s}ᶜ) M)
      (T.generalizedSteinbergMk R M {s}ᶜ) := fun f ↦ by
  simp [Submodule.Quotient.mk_eq_zero, steinbergRelations_compl_singleton, LocallyConstant.ext_iff]

/-- If there is exactly one simple reflection, a function on `G ⧸ B` vanishes in the Steinberg
representation `Sp_∅(M)` if and only if it is constant. -/
theorem generalizedSteinbergMk_empty_eq_zero_iff [Subsingleton T.simple] [Nonempty T.simple]
    {f : LocallyConstant (G ⧸ T.standardParabolic ∅) M} :
    T.generalizedSteinbergMk R M ∅ f = 0 ↔ ∃ m, LocallyConstant.const _ m = f := by
  obtain ⟨s⟩ := ‹Nonempty T.simple›
  -- `f` depends on `∅`, so prove the claim for every `J = {s}ᶜ`.
  have key (J : Set T.simple) (hJ : J = {s}ᶜ) (f : LocallyConstant (G ⧸ T.standardParabolic J) M) :
      T.generalizedSteinbergMk R M J f = 0 ↔ ∃ m, LocallyConstant.const _ m = f := by
    subst hJ
    exact (exact_locallyConstantRepConst_generalizedSteinbergMk s f).trans <| by
      simp only [Set.mem_range, locallyConstantRepConst_apply]
  exact key ∅ (Set.compl_empty_iff.2 (Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _)).symm f

/-- When a single simple reflection `s` is missing from `J` and the module `M` of coefficients is
torsion-free, the generalized Steinberg representation `Sp_J(M)` is torsion-free. -/
instance isTorsionFree_generalizedSteinberg_compl_singleton (s : T.simple)
    [Module.IsTorsionFree R M] :
    Module.IsTorsionFree R
      (LocallyConstant (G ⧸ T.standardParabolic {s}ᶜ) M ⧸ T.steinbergRelations R M {s}ᶜ) where
  isSMulRegular r hr := isSMulRegular_iff_right_eq_zero_of_smul.2 fun v hv ↦ by
    obtain ⟨f, rfl⟩ := generalizedSteinbergMk_surjective _ v
    -- If `r • f` is constant, so is `f`.
    rw [← map_smul, exact_locallyConstantRepConst_generalizedSteinbergMk s] at hv
    obtain ⟨m, hm⟩ := hv
    refine (exact_locallyConstantRepConst_generalizedSteinbergMk s f).2 ⟨f (1 : G), ?_⟩
    rw [locallyConstantRepConst_apply] at hm ⊢
    refine LocallyConstant.ext fun x ↦ ?_
    have h (y) : r • f y = m := (LocallyConstant.congr_fun hm y).symm
    exact hr.isSMulRegular ((h _).trans (h _).symm)

/-- If there is exactly one simple reflection and the module `M` of coefficients is torsion-free,
the Steinberg representation `Sp_∅(M)` is torsion-free. -/
instance isTorsionFree_generalizedSteinberg_empty [Subsingleton T.simple] [Nonempty T.simple]
    [Module.IsTorsionFree R M] :
    Module.IsTorsionFree R
      (LocallyConstant (G ⧸ T.standardParabolic ∅) M ⧸ T.steinbergRelations R M ∅) := by
  obtain ⟨s⟩ := ‹Nonempty T.simple›
  rw [← Set.compl_empty_iff.2 (Set.eq_univ_of_forall fun t ↦ Subsingleton.elim t s :
    ({s} : Set T.simple) = Set.univ)]
  infer_instance

end Mk

section Map

variable {N P : Type*} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

variable (T) in
/-- **Functoriality in the coefficients**: an `R`-linear map `φ : M → N` induces an intertwining
map `Sp_J(M) → Sp_J(N)`, by composition of locally constant functions with `φ`. -/
def generalizedSteinbergMap (J : Set T.simple) (φ : M →ₗ[R] N) :
    (T.generalizedSteinberg R M J).IntertwiningMap (T.generalizedSteinberg R N J) where
  toLinearMap := Submodule.mapQ _ _ (locallyConstantRepMap R G _ φ).toLinearMap
    (T.steinbergRelations_le_comap_locallyConstantRepMap J φ)
  isIntertwining' g := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun f ↦ ?_)
    simp only [LinearMap.coe_comp, comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
      generalizedSteinberg_apply_mk]
    exact congrArg Submodule.Quotient.mk (LocallyConstant.ext fun x ↦ by simp)

@[simp]
theorem generalizedSteinbergMap_mk (J : Set T.simple) (φ : M →ₗ[R] N)
    (f : LocallyConstant (G ⧸ T.standardParabolic J) M) :
    T.generalizedSteinbergMap J φ (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (locallyConstantRepMap R G _ φ f) :=
  (rfl)

@[simp]
theorem generalizedSteinbergMap_id (J : Set T.simple) :
    T.generalizedSteinbergMap J (LinearMap.id : M →ₗ[R] M) =
      Representation.IntertwiningMap.id (T.generalizedSteinberg R M J) :=
  Representation.IntertwiningMap.ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun f ↦
    congrArg Submodule.Quotient.mk (LocallyConstant.ext fun x ↦ by simp)

theorem generalizedSteinbergMap_comp (J : Set T.simple) (ψ : N →ₗ[R] P) (φ : M →ₗ[R] N) :
    T.generalizedSteinbergMap J (ψ ∘ₗ φ) =
      (T.generalizedSteinbergMap J ψ).comp (T.generalizedSteinbergMap J φ) :=
  Representation.IntertwiningMap.ext <| Submodule.linearMap_qext _ <| LinearMap.ext fun f ↦
    congrArg Submodule.Quotient.mk (LocallyConstant.ext fun x ↦ by simp)

end Map

variable (T R M) in
/-- For `J` the set of all simple reflections, `P_J = G` and `G ⧸ P_J` is a point, so there are
no relations and `Sp_J(M)` is `M` with the trivial action, by evaluation at the point. -/
def generalizedSteinbergUnivEquiv :
    (T.generalizedSteinberg R M Set.univ).Equiv (Representation.trivial R G M) :=
  let ev : LocallyConstant (G ⧸ T.standardParabolic Set.univ) M ≃ₗ[R] M :=
    { FunLike.evalLinearMap R (LocallyConstant (G ⧸ T.standardParabolic Set.univ) M)
        ((1 : G) : G ⧸ T.standardParabolic Set.univ) with
      invFun := LocallyConstant.const _
      left_inv := fun f ↦ LocallyConstant.ext fun x ↦ by
        induction x using QuotientGroup.induction_on with
        | H g => simp [Subsingleton.elim (g : G ⧸ T.standardParabolic Set.univ) (1 : G)]
      right_inv := fun _ ↦ rfl }
  .mk ((Submodule.quotEquivOfEqBot _ steinbergRelations_univ).trans ev) fun g ↦
    Submodule.linearMap_qext _ <| LinearMap.ext fun f ↦ by
      simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, comp_apply, Submodule.mkQ_apply,
        generalizedSteinberg_apply_mk, LinearEquiv.trans_apply, Submodule.quotEquivOfEqBot_apply_mk,
        Representation.trivial_apply, locallyConstantRep_apply_of_subsingleton]

@[simp]
theorem generalizedSteinbergUnivEquiv_apply_mk
    (f : LocallyConstant (G ⧸ T.standardParabolic Set.univ) M) :
    T.generalizedSteinbergUnivEquiv R M (Submodule.Quotient.mk f) = f (1 : G) :=
  (rfl)

@[simp]
theorem generalizedSteinbergUnivEquiv_symm_apply (m : M) :
    (T.generalizedSteinbergUnivEquiv R M).symm m =
      Submodule.Quotient.mk (LocallyConstant.const _ m) :=
  (rfl)

/-- When `G ⧸ B` is compact, every flag variety `G ⧸ P_J` is compact. -/
instance compactSpace_quotient_standardParabolic [CompactSpace (G ⧸ T.subgroupB)]
    (J : Set T.simple) : CompactSpace (G ⧸ T.standardParabolic J) :=
  Subgroup.compactSpace_quotient_of_le (T.subgroupB_le_standardParabolic J)

/-- When `G ⧸ B` is compact, **the generalized Steinberg representation is smooth**: every vector is
fixed by an open subgroup. -/
instance isSmooth_generalizedSteinberg [ContinuousMul G] [CompactSpace (G ⧸ T.subgroupB)]
    (J : Set T.simple) : (T.generalizedSteinberg R M J).IsSmooth :=
  inferInstanceAs (Representation.IsSmooth ((locallyConstantRep R G _ M).quotient _ _))

open Representation Pointwise in
/-- **Generalized Steinberg representations have no vector fixed by a transitive compact subgroup.**
Let `J` be a proper subset of the simple reflections, and `C` a compact subgroup of invertible
pro-order with `C P_J = G`. Then `Sp_J(M)` has no nonzero `C`-fixed vector. -/
theorem invariants_generalizedSteinberg_eq_bot {R : Type*} [CommRing R] [Module R M]
    [ContinuousMul G] {J : Set T.simple} (hJ : J ≠ Set.univ) {C : Subgroup G} [CompactSpace C]
    (hC : HasUnitProOrder R C) (hCJ : (C : Set G) * (T.standardParabolic J : Set G) = Set.univ) :
    invariants ((T.generalizedSteinberg R M J).comp C.subtype) = ⊥ := by
  have := QuotientGroup.compactSpace_of_isCompact_mul_eq_univ
    (isCompact_iff_compactSpace.2 ‹CompactSpace C›) hCJ
  refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
  -- The average over `C` of a function on `G ⧸ P_J` is constant, hence a relation.
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  set f' := smoothAverage ((locallyConstantRep R G _ M).comp C.subtype) hC f
  have h : Submodule.Quotient.mk f' = (Submodule.Quotient.mk f : _ ⧸ T.steinbergRelations R M J) :=
    map_smoothAverage_of_forall_apply_eq _ hC (T.steinbergRelations R M J).mkQ fun c ↦ hx c
  rw [← h, Submodule.Quotient.mk_eq_zero]
  convert const_mem_steinbergRelations (R := R) hJ (f' (1 : G))
  refine LocallyConstant.ext fun y ↦ ?_
  induction y using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨c, hc, p, hp, rfl⟩ := hCJ.ge (Set.mem_univ g)
    have h1 := LocallyConstant.congr_fun (smoothAverage_apply_mem_invariants
      ((locallyConstantRep R G _ M).comp C.subtype) hC f ⟨c, hc⟩) (c : G ⧸ T.standardParabolic J)
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, locallyConstantRep_apply_mk,
      inv_mul_cancel] at h1
    rw [QuotientGroup.mk_mul_of_mem c hp, LocallyConstant.coe_const, Function.const_apply]
    exact h1.symm

end TauCeti.TitsSystem
