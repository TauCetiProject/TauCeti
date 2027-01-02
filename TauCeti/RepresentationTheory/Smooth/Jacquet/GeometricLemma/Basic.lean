/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Jacquet
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Mackey.Filtration
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Subquotient
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder.CompactOpenSubgroup

/-!
# The geometric lemma, for a semidirect product `Q = L ⋉ N`

Let `G` be a locally profinite group, `H` a closed subgroup and `σ` a smooth representation of `H`.
Let `Q` be a σ-compact, locally compact subgroup of `G`, let `φ : Q → L` be a continuous
homomorphism with kernel `N`, and let `ι : L → Q` be a continuous homomorphism that is a section of
`φ`. The Jacquet module `(c-Ind_H^G σ)_N` is a representation of `L`. The geometric lemma of
Bernstein and Zelevinsky describes it by the orbits of `Q` on `G ⧸ H`. Suppose that `Q` has finitely
many orbits, those of `s₀ H, …, sₖ₋₁ H`, numbered such that the union of the first `n` of them is
open for every `n`. The images in the Jacquet module of the vectors supported in these unions form a
filtration

`0 = F₀ ⊆ F₁ ⊆ … ⊆ Fₖ = (c-Ind_H^G σ)_N`.

Write `Hᵢ = Q ∩ sᵢ H sᵢ⁻¹`. Suppose that `N` is exhausted by compact open subgroups of pro-order
invertible in the coefficient ring, and that `Hᵢ` is stable under `ι ∘ φ`, so that it is the
semidirect product of `ι⁻¹(Hᵢ)` and `Hᵢ ∩ N`. Then

`Fᵢ₊₁ ⧸ Fᵢ ≅ c-Ind_{ι⁻¹(Hᵢ)}^L ((δᵢ ⊗ σᵢ)_{Hᵢ ∩ N})`

naturally in `σ`. Here `σᵢ` is the representation `y ↦ σ(sᵢ⁻¹ y sᵢ)` of `Hᵢ`, and `δᵢ` is the
character of `Hᵢ` by which conjugation scales the volumes of `(Hᵢ ∩ N) \ N`.

The main example is a parabolic subgroup `Q = L ⋉ N` of a reductive group and a representation
induced from another parabolic subgroup `H`. For `GL_n` over a local field the hypotheses are
verified in `TauCeti.RepresentationTheory.Smooth.Jacquet.GeometricLemma.GeneralLinear`. All
inductions and Jacquet modules are unnormalised, and for a representation `σ` that is inflated from
a Levi subgroup of `H` the pieces are not rewritten as representations induced from Jacquet modules
of `σ`.

The proof combines the Mackey filtration of the restriction to `Q`, the exactness of `V ↦ V_N`
(`TauCeti.SmoothRep.jacquetImageSubquotientEquiv`) and the computation for one orbit
(`TauCeti.SmoothRep.cIndFunctorJacquetIso`).

## Main definitions

* `TauCeti.SmoothRep.jacquetMackeyFiltration`: the filtration `Fₙ`.
* `TauCeti.SmoothRep.orbitJacquetFunctor`: the functor `σ ↦ c-Ind ((δ ⊗ σ')_{H' ∩ N})` of one orbit.
* `TauCeti.SmoothRep.jacquetMackeyGradedEquiv`: the graded pieces.

## Main results

* `TauCeti.SmoothRep.monotone_jacquetMackeyFiltration`,
  `TauCeti.SmoothRep.jacquetMackeyFiltration_zero`,
  `TauCeti.SmoothRep.jacquetMackeyFiltration_eq_top`: the filtration increases from `0` to the
  whole Jacquet module.
* `TauCeti.SmoothRep.jacquetMackeyFiltration_eq_jacquetImage`,
  `TauCeti.SmoothRep.mem_jacquetMackeyFiltration_iff`: `Fₙ` as an image, and its members.
* `TauCeti.SmoothRep.map_mem_jacquetMackeyFiltration`: the filtration is functorial in `σ`.
* `TauCeti.SmoothRep.orbitJacquetFunctor_eq`,
  `TauCeti.SmoothRep.orbitJacquetFunctor_eq_orbitJacquetFunctor`: the functor of one orbit as a
  composite, and its independence of the subgroup used to define `δ`.
* `TauCeti.SmoothRep.jacquetMackeyGradedEquiv_mk`: the isomorphisms on classes.
* `TauCeti.SmoothRep.jacquetMackeyGradedEquiv_map`: naturality in `σ`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §5, pp. 459–461.
* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups* (unpublished notes, 1995), §6.3.
-/

public section

open CategoryTheory Representation Set Function TauCeti.HaarMeasureWithValues
open TauCeti.ContinuousMonoidHom (subgroupSubtype)
open Subgroup (isClosed_mackeySubgroup_subgroupOf le_normalizer_of_normal)

noncomputable section

universe u v v' w

namespace TauCeti.SmoothRep

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  {H Q : Subgroup G} {N : Subgroup Q} [N.Normal] {L : Type v'} [Group L] [TopologicalSpace L]

section Orbit

variable [NonarchimedeanGroup G] [SeparatelyContinuousMul L] {U₀ : CompactOpenSubgroup N}
  (h₀ : HasUnitProOrder A U₀.toSubgroup) (hH : IsClosed (H : Set G)) (ι : L →ₜ* Q)

/-- **The contribution of one orbit to the Jacquet module of an induced representation.** For
`H' = Q ∩ s H s⁻¹`, this functor sends a smooth representation `σ` of `H` to the representation
`c-Ind_{ι⁻¹(H')}^L ((δ ⊗ σ')_{H' ∩ N})` of `L`. Here `σ'` is the representation `y ↦ σ(s⁻¹ y s)` of
`H'`, and `δ` is the character of `H'` by which conjugation scales the volumes of `(H' ∩ N) \ N`.
The subgroup `U₀` is used only to define `δ`, and the functor does not depend on it
(`TauCeti.SmoothRep.orbitJacquetFunctor_eq_orbitJacquetFunctor`).

This is exposed, because the statement of `TauCeti.SmoothRep.jacquetMackeyGradedEquiv_mk` is not
type correct otherwise: it equates an element of a value of this functor with one in the target of
`TauCeti.SmoothRep.cIndFunctorJacquetIso`, which is the composite below. -/
@[expose] def orbitJacquetFunctor (s : G) :
    SmoothRep.{max v v' w} A H ⥤ SmoothRep.{max v v' w} A L :=
  resFunctor A (Subgroup.continuousMackeyToH H Q s) ⋙
    twist (quotientConjModulus le_normalizer_of_normal
        ((le_inf Subgroup.le_normalizer le_normalizer_of_normal).trans
          Subgroup.inf_normalizer_le_normalizer_inf)
        ((isClosed_mackeySubgroup_subgroupOf Q hH s).preimage continuous_subtypeVal) h₀)
      (isSmoothCharacter_quotientConjModulus _ _ _ h₀) ⋙
    jacquetFunctor A (N.subgroupOf ((mackeySubgroup s H Q).subgroupOf Q))
      (ι.subgroupComap ((mackeySubgroup s H Q).subgroupOf Q)) ⋙
    cIndFunctor.{u, v', max v w} A (((mackeySubgroup s H Q).subgroupOf Q).comap (ι : L →* Q))

/-- The functor `TauCeti.SmoothRep.orbitJacquetFunctor` is the composite of restriction along
`y ↦ s⁻¹ y s`, the twist by `δ`, the Jacquet module for `H' ∩ N` and compact induction to `L`. -/
theorem orbitJacquetFunctor_eq (s : G) :
    orbitJacquetFunctor.{u, v, v', w} h₀ hH ι s =
      resFunctor A (Subgroup.continuousMackeyToH H Q s) ⋙
        twist (quotientConjModulus le_normalizer_of_normal
            ((le_inf Subgroup.le_normalizer le_normalizer_of_normal).trans
              Subgroup.inf_normalizer_le_normalizer_inf)
            ((isClosed_mackeySubgroup_subgroupOf Q hH s).preimage continuous_subtypeVal) h₀)
          (isSmoothCharacter_quotientConjModulus _ _ _ h₀) ⋙
        jacquetFunctor A (N.subgroupOf ((mackeySubgroup s H Q).subgroupOf Q))
          (ι.subgroupComap ((mackeySubgroup s H Q).subgroupOf Q)) ⋙
        cIndFunctor.{u, v', max v w} A
          (((mackeySubgroup s H Q).subgroupOf Q).comap (ι : L →* Q)) :=
  (rfl)

/-- The functor `TauCeti.SmoothRep.orbitJacquetFunctor` does not depend on the compact open subgroup
of invertible pro-order with which `δ` is computed. -/
theorem orbitJacquetFunctor_eq_orbitJacquetFunctor {U₁ : CompactOpenSubgroup N}
    (h₁ : HasUnitProOrder A U₁.toSubgroup) (s : G) :
    orbitJacquetFunctor.{u, v, v', w} h₀ hH ι s = orbitJacquetFunctor.{u, v, v', w} h₁ hH ι s := by
  have hH' := (isClosed_mackeySubgroup_subgroupOf Q hH s).preimage
    (continuous_subtypeVal (p := (· ∈ N)))
  have e := (quotientConjModulus_eq (le_normalizer_of_normal (H := N))
    ((le_inf Subgroup.le_normalizer le_normalizer_of_normal).trans
      Subgroup.inf_normalizer_le_normalizer_inf) hH' h₀ U₁.isCompact h₁
      (U₁.infTrace hH').isCompact (h₁.infTrace hH')).trans
    (quotientConjModulus_eq _ _ hH' h₁ U₁.isCompact h₁ _ (h₁.infTrace hH')).symm
  simp only [orbitJacquetFunctor_eq, e]

end Orbit

section Filtration

variable [SeparatelyContinuousMul G] (N) (ι : L →ₜ* Q) (X : SmoothRep.{max v w} A H) {k : ℕ}
  (s : Fin k → G)

/-! By definition of `cIndFunctor` (`TauCeti.SmoothRep.cIndFunctor_obj`) and `resFunctor`
(`TauCeti.SmoothRep.resFunctor_obj_obj`), the representation of `Q` underlying
`(cIndFunctor A H ⋙ resFunctor A (subgroupSubtype Q)).obj X` is the restriction of
`X.obj.ρ.compactInduction.toRepresentation`, but not syntactically. The statements and proofs of
this section use this to regard a vector `f` of the compact induction as one of this representation,
and a step of the Mackey filtration as a subrepresentation of it. Therefore equalities are composed
as terms, and not rewritten. -/

/-- **The filtration of the Jacquet module of an induced representation** by the orbits of `Q` on
`G ⧸ H`: the `n`-th step consists of the classes of the vectors of `c-Ind_H^G X` that are supported
in the union of the orbits of `s₀ H, …, sₙ₋₁ H`. -/
def jacquetMackeyFiltration (n : ℕ) : Subrepresentation
    ((cIndFunctor.{u, v, w} A H ⋙ resFunctor A (subgroupSubtype Q) ⋙
      jacquetFunctor A N ι).obj X).obj.ρ :=
  jacquetImage N ι (V := (resFunctor A (subgroupSubtype Q)).obj ((cIndFunctor.{u, v, w} A H).obj X))
    (X.obj.ρ.compactInductionMackeyFiltration Q s n)

/-- The `n`-th step of the filtration is the image in the Jacquet module of the `n`-th step of the
Mackey filtration of the restriction of `c-Ind_H^G X` to `Q`. -/
theorem jacquetMackeyFiltration_eq_jacquetImage (n : ℕ) :
    jacquetMackeyFiltration.{u, v, v', w} N ι X s n =
      jacquetImage N ι
        (V := (resFunctor A (subgroupSubtype Q)).obj ((cIndFunctor.{u, v, w} A H).obj X))
        (X.obj.ρ.compactInductionMackeyFiltration Q s n) :=
  (rfl)

variable {N ι X s} in
/-- The `n`-th step of the filtration consists of the classes of the vectors supported in the first
`n` orbits. -/
@[simp]
theorem mem_jacquetMackeyFiltration_iff {n : ℕ}
    {x : ((cIndFunctor.{u, v, w} A H ⋙ resFunctor A (subgroupSubtype Q) ⋙
      jacquetFunctor A N ι).obj X).obj} :
    x ∈ jacquetMackeyFiltration.{u, v, v', w} N ι X s n ↔
      ∃ f ∈ X.obj.ρ.compactInductionMackeyFiltration Q s n,
        Coinvariants.mk (((resFunctor A (subgroupSubtype Q)).obj
          ((cIndFunctor.{u, v, w} A H).obj X)).obj.ρ.comp N.subtype) f = x :=
  mem_jacquetImage_iff

variable {X s} in
/-- The class of a vector supported in the first `n` orbits lies in the `n`-th step of the
filtration. -/
theorem mk_mem_jacquetMackeyFiltration {n : ℕ} {f : X.obj.ρ.compactInduction.toSubmodule}
    (hf : f ∈ X.obj.ρ.compactInductionMackeyFiltration Q s n) :
    (Coinvariants.mk (((resFunctor A (subgroupSubtype Q)).obj
      ((cIndFunctor.{u, v, w} A H).obj X)).obj.ρ.comp N.subtype) f :
        ((cIndFunctor.{u, v, w} A H ⋙ resFunctor A (subgroupSubtype Q) ⋙
          jacquetFunctor A N ι).obj X).obj) ∈ jacquetMackeyFiltration.{u, v, v', w} N ι X s n :=
  mem_jacquetMackeyFiltration_iff.2 ⟨f, hf, rfl⟩

/-- The filtration is increasing, for any list of elements `sᵢ`. -/
theorem monotone_jacquetMackeyFiltration :
    Monotone (jacquetMackeyFiltration.{u, v, v', w} N ι X s) := fun n n' h ↦ by
  rw [jacquetMackeyFiltration_eq_jacquetImage, jacquetMackeyFiltration_eq_jacquetImage]
  exact jacquetImage_mono N ι (X.obj.ρ.monotone_compactInductionMackeyFiltration Q s h)

/-- The filtration starts at `0`, for any list of elements `sᵢ`. -/
@[simp]
theorem jacquetMackeyFiltration_zero : jacquetMackeyFiltration.{u, v, v', w} N ι X s 0 = ⊥ :=
  (jacquetMackeyFiltration_eq_jacquetImage N ι X s 0).trans <|
    (congrArg (jacquetImage N ι) (X.obj.ρ.compactInductionMackeyFiltration_zero Q s)).trans
      (jacquetImage_bot N ι)

variable {s} in
/-- If the `sᵢ` represent all double cosets in `Q \ G / H`, the filtration exhausts the Jacquet
module. -/
theorem jacquetMackeyFiltration_eq_top (hs : Surjective fun i ↦ DoubleCoset.mk Q H (s i)) {n : ℕ}
    (hn : k ≤ n) : jacquetMackeyFiltration.{u, v, v', w} N ι X s n = ⊤ :=
  (jacquetMackeyFiltration_eq_jacquetImage N ι X s n).trans <|
    (congrArg (jacquetImage N ι) (compactInductionMackeyFiltration_eq_top hs hn)).trans
      (jacquetImage_top N ι)

/-- A morphism `a` acts on a vector `f` of the induced representation by applying `a` to the values
of `f`. -/
private theorem resFunctor_map_cIndFunctor_map_apply {X Y : SmoothRep.{max v w} A H} (a : X ⟶ Y)
    (f : X.obj.ρ.compactInduction.toSubmodule) :
    ((resFunctor A (subgroupSubtype Q)).map ((cIndFunctor.{u, v, w} A H).map a)).hom.hom f =
      compactInductionMap a.hom.hom f :=
  (resFunctor_map_hom_hom_apply (subgroupSubtype Q) ((cIndFunctor.{u, v, w} A H).map a) f).trans
    (congrArg (fun k ↦ k f) (cIndFunctor_map_hom_hom.{u, v, w} a))

/-- A morphism `a` acts on the class of a vector `f` of the induced representation by applying `a`
to the values of `f`. -/
private theorem jacquetFunctor_map_cIndFunctor_map_mk {X Y : SmoothRep.{max v w} A H} (a : X ⟶ Y)
    (f : X.obj.ρ.compactInduction.toSubmodule) :
    ((cIndFunctor.{u, v, w} A H ⋙ resFunctor A (subgroupSubtype Q) ⋙
      jacquetFunctor A N ι).map a).hom.hom (Coinvariants.mk (((resFunctor A (subgroupSubtype Q)).obj
        ((cIndFunctor.{u, v, w} A H).obj X)).obj.ρ.comp N.subtype) f) =
      Coinvariants.mk (((resFunctor A (subgroupSubtype Q)).obj
        ((cIndFunctor.{u, v, w} A H).obj Y)).obj.ρ.comp N.subtype)
          (compactInductionMap a.hom.hom f) :=
  (jacquetFunctor_map_hom_hom_apply_mk N ι ((resFunctor A (subgroupSubtype Q)).map
    ((cIndFunctor.{u, v, w} A H).map a)) f).trans <|
      congrArg (Coinvariants.mk _) (resFunctor_map_cIndFunctor_map_apply a f)

/-- **The filtration is functorial**: the map of Jacquet modules given by a morphism `a : X → Y`
sends each step of the filtration for `X` into the same step for `Y`. -/
theorem map_mem_jacquetMackeyFiltration {X Y : SmoothRep.{max v w} A H} (a : X ⟶ Y) {n : ℕ}
    {x : ((cIndFunctor.{u, v, w} A H ⋙ resFunctor A (subgroupSubtype Q) ⋙
      jacquetFunctor A N ι).obj X).obj}
    (hx : x ∈ jacquetMackeyFiltration.{u, v, v', w} N ι X s n) :
    ((cIndFunctor.{u, v, w} A H ⋙ resFunctor A (subgroupSubtype Q) ⋙
      jacquetFunctor A N ι).map a).hom.hom x ∈ jacquetMackeyFiltration.{u, v, v', w} N ι Y s n :=
  -- The value of `a` is replaced with `Eq.subst`, for the reason given at the start of the section.
  map_mem_jacquetImage (f := (resFunctor A (subgroupSubtype Q)).map
    ((cIndFunctor.{u, v, w} A H).map a)) (fun f hf ↦
      (resFunctor_map_cIndFunctor_map_apply.{u, v, w} a f).symm.subst
        (motive := (· ∈ Y.obj.ρ.compactInductionMackeyFiltration Q s n))
        (compactInductionMap_mem_compactInductionIn _ hf)) hx

end Filtration

section Graded

variable [NonarchimedeanGroup G] [LocallyCompactSpace G] [SigmaCompactSpace Q]
  [WeaklyLocallyCompactSpace Q] [SeparatelyContinuousMul L]
  {φ : Q →ₜ* L} {ι : L →ₜ* Q} (hι : ∀ l, φ (ι l) = l) (hN : N = (φ : Q →* L).ker)
  (hex : ∀ C : Set N, IsCompact C →
    ∃ U : CompactOpenSubgroup N, HasUnitProOrder A U.toSubgroup ∧ C ⊆ U)
  (U₀ : CompactOpenSubgroup N) (hH : IsClosed (H : Set G)) {k : ℕ} {s : Fin k → G}
  (hs : Injective fun i ↦ DoubleCoset.mk Q H (s i))
  (hopen : ∀ n, IsOpen (mackeyOrbitUnion H Q s n : Set (G ⧸ H)))

variable (i : Fin k) (hdec : ∀ q ∈ (mackeySubgroup (s i) H Q).subgroupOf Q,
  ι (φ q) ∈ (mackeySubgroup (s i) H Q).subgroupOf Q)

/-- The restriction to `Q` of the representation compactly induced from `X`.

By definition of `cIndFunctor` (`TauCeti.SmoothRep.cIndFunctor_obj`) and `resFunctor`
(`TauCeti.SmoothRep.resFunctor_obj_obj`) its representation is the restriction to `Q` of
`X.obj.ρ.compactInduction.toRepresentation`, the representation that
`Representation.compactInductionMackeyFiltration` filters. -/
private abbrev cIndRes (X : SmoothRep.{max v w} A H) : SmoothRep.{max v w} A Q :=
  (resFunctor A (subgroupSubtype Q)).obj ((cIndFunctor.{u, v, w} A H).obj X)

/-- The representation of `Q` on the vectors supported in the orbit of `s H`.

By definition of the two functors, and because `Subgroup.continuousMackeyToH` is exposed, its
representation is `(X.obj.ρ.mackeyRep Q s).compactInduction.toRepresentation`, the target of
`Representation.compactInductionMackeyGradedEquiv`. -/
private abbrev cIndOrbit (Q : Subgroup G) (s : G) (X : SmoothRep.{max v w} A H) :
    SmoothRep.{max v w} A Q :=
  (cIndFunctor.{u, v, w} A ((mackeySubgroup s H Q).subgroupOf Q)).obj
    ((resFunctor A (Subgroup.continuousMackeyToH H Q s)).obj X)

omit [LocallyCompactSpace G] [SigmaCompactSpace Q] [WeaklyLocallyCompactSpace Q]
  [SeparatelyContinuousMul L] in
/-- The two descriptions of the map of orbit representations given by `a` agree: both apply `a` to
the values of a function. -/
private theorem cIndOrbit_map_apply (s : G) {X Y : SmoothRep.{max v w} A H} (a : X ⟶ Y)
    (f : (cIndOrbit.{u, v, w} Q s X).obj) :
    (compactInductionMap (a.hom.hom.res (mackeyToH s H Q)) f : (cIndOrbit.{u, v, w} Q s Y).obj) =
      ((cIndFunctor.{u, v, w} A _).map
        ((resFunctor A (Subgroup.continuousMackeyToH H Q s)).map a)).hom.hom f := by
  refine cIndFunctor_obj_ext.{u, v, w}
    (X := (resFunctor A (Subgroup.continuousMackeyToH H Q s)).obj Y) fun q ↦ ?_
  refine (compactInductionMap_apply_apply (a.hom.hom.res (mackeyToH s H Q)) f q).trans ?_
  rw [IntertwiningMap.coe_res]
  exact ((cIndFunctor_map_hom_hom_apply_val_val.{u, v, w}
    ((resFunctor A (Subgroup.continuousMackeyToH H Q s)).map a) f q).trans
      (resFunctor_map_hom_hom_apply (Subgroup.continuousMackeyToH H Q s) a _)).symm

variable (N ι) in
/-- The graded piece as a Jacquet module. By `gradedEquivJacquet_mk` it does not depend on the
chosen family of subgroups with union `N`. -/
private def gradedEquivJacquet (X : SmoothRep.{max v v' w} A H) :
    ((jacquetMackeyFiltration.{u, v, v', max v' w} N ι X s i).comap
      (jacquetMackeyFiltration.{u, v, v', max v' w} N ι X s (i + 1)).subtype).quotient.Equiv
      ((jacquetFunctor A N ι).obj (cIndOrbit.{u, v, max v' w} Q (s i) X)).obj.ρ :=
  have h := (exists_directed_isOpen_isCompact_hasUnitProOrder_eq_iSup hex).choose_spec.choose_spec
  have := fun j ↦ isCompact_iff_compactSpace.1 (h.2.2 j).2.1
  -- `compactInductionMackeyGradedEquiv` relates the representations that `cIndRes X` and
  -- `cIndOrbit Q (s i) X` have by definition; see the docstrings of the two.
  jacquetImageSubquotientEquiv N ι (V := cIndRes.{u, v, max v' w} X)
    (W := cIndOrbit.{u, v, max v' w} Q (s i) X)
    (X.obj.ρ.compactInductionMackeyGradedEquiv hH hs hopen i) h.1 h.2.1 fun j ↦ (h.2.2 j).2.2

omit [WeaklyLocallyCompactSpace Q] [SeparatelyContinuousMul L] in
/-- The class of `[f]` goes to the class of `q ↦ f (sᵢ⁻¹ q)`. -/
private theorem gradedEquivJacquet_mk (X : SmoothRep.{max v v' w} A H)
    (f : (X.obj.ρ.compactInductionMackeyFiltration Q s (i + 1)).toSubmodule) :
    gradedEquivJacquet.{u, v, v', w} N ι hex hH hs hopen i X
      (Submodule.Quotient.mk ⟨Coinvariants.mk ((cIndRes.{u, v, max v' w} X).obj.ρ.comp N.subtype)
        f.val, mk_mem_jacquetMackeyFiltration.{u, v, v', max v' w} N ι f.property⟩) =
      Coinvariants.mk ((cIndOrbit.{u, v, max v' w} Q (s i) X).obj.ρ.comp N.subtype)
        (X.obj.ρ.compactInductionMackeyGradedEquiv hH hs hopen i (Submodule.Quotient.mk f)) :=
  have h := (exists_directed_isOpen_isCompact_hasUnitProOrder_eq_iSup hex).choose_spec.choose_spec
  have := fun j ↦ isCompact_iff_compactSpace.1 (h.2.2 j).2.1
  -- as in `gradedEquivJacquet`, the two sides are equal to those of the lemma by definition
  jacquetImageSubquotientEquiv_mk (V := cIndRes.{u, v, max v' w} X)
    (W := cIndOrbit.{u, v, max v' w} Q (s i) X)
    (X.obj.ρ.compactInductionMackeyGradedEquiv hH hs hopen i) h.1 h.2.1 (fun j ↦ (h.2.2 j).2.2) f

omit [WeaklyLocallyCompactSpace Q] [SeparatelyContinuousMul L] in
/-- `gradedEquivJacquet` is natural. -/
private theorem gradedEquivJacquet_map {X Y : SmoothRep.{max v v' w} A H} (a : X ⟶ Y)
    (x : (jacquetMackeyFiltration.{u, v, v', max v' w} N ι X s (i + 1)).toSubmodule) :
    gradedEquivJacquet.{u, v, v', w} N ι hex hH hs hopen i Y
      (Submodule.Quotient.mk ⟨_, map_mem_jacquetMackeyFiltration N ι s a x.property⟩) =
      ((jacquetFunctor A N ι).map ((cIndFunctor.{u, v, max v' w} A _).map
        ((resFunctor A (Subgroup.continuousMackeyToH H Q (s i))).map a))).hom.hom
        (gradedEquivJacquet.{u, v, v', w} N ι hex hH hs hopen i X (Submodule.Quotient.mk x)) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨f, hf, rfl⟩ := mem_jacquetMackeyFiltration_iff.1 hx
  have e : (⟨_, map_mem_jacquetMackeyFiltration N ι s a
      (mk_mem_jacquetMackeyFiltration.{u, v, v', max v' w} N ι hf)⟩ :
      (jacquetMackeyFiltration.{u, v, v', max v' w} N ι Y s (i + 1)).toSubmodule) =
      ⟨Coinvariants.mk ((cIndRes.{u, v, max v' w} Y).obj.ρ.comp N.subtype)
        (compactInductionMap a.hom.hom f),
        mk_mem_jacquetMackeyFiltration.{u, v, v', max v' w} N ι
          (compactInductionMap_mem_compactInductionIn _ hf)⟩ :=
    Subtype.ext (jacquetFunctor_map_cIndFunctor_map_mk.{u, v, v', max v' w} N ι a f)
  -- The representations of `cIndRes` and `cIndOrbit` agree with those in the Mackey filtration by
  -- definition, but not syntactically. So the equalities are composed with `Eq.trans` and
  -- `congrArg`, and not rewritten.
  refine (congrArg (fun y ↦ gradedEquivJacquet.{u, v, v', w} N ι hex hH hs hopen i Y
    (Submodule.Quotient.mk y)) e).trans ?_
  refine (gradedEquivJacquet_mk.{u, v, v', w} hex hH hs hopen i Y
    ⟨compactInductionMap a.hom.hom f, compactInductionMap_mem_compactInductionIn _ hf⟩).trans ?_
  refine (congrArg (Coinvariants.mk ((cIndOrbit.{u, v, max v' w} Q (s i) Y).obj.ρ.comp N.subtype))
    (compactInductionMackeyGradedEquiv_compactInductionMap hH hs hopen i a.hom.hom
      ⟨f, hf⟩)).trans ?_
  refine .trans ?_ <| congrArg ((jacquetFunctor A N ι).map ((cIndFunctor.{u, v, max v' w} A _).map
        ((resFunctor A (Subgroup.continuousMackeyToH H Q (s i))).map a))).hom.hom
          (gradedEquivJacquet_mk.{u, v, v', w} hex hH hs hopen i X ⟨f, hf⟩).symm
  refine .trans (congrArg (Coinvariants.mk ((cIndOrbit.{u, v, max v' w} Q (s i) Y).obj.ρ.comp
    N.subtype)) (cIndOrbit_map_apply.{u, v, max v' w} (s i) a _))
      (jacquetFunctor_map_hom_hom_apply_mk N ι ((cIndFunctor.{u, v, max v' w} A _).map
        ((resFunctor A (Subgroup.continuousMackeyToH H Q (s i))).map a)) _).symm

/-- **The geometric lemma.** Let `G` be a locally profinite group, `H` a closed subgroup, and `Q` a
σ-compact locally compact subgroup, with a continuous homomorphism `φ : Q → L` of kernel `N` and a
continuous section `ι : L → Q` of it. Suppose that `N` is exhausted by compact open subgroups of
invertible pro-order, that the `sᵢ` represent different double cosets in `Q \ G / H`, and that the
unions of their first `n` orbits on `G ⧸ H` are open. If `Q ∩ sᵢ H sᵢ⁻¹` is stable under `ι ∘ φ`,
the `i`-th graded piece of the filtration `TauCeti.SmoothRep.jacquetMackeyFiltration` of
`(c-Ind_H^G X)_N` is the value at `X` of `TauCeti.SmoothRep.orbitJacquetFunctor`.

The isomorphism depends on `U₀` through the normalisation of a measure on a quotient of `N`. The
pro-order of `U₀` is invertible because `N` is exhausted by subgroups with this property. -/
def jacquetMackeyGradedEquiv (X : SmoothRep.{max v v' w} A H) :
    ((jacquetMackeyFiltration.{u, v, v', max v' w} N ι X s i).comap
      (jacquetMackeyFiltration.{u, v, v', max v' w} N ι X s (i + 1)).subtype).quotient.Equiv
      ((orbitJacquetFunctor.{u, v, v', w} (U₀.hasUnitProOrder_of_forall_isCompact hex) hH ι
        (s i)).obj X).obj.ρ :=
  -- `orbitJacquetFunctor` is by definition the composite that is the target of
  -- `cIndFunctorJacquetIso`
  (gradedEquivJacquet.{u, v, v', w} N ι hex hH hs hopen i X).trans <|
  equivOfIso <| (SmoothRep.ι A L).mapIso <| (cIndFunctorJacquetIso.{u, v, v', w} hι hN hdec hex
    ((isClosed_mackeySubgroup_subgroupOf Q hH (s i)).preimage continuous_subtypeVal)
      (U₀.hasUnitProOrder_of_forall_isCompact hex)).app
      ((resFunctor A (Subgroup.continuousMackeyToH H Q (s i))).obj X)

/-- By definition, the isomorphism is the composite of `gradedEquivJacquet` and of
`cIndFunctorJacquetIso`. -/
private theorem jacquetMackeyGradedEquiv_apply (X : SmoothRep.{max v v' w} A H) (x) :
    jacquetMackeyGradedEquiv.{u, v, v', w} hι hN hex U₀ hH hs hopen i hdec X x =
      ((cIndFunctorJacquetIso.{u, v, v', w} hι hN hdec hex
        ((isClosed_mackeySubgroup_subgroupOf Q hH (s i)).preimage continuous_subtypeVal)
          (U₀.hasUnitProOrder_of_forall_isCompact hex)).hom.app
          ((resFunctor A (Subgroup.continuousMackeyToH H Q (s i))).obj X)).hom.hom
        (gradedEquivJacquet.{u, v, v', w} N ι hex hH hs hopen i X x) :=
  rfl

/-- **The geometric lemma on classes.** Let `f` be a vector of `c-Ind_H^G X` supported in the first
`i + 1` orbits, and `x` its class in the Jacquet module. The isomorphism sends the class of `x` to
the image under `TauCeti.SmoothRep.cIndFunctorJacquetIso` of the class of the function
`q ↦ f (sᵢ⁻¹ q)` (`Representation.compactInductionMackeyGradedEquiv_mk_apply`). The values of that
image are the integrals in `TauCeti.SmoothRep.cIndFunctorJacquetIso_hom_app_hom_hom_apply_mk`. -/
theorem jacquetMackeyGradedEquiv_mk (X : SmoothRep.{max v v' w} A H)
    (f : (X.obj.ρ.compactInductionMackeyFiltration Q s (i + 1)).toSubmodule)
    (x : (jacquetMackeyFiltration.{u, v, v', max v' w} N ι X s (i + 1)).toSubmodule)
    (hx : Coinvariants.mk (((resFunctor A (subgroupSubtype Q)).obj
        ((cIndFunctor.{u, v, max v' w} A H).obj X)).obj.ρ.comp N.subtype) f.val = x.val) :
    jacquetMackeyGradedEquiv.{u, v, v', w} hι hN hex U₀ hH hs hopen i hdec X
      (Submodule.Quotient.mk x) =
      ((cIndFunctorJacquetIso.{u, v, v', w} hι hN hdec hex
        ((isClosed_mackeySubgroup_subgroupOf Q hH (s i)).preimage continuous_subtypeVal)
          (U₀.hasUnitProOrder_of_forall_isCompact hex)).hom.app
          ((resFunctor A (Subgroup.continuousMackeyToH H Q (s i))).obj X)).hom.hom
        (Coinvariants.mk (((cIndFunctor.{u, v, max v' w} A
          ((mackeySubgroup (s i) H Q).subgroupOf Q)).obj
            ((resFunctor A (Subgroup.continuousMackeyToH H Q (s i))).obj X)).obj.ρ.comp N.subtype)
          (X.obj.ρ.compactInductionMackeyGradedEquiv hH hs hopen i (Submodule.Quotient.mk f))) := by
  have h : gradedEquivJacquet.{u, v, v', w} N ι hex hH hs hopen i X (Submodule.Quotient.mk x) =
      Coinvariants.mk ((cIndOrbit.{u, v, max v' w} Q (s i) X).obj.ρ.comp N.subtype)
        (X.obj.ρ.compactInductionMackeyGradedEquiv hH hs hopen i (Submodule.Quotient.mk f)) := by
    obtain rfl : ⟨_, mk_mem_jacquetMackeyFiltration.{u, v, v', max v' w} N ι f.property⟩ = x :=
      Subtype.ext hx
    exact gradedEquivJacquet_mk.{u, v, v', w} hex hH hs hopen i X f
  rw [jacquetMackeyGradedEquiv_apply, h]

/-- **Naturality of the geometric lemma**: a morphism `a : X → Y` acts on the `i`-th graded piece
through the functor `TauCeti.SmoothRep.orbitJacquetFunctor`. -/
theorem jacquetMackeyGradedEquiv_map {X Y : SmoothRep.{max v v' w} A H} (a : X ⟶ Y)
    (x : (jacquetMackeyFiltration.{u, v, v', max v' w} N ι X s (i + 1)).toSubmodule) :
    jacquetMackeyGradedEquiv.{u, v, v', w} hι hN hex U₀ hH hs hopen i hdec Y
      (Submodule.Quotient.mk ⟨_, map_mem_jacquetMackeyFiltration N ι s a x.property⟩) =
      ((orbitJacquetFunctor.{u, v, v', w} (U₀.hasUnitProOrder_of_forall_isCompact hex) hH ι
        (s i)).map a).hom.hom
        (jacquetMackeyGradedEquiv.{u, v, v', w} hι hN hex U₀ hH hs hopen i hdec X
          (Submodule.Quotient.mk x)) := by
  rw [jacquetMackeyGradedEquiv_apply, jacquetMackeyGradedEquiv_apply, gradedEquivJacquet_map]
  -- `orbitJacquetFunctor` is by definition the composite that is the target of
  -- `cIndFunctorJacquetIso`
  exact congrArg (fun k ↦ k.hom.hom
    (gradedEquivJacquet.{u, v, v', w} N ι hex hH hs hopen i X (Submodule.Quotient.mk x)))
    ((cIndFunctorJacquetIso.{u, v, v', w} hι hN hdec hex
    ((isClosed_mackeySubgroup_subgroupOf Q hH (s i)).preimage continuous_subtypeVal)
        (U₀.hasUnitProOrder_of_forall_isCompact hex)).hom.naturality
          ((resFunctor A (Subgroup.continuousMackeyToH H Q (s i))).map a))

end Graded

end TauCeti.SmoothRep
