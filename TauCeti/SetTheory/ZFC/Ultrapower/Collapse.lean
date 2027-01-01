/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.SetTheory.Class.Collapse
public import TauCeti.ModelTheory.SetTheory.Class.InnerModel
public import TauCeti.Order.Filter.Ultrafilter
public import TauCeti.SetTheory.Cardinal.Measurable.Completeness
public import TauCeti.SetTheory.ZFC.HereditarilyLT
public import TauCeti.SetTheory.ZFC.Ultrapower.Basic
import TauCeti.ModelTheory.SetTheory.Function
import TauCeti.ModelTheory.SetTheory.Ordinal
import TauCeti.Order.Filter.Germ
import TauCeti.SetTheory.ZFC.Ordinal
import TauCeti.SetTheory.ZFC.Rank

/-!
# The collapsed ultrapower of the universe of sets

Let `U` be a countably complete ultrafilter on a `u`-small type `I`. Membership in the ultrapower of
the universe `ZFSet.{u}` by `U` is then well-founded, set-like and extensional, so the ultrapower is
isomorphic to a unique transitive class `M_U`, the range of its transitive collapse. This file
defines `M_U`, the set `U.ultrapowerMk f` represented in it by a function `f : I → ZFSet`, and the
elementary embedding `j_U` of the universe into `M_U`, which sends `x` to the set represented by the
constant function at `x`.

Łoś's theorem computes truth in `M_U` from truth in the universe at almost every index. For `Δ₀`
formulas, which are absolute for transitive classes, truth in `M_U` is moreover truth in the
universe, so being an ordinal, an ordered pair or a function can be read off at almost every index.
In this way `M_U` is seen to be an inner model of ZFC.

An injective `e : I → ZFSet` identifies `I` with a set, and the element `U.ultrapowerMk e` of `M_U`
is a *seed* for `U`: a set `X` belongs to `U` exactly when `U.ultrapowerMk e` is a member of the
image under `j_U` of the set corresponding to `X`, and every element of `M_U` is the value at
`U.ultrapowerMk e` of the image under `j_U` of a function on `I`. Hence `j_U` is the identity only
when `U` is principal.

If `U` is `κ`-complete, then `j_U` fixes every set hereditarily of cardinality below `κ`, in
particular every ordinal below `κ`. If moreover some `f : I → κ` is constant on no set of `U`, as
happens when `U` is nonprincipal and `κ` is its completeness, then `j_U` moves `κ`. Here `κ` is a
cardinal in the universe of `I`, which need not be that of the sets, so these statements compare
cardinals and ordinals through `Cardinal.lift` and `Ordinal.lift`.

## Main declarations

* `Ultrafilter.ultrapowerMk`: the element of the collapsed ultrapower represented by a function.
* `Ultrafilter.ultrapowerClass`: the collapsed ultrapower `M_U`, a transitive class.
* `Ultrafilter.ultrapowerEquiv`: the isomorphism from the ultrapower onto `M_U`.
* `Ultrafilter.embedding`: the elementary embedding `j_U` of the universe into `M_U`.
* `Ultrafilter.ultrapowerMk_eq_ultrapowerMk_iff`, `Ultrafilter.ultrapowerMk_mem_ultrapowerMk_iff`,
  `Ultrafilter.realize_ultrapowerMk_iff`, `Ultrafilter.realize_ultrapowerMk_iff_of_isDeltaZero`:
  Łoś's theorem for the collapsed ultrapower.
* `Ultrafilter.isInnerModel_ultrapowerClass`: `M_U` is an inner model.
* `Ultrafilter.model_zfc_ultrapowerClass`: `M_U` is a model of ZFC.
* `Ultrafilter.mem_iff_ultrapowerMk_mem_embedding`,
  `Ultrafilter.exists_isFunc_pair_ultrapowerMk_mem_embedding`: the seed of `U` determines `U` and
  generates `M_U`.
* `Ultrafilter.mapEmbedding`: the elementary embedding of the ultrapower by an image of `U` into the
  ultrapower by `U`.
* `Ultrafilter.forall_embedding_apply_eq_iff`: `j_U` is the identity exactly when `U` is principal.
* `Ultrafilter.embedding_apply_eq_of_mem_hereditarilyLT`, `Ultrafilter.ord_lt_rank_embedding`:
  the action of `j_U` below and at `κ` for a `κ`-complete `U`.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 17
  (the ultrapower of the universe).
* Akihiro Kanamori and Menachem Magidor, *The evolution of large cardinal axioms in set theory*,
  in Higher Set Theory, Lecture Notes in Mathematics 669, Springer (1978), §2.
-/

public section

open Cardinal Filter FirstOrder FirstOrder.Language

universe u v w

namespace Ultrafilter

variable {I : Type v} [Small.{u} I]

section Defs

variable (U : Ultrafilter I) [CountableInterFilter (U : Filter I)]

/-- The element of the collapsed ultrapower of the universe represented by `f : I → ZFSet`: the
transitive collapse of the class of `f` in the ultrapower. -/
noncomputable def ultrapowerMk (f : I → ZFSet.{u}) : ZFSet.{u} :=
  WellFounded.collapse U.ultrapowerMem (f : (U : Filter I).Product fun _ ↦ ZFSet.{u})

/-- The collapsed ultrapower `M_U` of the universe of sets by a countably complete ultrafilter `U`:
the class of the sets `U.ultrapowerMk f`, for `f : I → ZFSet`. -/
noncomputable def ultrapowerClass : ZFClass.{u} :=
  Set.range U.ultrapowerMk

/-- The set represented by `f` is the transitive collapse of the class of `f` in the ultrapower. -/
theorem ultrapowerMk_def (f : I → ZFSet.{u}) :
    U.ultrapowerMk f =
      WellFounded.collapse U.ultrapowerMem (f : (U : Filter I).Product fun _ ↦ ZFSet.{u}) :=
  (rfl)

/-- The range of the transitive collapse of the ultrapower is the collapsed ultrapower. -/
theorem range_collapse_ultrapowerMem :
    (Set.range (WellFounded.collapse U.ultrapowerMem) : ZFClass.{u}) = U.ultrapowerClass :=
  (Quotient.mk_surjective.range_comp _).symm

end Defs

variable {U : Ultrafilter I} [CountableInterFilter (U : Filter I)]

/-- The elements of the collapsed ultrapower are the sets represented by functions. -/
theorem mem_ultrapowerClass {x : ZFSet.{u}} : x ∈ U.ultrapowerClass ↔ ∃ f, U.ultrapowerMk f = x :=
  Iff.rfl

/-- The set represented by a function belongs to the collapsed ultrapower. -/
@[simp]
theorem ultrapowerMk_mem_ultrapowerClass (f : I → ZFSet.{u}) :
    U.ultrapowerMk f ∈ U.ultrapowerClass :=
  Set.mem_range_self f

/-- Two functions represent the same element of the collapsed ultrapower exactly when they agree
almost everywhere. -/
@[simp]
theorem ultrapowerMk_eq_ultrapowerMk_iff {f g : I → ZFSet.{u}} :
    U.ultrapowerMk f = U.ultrapowerMk g ↔ ∀ᶠ i in U, f i = g i :=
  (WellFounded.collapse_injective_iff.2
    fun _ _ ↦ U.eq_of_forall_ultrapowerMem_iff).eq_iff.trans Product.coe_eq_coe

/-- **Łoś's theorem for membership in the collapsed ultrapower**. -/
@[simp]
theorem ultrapowerMk_mem_ultrapowerMk_iff {f g : I → ZFSet.{u}} :
    U.ultrapowerMk f ∈ U.ultrapowerMk g ↔ ∀ᶠ i in U, f i ∈ g i :=
  (WellFounded.collapse_mem_collapse_iff
    fun _ _ ↦ U.eq_of_forall_ultrapowerMem_iff).trans (ultrapowerMem_coe f g)

variable (U)

/-- The collapsed ultrapower is a transitive class. -/
theorem isTransitive_ultrapowerClass : U.ultrapowerClass.IsTransitive :=
  U.range_collapse_ultrapowerMem ▸ WellFounded.isTransitive_range_collapse U.ultrapowerMem

/-- The transitive collapse, as an isomorphism of structures for the language of set theory from the
ultrapower of the universe onto the collapsed ultrapower. -/
noncomputable def ultrapowerEquiv :
    ((U : Filter I).Product fun _ ↦ ZFSet.{u}) ≃[Language.set] U.ultrapowerClass :=
  (ZFClass.equivOfEq U.range_collapse_ultrapowerMem).comp
    (WellFounded.collapseEquiv relMap_mem_iff_ultrapowerMem
      fun _ _ ↦ U.eq_of_forall_ultrapowerMem_iff)

/-- The isomorphism `Ultrafilter.ultrapowerEquiv` sends the class of `f` to `U.ultrapowerMk f`. -/
@[simp]
theorem ultrapowerEquiv_coe (f : I → ZFSet.{u}) :
    U.ultrapowerEquiv (f : (U : Filter I).Product fun _ ↦ ZFSet.{u}) =
      ⟨U.ultrapowerMk f, ultrapowerMk_mem_ultrapowerClass f⟩ :=
  Subtype.ext <| (ZFClass.coe_equivOfEq_apply _ _).trans
    (WellFounded.coe_collapseEquiv_apply _ _ _)

/-- The inverse of `Ultrafilter.ultrapowerEquiv` sends `U.ultrapowerMk f` to the class of `f`. -/
@[simp]
theorem ultrapowerEquiv_symm_ultrapowerMk (f : I → ZFSet.{u}) :
    U.ultrapowerEquiv.symm ⟨U.ultrapowerMk f, ultrapowerMk_mem_ultrapowerClass f⟩ =
      (f : (U : Filter I).Product fun _ ↦ ZFSet.{u}) := by
  rw [← ultrapowerEquiv_coe]
  exact U.ultrapowerEquiv.symm_apply_apply _

/-- The elementary embedding `j_U` of the universe of sets into its collapsed ultrapower by `U`. It
sends a set `x` to the set represented by the constant function at `x`. -/
noncomputable def embedding : ZFSet.{u} ↪ₑ[Language.set] U.ultrapowerClass :=
  U.ultrapowerEquiv.toElementaryEmbedding.comp (Ultraproduct.diagonal Language.set U ZFSet.{u})

/-- The embedding `j_U` sends `x` to the set represented by the constant function at `x`. -/
@[simp]
theorem coe_embedding_apply (x : ZFSet.{u}) :
    (U.embedding x : ZFSet.{u}) = U.ultrapowerMk fun _ ↦ x := by
  simp [embedding]

/-- The collapsed ultrapower of the universe is a model of ZFC. -/
instance model_zfc_ultrapowerClass : U.ultrapowerClass ⊨ Theory.zfc :=
  (U.embedding.theory_model_iff _).1 inferInstance

variable {U}

/-- The members of the set represented by `g` are the sets represented by the functions whose
values are members of those of `g` almost everywhere. -/
theorem mem_ultrapowerMk_iff {g : I → ZFSet.{u}} {x : ZFSet.{u}} :
    x ∈ U.ultrapowerMk g ↔ ∃ f, (∀ᶠ i in U, f i ∈ g i) ∧ U.ultrapowerMk f = x := by
  constructor
  · intro hx
    obtain ⟨f, rfl⟩ :=
      U.isTransitive_ultrapowerClass.mem_trans hx (ultrapowerMk_mem_ultrapowerClass g)
    exact ⟨f, ultrapowerMk_mem_ultrapowerMk_iff.1 hx, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ultrapowerMk_mem_ultrapowerMk_iff.2 hf

/-! ### Łoś's theorem -/

section Los

variable {α : Type*}

/-- **Łoś's theorem** for the collapsed ultrapower: a formula holds in it at the sets represented by
the functions `f k` exactly when it holds in the universe at the sets `f k i` for almost every
`i`. -/
theorem realize_ultrapowerMk_iff (φ : Language.set.Formula α) (f : α → I → ZFSet.{u}) :
    φ.Realize (fun k ↦
        (⟨U.ultrapowerMk (f k), ultrapowerMk_mem_ultrapowerClass _⟩ : U.ultrapowerClass)) ↔
      ∀ᶠ i in U, φ.Realize fun k ↦ f k i := by
  simp_rw [← ultrapowerEquiv_coe]
  exact (StrongHomClass.realize_formula U.ultrapowerEquiv φ).trans
    (Ultraproduct.realize_formula_cast φ f)

/-- **Łoś's theorem for `Δ₀` formulas**: a `Δ₀` formula holds in the universe at the sets
represented by the functions `f k` exactly when it holds in the universe at the sets `f k i` for
almost every `i`. -/
theorem realize_ultrapowerMk_iff_of_isDeltaZero {φ : Language.set.Formula α} (hφ : φ.IsDeltaZero)
    (f : α → I → ZFSet.{u}) :
    φ.Realize (fun k ↦ U.ultrapowerMk (f k)) ↔ ∀ᶠ i in U, φ.Realize fun k ↦ f k i :=
  (U.isTransitive_ultrapowerClass.formula_realize_val_comp hφ).trans (realize_ultrapowerMk_iff φ f)

end Los

/-- A function represents an ordinal exactly when almost all of its values are ordinals. -/
@[simp]
theorem isOrdinal_ultrapowerMk_iff {f : I → ZFSet.{u}} :
    (U.ultrapowerMk f).IsOrdinal ↔ ∀ᶠ i in U, (f i).IsOrdinal := by
  simpa using realize_ultrapowerMk_iff_of_isDeltaZero (U := U)
    Language.set.isDeltaZero_isOrdinalFormula fun _ ↦ f

/-- The ordered pair of the sets represented by `f` and `g` is represented by the function whose
values are the ordered pairs of the values of `f` and `g`. -/
theorem pair_ultrapowerMk (f g : I → ZFSet.{u}) :
    ZFSet.pair (U.ultrapowerMk f) (U.ultrapowerMk g) =
      U.ultrapowerMk fun i ↦ ZFSet.pair (f i) (g i) := by
  simpa [eq_comm] using realize_ultrapowerMk_iff_of_isDeltaZero (U := U)
    Language.set.isDeltaZero_pairFormula ![f, g, fun i ↦ ZFSet.pair (f i) (g i)]

/-- A function represents the graph of a function from `U.ultrapowerMk x` to `U.ultrapowerMk y`
exactly when almost all of its values are graphs of functions from `x i` to `y i`. -/
@[simp]
theorem isFunc_ultrapowerMk_iff {x y f : I → ZFSet.{u}} :
    ZFSet.IsFunc (U.ultrapowerMk x) (U.ultrapowerMk y) (U.ultrapowerMk f) ↔
      ∀ᶠ i in U, ZFSet.IsFunc (x i) (y i) (f i) := by
  simpa using realize_ultrapowerMk_iff_of_isDeltaZero (U := U)
    Language.set.isDeltaZero_isFuncFormula ![x, y, f]

/-! ### The collapsed ultrapower as an inner model -/

variable (U) in
/-- The embedding `j_U` does not lower the rank of a set. In particular `α ≤ j_U α` for every
ordinal `α`. -/
theorem rank_le_rank_embedding (x : ZFSet.{u}) : x.rank ≤ (U.embedding x : ZFSet.{u}).rank := by
  exact ZFSet.rank_le_rank_apply (j := fun x ↦ U.embedding x) (fun x y hxy ↦ by simp [hxy]) x

variable (U) in
/-- The collapsed ultrapower of the universe by a countably complete ultrafilter is an inner
model. -/
theorem isInnerModel_ultrapowerClass : U.ultrapowerClass.IsInnerModel :=
  U.isTransitive_ultrapowerClass.isInnerModel_of_elementaryEmbedding U.embedding

/-! ### Seeds -/

section Seed

variable {e : I → ZFSet.{u}}

/-- **The seed determines the ultrafilter**: for an injective `e : I → ZFSet`, a set `X` belongs to
`U` exactly when the set represented by `e` is a member of `j_U {e i | i ∈ X}`. -/
theorem mem_iff_ultrapowerMk_mem_embedding (he : Function.Injective e) {X : Set I} :
    X ∈ U ↔ U.ultrapowerMk e ∈ (U.embedding (ZFSet.range fun i : X ↦ e i) : ZFSet.{u}) := by
  simp [he.eq_iff, Filter.Eventually]

/-- **The seed generates the ultrapower**: for an injective `e : I → ZFSet`, every element of the
collapsed ultrapower is the value at the set represented by `e` of `j_U F`, for some function `F`
whose domain is the set of the values of `e`. The set `j_U F` is again a function, so the ordered
pair determines this value. -/
theorem exists_isFunc_pair_ultrapowerMk_mem_embedding (he : Function.Injective e) {y : ZFSet.{u}}
    (hy : y ∈ U.ultrapowerClass) :
    ∃ B F : ZFSet.{u}, ZFSet.IsFunc (ZFSet.range e) B F ∧
      ZFSet.IsFunc (U.embedding (ZFSet.range e)) (U.embedding B) (U.embedding F) ∧
      ZFSet.pair (U.ultrapowerMk e) y ∈ (U.embedding F : ZFSet.{u}) := by
  obtain ⟨f, rfl⟩ := mem_ultrapowerClass.1 hy
  have hf (a : ZFSet.range e) : Function.extend e f (fun _ ↦ ∅) a.val ∈ ZFSet.range f := by
    obtain ⟨i, hi⟩ := ZFSet.mem_range.1 a.property
    rw [← hi, he.extend_apply]
    exact ZFSet.mem_range_self i
  have hF := ZFSet.isFunc_range_pair fun a : ZFSet.range e ↦ ⟨_, hf a⟩
  refine ⟨_, _, hF, by simp [hF], ?_⟩
  rw [pair_ultrapowerMk, coe_embedding_apply, ultrapowerMk_mem_ultrapowerMk_iff]
  exact .of_forall fun i ↦ ZFSet.mem_range.2
    ⟨⟨e i, ZFSet.mem_range_self i⟩, by simp only [he.extend_apply]⟩

end Seed

/-! ### Change of index -/

section Map

variable (U) {J : Type w} [Small.{u} J] (h : I → J)

/-- The elementary embedding of the collapsed ultrapower by the image of `U` under `h : I → J` into
the collapsed ultrapower by `U`, sending the set represented by `f : J → ZFSet` to the one
represented by `f ∘ h`. It is the change of index `FirstOrder.Language.Ultraproduct.mapEmbedding` of
the ultrapowers, read in their collapses. -/
noncomputable def mapEmbedding : (U.map h).ultrapowerClass ↪ₑ[Language.set] U.ultrapowerClass :=
  U.ultrapowerEquiv.toElementaryEmbedding.comp <|
    (Ultraproduct.mapEmbedding Language.set U ZFSet.{u} h).comp
      (U.map h).ultrapowerEquiv.symm.toElementaryEmbedding

/-- The embedding `Ultrafilter.mapEmbedding` sends the set represented by `f` to the set represented
by `f ∘ h`. -/
@[simp]
theorem mapEmbedding_ultrapowerMk (f : J → ZFSet.{u}) :
    U.mapEmbedding h ⟨(U.map h).ultrapowerMk f, ultrapowerMk_mem_ultrapowerClass f⟩ =
      ⟨U.ultrapowerMk (f ∘ h), ultrapowerMk_mem_ultrapowerClass _⟩ := by
  simp only [mapEmbedding, ElementaryEmbedding.comp_apply, Equiv.coe_toElementaryEmbedding,
    ultrapowerEquiv_symm_ultrapowerMk, Ultraproduct.mapEmbedding_coe, ultrapowerEquiv_coe]

/-- The change of index sends the image of a set in the collapsed ultrapower by `U.map h` to its
image in the collapsed ultrapower by `U`. -/
@[simp]
theorem mapEmbedding_embedding (x : ZFSet.{u}) :
    U.mapEmbedding h ((U.map h).embedding x) = U.embedding x := by
  have hx : (U.map h).embedding x =
      ⟨(U.map h).ultrapowerMk fun _ ↦ x, ultrapowerMk_mem_ultrapowerClass _⟩ :=
    Subtype.ext ((U.map h).coe_embedding_apply x)
  rw [hx, mapEmbedding_ultrapowerMk]
  exact Subtype.ext (U.coe_embedding_apply x).symm

/-- The change of index commutes with the embeddings of the universe. -/
@[simp]
theorem mapEmbedding_comp_embedding :
    (U.mapEmbedding h).comp (U.map h).embedding = U.embedding :=
  ElementaryEmbedding.ext fun x ↦
    (ElementaryEmbedding.comp_apply _ _ x).trans (U.mapEmbedding_embedding h x)

end Map

/-! ### Principal ultrafilters -/

/-- Along a principal ultrafilter `pure a`, a function represents its value at `a`. -/
@[simp]
theorem ultrapowerMk_pure (a : I) (f : I → ZFSet.{u}) :
    (pure a : Ultrafilter I).ultrapowerMk f = f a := by
  -- The collapsed ultrapower is isomorphic to the universe, and transitive classes are rigid.
  let e : (pure a : Ultrafilter I).ultrapowerClass ≃[Language.set] ZFSet.{u} :=
    (Ultraproduct.diagonalEquivPure Language.set ZFSet.{u} a).symm.comp
      (pure a : Ultrafilter I).ultrapowerEquiv.symm
  have he : e ⟨_, ultrapowerMk_mem_ultrapowerClass f⟩ = f a := by
    rw [Equiv.comp_apply, ultrapowerEquiv_symm_ultrapowerMk,
      Ultraproduct.diagonalEquivPure_symm_apply]
  -- The universal class is the structure on the top substructure of the universe.
  exact ((pure a : Ultrafilter I).isTransitive_ultrapowerClass.coe_equiv_apply
    ZFClass.isTransitive_univ (Substructure.topEquiv.symm.comp e) _).symm.trans he

/-- The collapsed ultrapower by a principal ultrafilter is the universe. -/
@[simp]
theorem ultrapowerClass_pure (a : I) :
    (pure a : Ultrafilter I).ultrapowerClass = (Set.univ : ZFClass.{u}) :=
  Set.eq_univ_of_forall fun x ↦ mem_ultrapowerClass.2 ⟨fun _ ↦ x, ultrapowerMk_pure a _⟩

/-- The embedding `j_U` moves no set exactly when `U` is principal. -/
theorem forall_embedding_apply_eq_iff :
    (∀ x : ZFSet.{u}, (U.embedding x : ZFSet.{u}) = x) ↔ ∃ a, U = pure a := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := ZFSet.exists_injective_of_small.{u} I
    -- The seed `U.ultrapowerMk e` belongs to `j_U E = E`, for `E` the set of the values of `e`.
    have hmem : U.ultrapowerMk e ∈ (U.embedding (ZFSet.range e) : ZFSet.{u}) := by simp
    rw [h, ZFSet.mem_range] at hmem
    obtain ⟨a, ha⟩ := hmem
    rw [← h (e a), coe_embedding_apply, ultrapowerMk_eq_ultrapowerMk_iff] at ha
    exact ⟨a, eq_of_le (Filter.le_pure_iff.2 (ha.mono fun _ hi ↦ (he hi).symm))⟩
  · rintro ⟨a, rfl⟩ x
    simp

/-! ### The action of the embedding below and at the completeness -/

section Complete

variable {κ : Cardinal.{v}} [CardinalInterFilter (U : Filter I) κ]

/-- If `U` is `κ`-complete and `x` has fewer than `κ` members, then the members of `j_U x` are the
images under `j_U` of the members of `x`. -/
theorem embedding_apply_eq_range_of_card_lt {x : ZFSet.{u}}
    (hx : Cardinal.lift.{v} x.card < Cardinal.lift.{u} κ) :
    (U.embedding x : ZFSet.{u}) = ZFSet.range fun y : x ↦ (U.embedding y : ZFSet.{u}) := by
  ext z
  simp only [coe_embedding_apply, mem_ultrapowerMk_iff, ZFSet.mem_range]
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hJ : Cardinal.lift.{v} #x < Cardinal.lift.{u + 1} κ := by
      simpa [ZFSet.cardinalMk_coe_sort] using Cardinal.lift_lt.{_, u + 1}.2 hx
    have hU : (⋃ y : x, {i | f i = y}) ∈ U :=
      Filter.mem_of_superset hf fun i hi ↦ Set.mem_iUnion.2 ⟨⟨f i, hi⟩, rfl⟩
    obtain ⟨y, hy⟩ := (cardinal_iUnion_mem_iff_lift hJ).1 hU
    exact ⟨y, ultrapowerMk_eq_ultrapowerMk_iff.2 (Filter.Eventually.mono hy fun _ ↦ Eq.symm)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨_, .of_forall fun _ ↦ y.property, rfl⟩

/-- If `U` is `κ`-complete and `μ ≤ κ`, then `j_U` fixes every set hereditarily of cardinality below
`μ`. -/
theorem embedding_apply_eq_of_mem_hereditarilyLT {μ : Cardinal.{u}}
    (hμ : Cardinal.lift.{v} μ ≤ Cardinal.lift.{u} κ) {x : ZFSet.{u}}
    (hx : x ∈ ZFSet.hereditarilyLT μ) : (U.embedding x : ZFSet.{u}) = x := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    rw [embedding_apply_eq_range_of_card_lt (κ := κ)
      ((Cardinal.lift_lt.2 (ZFSet.card_lt_of_mem_hereditarilyLT hx)).trans_le hμ)]
    ext z
    simp only [ZFSet.mem_range, Subtype.exists]
    have h (y : ZFSet.{u}) (hy : y ∈ x) : (U.embedding y : ZFSet.{u}) = y :=
      ih y hy ((ZFSet.isTransitive_hereditarilyLT μ).mem_trans hy hx)
    grind

/-- If `U` is `κ`-complete, then `j_U` fixes every ordinal below `κ`. -/
theorem embedding_toZFSet_of_lt_ord {a : Ordinal.{u}}
    (ha : Ordinal.lift.{v} a < Ordinal.lift.{u} κ.ord) :
    (U.embedding a.toZFSet : ZFSet.{u}) = a.toZFSet := by
  rw [Cardinal.lift_ord, Cardinal.lt_ord, ← Ordinal.lift_card] at ha
  refine embedding_apply_eq_of_mem_hereditarilyLT (κ := κ) (μ := Order.succ a.card) ?_
    (ZFSet.toZFSet_mem_hereditarilyLT_iff.2 (Cardinal.lt_ord.2 (Order.lt_succ _)))
  rw [Cardinal.lift_succ]
  exact Order.succ_le_of_lt ha

/-- If `U` is `κ`-complete and the ordinal-valued function `f` is constant on no set of `U`, then
the ordinal represented by `f` is at least `κ`. -/
theorem ord_le_rank_ultrapowerMk {f : I → Ordinal.{u}} (hf : ∀ a, U.map f ≠ pure a) :
    Ordinal.lift.{u} κ.ord ≤ Ordinal.lift.{v} (U.ultrapowerMk fun i ↦ (f i).toZFSet).rank := by
  by_contra! hlt
  have hord : (U.ultrapowerMk fun i ↦ (f i).toZFSet).IsOrdinal := by
    simp [ZFSet.isOrdinal_toZFSet]
  have h := (embedding_toZFSet_of_lt_ord (U := U) hlt).trans hord.toZFSet_rank_eq
  rw [coe_embedding_apply, ultrapowerMk_eq_ultrapowerMk_iff] at h
  exact hf _ (map_eq_pure_iff.2 (h.mono fun _ hi ↦ (Ordinal.toZFSet_injective hi).symm))

/-- If `U` is `κ`-complete and some ordinal-valued function with values below `b` is constant on no
set of `U`, then the ordinal `j_U b` is greater than `κ`. For `b = κ` this says that `j_U` moves
`κ`. -/
theorem ord_lt_rank_embedding {f : I → Ordinal.{u}} (hf : ∀ a, U.map f ≠ pure a)
    {b : Ordinal.{u}} (hb : ∀ᶠ i in U, f i < b) :
    Ordinal.lift.{u} κ.ord < Ordinal.lift.{v} (U.embedding b.toZFSet : ZFSet.{u}).rank := by
  refine (ord_le_rank_ultrapowerMk hf).trans_lt (Ordinal.lift_lt.2 (ZFSet.rank_lt_of_mem ?_))
  rw [coe_embedding_apply, ultrapowerMk_mem_ultrapowerMk_iff]
  exact hb.mono fun _ ↦ Ordinal.toZFSet_mem_toZFSet_iff.2

omit [CardinalInterFilter (U : Filter I) κ] in
/-- If `U` is nonprincipal, then `j_U` moves the completeness of `U`. By
`Ultrafilter.embedding_toZFSet_of_lt_ord` it is the least ordinal moved. The completeness is a
cardinal in the universe of `I`, and `μ` is the same cardinal in the universe of the sets; it exists
by `Ultrafilter.completeness_le_mk`, since `I` is `u`-small. -/
theorem ord_completeness_lt_rank_embedding {μ : Cardinal.{u}}
    (hμ : Cardinal.lift.{v} μ = Cardinal.lift.{u} U.completeness) (hU : ∀ a, U ≠ pure a) :
    μ.ord < (U.embedding μ.ord.toZFSet : ZFSet.{u}).rank := by
  have := U.cardinalInterFilter_completeness
  obtain ⟨f, -, hf⟩ := U.exists_map_completeness hU
  obtain ⟨e⟩ : Nonempty (U.completeness.ord.ToType ≃ μ.ord.ToType) :=
    Cardinal.lift_mk_eq'.1 (by simpa using hμ.symm)
  have h := ord_lt_rank_embedding (U := U) (κ := U.completeness) (b := μ.ord)
    (f := fun i ↦ (e (f i) : Ordinal.{u})) (fun a ha ↦ ?_)
    (.of_forall fun i ↦ (e (f i)).toOrd.property)
  · rwa [Cardinal.lift_ord, ← hμ, ← Cardinal.lift_ord, Ordinal.lift_lt] at h
  · have ha := map_eq_pure_iff.1 ha
    obtain ⟨i, hi⟩ := U.nonempty_of_mem ha
    exact hf (f i) (map_eq_pure_iff.2 <| U.mem_of_superset ha fun _ hj ↦
      e.injective <| Ordinal.ToType.mk.symm.injective <| Subtype.ext <| hj.trans hi.symm)

end Complete

end Ultrafilter
