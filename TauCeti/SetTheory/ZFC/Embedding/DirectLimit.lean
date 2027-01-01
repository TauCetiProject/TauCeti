/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.DirectLimit
public import TauCeti.ModelTheory.ModelExistence.ElementaryEmbedding
public import TauCeti.ModelTheory.SetTheory.Class.Collapse
public import TauCeti.ModelTheory.SetTheory.DirectLimit
public import TauCeti.ModelTheory.SetTheory.Ordinal
import TauCeti.ModelTheory.Basic
import TauCeti.SetTheory.ZFC.Ordinal

/-!
# Direct limits of elementary embeddings between transitive classes

Given a nonempty, small, directed system of transitive classes `M i` of sets with elementary
transition embeddings `f i k : M i ↪[Language.set] M k`, the direct limit
`FirstOrder.Language.DirectLimit (fun i ↦ M i) f` is a structure for the language of set theory.
Its membership relation is extensional and set-like by the general results in
`TauCeti.ModelTheory.SetTheory.DirectLimit`.

When membership in the direct limit is well-founded, its Mostowski collapse
`FirstOrder.Language.DirectLimit.collapseClass` is a transitive class `M_∞` isomorphic to the
direct limit (`FirstOrder.Language.DirectLimit.collapseEquiv`). Composing this isomorphism with
Tarski's elementary chain lemma `FirstOrder.Language.DirectLimit.elementaryOf` gives elementary
embeddings `j_{i∞} : M i ↪ₑ[Language.set] M_∞` (`FirstOrder.Language.DirectLimit.collapseOf`)
that commute with the transition maps and jointly cover `M_∞`. By uniqueness of the Mostowski
collapse, if a compatible family of embeddings jointly covers a transitive class `P`, then
`M_∞ = P` and the collapsed stage maps coincide with the given embeddings. Any compatible family
of elementary embeddings into an arbitrary structure `P` factors uniquely through an elementary
embedding `M_∞ ↪ₑ[Language.set] P` (`FirstOrder.Language.DirectLimit.collapseLift`).

Finally, the ordinals of `M_∞` are exactly the images of ordinals of the stages, and for an
ordinal `α` of `M i` its image `j_{i∞} α` is the least ordinal strictly above `j_{k∞} γ` for all
`k ≥ i` and all ordinals `γ` below the image of `α` in `M k`
(`FirstOrder.Language.DirectLimit.isLeast_rank_collapseOf_toZFSet`).

## Main declarations

* `FirstOrder.Language.DirectLimit.small_relMap_mem_class`: set-likeness of membership in a direct
  limit of a small directed system of classes of sets.
* `FirstOrder.Language.DirectLimit.collapseClass`,
  `FirstOrder.Language.DirectLimit.collapseClass_eq_range`,
  `FirstOrder.Language.DirectLimit.mem_collapseClass_iff`,
  `FirstOrder.Language.DirectLimit.isTransitive_collapseClass`: the collapsed transitive class
  `M_∞` and its range/membership characterizations.
* `FirstOrder.Language.DirectLimit.collapseEquiv`,
  `FirstOrder.Language.DirectLimit.coe_collapseEquiv_apply`,
  `FirstOrder.Language.DirectLimit.collapseOf`: the isomorphism between the direct limit and
  `M_∞`, and the elementary stage embeddings `j_{i∞}`.
* `FirstOrder.Language.DirectLimit.collapseClass_eq_of_surjective`,
  `FirstOrder.Language.DirectLimit.coe_collapseEquiv_of_eq_of_surjective`: identification of the
  collapsed direct limit with a transitive class covered by a compatible family of embeddings.
* `FirstOrder.Language.DirectLimit.collapseLift`,
  `FirstOrder.Language.DirectLimit.collapseLift_collapseEquiv`,
  `FirstOrder.Language.DirectLimit.collapseLift_unique`,
  `FirstOrder.Language.DirectLimit.collapse_elementaryEmbedding_ext`: universal property of `M_∞`.
* `FirstOrder.Language.DirectLimit.isOrdinal_collapseOf_iff`,
  `FirstOrder.Language.DirectLimit.exists_collapseOf_toZFSet`,
  `FirstOrder.Language.DirectLimit.lt_rank_collapseOf_toZFSet_iff`,
  `FirstOrder.Language.DirectLimit.isLeast_rank_collapseOf_toZFSet`,
  `FirstOrder.Language.DirectLimit.coe_collapseOf_toZFSet_eq_of_isLeast_rank`,
  `FirstOrder.Language.DirectLimit.coe_collapseOf_toZFSet_eq_self`: ordinals in `M_∞`.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 17 (direct
  limits of transitive models).
* Akihiro Kanamori, *The Higher Infinite*, 2nd ed., Springer (2009), §5 (elementary embeddings
  and direct limits).
* Katrin Tent and Martin Ziegler, *A Course in Model Theory*, Cambridge University Press (2012),
  Theorem 2.1.4 (the elementary chain lemma).
-/

public section

universe u v

open FirstOrder FirstOrder.Language Structure

namespace FirstOrder.Language.DirectLimit

/-! ### Collapsing a well-founded direct limit of transitive classes -/

section Collapse

variable {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [Small.{u} ι]
  {M : ι → ZFClass.{u}}
  {f : ∀ i k, i ≤ k → M i ↪[Language.set] M k}
  [DirectedSystem (fun i ↦ M i) fun i k h ↦ f i k h]

/-- Membership in the direct limit of a small directed system of classes of sets is set-like. -/
instance small_relMap_mem_class (x : DirectLimit (fun i ↦ M i) f) :
    Small.{u} {y : DirectLimit (fun i ↦ M i) f // RelMap Language.mem ![y, x]} :=
  small_relMap_mem (G := fun i ↦ M i) (f := f) (fun i a ↦
    (small_congr (Equiv.subtypeEquivRight fun _ ↦ ZFClass.relMap_mem _)).2
      (ZFClass.small_mem (M i) a)) x

variable (M f) in
/-- The transitive class obtained by collapsing a well-founded direct limit of a small directed
system of classes of sets. -/
noncomputable def collapseClass
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y]) :
    ZFClass.{u} :=
  Set.range (@WellFounded.collapse.{u} _
    (fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y]) hwf _)

/-- The collapsed direct limit is the range of `WellFounded.collapse` on the direct limit. -/
theorem collapseClass_eq_range
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y]) :
    collapseClass M f hwf = Set.range (@WellFounded.collapse.{u} _
      (fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y]) hwf _) := by
  unfold collapseClass
  rfl

/-- A set belongs to the collapsed direct limit exactly when it is the collapse of some element of
the direct limit. -/
theorem mem_collapseClass_iff
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {z : ZFSet.{u}} :
    z ∈ collapseClass M f hwf ↔ ∃ x : DirectLimit (fun i ↦ M i) f,
      @WellFounded.collapse.{u} _
        (fun a b : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![a, b]) hwf _ x = z := by
  rw [collapseClass_eq_range, Set.mem_range]

/-- The collapsed direct limit is a transitive class. -/
theorem isTransitive_collapseClass
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y]) :
    (collapseClass M f hwf).IsTransitive :=
  letI := hwf
  WellFounded.isTransitive_range_collapse _

/-- The collapsing isomorphism from a well-founded direct limit of transitive classes onto its
collapsed transitive class `DirectLimit.collapseClass`. -/
noncomputable def collapseEquiv (hM : ∀ i, (M i).IsTransitive)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y]) :
    DirectLimit (fun i ↦ M i) f ≃[Language.set] collapseClass M f hwf :=
  letI := hwf
  WellFounded.collapseEquiv.{u} set.relMap_mem_iff_vec fun _ _ ↦
    eq_of_forall_relMap_mem_iff (G := fun i ↦ M i) (f := f) fun i ↦
      set.realize_extensionality.1 (hM i).realize_extensionality

/-- The collapsing isomorphism `DirectLimit.collapseEquiv` sends each element to its
`WellFounded.collapse`. -/
@[simp]
theorem coe_collapseEquiv_apply (hM : ∀ i, (M i).IsTransitive)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    (x : DirectLimit (fun i ↦ M i) f) :
    (collapseEquiv hM hwf x : ZFSet.{u}) = @WellFounded.collapse.{u} _
      (fun a b : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![a, b]) hwf _ x := by
  let := hwf
  exact WellFounded.coe_collapseEquiv_apply _ _ x

/-- The canonical elementary embedding of stage `M i` into the collapsed direct limit
`DirectLimit.collapseClass`. -/
noncomputable def collapseOf (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    (i : ι) :
    M i ↪ₑ[Language.set] collapseClass M f hwf :=
  (collapseEquiv hM hwf).toElementaryEmbedding.comp (elementaryOf hf i)

/-- The collapsed stage embedding is the collapsing isomorphism composed with
`DirectLimit.of`. -/
theorem collapseOf_apply (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    (i : ι) (x : M i) :
    collapseOf hM hf hwf i x = collapseEquiv hM hwf (of Language.set ι (fun i ↦ M i) f i x) := by
  simp [collapseOf]

/-- The collapsed stage embeddings commute with the transition maps. -/
@[simp]
theorem collapseOf_f (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {i k : ι} (hik : i ≤ k) (x : M i) :
    collapseOf hM hf hwf k (f i k hik x) = collapseOf hM hf hwf i x := by
  rw [collapseOf_apply, collapseOf_apply, of_f]

/-- The collapsed stage embeddings commute with the transition maps, as an equation of
embeddings. -/
@[simp]
theorem collapseOf_toEmbedding_comp (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {i k : ι} (hik : i ≤ k) :
    (collapseOf hM hf hwf k).toEmbedding.comp (f i k hik) =
      (collapseOf hM hf hwf i).toEmbedding :=
  Embedding.ext fun x ↦ collapseOf_f hM hf hwf hik x

/-- Every element of the collapsed direct limit is in the image of some stage. -/
theorem exists_collapseOf (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    (z : collapseClass M f hwf) :
    ∃ (i : ι) (x : M i), collapseOf hM hf hwf i x = z := by
  obtain ⟨i, x, hx⟩ := exists_of ((collapseEquiv hM hwf).symm z)
  exact ⟨i, x, by rw [collapseOf_apply, hx, Language.Equiv.apply_symm_apply]⟩

/-- The collapsed stage embeddings preserve and reflect membership. -/
@[simp]
theorem collapseOf_mem_iff (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    (i : ι) (x y : M i) :
    (collapseOf hM hf hwf i x : ZFSet.{u}) ∈ (collapseOf hM hf hwf i y : ZFSet.{u}) ↔
      (x : ZFSet.{u}) ∈ (y : ZFSet.{u}) :=
  (ZFClass.relMap_mem _).symm.trans <|
    (StrongHomClass.relMap_pair_iff (collapseOf hM hf hwf i) Language.mem x y).trans
      (ZFClass.relMap_mem _)

private noncomputable def liftMemRelIsoOfSurjective
    {P : ZFClass.{u}}
    (k : ∀ i, M i ↪[Language.set] P)
    (hk : ∀ i l hil x, k l (f i l hil x) = k i x)
    (hsurj : ∀ z : P, ∃ i x, k i x = z) :
    (fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y]) ≃r
      fun a b : P ↦ (a : ZFSet.{u}) ∈ (b : ZFSet.{u}) where
  toEquiv := (liftEquivOfSurjective k hk hsurj).toEquiv
  map_rel_iff' {a b} :=
    (ZFClass.relMap_mem ![_, _]).symm.trans
      (StrongHomClass.relMap_pair_iff (liftEquivOfSurjective k hk hsurj) Language.mem a b)

/-- If a compatible family of embeddings from the stages jointly covers a transitive class `P`,
then the collapsed direct limit equals `P`. -/
theorem collapseClass_eq_of_surjective
    {P : ZFClass.{u}} (hP : P.IsTransitive)
    (k : ∀ i, M i ↪[Language.set] P)
    (hk : ∀ i l hil x, k l (f i l hil x) = k i x)
    (hsurj : ∀ z : P, ∃ i x, k i x = z)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y]) :
    collapseClass M f hwf = P := by
  let := hwf
  rw [collapseClass_eq_range]
  exact (liftMemRelIsoOfSurjective k hk hsurj).range_collapse_eq hP

/-- If a compatible family of embeddings from the stages jointly covers a transitive class `P`,
then the collapse of a stage element equals its image in `P`. -/
theorem coe_collapseEquiv_of_eq_of_surjective (hM : ∀ i, (M i).IsTransitive)
    {P : ZFClass.{u}} (hP : P.IsTransitive)
    (k : ∀ i, M i ↪[Language.set] P)
    (hk : ∀ i l hil x, k l (f i l hil x) = k i x)
    (hsurj : ∀ z : P, ∃ i x, k i x = z)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    (i : ι) (x : M i) :
    (collapseEquiv hM hwf (of Language.set ι (fun i ↦ M i) f i x) : ZFSet.{u}) =
      (k i x : ZFSet.{u}) := by
  let := hwf
  rw [coe_collapseEquiv_apply,
    ← (liftMemRelIsoOfSurjective k hk hsurj).coe_apply_eq_collapse hP]
  exact congrArg Subtype.val (liftEquivOfSurjective_of k hk hsurj x)

/-! ### Universal property -/

/-- The universal property of the collapsed direct limit: a compatible family of elementary
embeddings from the stages into a structure `P` factors through an elementary embedding out of
`DirectLimit.collapseClass`. -/
noncomputable def collapseLift (hM : ∀ i, (M i).IsTransitive)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {P : Type*} [Language.set.Structure P]
    (k : ∀ i, M i ↪ₑ[Language.set] P)
    (hk : ∀ i l hil x, k l (f i l hil x) = k i x) :
    collapseClass M f hwf ↪ₑ[Language.set] P :=
  (elementaryLift k hk).comp (collapseEquiv hM hwf).symm.toElementaryEmbedding

/-- Two elementary embeddings out of the collapsed direct limit agree when they agree on every
stage. -/
theorem collapse_elementaryEmbedding_ext (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {P : Type*} [Language.set.Structure P]
    {F₁ F₂ : collapseClass M f hwf ↪ₑ[Language.set] P}
    (h : ∀ i x, F₁ (collapseOf hM hf hwf i x) = F₂ (collapseOf hM hf hwf i x)) : F₁ = F₂ :=
  ElementaryEmbedding.ext fun z ↦ by
    obtain ⟨i, x, rfl⟩ := exists_collapseOf hM hf hwf z
    exact h i x

/-- Evaluating `DirectLimit.collapseLift` on the collapse of a direct-limit element returns the
value of `DirectLimit.elementaryLift` at that element. -/
@[simp]
theorem collapseLift_collapseEquiv (hM : ∀ i, (M i).IsTransitive)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {P : Type*} [Language.set.Structure P]
    (k : ∀ i, M i ↪ₑ[Language.set] P)
    (hk : ∀ i l hil x, k l (f i l hil x) = k i x)
    (z : DirectLimit (fun i ↦ M i) f) :
    collapseLift hM hwf k hk (collapseEquiv hM hwf z) = elementaryLift k hk z := by
  rw [collapseLift, ElementaryEmbedding.comp_apply, Language.Equiv.coe_toElementaryEmbedding,
    Language.Equiv.symm_apply_apply]

/-- Evaluating `DirectLimit.collapseLift` on a collapsed stage element returns its image under the
corresponding map in the family. -/
@[simp]
theorem collapseLift_collapseOf (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {P : Type*} [Language.set.Structure P]
    (k : ∀ i, M i ↪ₑ[Language.set] P)
    (hk : ∀ i l hil x, k l (f i l hil x) = k i x)
    (i : ι) (x : M i) :
    collapseLift hM hwf k hk (collapseOf hM hf hwf i x) = k i x := by
  rw [collapseOf_apply, collapseLift_collapseEquiv, elementaryLift_of]

/-- Composing `DirectLimit.collapseLift` with `DirectLimit.collapseOf` recovers the given
elementary embedding on that stage. -/
@[simp]
theorem collapseLift_comp_collapseOf (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {P : Type*} [Language.set.Structure P]
    (k : ∀ i, M i ↪ₑ[Language.set] P)
    (hk : ∀ i l hil x, k l (f i l hil x) = k i x)
    (i : ι) :
    (collapseLift hM hwf k hk).comp (collapseOf hM hf hwf i) = k i :=
  ElementaryEmbedding.ext fun x ↦ collapseLift_collapseOf hM hf hwf k hk i x

/-- Uniqueness of the factorization through `DirectLimit.collapseClass`. -/
theorem collapseLift_unique (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {P : Type*} [Language.set.Structure P]
    (k : ∀ i, M i ↪ₑ[Language.set] P)
    (hk : ∀ i l hil x, k l (f i l hil x) = k i x)
    (F : collapseClass M f hwf ↪ₑ[Language.set] P)
    (hF : ∀ i x, F (collapseOf hM hf hwf i x) = k i x) :
    F = collapseLift hM hwf k hk :=
  collapse_elementaryEmbedding_ext hM hf hwf fun i x ↦
    (hF i x).trans (collapseLift_collapseOf hM hf hwf k hk i x).symm

/-! ### Ordinals in the collapsed direct limit -/

/-- The collapsed stage embeddings preserve and reflect being a von Neumann ordinal. -/
@[simp]
theorem isOrdinal_collapseOf_iff (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    (i : ι) (x : M i) :
    (collapseOf hM hf hwf i x : ZFSet.{u}).IsOrdinal ↔ (x : ZFSet.{u}).IsOrdinal :=
  (hM i).isOrdinal_apply_iff (isTransitive_collapseClass hwf)
    (fun y ↦ (collapseOf hM hf hwf i).map_formula set.isOrdinalFormula ![y]) x

omit [IsDirectedOrder ι] [Nonempty ι] [Small.{u} ι]
  [DirectedSystem (fun i ↦ M i) fun i k h ↦ f i k h] in
private theorem isOrdinal_f_iff (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    {i k : ι} (hik : i ≤ k) (x : M i) :
    (f i k hik x : ZFSet.{u}).IsOrdinal ↔ (x : ZFSet.{u}).IsOrdinal :=
  (hM i).isOrdinal_apply_iff (hM k) (g := f i k hik)
    (fun y ↦ hf i k hik set.isOrdinalFormula ![y]) x

/-- Every ordinal of the collapsed direct limit is the image of an ordinal of some stage. -/
theorem exists_collapseOf_toZFSet (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {β : Ordinal.{u}} (hβ : β.toZFSet ∈ collapseClass M f hwf) :
    ∃ (i : ι) (α : Ordinal.{u}) (hα : α.toZFSet ∈ M i),
      (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩ : ZFSet.{u}) = β.toZFSet := by
  obtain ⟨i, ⟨x, hxM⟩, hx⟩ := exists_collapseOf hM hf hwf ⟨β.toZFSet, hβ⟩
  have hxord : x.IsOrdinal :=
    (isOrdinal_collapseOf_iff hM hf hwf i ⟨x, hxM⟩).1 (hx.symm ▸ ZFSet.isOrdinal_toZFSet β)
  obtain ⟨α, rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.1 hxord
  exact ⟨i, α, hxM, congrArg Subtype.val hx⟩

/-- The ordinals strictly below the collapsed image of `α ∈ M i` are exactly the collapsed images
of ordinals `γ` strictly below the image of `α` in some later stage `M k`. -/
theorem lt_rank_collapseOf_toZFSet_iff (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {i : ι} {α δ : Ordinal.{u}} (hα : α.toZFSet ∈ M i) :
    δ < (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank ↔
      ∃ (k : ι) (hik : i ≤ k) (γ : Ordinal.{u})
        (_ : γ < (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank) (hγ_mem : γ.toZFSet ∈ M k),
        δ = (collapseOf hM hf hwf k ⟨γ.toZFSet, hγ_mem⟩ : ZFSet.{u}).rank := by
  have hαord : (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩ : ZFSet.{u}).IsOrdinal :=
    (isOrdinal_collapseOf_iff hM hf hwf i ⟨α.toZFSet, hα⟩).2 (ZFSet.isOrdinal_toZFSet α)
  have hord_k (k : ι) (hik : i ≤ k) : (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}).IsOrdinal :=
    (isOrdinal_f_iff hM hf hik _).2 (ZFSet.isOrdinal_toZFSet α)
  constructor
  · intro hδ
    have hδmem : δ.toZFSet ∈ (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩ : ZFSet.{u}) :=
      hαord.toZFSet_mem_iff_lt_rank.2 hδ
    have hδC : δ.toZFSet ∈ collapseClass M f hwf :=
      (isTransitive_collapseClass hwf).toZFSet_mem_of_lt_rank
        (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩).prop hαord hδ
    obtain ⟨l, y, hy⟩ := exists_collapseOf hM hf hwf ⟨δ.toZFSet, hδC⟩
    obtain ⟨k, hik, hlk⟩ := directed_of (· ≤ ·) i l
    have hmem_k : (f l k hlk y : ZFSet.{u}) ∈ (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}) := by
      rw [← collapseOf_mem_iff hM hf hwf k, collapseOf_f, collapseOf_f, congrArg Subtype.val hy]
      exact hδmem
    rw [← (hord_k k hik).toZFSet_rank_eq] at hmem_k
    obtain ⟨γ, hγ, heq⟩ := Ordinal.mem_toZFSet_iff.1 hmem_k
    have hγ_mem : γ.toZFSet ∈ M k := heq ▸ (f l k hlk y).prop
    refine ⟨k, hik, γ, hγ, hγ_mem, ?_⟩
    have hsub : (⟨γ.toZFSet, hγ_mem⟩ : M k) = f l k hlk y := Subtype.ext heq
    rw [hsub, collapseOf_f, congrArg Subtype.val hy, Ordinal.rank_toZFSet]
  · rintro ⟨k, hik, γ, hγ, hγ_mem, rfl⟩
    have hmem : (collapseOf hM hf hwf k ⟨γ.toZFSet, hγ_mem⟩ : ZFSet.{u}) ∈
        (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩ : ZFSet.{u}) := by
      rw [← collapseOf_f hM hf hwf hik, collapseOf_mem_iff]
      exact (hord_k k hik).toZFSet_mem_iff_lt_rank.2 hγ
    exact ZFSet.rank_lt_of_mem hmem

/-- The collapsed image of an ordinal `α ∈ M i` is the least ordinal strictly above the collapsed
images of all ordinals `γ` strictly below the image of `α` in any later stage `M k`. -/
theorem isLeast_rank_collapseOf_toZFSet (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {i : ι} {α : Ordinal.{u}} (hα : α.toZFSet ∈ M i) :
    IsLeast {μ : Ordinal.{u} | ∀ (k : ι) (hik : i ≤ k) (γ : Ordinal.{u}),
        γ < (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank →
        ∀ (hγ_mem : γ.toZFSet ∈ M k),
        (collapseOf hM hf hwf k ⟨γ.toZFSet, hγ_mem⟩ : ZFSet.{u}).rank < μ}
      (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank := by
  refine ⟨fun k hik γ hγ hγ_mem ↦
      (lt_rank_collapseOf_toZFSet_iff hM hf hwf hα).2 ⟨k, hik, γ, hγ, hγ_mem, rfl⟩,
    fun μ hμ ↦ ?_⟩
  by_contra! hlt
  obtain ⟨k, hik, γ, hγ, hγ_mem, hμeq⟩ := (lt_rank_collapseOf_toZFSet_iff hM hf hwf hα).1 hlt
  exact (hμ k hik γ hγ hγ_mem).ne hμeq.symm

/-- If the collapsed stage embeddings fix every ordinal strictly below the image of `α ∈ M i` in
every later stage `M k`, then the collapsed image of `α` is the least ordinal bounding the ranks
of the later-stage images of `α`. -/
theorem coe_collapseOf_toZFSet_eq_of_isLeast_rank (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {i : ι} {α β : Ordinal.{u}} (hα : α.toZFSet ∈ M i)
    (hfix : ∀ (k : ι) (hik : i ≤ k) (γ : Ordinal.{u}),
      γ < (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank →
      ∀ (hγ_mem : γ.toZFSet ∈ M k),
        (collapseOf hM hf hwf k ⟨γ.toZFSet, hγ_mem⟩ : ZFSet.{u}) = γ.toZFSet)
    (hβ : IsLeast {μ : Ordinal.{u} | ∀ (k : ι) (hik : i ≤ k),
      (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank ≤ μ} β) :
    (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩ : ZFSet.{u}) = β.toZFSet := by
  have hord := (isOrdinal_collapseOf_iff hM hf hwf i ⟨α.toZFSet, hα⟩).2
    (ZFSet.isOrdinal_toZFSet α)
  have hleast := isLeast_rank_collapseOf_toZFSet hM hf hwf hα
  have hset : {μ : Ordinal.{u} | ∀ (k : ι) (hik : i ≤ k) (γ : Ordinal.{u}),
      γ < (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank →
      ∀ (hγ_mem : γ.toZFSet ∈ M k),
        (collapseOf hM hf hwf k ⟨γ.toZFSet, hγ_mem⟩ : ZFSet.{u}).rank < μ} =
      {μ : Ordinal.{u} | ∀ (k : ι) (hik : i ≤ k),
        (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank ≤ μ} := by
    ext μ
    refine ⟨fun hμ k hik ↦ ?_, fun hμ k hik γ hγ hγ_mem ↦ ?_⟩
    · by_contra! hlt
      have hord_k : (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}).IsOrdinal :=
        (isOrdinal_f_iff hM hf hik _).2 (ZFSet.isOrdinal_toZFSet α)
      have hμ_mem : μ.toZFSet ∈ M k :=
        (hM k).toZFSet_mem_of_lt_rank (f i k hik ⟨α.toZFSet, hα⟩).prop hord_k hlt
      have h := hμ k hik μ hlt hμ_mem
      rw [hfix k hik μ hlt hμ_mem, Ordinal.rank_toZFSet] at h
      exact lt_irrefl μ h
    · rw [hfix k hik γ hγ hγ_mem, Ordinal.rank_toZFSet]
      exact hγ.trans_le (hμ k hik)
  rw [hset] at hleast
  rw [← hord.toZFSet_rank_eq, hleast.unique hβ]

/-- If every transition map out of stage `M i` fixes every ordinal `γ ≤ α`, then the collapsed
stage embedding at `M i` fixes `α`. In particular, if all transitions out of `M i` fix an initial
segment of ordinals, then so does `DirectLimit.collapseOf` at stage `i`. -/
theorem coe_collapseOf_toZFSet_eq_self (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {i : ι} {α : Ordinal.{u}} (hα : α.toZFSet ∈ M i)
    (hfix : ∀ (k : ι) (hik : i ≤ k) (γ : Ordinal.{u}), γ ≤ α → ∀ (hγ : γ.toZFSet ∈ M i),
      (f i k hik ⟨γ.toZFSet, hγ⟩ : ZFSet.{u}) = γ.toZFSet) :
    (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩ : ZFSet.{u}) = α.toZFSet := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    refine coe_collapseOf_toZFSet_eq_of_isLeast_rank hM hf hwf hα ?_
      ⟨fun k hik ↦ ?_, fun μ hμ ↦ ?_⟩
    · intro k hik γ hγ hγ_mem
      have hγα : γ < α := by
        rwa [hfix k hik α le_rfl hα, Ordinal.rank_toZFSet] at hγ
      have hγ_i : γ.toZFSet ∈ M i :=
        (hM i).mem_trans (Ordinal.toZFSet_mem_toZFSet_iff.2 hγα) hα
      have hsub : (⟨γ.toZFSet, hγ_mem⟩ : M k) = f i k hik ⟨γ.toZFSet, hγ_i⟩ :=
        Subtype.ext (hfix k hik γ hγα.le hγ_i).symm
      rw [hsub, collapseOf_f]
      exact ih γ hγα hγ_i fun l hil δ hδ hδ_i ↦ hfix l hil δ (hδ.trans hγα.le) hδ_i
    · rw [hfix k hik α le_rfl hα, Ordinal.rank_toZFSet]
    · simpa only [hfix i le_rfl α le_rfl hα, Ordinal.rank_toZFSet] using hμ i le_rfl

end Collapse

end FirstOrder.Language.DirectLimit
