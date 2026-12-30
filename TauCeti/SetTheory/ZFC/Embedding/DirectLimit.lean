/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.DirectLimit
public import TauCeti.ModelTheory.ModelExistence.ElementaryEmbedding
public import TauCeti.ModelTheory.SetTheory.Class.Collapse
public import TauCeti.ModelTheory.SetTheory.Ordinal

/-!
# Direct limits of elementary embeddings between transitive classes

Given a nonempty, small, directed system of transitive classes `M i` of sets with elementary
transition embeddings `f i k : M i ↪[Language.set] M k`, the direct limit
`FirstOrder.Language.DirectLimit (fun i ↦ M i) f` is a structure for the language of set theory.
Its membership relation is extensional, because membership in every stage is extensional, and
set-like, because the members of a stage element come from the member sets of its images in later
stages. It is well-founded as soon as some compatible family of embeddings maps the system into a
structure whose membership is well-founded, such as a class of sets.

When membership in the direct limit is well-founded, its Mostowski collapse
`FirstOrder.Language.DirectLimit.collapseClass` is a transitive class `M_∞` isomorphic to the
direct limit (`FirstOrder.Language.DirectLimit.collapseEquiv`). Composing this isomorphism with
Tarski's elementary chain lemma `FirstOrder.Language.DirectLimit.elementaryOf` gives elementary
embeddings `j_{i∞} : M i ↪ₑ[Language.set] M_∞` (`FirstOrder.Language.DirectLimit.collapseOf`)
that commute with the transition maps and jointly cover `M_∞`. By rigidity of transitive classes,
if a compatible family of embeddings jointly covers a transitive class `P`, then `M_∞ = P` and the
collapsed stage maps coincide with the given embeddings. Any compatible family of elementary
embeddings into an arbitrary structure `P` factors uniquely through an elementary embedding
`M_∞ ↪ₑ[Language.set] P` (`FirstOrder.Language.DirectLimit.collapseLift`).

Finally, the ordinals of `M_∞` are exactly the images of ordinals of the stages, and for an
ordinal `α` of `M i` its image `j_{i∞} α` is the least ordinal strictly above `j_{k∞} γ` for all
`k ≥ i` and all ordinals `γ` below the image of `α` in `M k`
(`FirstOrder.Language.DirectLimit.isLeast_rank_collapseOf_toZFSet`).

## Main declarations

* `FirstOrder.Language.DirectLimit.eq_of_forall_relMap_mem_iff`,
  `FirstOrder.Language.DirectLimit.realize_extensionality`: extensionality of membership in a
  direct limit of extensional structures for `Language.set`.
* `FirstOrder.Language.DirectLimit.small_relMap_mem`: membership in a direct limit of a small
  directed system of set-like structures is set-like.
* `FirstOrder.Language.DirectLimit.wellFounded_relMap_mem_of_lift`: well-foundedness from a
  compatible family of embeddings into a well-founded structure.
* `FirstOrder.Language.DirectLimit.collapseClass`,
  `FirstOrder.Language.DirectLimit.isTransitive_collapseClass`,
  `FirstOrder.Language.DirectLimit.collapseEquiv`,
  `FirstOrder.Language.DirectLimit.collapseOf`: the collapsed transitive class `M_∞`, its
  isomorphism with the direct limit, and the elementary stage embeddings `j_{i∞}`.
* `FirstOrder.Language.DirectLimit.collapseClass_eq_of_surjective`,
  `FirstOrder.Language.DirectLimit.coe_collapseEquiv_of_eq_of_surjective`: identification of the
  collapsed direct limit with a transitive class covered by a compatible family of embeddings.
* `FirstOrder.Language.DirectLimit.collapseLift`,
  `FirstOrder.Language.DirectLimit.collapseLift_unique`,
  `FirstOrder.Language.DirectLimit.collapse_elementaryEmbedding_ext`: universal property of `M_∞`.
* `FirstOrder.Language.DirectLimit.isOrdinal_collapseOf_iff`,
  `FirstOrder.Language.DirectLimit.exists_collapseOf_toZFSet`,
  `FirstOrder.Language.DirectLimit.lt_rank_collapseOf_toZFSet_iff`,
  `FirstOrder.Language.DirectLimit.isLeast_rank_collapseOf_toZFSet`: ordinals in `M_∞`.

## References

* Thomas Jech, *Set Theory*, The Third Millennium Edition, Springer (2003), Chapter 17 (direct
  limits of transitive models).
* Akihiro Kanamori, *The Higher Infinite*, 2nd ed., Springer (2009), §5 (elementary embeddings
  and direct limits).
* Katrin Tent and Martin Ziegler, *A Course in Model Theory*, Cambridge University Press (2012),
  Theorem 2.1.4 (the elementary chain lemma).
-/

public section

universe u v w

open FirstOrder FirstOrder.Language Structure

namespace FirstOrder.Language.DirectLimit

private theorem relMap_mem_iff_vec {X : Type*} [Language.set.Structure X] (v : Fin 2 → X) :
    RelMap Language.mem v ↔ RelMap Language.mem ![v 0, v 1] :=
  congrArg (RelMap Language.mem) (funext (Fin.cases rfl (Fin.cases rfl finZeroElim))) |>.to_iff

private theorem relMap_mem_map_iff {X Y : Type*} [Language.set.Structure X]
    [Language.set.Structure Y] (g : X ↪[Language.set] Y) (a b : X) :
    RelMap Language.mem ![g a, g b] ↔ RelMap Language.mem ![a, b] := by
  have h := g.map_rel Language.mem ![a, b]
  have hv : ⇑g ∘ ![a, b] = ![g a, g b] := funext (Fin.cases rfl (Fin.cases rfl finZeroElim))
  rwa [hv] at h

private theorem isOrdinal_of_realize_iff {C D : ZFClass.{u}} (hC : C.IsTransitive)
    (hD : D.IsTransitive) {g : C → D}
    (hg : ∀ x : C, set.isOrdinalFormula.Realize (g ∘ ![x]) ↔ set.isOrdinalFormula.Realize ![x])
    (x : C) : (g x : ZFSet.{u}).IsOrdinal ↔ (x : ZFSet.{u}).IsOrdinal := by
  have hcomp : g ∘ ![x] = ![g x] := funext (Fin.cases rfl finZeroElim)
  have h : set.isOrdinalFormula.Realize ![g x] ↔ set.isOrdinalFormula.Realize ![x] :=
    hcomp ▸ hg x
  simpa only [Matrix.cons_val_zero] using
    (hD.realize_isOrdinalFormula ![g x]).symm.trans (h.trans (hC.realize_isOrdinalFormula ![x]))

/-! ### General membership properties of direct limits for `Language.set` -/

section SetStructure

variable {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {G : ι → Type w} [∀ i, Language.set.Structure (G i)]
  {f : ∀ i k, i ≤ k → G i ↪[Language.set] G k}
  [DirectedSystem G fun i k h ↦ f i k h]

private theorem relMap_mem_of_iff (k : ι) (a b : G k) :
    RelMap Language.mem ![of Language.set ι G f k a, of Language.set ι G f k b] ↔
      RelMap Language.mem ![a, b] :=
  relMap_mem_map_iff (of Language.set ι G f k) a b

/-- Membership in a direct limit of structures for `Language.set` is extensional whenever
membership in every stage is extensional. -/
theorem eq_of_forall_relMap_mem_iff
    (hext : ∀ i (a b : G i),
      (∀ c, RelMap Language.mem ![c, a] ↔ RelMap Language.mem ![c, b]) → a = b)
    {x y : DirectLimit G f}
    (h : ∀ z, RelMap Language.mem ![z, x] ↔ RelMap Language.mem ![z, y]) : x = y := by
  obtain ⟨i, a, rfl⟩ := exists_of x
  obtain ⟨j, b, rfl⟩ := exists_of y
  obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
  rw [← of_f (hij := hik), ← of_f (hij := hjk)] at h ⊢
  refine congrArg (of Language.set ι G f k) (hext k _ _ fun c ↦ ?_)
  simpa only [relMap_mem_of_iff] using h (of Language.set ι G f k c)

/-- A direct limit of models of Extensionality satisfies Extensionality. -/
theorem realize_extensionality (hext : ∀ i, G i ⊨ set.extensionality) :
    DirectLimit G f ⊨ set.extensionality :=
  set.realize_extensionality.2 fun _ _ ↦
    eq_of_forall_relMap_mem_iff fun i ↦ set.realize_extensionality.1 (hext i)

/-- Membership in a direct limit of a `u`-small directed system of `u`-set-like structures for
`Language.set` is `u`-set-like. -/
theorem small_relMap_mem [Small.{u} ι]
    (hsmall : ∀ i (a : G i), Small.{u} {b : G i // RelMap Language.mem ![b, a]})
    (x : DirectLimit G f) :
    Small.{u} {y : DirectLimit G f // RelMap Language.mem ![y, x]} := by
  induction x using DirectLimit.inductionOn with
  | ih i a =>
    have : ∀ k : {k : ι // i ≤ k},
        Small.{u} {b : G k.val // RelMap Language.mem ![b, f i k.val k.property a]} :=
      fun k ↦ hsmall k.val (f i k.val k.property a)
    let φ : (Σ k : {k : ι // i ≤ k},
        {b : G k.val // RelMap Language.mem ![b, f i k.val k.property a]}) →
        DirectLimit G f := fun ⟨k, b⟩ ↦ of Language.set ι G f k.val b.val
    refine small_subset (s := Set.range φ)
      (t := {y : DirectLimit G f | RelMap Language.mem ![y, of Language.set ι G f i a]})
      fun y hy ↦ ?_
    obtain ⟨l, b, rfl⟩ := exists_of y
    obtain ⟨k, hik, hlk⟩ := directed_of (· ≤ ·) i l
    rw [← of_f (hij := hik), ← of_f (hij := hlk)] at hy
    exact ⟨⟨⟨k, hik⟩, ⟨f l k hlk b, (relMap_mem_of_iff (f := f) k _ _).1 hy⟩⟩, of_f⟩

/-- Membership in a direct limit is well-founded whenever a compatible family of embeddings maps
the system into a structure whose membership relation is well-founded. -/
theorem wellFounded_relMap_mem_of_lift {P : Type*} [Language.set.Structure P]
    (hwf : WellFounded fun a b : P ↦ RelMap Language.mem ![a, b])
    (k : ∀ i, G i ↪[Language.set] P)
    (hk : ∀ i l hil x, k l (f i l hil x) = k i x) :
    WellFounded fun x y : DirectLimit G f ↦ RelMap Language.mem ![x, y] :=
  let g := DirectLimit.lift Language.set ι G f k hk
  Subrelation.wf (fun {_ _} hxy ↦ (relMap_mem_map_iff g _ _).2 hxy) (InvImage.wf g hwf)

end SetStructure

/-! ### Collapsing a well-founded direct limit of transitive classes -/

section Collapse

variable {ι : Type v} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [Small.{u} ι]
  {M : ι → ZFClass.{u}}
  {f : ∀ i k, i ≤ k → M i ↪[Language.set] M k}
  [DirectedSystem (fun i ↦ M i) fun i k h ↦ f i k h]

private theorem small_relMap_mem_class (x : DirectLimit (fun i ↦ M i) f) :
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
  letI := hwf
  letI := small_relMap_mem_class (M := M) (f := f)
  Set.range (WellFounded.collapse.{u} fun x y : DirectLimit (fun i ↦ M i) f ↦
    RelMap Language.mem ![x, y])

/-- The collapsed direct limit is a transitive class. -/
theorem isTransitive_collapseClass
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y]) :
    (collapseClass M f hwf).IsTransitive :=
  letI := hwf
  letI := small_relMap_mem_class (M := M) (f := f)
  WellFounded.isTransitive_range_collapse _

/-- The collapsing isomorphism from a well-founded direct limit of transitive classes onto its
collapsed transitive class `DirectLimit.collapseClass`. -/
noncomputable def collapseEquiv (hM : ∀ i, (M i).IsTransitive)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y]) :
    DirectLimit (fun i ↦ M i) f ≃[Language.set] collapseClass M f hwf :=
  letI := hwf
  letI := small_relMap_mem_class (M := M) (f := f)
  WellFounded.collapseEquiv.{u} relMap_mem_iff_vec fun _ _ ↦
    eq_of_forall_relMap_mem_iff (G := fun i ↦ M i) (f := f) fun i ↦
      set.realize_extensionality.1 (hM i).realize_extensionality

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
theorem collapseOf_f (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {i k : ι} (hik : i ≤ k) (x : M i) :
    collapseOf hM hf hwf k (f i k hik x) = collapseOf hM hf hwf i x := by
  rw [collapseOf_apply, collapseOf_apply, of_f]

/-- The collapsed stage embeddings commute with the transition maps, as an equation of
embeddings. -/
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
theorem collapseOf_mem_iff (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    (i : ι) (x y : M i) :
    (collapseOf hM hf hwf i x : ZFSet.{u}) ∈ (collapseOf hM hf hwf i y : ZFSet.{u}) ↔
      (x : ZFSet.{u}) ∈ (y : ZFSet.{u}) :=
  (ZFClass.relMap_mem _).symm.trans <|
    (relMap_mem_map_iff (collapseOf hM hf hwf i).toEmbedding x y).trans (ZFClass.relMap_mem _)

private noncomputable def liftEquivOfSurjective {P : Type*} [Language.set.Structure P]
    (k : ∀ i, M i ↪[Language.set] P)
    (hk : ∀ i l hil x, k l (f i l hil x) = k i x)
    (hsurj : ∀ z : P, ∃ i x, k i x = z) :
    DirectLimit (fun i ↦ M i) f ≃[Language.set] P :=
  let g := DirectLimit.lift Language.set ι (fun i ↦ M i) f k hk
  { toEquiv := Equiv.ofBijective g ⟨g.injective, fun z ↦ by
      obtain ⟨i, x, rfl⟩ := hsurj z
      exact ⟨of Language.set ι (fun i ↦ M i) f i x, lift_of k hk x⟩⟩
    map_fun' := g.map_fun'
    map_rel' := g.map_rel' }

/-- If a compatible family of embeddings from the stages jointly covers a transitive class `P`,
then the collapsed direct limit equals `P`. -/
theorem collapseClass_eq_of_surjective (hM : ∀ i, (M i).IsTransitive)
    {P : ZFClass.{u}} (hP : P.IsTransitive)
    (k : ∀ i, M i ↪[Language.set] P)
    (hk : ∀ i l hil x, k l (f i l hil x) = k i x)
    (hsurj : ∀ z : P, ∃ i x, k i x = z)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y]) :
    collapseClass M f hwf = P :=
  (isTransitive_collapseClass hwf).eq_of_equiv hP
    ((liftEquivOfSurjective k hk hsurj).comp (collapseEquiv hM hwf).symm)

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
  let e := (liftEquivOfSurjective k hk hsurj).comp (collapseEquiv hM hwf).symm
  have hrig := (isTransitive_collapseClass hwf).coe_equiv_apply hP e
    (collapseEquiv hM hwf (of Language.set ι (fun i ↦ M i) f i x))
  have heval : e (collapseEquiv hM hwf (of Language.set ι (fun i ↦ M i) f i x)) = k i x := by
    dsimp only [e, Language.Equiv.comp_apply]
    rw [Language.Equiv.symm_apply_apply]
    exact lift_of k hk x
  rw [heval] at hrig
  exact hrig.symm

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
  rw [collapseLift, ElementaryEmbedding.comp_apply, Language.Equiv.coe_toElementaryEmbedding,
    collapseOf_apply, Language.Equiv.symm_apply_apply, elementaryLift_of]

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
theorem isOrdinal_collapseOf_iff (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    (i : ι) (x : M i) :
    (collapseOf hM hf hwf i x : ZFSet.{u}).IsOrdinal ↔ (x : ZFSet.{u}).IsOrdinal :=
  isOrdinal_of_realize_iff (hM i) (isTransitive_collapseClass hwf)
    (fun y ↦ (collapseOf hM hf hwf i).map_formula set.isOrdinalFormula ![y]) x

/-- Every ordinal of the collapsed direct limit is the image of an ordinal of some stage. -/
theorem exists_collapseOf_toZFSet (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {β : Ordinal.{u}} (hβ : β.toZFSet ∈ collapseClass M f hwf) :
    ∃ (i : ι) (α : Ordinal.{u}) (hα : α.toZFSet ∈ M i),
      (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩ : ZFSet.{u}) = β.toZFSet := by
  obtain ⟨i, x, hx⟩ := exists_collapseOf hM hf hwf ⟨β.toZFSet, hβ⟩
  have hxord : (x : ZFSet.{u}).IsOrdinal :=
    (isOrdinal_collapseOf_iff hM hf hwf i x).1 (hx.symm ▸ ZFSet.isOrdinal_toZFSet β)
  refine ⟨i, (x : ZFSet.{u}).rank, hxord.toZFSet_rank_eq.symm ▸ x.prop, ?_⟩
  have hsub : (⟨(x : ZFSet.{u}).rank.toZFSet, hxord.toZFSet_rank_eq.symm ▸ x.prop⟩ : M i) = x :=
    Subtype.ext hxord.toZFSet_rank_eq
  rw [hsub]
  exact congrArg Subtype.val hx

omit [IsDirectedOrder ι] [Nonempty ι] [Small.{u} ι]
  [DirectedSystem (fun i ↦ M i) fun i k h ↦ f i k h] in
private theorem isOrdinal_f_toZFSet (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    {i k : ι} (hik : i ≤ k) {α : Ordinal.{u}} (hα : α.toZFSet ∈ M i) :
    (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}).IsOrdinal :=
  (isOrdinal_of_realize_iff (hM i) (hM k)
    (fun z ↦ hf i k hik set.isOrdinalFormula ![z]) ⟨α.toZFSet, hα⟩).2
    (ZFSet.isOrdinal_toZFSet α)

omit [IsDirectedOrder ι] [Nonempty ι] [Small.{u} ι]
  [DirectedSystem (fun i ↦ M i) fun i k h ↦ f i k h] in
private theorem mem_f_of_lt_rank_f (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    {i k : ι} (hik : i ≤ k) {α γ : Ordinal.{u}} (hα : α.toZFSet ∈ M i)
    (hγ : γ < (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank) :
    γ.toZFSet ∈ (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}) := by
  rw [← (isOrdinal_f_toZFSet hM hf hik hα).toZFSet_rank_eq]
  exact Ordinal.toZFSet_mem_toZFSet_iff.2 hγ

omit [IsDirectedOrder ι] [Nonempty ι] [Small.{u} ι]
  [DirectedSystem (fun i ↦ M i) fun i k h ↦ f i k h] in
/-- An ordinal strictly below the image of an ordinal `α ∈ M i` in stage `M k` lies in `M k`. -/
theorem mem_of_lt_rank_f (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    {i k : ι} (hik : i ≤ k) {α γ : Ordinal.{u}} (hα : α.toZFSet ∈ M i)
    (hγ : γ < (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank) :
    γ.toZFSet ∈ M k :=
  (hM k).mem_trans (mem_f_of_lt_rank_f hM hf hik hα hγ) (f i k hik ⟨α.toZFSet, hα⟩).prop

/-- The ordinals strictly below the collapsed image of `α ∈ M i` are exactly the collapsed images
of ordinals `γ` strictly below the image of `α` in some later stage `M k`. -/
theorem lt_rank_collapseOf_toZFSet_iff (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {i : ι} {α δ : Ordinal.{u}} (hα : α.toZFSet ∈ M i) :
    δ < (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank ↔
      ∃ (k : ι) (hik : i ≤ k) (γ : Ordinal.{u})
        (hγ : γ < (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank),
        δ = (collapseOf hM hf hwf k
          ⟨γ.toZFSet, mem_of_lt_rank_f hM hf hik hα hγ⟩ : ZFSet.{u}).rank := by
  have hαord : (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩ : ZFSet.{u}).IsOrdinal :=
    (isOrdinal_collapseOf_iff hM hf hwf i ⟨α.toZFSet, hα⟩).2 (ZFSet.isOrdinal_toZFSet α)
  constructor
  · intro hδ
    have hδmem : δ.toZFSet ∈ (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩ : ZFSet.{u}) := by
      rw [← hαord.toZFSet_rank_eq]
      exact Ordinal.toZFSet_mem_toZFSet_iff.2 hδ
    have hδC : δ.toZFSet ∈ collapseClass M f hwf :=
      (isTransitive_collapseClass hwf).mem_trans hδmem
        (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩).prop
    obtain ⟨l, y, hy⟩ := exists_collapseOf hM hf hwf ⟨δ.toZFSet, hδC⟩
    obtain ⟨k, hik, hlk⟩ := directed_of (· ≤ ·) i l
    have hmem_k : (f l k hlk y : ZFSet.{u}) ∈ (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}) := by
      rw [← collapseOf_mem_iff hM hf hwf k, collapseOf_f hM hf hwf hlk, collapseOf_f hM hf hwf hik,
        congrArg Subtype.val hy]
      exact hδmem
    have hyord : (f l k hlk y : ZFSet.{u}).IsOrdinal :=
      (isOrdinal_f_toZFSet hM hf hik hα).mem hmem_k
    have hγ := ZFSet.rank_lt_of_mem hmem_k
    refine ⟨k, hik, (f l k hlk y : ZFSet.{u}).rank, hγ, ?_⟩
    have hsub : (⟨(f l k hlk y : ZFSet.{u}).rank.toZFSet, mem_of_lt_rank_f hM hf hik hα hγ⟩ : M k) =
        f l k hlk y := Subtype.ext hyord.toZFSet_rank_eq
    rw [hsub, collapseOf_f hM hf hwf hlk, congrArg Subtype.val hy, Ordinal.rank_toZFSet]
  · rintro ⟨k, hik, γ, hγ, rfl⟩
    have hmem : (collapseOf hM hf hwf k
        ⟨γ.toZFSet, mem_of_lt_rank_f hM hf hik hα hγ⟩ : ZFSet.{u}) ∈
        (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩ : ZFSet.{u}) := by
      rw [← collapseOf_f hM hf hwf hik]
      exact (collapseOf_mem_iff hM hf hwf k _ _).2 (mem_f_of_lt_rank_f hM hf hik hα hγ)
    exact ZFSet.rank_lt_of_mem hmem

/-- The collapsed image of an ordinal `α ∈ M i` is the least ordinal strictly above the collapsed
images of all ordinals `γ` strictly below the image of `α` in any later stage `M k`. -/
theorem isLeast_rank_collapseOf_toZFSet (hM : ∀ i, (M i).IsTransitive)
    (hf : ∀ i k hik ⦃n : ℕ⦄ (φ : Language.set.Formula (Fin n)) (x : Fin n → M i),
      φ.Realize (f i k hik ∘ x) ↔ φ.Realize x)
    (hwf : WellFounded fun x y : DirectLimit (fun i ↦ M i) f ↦ RelMap Language.mem ![x, y])
    {i : ι} {α : Ordinal.{u}} (hα : α.toZFSet ∈ M i) :
    IsLeast {μ : Ordinal.{u} | ∀ (k : ι) (hik : i ≤ k) (γ : Ordinal.{u})
        (hγ : γ < (f i k hik ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank),
        (collapseOf hM hf hwf k
          ⟨γ.toZFSet, mem_of_lt_rank_f hM hf hik hα hγ⟩ : ZFSet.{u}).rank < μ}
      (collapseOf hM hf hwf i ⟨α.toZFSet, hα⟩ : ZFSet.{u}).rank := by
  refine ⟨fun k hik γ hγ ↦ (lt_rank_collapseOf_toZFSet_iff hM hf hwf hα).2 ⟨k, hik, γ, hγ, rfl⟩,
    fun μ hμ ↦ ?_⟩
  by_contra! hlt
  obtain ⟨k, hik, γ, hγ, hμeq⟩ := (lt_rank_collapseOf_toZFSet_iff hM hf hwf hα).1 hlt
  exact (hμ k hik γ hγ).ne hμeq.symm

end Collapse

end FirstOrder.Language.DirectLimit
