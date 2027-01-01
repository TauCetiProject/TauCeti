/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Symmetric
public import TauCeti.RepresentationTheory.Quiver.Representation.Morphism
public import TauCeti.LinearAlgebra.Submodule.Relation.Regular.Laurent

/-!
# Word relations and periodic filtrations

A path in the doubled quiver acts on a representation by a linear relation.
A traversal e₁, …, eₙ corresponds to the written product eₙ ⋯ e₁ in composition order.
An inverse letter imposes the same arrow equation with its endpoints interchanged.

For a closed path, group a one-sided sequence of vectors into periods. The two
chain spaces record whether the sequence can be continued indefinitely or can
be chosen eventually zero. Applying this in both directions gives the numerator
and denominator of the periodic filtration functor.

`periodicFiltrationFunctor` is additive and takes values in Laurent modules, with the
variable acting by one traversal of the period. The natural isomorphism
`periodicShiftIso` compares the functors for two choices of cut, and
`periodicReverse` compares the two directions of traversal by Laurent inversion.

See W. Crawley-Boevey, *Classification of modules for infinite-dimensional string
algebras*, §§4, 6–7. Neither admissibility nor primitivity enters this construction.
-/

public section

open CategoryTheory Quiver Submodule LaurentPolynomial

namespace TauCeti.QuiverRep

universe u v w t

variable {k : Type u} [Ring k] {Q : Type v} [Quiver.{w} Q]
  (M : QuiverRep.{u, v, w, t} k Q) {a b c : Symmetrify Q}

noncomputable section

/-- A direct letter acts by its graph, a formal reverse by the inverse graph. -/
def letterRel (e : a ⟶ b) : Submodule k (M.obj a × M.obj b) :=
  match e with
  | Sum.inl f => (M.map f.toPath).hom.graph
  | Sum.inr f => (M.map f.toPath).hom.graph.relInv

@[simp]
theorem letterRel_inl {i j : Q} (e : i ⟶ j) :
    letterRel M (Sum.inl e : (Symmetrify.of.obj i ⟶ Symmetrify.of.obj j)) =
      (M.map e.toPath).hom.graph := (rfl)

@[simp]
theorem letterRel_inr {i j : Q} (e : j ⟶ i) :
    letterRel M (Sum.inr e : (Symmetrify.of.obj i ⟶ Symmetrify.of.obj j)) =
      (M.map e.toPath).hom.graph.relInv := (rfl)

-- Simplify before `Quiver.symmetrify_reverse` rewrites the letter to `Sum.swap`.
/-- Reversing a letter exchanges the input and output of its relation. -/
@[simp↓]
theorem letterRel_reverse (e : a ⟶ b) :
    letterRel M (Quiver.reverse e) = (letterRel M e).relInv := by
  cases e with
  | inl f => rfl
  | inr f => exact (relInv_relInv _).symm

/-- Evaluate a doubled path in traversal order, starting with the diagonal. -/
def wordRel : {b : Symmetrify Q} → Path a b → Submodule k (M.obj a × M.obj b)
  | _, .nil => LinearMap.id.graph
  | _, .cons p e => (wordRel p).relComp (letterRel M e)

@[simp]
theorem wordRel_nil : wordRel M (.nil : Path a a) = LinearMap.id.graph := (rfl)

/-- Appending a letter adds one relational step. -/
@[simp]
theorem wordRel_cons (p : Path a b) (e : b ⟶ c) :
    wordRel M (p.cons e) = (wordRel M p).relComp (letterRel M e) := (rfl)

@[simp]
theorem wordRel_toPath (e : a ⟶ b) : wordRel M e.toPath = letterRel M e :=
  graph_id_relComp _

/-- Concatenating paths composes their relations in traversal order. -/
@[simp]
theorem wordRel_comp (p : Path a b) (q : Path b c) :
    wordRel M (p.comp q) = (wordRel M p).relComp (wordRel M q) := by
  induction q with
  | nil => exact (relComp_graph_id _).symm
  | cons q e ih => rw [Path.comp_cons, wordRel_cons, ih, wordRel_cons, relComp_assoc]

@[simp]
theorem wordRel_reverse (p : Path a b) :
    wordRel M p.reverse = (wordRel M p).relInv := by
  induction p with
  | nil =>
    rw [Path.reverse, wordRel_nil]
    ext ⟨x, y⟩
    simp [LinearMap.mem_graph_iff, eq_comm]
  | cons p e ih =>
    rw [Path.reverse, wordRel_comp, wordRel_toPath, letterRel_reverse, ih,
      wordRel_cons, relInv_relComp]

variable {M} {N : QuiverRep.{u, v, w, t} k Q}

/-- A morphism of representations preserves the relation of each letter, direct or inverse. -/
theorem relMapsTo_letterRel (f : M ⟶ N) (e : a ⟶ b) :
    (letterRel M e).RelMapsTo (letterRel N e) (homVertex M N f a) (homVertex M N f b) := by
  -- The letter equations use `Symmetrify.of.obj` on vertices of `Q`, so `erw` retypes
  -- the endpoints of the doubled arrow before rewriting.
  cases e with
  | inl g =>
    erw [letterRel_inl, letterRel_inl]
    exact (LinearMap.relMapsTo_graph_iff _ _ _ _).mpr
      (LinearMap.ext (homVertex_naturality M N f _ _ g))
  | inr g =>
    erw [letterRel_inr, letterRel_inr]
    exact Submodule.RelMapsTo.relInv <| (LinearMap.relMapsTo_graph_iff _ _ _ _).mpr
      (LinearMap.ext (homVertex_naturality M N f _ _ g))

/-- A morphism of representations preserves all word relations. -/
theorem relMapsTo_wordRel (f : M ⟶ N) (p : Path a b) :
    (wordRel M p).RelMapsTo (wordRel N p) (homVertex M N f a) (homVertex M N f b) := by
  induction p with
  | nil =>
    rw [wordRel_nil, wordRel_nil]
    exact (LinearMap.relMapsTo_graph_iff _ _ _ _).mpr rfl
  | cons p e ih =>
    rw [wordRel_cons, wordRel_cons]
    exact ih.relComp (relMapsTo_letterRel f e)

variable (M)

/-- A family of traversals, one per index. At indices in `s` every visited vector
must vanish, including all intermediate vectors. The last letter uses the graph
or inverse graph equation, and the prefix uses the same condition recursively. -/
def WordCompatible (s : Set ℕ) : {b : Symmetrify Q} → Path a b →
    (ℕ → M.obj a) → (ℕ → M.obj b) → Prop
  | _, .nil, x, y => x = y ∧ ∀ n ∈ s, x n = 0
  | _, .cons p e, x, y =>
    ∃ z, WordCompatible s p x z ∧ (∀ n, (z n, y n) ∈ letterRel M e) ∧ ∀ n ∈ s, y n = 0

/-- The empty path identifies the two families and requires zero vectors at indices in `s`. -/
@[simp]
theorem wordCompatible_nil (s : Set ℕ) (x y : ℕ → M.obj a) :
    WordCompatible M s (.nil : Path a a) x y ↔ x = y ∧ ∀ n ∈ s, x n = 0 := (Iff.rfl)

/-- A traversal of an appended path factors through a family of intermediate vectors at the
last letter. The prefix is compatible and the final vectors vanish at indices in `s`. -/
@[simp]
theorem wordCompatible_cons (s : Set ℕ) (p : Path a b) (e : b ⟶ c)
    (x : ℕ → M.obj a) (y : ℕ → M.obj c) :
    WordCompatible M s (p.cons e) x y ↔
      ∃ z, WordCompatible M s p x z ∧ (∀ n, (z n, y n) ∈ letterRel M e) ∧
        ∀ n ∈ s, y n = 0 := (Iff.rfl)

/-- Two vector families are compatible along `p` exactly when each pair of endpoints lies in
`wordRel M p` and both families vanish at every index in `s`. -/
theorem wordCompatible_iff (s : Set ℕ) (p : Path a b) (x : ℕ → M.obj a) (y : ℕ → M.obj b) :
    WordCompatible M s p x y ↔
      (∀ n, (x n, y n) ∈ wordRel M p) ∧ (∀ n ∈ s, x n = 0) ∧ ∀ n ∈ s, y n = 0 := by
  induction p with
  | nil =>
    simp only [wordCompatible_nil, wordRel_nil, LinearMap.mem_graph_iff, LinearMap.id_apply]
    exact ⟨fun ⟨h, hx⟩ => ⟨congrFun h.symm, hx, h ▸ hx⟩, fun ⟨h, hx, _⟩ => ⟨(funext h).symm, hx⟩⟩
  | @cons b c p e ih =>
    rw [wordCompatible_cons, wordRel_cons]
    constructor
    · rintro ⟨z, hz, he, hy⟩
      obtain ⟨hp, hx, _⟩ := (ih z).mp hz
      exact ⟨fun n => mem_relComp.mpr ⟨z n, hp n, he n⟩, hx, hy⟩
    · rintro ⟨h, hx, hy⟩
      have aux (n : ℕ) : ∃ z : M.obj b, (x n, z) ∈ wordRel M p ∧
          (z, y n) ∈ letterRel M e ∧ (n ∈ s → z = 0) := by
        by_cases hn : n ∈ s
        · rw [hx n hn, hy n hn]
          exact ⟨0, zero_mem _, zero_mem _, fun _ => rfl⟩
        obtain ⟨z, hp, he⟩ := mem_relComp.mp (h n)
        exact ⟨z, hp, he, fun hns => (hn hns).elim⟩
      choose z hp he hz using aux
      exact ⟨z, (ih z).mpr ⟨hp, hx, hz⟩, he, hy⟩

/-- Repeating the word toward the chosen cut gives the backward chain space.
Period `n` runs from `x (n + 1)` to `x n`. -/
theorem mem_relInfiniteChain_wordRel (p : Path a a) (v : M.obj a) :
    v ∈ (wordRel M p).relInfiniteChain ↔
      ∃ x : ℕ → M.obj a, x 0 = v ∧ WordCompatible M ∅ p (fun n => x (n + 1)) x := by
  simp [mem_relInfiniteChain, wordCompatible_iff]

/-- Requiring all letters of sufficiently distant periods to carry zero gives
the finite chain space. -/
theorem mem_relFiniteChain_wordRel (p : Path a a) (v : M.obj a) :
    v ∈ (wordRel M p).relFiniteChain ↔
      ∃ x : ℕ → M.obj a, x 0 = v ∧ ∃ N,
        WordCompatible M (Set.Ici N) p (fun n => x (n + 1)) x := by
  rw [mem_relFiniteChain_iff_eventually_zero]
  constructor
  · rintro ⟨x, h, hx, N, hz⟩
    exact ⟨x, h, N, (wordCompatible_iff ..).mpr
      ⟨hx, fun n hn => hz _ (Nat.le_succ_of_le hn), hz⟩⟩
  · rintro ⟨x, h, N, hw⟩
    obtain ⟨hx, _, hz⟩ := (wordCompatible_iff ..).mp hw
    exact ⟨x, h, hx, N, hz⟩

/-- The upper filtration terms for the two tails intersect in the regular numerator. -/
theorem relSharp_wordRel (p : Path a a) :
    (wordRel M p).relSharp =
      (wordRel M p).relInfiniteChain ⊓ (wordRel M p.reverse).relInfiniteChain := by
  rw [wordRel_reverse, relSharp_def]

/-- Replacing one upper term at a time by its lower term gives the denominator. -/
theorem relFlat_wordRel (p : Path a a) :
    (wordRel M p).relFlat =
      (wordRel M p).relInfiniteChain ⊓ (wordRel M p.reverse).relFiniteChain ⊔
      (wordRel M p).relFiniteChain ⊓ (wordRel M p.reverse).relInfiniteChain := by
  rw [wordRel_reverse, relFlat_def]

end

section Laurent

variable (R : Type u) [CommRing R]

/-- The periodic filtration functor of a closed path `p` sends `V` to the regular quotient C♯/C♭
for C = `wordRel V p`. A morphism acts by the map induced by its component at `a`.
Multiplication by the Laurent variable traverses the given period once. -/
-- The object must reduce to the regular quotient for clients to use its representatives.
@[expose]
noncomputable def periodicFiltrationFunctor (p : Path a a) :
    QuiverRep.{u, v, w, t} R Q ⥤ ModuleCat.{t} R[T;T⁻¹] where
  obj V := ModuleCat.of _ (wordRel V p).RelRegular
  map {V W} f := ModuleCat.ofHom <|
    (wordRel V p).relRegularLaurentMap (wordRel W p) (homVertex V W f a) (relMapsTo_wordRel f p)
  -- Both laws use `using!` because `homVertex` uses `vertexSpace`, while the word relation
  -- is stated on the definitionally equal objects of the representation.
  map_id V := by
    simpa only [homVertex_id V a, ModuleCat.ofHom_id] using!
      congrArg ModuleCat.ofHom (relRegularLaurentMap_id (wordRel V p))
  map_comp f g := by
    simpa only [homVertex_comp f g a, ModuleCat.ofHom_comp] using! congrArg ModuleCat.ofHom
      (relRegularLaurentMap_comp (relMapsTo_wordRel g p) (relMapsTo_wordRel f p))

variable {R} {V W : QuiverRep.{u, v, w, t} R Q}

/-- On morphisms the periodic filtration functor acts by the map induced at the chosen vertex. -/
@[simp]
theorem periodicFiltrationFunctor_map_hom (p : Path a a) (f : V ⟶ W) :
    ((periodicFiltrationFunctor R p).map f).hom =
      (wordRel V p).relRegularLaurentMap (wordRel W p) (homVertex V W f a)
        (relMapsTo_wordRel f p) := (rfl)

/-- The periodic filtration functor acts on elements via the induced Laurent-linear map. -/
theorem periodicFiltrationFunctor_map_hom_apply (p : Path a a) (f : V ⟶ W)
    (x : (wordRel V p).RelRegular) :
    ((periodicFiltrationFunctor R p).map f).hom x =
      (wordRel V p).relRegularLaurentMap (wordRel W p) (homVertex V W f a)
        (relMapsTo_wordRel f p) x := (rfl)

/-- Additivity gives compatibility with finite direct sums. -/
instance (p : Path a a) : (periodicFiltrationFunctor.{u, v, w, t} R p).Additive where
  map_add {V W f g} := ModuleCat.hom_ext <| LinearMap.ext <|
    fun (x : (wordRel V p).RelRegular) => by
      simp only [ModuleCat.hom_add, periodicFiltrationFunctor_map_hom_apply, homVertex_add f g a]
      exact DFunLike.congr_fun (relRegularLaurentMap_add (relMapsTo_wordRel f p)
        (relMapsTo_wordRel g p)) x

variable (V)

/-- Moving the cut past the first of two pieces. -/
noncomputable def periodicShift (p : Path a b) (q : Path b a) :
    (wordRel V (p.comp q)).RelRegular ≃ₗ[R[T;T⁻¹]] (wordRel V (q.comp p)).RelRegular :=
  (relRegularLaurentCongr (wordRel_comp V p q)).trans
    (((wordRel V p).relRegularLaurentShift (wordRel V q)).trans
      (relRegularLaurentCongr (wordRel_comp V q p).symm))

/-- On regular quotients the cyclic shift is the shift of the two composed relations. -/
theorem periodicShift_apply (p : Path a b) (q : Path b a)
    (x : (wordRel V (p.comp q)).RelRegular) :
    periodicShift V p q x = relRegularCongr (wordRel_comp V q p).symm
      ((wordRel V p).relRegularShift (wordRel V q) (relRegularCongr (wordRel_comp V p q) x)) := by
  simp only [periodicShift, LinearEquiv.trans_apply, relRegularLaurentCongr_apply,
    relRegularLaurentShift_apply]

/-- On regular quotients the inverse cyclic shift is the inverse shift of the composed relations. -/
theorem periodicShift_symm_apply (p : Path a b) (q : Path b a)
    (x : (wordRel V (q.comp p)).RelRegular) :
    (periodicShift V p q).symm x = relRegularCongr (wordRel_comp V p q).symm
      (((wordRel V p).relRegularShift (wordRel V q)).symm
        (relRegularCongr (wordRel_comp V q p) x)) := by
  simp only [periodicShift, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    relRegularLaurentCongr_symm, relRegularLaurentShift_symm_apply,
    relRegularLaurentCongr_apply]

/-- Shifting the cut past both pieces multiplies by the Laurent variable. -/
@[simp]
theorem periodicShift_periodicShift (p : Path a b) (q : Path b a)
    (x : (wordRel V (p.comp q)).RelRegular) :
    periodicShift V q p (periodicShift V p q x) = (T 1 : R[T;T⁻¹]) • x := by
  apply (relRegularLaurentCongr (wordRel_comp V p q)).injective
  simp only [periodicShift, LinearEquiv.trans_apply,
    ← relRegularLaurentCongr_symm (wordRel_comp V p q),
    ← relRegularLaurentCongr_symm (wordRel_comp V q p), LinearEquiv.apply_symm_apply,
    relRegularLaurentShift_relRegularLaurentShift, map_smul]

/-- The regular quotient of `p.reverse` is equivalent to that of `p` by a map semilinear
for the Laurent inversion T ↦ T⁻¹. -/
noncomputable def periodicReverse (p : Path a a) :
    (wordRel V p.reverse).RelRegular ≃ₛₗ[(invert (R := R)).toRingEquiv.toRingHom]
      (wordRel V p).RelRegular :=
  (relRegularLaurentCongr (wordRel_reverse V p)).trans (wordRel V p).relInvRegularLaurentEquiv

/-- The underlying map of reversal is the equivalence for the inverse relation. -/
theorem periodicReverse_apply (p : Path a a) (x : (wordRel V p.reverse).RelRegular) :
    periodicReverse V p x =
      (wordRel V p).relInvRegularEquiv (relRegularCongr (wordRel_reverse V p) x) := by
  simp only [periodicReverse, LinearEquiv.trans_apply, relInvRegularLaurentEquiv_apply,
    relRegularLaurentCongr_apply]

/-- The inverse of reversal uses the inverse equivalence for the inverse relation. -/
theorem periodicReverse_symm_apply (p : Path a a) (x : (wordRel V p).RelRegular) :
    (periodicReverse V p).symm x =
      relRegularCongr (wordRel_reverse V p).symm ((wordRel V p).relInvRegularEquiv.symm x) := by
  simp only [periodicReverse, LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    relRegularLaurentCongr_symm, relInvRegularLaurentEquiv_symm_apply, relRegularLaurentCongr_apply]

variable {V}

/-- Reversal commutes with maps of representations. -/
theorem periodicReverse_naturality (f : V ⟶ W) (p : Path a a)
    (x : (wordRel V p.reverse).RelRegular) :
    periodicReverse W p (((periodicFiltrationFunctor R p.reverse).map f).hom x) =
      ((periodicFiltrationFunctor R p).map f).hom (periodicReverse V p x) := by
  simp only [periodicReverse, LinearEquiv.trans_apply, periodicFiltrationFunctor_map_hom_apply]
  rw [relRegularLaurentCongr_relRegularLaurentMap (wordRel_reverse V p)
    (wordRel_reverse W p) (relMapsTo_wordRel f p.reverse) x]
  exact relInvRegularLaurentEquiv_relRegularLaurentMap _ _ _ (relMapsTo_wordRel f p) _

/-- Moving the cut commutes with maps of representations. -/
theorem periodicShift_naturality (f : V ⟶ W) (p : Path a b) (q : Path b a)
    (x : (wordRel V (p.comp q)).RelRegular) :
    periodicShift W p q (((periodicFiltrationFunctor R (p.comp q)).map f).hom x) =
      ((periodicFiltrationFunctor R (q.comp p)).map f).hom (periodicShift V p q x) := by
  have hp := relMapsTo_wordRel f p
  have hq := relMapsTo_wordRel f q
  simp only [periodicShift, LinearEquiv.trans_apply, periodicFiltrationFunctor_map_hom_apply]
  rw [relRegularLaurentCongr_relRegularLaurentMap (wordRel_comp V p q)
      (wordRel_comp W p q) (relMapsTo_wordRel f (p.comp q)) x,
    ← relRegularLaurentCongr_relRegularLaurentMap (wordRel_comp V q p).symm
      (wordRel_comp W q p).symm (hq.relComp hp),
    relRegularLaurentShift_relRegularLaurentMap _ _ hp hq]

/-- Cyclically permuting the two pieces gives naturally isomorphic functors. -/
noncomputable def periodicShiftIso (R : Type u) [CommRing R] (p : Path a b) (q : Path b a) :
    periodicFiltrationFunctor.{u, v, w, t} R (p.comp q) ≅ periodicFiltrationFunctor R (q.comp p) :=
  NatIso.ofComponents (fun V => (periodicShift V p q).toModuleIso) (by
    intro V W f
    apply ModuleCat.hom_ext
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    -- The forward map of `toModuleIso` evaluates by the underlying linear equivalence.
    exact periodicShift_naturality f p q x)

/-- The forward component of the cyclic isomorphism moves the cut past the first piece. -/
@[simp]
theorem periodicShiftIso_hom_app (V : QuiverRep.{u, v, w, t} R Q) (p : Path a b) (q : Path b a) :
    (periodicShiftIso R p q).hom.app V = (periodicShift V p q).toModuleIso.hom := (rfl)

/-- The backward component moves the cut back. -/
@[simp]
theorem periodicShiftIso_inv_app (V : QuiverRep.{u, v, w, t} R Q) (p : Path a b) (q : Path b a) :
    (periodicShiftIso R p q).inv.app V = (periodicShift V p q).toModuleIso.inv := (rfl)

end Laurent

end TauCeti.QuiverRep
