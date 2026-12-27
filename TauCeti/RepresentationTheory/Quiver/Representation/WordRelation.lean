/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Symmetric
public import TauCeti.RepresentationTheory.Quiver.Representation.Basic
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

/-- Reversing a letter exchanges the input and output of its relation. -/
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
theorem wordRel_cons (p : Path a b) (e : b ⟶ c) :
    wordRel M (p.cons e) = (wordRel M p).relComp (letterRel M e) := (rfl)

@[simp]
theorem wordRel_toPath (e : a ⟶ b) : wordRel M e.toPath = letterRel M e :=
  graph_id_relComp _

/-- The intermediate vector is existentially quantified by relational composition. -/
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
    -- The empty path and its reversal both act by the diagonal relation.
    change LinearMap.id.graph = (LinearMap.id.graph : Submodule k (M.obj a × M.obj a)).relInv
    ext ⟨x, y⟩
    simp [LinearMap.mem_graph_iff, eq_comm]
  | cons p e ih =>
    rw [Path.reverse, wordRel_comp, wordRel_toPath, letterRel_reverse, ih,
      wordRel_cons, relInv_relComp]

variable {M} {N : QuiverRep.{u, v, w, t} k Q}

/-- Naturality of an arrow map also controls the formal reverse. -/
theorem relMapsTo_letterRel (f : M ⟶ N) (e : a ⟶ b) :
    (letterRel M e).RelMapsTo (letterRel N e) (f.app a).hom (f.app b).hom := by
  cases e with
  | inl g =>
    exact (LinearMap.relMapsTo_graph_iff ..).mpr
      (congrArg ModuleCat.Hom.hom (f.naturality g.toPath))
  | inr g =>
    exact ((LinearMap.relMapsTo_graph_iff ..).mpr
      (congrArg ModuleCat.Hom.hom (f.naturality g.toPath))).relInv

/-- A morphism of representations preserves all word relations. -/
theorem relMapsTo_wordRel (f : M ⟶ N) (p : Path a b) :
    (wordRel M p).RelMapsTo (wordRel N p) (f.app a).hom (f.app b).hom := by
  induction p with
  | nil => exact (LinearMap.relMapsTo_graph_iff ..).mpr rfl
  | cons p e ih => exact ih.relComp (relMapsTo_letterRel f e)

variable (M)

/-- A family of traversals, one per index. At indices in `s` every visited vector
must vanish, including all intermediate vectors. The last letter uses the graph
or inverse graph equation, and the prefix uses the same condition recursively. -/
def Compatible (s : Set ℕ) : {b : Symmetrify Q} → Path a b →
    (ℕ → M.obj a) → (ℕ → M.obj b) → Prop
  | _, .nil, x, y => x = y ∧ ∀ n ∈ s, x n = 0
  | _, .cons p e, x, y =>
    ∃ z, Compatible s p x z ∧ (∀ n, (z n, y n) ∈ letterRel M e) ∧ ∀ n ∈ s, y n = 0

/-- Intermediate vectors can be chosen simultaneously, with prescribed zero
traversals wherever both endpoints vanish. -/
theorem compatible_iff (s : Set ℕ) (p : Path a b) (x : ℕ → M.obj a) (y : ℕ → M.obj b) :
    Compatible M s p x y ↔
      (∀ n, (x n, y n) ∈ wordRel M p) ∧ (∀ n ∈ s, x n = 0) ∧ ∀ n ∈ s, y n = 0 := by
  induction p with
  | nil =>
    simp only [Compatible, wordRel_nil, LinearMap.mem_graph_iff, LinearMap.id_apply]
    exact ⟨fun ⟨h, hx⟩ => ⟨congrFun h.symm, hx, h ▸ hx⟩, fun ⟨h, hx, _⟩ => ⟨(funext h).symm, hx⟩⟩
  | @cons b c p e ih =>
    rw [Compatible, wordRel_cons]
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
theorem mem_wordRel_relInfiniteChain (p : Path a a) (v : M.obj a) :
    v ∈ (wordRel M p).relInfiniteChain ↔
      ∃ x : ℕ → M.obj a, x 0 = v ∧ Compatible M ∅ p (fun n => x (n + 1)) x := by
  simp [mem_relInfiniteChain, compatible_iff]

/-- Requiring all letters of sufficiently distant periods to carry zero gives
the finite chain space. -/
theorem mem_wordRel_relFiniteChain (p : Path a a) (v : M.obj a) :
    v ∈ (wordRel M p).relFiniteChain ↔
      ∃ x : ℕ → M.obj a, x 0 = v ∧ ∃ N, Compatible M (Set.Ici N) p (fun n => x (n + 1)) x := by
  rw [mem_relFiniteChain_iff_eventually_zero]
  constructor
  · rintro ⟨x, h, hx, N, hz⟩
    exact ⟨x, h, N, (compatible_iff ..).mpr
      ⟨hx, fun n hn => hz _ (Nat.le_succ_of_le hn), hz⟩⟩
  · rintro ⟨x, h, N, hw⟩
    obtain ⟨hx, _, hz⟩ := (compatible_iff ..).mp hw
    exact ⟨x, h, hx, N, hz⟩

/-- The upper filtration terms for the two tails intersect in the regular numerator. -/
theorem wordRel_relSharp (p : Path a a) :
    (wordRel M p).relSharp =
      (wordRel M p).relInfiniteChain ⊓ (wordRel M p.reverse).relInfiniteChain := by
  rw [wordRel_reverse, relSharp_def]

/-- Replacing one upper term at a time by its lower term gives the denominator. -/
theorem wordRel_relFlat (p : Path a a) :
    (wordRel M p).relFlat =
      (wordRel M p).relInfiniteChain ⊓ (wordRel M p.reverse).relFiniteChain ⊔
      (wordRel M p).relFiniteChain ⊓ (wordRel M p.reverse).relInfiniteChain := by
  rw [wordRel_reverse, relFlat_def]

end

section Laurent

variable (R : Type u) [CommRing R]

/-- The periodic filtration functor. Multiplication by the Laurent variable
traverses the given period once, in the order of its letters. -/
-- The object must reduce to the regular quotient for clients to use its representatives.
@[expose]
noncomputable def periodicFiltration (p : Path a a) :
    QuiverRep.{u, v, w, t} R Q ⥤ ModuleCat.{t} R[T;T⁻¹] where
  obj V := ModuleCat.of _ (wordRel V p).RelRegular
  map {V W} f := ModuleCat.ofHom <|
    (wordRel V p).relRegularLaurentMap (wordRel W p) (f.app a).hom (relMapsTo_wordRel f p)
  map_id V := congrArg ModuleCat.ofHom (relRegularLaurentMap_id (wordRel V p))
  map_comp f g := congrArg ModuleCat.ofHom
    (relRegularLaurentMap_comp (relMapsTo_wordRel g p) (relMapsTo_wordRel f p))

/-- Additivity gives compatibility with finite direct sums. -/
instance (p : Path a a) : (periodicFiltration.{u, v, w, t} R p).Additive where
  map_add {V W f g} := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    -- The components are indexed by Paths Q, definitionally the same vertices as
    -- Symmetrify Q. State the equality on the two underlying vertex maps.
    let h := relMapsTo_wordRel f p
    let g' := relMapsTo_wordRel g p
    let C := wordRel V p
    let D := wordRel W p
    change C.relRegularLaurentMap D _ (h.add g') x =
      C.relRegularLaurentMap D _ h x + C.relRegularLaurentMap D _ g' x
    erw [relRegularLaurentMap_apply C D _ (h.add g') x,
      relRegularLaurentMap_apply C D _ h x, relRegularLaurentMap_apply C D _ g' x]
    exact DFunLike.congr_fun (relRegularMap_add h g') x

variable {R} (V : QuiverRep.{u, v, w, t} R Q)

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

/-- Reversing the traversal inverts the parameter. -/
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

variable {V} {W : QuiverRep.{u, v, w, t} R Q}

/-- Reversal commutes with maps of representations. -/
theorem periodicReverse_naturality (f : V ⟶ W) (p : Path a a)
    (x : (wordRel V p.reverse).RelRegular) :
    periodicReverse W p (((periodicFiltration R p.reverse).map f).hom x) =
      ((periodicFiltration R p).map f).hom (periodicReverse V p x) := by
  let h := relMapsTo_wordRel f p
  unfold periodicReverse
  simp only [LinearEquiv.trans_apply, periodicFiltration, ModuleCat.hom_ofHom]
  -- The vertex a is shared by the doubled quiver and the path category. The
  -- transport rewrite must unfold both type aliases.
  erw [relRegularLaurentCongr_relRegularLaurentMap (wordRel_reverse V p)
    (wordRel_reverse W p) (relMapsTo_wordRel f p.reverse) x]
  simp only [relInvRegularLaurentEquiv_apply, relRegularLaurentMap_apply]
  erw [relRegularLaurentMap_apply _ _ _ h]
  exact relInvRegularEquiv_relRegularMap _ _ _ h _

/-- Cyclically permuting the two pieces gives naturally isomorphic functors. -/
noncomputable def periodicShiftIso (R : Type u) [CommRing R] (p : Path a b) (q : Path b a) :
    periodicFiltration.{u, v, w, t} R (p.comp q) ≅ periodicFiltration R (q.comp p) :=
  NatIso.ofComponents (fun V => (periodicShift V p q).toModuleIso) (by
    intro V W f
    let h := relMapsTo_wordRel f p
    let g := relMapsTo_wordRel f q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    -- Evaluate the component square on the regular quotients. As for reversal,
    -- the vertex indices agree after unfolding Paths and Symmetrify.
    change periodicShift W p q
        ((wordRel V (p.comp q)).relRegularLaurentMap _ _ (relMapsTo_wordRel f _) x) =
      (wordRel V (q.comp p)).relRegularLaurentMap _ _ (relMapsTo_wordRel f _)
        (periodicShift V p q x)
    simp only [periodicShift, LinearEquiv.trans_apply]
    erw [relRegularLaurentCongr_relRegularLaurentMap (wordRel_comp V p q)
        (wordRel_comp W p q) (relMapsTo_wordRel f (p.comp q)) x,
      ← relRegularLaurentCongr_relRegularLaurentMap (wordRel_comp V q p).symm
        (wordRel_comp W q p).symm (g.relComp h)]
    simp only [relRegularLaurentShift_apply, relRegularLaurentMap_apply]
    erw [relRegularLaurentShift_apply (wordRel V p) (wordRel V q)]
    exact congrArg (relRegularLaurentCongr (wordRel_comp W q p).symm)
      (relRegularShift_relRegularMap _ _ h g _))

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
