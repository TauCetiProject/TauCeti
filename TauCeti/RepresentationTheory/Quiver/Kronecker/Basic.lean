/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.TotalPath
public import TauCeti.RepresentationTheory.Quiver.Acyclic.Basic
public import TauCeti.RepresentationTheory.Quiver.Reflection.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Finite.Sum

/-!
# The generalized Kronecker quiver

The generalized Kronecker quiver has two vertices, a source and a target, and one arrow from the
source to the target for each element of an arrow type `A`. Taking `A = Fin 2` gives the
*Kronecker quiver* `• ⇉ •`, the smallest connected acyclic quiver that is not of Dynkin type and
hence the boundary case of Gabriel's theorem; `A = Fin 1` gives the `A₂` quiver `• → •`. (Dropping
acyclicity there would be wrong: the one-loop quiver of
`TauCeti.RepresentationTheory.Quiver.OneLoop.Basic` is connected, smaller, and not of Dynkin
type.)

This file constructs the quiver and classifies its paths: it is acyclic, and its only nontrivial
paths are the arrows themselves. The equivalence `totalPathEquivArrowSumBool` identifies all
indexed paths with `A ⊕ Bool`, supporting transport of finiteness, countability and infinitude.
The same classification is carried out for the quiver reflected
at its target, which is the generalized Kronecker quiver read the other way round. The dimension
of its path algebra is computed in `TauCeti.RepresentationTheory.Quiver.Kronecker.PathAlgebra`,
its Euler and Tits forms in
`TauCeti.RepresentationTheory.Quiver.Kronecker.EulerForm`. Its representations are built in
`TauCeti.RepresentationTheory.Quiver.Kronecker.Representation`, and its representation type --
infinite as soon as there are two arrows -- is settled in
`TauCeti.RepresentationTheory.Quiver.Kronecker.FiniteRepType`.

## Main definitions

* `TauCeti.Quiver.Kronecker A`: the vertex type, with constructors `src` and `tgt` and a `Quiver`
  instance whose only arrows are `src ⟶ tgt`, indexed by `A`.
* `TauCeti.Quiver.Kronecker.arrow`: the arrow attached to an element of the arrow type.
* `TauCeti.Quiver.Kronecker.vertexEquiv`: the two vertices as indices in `Fin 2`, the target first.
* `TauCeti.Quiver.Kronecker.pathEquivArrow`: the paths from `src` to `tgt` are the arrows.
* `TauCeti.Quiver.Kronecker.totalPathEquivArrowSumBool`: indexed paths are the arrow type plus
  two Boolean-labelled trivial paths, with `false` for the target and `true` for the source.
* `TauCeti.Quiver.Kronecker.reflectHomEquivArrow`: the arrows from `tgt` to `src` of the quiver
  reflected at `tgt` are the arrows of the original, reversed.
* `TauCeti.Quiver.Kronecker.reflectPathEquivArrow`: the paths from `tgt` to `src` of the quiver
  reflected at `tgt` are again the arrows.

## Main results

* `TauCeti.Quiver.Kronecker.isAcyclic`: the quiver is acyclic, since all of its arrows run the
  same way.
* `TauCeti.Quiver.Kronecker.sigma_hom_src_eq`: over the `A₂` quiver only one arrow leaves the
  source.
* `TauCeti.Quiver.Kronecker.card_path_src_tgt`: there are as many paths from the source to the
  target as there are arrows.
* `TauCeti.Quiver.Kronecker.totalPath_eq_or`: every indexed path is trivial at a vertex or
  traces a single arrow, with no finiteness assumption on the arrow type.
* `TauCeti.Quiver.Kronecker.card_totalPath`: with `n` arrows there are `n + 2` indexed paths.
* `TauCeti.Quiver.Kronecker.isSink_reflect_src`: reflecting at `tgt` makes the source a sink, so
  the reflected quiver is the generalized Kronecker quiver with the opposite orientation.

## References

Derksen--Weyman, *An Introduction to Quiver Representations*, and Assem--Simson--Skowroński,
*Elements of the Representation Theory of Associative Algebras I*, Ch. II.
-/

public section

namespace TauCeti

open _root_.Quiver

universe v w

namespace Quiver

/-- The generalized Kronecker quiver on an arrow type `A`: two vertices, a source `src` and a
target `tgt`, with one arrow `src ⟶ tgt` for each element of `A` and no other arrows. The classical
Kronecker quiver `• ⇉ •` is the case `A = Fin 2`, and the `A₂` quiver `• → •` is the case
`A = Fin 1`. -/
inductive Kronecker (A : Type v) : Type
  | /-- The source vertex, the tail of every arrow. -/ src : Kronecker A
  | /-- The target vertex, the head of every arrow. -/ tgt : Kronecker A

namespace Kronecker

variable {A : Type v}

instance : _root_.Quiver.{v} (Kronecker A) where
  Hom a b :=
    match a, b with
    | .src, .tgt => A
    | _, _ => PEmpty

/-! ### The two vertices -/

/-- The source and the target are distinct vertices. -/
theorem src_ne_tgt : (src : Kronecker A) ≠ tgt := by simp

-- The `deriving DecidableEq` handler would ask for `[DecidableEq A]`, which the two constructors
-- plainly do not need.
instance : DecidableEq (Kronecker A)
  | .src, .src => isTrue rfl
  | .src, .tgt => isFalse src_ne_tgt
  | .tgt, .src => isFalse src_ne_tgt.symm
  | .tgt, .tgt => isTrue rfl

instance : Fintype (Kronecker A) where
  elems := {(src : Kronecker A), tgt}
  complete x := by cases x <;> simp

/-- The vertex type is the pair `{src, tgt}`. -/
theorem univ_eq : (Finset.univ : Finset (Kronecker A)) = {(src : Kronecker A), tgt} :=
  -- The parentheses keep this an ordinary proof term rather than an exported `rfl` theorem, which
  -- would expose the body of the `Fintype` instance.
  (rfl)

@[simp]
theorem card_eq_two : Fintype.card (Kronecker A) = 2 := by
  rw [Fintype.card, univ_eq, Finset.card_pair src_ne_tgt]

/-- A sum over the two vertices is the sum of its two values. -/
@[simp]
theorem sum_univ {M : Type w} [AddCommMonoid M] (f : Kronecker A → M) :
    ∑ v, f v = f src + f tgt := by
  rw [univ_eq, Finset.sum_pair src_ne_tgt]

/-- A function on the vertices vanishes exactly when both of its values do. -/
theorem eq_zero_iff {M : Type w} [Zero M] {f : Kronecker A → M} :
    f = 0 ↔ f src = 0 ∧ f tgt = 0 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => funext fun v => ?_⟩
  cases v
  · exact h.1
  · exact h.2

/-- The two vertices as indices in `Fin 2`, **the target first**: `tgt` is `0` and `src` is `1`.

The order is the one that makes the path algebra upper triangular rather than lower triangular. In
`TauCeti.RepresentationTheory.Quiver.Kronecker.UpperTriangular.Basic` a path is sent to the matrix
unit in the row of its target and the column of its source, because an arrow acts on a left module
from its source to its target; so the arrows, all of which run from `src` to `tgt`, occupy entries
above the diagonal exactly when `tgt` comes first. -/
def vertexEquiv : Kronecker A ≃ Fin 2 where
  toFun
    | .src => 1
    | .tgt => 0
  invFun i := if i = 0 then tgt else src
  left_inv v := by cases v <;> rfl
  right_inv
    | 0 => rfl
    | 1 => rfl

@[simp]
theorem vertexEquiv_src : vertexEquiv (src : Kronecker A) = 1 :=
  -- The parentheses keep this an ordinary proof term rather than an exported `rfl` theorem, which
  -- would force `vertexEquiv` to be `@[expose]`.
  (rfl)

@[simp]
theorem vertexEquiv_tgt : vertexEquiv (tgt : Kronecker A) = 0 := (rfl)

@[simp]
theorem vertexEquiv_symm_zero : vertexEquiv.symm (0 : Fin 2) = (tgt : Kronecker A) := (rfl)

@[simp]
theorem vertexEquiv_symm_one : vertexEquiv.symm (1 : Fin 2) = (src : Kronecker A) := (rfl)

/-! ### The arrows -/

/-- The arrow of the generalized Kronecker quiver indexed by an element of the arrow type. The
arrows from the source to the target are exactly the elements of the arrow type, and the
identification is definitional. -/
def arrow (a : A) : (src : Kronecker A) ⟶ tgt := a

/-- The arrows from the source to the target are the elements of the arrow type, and `arrow` is
that identification. This is not `@[simp]`: rewriting `arrow a` to `a` would erase the named
constructor from every goal, leaving `toPath_arrow` and the `pathEquivArrow` lemmas below unable to
fire. -/
theorem arrow_def (a : A) : arrow a = (a : (src : Kronecker A) ⟶ tgt) :=
  -- The parentheses keep this an ordinary proof term rather than an exported `rfl` theorem, which
  -- would force `arrow` to be `@[expose]`.
  (rfl)

instance : IsEmpty ((src : Kronecker A) ⟶ src) := inferInstanceAs (IsEmpty PEmpty)

instance : IsEmpty ((tgt : Kronecker A) ⟶ src) := inferInstanceAs (IsEmpty PEmpty)

instance : IsEmpty ((tgt : Kronecker A) ⟶ tgt) := inferInstanceAs (IsEmpty PEmpty)

/-- No arrow ends at the source vertex. -/
theorem isEmpty_hom_to_src (a : Kronecker A) : IsEmpty (a ⟶ (src : Kronecker A)) := by
  cases a <;> infer_instance

/-- No arrow starts at the target vertex. -/
theorem isEmpty_hom_from_tgt (b : Kronecker A) : IsEmpty ((tgt : Kronecker A) ⟶ b) := by
  cases b <;> infer_instance

/-- The source vertex is a source. -/
theorem isSource_src : IsSource (src : Kronecker A) :=
  (isSource_iff _).mpr isEmpty_hom_to_src

/-- The target vertex is a sink. -/
theorem isSink_tgt : IsSink (tgt : Kronecker A) :=
  (isSink_iff _).mpr isEmpty_hom_from_tgt

/-- Over the `A₂` quiver there is exactly one arrow from the source to the target. -/
instance instUniqueHomSrcTgt [Unique A] : Unique ((src : Kronecker A) ⟶ tgt) where
  default := arrow default
  uniq a := by
    rw [arrow_def]
    exact Unique.eq_default (α := A) a

/-- Over the `A₂` quiver the arrow indexed by the element of `A` is the only arrow out of the
source. -/
theorem sigma_hom_src_eq [Unique A] (b : (l : Kronecker A) × (src ⟶ l)) :
    b = ⟨tgt, arrow default⟩ := by
  obtain ⟨_ | _, b⟩ := b
  · exact isEmptyElim b
  · exact congrArg _ (Subsingleton.elim _ _)

instance instFiniteHom [Finite A] : ∀ a b : Kronecker A, Finite (a ⟶ b)
  | .src, .src => inferInstanceAs (Finite PEmpty)
  | .src, .tgt => inferInstanceAs (Finite A)
  | .tgt, .src => inferInstanceAs (Finite PEmpty)
  | .tgt, .tgt => inferInstanceAs (Finite PEmpty)

instance instFintypeHom [Fintype A] : ∀ a b : Kronecker A, Fintype (a ⟶ b)
  | .src, .src => Fintype.ofIsEmpty
  | .src, .tgt => inferInstanceAs (Fintype A)
  | .tgt, .src => Fintype.ofIsEmpty
  | .tgt, .tgt => Fintype.ofIsEmpty

/-- There are as many arrows from the source to the target as there are elements of the arrow
type. -/
@[simp]
theorem card_hom_src_tgt [Fintype A] :
    Fintype.card ((src : Kronecker A) ⟶ tgt) = Fintype.card A :=
  -- The parentheses keep this an ordinary proof term rather than an exported `rfl` theorem, which
  -- would expose the bodies of the `Quiver` and `Fintype` instances.
  (rfl)

/-! ### The paths -/

/-- The only closed path at the source vertex is the trivial one. -/
theorem path_src_src_eq_nil (p : Path (src : Kronecker A) src) : p = Path.nil := by
  cases p with
  | nil => rfl
  | cons _ e => exact (isEmpty_hom_to_src _).elim e

/-- The only closed path at the target vertex is the trivial one. -/
theorem path_tgt_tgt_eq_nil (p : Path (tgt : Kronecker A) tgt) : p = Path.nil := by
  cases p with
  | cons q e =>
      have h := isSink_tgt.eq_of_path q
      subst h
      exact (isEmpty_hom_from_tgt _).elim e
  | nil => rfl

/-- The generalized Kronecker quiver is acyclic: all of its arrows run the same way. -/
theorem isAcyclic : Quiver.IsAcyclic (Kronecker A) :=
  isAcyclic_def.mpr fun a p => by
    cases a
    · exact path_src_src_eq_nil p
    · exact path_tgt_tgt_eq_nil p

instance : Unique (Path (src : Kronecker A) src) where
  default := Path.nil
  uniq := path_src_src_eq_nil

instance : Unique (Path (tgt : Kronecker A) tgt) where
  default := Path.nil
  uniq := path_tgt_tgt_eq_nil

instance : IsEmpty (Path (tgt : Kronecker A) src) :=
  ⟨fun p => src_ne_tgt (isSink_tgt.eq_of_path p).symm⟩

/-- The length-one path traced by an arrow of the generalized Kronecker quiver. -/
def arrowPath (a : A) : Path (src : Kronecker A) tgt := (arrow a).toPath

/-- The length-one path of an arrow is the path that arrow traces. -/
@[simp]
theorem toPath_arrow (a : A) : (arrow a).toPath = arrowPath a := (rfl)

/-- Distinct arrows trace distinct paths. -/
theorem arrowPath_injective : Function.Injective (arrowPath (A := A)) := by
  intro a b h
  simpa [arrowPath, arrow, Hom.toPath] using h

/-- Every path from the source to the target is a single arrow. -/
theorem arrowPath_surjective : Function.Surjective (arrowPath (A := A)) := by
  intro p
  cases p with
  | @cons b _ q e =>
      cases b with
      | src => exact ⟨e, by rw [path_src_src_eq_nil q]; rfl⟩
      | tgt => exact (isEmpty_hom_from_tgt _).elim e

/-- **Over the `A₂` quiver there is exactly one path from the source to the target**: the arrows
are the paths `src → tgt`, and there is only one arrow. -/
instance instUniquePathSrcTgt [Unique A] : Unique (Path (src : Kronecker A) tgt) where
  default := arrowPath default
  uniq p := by
    obtain ⟨a, rfl⟩ := arrowPath_surjective p
    rw [Unique.eq_default a]

/-- The paths from the source to the target of the generalized Kronecker quiver are its arrows. -/
noncomputable def pathEquivArrow : Path (src : Kronecker A) tgt ≃ A :=
  (Equiv.ofBijective arrowPath ⟨arrowPath_injective, arrowPath_surjective⟩).symm

/-- The inverse of the classification sends an arrow to the path it traces; the two are the same
construction, so this holds definitionally. -/
@[simp]
theorem pathEquivArrow_symm_apply (a : A) : pathEquivArrow.symm a = arrowPath a :=
  -- The parentheses keep this an ordinary proof term rather than an exported `rfl` theorem, which
  -- would force `pathEquivArrow` to be `@[expose]`; the three lemmas here are the whole interface.
  (rfl)

/-- The classification sends the path traced by an arrow back to that arrow. -/
@[simp]
theorem pathEquivArrow_arrowPath (a : A) : pathEquivArrow (arrowPath a) = a := by
  rw [← pathEquivArrow_symm_apply, Equiv.apply_symm_apply]

/-- Every path from the source to the target is traced by the arrow it classifies. -/
@[simp]
theorem arrowPath_pathEquivArrow (p : Path (src : Kronecker A) tgt) :
    arrowPath (pathEquivArrow p) = p := by
  rw [← pathEquivArrow_symm_apply, Equiv.symm_apply_apply]

/-- Indexed paths are the arrows together with two trivial paths. The Boolean labels follow the
vertex order: `false` represents the target, and `true` represents the source. -/
noncomputable def totalPathEquivArrowSumBool : Quiver.TotalPath (Kronecker A) ≃ A ⊕ Bool where
  toFun
    | ⟨.src, .src, _⟩ => .inr true
    | ⟨.src, .tgt, p⟩ => .inl (pathEquivArrow p)
    | ⟨.tgt, .src, p⟩ => isEmptyElim p
    | ⟨.tgt, .tgt, _⟩ => .inr false
  invFun
    | .inl a => ⟨src, tgt, arrowPath a⟩
    | .inr false => ⟨tgt, tgt, Path.nil⟩
    | .inr true => ⟨src, src, Path.nil⟩
  left_inv x := by
    obtain ⟨a, b, p⟩ := x
    cases a <;> cases b
    · simp only [path_src_src_eq_nil]
    · simp only [arrowPath_pathEquivArrow]
    · exact isEmptyElim p
    · simp only [path_tgt_tgt_eq_nil]
  right_inv x := by
    cases x with
    | inl a => simp only [pathEquivArrow_arrowPath]
    | inr b => cases b <;> rfl

/-- An arrow path is classified by the arrow it traces. -/
@[simp]
theorem totalPathEquivArrowSumBool_arrowPath (a : A) :
    totalPathEquivArrowSumBool ⟨src, tgt, arrowPath a⟩ = Sum.inl a := by
  simp [totalPathEquivArrowSumBool]

/-- The trivial path at the target has Boolean label `false`. -/
@[simp]
theorem totalPathEquivArrowSumBool_tgt_nil :
    totalPathEquivArrowSumBool (A := A) ⟨tgt, tgt, Path.nil⟩ = Sum.inr false := (rfl)

/-- The trivial path at the source has Boolean label `true`. -/
@[simp]
theorem totalPathEquivArrowSumBool_src_nil :
    totalPathEquivArrowSumBool (A := A) ⟨src, src, Path.nil⟩ = Sum.inr true := (rfl)

/-- An arrow label reconstructs the path it traces. -/
@[simp]
theorem totalPathEquivArrowSumBool_symm_inl (a : A) :
    totalPathEquivArrowSumBool.symm (Sum.inl a) = ⟨src, tgt, arrowPath a⟩ := (rfl)

/-- Boolean label `false` reconstructs the trivial path at the target. -/
@[simp]
theorem totalPathEquivArrowSumBool_symm_inr_false :
    (totalPathEquivArrowSumBool (A := A)).symm (Sum.inr false) =
      ⟨tgt, tgt, Path.nil⟩ := (rfl)

/-- Boolean label `true` reconstructs the trivial path at the source. -/
@[simp]
theorem totalPathEquivArrowSumBool_symm_inr_true :
    (totalPathEquivArrowSumBool (A := A)).symm (Sum.inr true) =
      ⟨src, src, Path.nil⟩ := (rfl)

/-- Each path of a generalized Kronecker quiver is a trivial path at one of its two vertices,
or the length-one path traced by an arrow. -/
theorem totalPath_eq_or (x : Quiver.TotalPath (Kronecker A)) :
    x = ⟨tgt, tgt, Path.nil⟩ ∨ (∃ a : A, x = ⟨src, tgt, arrowPath a⟩) ∨
      x = ⟨src, src, Path.nil⟩ := by
  cases h : totalPathEquivArrowSumBool x with
  | inl a =>
      exact Or.inr (Or.inl ⟨a, totalPathEquivArrowSumBool.injective (by simpa using h)⟩)
  | inr b =>
      cases b
      · exact Or.inl (totalPathEquivArrowSumBool.injective (by simpa using h))
      · exact Or.inr (Or.inr (totalPathEquivArrowSumBool.injective (by simpa using h)))

/-- A generalized Kronecker quiver with finitely many arrows has finitely many paths. -/
instance instFiniteTotalPath [Finite A] : Finite (Quiver.TotalPath (Kronecker A)) :=
  Finite.of_equiv (A ⊕ Bool) totalPathEquivArrowSumBool.symm

noncomputable instance instFintypePath [Fintype A] : ∀ a b : Kronecker A, Fintype (Path a b)
  | .src, .src => Unique.fintype
  | .src, .tgt => Fintype.ofEquiv A pathEquivArrow.symm
  | .tgt, .src => Fintype.ofIsEmpty
  | .tgt, .tgt => Unique.fintype

/-- There are as many paths from the source to the target as there are arrows: by
`pathEquivArrow`, each such path is a single arrow. -/
@[simp]
theorem card_path_src_tgt [Fintype A] :
    Fintype.card (Path (src : Kronecker A) tgt) = Fintype.card A :=
  Fintype.card_congr pathEquivArrow

/-- The generalized Kronecker quiver on `n` arrows has `n + 2` paths: the two trivial paths and the
arrows themselves. -/
-- Prefer this normal form to unfolding `TotalPath` with `Fintype.card_sigma`.
@[simp high]
theorem card_totalPath [Fintype A] :
    Fintype.card (Quiver.TotalPath (Kronecker A)) = Fintype.card A + 2 := by
  simpa using Fintype.card_congr (totalPathEquivArrowSumBool (A := A))

/-! ### The reflected quiver

A vertex of the quiver reflected at `tgt` has to be written `@IsSink (Reflect (Kronecker A) tgt) _
src` rather than `IsSink (src : Reflect (Kronecker A) tgt)`: `TauCeti.Quiver.Reflect` is a type
synonym for the vertex type, so the ascription is discharged definitionally and the quiver
instance elaborated from it would be the unreflected one. -/

/-- **In the reflected quiver the source vertex is a sink.** Reflecting at `tgt` reverses every
arrow, so the generalized Kronecker quiver becomes the same quiver read the other way round. -/
theorem isSink_reflect_src : @IsSink (Reflect (Kronecker A) tgt) _ src :=
  (@isSink_iff (Reflect (Kronecker A) tgt) _ src).mpr fun b ↦ by
    cases b with
    | src =>
      rw [hom_reflect tgt src src, reflectHom_of_ne_of_ne src_ne_tgt src_ne_tgt]
      infer_instance
    | tgt =>
      rw [hom_reflect tgt src tgt, reflectHom_right]
      infer_instance

/-- In the reflected quiver the target vertex is a source, since it was a sink. -/
theorem isSource_reflect_tgt : @IsSource (Reflect (Kronecker A) tgt) _ tgt :=
  (isSink_tgt (A := A)).isSource_reflect

/-- The only closed path at the source of the reflected quiver is the trivial one. -/
instance : Unique (@Path (Reflect (Kronecker A) tgt) _ src src) where
  default := Path.nil
  uniq := isSink_reflect_src.path_self_eq_nil

/-- The only closed path at the target of the reflected quiver is the trivial one. -/
instance : Unique (@Path (Reflect (Kronecker A) tgt) _ tgt tgt) where
  default := Path.nil
  uniq := isSource_reflect_tgt.path_self_eq_nil

/-- The reflected quiver has no path from the source to the target: its arrows all run the other
way. -/
instance : IsEmpty (@Path (Reflect (Kronecker A) tgt) _ src tgt) :=
  ⟨fun p ↦ src_ne_tgt (isSink_reflect_src.eq_of_path p)⟩

/-- The length-one path of the reflected quiver traced by the reversed arrow attached to an
element of the arrow type. -/
noncomputable def reflectArrowPath (a : A) : @Path (Reflect (Kronecker A) tgt) _ tgt src :=
  (reflectArrow tgt (arrow a)).toPath

/-- The path attached to an element of the arrow type is the one its reversed arrow traces. -/
theorem reflectArrowPath_def (a : A) :
    reflectArrowPath a = (reflectArrow tgt (arrow a)).toPath :=
  -- The parentheses keep this an ordinary proof term rather than an exported `rfl` theorem, which
  -- would force `reflectArrowPath` to be `@[expose]`.
  (rfl)

/-- The arrows `tgt ⟶ src` of the reflected quiver are the elements of the arrow type: reflecting
at `tgt` reverses exactly the arrows `src ⟶ tgt`, which are the arrow type itself. -/
private theorem hom_reflect_tgt_src : (@Hom (Reflect (Kronecker A) tgt) _ tgt src) = A :=
  (hom_reflect tgt tgt src).trans (reflectHom_left tgt src)

/-- **The arrows `tgt ⟶ src` of the reflected quiver are the elements of the arrow type**, each
being the reversal `TauCeti.Quiver.reflectArrow` of the arrow `src ⟶ tgt` it names. This is the
arrow-level form of the path classification `reflectPathEquivArrow` below, and it is what reads an
arrow of the reflected quiver back as an arrow of the generalized Kronecker quiver. -/
def reflectHomEquivArrow : (@Hom (Reflect (Kronecker A) tgt) _ tgt src) ≃ A :=
  Equiv.cast hom_reflect_tgt_src

/-- Reading the reversal of an arrow back recovers the element of the arrow type it came from. -/
@[simp]
theorem reflectHomEquivArrow_reflectArrow (a : A) :
    reflectHomEquivArrow (reflectArrow tgt (arrow a)) = a :=
  cast_reflectArrow tgt (arrow a) hom_reflect_tgt_src

/-- **Every arrow `tgt ⟶ src` of the reflected quiver is a reversed arrow**: reversing the arrow
it is read back as recovers it. This is the elimination rule that the path classification below
runs on. -/
@[simp]
theorem reflectArrow_arrow_reflectHomEquivArrow (e : @Hom (Reflect (Kronecker A) tgt) _ tgt src) :
    reflectArrow tgt (arrow (reflectHomEquivArrow e)) = e :=
  reflectArrow_cast tgt e hom_reflect_tgt_src

/-- Distinct arrows trace distinct paths in the reflected quiver. -/
theorem reflectArrowPath_injective : Function.Injective (reflectArrowPath (A := A)) := by
  intro a b h
  rw [reflectArrowPath_def, reflectArrowPath_def] at h
  have h₁ : reflectArrow tgt (arrow a) = reflectArrow tgt (arrow b) := by injection h
  simpa using congrArg reflectHomEquivArrow h₁

/-- **Every path from the target to the source of the reflected quiver is a single reversed
arrow**: the target is a source there and the source is a sink, so no two arrows compose. -/
theorem reflectArrowPath_surjective : Function.Surjective (reflectArrowPath (A := A)) := by
  intro p
  cases p with
  | @cons b _ q e =>
    cases b with
    | src => exact (isSink_reflect_src.isEmpty_hom _).elim e
    | tgt =>
      refine ⟨reflectHomEquivArrow e, ?_⟩
      rw [reflectArrowPath_def, isSource_reflect_tgt.path_self_eq_nil q,
        reflectArrow_arrow_reflectHomEquivArrow]
      rfl

/-- **The paths `tgt → src` of the reflected quiver are the elements of the arrow type**, exactly
as the paths `src → tgt` of the generalized Kronecker quiver are, by
`TauCeti.Quiver.Kronecker.pathEquivArrow`. -/
noncomputable def reflectPathEquivArrow : @Path (Reflect (Kronecker A) tgt) _ tgt src ≃ A :=
  (Equiv.ofBijective reflectArrowPath
    ⟨reflectArrowPath_injective, reflectArrowPath_surjective⟩).symm

/-- The inverse of the classification sends an element of the arrow type to the path its reversed
arrow traces; the two are the same construction, so this holds definitionally. -/
@[simp]
theorem reflectPathEquivArrow_symm_apply (a : A) :
    reflectPathEquivArrow.symm a = reflectArrowPath a :=
  -- The parentheses keep this an ordinary proof term rather than an exported `rfl` theorem, which
  -- would force `reflectPathEquivArrow` to be `@[expose]`; the three lemmas here are the whole
  -- interface.
  (rfl)

/-- The classification sends the path traced by a reversed arrow back to the element of the arrow
type it came from. -/
@[simp]
theorem reflectPathEquivArrow_reflectArrowPath (a : A) :
    reflectPathEquivArrow (reflectArrowPath a) = a := by
  rw [← reflectPathEquivArrow_symm_apply, Equiv.apply_symm_apply]

/-- Every path from the target to the source of the reflected quiver is traced by the reversed
arrow it classifies. -/
@[simp]
theorem reflectArrowPath_reflectPathEquivArrow (p : @Path (Reflect (Kronecker A) tgt) _ tgt src) :
    reflectArrowPath (reflectPathEquivArrow p) = p := by
  rw [← reflectPathEquivArrow_symm_apply, Equiv.symm_apply_apply]

-- The endpoints are taken in `Kronecker A` rather than in `Reflect (Kronecker A) tgt`, although
-- the two are the same type: instance search does not unfold the type synonym, so an instance
-- stated with endpoints in `Reflect (Kronecker A) tgt` would apply to no goal naming a vertex,
-- `src` and `tgt` being constructors of `Kronecker A`.
noncomputable instance instFintypeReflectPath [Fintype A] :
    ∀ a b : Kronecker A, Fintype (@Path (Reflect (Kronecker A) tgt) _ a b)
  | .src, .src => Unique.fintype
  | .src, .tgt => Fintype.ofIsEmpty
  | .tgt, .src => Fintype.ofEquiv A reflectPathEquivArrow.symm
  | .tgt, .tgt => Unique.fintype

/-- The reflected quiver has as many paths from the target to the source as the generalized
Kronecker quiver has arrows: by `reflectPathEquivArrow`, each such path is a single reversed
arrow. -/
@[simp]
theorem card_path_reflect_tgt_src [Fintype A] :
    Fintype.card (@Path (Reflect (Kronecker A) tgt) _ tgt src) = Fintype.card A :=
  Fintype.card_congr reflectPathEquivArrow

end Kronecker

end Quiver

end TauCeti
