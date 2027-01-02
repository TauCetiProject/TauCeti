/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Band.Class
public import TauCeti.RepresentationTheory.Quiver.String.Steps
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.OfArrows
import TauCeti.RepresentationTheory.Quiver.String.Directed
import TauCeti.LinearAlgebra.Finsupp.FiberProjection
import TauCeti.Data.Nat.ModEq

/-!
# The path algebra action of a band with an invertible parameter

Identify the first and last cuts of a band word. Each remaining cut carries a
copy of the parameter space. An arrow acts along its occurrences, with a twist
on the last letter of the period.

See Crawley-Boevey, *Classification of modules for infinite-dimensional string
algebras*, §2. The cyclic block action follows the Brick Accessibility Lean
formalization of Haruhisa Enomoto, `Classification/BandBQ.lean` and
`Classification/BlockQuiver.lean`. The formal templates for the action, the
walk argument and the quotient module are Tau Ceti's `String/Action.lean`,
`String/PathAction.lean` and `String/Module.lean`, respectively.
-/

public section

namespace TauCeti.PathAlgebra.OrientedBand

open _root_.Quiver
open _root_.Quiver.Path (Position)

universe u v w t

section Cuts

variable {k : Type w} [Semiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
variable {I : Ideal (pathAlgebra k Q)} (b : OrientedBand I)

/-- The cuts of one period, with its last cut omitted. -/
abbrev Cut := Fin b.word.length

private theorem length_pos : 0 < b.word.length :=
  Nat.pos_of_ne_zero b.isBand.length_ne_zero

/-- The cut of the period corresponding to a cut of the based word. -/
def cut (x : Position b.word) : b.Cut :=
  ⟨x.left.length % b.word.length, Nat.mod_lt _ (length_pos b)⟩

/-- The vertex visited at a cut of the period. -/
noncomputable def cutVertex (i : b.Cut) : Q :=
  ((Position.indexEquiv b.word).symm i.castSucc).vertex

/-- The cut index is the prefix length reduced modulo one period. -/
theorem cut_val (x : Position b.word) :
    (b.cut x).val = x.left.length % b.word.length := (rfl)

/-- Identifying the endpoints preserves the vertex at a position. -/
@[simp]
theorem cutVertex_cut (x : Position b.word) : b.cutVertex (b.cut x) = x.vertex := by
  unfold cutVertex
  by_cases hx : x.left.length < b.word.length
  · congr 1
    apply Position.ext_length
    rw [Position.left_length_indexEquiv_symm, Fin.val_castSucc, cut_val, Nat.mod_eq_of_lt hx]
  · have hl : x.left.length = b.word.length :=
      le_antisymm (by have := x.left_length_add_right_length; omega) (Nat.le_of_not_gt hx)
    have xEnd : x = ⟨b.base, b.word, .nil, rfl⟩ := Position.ext_length hl
    have xStart : (Position.indexEquiv b.word).symm (b.cut x).castSucc =
        ⟨b.base, .nil, b.word, Path.nil_comp _⟩ := by
      apply Position.ext_length
      simp only [Position.left_length_indexEquiv_symm, Fin.val_castSucc, cut_val, hl,
        Path.length_nil, Nat.mod_self]
    rw [xStart, xEnd]

/-- Taking the cut of its representative in the half-open period returns the given cut. -/
@[simp]
theorem cut_representative (x : b.Cut) :
    b.cut ((Position.indexEquiv b.word).symm x.castSucc) = x := by
  apply Fin.ext
  rw [cut_val, Position.left_length_indexEquiv_symm, Fin.val_castSucc, Nat.mod_eq_of_lt x.isLt]

/-- The underlying space of the band module with parameter space `V`. -/
abbrev BandSpace {V : Type t} [Zero V] := b.Cut →₀ V

variable {i j : Q}

/-- An occurrence of an arrow joins two adjacent cuts of the based word. -/
abbrev Occurrence (e : i ⟶ j) :=
  {p : Position b.word × Position b.word // PathAlgebra.Position.Step e p.1 p.2}

variable {V : Type t} [AddCommMonoid V] [Module k V]

/-- The parameter is applied on the last letter, inverted when the arrow traverses it backward. -/
noncomputable def parameterAt (T : V ≃ₗ[k] V)
    (x y : Position b.word) : V →ₗ[k] V :=
  if y.left.length = b.word.length then T.toLinearMap
  else if x.left.length = b.word.length then T.symm.toLinearMap else LinearMap.id

/-- The terminal target takes precedence in the definition of the twist. -/
theorem parameterAt_def (T : V ≃ₗ[k] V) (x y : Position b.word) :
    b.parameterAt T x y =
      if y.left.length = b.word.length then T.toLinearMap
      else if x.left.length = b.word.length then T.symm.toLinearMap else LinearMap.id := (rfl)

/-- Entering the terminal position applies the parameter. -/
@[simp]
theorem parameterAt_of_target (T : V ≃ₗ[k] V) (x y : Position b.word)
    (hy : y.left.length = b.word.length) : b.parameterAt T x y = T.toLinearMap := by
  simp [parameterAt_def, hy]

/-- Leaving the terminal position for a different position applies the inverse. -/
@[simp]
theorem parameterAt_of_source (T : V ≃ₗ[k] V) (x y : Position b.word)
    (hx : x.left.length = b.word.length) (hy : y.left.length ≠ b.word.length) :
    b.parameterAt T x y = T.symm.toLinearMap := by
  simp [parameterAt_def, hx, hy]

/-- Away from the terminal position the coefficient map is the identity. -/
@[simp]
theorem parameterAt_of_interior (T : V ≃ₗ[k] V) (x y : Position b.word)
    (hx : x.left.length ≠ b.word.length) (hy : y.left.length ≠ b.word.length) :
    b.parameterAt T x y = LinearMap.id := by
  simp [parameterAt_def, hx, hy]

end Cuts

section Representation

variable {k : Type w} [CommSemiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
variable {I : Ideal (pathAlgebra k Q)} (b : OrientedBand I)
variable {V : Type t} [AddCommMonoid V] [Module k V] {i j : Q}

open Finsupp (fiberProjection fiberProjection_single completeOrthogonalIdempotents_fiberProjection)

private noncomputable def occurrenceMap (T : V ≃ₗ[k] V) (e : i ⟶ j)
    (p : Occurrence b e) : Module.End k (b.BandSpace (V := V)) :=
  (Finsupp.lsingle (b.cut p.val.2)).comp <|
    (b.parameterAt T p.val.1 p.val.2).comp (FunLike.evalLinearMap k (b.Cut →₀ V) (b.cut p.val.1))

open Classical in
private noncomputable def move (T : V ≃ₗ[k] V) (e : i ⟶ j) :
    Module.End k (b.BandSpace (V := V)) :=
  letI := Fintype.ofFinite (Occurrence b e)
  ∑ p : Occurrence b e, occurrenceMap b T e p

open Classical in
private theorem occurrenceMap_single (T : V ≃ₗ[k] V) (e : i ⟶ j) (p : Occurrence b e)
    (x : b.Cut) (z : V) :
    occurrenceMap b T e p (Finsupp.single x z) =
      if x = b.cut p.val.1 then Finsupp.single (b.cut p.val.2) (parameterAt b T p.val.1 p.val.2 z)
      else 0 := by
  simp only [occurrenceMap, LinearMap.comp_apply, FunLike.evalLinearMap_apply,
    Finsupp.single_apply, Finsupp.lsingle_apply]
  by_cases h : x = b.cut p.val.1
  · simp [h]
  · simp [h, Ne.symm h]

private theorem project_occurrenceMap (T : V ≃ₗ[k] V) (e : i ⟶ j) (p : Occurrence b e) :
    fiberProjection k b.cutVertex j * occurrenceMap b T e p = occurrenceMap b T e p := by
  classical
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, occurrenceMap_single]
  split
  · rw [fiberProjection_single, ite_eq_left ((cutVertex_cut b _).trans p.property.target)]
  · exact map_zero _

private theorem occurrenceMap_project (T : V ≃ₗ[k] V) (e : i ⟶ j) (p : Occurrence b e) :
    occurrenceMap b T e p * fiberProjection k b.cutVertex i = occurrenceMap b T e p := by
  classical
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, fiberProjection_single]
  split
  · rfl
  · rename_i h
    rw [map_zero, occurrenceMap_single, ite_eq_right]
    rintro rfl
    exact h ((cutVertex_cut b _).trans p.property.source)

private theorem project_move (T : V ≃ₗ[k] V) (e : i ⟶ j) :
    fiberProjection k b.cutVertex j * move b T e = move b T e := by
  simp only [move, Finset.mul_sum, project_occurrenceMap]

private theorem move_project (T : V ≃ₗ[k] V) (e : i ⟶ j) :
    move b T e * fiberProjection k b.cutVertex i = move b T e := by
  simp only [move, Finset.sum_mul, occurrenceMap_project]

/-- The path algebra action on the direct sum of the parameter spaces around the period. -/
noncomputable def bandAction (T : V ≃ₗ[k] V) :
    pathAlgebra k Q →ₐ[k] Module.End k (b.BandSpace (V := V)) :=
  letI := Fintype.ofFinite Q
  liftAlgHomOfArrows k (fiberProjection k b.cutVertex)
    (completeOrthogonalIdempotents_fiberProjection k b.cutVertex) (move b T)
    (project_move b T) (move_project b T)

private def repeatCut {n : ℕ} (x : Position (b.word.loopPow n)) : b.Cut :=
  ⟨x.left.length % b.word.length, Nat.mod_lt _ (length_pos b)⟩

private theorem padded_comp {a : Symmetrify Q} {l : Path b.base a} {r : Path a b.base}
    (h : l.comp r = b.word) (m n : ℕ) :
    ((b.word.loopPow m).comp l).comp (r.comp (b.word.loopPow n)) =
      b.word.loopPow (m + 1 + n) := by
  rw [Path.comp_assoc, ← Path.comp_assoc l, h, ← Path.comp_assoc,
    ← Path.loopPow_succ, ← Path.loopPow_add]

private def extendPosition (m n : ℕ) (x : Position b.word) :
    Position (b.word.loopPow (m + 1 + n)) where
  vertex := x.vertex
  left := (b.word.loopPow m).comp x.left
  right := x.right.comp (b.word.loopPow n)
  eq_comp := padded_comp b x.eq_comp m n

private theorem extendPosition_left_length (m n : ℕ) (x : Position b.word) :
    (extendPosition b m n x).left.length = m * b.word.length + x.left.length := by
  simp [extendPosition]

private theorem repeatCut_extendPosition (m n : ℕ) (x : Position b.word) :
    repeatCut b (extendPosition b m n x) = cut b x := by
  apply Fin.ext
  simp only [repeatCut, cut_val, extendPosition_left_length, Nat.mul_add_mod_self_right]

private theorem extendPosition_segment {a c : Symmetrify Q} {q : Path a c}
    {x y : Position b.word} (h : Position.Segment q x y) (m n : ℕ) :
    Position.Segment q (extendPosition b m n x) (extendPosition b m n y) := by
  obtain ⟨l, r, he, rfl, rfl⟩ := Position.segment_iff.mp h
  apply Position.segment_iff.mpr
  refine ⟨(b.word.loopPow m).comp l, r.comp (b.word.loopPow n), ?_, ?_, ?_⟩
  · rw [Path.comp_assoc (b.word.loopPow m) l q]
    exact padded_comp b he m n
  · apply Position.ext_length
    rfl
  · apply Position.ext_length
    simp [extendPosition, Path.length_comp]

private theorem extendPosition_step {e : i ⟶ j} (p : Occurrence b e) (m n : ℕ) :
    PathAlgebra.Position.Step e (extendPosition b m n p.val.1) (extendPosition b m n p.val.2) :=
  PathAlgebra.Position.step_iff.mpr <| (PathAlgebra.Position.step_iff.mp p.property).elim
    (fun h => Or.inl (extendPosition_segment b h m n))
    (fun h => Or.inr (extendPosition_segment b h m n))

private theorem exists_extendPosition_at {n : ℕ} (z : Position (b.word.loopPow n))
    (x : Position b.word) (h₀ : 0 < z.left.length) (h₁ : z.left.length < (b.word.loopPow n).length)
    (hc : repeatCut b z = b.cut x) :
    ∃ m r, ∃ h : n = m + 1 + r, h ▸ z = extendPosition b m r x := by
  have hmod : x.left.length ≡ z.left.length [MOD b.word.length] :=
    (congrArg Fin.val hc).symm
  have hx := x.left_length_add_right_length
  have h₁' : z.left.length < n * b.word.length := by
    simpa [Path.length_loopPow, Nat.mul_comm] using h₁
  obtain ⟨m, hm, hz⟩ := hmod.exists_eq_mul_add_of_lt_mul (by omega) h₁'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ n by omega)
  exact ⟨m, r, rfl, Position.ext_length (hz.trans (extendPosition_left_length b m r x).symm)⟩

private theorem exists_lift_step {n : ℕ} (z : Position (b.word.loopPow n))
    {e : i ⟶ j} (p : Occurrence b e)
    (h₀ : 0 < z.left.length) (h₁ : z.left.length < (b.word.loopPow n).length)
    (hc : repeatCut b z = b.cut p.val.1) :
    ∃ y, PathAlgebra.Position.Step e z y ∧ repeatCut b y = b.cut p.val.2 := by
  obtain ⟨m, r, rfl, rfl⟩ := exists_extendPosition_at b z p.val.1 h₀ h₁ hc
  exact ⟨_, extendPosition_step b p m r, repeatCut_extendPosition b m r _⟩

private inductive CyclicWalk : ∀ {i j : Q}, Path i j → b.Cut → b.Cut → Prop
  | nil {i : Q} {x : b.Cut} (h : b.cutVertex x = i) : CyclicWalk (.nil : Path i i) x x
  | cons {i j m : Q} {q : Path i j} {e : j ⟶ m} {x y : b.Cut}
      (p : Occurrence b e) (h : b.cut p.val.1 = y) (hq : CyclicWalk q x y) :
      CyclicWalk (q.cons e) x (b.cut p.val.2)

private theorem repeatCut_vertex {n : ℕ} (z : Position (b.word.loopPow n))
    (h₀ : 0 < z.left.length) (h₁ : z.left.length < (b.word.loopPow n).length) :
    b.cutVertex (repeatCut b z) = z.vertex := by
  let x := (Position.indexEquiv b.word).symm (repeatCut b z).castSucc
  obtain ⟨m, r, he, hx⟩ := exists_extendPosition_at b z x h₀ h₁ (cut_representative b _).symm
  have hv : (he ▸ z : Position (b.word.loopPow (m + 1 + r))).vertex = z.vertex := by cases he; rfl
  exact (congrArg Position.vertex hx).symm.trans hv

private theorem CyclicWalk.lift {q : Path i j} {x y : b.Cut} (h : CyclicWalk b q x y)
    {n : ℕ} (z : Position (b.word.loopPow n)) (hz : repeatCut b z = x)
    (h₀ : q.length < z.left.length) (h₁ : z.left.length + q.length < (b.word.loopPow n).length) :
    ∃ u, PathAlgebra.Position.Walk q z u ∧ repeatCut b u = y ∧
      z.left.length ≤ u.left.length + q.length ∧ u.left.length ≤ z.left.length + q.length := by
  induction h with
  | nil h =>
    exact ⟨z, .nil ((repeatCut_vertex b z h₀ h₁).symm.trans (hz ▸ h)), hz, by simp, by simp⟩
  | cons p h _ ih =>
    simp only [Path.length_cons] at h₀ h₁ ⊢
    obtain ⟨u, hu, hy, hl, hr⟩ := ih hz (by omega) (by omega)
    obtain ⟨v, hv, he⟩ := exists_lift_step b u p (by omega) (by omega) (hy.trans h.symm)
    have := hv.left_length_bounds
    exact ⟨v, .cons hu hv, he, by omega, by omega⟩

private theorem CyclicWalk.notMem {q : Path i j} {x y : b.Cut} (h : CyclicWalk b q x y)
    (hn : q.length ≠ 0) : (ofPath ⟨i, j, q⟩ : pathAlgebra k Q) ∉ I := by
  let s := (Position.indexEquiv b.word).symm x.castSucc
  let m := q.length + 1
  let z := extendPosition b m m s
  have hl : q.length + 1 ≤ m * b.word.length := Nat.le_mul_of_pos_right m (length_pos b)
  have hs : s.left.length = x.val := Position.left_length_indexEquiv_symm x.castSucc
  have hz : q.length < z.left.length := by
    rw [extendPosition_left_length]
    omega
  have hr : z.left.length + q.length < (b.word.loopPow (m + 1 + m)).length := by
    rw [extendPosition_left_length, Path.length_loopPow, hs]
    rw [show (m + 1 + m) * b.word.length = m * b.word.length + b.word.length + m * b.word.length by
      simp only [Nat.add_mul, Nat.one_mul]]
    have _hx := x.isLt
    omega
  obtain ⟨_, hu, -⟩ :=
    h.lift b z ((repeatCut_extendPosition b m m s).trans (cut_representative b x)) hz hr
  exact hu.notMem (b.isBand.powers _) hn

open Classical in
/-- A vertex idempotent projects onto the cuts over that vertex. -/
@[simp]
theorem bandAction_vertexIdempotent_single (T : V ≃ₗ[k] V) (i : Q) (x : b.Cut) (z : V) :
    b.bandAction T (vertexIdempotent k i) (Finsupp.single x z) =
      if b.cutVertex x = i then Finsupp.single x z else 0 := by
  rw [bandAction, liftAlgHomOfArrows_vertexIdempotent, fiberProjection_single]

private theorem bandAction_ofArrow (T : V ≃ₗ[k] V) (e : i ⟶ j) :
    b.bandAction T (ofArrow e) = move b T e := by
  rw [bandAction, ofArrow_eq_ofPath, liftAlgHomOfArrows_ofPath_toPath]

open Classical in
/-- An arrow sends a vector in one cut to the weighted sum over its outgoing occurrences. -/
theorem bandAction_ofArrow_single (T : V ≃ₗ[k] V) (e : i ⟶ j) (x : b.Cut) (z : V) :
    letI := Fintype.ofFinite (b.Occurrence e)
    b.bandAction T (ofArrow e) (Finsupp.single x z) = ∑ p : b.Occurrence e,
      if x = b.cut p.val.1 then Finsupp.single (b.cut p.val.2) (b.parameterAt T p.val.1 p.val.2 z)
      else 0 := by
  rw [bandAction_ofArrow, move, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun p _ => occurrenceMap_single b T e p x z

open Classical in
private theorem apply_bandAction_eq_zero_of_walk (T : V ≃ₗ[k] V) (q : Path i j)
    (x : b.Cut) (z : V) (f : Module.End k (b.BandSpace (V := V)))
    (h : ∀ y, CyclicWalk b q x y → ∀ u, f (Finsupp.single y u) = 0) :
    f (b.bandAction T (ofPath ⟨i, j, q⟩) (Finsupp.single x z)) = 0 := by
  induction q generalizing f with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath, bandAction_vertexIdempotent_single]
    split
    · exact h x (.nil ‹_›) z
    · exact map_zero _
  | cons q e ih =>
    rw [← ofArrow_mul_ofPath, map_mul, mul_apply_eq_comp, bandAction_ofArrow]
    refine ih (f.comp (move b T e)) fun y hy u => ?_
    · rw [LinearMap.comp_apply, move, LinearMap.sum_apply, map_sum]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [occurrenceMap_single]
      split
      · rename_i he
        exact h _ (.cons p he.symm hy) _
      · exact map_zero _

private theorem bandAction_ofPath_eq_zero (T : V ≃ₗ[k] V) (q : Path i j) (hn : q.length ≠ 0)
    (hq : (ofPath ⟨i, j, q⟩ : pathAlgebra k Q) ∈ I) :
    b.bandAction T (ofPath ⟨i, j, q⟩) = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun z => ?_
  exact apply_bandAction_eq_zero_of_walk b T q x z LinearMap.id
    (fun _ hy _ => (hy.notMem b hn hq).elim)

variable [I.IsTwoSided]

private theorem bandAction_vertexIdempotent_eq_zero (T : V ≃ₗ[k] V) (i : Q)
    (h : (vertexIdempotent k i : pathAlgebra k Q) ∈ I) :
    b.bandAction T (vertexIdempotent k i) = 0 := by
  classical
  refine Finsupp.lhom_ext' fun x => LinearMap.ext fun z => ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    bandAction_vertexIdempotent_single]
  split
  · rename_i hx
    have hxI : (vertexIdempotent k (b.cutVertex x) : pathAlgebra k Q) ∈ I := hx.symm ▸ h
    exact (b.isBand.isString.vertexIdempotent_notMem_of_position b.isBand.length_ne_zero
      ((Position.indexEquiv b.word).symm x.castSucc) hxI).elim
  · rfl

/-- Every monomial relation acts by zero on the band representation. -/
theorem bandAction_eq_zero_of_mem (T : V ≃ₗ[k] V) (hm : IsMonomialIdeal I)
    (r : pathAlgebra k Q) (hr : r ∈ I) :
    b.bandAction T r = 0 := by
  refine hm.map_eq_zero_of_mem (b.bandAction T).toLinearMap ?_ hr
  rintro ⟨i, j, q⟩ h
  cases q with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath] at h ⊢
    exact bandAction_vertexIdempotent_eq_zero b T i h
  | cons => exact bandAction_ofPath_eq_zero b T _ (by simp) h

end Representation

variable {k : Type w} [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
variable {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (b : OrientedBand I)
variable {V : Type t} [AddCommGroup V] [Module k V]

/-- The action of the bound quiver algebra on the parameter spaces of the band. -/
noncomputable def bandQuotientAction (T : V ≃ₗ[k] V) (hm : IsMonomialIdeal I)
    : (pathAlgebra k Q ⧸ I) →ₐ[k] Module.End k (b.BandSpace (V := V)) :=
  Ideal.Quotient.liftₐ I (b.bandAction T) (b.bandAction_eq_zero_of_mem T hm)

@[simp]
theorem bandQuotientAction_mk (T : V ≃ₗ[k] V) (hm : IsMonomialIdeal I)
    (r : pathAlgebra k Q) :
    b.bandQuotientAction T hm (Ideal.Quotient.mk I r) = b.bandAction T r := by
  rw [bandQuotientAction, Ideal.Quotient.liftₐ_apply]
  exact Ideal.Quotient.lift_mk I (b.bandAction T).toRingHom (b.bandAction_eq_zero_of_mem T hm)

/-- The band module for an invertible operator on the parameter space. -/
def BandModule (_T : V ≃ₗ[k] V) (_hm : IsMonomialIdeal I) :=
  b.BandSpace (V := V)

variable (T : V ≃ₗ[k] V) (hm : IsMonomialIdeal I)

noncomputable instance : AddCommGroup (b.BandModule T hm) :=
  inferInstanceAs (AddCommGroup (b.BandSpace (V := V)))

noncomputable instance : Module k (b.BandModule T hm) :=
  inferInstanceAs (Module k (b.BandSpace (V := V)))

noncomputable instance : Module (pathAlgebra k Q ⧸ I) (b.BandModule T hm) := by
  letI := Module.compHom (b.BandSpace (V := V)) (b.bandQuotientAction T hm).toRingHom
  exact inferInstanceAs (Module (pathAlgebra k Q ⧸ I) (b.BandSpace (V := V)))

/-- Coordinates of a band module in the direct sum indexed by cuts of the period. -/
noncomputable def BandModule.repr : b.BandModule T hm ≃ₗ[k] b.BandSpace (V := V) :=
  LinearEquiv.refl k _

/-- In cut coordinates the quotient acts by the descended path algebra representation. -/
theorem BandModule.repr_smul (r : pathAlgebra k Q ⧸ I) (z : b.BandModule T hm) :
    BandModule.repr b T hm (r • z) =
      b.bandQuotientAction T hm r (BandModule.repr b T hm z) :=
  -- The coordinate map is the identity and the scalar action is defined by Module.compHom.
  (rfl)

instance : IsScalarTower k (pathAlgebra k Q ⧸ I) (b.BandModule T hm) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r z
  apply (BandModule.repr b T hm).injective
  rw [BandModule.repr_smul, AlgHom.commutes, Module.algebraMap_end_apply, map_smul]

instance [Module.Finite k V] : Module.Finite k (b.BandModule T hm) :=
  inferInstanceAs (Module.Finite k (b.BandSpace (V := V)))

omit [I.IsTwoSided] in
/-- The dimension is the length of the period times the dimension of the parameter. -/
@[simp]
theorem finrank_bandModule [Module.Free k V] :
    Module.finrank k (b.BandModule T hm) = b.word.length * Module.finrank k V := by
  let : Nontrivial k := not_subsingleton_iff_nontrivial.mp fun h =>
    b.isBand.length_ne_zero (b.isBand.isString.length_eq_zero_of_subsingleton)
  unfold BandModule BandSpace Cut
  let e : (Fin b.word.length →₀ V) ≃ₗ[k] (ULift.{t} (Fin b.word.length) →₀ V) :=
    Finsupp.domLCongr Equiv.ulift.symm
  exact e.finrank_eq.trans (by rw [Module.finrank_finsupp, Fintype.card_ulift, Fintype.card_fin])

open LaurentPolynomial in
attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra in
/-- The based band module attached to a Laurent module, with the Laurent variable acting
as the invertible operator at the gluing letter. -/
noncomputable def bandModuleOfLaurent (W : ModuleCat.{t} k[T;T⁻¹]) :
    ModuleCat.{t} (pathAlgebra k Q ⧸ I) :=
  ModuleCat.of _ (b.BandModule (DistribMulAction.toLinearEquiv k W (genericUnit k)) hm)

open LaurentPolynomial in
attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra in
/-- The Laurent constructor bundles the band module for the action of the Laurent variable. -/
theorem bandModuleOfLaurent_eq (W : ModuleCat.{t} k[T;T⁻¹]) :
    b.bandModuleOfLaurent hm W =
      ModuleCat.of _ (b.BandModule (DistribMulAction.toLinearEquiv k W (genericUnit k)) hm) :=
  (rfl)

end TauCeti.PathAlgebra.OrientedBand
