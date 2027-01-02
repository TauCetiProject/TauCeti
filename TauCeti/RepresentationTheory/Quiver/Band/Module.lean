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
import TauCeti.RepresentationTheory.Quiver.PathAlgebra.WeightedAction
import TauCeti.Algebra.Algebra.Subalgebra.LinearMap
import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# The path algebra action of a band with an invertible parameter

Identify the first and last cuts of a band word. Each remaining cut carries a
copy of the parameter space. An arrow acts along its occurrences, with a twist
on the last letter of the period. The source and target cut both determine the
occurrence of a fixed arrow. Thus one can compute the action on generators and
also read its output one coordinate at a time.

An intertwiner acts at each cut by the same linear map (`BandModule.map`).
Taking the parameter to be the action of the Laurent variable gives the functor
`bandFunctorOfLaurent`. The equivalence `bandModuleOfLaurentEquiv` identifies
its values with the explicit modules in cut coordinates.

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

universe u v w t t₁ t₂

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
@[simp]
theorem cut_val (x : Position b.word) :
    (b.cut x).val = x.left.length % b.word.length := (rfl)

/-- Identifying the endpoints preserves the vertex at a position. -/
@[simp]
theorem cutVertex_cut (x : Position b.word) : b.cutVertex (b.cut x) = x.vertex := by
  unfold cutVertex
  by_cases hx : x.left.length < b.word.length
  · congr 1
    apply Position.ext_length
    rw [Position.indexEquiv_symm_left_length, Fin.val_castSucc, cut_val, Nat.mod_eq_of_lt hx]
  · have hl : x.left.length = b.word.length :=
      le_antisymm (by have := x.left_length_add_right_length; omega) (Nat.le_of_not_gt hx)
    have xEnd : x = ⟨b.base, b.word, .nil, rfl⟩ := Position.ext_length hl
    have xStart : (Position.indexEquiv b.word).symm (b.cut x).castSucc =
        ⟨b.base, .nil, b.word, Path.nil_comp _⟩ := by
      apply Position.ext_length
      simp only [Position.indexEquiv_symm_left_length, Fin.val_castSucc, cut_val, hl,
        Path.length_nil, Nat.mod_self]
    rw [xStart, xEnd]

/-- Taking the cut of its representative in the half-open period returns the given cut. -/
@[simp]
theorem cut_indexEquiv_symm_castSucc (x : b.Cut) :
    b.cut ((Position.indexEquiv b.word).symm x.castSucc) = x := by
  apply Fin.ext
  rw [cut_val, Position.indexEquiv_symm_left_length, Fin.val_castSucc, Nat.mod_eq_of_lt x.isLt]

/-- The underlying space of the band module with parameter space `V`. -/
abbrev BandSpace (V : Type t) [Zero V] := b.Cut →₀ V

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

-- At the gluing point the two copies of a letter would have equal opposite
-- endpoints in the doubled word. Those endpoints lie on different sides of the join.
private theorem no_opposite_endpoints {x y u v : Position b.word}
    (hx : x.left.length = b.word.length) (hu : u.left.length = 0)
    (hv : v.left.length = u.left.length + 1 ∨ u.left.length = v.left.length + 1)
    (he : Position.extend 0 1 x = Position.extend 1 0 u →
      Position.extend 0 1 y = Position.extend 1 0 v) : False := by
  have h := he (Position.ext_length (by simp [hx, hu]))
  have hl := congrArg (fun z => z.left.length) h
  simp only [Position.extend_left_length, zero_mul, zero_add, one_mul] at hl
  have := y.left_length_add_right_length
  omega

private theorem eq_of_cut_eq {x y : Position b.word} (h : b.cut x = b.cut y)
    (hxy : x.left.length = b.word.length → y.left.length = 0 → False)
    (hyx : y.left.length = b.word.length → x.left.length = 0 → False) : x = y := by
  have he := congrArg Fin.val h
  rw [cut_val, cut_val] at he
  have hx := x.left_length_add_right_length
  have hy := y.left_length_add_right_length
  apply Position.ext_length
  by_cases h₁ : x.left.length = b.word.length
  · rw [h₁, Nat.mod_self] at he
    by_cases h₂ : y.left.length = b.word.length
    · exact h₁.trans h₂.symm
    rw [Nat.mod_eq_of_lt (by omega)] at he
    exact (hxy h₁ he.symm).elim
  rw [Nat.mod_eq_of_lt (by omega)] at he
  by_cases h₂ : y.left.length = b.word.length
  · rw [h₂, Nat.mod_self] at he
    exact (hyx h₂ he).elim
  rwa [Nat.mod_eq_of_lt (by omega)] at he

/-- Even at the glued cut, an arrow has at most one occurrence with a given source. -/
theorem cut_source_injective (e : i ⟶ j) :
    Function.Injective (fun p : b.Occurrence e => b.cut p.val.1) := by
  have h (p q : b.Occurrence e) (hp : p.val.1.left.length = b.word.length)
      (hq : q.val.1.left.length = 0) : False := by
    refine no_opposite_endpoints b (y := p.val.2) hp hq q.property.left_length_eq_or fun he => ?_
    have hs := p.property.extend 0 1
    rw [he] at hs
    exact (b.isBand.powers 2).hasUniqueSteps.eq hs (q.property.extend 1 0)
  intro p q hpq
  have hs := eq_of_cut_eq b hpq (h p q) (h q p)
  exact Subtype.ext (Prod.ext hs
    (b.isBand.isString.hasUniqueSteps.eq (hs ▸ p.property) q.property))

/-- Even at the glued cut, an arrow has at most one occurrence with a given target. -/
theorem cut_target_injective (e : i ⟶ j) :
    Function.Injective (fun p : b.Occurrence e => b.cut p.val.2) := by
  have h (p q : b.Occurrence e) (hp : p.val.2.left.length = b.word.length)
      (hq : q.val.2.left.length = 0) : False := by
    refine no_opposite_endpoints b (y := p.val.1) hp hq q.property.left_length_eq_or.symm
      fun he => ?_
    have hs := p.property.extend 0 1
    rw [he] at hs
    exact (b.isBand.powers 2).step_eq_of_target_eq hs (q.property.extend 1 0)
  intro p q hpq
  have ht := eq_of_cut_eq b hpq (h p q) (h q p)
  exact Subtype.ext (Prod.ext (b.isBand.isString.step_eq_of_target_eq (ht ▸ p.property)
    q.property) ht)

private def repeatCut {n : ℕ} (x : Position (b.word.loopPow n)) : b.Cut :=
  ⟨x.left.length % b.word.length, Nat.mod_lt _ (length_pos b)⟩

private theorem repeatCut_val {n : ℕ} (x : Position (b.word.loopPow n)) :
    (repeatCut b x).val = x.left.length % b.word.length := (rfl)

private theorem repeatCut_extendPosition (m n : ℕ) (x : Position b.word) :
    repeatCut b (Position.extend m n x) = cut b x := by
  apply Fin.ext
  simp only [repeatCut_val, cut_val, Position.extend_left_length, Nat.mul_add_mod_self_right]

private theorem modEq_of_repeatCut_eq {n : ℕ} {z : Position (b.word.loopPow n)}
    {x : Position b.word} (hc : repeatCut b z = b.cut x) :
    x.left.length ≡ z.left.length [MOD b.word.length] := by
  have h := congrArg Fin.val hc
  rw [repeatCut_val, cut_val] at h
  exact h.symm

private theorem exists_lift_step {n : ℕ} (z : Position (b.word.loopPow n))
    {e : i ⟶ j} (p : Occurrence b e)
    (h₀ : 0 < z.left.length) (h₁ : z.left.length < (b.word.loopPow n).length)
    (hc : repeatCut b z = b.cut p.val.1) :
    ∃ y, PathAlgebra.Position.Step e z y ∧ repeatCut b y = b.cut p.val.2 := by
  obtain ⟨m, r, rfl, rfl⟩ :=
    Position.exists_extend_of_modEq z p.val.1 h₀ h₁ (modEq_of_repeatCut_eq b hc)
  exact ⟨_, p.property.extend m r, repeatCut_extendPosition b m r _⟩

private theorem repeatCut_vertex {n : ℕ} (z : Position (b.word.loopPow n))
    (h₀ : 0 < z.left.length) (h₁ : z.left.length < (b.word.loopPow n).length) :
    b.cutVertex (repeatCut b z) = z.vertex := by
  let x := (Position.indexEquiv b.word).symm (repeatCut b z).castSucc
  have hc : repeatCut b z = b.cut x := (cut_indexEquiv_symm_castSucc b _).symm
  obtain ⟨m, r, he, hx⟩ :=
    Position.exists_extend_of_modEq z x h₀ h₁ (modEq_of_repeatCut_eq b hc)
  have hv : (he ▸ z : Position (b.word.loopPow (m + 1 + r))).vertex = z.vertex := by cases he; rfl
  rw [hc, cutVertex_cut]
  exact (Position.extend_vertex m r x).symm.trans ((congrArg Position.vertex hx).symm.trans hv)

end Cuts

section Representation

variable {k : Type w} [CommSemiring k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
variable {I : Ideal (pathAlgebra k Q)} (b : OrientedBand I)
variable {V : Type t} [AddCommMonoid V] [Module k V] {i j : Q}

private noncomputable def bandSteps (T : V ≃ₗ[k] V) :
    WeightedSteps k Q b.Cut V where
  vertex := b.cutVertex
  Occ := b.Occurrence
  src p := b.cut p.val.1
  tgt p := b.cut p.val.2
  vertex_src p := (b.cutVertex_cut _).trans p.property.source
  vertex_tgt p := (b.cutVertex_cut _).trans p.property.target
  weight p := b.parameterAt T p.val.1 p.val.2

/-- The path algebra action on the direct sum of the parameter spaces around the period. -/
noncomputable def bandAction (T : V ≃ₗ[k] V) :
    pathAlgebra k Q →ₐ[k] Module.End k (b.BandSpace V) :=
  (bandSteps b T).action

private theorem lift_walk {T : V ≃ₗ[k] V} {q : Path i j} {x y : b.Cut}
    (h : (bandSteps b T).Walk q x y)
    {n : ℕ} (z : Position (b.word.loopPow n)) (hz : repeatCut b z = x)
    (h₀ : q.length < z.left.length) (h₁ : z.left.length + q.length < (b.word.loopPow n).length) :
    ∃ u, PathAlgebra.Position.Walk q z u ∧ repeatCut b u = y ∧
      z.left.length ≤ u.left.length + q.length ∧ u.left.length ≤ z.left.length + q.length := by
  -- A weighted walk here uses the cut maps on occurrence pairs by definition.
  induction h with
  | nil h =>
    exact ⟨z, .nil ((repeatCut_vertex b z h₀ h₁).symm.trans (hz ▸ h)), hz, by simp, by simp⟩
  | cons p h _ ih =>
    simp only [Path.length_cons] at h₀ h₁ ⊢
    obtain ⟨u, hu, hy, hl, hr⟩ := ih hz (by omega) (by omega)
    obtain ⟨v, hv, he⟩ := exists_lift_step b u p (by omega) (by omega) (hy.trans h.symm)
    have := hv.left_length_eq_or
    exact ⟨v, .cons hu hv, he, by omega, by omega⟩

private theorem notMem_of_walk {T : V ≃ₗ[k] V} {q : Path i j} {x y : b.Cut}
    (h : (bandSteps b T).Walk q x y)
    (hn : q.length ≠ 0) : (ofPath ⟨i, j, q⟩ : pathAlgebra k Q) ∉ I := by
  let s := (Position.indexEquiv b.word).symm x.castSucc
  let m := q.length + 1
  let z := Position.extend m m s
  have hl : q.length + 1 ≤ m * b.word.length := Nat.le_mul_of_pos_right m (length_pos b)
  have hs : s.left.length = x.val := Position.indexEquiv_symm_left_length x.castSucc
  have hz : q.length < z.left.length := by
    rw [Position.extend_left_length]
    omega
  have hr : z.left.length + q.length < (b.word.loopPow (m + 1 + m)).length := by
    rw [Position.extend_left_length, Path.length_loopPow, hs]
    rw [show (m + 1 + m) * b.word.length = m * b.word.length + b.word.length + m * b.word.length by
      simp only [Nat.add_mul, Nat.one_mul]]
    have _hx := x.isLt
    omega
  have hc := (repeatCut_extendPosition b m m s).trans (cut_indexEquiv_symm_castSucc b x)
  obtain ⟨_, hu, -⟩ := lift_walk b h z hc hz hr
  exact hu.notMem (b.isBand.powers _) hn

open Classical in
/-- A vertex idempotent projects onto the cuts over that vertex. -/
@[simp]
theorem bandAction_vertexIdempotent_single (T : V ≃ₗ[k] V) (i : Q) (x : b.Cut) (z : V) :
    b.bandAction T (vertexIdempotent k i) (Finsupp.single x z) =
      if b.cutVertex x = i then Finsupp.single x z else 0 := by
  rw [bandAction, WeightedSteps.action_vertexIdempotent, Finsupp.fiberProjection_single]
  -- The vertex field of bandSteps is cutVertex.
  rfl

open Classical in
/-- An arrow sends a vector in one cut to the weighted sum over its outgoing occurrences. -/
theorem bandAction_ofArrow_single (T : V ≃ₗ[k] V) (e : i ⟶ j) (x : b.Cut) (z : V) :
    letI := Fintype.ofFinite (b.Occurrence e)
    b.bandAction T (ofArrow e) (Finsupp.single x z) = ∑ p : b.Occurrence e,
      if x = b.cut p.val.1 then Finsupp.single (b.cut p.val.2) (b.parameterAt T p.val.1 p.val.2 z)
      else 0 := by
  -- The source and target maps of the weighted action identify the two endpoint cuts.
  rw [bandAction, WeightedSteps.action_ofArrow_single]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- An arrow carries a vector at the source of an occurrence to its weighted target. -/
theorem bandAction_ofArrow_single_of_occurrence (T : V ≃ₗ[k] V) {e : i ⟶ j}
    (p : b.Occurrence e) (z : V) :
    b.bandAction T (ofArrow e) (Finsupp.single (b.cut p.val.1) z) =
      Finsupp.single (b.cut p.val.2) (b.parameterAt T p.val.1 p.val.2 z) :=
  (bandSteps b T).action_ofArrow_single_of_injective (b.cut_source_injective e) p z

/-- An arrow kills every summand with no outgoing occurrence. -/
theorem bandAction_ofArrow_single_eq_zero (T : V ≃ₗ[k] V) {e : i ⟶ j} {x : b.Cut}
    (z : V) (h : ¬ ∃ p : b.Occurrence e, b.cut p.val.1 = x) :
    b.bandAction T (ofArrow e) (Finsupp.single x z) = 0 :=
  (bandSteps b T).action_ofArrow_single_eq_zero z h

variable [I.IsTwoSided]

/-- Every monomial relation acts by zero on the band representation. -/
theorem bandAction_eq_zero_of_mem (T : V ≃ₗ[k] V) (hm : IsMonomialIdeal I)
    (r : pathAlgebra k Q) (hr : r ∈ I) :
    b.bandAction T r = 0 := by
  refine (bandSteps b T).action_eq_zero_of_mem hm ?_ hr
  intro i j q x y h
  cases q with
  | nil =>
    cases h with
    | nil hx =>
      have hs := b.isBand.isString.vertexIdempotent_notMem_of_position b.isBand.length_ne_zero
        ((Position.indexEquiv b.word).symm x.castSucc)
      have hv : b.cutVertex x = i := hx
      rw [← b.cutVertex_cut, cut_indexEquiv_symm_castSucc, hv, vertexIdempotent_eq_ofPath] at hs
      exact hs
  | cons => exact notMem_of_walk b h (by simp)

end Representation

variable {k : Type w} [CommRing k] {Q : Type u} [Quiver.{v} Q] [Finite Q]
variable {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (b : OrientedBand I)
variable {V : Type t} [AddCommGroup V] [Module k V]

/-- The action of the bound quiver algebra on the parameter spaces of the band. -/
noncomputable def bandQuotientAction (T : V ≃ₗ[k] V) (hm : IsMonomialIdeal I)
    : (pathAlgebra k Q ⧸ I) →ₐ[k] Module.End k (b.BandSpace V) :=
  Ideal.Quotient.liftₐ I (b.bandAction T) (b.bandAction_eq_zero_of_mem T hm)

@[simp]
theorem bandQuotientAction_mk (T : V ≃ₗ[k] V) (hm : IsMonomialIdeal I)
    (r : pathAlgebra k Q) :
    b.bandQuotientAction T hm (Ideal.Quotient.mk I r) = b.bandAction T r := by
  rw [bandQuotientAction, Ideal.Quotient.liftₐ_apply]
  exact Ideal.Quotient.lift_mk I (b.bandAction T).toRingHom (b.bandAction_eq_zero_of_mem T hm)

/-- The band module for an invertible operator on the parameter space. -/
def BandModule (_T : V ≃ₗ[k] V) (_hm : IsMonomialIdeal I) :=
  b.BandSpace V

variable (T : V ≃ₗ[k] V) (hm : IsMonomialIdeal I)

noncomputable instance : AddCommGroup (b.BandModule T hm) :=
  inferInstanceAs (AddCommGroup (b.BandSpace V))

noncomputable instance : Module k (b.BandModule T hm) :=
  inferInstanceAs (Module k (b.BandSpace V))

noncomputable instance : Module (pathAlgebra k Q ⧸ I) (b.BandModule T hm) := by
  letI := Module.compHom (b.BandSpace V) (b.bandQuotientAction T hm).toRingHom
  exact inferInstanceAs (Module (pathAlgebra k Q ⧸ I) (b.BandSpace V))

/-- Coordinates of a band module in the direct sum indexed by cuts of the period. -/
noncomputable def BandModule.repr : b.BandModule T hm ≃ₗ[k] b.BandSpace V :=
  LinearEquiv.refl k _

/-- In cut coordinates the quotient acts by the descended path algebra representation. -/
theorem BandModule.repr_smul (r : pathAlgebra k Q ⧸ I) (z : b.BandModule T hm) :
    BandModule.repr b T hm (r • z) =
      b.bandQuotientAction T hm r (BandModule.repr b T hm z) :=
  -- The coordinate map is the identity and the scalar action is defined by Module.compHom.
  (rfl)

open Classical in
/-- A vertex keeps exactly the coordinates on the cuts above it. -/
@[simp]
theorem BandModule.repr_mk_vertexIdempotent_smul_apply (i : Q)
    (m : b.BandModule T hm) (x : b.Cut) :
    BandModule.repr b T hm (Ideal.Quotient.mk I (vertexIdempotent k i) • m) x =
      if b.cutVertex x = i then BandModule.repr b T hm m x else 0 := by
  rw [BandModule.repr_smul, bandQuotientAction_mk, bandAction,
    WeightedSteps.action_vertexIdempotent, Finsupp.fiberProjection_apply]
  -- The vertex field of bandSteps is cutVertex.
  rfl

open Classical in
/-- The vertex idempotent fixes a generator over its vertex and kills the others. -/
@[simp]
theorem BandModule.mk_vertexIdempotent_smul_repr_symm_single (i : Q) (x : b.Cut) (z : V) :
    Ideal.Quotient.mk I (vertexIdempotent k i) •
        (BandModule.repr b T hm).symm (Finsupp.single x z) =
      if b.cutVertex x = i then (BandModule.repr b T hm).symm (Finsupp.single x z) else 0 := by
  apply (BandModule.repr b T hm).injective
  rw [BandModule.repr_smul, bandQuotientAction_mk, LinearEquiv.apply_symm_apply,
    bandAction_vertexIdempotent_single]
  split <;> simp

variable {i j : Q} {e : i ⟶ j}

/-- The coordinate at an incoming occurrence is its weighted source coordinate. -/
theorem BandModule.repr_mk_ofArrow_smul_apply (p : b.Occurrence e) (m : b.BandModule T hm) :
    BandModule.repr b T hm (Ideal.Quotient.mk I (ofArrow e) • m) (b.cut p.val.2) =
      b.parameterAt T p.val.1 p.val.2 (BandModule.repr b T hm m (b.cut p.val.1)) := by
  rw [BandModule.repr_smul, bandQuotientAction_mk]
  exact (bandSteps b T).action_ofArrow_apply_of_injective (b.cut_target_injective e) p _

/-- A cut without an incoming occurrence has zero coordinate after applying the arrow. -/
theorem BandModule.repr_mk_ofArrow_smul_apply_eq_zero {x : b.Cut} (m : b.BandModule T hm)
    (h : ¬ ∃ p : b.Occurrence e, b.cut p.val.2 = x) :
    BandModule.repr b T hm (Ideal.Quotient.mk I (ofArrow e) • m) x = 0 := by
  rw [BandModule.repr_smul, bandQuotientAction_mk]
  exact (bandSteps b T).action_ofArrow_apply_eq_zero _ h

/-- An arrow transports a generator at its source cut by the corresponding weight. -/
theorem BandModule.mk_ofArrow_smul_repr_symm_single_of_occurrence (p : b.Occurrence e) (z : V) :
    Ideal.Quotient.mk I (ofArrow e) •
        (BandModule.repr b T hm).symm (Finsupp.single (b.cut p.val.1) z) =
      (BandModule.repr b T hm).symm
        (Finsupp.single (b.cut p.val.2) (b.parameterAt T p.val.1 p.val.2 z)) := by
  apply (BandModule.repr b T hm).injective
  rw [BandModule.repr_smul, bandQuotientAction_mk, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, bandAction_ofArrow_single_of_occurrence]

/-- With no outgoing occurrence the arrow kills the generator. -/
theorem BandModule.mk_ofArrow_smul_repr_symm_single_eq_zero {x : b.Cut} (z : V)
    (h : ¬ ∃ p : b.Occurrence e, b.cut p.val.1 = x) :
    Ideal.Quotient.mk I (ofArrow e) • (BandModule.repr b T hm).symm (Finsupp.single x z) = 0 := by
  apply (BandModule.repr b T hm).injective
  rw [BandModule.repr_smul, bandQuotientAction_mk, LinearEquiv.apply_symm_apply,
    bandAction_ofArrow_single_eq_zero b T z h, map_zero]

instance : IsScalarTower k (pathAlgebra k Q ⧸ I) (b.BandModule T hm) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r z
  apply (BandModule.repr b T hm).injective
  rw [BandModule.repr_smul, AlgHom.commutes, Module.algebraMap_end_apply, map_smul]

instance [Module.Free k V] : Module.Free k (b.BandModule T hm) :=
  Module.Free.of_equiv (BandModule.repr b T hm).symm

instance [Module.Finite k V] : Module.Finite k (b.BandModule T hm) :=
  inferInstanceAs (Module.Finite k (b.BandSpace V))

omit [I.IsTwoSided] in
/-- The dimension is the length of the period times the dimension of the parameter. -/
@[simp]
theorem finrank_bandModule [Module.Free k V] :
    Module.finrank k (b.BandModule T hm) = b.word.length * Module.finrank k V := by
  let : Nontrivial k := not_subsingleton_iff_nontrivial.mp fun h =>
    b.isBand.length_ne_zero (b.isBand.isString.length_eq_zero_of_subsingleton)
  let e : b.BandSpace V ≃ₗ[k] (ULift.{t} (Fin b.word.length) →₀ V) :=
    Finsupp.domLCongr Equiv.ulift.symm
  exact ((BandModule.repr b T hm).trans e).finrank_eq.trans
    (by rw [Module.finrank_finsupp, Fintype.card_ulift, Fintype.card_fin])

namespace BandModule

variable {W : Type t₁} [AddCommGroup W] [Module k W] (U : W ≃ₗ[k] W)

omit [I.IsTwoSided] in
private theorem map_parameterAt (f : V →ₗ[k] W) (hf : ∀ z, f (T z) = U (f z))
    (x y : Position b.word) (z : V) :
    f (b.parameterAt T x y z) = b.parameterAt U x y (f z) := by
  rw [parameterAt_def, parameterAt_def]
  split
  · exact hf z
  · split
    · apply U.injective
      simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] using
        (hf (T.symm z)).symm
    · rfl

private noncomputable def mapCoeffs (f : V →ₗ[k] W) :
    b.BandModule T hm →ₗ[k] b.BandModule U hm :=
  (repr b U hm).symm.toLinearMap.comp <|
    (Finsupp.mapRange.linearMap f).comp (repr b T hm).toLinearMap

omit [I.IsTwoSided] in
private theorem repr_mapCoeffs (f : V →ₗ[k] W) (m : b.BandModule T hm) (x : b.Cut) :
    repr b U hm (mapCoeffs b T hm U f m) x = f (repr b T hm m x) := by
  simp only [mapCoeffs, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]

private theorem mapCoeffs_smul (f : V →ₗ[k] W) (hf : ∀ z, f (T z) = U (f z))
    (r : pathAlgebra k Q ⧸ I) (m : b.BandModule T hm) :
    mapCoeffs b T hm U f (r • m) = r • mapCoeffs b T hm U f m := by
  have hgen := (Algebra.adjoin_image_eq_range (Ideal.Quotient.mkₐ k I)
    adjoin_vertexIdempotents_union_arrows).trans
      ((AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective k I))
  refine (mapCoeffs b T hm U f).toAddMonoidHom.map_smul_of_adjoin_eq_top hgen ?_ ?_ r m
  · intro s x
    simp only [LinearMap.toAddMonoidHom_coe, algebraMap_smul, map_smul]
  · intro a ha z
    apply (repr b U hm).injective
    ext x
    simp only [LinearMap.toAddMonoidHom_coe, repr_mapCoeffs]
    rcases ha with ⟨_, (⟨i, rfl⟩ | ⟨⟨i, j, e⟩, rfl⟩), rfl⟩
    · simp only [Ideal.Quotient.mkₐ_eq_mk, repr_mk_vertexIdempotent_smul_apply,
        repr_mapCoeffs, apply_ite f, map_zero]
    · simp only [Ideal.Quotient.mkₐ_eq_mk]
      by_cases h : ∃ p : b.Occurrence e, b.cut p.val.2 = x
      · obtain ⟨p, rfl⟩ := h
        rw [repr_mk_ofArrow_smul_apply _ _ _ p, repr_mk_ofArrow_smul_apply _ _ _ p,
          repr_mapCoeffs, map_parameterAt b T U f hf]
      · rw [repr_mk_ofArrow_smul_apply_eq_zero _ _ _ _ h,
          repr_mk_ofArrow_smul_apply_eq_zero _ _ _ _ h, map_zero]

/-- Apply an intertwining map at every cut of the band. -/
noncomputable def map (f : V →ₗ[k] W) (hf : ∀ z, f (T z) = U (f z)) :
    b.BandModule T hm →ₗ[pathAlgebra k Q ⧸ I] b.BandModule U hm where
  toFun := mapCoeffs b T hm U f
  map_add' := (mapCoeffs b T hm U f).map_add
  map_smul' := mapCoeffs_smul b T hm U f hf

/-- An induced map acts on each coordinate by the parameter map. -/
@[simp]
theorem repr_map_apply (f : V →ₗ[k] W) (hf : ∀ z, f (T z) = U (f z))
    (m : b.BandModule T hm) (x : b.Cut) :
    repr b U hm (map b T hm U f hf m) x = f (repr b T hm m x) :=
  repr_mapCoeffs b T hm U f m x

/-- The identity intertwiner induces the identity. -/
@[simp]
theorem map_id : map b T hm T LinearMap.id (fun _ => rfl) = LinearMap.id := by
  refine LinearMap.ext fun m => (repr b T hm).injective ?_
  ext x
  rw [repr_map_apply, LinearMap.id_apply, LinearMap.id_apply]

/-- Successive intertwiners induce the composite map. -/
theorem map_comp {Z : Type t₂} [AddCommGroup Z] [Module k Z] (S : Z ≃ₗ[k] Z)
    (f : V →ₗ[k] W) (hf : ∀ z, f (T z) = U (f z))
    (g : W →ₗ[k] Z) (hg : ∀ z, g (U z) = S (g z)) :
    map b T hm S (g.comp f) (fun z => (congrArg g (hf z)).trans (hg (f z))) =
      (map b U hm S g hg).comp (map b T hm U f hf) := by
  refine LinearMap.ext fun m => (repr b S hm).injective ?_
  ext x
  rw [repr_map_apply, LinearMap.comp_apply, LinearMap.comp_apply, repr_map_apply, repr_map_apply]

end BandModule

section Laurent

open CategoryTheory LaurentPolynomial
attribute [local instance] ModuleCat.moduleOfAlgebra ModuleCat.isScalarTower_moduleOfAlgebra

/-- The Laurent variable acts as the invertible operator at the gluing letter. -/
noncomputable abbrev bandModuleOfLaurent (W : ModuleCat.{t} k[T;T⁻¹]) :
    ModuleCat.{t} (pathAlgebra k Q ⧸ I) :=
  ModuleCat.of _ (b.BandModule (DistribMulAction.toLinearEquiv k W (genericUnit k)) hm)

/-- The underlying module uses the action of the generic unit. -/
theorem bandModuleOfLaurent_def (W : ModuleCat.{t} k[T;T⁻¹]) :
    b.bandModuleOfLaurent hm W =
      ModuleCat.of _ (b.BandModule (DistribMulAction.toLinearEquiv k W (genericUnit k)) hm) :=
  (rfl)

private theorem intertwines_genericUnit {W Z : ModuleCat.{t} k[T;T⁻¹]} (f : W ⟶ Z) (z : W) :
    f.hom.restrictScalars k (DistribMulAction.toLinearEquiv k W (genericUnit k) z) =
      DistribMulAction.toLinearEquiv k Z (genericUnit k) (f.hom.restrictScalars k z) :=
  -- The linear equivalences act by scalar multiplication by the underlying Laurent polynomial.
  f.hom.map_smul (genericUnit k : k[T;T⁻¹]) z

/-- The functor of a based band sends a Laurent module map to its action at each cut. -/
noncomputable def bandFunctorOfLaurent :
    ModuleCat.{t} k[T;T⁻¹] ⥤ ModuleCat.{t} (pathAlgebra k Q ⧸ I) where
  obj := b.bandModuleOfLaurent hm
  map {W Z} f := ModuleCat.ofHom <|
    BandModule.map b (DistribMulAction.toLinearEquiv k W (genericUnit k)) hm
      (DistribMulAction.toLinearEquiv k Z (genericUnit k)) (f.hom.restrictScalars k)
      (intertwines_genericUnit f)
  map_id W := by
    apply ModuleCat.hom_ext
    exact BandModule.map_id b (DistribMulAction.toLinearEquiv k W (genericUnit k)) hm
  map_comp {W Z Y} f g := by
    apply ModuleCat.hom_ext
    exact BandModule.map_comp b (DistribMulAction.toLinearEquiv k W (genericUnit k)) hm
      (DistribMulAction.toLinearEquiv k Z (genericUnit k))
      (DistribMulAction.toLinearEquiv k Y (genericUnit k))
      (f.hom.restrictScalars k) (intertwines_genericUnit f)
      (g.hom.restrictScalars k) (intertwines_genericUnit g)

/-- Identify a value of the functor with the explicit band module, without transporting
elements along an equality of bundled objects. -/
noncomputable def bandModuleOfLaurentEquiv (W : ModuleCat.{t} k[T;T⁻¹]) :
    (b.bandFunctorOfLaurent hm).obj W ≃ₗ[pathAlgebra k Q ⧸ I]
      b.BandModule (DistribMulAction.toLinearEquiv k W (genericUnit k)) hm :=
  LinearEquiv.refl _ _

/-- In cut coordinates the functor applies a Laurent module map pointwise. -/
@[simp]
theorem bandModuleOfLaurentEquiv_map_apply {W Z : ModuleCat.{t} k[T;T⁻¹]} (f : W ⟶ Z)
    (m : (b.bandFunctorOfLaurent hm).obj W) (x : b.Cut) :
    BandModule.repr b _ hm (b.bandModuleOfLaurentEquiv hm Z
      ((b.bandFunctorOfLaurent hm).map f m)) x =
      f (BandModule.repr b _ hm (b.bandModuleOfLaurentEquiv hm W m) x) :=
  BandModule.repr_map_apply b (DistribMulAction.toLinearEquiv k W (genericUnit k)) hm
    (DistribMulAction.toLinearEquiv k Z (genericUnit k)) (f.hom.restrictScalars k)
    (intertwines_genericUnit f) _ x

end Laurent

end TauCeti.PathAlgebra.OrientedBand
