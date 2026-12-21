/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.PathAction
public import TauCeti.RepresentationTheory.Quiver.String.Reversal
public import TauCeti.RepresentationTheory.Quiver.SpecialBiserial.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite string modules

The string module is the free module on the cuts of the word with the induced
left action of the bound quiver algebra. Its basis records individual visits
to each vertex. Reversal permutes this basis and gives an isomorphism over the
quotient. The construction only requires monomial relations in the arrow ideal.

See Butler and Ringel, *Auslander–Reiten sequences with few middle terms
and applications to string algebras*, §3.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver

universe u v t

variable {Q : Type u} [Quiver.{v} Q] [Finite Q] {a b : Symmetrify Q} {w : Path a b}

section Ring

variable {k : Type t} [CommRing k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
variable (hm : IsMonomialIdeal I) (hle : I ≤ arrowIdeal k Q) (hw : IsString I w)

/-- The action of the bound quiver algebra on the free module of positions. -/
noncomputable def IsString.quotientAction :
    (pathAlgebra k Q ⧸ I) →ₐ[k] Module.End k (Position w →₀ k) :=
  Ideal.Quotient.liftₐ I (Position.action k w) (Position.action_eq_zero_of_mem hw hm hle)

@[simp]
theorem IsString.quotientAction_mk (r : pathAlgebra k Q) :
    hw.quotientAction hm hle (Ideal.Quotient.mk I r) = Position.action k w r := (rfl)

/-- The string module, indexed by the data determining its quotient action. -/
def StringModule (_hm : IsMonomialIdeal I) (_hle : I ≤ arrowIdeal k Q) (_hw : IsString I w) :=
  Position w →₀ k

namespace StringModule

noncomputable instance : AddCommGroup (StringModule hm hle hw) :=
  inferInstanceAs (AddCommGroup (Position w →₀ k))

noncomputable instance : Module k (StringModule hm hle hw) :=
  inferInstanceAs (Module k (Position w →₀ k))

noncomputable instance : Module (pathAlgebra k Q ⧸ I) (StringModule hm hle hw) := by
  letI := Module.compHom (Position w →₀ k) (hw.quotientAction hm hle).toRingHom
  exact inferInstanceAs (Module (pathAlgebra k Q ⧸ I) (Position w →₀ k))

instance : IsScalarTower k (pathAlgebra k Q ⧸ I) (StringModule hm hle hw) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r x
  -- The scalar action is defined by restriction along the quotient representation.
  change hw.quotientAction hm hle (algebraMap k _ r) x = _
  rw [AlgHom.commutes]
  rfl

/-- The basis indexed by positions, including both endpoints. -/
noncomputable def basis : Module.Basis (Position w) k (StringModule hm hle hw) :=
  Finsupp.basisSingleOne

instance : Module.Finite k (StringModule hm hle hw) :=
  Module.Finite.of_basis (basis hm hle hw)

instance : Module.Free k (StringModule hm hle hw) :=
  Module.Free.of_basis (basis hm hle hw)

omit [I.IsTwoSided] in
/-- The total dimension counts positions, even at repeated vertices. -/
@[simp]
theorem finrank [Nontrivial k] :
    Module.finrank k (StringModule hm hle hw) = w.length + 1 :=
  (Module.finrank_eq_nat_card_basis (basis hm hle hw)).trans (Position.card w)

/-- Coordinates identify the module action with the descended representation. -/
theorem repr_smul (r : pathAlgebra k Q ⧸ I) (v : StringModule hm hle hw) :
    (basis hm hle hw).repr (r • v) =
      hw.quotientAction hm hle r ((basis hm hle hw).repr v) := by
  rw [basis, Finsupp.basisSingleOne_repr]
  rfl

open Classical in
/-- The vertex idempotent selects precisely the positions at that vertex. -/
theorem vertex_smul_basis (i : Q) (x : Position w) :
    Ideal.Quotient.mk I (vertexIdempotent k i) • basis hm hle hw x =
      if x.vertex = i then basis hm hle hw x else 0 := by
  apply (basis hm hle hw).repr.injective
  rw [repr_smul, IsString.quotientAction_mk, Module.Basis.repr_self, Position.action_vertex,
    apply_ite (basis hm hle hw).repr, Module.Basis.repr_self, map_zero]

variable {i j : Q} {e : i ⟶ j} {x y : Position w}

/-- A path following a walk acts on the basis by moving to its final position. -/
theorem path_smul_basis {p : Path i j} (h : Position.Walk p x y) :
    Ideal.Quotient.mk I (ofPath ⟨i, j, p⟩) • basis hm hle hw x = basis hm hle hw y := by
  apply (basis hm hle hw).repr.injective
  simp only [repr_smul, IsString.quotientAction_mk, Module.Basis.repr_self,
    h.action_eq k hw.hasUniqueSteps]

/-- An arrow carries a basis vector across its incident letter. -/
theorem arrow_smul_basis (h : Position.Step e x y) :
    Ideal.Quotient.mk I (ofArrow e) • basis hm hle hw x = basis hm hle hw y := by
  apply (basis hm hle hw).repr.injective
  simp only [repr_smul, IsString.quotientAction_mk, Module.Basis.repr_self,
    Position.action_arrow k hw.hasUniqueSteps h]

/-- At every other position this arrow acts by zero. -/
theorem arrow_smul_basis_eq_zero (h : ¬ ∃ y, Position.Step e x y) :
    Ideal.Quotient.mk I (ofArrow e) • basis hm hle hw x = 0 := by
  apply (basis hm hle hw).repr.injective
  simp only [repr_smul, IsString.quotientAction_mk, Module.Basis.repr_self,
    Position.action_arrow_zero k h, map_zero]

/-- Every arrow annihilates the trivial string module. -/
theorem arrow_smul_nil (e : i ⟶ j) (v : StringModule hm hle (IsString.nil I a)) :
    Ideal.Quotient.mk I (ofArrow e) • v = 0 := by
  apply (basis hm hle (IsString.nil I a)).repr.injective
  rw [repr_smul, IsString.quotientAction_mk, map_zero]
  have h : Position.action k (Path.nil : Path a a) (ofArrow e) = 0 := by
    refine Finsupp.basisSingleOne.ext fun x => ?_
    rw [Finsupp.coe_basisSingleOne, LinearMap.zero_apply]
    exact Position.action_arrow_zero k fun ⟨_, g⟩ => Nat.lt_irrefl 0 g.length_pos
  rw [h, LinearMap.zero_apply]

open Classical in
/-- On the trivial string at a vertex, the corresponding idempotent acts as the
identity and every other vertex idempotent acts by zero. -/
theorem vertex_smul_nil (i : Q) (v : StringModule hm hle (IsString.nil I a)) :
    Ideal.Quotient.mk I (vertexIdempotent k i) • v = if a = i then v else 0 := by
  apply (basis hm hle (IsString.nil I a)).repr.injective
  rw [repr_smul, IsString.quotientAction_mk, apply_ite (basis hm hle (IsString.nil I a)).repr,
    map_zero]
  have h : Position.action k (Path.nil : Path a a) (vertexIdempotent k i) =
      if a = i then 1 else 0 := by
    refine Finsupp.basisSingleOne.ext fun x => ?_
    have hx : x = (⟨a, .nil, .nil, rfl⟩ : Position (Path.nil : Path a a)) := by
      apply Position.ext_length
      exact Nat.eq_zero_of_add_eq_zero_right x.length_add
    subst x
    rw [Finsupp.coe_basisSingleOne, Position.action_vertex]
    split <;> simp_all
  rw [h]
  split <;> simp

/-- Reversing the word gives an isomorphic left module over the same quotient. -/
noncomputable def reverseEquiv :
    StringModule hm hle hw ≃ₗ[pathAlgebra k Q ⧸ I] StringModule hm hle hw.reverse where
  toFun := Position.reversal k w
  invFun := (Position.reversal k w).symm
  left_inv := (Position.reversal k w).left_inv
  right_inv := (Position.reversal k w).right_inv
  map_add' := (Position.reversal k w).map_add
  map_smul' r v := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact Position.reversal_action hw.hasUniqueSteps s v

@[simp]
theorem reverseEquiv_basis (x : Position w) :
    reverseEquiv hm hle hw (basis hm hle hw x) = basis hm hle hw.reverse x.rev := by
  -- The underlying map of the quotient-linear equivalence permutes the free basis.
  change Position.reversal k w (Finsupp.basisSingleOne x) = Finsupp.basisSingleOne x.rev
  rw [Finsupp.coe_basisSingleOne, Finsupp.coe_basisSingleOne, Position.reversal_single]

end StringModule

/-- Specialize to any string presentation. -/
abbrev IsStringPresentation.stringModule (h : IsStringPresentation I) (hw : IsString I w) :=
  StringModule h.isMonomialIdeal h.isSpecialBiserialPresentation.isAdmissibleIdeal.le_arrowIdeal hw

end Ring

/-- Over a field the trivial string at each vertex gives a simple module. -/
theorem StringModule.isSimpleModule_nil {k : Type t} [Field k]
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (hm : IsMonomialIdeal I)
    (hle : I ≤ arrowIdeal k Q) (i : Symmetrify Q) :
    IsSimpleModule (pathAlgebra k Q ⧸ I) (StringModule hm hle (IsString.nil I i)) := by
  apply (isSimpleModule_iff ..).mpr
  exact is_simple_module_of_finrank_eq_one (K := k) (by simp)

end TauCeti.PathAlgebra
