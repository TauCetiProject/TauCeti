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
import TauCeti.RepresentationTheory.Quiver.String.Directed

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
open _root_.Quiver.Path (Position)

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

/-- The Butler–Ringel string module `M(w)` is the free `k`-module on the cuts of `w`,
with `pathAlgebra k Q ⧸ I` acting through `IsString.quotientAction`. -/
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

/-- The quotient acts by the representation induced from the path algebra. -/
private theorem smul_def (r : pathAlgebra k Q ⧸ I) (v : StringModule hm hle hw) :
    r • v = hw.quotientAction hm hle r v :=
  -- Unfolding StringModule exposes the action defined by Module.compHom.
  (rfl)

instance : IsScalarTower k (pathAlgebra k Q ⧸ I) (StringModule hm hle hw) := by
  apply IsScalarTower.of_algebraMap_smul
  intro r x
  rw [smul_def, AlgHom.commutes]
  -- StringModule inherits its scalar action from the underlying Finsupp space.
  exact Module.algebraMap_end_apply k k (Position w →₀ k) r x

/-- The basis indexed by positions, including both endpoints. -/
noncomputable def basis : Module.Basis (Position w) k (StringModule hm hle hw) :=
  Finsupp.basisSingleOne

/-- A homomorphism out of a string module is determined by its values on positions. -/
theorem ext_on_positions {M : Type*} [AddCommMonoid M] [Module (pathAlgebra k Q ⧸ I) M]
    {f g : StringModule hm hle hw →ₗ[pathAlgebra k Q ⧸ I] M}
    (h : ∀ x, f (basis hm hle hw x) = g (basis hm hle hw x)) : f = g := by
  let : Module k M := Module.compHom M (algebraMap k (pathAlgebra k Q ⧸ I))
  have : IsScalarTower k (pathAlgebra k Q ⧸ I) M := IsScalarTower.of_compHom k _ M
  apply LinearMap.restrictScalars_injective k
  exact (basis hm hle hw).ext h

instance : Module.Finite k (StringModule hm hle hw) :=
  Module.Finite.of_basis (basis hm hle hw)

instance : Module.Free k (StringModule hm hle hw) :=
  Module.Free.of_basis (basis hm hle hw)

end StringModule

omit [I.IsTwoSided] in
/-- The total dimension counts positions, even at repeated vertices. -/
@[simp]
theorem finrank_stringModule :
    Module.finrank k (StringModule hm hle hw) = w.length + 1 := by
  rcases subsingleton_or_nontrivial k with h | h
  · rw [Module.finrank_subsingleton, hw.length_eq_zero_of_subsingleton]
  exact (Module.finrank_eq_nat_card_basis (StringModule.basis hm hle hw)).trans (Position.card w)

namespace StringModule

/-- Coordinates identify the module action with the descended representation. -/
theorem repr_smul (r : pathAlgebra k Q ⧸ I) (v : StringModule hm hle hw) :
    (basis hm hle hw).repr (r • v) =
      hw.quotientAction hm hle r ((basis hm hle hw).repr v) := by
  rw [basis, Finsupp.basisSingleOne_repr]
  -- The coordinate map is the identity after unfolding the StringModule synonym.
  exact smul_def hm hle hw r v

open Classical in
/-- The vertex idempotent selects precisely the positions at that vertex. -/
@[simp]
theorem vertexIdempotent_smul_basis (i : Q) (x : Position w) :
    Ideal.Quotient.mk I (vertexIdempotent k i) • basis hm hle hw x =
      if x.vertex = i then basis hm hle hw x else 0 := by
  apply (basis hm hle hw).repr.injective
  rw [repr_smul, IsString.quotientAction_mk, Module.Basis.repr_self,
    Position.action_vertexIdempotent_single, apply_ite (basis hm hle hw).repr,
    Module.Basis.repr_self, map_zero]

variable {i j : Q} {e : i ⟶ j} {x y : Position w}

/-- A path following a walk acts on the basis by moving to its final position. -/
theorem ofPath_smul_basis {p : Path i j} (h : Position.Walk p x y) :
    Ideal.Quotient.mk I (ofPath ⟨i, j, p⟩) • basis hm hle hw x = basis hm hle hw y := by
  apply (basis hm hle hw).repr.injective
  simp only [repr_smul, IsString.quotientAction_mk, Module.Basis.repr_self,
    h.action_ofPath_single k hw.reduced.hasUniqueSteps]

/-- A path with no walk starting at a position kills its basis vector. -/
theorem ofPath_smul_basis_eq_zero {p : Path i j} (h : ¬ ∃ y, Position.Walk p x y) :
    Ideal.Quotient.mk I (ofPath ⟨i, j, p⟩) • basis hm hle hw x = 0 := by
  apply (basis hm hle hw).repr.injective
  rw [repr_smul, IsString.quotientAction_mk, Module.Basis.repr_self, map_zero]
  by_contra hn
  obtain ⟨y, hy⟩ := Position.exists_walk_of_action_ne_zero hn
  exact h ⟨y, hy⟩

/-- An arrow carries a basis vector across its incident letter. -/
theorem ofArrow_smul_basis (h : Position.Step e x y) :
    Ideal.Quotient.mk I (ofArrow e) • basis hm hle hw x = basis hm hle hw y := by
  apply (basis hm hle hw).repr.injective
  simp only [repr_smul, IsString.quotientAction_mk, Module.Basis.repr_self,
    Position.action_ofArrow_single_of_step k hw.reduced.hasUniqueSteps h]

/-- An arrow with no step from `x` kills the basis vector at `x`. -/
theorem ofArrow_smul_basis_eq_zero (h : ¬ ∃ y, Position.Step e x y) :
    Ideal.Quotient.mk I (ofArrow e) • basis hm hle hw x = 0 := by
  apply (basis hm hle hw).repr.injective
  simp only [repr_smul, IsString.quotientAction_mk, Module.Basis.repr_self,
    Position.action_ofArrow_single_eq_zero k h, map_zero]

section Coordinates

variable {hm hle hw}

local notation "A" => pathAlgebra k Q ⧸ I
local notation "X" => StringModule hm hle hw
local notation "B" => basis hm hle hw

private theorem coord_smul (r : A) (z : Position w) (g : X →ₗ[k] k)
    (h : ∀ x, (B).coord z (r • B x) = g (B x)) (m : X) :
    (B).coord z (r • m) = g m := by
  have he : ((B).coord z).comp (Algebra.lsmul k k X r) = g := (B).ext h
  exact DFunLike.congr_fun he m

/-- An incoming step determines the corresponding coordinate of the arrow action. -/
theorem coord_ofArrow_smul {x z : Position w} (h : Position.Step e x z) (m : X) :
    (B).coord z (Ideal.Quotient.mk I (ofArrow e) • m) = (B).coord x m := by
  classical
  refine coord_smul _ _ _ (fun u => ?_) m
  by_cases hu : ∃ v, Position.Step e u v
  · obtain ⟨v, hv⟩ := hu
    rw [ofArrow_smul_basis _ _ _ hv]
    have he : v = z ↔ u = x := by
      constructor
      · rintro rfl
        exact hw.reduced.step_eq_of_target_eq hv h
      · rintro rfl
        exact hw.reduced.hasUniqueSteps.eq hv h
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self_apply, he]
  · have hne : u ≠ x := fun he => hu ⟨z, he.symm ▸ h⟩
    rw [ofArrow_smul_basis_eq_zero _ _ _ hu]
    simp [Module.Basis.coord_apply, hne]

/-- At a position without an incoming step the corresponding row vanishes. -/
theorem coord_ofArrow_smul_eq_zero {z : Position w} (h : ¬ ∃ x, Position.Step e x z)
    (m : X) : (B).coord z (Ideal.Quotient.mk I (ofArrow e) • m) = 0 := by
  classical
  refine coord_smul _ _ 0 (fun u => ?_) m
  by_cases hu : ∃ v, Position.Step e u v
  · obtain ⟨v, hv⟩ := hu
    have hne : v ≠ z := fun he => h ⟨u, he ▸ hv⟩
    rw [ofArrow_smul_basis _ _ _ hv]
    simp [Module.Basis.coord_apply, hne]
  · rw [ofArrow_smul_basis_eq_zero _ _ _ hu, map_zero, LinearMap.zero_apply]

open Classical in
/-- The vertex projection keeps precisely the coordinates over that vertex. -/
@[simp]
theorem repr_vertexIdempotent_smul (i : Q) (z : Position w) (m : X) :
    (B).repr (Ideal.Quotient.mk I (vertexIdempotent k i) • m) z =
      if z.vertex = i then (B).repr m z else 0 := by
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply]
  suffices (B).coord z (Ideal.Quotient.mk I (vertexIdempotent k i) • m) =
      (if z.vertex = i then (B).coord z else 0) m by
    by_cases h : z.vertex = i
    · rw [ite_eq_left h] at this ⊢
      exact this
    · rw [ite_eq_right h] at this ⊢
      exact this
  refine coord_smul _ _ _ (fun u => ?_) m
  rw [vertexIdempotent_smul_basis]
  by_cases h : u = z
  · subst u
    split <;> simp
  · simp [apply_ite, ite_apply, Module.Basis.coord_apply, h]

end Coordinates

private theorem smul_eq_of_basis (r : pathAlgebra k Q ⧸ I)
    (f : Module.End k (StringModule hm hle hw))
    (v : StringModule hm hle hw) (h : ∀ x, r • basis hm hle hw x = f (basis hm hle hw x)) :
    r • v = f v := by
  have he : Algebra.lsmul k k (StringModule hm hle hw) r = f :=
    (basis hm hle hw).ext fun x => by rw [Algebra.lsmul_apply, h]
  rw [← Algebra.lsmul_apply k k, he]

/-- Every arrow annihilates the trivial string module. -/
theorem ofArrow_smul_nil_eq_zero (e : i ⟶ j) (v : StringModule hm hle (IsString.nil I a)) :
    Ideal.Quotient.mk I (ofArrow e) • v = 0 := by
  refine smul_eq_of_basis _ _ _ _ 0 v fun x => ?_
  exact ofArrow_smul_basis_eq_zero _ _ _ fun ⟨_, g⟩ => Nat.lt_irrefl 0 g.length_pos

/-- Normal form of `ofArrow_smul_nil_eq_zero` after simplifying `ofArrow`. -/
@[simp]
theorem ofPath_toPath_smul_nil_eq_zero (e : i ⟶ j) (v : StringModule hm hle (IsString.nil I a)) :
    Ideal.Quotient.mk I (ofPath ⟨i, j, e.toPath⟩) • v = 0 := by
  rw [← ofArrow_eq_ofPath, ofArrow_smul_nil_eq_zero]

open Classical in
/-- On the trivial string at a vertex, the corresponding idempotent acts as the
identity and every other vertex idempotent acts by zero. -/
@[simp]
theorem vertexIdempotent_smul_nil (i : Q) (v : StringModule hm hle (IsString.nil I a)) :
    Ideal.Quotient.mk I (vertexIdempotent k i) • v = if a = i then v else 0 := by
  rw [smul_eq_of_basis hm hle (IsString.nil I a) _ (if a = i then 1 else 0) v]
  · split <;> simp
  intro x
  have hx : x = (⟨a, .nil, .nil, rfl⟩ : Position (Path.nil : Path a a)) := by
    apply Position.ext_length
    exact Nat.eq_zero_of_add_eq_zero_right x.left_length_add_right_length
  subst x
  rw [vertexIdempotent_smul_basis]
  split <;> simp_all

private noncomputable def reverseBasisEquiv :
    StringModule hm hle hw ≃ₗ[k] StringModule hm hle hw.reverse :=
  (basis hm hle hw).equiv (basis hm hle hw.reverse) (Position.reverseEquiv w)

omit [I.IsTwoSided] in
private theorem repr_reverseBasisEquiv (v : StringModule hm hle hw) :
    (basis hm hle hw.reverse).repr (reverseBasisEquiv hm hle hw v) =
      Position.reverseLinearEquiv k w ((basis hm hle hw).repr v) := by
  have he : (reverseBasisEquiv hm hle hw).trans (basis hm hle hw.reverse).repr =
      (basis hm hle hw).repr.trans (Position.reverseLinearEquiv k w) := by
    apply (basis hm hle hw).ext'
    intro x
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, reverseBasisEquiv,
      Module.Basis.equiv_apply, Module.Basis.repr_self, Module.Basis.repr_self,
      Position.reverseLinearEquiv_single, Position.reverseEquiv_apply]
  exact DFunLike.congr_fun he v

/-- Reversing the word gives an isomorphic left module over the same quotient. -/
noncomputable def reverseEquiv :
    StringModule hm hle hw ≃ₗ[pathAlgebra k Q ⧸ I] StringModule hm hle hw.reverse where
  toFun := reverseBasisEquiv hm hle hw
  invFun := (reverseBasisEquiv hm hle hw).symm
  left_inv := (reverseBasisEquiv hm hle hw).left_inv
  right_inv := (reverseBasisEquiv hm hle hw).right_inv
  map_add' := (reverseBasisEquiv hm hle hw).map_add
  map_smul' r v := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [RingHom.id_apply]
    apply (basis hm hle hw.reverse).repr.injective
    rw [repr_reverseBasisEquiv, repr_smul, repr_smul, repr_reverseBasisEquiv,
      IsString.quotientAction_mk, IsString.quotientAction_mk]
    exact Position.reverseLinearEquiv_action s _

private theorem reverseEquiv_apply (v : StringModule hm hle hw) :
    reverseEquiv hm hle hw v = reverseBasisEquiv hm hle hw v := (rfl)

@[simp]
theorem reverseEquiv_basis (x : Position w) :
    reverseEquiv hm hle hw (basis hm hle hw x) = basis hm hle hw.reverse x.reverse := by
  rw [reverseEquiv_apply, reverseBasisEquiv, Module.Basis.equiv_apply, Position.reverseEquiv_apply]

end StringModule

/-- The string module of `w` over a string presentation, using monomiality of the
relation ideal and its containment in the arrow ideal. -/
abbrev IsStringPresentation.StringModule (h : IsStringPresentation I) (hw : IsString I w) :=
  PathAlgebra.StringModule h.isMonomialIdeal
    h.isSpecialBiserialPresentation.isAdmissibleIdeal.le_arrowIdeal hw

end Ring

/-- Over a field the trivial string at each vertex gives a simple module. -/
theorem StringModule.isSimpleModule_nil {k : Type t} [Field k]
    {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided] (hm : IsMonomialIdeal I)
    (hle : I ≤ arrowIdeal k Q) (i : Symmetrify Q) :
    IsSimpleModule (pathAlgebra k Q ⧸ I) (StringModule hm hle (IsString.nil I i)) := by
  apply (isSimpleModule_iff ..).mpr
  exact is_simple_module_of_finrank_eq_one (K := k) (by simp)

end TauCeti.PathAlgebra
