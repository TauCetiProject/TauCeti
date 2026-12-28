/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.String.Module
public import TauCeti.RepresentationTheory.Quiver.String.Overlap
import TauCeti.Algebra.Algebra.Subalgebra.LinearMap
import TauCeti.Algebra.Algebra.Subalgebra.Lattice

/-!
# Graph maps between finite string modules

For finite strings `w` and `w'`, the Hom module is free over the coefficient ring.
`StringModule.homEquiv` identifies a map with one coefficient per admissible overlap
component. In `StringModule.graphMapBasis`, the graph map of a component has matrix
entry one at each pair in that component and zero elsewhere. Thus
`StringModule.finrank_hom` counts these components over a nontrivial ring.

See W. Crawley-Boevey, *Maps between representations of zero-relation algebras*
(1989), and H. Krause, *Maps between tree and band modules* (1991), pp. 191–193.
The matrix argument works over commutative rings since the arrow equations only
equate entries or force them to vanish.
-/

public section

namespace TauCeti.PathAlgebra

open _root_.Quiver
open _root_.Quiver.Path (Position)

universe u v t

variable {Q : Type u} [Quiver.{v} Q] [Finite Q] {a b c d : Symmetrify Q}
variable {w : Path a b} {w' : Path c d} {i j : Q} {e : i ⟶ j}

namespace StringModule

variable {k : Type t} [CommRing k] {I : Ideal (pathAlgebra k Q)} [I.IsTwoSided]
variable {hm : IsMonomialIdeal I} {hle : I ≤ arrowIdeal k Q}
variable {hw : IsString I w} {hw' : IsString I w'}

local notation "A" => pathAlgebra k Q ⧸ I
local notation "X" => StringModule hm hle hw
local notation "Y" => StringModule hm hle hw'
local notation "B" => basis hm hle hw
local notation "B'" => basis hm hle hw'

private theorem matrix_mem (f : X →ₗ[A] Y) :
    (fun p : Position w × Position w' => (B').coord p.2 (f (B p.1))) ∈
      Position.overlapMatrices k w w' := by
  rw [Position.mem_overlapMatrices_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    by_contra hne
    apply h
    have he (i : Q) (hx : x.vertex = i) (hy : y.vertex ≠ i) :
        (B').coord y (f (B x)) = 0 := by
      have hv := repr_vertexIdempotent_smul i y (f (B x))
      rw [← map_smul, vertexIdempotent_smul_basis, ite_eq_left hx, ite_eq_right hy] at hv
      exact hv
    exact he x.vertex rfl (Ne.symm hne)
  · intro i j e x z y t hx hy
    exact (coord_ofArrow_smul hy (f (B x))).symm.trans (by
      rw [← map_smul, ofArrow_smul_basis _ _ _ hx])
  · intro i j e x z t hx h
    by_contra hn
    apply h
    have he := coord_ofArrow_smul_eq_zero hn (f (B x))
    rw [← map_smul, ofArrow_smul_basis _ _ _ hx] at he
    exact he
  · intro i j e x y t hy h
    by_contra hn
    apply h
    have he := coord_ofArrow_smul hy (f (B x))
    rw [← map_smul, ofArrow_smul_basis_eq_zero _ _ _ hn, map_zero, map_zero] at he
    exact he.symm

private theorem map_vertex_basis (f : X →ₗ[k] Y)
    (hf : (fun p : Position w × Position w' => (B').coord p.2 (f (B p.1))) ∈
      Position.overlapMatrices k w w') (i : Q) (x : Position w) :
    f (Ideal.Quotient.mk I (vertexIdempotent k i) • B x) =
      Ideal.Quotient.mk I (vertexIdempotent k i) • f (B x) := by
  apply (B').ext_elem_iff.mpr
  intro y
  rw [vertexIdempotent_smul_basis, repr_vertexIdempotent_smul, apply_ite f, map_zero,
    ← Module.Basis.coord_apply, apply_ite ((B').coord y), map_zero, ← Module.Basis.coord_apply]
  by_cases h : (B').coord y (f (B x)) = 0
  · simp [h]
  · rw [(Position.mem_overlapMatrices_iff.mp hf).1 (x := x) (y := y) h]

private theorem map_arrow_basis (f : X →ₗ[k] Y)
    (hf : (fun p : Position w × Position w' => (B').coord p.2 (f (B p.1))) ∈
      Position.overlapMatrices k w w') (e : i ⟶ j) (x : Position w) :
    f (Ideal.Quotient.mk I (ofArrow e) • B x) =
      Ideal.Quotient.mk I (ofArrow e) • f (B x) := by
  obtain ⟨_, hp, hi, ho⟩ := Position.mem_overlapMatrices_iff.mp hf
  apply (B').ext_elem_iff.mpr
  intro t
  rw [← Module.Basis.coord_apply, ← Module.Basis.coord_apply]
  by_cases hx : ∃ z, Position.Step e x z
  · obtain ⟨z, hz⟩ := hx
    rw [ofArrow_smul_basis _ _ _ hz]
    by_cases ht : ∃ y, Position.Step e y t
    · obtain ⟨y, hy⟩ := ht
      rw [coord_ofArrow_smul hy]
      exact (hp hz hy).symm
    · rw [coord_ofArrow_smul_eq_zero ht]
      exact Classical.byContradiction fun h => ht (hi hz h)
  · rw [ofArrow_smul_basis_eq_zero _ _ _ hx, map_zero, map_zero]
    by_cases ht : ∃ y, Position.Step e y t
    · obtain ⟨y, hy⟩ := ht
      rw [coord_ofArrow_smul hy]
      exact (Classical.byContradiction fun h => hx (ho hy h)).symm
    · rw [coord_ofArrow_smul_eq_zero ht]

private theorem map_smul_of_mem (f : X →ₗ[k] Y)
    (hf : (fun p : Position w × Position w' => (B').coord p.2 (f (B p.1))) ∈
      Position.overlapMatrices k w w') (r : A) (m : X) : f (r • m) = r • f m := by
  have hgen := (Algebra.adjoin_image_eq_range (Ideal.Quotient.mkₐ k I)
    adjoin_vertexIdempotents_union_arrows).trans
      ((AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective k I))
  refine f.toAddMonoidHom.map_smul_of_adjoin_eq_top hgen ?_ ?_ r m
  · intro s x
    simp only [LinearMap.toAddMonoidHom_coe, algebraMap_smul, map_smul]
  · intro s hs x
    suffices f.comp (Algebra.lsmul k k X s) = (Algebra.lsmul k k Y s).comp f from
      DFunLike.congr_fun this x
    apply (B).ext
    intro u
    rcases hs with ⟨_, (⟨i, rfl⟩ | ⟨⟨i, j, e⟩, rfl⟩), rfl⟩
    · exact map_vertex_basis f hf i u
    · exact map_arrow_basis f hf e u

variable (hm hle hw hw')

/-- Take the coefficient of each target position in the image of each source position. -/
noncomputable def homMatrix :
    (X →ₗ[A] Y) →ₗ[k] Position.overlapMatrices k w w' where
  toFun f := ⟨fun p => (B').coord p.2 (f (B p.1)), matrix_mem f⟩
  map_add' f g := by
    apply Subtype.ext
    funext p
    exact map_add ((B').coord p.2) _ _
  map_smul' r f := by
    apply Subtype.ext
    funext p
    exact map_smul ((B').coord p.2) r _

@[simp]
theorem homMatrix_apply (f : X →ₗ[A] Y) (p : Position w × Position w') :
    (homMatrix hm hle hw hw' f).val p = (B').coord p.2 (f (B p.1)) := (rfl)

/-- Every overlap matrix is the matrix of a unique string module homomorphism. -/
theorem homMatrix_bijective : Function.Bijective (homMatrix hm hle hw hw') := by
  constructor
  · intro f g h
    suffices f.restrictScalars k = g.restrictScalars k from
      LinearMap.ext fun m => DFunLike.congr_fun this m
    apply (B).ext
    intro x
    apply (B').ext_elem_iff.mpr
    intro y
    have he := congrArg (fun M : Position.overlapMatrices k w w' => M.val (x, y)) h
    simp only [homMatrix_apply, Module.Basis.coord_apply] at he
    simpa only [LinearMap.restrictScalars_apply] using he
  · intro M
    let f := (B).constr k fun x => (B').equivFun.symm fun y => M.val (x, y)
    have he : (fun p : Position w × Position w' => (B').coord p.2 (f (B p.1))) = M.val := by
      funext p
      simp only [f, Module.Basis.constr_basis, Module.Basis.coord_equivFun_symm]
    have hf := map_smul_of_mem f (he.symm ▸ M.property)
    exact ⟨{ toFun := f, map_add' := f.map_add, map_smul' := hf }, Subtype.ext he⟩

/-- Homomorphisms are freely specified by one scalar per admissible component. -/
noncomputable def homEquiv :
    (X →ₗ[A] Y) ≃ₗ[k] (Position.AdmissibleComponent w w' → k) :=
  (LinearEquiv.ofBijective _ (homMatrix_bijective hm hle hw hw')).trans
    (Position.overlapEquiv k w w')

private theorem homEquiv_eq (f : X →ₗ[A] Y) :
    homEquiv hm hle hw hw' f =
      Position.overlapEquiv k w w' (homMatrix hm hle hw hw' f) := rfl

/-- Entries outside admissible overlap components vanish for every homomorphism. -/
theorem repr_apply_basis_eq_zero (f : X →ₗ[A] Y) (x : Position w) (y : Position w')
    (h : ¬ Position.IsAdmissible (Quot.mk Position.MatchingStep (x, y))) :
    (B').repr (f (B x)) y = 0 := by
  have he : (homMatrix hm hle hw hw' f).val (x, y) = 0 :=
    not_ne_iff.mp (mt (Position.isAdmissible_of_ne_zero _) h)
  rw [homMatrix_apply, Module.Basis.coord_apply] at he
  exact he

/-- The coefficient of a component can be extracted at any of its pairs. -/
theorem homEquiv_apply (f : X →ₗ[A] Y) (C : Position.AdmissibleComponent w w')
    (x : Position w) (y : Position w') (h : Quot.mk Position.MatchingStep (x, y) = C.val) :
    homEquiv hm hle hw hw' f C = (B').coord y (f (B x)) := by
  rw [homEquiv_eq, Position.overlapEquiv_apply k w w' _ _ _ h, homMatrix_apply]

/-- Reconstructing from coefficients puts the component's scalar at each of its pairs. -/
theorem homEquiv_symm_apply (c : Position.AdmissibleComponent w w' → k)
    (C : Position.AdmissibleComponent w w') (x : Position w) (y : Position w')
    (h : Quot.mk Position.MatchingStep (x, y) = C.val) :
    (B').repr ((homEquiv hm hle hw hw').symm c (B x)) y = c C := by
  rw [← Module.Basis.coord_apply, ← homEquiv_apply hm hle hw hw' _ C x y h,
    LinearEquiv.apply_symm_apply]

/-- The basis of graph maps between the two string modules. -/
noncomputable def graphMapBasis :
    Module.Basis (Position.AdmissibleComponent w w') k (X →ₗ[A] Y) :=
  Module.Basis.ofEquivFun (homEquiv hm hle hw hw')

/-- Graph map coordinates are precisely the overlap coefficients. -/
@[simp]
theorem graphMapBasis_repr_apply (f : X →ₗ[A] Y) (C : Position.AdmissibleComponent w w') :
    (graphMapBasis hm hle hw hw').repr f C = homEquiv hm hle hw hw' f C :=
  Module.Basis.ofEquivFun_repr_apply _ _ _

/-- A single unit coefficient reconstructs the corresponding graph map. -/
@[simp]
theorem homEquiv_symm_single [DecidableEq (Position.AdmissibleComponent w w')]
    (C : Position.AdmissibleComponent w w') :
    (homEquiv hm hle hw hw').symm (Pi.single C 1) = graphMapBasis hm hle hw hw' C := by
  rw [graphMapBasis, Module.Basis.coe_ofEquivFun]

/-- Each graph map has ones on its component and zeros elsewhere. -/
@[simp]
theorem repr_graphMapBasis (C : Position.AdmissibleComponent w w')
    (x : Position w) (y : Position w')
    [Decidable (Quot.mk Position.MatchingStep (x, y) = C.val)] :
    (B').repr (graphMapBasis hm hle hw hw' C (B x)) y =
      if Quot.mk Position.MatchingStep (x, y) = C.val then 1 else 0 := by
  classical
  have h := (homEquiv hm hle hw hw').apply_symm_apply (Pi.single C 1)
  rw [homEquiv_symm_single, homEquiv_eq] at h
  have he := (Position.overlapEquiv k w w').eq_symm_apply.mpr h
  have hmxy := homMatrix_apply hm hle hw hw' (graphMapBasis hm hle hw hw' C) (x, y)
  rw [Module.Basis.coord_apply, he, Position.overlapEquiv_symm_single] at hmxy
  exact hmxy.symm

/-- The Hom rank counts admissible components, including singleton overlaps. -/
theorem finrank_hom [Nontrivial k] :
    Module.finrank k (X →ₗ[A] Y) = Nat.card (Position.AdmissibleComponent w w') :=
  Module.finrank_eq_nat_card_basis (graphMapBasis hm hle hw hw')

end StringModule

end TauCeti.PathAlgebra
