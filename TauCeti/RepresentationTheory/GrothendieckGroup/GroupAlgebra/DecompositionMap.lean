/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Ring
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.StableLattice
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RepresentationTheory.FinGroupCharZero

/-!
# The decomposition map

Let `O` be a discrete valuation ring with fraction field `K` of characteristic zero and residue
field `k`, and let `G` be a finite group. Every finite-dimensional representation of `G` over
`K` contains a `G`-stable full `O`-lattice (`TauCeti.exists_isFullLattice_subrepresentation`),
and the class in `G₀(k[G])` of the reduction of such a lattice does not depend on the lattice
(`TauCeti.reductionK0_residueField_eq_of_isFullLattice`). Because `K` has characteristic zero,
every short exact sequence of `K[G]`-modules splits, so reduction of stable lattices is
additive on short exact sequences; it therefore descends to a homomorphism

`TauCeti.decompositionMap : G₀(K[G]) →+ G₀(k[G])`,

the **decomposition map** of modular representation theory, sending the class of a
representation to the class of the reduction of any of its stable lattices
(`TauCeti.decompositionMap_of`).

## Main definitions

* `TauCeti.stableLattice`: a choice of `G`-stable full lattice in a finite-dimensional
  representation over `K`.
* `TauCeti.decompositionMap`: the decomposition map `G₀(K[G]) →+ G₀(k[G])`.

## Main results

* `TauCeti.reductionK0_prod`: the reduction class of a product of representations is the sum
  of the reduction classes.
* `TauCeti.reductionK0_eq_of_equiv_of_isFullLattice`: lattices in equivalent representations
  over `K` have the same reduction class.
* `TauCeti.decompositionMap_of`: the decomposition map sends the class of a representation
  to the reduction class of any of its stable lattices.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §15.2.
* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  §9.4.
-/

public section

open CategoryTheory Limits TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {K : Type u} [Field K] [Algebra O K] [IsFractionRing O K] [CharZero K]
  {G : Type u} [Group G] [Finite G]

/-! ### The `O`-module structure on a representation over `K` -/

/-- The carrier of a finite-dimensional representation over `K` is an `O`-module by
restriction of scalars along `algebraMap O K`. This is the module structure with respect to
which stable `O`-lattices in the representation are taken. -/
instance (priority := 100) (V : FDRep K G) : Module O V := Module.compHom V (algebraMap O K)

/-- Restriction of scalars along `algebraMap O K` is compatible with the `K`-action on the
carrier of a finite-dimensional representation. -/
instance (priority := 100) (V : FDRep K G) : IsScalarTower O K V :=
  IsScalarTower.of_algebraMap_smul (fun _r _ ↦ rfl)

/-! ### Additivity of the reduction class for products -/

section Prod

variable {W X : Type u} [AddCommGroup W] [Module O W] [AddCommGroup X] [Module O X]

/-- The base change of a product representation is the product of the base changes, as
representations: the underlying linear equivalence is `TensorProduct.prodRight`. -/
noncomputable def baseChangeProdEquiv (ρ : Representation O G W) (σ : Representation O G X) :
    Representation.Equiv ((ρ.prod σ).baseChange (IsLocalRing.ResidueField O))
      ((ρ.baseChange (IsLocalRing.ResidueField O)).prod
        (σ.baseChange (IsLocalRing.ResidueField O))) where
  toLinearEquiv := TensorProduct.prodRight O (IsLocalRing.ResidueField O)
    (IsLocalRing.ResidueField O) W X
  isIntertwining' g := by
    refine LinearMap.ext fun z ↦ ?_
    induction z using TensorProduct.inductionOn with
    | tmul a w =>
      simp [TensorProduct.prodRight_tmul, Representation.baseChange_apply,
        LinearMap.baseChange_tmul]
    | add x y hx hy =>
      simp only [map_add]
      rw [hx, hy]

/-- **The reduction class of a product.** The reduction of a direct sum (product) of two
representations has class the sum of the classes of the reductions: base change commutes with
products, and the class of a product of finitely generated modules is the sum of the classes. -/
theorem reductionK0_prod [Module.Finite (IsLocalRing.ResidueField O)
      ((IsLocalRing.ResidueField O) ⊗[O] W)]
    [Module.Finite (IsLocalRing.ResidueField O) ((IsLocalRing.ResidueField O) ⊗[O] X)]
    (ρ : Representation O G W) (σ : Representation O G X) :
    letI : Module.Finite (IsLocalRing.ResidueField O)
        ((IsLocalRing.ResidueField O) ⊗[O] (W × X)) :=
      Module.Finite.equiv (TensorProduct.prodRight O (IsLocalRing.ResidueField O)
        (IsLocalRing.ResidueField O) W X).symm
    reductionK0 (IsLocalRing.ResidueField O) (ρ.prod σ) =
      reductionK0 (IsLocalRing.ResidueField O) ρ +
        reductionK0 (IsLocalRing.ResidueField O) σ := by
  let : Module.Finite (IsLocalRing.ResidueField O)
      ((IsLocalRing.ResidueField O) ⊗[O] (W × X)) :=
    Module.Finite.equiv (TensorProduct.prodRight O (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField O) W X).symm
  rw [reductionK0_def, reductionK0_def, reductionK0_def, ← exactK0_fgModuleCat_prod]
  refine ExactK0.of_congr (LinearEquiv.toFGModuleCatIso (R := (IsLocalRing.ResidueField O)[G])
    ((Representation.asModuleLinearEquivOfEquiv (baseChangeProdEquiv ρ σ)).trans
      (Representation.prodAsModuleEquiv _ _)))

end Prod

/-! ### Stable lattices and well-definedness of reduction -/

/-- A choice of `G`-stable full `O`-lattice in a finite-dimensional representation over `K`,
from `TauCeti.exists_isFullLattice_subrepresentation`. -/
noncomputable def stableLattice (V : FDRep K G) :
    Subrepresentation (Representation.restrictScalars O V.ρ) :=
  Classical.choose (exists_isFullLattice_subrepresentation (O := O) K V.ρ)

omit [IsDomain O] [IsDiscreteValuationRing O] [CharZero K] in
/-- The chosen stable lattice is a full lattice. -/
theorem stableLattice_isFullLattice (V : FDRep K G) :
    Submodule.IsFullLattice (R := O) K (stableLattice V).toSubmodule :=
  Classical.choose_spec (exists_isFullLattice_subrepresentation (O := O) K V.ρ)

/-- The reduction class of the chosen stable lattice of a finite-dimensional representation. -/
noncomputable def reductionOfFDRep (V : FDRep K G) :
    ExactK0 (finiteModulesExactStructure (IsLocalRing.ResidueField O)[G]) :=
  letI := stableLattice_isFullLattice (O := O) (K := K) (G := G) V
  letI : Module.Finite O (stableLattice (O := O) (K := K) (G := G) V).toSubmodule :=
    Submodule.IsLattice.finite K _
  reductionK0 (IsLocalRing.ResidueField O)
    (stableLattice (O := O) (K := K) (G := G) V).toRepresentation

omit [CharZero K] [Finite G] in
/-- **Lattices in equivalent representations have the same reduction class.** If `ρ` and `σ`
are equivalent finite-dimensional representations of `G` over `K`, then the reductions of
`G`-stable full lattices in `ρ` and in `σ` have the same class in `G₀(k[G])`: each lattice
recovers its representation by rationalization, so the two lattice representations have
equivalent scalar extensions to `K`. -/
theorem reductionK0_eq_of_equiv_of_isFullLattice {V W : Type u} [AddCommGroup V] [Module K V]
    [Module O V] [IsScalarTower O K V] [AddCommGroup W] [Module K W] [Module O W]
    [IsScalarTower O K W] {ρ : Representation K G V} {σ : Representation K G W}
    (Lρ : Subrepresentation (ρ.restrictScalars O)) (Lσ : Subrepresentation (σ.restrictScalars O))
    [Lρ.toSubmodule.IsFullLattice K] [Lσ.toSubmodule.IsFullLattice K] (e : ρ.Equiv σ) :
    letI : Module.Finite O Lρ.toSubmodule := Submodule.IsLattice.finite K _
    letI : Module.Finite O Lσ.toSubmodule := Submodule.IsLattice.finite K _
    reductionK0 (IsLocalRing.ResidueField O) Lρ.toRepresentation =
      reductionK0 (IsLocalRing.ResidueField O) Lσ.toRepresentation := by
  let : Module.Finite O Lρ.toSubmodule := Submodule.IsLattice.finite K _
  let : Module.Finite O Lσ.toSubmodule := Submodule.IsLattice.finite K _
  have : Module.Free O Lρ.toSubmodule := Submodule.IsLattice.free K _
  have : Module.Free O Lσ.toSubmodule := Submodule.IsLattice.free K _
  have := Module.IsTorsionFree.trans_faithfulSMul O K V
  have := Module.IsTorsionFree.trans_faithfulSMul O K W
  exact reductionK0_residueField_eq_of_nonempty_equiv_baseChange K
    ⟨Lρ.rationalizationEquiv.trans (e.trans Lσ.rationalizationEquiv.symm)⟩

omit [CharZero K] in
/-- Isomorphic finite-dimensional representations have the same reduction class: the reduction
of the chosen stable lattice does not depend on the representation within its isomorphism
class. -/
theorem reductionOfFDRep_eq_of_iso {V W : FDRep K G} (e : V ≅ W) :
    reductionOfFDRep (O := O) (K := K) (G := G) V =
      reductionOfFDRep (O := O) (K := K) (G := G) W := by
  have := stableLattice_isFullLattice (O := O) (K := K) (G := G) V
  have := stableLattice_isFullLattice (O := O) (K := K) (G := G) W
  exact reductionK0_eq_of_equiv_of_isFullLattice
    (stableLattice (O := O) (K := K) (G := G) V)
    (stableLattice (O := O) (K := K) (G := G) W) (FDRep.isoToEquiv e)

/-! ### The product of two stable lattices -/

/-- The product of two stable lattices is a stable lattice in the product representation. -/
@[expose, reducible]
def _root_.Subrepresentation.prod {V W : Type u} [AddCommGroup V] [Module K V] [Module O V]
    [IsScalarTower O K V] [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W]
    {ρ : Representation K G V} {σ : Representation K G W}
    (Lρ : Subrepresentation (ρ.restrictScalars O)) (Lσ : Subrepresentation (σ.restrictScalars O)) :
    Subrepresentation ((ρ.prod σ).restrictScalars O) where
  toSubmodule := Lρ.toSubmodule.prod Lσ.toSubmodule
  apply_mem_toSubmodule g v hv := by
    rw [Representation.restrictScalars_apply]
    refine ⟨?_, ?_⟩
    · have h := Lρ.apply_mem_toSubmodule g hv.1
      rwa [Representation.restrictScalars_apply] at h
    · have h := Lσ.apply_mem_toSubmodule g hv.2
      rwa [Representation.restrictScalars_apply] at h

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] [CharZero K] [Finite G] in
/-- The submodule underlying a product of stable lattices is the product of the submodules. -/
theorem _root_.Subrepresentation.toSubmodule_prod {V W : Type u} [AddCommGroup V] [Module K V]
    [Module O V] [IsScalarTower O K V] [AddCommGroup W] [Module K W] [Module O W]
    [IsScalarTower O K W] {ρ : Representation K G V} {σ : Representation K G W}
    (Lρ : Subrepresentation (ρ.restrictScalars O)) (Lσ : Subrepresentation (σ.restrictScalars O)) :
    (Lρ.prod Lσ).toSubmodule = Submodule.prod Lρ.toSubmodule Lσ.toSubmodule :=
  rfl

omit [IsDomain O] [IsDiscreteValuationRing O] [CharZero K] [Finite G] in
/-- The product of two full lattices is a full lattice: it is finitely generated, and its
`K`-span is the product of the spans. -/
theorem _root_.Subrepresentation.isFullLattice_prod {V W : Type u} [AddCommGroup V] [Module K V]
    [Module O V] [IsScalarTower O K V] [AddCommGroup W] [Module K W] [Module O W]
    [IsScalarTower O K W] {ρ : Representation K G V} {σ : Representation K G W}
    (Lρ : Subrepresentation (ρ.restrictScalars O)) (Lσ : Subrepresentation (σ.restrictScalars O))
    [Lρ.toSubmodule.IsFullLattice K] [Lσ.toSubmodule.IsFullLattice K] :
    (Lρ.prod Lσ).toSubmodule.IsFullLattice K := by
  rw [Subrepresentation.toSubmodule_prod]
  exact inferInstance

/-- The representation on a product of stable lattices is the product of the representations
on the factors, under the canonical identification of the carriers. -/
noncomputable def _root_.Subrepresentation.prodEquivProd {V W : Type u} [AddCommGroup V]
    [Module K V] [Module O V] [IsScalarTower O K V] [AddCommGroup W] [Module K W] [Module O W]
    [IsScalarTower O K W] {ρ : Representation K G V} {σ : Representation K G W}
    (Lρ : Subrepresentation (ρ.restrictScalars O)) (Lσ : Subrepresentation (σ.restrictScalars O)) :
    Representation.Equiv (Lρ.prod Lσ).toRepresentation
      (Representation.prod Lρ.toRepresentation Lσ.toRepresentation) where
  toLinearEquiv := Submodule.prodEquiv Lρ.toSubmodule Lσ.toSubmodule
  isIntertwining' g := by
    ext v
    · simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        Submodule.prodEquiv_apply, Representation.prod_apply_apply,
        Subrepresentation.coe_toRepresentation_apply, Representation.restrictScalars_apply]
      rw [Subrepresentation.coe_toRepresentation_apply, Representation.restrictScalars_apply]
      rfl
    · simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
        Submodule.prodEquiv_apply, Representation.prod_apply_apply,
        Subrepresentation.coe_toRepresentation_apply, Representation.restrictScalars_apply]
      rw [Subrepresentation.coe_toRepresentation_apply, Representation.restrictScalars_apply]
      rfl

omit [CharZero K] in
/-- The reduction class of a product of stable lattices is the sum of the reduction classes
of the factors. -/
theorem reductionK0_prod_subrepresentation {V W : Type u} [AddCommGroup V] [Module K V]
    [Module O V] [IsScalarTower O K V] [AddCommGroup W] [Module K W] [Module O W]
    [IsScalarTower O K W] {ρ : Representation K G V} {σ : Representation K G W}
    (Lρ : Subrepresentation (ρ.restrictScalars O)) (Lσ : Subrepresentation (σ.restrictScalars O))
    [Lρ.toSubmodule.IsFullLattice K] [Lσ.toSubmodule.IsFullLattice K] :
    letI : Module.Finite O (Lρ.prod Lσ).toSubmodule :=
      letI := Subrepresentation.isFullLattice_prod Lρ Lσ
      Submodule.IsLattice.finite K _
    letI : Module.Finite O Lρ.toSubmodule := Submodule.IsLattice.finite K _
    letI : Module.Finite O Lσ.toSubmodule := Submodule.IsLattice.finite K _
    reductionK0 (IsLocalRing.ResidueField O) (Lρ.prod Lσ).toRepresentation =
      reductionK0 (IsLocalRing.ResidueField O) Lρ.toRepresentation +
        reductionK0 (IsLocalRing.ResidueField O) Lσ.toRepresentation := by
  have := Lρ.isFullLattice_prod Lσ
  let : Module.Finite O (Lρ.prod Lσ).toSubmodule := Submodule.IsLattice.finite K _
  let : Module.Finite O Lρ.toSubmodule := Submodule.IsLattice.finite K _
  let : Module.Finite O Lσ.toSubmodule := Submodule.IsLattice.finite K _
  refine (reductionK0_congr (IsLocalRing.ResidueField O)
    (ρ := (Lρ.prod Lσ).toRepresentation)
    (σ := Representation.prod Lρ.toRepresentation Lσ.toRepresentation)
    (Lρ.prodEquivProd Lσ)).trans
    (reductionK0_prod Lρ.toRepresentation Lσ.toRepresentation)

/-! ### The decomposition map -/

/-- The carrier of a biproduct in `FDRep` is the product of the carriers, via the two
projections and the two injections. -/
noncomputable def FDRep.biprodLinearEquiv (X Y : FDRep K G) : ↥(X ⊞ Y) ≃ₗ[K] (↥X × ↥Y) where
  toFun v := ((biprod.fst : X ⊞ Y ⟶ X).hom.hom.hom v,
    (biprod.snd : X ⊞ Y ⟶ Y).hom.hom.hom v)
  map_add' x y := by
    ext <;> simp [map_add]
  map_smul' r x := by
    ext <;> simp [map_smul]
  invFun w := (biprod.inl : X ⟶ X ⊞ Y).hom.hom.hom w.1 +
    (biprod.inr : Y ⟶ X ⊞ Y).hom.hom.hom w.2
  left_inv v := by
    have h := congrFun (congrArg DFunLike.coe (FDRep.biprod_total_hom_hom_hom X Y)) v
    simpa [LinearMap.add_apply, LinearMap.comp_apply] using h
  right_inv w := by
    have h1 : (biprod.fst : X ⊞ Y ⟶ X).hom.hom.hom ∘ₗ
        (biprod.inl : X ⟶ X ⊞ Y).hom.hom.hom = LinearMap.id :=
      congrArg (fun t : X ⟶ X => t.hom.hom.hom) (biprod.inl_fst (X := X) (Y := Y))
    have h2 : (biprod.fst : X ⊞ Y ⟶ X).hom.hom.hom ∘ₗ
        (biprod.inr : Y ⟶ X ⊞ Y).hom.hom.hom = 0 :=
      congrArg (fun t : Y ⟶ X => t.hom.hom.hom) (biprod.inr_fst (X := X) (Y := Y))
    have h3 : (biprod.snd : X ⊞ Y ⟶ Y).hom.hom.hom ∘ₗ
        (biprod.inl : X ⟶ X ⊞ Y).hom.hom.hom = 0 :=
      congrArg (fun t : X ⟶ Y => t.hom.hom.hom) (biprod.inl_snd (X := X) (Y := Y))
    have h4 : (biprod.snd : X ⊞ Y ⟶ Y).hom.hom.hom ∘ₗ
        (biprod.inr : Y ⟶ X ⊞ Y).hom.hom.hom = LinearMap.id :=
      congrArg (fun t : Y ⟶ Y => t.hom.hom.hom) (biprod.inr_snd (X := X) (Y := Y))
    apply Prod.ext
    · simp only [map_add, ← LinearMap.comp_apply, h1, h2, LinearMap.id_apply,
        LinearMap.zero_apply, add_zero]
    · simp only [map_add, ← LinearMap.comp_apply, h3, h4, LinearMap.id_apply,
        LinearMap.zero_apply, zero_add]

/-- The representation carried by a biproduct in `FDRep` is the product of the representations
carried by the factors, under the identification of the carriers by the projections. -/
noncomputable def FDRep.biprodEquivProd (X Y : FDRep K G) :
    Representation.Equiv (X ⊞ Y).ρ (Representation.prod X.ρ Y.ρ) where
  toLinearEquiv := FDRep.biprodLinearEquiv X Y
  isIntertwining' g := by
    ext v
    · exact LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.fst : X ⊞ Y ⟶ X) g) v
    · exact LinearMap.congr_fun (FDRep.hom_hom_hom_comm (biprod.snd : X ⊞ Y ⟶ Y) g) v

omit [CharZero K] in
/-- The reduction class of a biproduct is the sum of the reduction classes of the factors:
a stable lattice in a biproduct may be taken to be the product of stable lattices in the
factors. -/
theorem reductionOfFDRep_biprod (X Y : FDRep K G) :
    reductionOfFDRep (O := O) (K := K) (G := G) (X ⊞ Y) =
      reductionOfFDRep (O := O) (K := K) (G := G) X +
        reductionOfFDRep (O := O) (K := K) (G := G) Y := by
  have := stableLattice_isFullLattice (O := O) (K := K) (G := G) X
  have := stableLattice_isFullLattice (O := O) (K := K) (G := G) Y
  have := stableLattice_isFullLattice (O := O) (K := K) (G := G) (X ⊞ Y)
  have := (stableLattice (O := O) (K := K) (G := G) X).isFullLattice_prod
    (stableLattice (O := O) (K := K) (G := G) Y)
  refine (reductionK0_eq_of_equiv_of_isFullLattice
    (stableLattice (O := O) (K := K) (G := G) (X ⊞ Y))
    ((stableLattice (O := O) (K := K) (G := G) X).prod
      (stableLattice (O := O) (K := K) (G := G) Y)) (FDRep.biprodEquivProd X Y)).trans ?_
  exact reductionK0_prod_subrepresentation (stableLattice (O := O) (K := K) (G := G) X)
    (stableLattice (O := O) (K := K) (G := G) Y)

/-- The additive invariant on finite-dimensional `K`-representations given by reduction of a
stable lattice. It is additive on conflations because in characteristic zero every short
exact sequence of representations splits, so the middle term is a biproduct of the outer
terms. -/
noncomputable def decompositionInvariant :
    ExactK0.AdditiveInvariant (ExactStructure.abelian (FDRep K G))
      (ExactK0 (finiteModulesExactStructure (IsLocalRing.ResidueField O)[G])) where
  obj := reductionOfFDRep
  map_conflation := by
    intro S hS
    have hSE : S.ShortExact := (ExactStructure.abelian_conflation _).mp hS
    have : NeZero (Nat.card G : K) :=
      ⟨Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'⟩
    have e : S.X₂ ≅ S.X₁ ⊞ S.X₃ := hSE.splittingOfProjective.isoBinaryBiproduct
    rw [reductionOfFDRep_eq_of_iso e, reductionOfFDRep_biprod]

/-- **The decomposition map** `G₀(K[G]) →+ G₀(k[G])`: the class of a finite-dimensional
representation of `G` over `K` is sent to the class in `G₀(k[G])` of the reduction of any
`G`-stable full `O`-lattice in it. -/
noncomputable def decompositionMap :
    ExactK0 (finiteModulesExactStructure K[G]) →+
      ExactK0 (finiteModulesExactStructure (IsLocalRing.ResidueField O)[G]) :=
  (ExactK0.lift decompositionInvariant).comp
    (fdRepK0RingEquiv K G).symm.toAddEquiv.toAddMonoidHom

/-- The decomposition map sends the class of a representation to the reduction class of the
chosen stable lattice in it. -/
theorem decompositionMap_of_fdRep (V : FDRep K G) :
    decompositionMap (O := O) (K := K) (G := G) (fdRepK0RingEquiv K G (ExactK0.of V)) =
      reductionOfFDRep (O := O) (K := K) (G := G) V := by
  simp [decompositionMap, decompositionInvariant, - fdRepK0RingEquiv_of]

/-- **The decomposition map on a representation class.** For a finite-dimensional
representation `V` of `G` over `K` and any `G`-stable full `O`-lattice `L` in it, the
decomposition map sends the class of `V` to the reduction class of `L`. -/
theorem decompositionMap_of (V : FDRep K G)
    (L : Subrepresentation (Representation.restrictScalars O V.ρ))
    [L.toSubmodule.IsFullLattice K] :
    decompositionMap (O := O) (K := K) (G := G)
        (ExactK0.of (FGModuleCat.of K[G] (Representation.asModule V.ρ))) =
      letI : Module.Finite O L.toSubmodule := Submodule.IsLattice.finite K _
      reductionK0 (IsLocalRing.ResidueField O) L.toRepresentation := by
  let : Module.Finite O L.toSubmodule := Submodule.IsLattice.finite K _
  have := stableLattice_isFullLattice (O := O) (K := K) (G := G) V
  rw [(fdRepK0RingEquiv_of V).symm, decompositionMap_of_fdRep]
  exact reductionK0_eq_of_equiv_of_isFullLattice
    (stableLattice (O := O) (K := K) (G := G) V) L (Representation.Equiv.refl V.ρ)

end TauCeti
