/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Ring
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Universal
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.StableLattice
public import TauCeti.RepresentationTheory.FDRep.Prod
public import TauCeti.RepresentationTheory.Subrepresentation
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
representation to the class of the reduction of any of its `G`-stable full `O`-lattices
(`TauCeti.decompositionMap_of`).

## Main definitions

* `FDRep.reductionK0`: the reduction class of a finite-dimensional representation over `K`,
  computed from a chosen stable full lattice (`Representation.stableLattice`, in
  `TauCeti/RepresentationTheory/Lattice.lean`).
* `TauCeti.decompositionMap`: the decomposition map `G₀(K[G]) →+ G₀(k[G])`.

## Main results

* `TauCeti.reductionK0_prod`: the reduction class of a product of representations is
  the sum of the reduction classes (in
  `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/Reduction.lean`).
* `TauCeti.reductionK0_eq_of_equiv_of_isFullLattice`: stable full lattices in
  equivalent representations over `K` have the same reduction class (in
  `TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/StableLattice.lean`).
* `FDRep.reductionK0_eq_of_isFullLattice`: the reduction class of a representation is the
  reduction class of any of its stable full lattices.
* `TauCeti.decompositionMap_of`: the decomposition map sends the class of a representation
  to the reduction class of any of its stable full lattices, for an unbundled representation
  with an independent `O`-module structure on its carrier.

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

/-! ### The `O`-module structure on a representation over `K`

The carrier of a finite-dimensional representation over `K` is given the `O`-module
structure `Module.restrictScalars O K V` and the scalar tower
`IsScalarTower.restrictScalars O K V` from Mathlib, supplied locally at the `FDRep`
specializations below: the carrier's `O`-module structure is Mathlib's
`Module.restrictScalars O K V`, supplied locally at the `FDRep` specializations. -/

/-! ### The reduction class of a finite-dimensional representation -/

/-- The reduction class of the chosen stable lattice of a finite-dimensional representation.
The `O`-module structure on the carrier is the restriction-of-scalars structure
`Module.restrictScalars O K V`, supplied locally. -/
noncomputable def _root_.FDRep.reductionK0 (V : FDRep K G) :
    ExactK0 (finiteModulesExactStructure (IsLocalRing.ResidueField O)[G]) :=
  letI := Module.restrictScalars O K V
  letI := IsScalarTower.restrictScalars O K V
  letI := Representation.stableLattice_isFullLattice (O := O) (K := K) (G := G) V.ρ
  letI : Module.Finite O
      (Representation.stableLattice (O := O) (K := K) (G := G) V.ρ).toSubmodule :=
    Submodule.IsLattice.finite K _
  TauCeti.reductionK0 (IsLocalRing.ResidueField O)
    (Representation.stableLattice (O := O) (K := K) (G := G) V.ρ).toRepresentation

omit [CharZero K] in
/-- **The reduction class of a representation is the reduction class of any stable full
lattice in it.** For a finite-dimensional representation `V` of `G` over `K` and any
`G`-stable full `O`-lattice `L` in `V.ρ` — taken with respect to the
restriction-of-scalars structure `Module.restrictScalars O K V` — the reduction class
`FDRep.reductionK0 V` is the reduction class of `L`. -/
theorem _root_.FDRep.reductionK0_eq_of_isFullLattice (V : FDRep K G) :
    letI := Module.restrictScalars O K V
    letI := IsScalarTower.restrictScalars O K V
    ∀ (L : Subrepresentation (Representation.restrictScalars O V.ρ))
      [L.toSubmodule.IsFullLattice K],
      FDRep.reductionK0 (O := O) (K := K) (G := G) V =
        letI : Module.Finite O L.toSubmodule := Submodule.IsLattice.finite K _
        TauCeti.reductionK0 (IsLocalRing.ResidueField O) L.toRepresentation := by
  intro L _
  let := Module.restrictScalars O K V
  let := IsScalarTower.restrictScalars O K V
  have := Representation.stableLattice_isFullLattice (O := O) (K := K) (G := G) V.ρ
  exact reductionK0_eq_of_equiv_of_isFullLattice
    (Representation.stableLattice (O := O) (K := K) (G := G) V.ρ) L
    (Representation.Equiv.refl _)

omit [CharZero K] in
/-- Isomorphic finite-dimensional representations have the same reduction class: the
reduction of the chosen stable lattice does not depend on the representation within its
isomorphism class. -/
theorem _root_.FDRep.reductionK0_eq_of_iso {V W : FDRep K G} (e : V ≅ W) :
    FDRep.reductionK0 (O := O) (K := K) (G := G) V =
      FDRep.reductionK0 (O := O) (K := K) (G := G) W := by
  let := Module.restrictScalars O K V
  let := IsScalarTower.restrictScalars O K V
  let := Module.restrictScalars O K W
  let := IsScalarTower.restrictScalars O K W
  have := Representation.stableLattice_isFullLattice (O := O) (K := K) (G := G) V.ρ
  have := Representation.stableLattice_isFullLattice (O := O) (K := K) (G := G) W.ρ
  rw [FDRep.reductionK0_eq_of_isFullLattice V
      (Representation.stableLattice (O := O) (K := K) (G := G) V.ρ),
    FDRep.reductionK0_eq_of_isFullLattice W
      (Representation.stableLattice (O := O) (K := K) (G := G) W.ρ)]
  exact reductionK0_eq_of_equiv_of_isFullLattice
    (Representation.stableLattice (O := O) (K := K) (G := G) V.ρ)
    (Representation.stableLattice (O := O) (K := K) (G := G) W.ρ) (FDRep.isoToEquiv e)

omit [CharZero K] in
/-- The reduction class of a biproduct is the sum of the reduction classes of the
factors. -/
theorem _root_.FDRep.reductionK0_biprod (X Y : FDRep K G) :
    FDRep.reductionK0 (O := O) (K := K) (G := G) (X ⊞ Y) =
      FDRep.reductionK0 (O := O) (K := K) (G := G) X +
        FDRep.reductionK0 (O := O) (K := K) (G := G) Y := by
  let := Module.restrictScalars O K X
  let := IsScalarTower.restrictScalars O K X
  let := Module.restrictScalars O K Y
  let := IsScalarTower.restrictScalars O K Y
  let := Module.restrictScalars O K ↥(X ⊞ Y)
  let := IsScalarTower.restrictScalars O K ↥(X ⊞ Y)
  have := Representation.stableLattice_isFullLattice (O := O) (K := K) (G := G) X.ρ
  have := Representation.stableLattice_isFullLattice (O := O) (K := K) (G := G) Y.ρ
  have := Representation.stableLattice_isFullLattice (O := O) (K := K) (G := G) (X ⊞ Y).ρ
  rw [FDRep.reductionK0_eq_of_isFullLattice (X ⊞ Y)
      (Representation.stableLattice (O := O) (K := K) (G := G) (X ⊞ Y).ρ),
    FDRep.reductionK0_eq_of_isFullLattice X
      (Representation.stableLattice (O := O) (K := K) (G := G) X.ρ),
    FDRep.reductionK0_eq_of_isFullLattice Y
      (Representation.stableLattice (O := O) (K := K) (G := G) Y.ρ)]
  have h1 : Representation.restrictScalars O (Representation.prod X.ρ Y.ρ) =
      (Representation.restrictScalars O X.ρ).prod (Representation.restrictScalars O Y.ρ) := by
    ext g v <;> simp [Representation.restrictScalars_apply]
  let M : Subrepresentation
      (Representation.restrictScalars O (Representation.prod X.ρ Y.ρ)) :=
    { toSubmodule := (Representation.stableLattice (O := O) (K := K) (G := G)
        X.ρ).toSubmodule.prod
        (Representation.stableLattice (O := O) (K := K) (G := G) Y.ρ).toSubmodule
      apply_mem_toSubmodule := by
        intro g v hv
        rw [Representation.restrictScalars_apply]
        have hact : ((Representation.prod X.ρ Y.ρ) g) v = (X.ρ g v.1, Y.ρ g v.2) := rfl
        rw [hact]
        refine ⟨?_, ?_⟩
        · have h := (Representation.stableLattice (O := O) (K := K) (G := G)
            X.ρ).apply_mem_toSubmodule g hv.1
          rwa [Representation.restrictScalars_apply] at h
        · have h := (Representation.stableLattice (O := O) (K := K) (G := G)
            Y.ρ).apply_mem_toSubmodule g hv.2
          rwa [Representation.restrictScalars_apply] at h }
  let : M.toSubmodule.IsFullLattice K :=
    Subrepresentation.isFullLattice_prod
      (Representation.stableLattice (O := O) (K := K) (G := G) X.ρ)
      (Representation.stableLattice (O := O) (K := K) (G := G) Y.ρ)
  let : Module.Finite O ↥M.toSubmodule := Submodule.IsLattice.finite K _
  let : Module.Finite O
      ↥(Representation.stableLattice (O := O) (K := K) (G := G) X.ρ).toSubmodule :=
    Submodule.IsLattice.finite K _
  let : Module.Finite O
      ↥(Representation.stableLattice (O := O) (K := K) (G := G) Y.ρ).toSubmodule :=
    Submodule.IsLattice.finite K _
  have h2 (g : G) (w : ↑X.V × ↑Y.V) :
      ((Representation.restrictScalars O X.ρ).prod (Representation.restrictScalars O Y.ρ)) g w =
        ((Representation.prod X.ρ Y.ρ) g) w := by
    have h3 := congrArg (fun f : (↑X.V × ↑Y.V) →ₗ[O] (↑X.V × ↑Y.V) => f w)
      (congrArg (fun ρ : Representation O G (↑X.V × ↑Y.V) => ρ g) h1)
    rw [Representation.restrictScalars_apply] at h3
    exact h3.symm
  have htest2 (g : G) (v : M.toSubmodule) :
      (M.toRepresentation g v : ↑X.V × ↑Y.V) =
        (((Representation.stableLattice (O := O) (K := K) (G := G) X.ρ).prod
          (Representation.stableLattice (O := O) (K := K) (G := G) Y.ρ)).toRepresentation g v :
          ↑X.V × ↑Y.V) := by
    rw [Subrepresentation.coe_toRepresentation_apply, Subrepresentation.coe_toRepresentation_apply,
      Representation.restrictScalars_apply]
    exact (h2 g v).symm
  have e0 : Representation.Equiv M.toRepresentation
      ((Representation.stableLattice (O := O) (K := K) (G := G) X.ρ).prod
        (Representation.stableLattice (O := O) (K := K) (G := G) Y.ρ)).toRepresentation :=
    { toLinearEquiv := LinearEquiv.refl O ↥M.toSubmodule
      isIntertwining' := fun g ↦ by
        ext v <;> rw [LinearMap.comp_apply, LinearMap.comp_apply]
          <;> first | exact congrArg Prod.fst (htest2 g v) |
            exact congrArg Prod.snd (htest2 g v) }
  refine (reductionK0_eq_of_equiv_of_isFullLattice
    (Representation.stableLattice (O := O) (K := K) (G := G) (X ⊞ Y).ρ) M
    (FDRep.biprodEquivProd X Y)).trans ?_
  refine (reductionK0_congr (IsLocalRing.ResidueField O) e0).trans ?_
  exact reductionK0_prod_subrepresentation
    (Representation.stableLattice (O := O) (K := K) (G := G) X.ρ)
    (Representation.stableLattice (O := O) (K := K) (G := G) Y.ρ)

/-! ### The decomposition map -/

/-- Reduction of stable lattices is additive on short exact sequences of
finite-dimensional representations over `K`: such a sequence splits, since `K` has
characteristic zero, so the middle term is a biproduct of the outer terms. -/
theorem _root_.FDRep.reductionK0_of_shortExact {S : ShortComplex (FDRep K G)}
    (hS : (ExactStructure.abelian (FDRep K G)).Conflation S) :
    FDRep.reductionK0 (O := O) (K := K) (G := G) S.X₂ =
      FDRep.reductionK0 (O := O) (K := K) (G := G) S.X₁ +
        FDRep.reductionK0 (O := O) (K := K) (G := G) S.X₃ := by
  have hSE : S.ShortExact := (ExactStructure.abelian_conflation _).mp hS
  have : NeZero (Nat.card G : K) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'⟩
  have e : S.X₂ ≅ S.X₁ ⊞ S.X₃ := hSE.splittingOfProjective.isoBinaryBiproduct
  rw [FDRep.reductionK0_eq_of_iso e, FDRep.reductionK0_biprod]

/-- **The decomposition map** `G₀(K[G]) →+ G₀(k[G])`: the class of a finite-dimensional
representation of `G` over `K` is sent to the class in `G₀(k[G])` of the reduction of any
`G`-stable full `O`-lattice in it. -/
noncomputable def decompositionMap :
    ExactK0 (finiteModulesExactStructure K[G]) →+
      ExactK0 (finiteModulesExactStructure (IsLocalRing.ResidueField O)[G]) :=
  liftFDRepK0 FDRep.reductionK0
    (fun {S} hS ↦ FDRep.reductionK0_of_shortExact
      ((ExactStructure.abelian_conflation S).mpr hS))

/-- **The decomposition map on the class of a representation, in simp normal form.** The
decomposition map sends the class of a finite-dimensional representation `V` to the
reduction class of `V`, with the class of `V` written as the class of its associated
group-algebra module `Representation.asModule V.ρ` — the form that the simp lemma
`fdRepK0RingEquiv_of` rewrites `fdRepK0RingEquiv K G (ExactK0.of V)` to. -/
@[simp]
theorem decompositionMap_of_fdRep (V : FDRep K G) :
    decompositionMap (O := O) (K := K) (G := G)
        (ExactK0.of (FGModuleCat.of K[G] (Representation.asModule V.ρ))) =
      FDRep.reductionK0 (O := O) (K := K) (G := G) V :=
  liftFDRepK0_of _ _ V

/-- **The decomposition map on a representation class.** For a finite-dimensional
representation `ρ` of `G` over `K` and any `G`-stable full `O`-lattice `L` in it, the
decomposition map sends the class of `ρ` to the reduction class of `L`. The representation
is unbundled, with its `O`-module structure and scalar tower as independent instance
arguments, matching `TauCeti.reductionK0_residueField_eq_of_isFullLattice`: the statement
therefore applies to representations whose carrier already carries an `O`-module structure
(for example `K` itself via `Algebra.toModule`, or a tensor product via
`TensorProduct.leftModule`). -/
theorem decompositionMap_of {V : Type u} [AddCommGroup V] [Module K V] [Module O V]
    [IsScalarTower O K V] [FiniteDimensional K V] (ρ : Representation K G V)
    (L : Subrepresentation (ρ.restrictScalars O)) [L.toSubmodule.IsFullLattice K] :
    decompositionMap (O := O) (K := K) (G := G)
        (ExactK0.of (FGModuleCat.of K[G] (Representation.asModule ρ))) =
      letI : Module.Finite O L.toSubmodule := Submodule.IsLattice.finite K _
      reductionK0 (IsLocalRing.ResidueField O) L.toRepresentation := by
  let := Module.restrictScalars O K (FDRep.ofShrink ρ)
  let := IsScalarTower.restrictScalars O K (FDRep.ofShrink ρ)
  have hLHS : ExactK0.of (FGModuleCat.of K[G] (Representation.asModule ρ)) =
      fdRepK0RingEquiv K G (ExactK0.of (FDRep.ofShrink ρ)) := by
    rw [fdRepK0RingEquiv_of]
    exact (ExactK0.of_congr (LinearEquiv.toFGModuleCatIso (R := K[G])
      (Representation.asModuleLinearEquivOfEquiv (FDRep.ofShrinkEquiv ρ)))).symm
  have := Representation.stableLattice_isFullLattice (O := O) (K := K) (G := G)
    (FDRep.ofShrink ρ).ρ
  rw [hLHS, fdRepK0RingEquiv_of, decompositionMap_of_fdRep,
    FDRep.reductionK0_eq_of_isFullLattice (FDRep.ofShrink ρ)
      (Representation.stableLattice (O := O) (K := K) (G := G) (FDRep.ofShrink ρ).ρ)]
  exact reductionK0_eq_of_equiv_of_isFullLattice
    (Representation.stableLattice (O := O) (K := K) (G := G) (FDRep.ofShrink ρ).ρ) L
    (FDRep.ofShrinkEquiv ρ)

end TauCeti
