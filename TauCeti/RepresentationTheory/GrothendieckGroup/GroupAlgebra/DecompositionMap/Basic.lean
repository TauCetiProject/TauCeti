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
public import Mathlib.RepresentationTheory.FinGroupCharZero

import Mathlib.RingTheory.Flat.Equalizer

/-!
# The decomposition map

Let `O` be a discrete valuation ring with fraction field `K`, let `k` be a commutative
`O`-algebra, and let `G` be a finite group. Every finite-dimensional representation of `G`
over `K` contains a `G`-stable full `O`-lattice
(`TauCeti.exists_isFullLattice_subrepresentation`), and when the structure map `O → k` is
surjective with kernel the maximal ideal of `O`, the class in `G₀(k[G])` of the reduction of
such a lattice does not depend on the lattice
(`TauCeti.reductionK0_eq_of_nonempty_equiv_baseChange_of_ker_eq_maximalIdeal`); in
particular this holds for the residue field `k = IsLocalRing.ResidueField O`
(`TauCeti.reductionK0_residueField_eq_of_isFullLattice`). Reduction of stable lattices is
additive on short exact sequences — proved by pulling a lattice in the middle term back and
pushing it forward along the sequence, with no hypothesis on the characteristic of `K` — so
for the residue field it descends to a homomorphism

`TauCeti.decompositionMap : G₀(K[G]) →+ G₀(k[G])`,

the **decomposition map** of modular representation theory, sending the class of a
representation to the class of the reduction of any of its `G`-stable full `O`-lattices
(`TauCeti.decompositionMap_of`).

## Main definitions

* `FDRep.reductionK0`: the reduction class of a finite-dimensional representation over `K`
  at a commutative `O`-algebra `k`, computed from a chosen stable full lattice
  (`Representation.stableLattice`, in `TauCeti/RepresentationTheory/Lattice.lean`).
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
* `FDRep.reductionK0_eq_of_equiv`: at a general `k` whose structure map from `O` is
  surjective with kernel the maximal ideal, the reduction class of a representation is the
  class of the reduction of any lattice whose scalar extension to `K` recovers it.
* `FDRep.reductionK0_X₂_eq_add_of_conflation`: the reduction class at such a `k` is
  additive on conflations of finite-dimensional representations, with no characteristic
  hypothesis on `K`.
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
  {k : Type u} [CommRing k] [Algebra O k]

/-! ### The `O`-module structure on a representation over `K`

The carrier of `V : FDRep K G` is given the `O`-module structure
`Module.restrictScalars O K V` and scalar tower `IsScalarTower.restrictScalars O K V`,
supplied locally at the specializations below. -/

section ReductionClass

variable {G : Type u} [Monoid G] [Finite G]

/-! ### The reduction class of a finite-dimensional representation -/

/-- The reduction class at `k` of the chosen stable lattice of a finite-dimensional
representation. The `O`-module structure on the carrier is the restriction-of-scalars
structure `Module.restrictScalars O K V`, supplied locally. -/
noncomputable def _root_.FDRep.reductionK0 (V : FDRep K G) :
    ExactK0 (finiteModulesExactStructure k[G]) :=
  letI := Module.restrictScalars O K V
  letI := IsScalarTower.restrictScalars O K V
  letI : Module.Finite O
      (Representation.stableLattice (O := O) (K := K) (G := G) V.ρ).toSubmodule :=
    Submodule.IsLattice.finite K _
  TauCeti.reductionK0 k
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
  exact reductionK0_eq_of_equiv_of_isFullLattice
    (Representation.stableLattice (O := O) (K := K) (G := G) V.ρ) L
    (Representation.Equiv.refl _)

omit [CharZero K] in
/-- **The reduction class of a representation is the reduction of any lattice recovering
it, at a general residue ring.** Let `k` be a commutative `O`-algebra whose structure map
`O → k` is surjective with kernel the maximal ideal of `O` (for instance the residue field
of `O`). For a finite-dimensional representation `V` of `G` over `K` and any finitely
generated torsion-free `O`-representation `ρL` whose scalar extension to `K` is equivalent
to `V.ρ`, the reduction class of `V` at `k` is the class of the reduction of `ρL`. -/
theorem _root_.FDRep.reductionK0_eq_of_equiv
    (hπ_surj : Function.Surjective (algebraMap O k))
    (hπ_ker : RingHom.ker (algebraMap O k) = IsLocalRing.maximalIdeal O)
    (V : FDRep K G) {L : Type u} [AddCommGroup L] [Module O L]
    [Module.Finite O L] [Module.IsTorsionFree O L] (ρL : Representation O G L)
    (e : (Representation.baseChange K ρL).Equiv V.ρ) :
    FDRep.reductionK0 (O := O) (K := K) (G := G) V =
      ExactK0.of (Representation.asModuleFG (Representation.baseChange k ρL)) := by
  let := Module.restrictScalars O K V
  let := IsScalarTower.restrictScalars O K V
  let : Module.Finite O
      (Representation.stableLattice (O := O) (K := K) (G := G) V.ρ).toSubmodule :=
    Submodule.IsLattice.finite K _
  have : Module.Free O
      (Representation.stableLattice (O := O) (K := K) (G := G) V.ρ).toSubmodule :=
    Submodule.IsLattice.free K _
  have : Module.IsTorsionFree O V := Module.IsTorsionFree.trans_faithfulSMul O K V
  rw [exactK0_of_asModuleFG_baseChange]
  exact reductionK0_eq_of_nonempty_equiv_baseChange_of_ker_eq_maximalIdeal K
    (hk := hπ_surj) (hker_max := hπ_ker)
    (h := ⟨(Representation.stableLattice (O := O) (K := K) (G := G)
      V.ρ).rationalizationEquiv.trans e.symm⟩)

omit [CharZero K] in
/-- Isomorphic finite-dimensional representations have the same reduction class: the
reduction of the chosen stable lattice does not depend on the representation within its
isomorphism class. -/
theorem _root_.FDRep.reductionK0_eq_of_iso {V W : FDRep K G} (e : V ≅ W) :
    FDRep.reductionK0 (k := IsLocalRing.ResidueField O) (O := O) (K := K) (G := G) V =
      FDRep.reductionK0 (k := IsLocalRing.ResidueField O) (O := O) (K := K) (G := G) W := by
  let := Module.restrictScalars O K V
  let := IsScalarTower.restrictScalars O K V
  let := Module.restrictScalars O K W
  let := IsScalarTower.restrictScalars O K W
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
    FDRep.reductionK0 (k := IsLocalRing.ResidueField O) (O := O) (K := K) (G := G) (X ⊞ Y) =
      FDRep.reductionK0 (k := IsLocalRing.ResidueField O) (O := O) (K := K) (G := G) X +
        FDRep.reductionK0 (k := IsLocalRing.ResidueField O) (O := O) (K := K) (G := G) Y := by
  let := Module.restrictScalars O K X
  let := IsScalarTower.restrictScalars O K X
  let := Module.restrictScalars O K Y
  let := IsScalarTower.restrictScalars O K Y
  let := Module.restrictScalars O K ↥(X ⊞ Y)
  let := IsScalarTower.restrictScalars O K ↥(X ⊞ Y)
  rw [FDRep.reductionK0_eq_of_isFullLattice (X ⊞ Y)
      (Representation.stableLattice (O := O) (K := K) (G := G) (X ⊞ Y).ρ),
    FDRep.reductionK0_eq_of_isFullLattice X
      (Representation.stableLattice (O := O) (K := K) (G := G) X.ρ),
    FDRep.reductionK0_eq_of_isFullLattice Y
      (Representation.stableLattice (O := O) (K := K) (G := G) Y.ρ)]
  -- The three reduction classes are rewritten to stable lattices above; the
  -- product lattice is transported along `Representation.restrictScalars_prod`,
  -- and `reductionK0_prod_subrepresentation` concludes.
  let M : Subrepresentation
      (Representation.restrictScalars O (Representation.prod X.ρ Y.ρ)) :=
    { toSubmodule := ((Representation.stableLattice (O := O) (K := K) (G := G)
        X.ρ).prod (Representation.stableLattice (O := O) (K := K) (G := G)
        Y.ρ)).toSubmodule
      apply_mem_toSubmodule := fun g _ hv ↦ by
        simpa [Representation.restrictScalars_apply] using
          ((Representation.stableLattice (O := O) (K := K) (G := G) X.ρ).prod
            (Representation.stableLattice (O := O) (K := K) (G := G)
            Y.ρ)).apply_mem_toSubmodule g hv }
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
  have e0 : Representation.Equiv M.toRepresentation
      ((Representation.stableLattice (O := O) (K := K) (G := G) X.ρ).prod
        (Representation.stableLattice (O := O) (K := K) (G := G) Y.ρ)).toRepresentation :=
    { toLinearEquiv := LinearEquiv.refl O ↥M.toSubmodule
      isIntertwining' := fun g ↦ by
        ext v <;> simp [Representation.restrictScalars_prod,
          Subrepresentation.coe_toRepresentation_apply,
          Representation.restrictScalars_apply] }
  refine (reductionK0_eq_of_equiv_of_isFullLattice
    (Representation.stableLattice (O := O) (K := K) (G := G) (X ⊞ Y).ρ) M
    (FDRep.biprodEquivProd X Y)).trans ?_
  refine (reductionK0_congr (IsLocalRing.ResidueField O) e0).trans ?_
  exact reductionK0_prod_subrepresentation (IsLocalRing.ResidueField O)
    (Representation.stableLattice (O := O) (K := K) (G := G) X.ρ)
    (Representation.stableLattice (O := O) (K := K) (G := G) Y.ρ)

/-! ### Additivity of the reduction class along short exact sequences

The three lemmas in this section are the lattice-pullback apparatus for additivity of
`FDRep.reductionK0` at a general residue ring `k`, ported from PaperLib:
`PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Map.lean` in
google-deepmind/formal-papers (commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`),
licensed under the Apache License 2.0. -/

omit [CharZero K] [IsDomain O] [IsDiscreteValuationRing O] [Finite G] in
/-- The reduced intertwining maps of an exact pair over `O`: base changing an injective
intertwining map and a surjective intertwining map with exact pair and free target to
`k` keeps injectivity, exactness and surjectivity, as maps of `k[G]`-modules. -/
private theorem fdRepReductionK0_baseChange_exact_of_exact {V₁ V₂ V₃ : Type u}
    [AddCommGroup V₁] [Module O V₁] [AddCommGroup V₂] [Module O V₂]
    [AddCommGroup V₃] [Module O V₃] [Module.Free O V₃]
    {ρ₁ : Representation O G V₁} {ρ₂ : Representation O G V₂} {ρ₃ : Representation O G V₃}
    (φ : Representation.IntertwiningMap ρ₁ ρ₂) (ψ : Representation.IntertwiningMap ρ₂ ρ₃)
    (hφ_inj : Function.Injective φ) (hφψ_ex : Function.Exact φ ψ)
    (hψ_surj : Function.Surjective ψ) :
    ∃ (φk : (Representation.baseChange k ρ₁).asModule →ₗ[k[G]]
        (Representation.baseChange k ρ₂).asModule)
      (ψk : (Representation.baseChange k ρ₂).asModule →ₗ[k[G]]
        (Representation.baseChange k ρ₃).asModule),
      Function.Injective φk ∧ Function.Exact φk ψk ∧ Function.Surjective ψk := by
  let φk := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (φ.baseChange k)
  let ψk := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (ψ.baseChange k)
  have hφk_inj : Function.Injective φk := by
    rw [Representation.IntertwiningMap.coe_equivLinearMapAsModule_baseChange]
    exact LinearMap.lTensor_injective_of_exact_of_flat ψ.toLinearMap hψ_surj φ.toLinearMap
      hφ_inj hφψ_ex k
  have hψk_surj : Function.Surjective ψk := by
    rw [Representation.IntertwiningMap.coe_equivLinearMapAsModule_baseChange]
    exact LinearMap.lTensor_surjective k hψ_surj
  have hφψk_ex : Function.Exact φk ψk := by
    rw [Representation.IntertwiningMap.coe_equivLinearMapAsModule_baseChange,
      Representation.IntertwiningMap.coe_equivLinearMapAsModule_baseChange]
    exact lTensor_exact k hφψ_ex hψ_surj
  exact ⟨φk, ψk, hφk_inj, hφψk_ex, hψk_surj⟩

omit [CharZero K] in
/-- Additivity of the reduction class at `k` along a short exact sequence, given lattices
in the outer terms and intertwining maps from the chosen lattice in the middle term that
are exact over `O`. -/
private theorem fdRepReductionK0_shortExact_of_latticeMaps
    (hπ_surj : Function.Surjective (algebraMap O k))
    (hπ_ker : RingHom.ker (algebraMap O k) = IsLocalRing.maximalIdeal O)
    {S : ShortComplex (FDRep K G)} :
    letI := Module.restrictScalars O K S.X₁
    letI := IsScalarTower.restrictScalars O K S.X₁
    letI := Module.restrictScalars O K S.X₂
    letI := IsScalarTower.restrictScalars O K S.X₂
    letI := Module.restrictScalars O K S.X₃
    letI := IsScalarTower.restrictScalars O K S.X₃
    ∀ (L₁ : Subrepresentation (Representation.restrictScalars O S.X₁.ρ))
      (L₃ : Subrepresentation (Representation.restrictScalars O S.X₃.ρ))
      (_e₁ : (Representation.baseChange K L₁.toRepresentation).Equiv S.X₁.ρ)
      (_e₃ : (Representation.baseChange K L₃.toRepresentation).Equiv S.X₃.ρ)
      (φ : Representation.IntertwiningMap L₁.toRepresentation
        (Representation.stableLattice (O := O) (K := K) (G := G) S.X₂.ρ).toRepresentation)
      (ψ : Representation.IntertwiningMap
        (Representation.stableLattice (O := O) (K := K) (G := G) S.X₂.ρ).toRepresentation
        L₃.toRepresentation)
      (_hφ_inj : Function.Injective φ) (_hφψ_ex : Function.Exact φ ψ)
      (_hψ_surj : Function.Surjective ψ)
      [Module.Finite O L₁.toSubmodule] [Module.Finite O L₃.toSubmodule]
      [Module.Free O L₃.toSubmodule]
      [Module.IsTorsionFree O L₁.toSubmodule] [Module.IsTorsionFree O L₃.toSubmodule],
      FDRep.reductionK0 (k := k) (O := O) (K := K) (G := G) S.X₂ =
        FDRep.reductionK0 (k := k) (O := O) (K := K) (G := G) S.X₁ +
          FDRep.reductionK0 (k := k) (O := O) (K := K) (G := G) S.X₃ := by
  intro L₁ L₃ e₁ e₃ φ ψ hφ_inj hφψ_ex hψ_surj _ _ _ _ _
  let := Module.restrictScalars O K S.X₁
  let := IsScalarTower.restrictScalars O K S.X₁
  let := Module.restrictScalars O K S.X₂
  let := IsScalarTower.restrictScalars O K S.X₂
  let := Module.restrictScalars O K S.X₃
  let := IsScalarTower.restrictScalars O K S.X₃
  let L₂ := Representation.stableLattice (O := O) (K := K) (G := G) S.X₂.ρ
  have : Module.Finite O L₂.toSubmodule := Submodule.IsLattice.finite K _
  -- Since `L₃` is free over `O`, the reduced sequence of lattices is exact.
  obtain ⟨φk, ψk, hφk_inj, hφψk_ex, hψk_surj⟩ :=
    fdRepReductionK0_baseChange_exact_of_exact (k := k) φ ψ hφ_inj hφψ_ex hψ_surj
  let _ : Module.Finite k[G] (Representation.baseChange k L₁.toRepresentation).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let _ : Module.Finite k[G] (Representation.baseChange k L₂.toRepresentation).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let _ : Module.Finite k[G] (Representation.baseChange k L₃.toRepresentation).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  have hX₂ : FDRep.reductionK0 (k := k) (O := O) (K := K) (G := G) S.X₂ =
      TauCeti.reductionK0 k L₂.toRepresentation := rfl
  -- First rewrite all three reduction classes to the classes of the base-changed lattices.
  rw [FDRep.reductionK0_eq_of_equiv hπ_surj hπ_ker S.X₁ L₁.toRepresentation e₁,
    FDRep.reductionK0_eq_of_equiv hπ_surj hπ_ker S.X₃ L₃.toRepresentation e₃,
    hX₂, exactK0_of_asModuleFG_baseChange, exactK0_of_asModuleFG_baseChange,
    reductionK0_def, reductionK0_def, reductionK0_def]
  -- Then split the class of the middle lattice along the exact reduced sequence. The module
  -- types `M`, `N` and `P` must be given explicitly in these three steps: they are the
  -- base-changed lattice modules, and the `ExactK0.of` classes in the goal do not determine
  -- them, since `reductionK0` is only unfolded to an `ExactK0.of` of an `asModule` above.
  rw [exactK0_of_eq_range_add_range k[G]
      (M := (Representation.baseChange k L₁.toRepresentation).asModule)
      (N := (Representation.baseChange k L₂.toRepresentation).asModule)
      (P := (Representation.baseChange k L₃.toRepresentation).asModule) hφψk_ex,
    exactK0_of_range_of_injective k[G]
      (M := (Representation.baseChange k L₁.toRepresentation).asModule)
      (N := (Representation.baseChange k L₂.toRepresentation).asModule) hφk_inj,
    exactK0_of_range_of_surjective k[G]
      (M := (Representation.baseChange k L₂.toRepresentation).asModule)
      (N := (Representation.baseChange k L₃.toRepresentation).asModule) hψk_surj]

omit [CharZero K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
    [Finite G] in
/-- The intertwining maps over `O` induced by a short exact sequence of
finite-dimensional representations over `K`: the maps of the sequence, read over `O`
by restriction of scalars, are injective and exact as a pair, and their underlying
linear maps are the scalar restrictions of the maps of the sequence. -/
private theorem fdRepReductionK0_intertwiningMaps_of_shortExact
    {S : ShortComplex (FDRep K G)} (hS : S.ShortExact) :
    letI := Module.restrictScalars O K S.X₁
    letI := IsScalarTower.restrictScalars O K S.X₁
    letI := Module.restrictScalars O K S.X₂
    letI := IsScalarTower.restrictScalars O K S.X₂
    letI := Module.restrictScalars O K S.X₃
    letI := IsScalarTower.restrictScalars O K S.X₃
    ∃ (fI : Representation.IntertwiningMap (Representation.restrictScalars O S.X₁.ρ)
        (Representation.restrictScalars O S.X₂.ρ))
      (gI : Representation.IntertwiningMap (Representation.restrictScalars O S.X₂.ρ)
        (Representation.restrictScalars O S.X₃.ρ)),
      fI.toLinearMap = (S.f.hom.hom.hom : S.X₁ →ₗ[K] S.X₂).restrictScalars O ∧
        gI.toLinearMap = (S.g.hom.hom.hom : S.X₂ →ₗ[K] S.X₃).restrictScalars O ∧
        Function.Injective fI ∧ Function.Exact fI gI ∧
        Function.Injective (S.f.hom.hom.hom : S.X₁ →ₗ[K] S.X₂) ∧
        Function.Surjective (S.g.hom.hom.hom : S.X₂ →ₗ[K] S.X₃) := by
  let Fforget : FDRep K G ⥤ ModuleCat.{u} K :=
    Action.forget (FGModuleCat K) G ⋙ forget₂ (FGModuleCat K) (ModuleCat K)
  have hmod := hS.map_of_exact Fforget
  let fK : S.X₁ →ₗ[K] S.X₂ := S.f.hom.hom.hom
  let gK : S.X₂ →ₗ[K] S.X₃ := S.g.hom.hom.hom
  have hf_inj : Function.Injective fK := hmod.moduleCat_injective_f
  have hg_surj : Function.Surjective gK := hmod.moduleCat_surjective_g
  have hfg_ex : Function.Exact fK gK :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hmod.exact
  have hf_comm (γ : G) (v : S.X₁) : fK (S.X₁.ρ γ v) = S.X₂.ρ γ (fK v) :=
    LinearMap.congr_fun (FDRep.hom_hom_hom_comm S.f γ) v
  have hg_comm (γ : G) (v : S.X₂) : gK (S.X₂.ρ γ v) = S.X₃.ρ γ (gK v) :=
    LinearMap.congr_fun (FDRep.hom_hom_hom_comm S.g γ) v
  let := Module.restrictScalars O K S.X₁
  let := IsScalarTower.restrictScalars O K S.X₁
  let := Module.restrictScalars O K S.X₂
  let := IsScalarTower.restrictScalars O K S.X₂
  let := Module.restrictScalars O K S.X₃
  let := IsScalarTower.restrictScalars O K S.X₃
  let fI : Representation.IntertwiningMap (Representation.restrictScalars O S.X₁.ρ)
      (Representation.restrictScalars O S.X₂.ρ) :=
    Representation.IntertwiningMap.restrictScalars (S := O) fK hf_comm
  let gI : Representation.IntertwiningMap (Representation.restrictScalars O S.X₂.ρ)
      (Representation.restrictScalars O S.X₃.ρ) :=
    Representation.IntertwiningMap.restrictScalars (S := O) gK hg_comm
  have hfI_apply (v : S.X₁) : fI v = fK v :=
    Representation.IntertwiningMap.restrictScalars_apply_coe fK hf_comm v
  have hgI_apply (v : S.X₂) : gI v = gK v :=
    Representation.IntertwiningMap.restrictScalars_apply_coe gK hg_comm v
  have hfI_toLinearMap : fI.toLinearMap = fK.restrictScalars O :=
    Representation.IntertwiningMap.restrictScalars_toLinearMap fK hf_comm
  have hgI_toLinearMap : gI.toLinearMap = gK.restrictScalars O :=
    Representation.IntertwiningMap.restrictScalars_toLinearMap gK hg_comm
  have hf_inj' : Function.Injective fI := fun a b h => hf_inj (by
    rw [hfI_apply, hfI_apply] at h; exact h)
  have hfg_ex' : Function.Exact fI gI := by
    intro x
    have hfun : (fI : S.X₁ → S.X₂) = (fK : S.X₁ → S.X₂) := funext hfI_apply
    simp only [hgI_apply]
    rw [hfun]
    exact hfg_ex x
  exact ⟨fI, gI, hfI_toLinearMap, hgI_toLinearMap, hf_inj', hfg_ex', hf_inj, hg_surj⟩

omit [CharZero K] in
/-- The lattice data for additivity along a short exact sequence: pulling the chosen
stable lattice in the middle term back along `S.f` and pushing it forward along `S.g`
gives lattices in the outer terms joined to it by an exact pair of intertwining maps. -/
private theorem fdRepReductionK0_exists_latticeMaps {S : ShortComplex (FDRep K G)}
    (hS : S.ShortExact) :
    letI := Module.restrictScalars O K S.X₁
    letI := IsScalarTower.restrictScalars O K S.X₁
    letI := Module.restrictScalars O K S.X₂
    letI := IsScalarTower.restrictScalars O K S.X₂
    letI := Module.restrictScalars O K S.X₃
    letI := IsScalarTower.restrictScalars O K S.X₃
    ∃ (L₁ : Subrepresentation (Representation.restrictScalars O S.X₁.ρ))
      (L₃ : Subrepresentation (Representation.restrictScalars O S.X₃.ρ))
      (φ : Representation.IntertwiningMap L₁.toRepresentation
        (Representation.stableLattice (O := O) (K := K) (G := G) S.X₂.ρ).toRepresentation)
      (ψ : Representation.IntertwiningMap
        (Representation.stableLattice (O := O) (K := K) (G := G) S.X₂.ρ).toRepresentation
        L₃.toRepresentation),
      Module.Finite O L₁.toSubmodule ∧ Module.Finite O L₃.toSubmodule ∧
        Module.Free O L₃.toSubmodule ∧
        Module.IsTorsionFree O L₁.toSubmodule ∧ Module.IsTorsionFree O L₃.toSubmodule ∧
        Function.Injective φ ∧ Function.Exact φ ψ ∧ Function.Surjective ψ ∧
        Nonempty ((Representation.baseChange K L₁.toRepresentation).Equiv S.X₁.ρ) ∧
        Nonempty ((Representation.baseChange K L₃.toRepresentation).Equiv S.X₃.ρ) := by
  obtain ⟨fI, gI, hfI_toLinearMap, hgI_toLinearMap, hf_inj', hfg_ex', hf_inj, hg_surj⟩ :=
    fdRepReductionK0_intertwiningMaps_of_shortExact (O := O) (K := K) (G := G) hS
  let := Module.restrictScalars O K S.X₁
  let := IsScalarTower.restrictScalars O K S.X₁
  let := Module.restrictScalars O K S.X₂
  let := IsScalarTower.restrictScalars O K S.X₂
  let := Module.restrictScalars O K S.X₃
  let := IsScalarTower.restrictScalars O K S.X₃
  let L₂ := Representation.stableLattice (O := O) (K := K) (G := G) S.X₂.ρ
  have : L₂.toSubmodule.IsFullLattice K := Representation.stableLattice_isFullLattice _
  have : Module.Finite O L₂.toSubmodule := Submodule.IsLattice.finite K _
  have : Module.Free O L₂.toSubmodule := Submodule.IsLattice.free K _
  let L₁ := L₂.comap fI
  let L₃ := L₂.map gI
  have hfull₁ : L₁.toSubmodule.IsFullLattice K := by
    rw [Subrepresentation.toSubmodule_comap, hfI_toLinearMap]
    exact Submodule.isFullLattice_comap L₂.toSubmodule _ hf_inj
  have hfull₃ : L₃.toSubmodule.IsFullLattice K := by
    rw [Subrepresentation.toSubmodule_map, hgI_toLinearMap]
    exact Submodule.isFullLattice_map L₂.toSubmodule _ hg_surj
  have : L₁.toSubmodule.IsFullLattice K := hfull₁
  have : L₃.toSubmodule.IsFullLattice K := hfull₃
  have : Module.IsTorsionFree O S.X₁ := Module.IsTorsionFree.trans_faithfulSMul O K S.X₁
  have : Module.IsTorsionFree O S.X₃ := Module.IsTorsionFree.trans_faithfulSMul O K S.X₃
  have : Module.Finite O L₁.toSubmodule := Submodule.IsLattice.finite K L₁.toSubmodule
  have : Module.Finite O L₃.toSubmodule := Submodule.IsLattice.finite K L₃.toSubmodule
  have : Module.Free O L₁.toSubmodule := Module.free_of_finite_type_torsion_free'
  have : Module.Free O L₃.toSubmodule := Module.free_of_finite_type_torsion_free'
  obtain ⟨φ, ψ, hφ_inj, hφψ_ex, hψ_surj⟩ :=
    Subrepresentation.exists_intertwiningMap_comap_map_exact fI gI hf_inj' hfg_ex' L₂
  exact ⟨L₁, L₃, φ, ψ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hφ_inj, hφψ_ex, hψ_surj, ⟨L₁.rationalizationEquiv⟩,
    ⟨L₃.rationalizationEquiv⟩⟩

omit [CharZero K] in
/-- **The reduction class at `k` is additive along short exact sequences** of
finite-dimensional representations over `K`: if the structure map `O → k` is surjective
with kernel the maximal ideal of `O`, the reduction class of the middle term of a short
exact sequence is the sum of the reduction classes of the outer terms. -/
theorem _root_.FDRep.reductionK0_X₂_eq_add_of_shortExact
    (hπ_surj : Function.Surjective (algebraMap O k))
    (hπ_ker : RingHom.ker (algebraMap O k) = IsLocalRing.maximalIdeal O)
    {S : ShortComplex (FDRep K G)} (hS : S.ShortExact) :
    FDRep.reductionK0 (k := k) (O := O) (K := K) (G := G) S.X₂ =
      FDRep.reductionK0 (k := k) (O := O) (K := K) (G := G) S.X₁ +
        FDRep.reductionK0 (k := k) (O := O) (K := K) (G := G) S.X₃ := by
  let := Module.restrictScalars O K S.X₁
  let := IsScalarTower.restrictScalars O K S.X₁
  let := Module.restrictScalars O K S.X₂
  let := IsScalarTower.restrictScalars O K S.X₂
  let := Module.restrictScalars O K S.X₃
  let := IsScalarTower.restrictScalars O K S.X₃
  obtain ⟨L₁, L₃, φ, ψ, hfin₁, hfin₃, hfree₃, htf₁, htf₃, hφ_inj, hφψ_ex, hψ_surj,
    ⟨e₁⟩, ⟨e₃⟩⟩ := fdRepReductionK0_exists_latticeMaps (O := O) (K := K) (G := G) hS
  have : Module.Finite O L₁.toSubmodule := hfin₁
  have : Module.Finite O L₃.toSubmodule := hfin₃
  have : Module.Free O L₃.toSubmodule := hfree₃
  have : Module.IsTorsionFree O L₁.toSubmodule := htf₁
  have : Module.IsTorsionFree O L₃.toSubmodule := htf₃
  exact fdRepReductionK0_shortExact_of_latticeMaps hπ_surj hπ_ker L₁ L₃ e₁ e₃ φ ψ
    hφ_inj hφψ_ex hψ_surj

end ReductionClass

section WithGroup

variable {G : Type u} [Group G] [Finite G]

/-! ### The decomposition map -/

omit [CharZero K] in
/-- Reduction of stable lattices is additive on conflations of finite-dimensional
representations over `K`, at a general residue ring `k` whose structure map from `O` is
surjective with kernel the maximal ideal of `O`: the reduction class of the middle term
is the sum of the reduction classes of the outer terms. The proof pulls a stable lattice
in the middle term back and pushes it forward along the sequence
(`FDRep.reductionK0_X₂_eq_add_of_shortExact`), so no characteristic hypothesis on `K`
is needed. -/
theorem _root_.FDRep.reductionK0_X₂_eq_add_of_conflation
    (hπ_surj : Function.Surjective (algebraMap O k))
    (hπ_ker : RingHom.ker (algebraMap O k) = IsLocalRing.maximalIdeal O)
    {S : ShortComplex (FDRep K G)}
    (hS : (ExactStructure.abelian (FDRep K G)).Conflation S) :
    FDRep.reductionK0 (k := k) (O := O) (K := K) (G := G) S.X₂ =
      FDRep.reductionK0 (k := k) (O := O) (K := K) (G := G) S.X₁ +
        FDRep.reductionK0 (k := k) (O := O) (K := K) (G := G) S.X₃ :=
  FDRep.reductionK0_X₂_eq_add_of_shortExact hπ_surj hπ_ker
    ((ExactStructure.abelian_conflation _).mp hS)

/-- **The decomposition map** `G₀(K[G]) →+ G₀(k[G])`: the class of a finite-dimensional
representation of `G` over `K` is sent to the class in `G₀(k[G])` of the reduction of any
`G`-stable full `O`-lattice in it. -/
noncomputable def decompositionMap :
    ExactK0 (finiteModulesExactStructure K[G]) →+
      ExactK0 (finiteModulesExactStructure (IsLocalRing.ResidueField O)[G]) :=
  liftFDRepK0 FDRep.reductionK0
    (fun {S} hS ↦ FDRep.reductionK0_X₂_eq_add_of_conflation
      IsLocalRing.residue_surjective IsLocalRing.ker_residue
      ((ExactStructure.abelian_conflation S).mpr hS))

omit [CharZero K] in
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

omit [CharZero K] in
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
  rw [hLHS, fdRepK0RingEquiv_of, decompositionMap_of_fdRep,
    FDRep.reductionK0_eq_of_isFullLattice (FDRep.ofShrink ρ)
      (Representation.stableLattice (O := O) (K := K) (G := G) (FDRep.ofShrink ρ).ρ)]
  exact reductionK0_eq_of_equiv_of_isFullLattice
    (Representation.stableLattice (O := O) (K := K) (G := G) (FDRep.ofShrink ρ).ρ) L
    (FDRep.ofShrinkEquiv ρ)

end WithGroup

end TauCeti
