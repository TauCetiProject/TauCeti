/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Jacobson.Radical
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RingTheory.KrullSchmidt.Indecomposable
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Module.Projective.Reduction.Lift
import TauCeti.Algebra.Module.ProjectiveCover.Existence
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.Jacobson
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RingTheory.Ideal.Operations

/-!
# Projective modules over `O[G]` and their reductions

Let `O` be a complete discrete valuation ring with residue field `k` and let `G` be a finite group.
Reduction of coefficients `O[G] → k[G]` is a surjection with kernel `ϖ O[G]` for a uniformizer
`ϖ`, and `O[G]` is a finite `O`-module, so the general theory of lifting projective modules along
a reduction (`TauCeti/Algebra/Module/Projective/Reduction/Lift.lean`) applies:

* a finitely generated projective `O[G]`-module is indecomposable exactly when its reduction is
  (`TauCeti.isIndecomposableModule_iff_of_reduction_residue`);
* every finitely generated projective `k[G]`-module is the reduction of a finitely generated
  projective `O[G]`-module (`TauCeti.exists_projective_reduction_residue_of_projective`);
* two finitely generated projective `O[G]`-modules with the same reduction are isomorphic
  (`TauCeti.nonempty_linearEquiv_of_reduction_residue`). This only needs `O` to be a local ring:
  the kernel of reduction lies in the Jacobson radical of `O[G]`
  (`TauCeti.MonoidAlgebra.ker_mapRingHom_le_jacobson`).

So the projective indecomposable `O[G]`-modules correspond to the projective indecomposable
`k[G]`-modules, and hence, as `k[G]` is a finite-dimensional algebra, to the simple
`k[G]`-modules.

For `O = ℤ₂` and `G = C₂`, the regular module `ℤ₂[C₂]` is projective indecomposable, with
reduction `𝔽₂[C₂]`, the projective cover of the trivial module.

## Main results

* `TauCeti.isIndecomposableModule_iff_of_reduction_residue`,
  `TauCeti.exists_projective_reduction_residue_of_projective` and
  `TauCeti.nonempty_linearEquiv_of_reduction_residue`: the reduction correspondence for
  `A = O[G]` and `B = k[G]`.
* `TauCeti.baseChangeEquivOfReduction`: a lattice whose reduction map onto `T` is surjective
  with kernel `ϖ X` has base change `k ⊗_O X` equivalent to `T` as a representation, and
  `TauCeti.baseChangeEquivOfReduction_tmul`: the equivalence sends `a ⊗ x` to `a • f x`.
  The underlying bijectivity is `TauCeti.liftBaseChange_reductionLinearMap_bijective`.
* `TauCeti.exists_projective_reduction_residue_span_irreducible_of_projective`:
  `TauCeti.exists_projective_reduction_residue_of_projective` with the kernel of the reduction map
  written as `ϖ X` for a uniformizer `ϖ`.
* `TauCeti.exists_representation_projective_nonempty_equiv_baseChange_ofModule'`: every finitely
  generated projective `k[G]`-module is the reduction of a projective representation of `G` on an
  `O`-lattice.
* `TauCeti.exists_representation_projective_isProjectiveCover`: every finitely generated
  `k[G]`-module has a projective cover that is the reduction of such a representation.
* `Representation.nonempty_equiv_baseChange_residueField_iff_of_projective`: over any local ring,
  projective representations are equivalent if and only if their reductions are.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Propositions 9.4.3 and 9.4.5.
* C. W. Curtis, I. Reiner, *Methods of Representation Theory, Vol. I*, §6.
-/

public section

namespace TauCeti

section LocalRing

variable {O G : Type*} [CommRing O] [IsLocalRing O] [Monoid G] [Finite G]

variable {P : Type*} [AddCommGroup P] [Module (MonoidAlgebra O G) P]
  [IsCoatomic (Submodule (MonoidAlgebra O G) P)] [Module.Projective (MonoidAlgebra O G) P]
  {Y : Type*} [AddCommGroup Y] [Module (MonoidAlgebra (IsLocalRing.ResidueField O) G) Y]

/-- **Lifts to `O[G]` are unique.** For a local ring `O` with residue field `k` and a finite group
`G`, two projective `O[G]`-modules with coatomic submodule lattices (for instance finitely
generated ones) and the same reduction `Y` are isomorphic. -/
theorem nonempty_linearEquiv_of_reduction_residue {Q : Type*} [AddCommGroup Q]
    [Module (MonoidAlgebra O G) Q] [IsCoatomic (Submodule (MonoidAlgebra O G) Q)]
    [Module.Projective (MonoidAlgebra O G) Q]
    {f : P →ₛₗ[MonoidAlgebra.mapRingHom G (IsLocalRing.residue O)] Y} (hf : Function.Surjective f)
    (hfker : ∀ x, f x = 0 ↔ x ∈ RingHom.ker (MonoidAlgebra.mapRingHom G (IsLocalRing.residue O)) •
      (⊤ : Submodule (MonoidAlgebra O G) P))
    {g : Q →ₛₗ[MonoidAlgebra.mapRingHom G (IsLocalRing.residue O)] Y} (hg : Function.Surjective g)
    (hgker : ∀ x, g x = 0 ↔ x ∈ RingHom.ker (MonoidAlgebra.mapRingHom G (IsLocalRing.residue O)) •
      (⊤ : Submodule (MonoidAlgebra O G) Q)) :
    Nonempty (P ≃ₗ[MonoidAlgebra O G] Q) :=
  nonempty_linearEquiv_of_reduction hf hfker (MonoidAlgebra.ker_mapRingHom_le_jacobson
    (IsLocalRing.ker_residue.trans (IsLocalRing.ringJacobson_eq_maximalIdeal O).symm).le) hg hgker

end LocalRing

section GroupAlgebra

variable {O G : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Monoid G] [Finite G]

omit [Finite G] in
/-- A uniformizer `ϖ` of `O`: `O` is `ϖ`-adically complete and the kernel of reduction
`O[G] → k[G]` is generated by `ϖ`. -/
private theorem exists_uniformizer : ∃ ϖ : O, IsAdicComplete (Ideal.span {ϖ}) O ∧
    RingHom.ker (MonoidAlgebra.mapRingHom G (IsLocalRing.residue O)) =
      Ideal.span {algebraMap O (MonoidAlgebra O G) ϖ} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine ⟨ϖ, hϖ.maximalIdeal_eq ▸ inferInstance, MonoidAlgebra.ker_mapRingHom_eq_span_algebraMap ?_⟩
  rw [IsLocalRing.ker_residue, hϖ.maximalIdeal_eq]

variable {P : Type*} [AddCommGroup P] [Module (MonoidAlgebra O G) P]
  [Module.Finite (MonoidAlgebra O G) P] [Module.Projective (MonoidAlgebra O G) P]
  {Y : Type*} [AddCommGroup Y] [Module (MonoidAlgebra (IsLocalRing.ResidueField O) G) Y]

/-- **Projective indecomposable `O[G]`-modules reduce to projective indecomposable
`k[G]`-modules.** For a complete discrete valuation ring `O` with residue field `k` and a finite
group `G`, a finitely generated projective `O[G]`-module `P` is indecomposable exactly when its
reduction `Y ≅ P ⧸ m P`, a projective `k[G]`-module, is indecomposable. -/
theorem isIndecomposableModule_iff_of_reduction_residue
    {f : P →ₛₗ[MonoidAlgebra.mapRingHom G (IsLocalRing.residue O)] Y} (hf : Function.Surjective f)
    (hfker : ∀ x, f x = 0 ↔ x ∈ RingHom.ker (MonoidAlgebra.mapRingHom G (IsLocalRing.residue O)) •
      (⊤ : Submodule (MonoidAlgebra O G) P)) :
    IsIndecomposableModule (MonoidAlgebra O G) P ↔
      IsIndecomposableModule (MonoidAlgebra (IsLocalRing.ResidueField O) G) Y := by
  obtain ⟨ϖ, _, hker⟩ := exists_uniformizer (O := O) (G := G)
  exact isIndecomposableModule_iff_of_reduction
    (MonoidAlgebra.map_surjective _ IsLocalRing.residue_surjective) hf hfker ϖ hker

omit [Module.Finite (MonoidAlgebra O G) P] [Module.Projective (MonoidAlgebra O G) P] in
/-- **Projective `k[G]`-modules lift to `O[G]`.** For a complete discrete valuation ring `O` with
residue field `k` and a finite group `G`, every finitely generated projective `k[G]`-module is the
reduction of a finitely generated projective `O[G]`-module, indecomposable when the `k[G]`-module
is (`TauCeti.isIndecomposableModule_iff_of_reduction_residue`). -/
theorem exists_projective_reduction_residue_of_projective
    [Module.Finite (MonoidAlgebra (IsLocalRing.ResidueField O) G) Y]
    [Module.Projective (MonoidAlgebra (IsLocalRing.ResidueField O) G) Y] :
    ∃ (n : ℕ) (X : Submodule (MonoidAlgebra O G) (Fin n → MonoidAlgebra O G)),
      Module.Finite (MonoidAlgebra O G) X ∧ Module.Projective (MonoidAlgebra O G) X ∧
      ∃ f : X →ₛₗ[MonoidAlgebra.mapRingHom G (IsLocalRing.residue O)] Y,
        Function.Surjective f ∧ ∀ x, f x = 0 ↔
          x ∈ RingHom.ker (MonoidAlgebra.mapRingHom G (IsLocalRing.residue O)) •
            (⊤ : Submodule (MonoidAlgebra O G) X) := by
  obtain ⟨ϖ, _, hker⟩ := exists_uniformizer (O := O) (G := G)
  exact exists_projective_reduction_of_projective
    (MonoidAlgebra.map_surjective _ IsLocalRing.residue_surjective) ϖ hker

end GroupAlgebra

section Reduction

open scoped _root_.MonoidAlgebra

variable {O : Type*} [CommRing O] [IsLocalRing O] {H : Type*} [Monoid H]
  {X : Type*} [AddCommGroup X] [Module O X] [Module O[H] X] [IsScalarTower O O[H] X]
  {T : Type*} [AddCommGroup T] [Module (IsLocalRing.ResidueField O) T]
  [Module (IsLocalRing.ResidueField O)[H] T]
  [IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[H] T]
  (f : X →ₛₗ[MonoidAlgebra.mapRingHom H (IsLocalRing.residue O)] T)

/-- The `O`-linear map underlying a reduction map `f`: the same function as `f`, read as an
`O`-linear map for the `O`-module structure on `T` obtained by restricting scalars along
`O →+* ResidueField O`. Its evaluation is recorded by `TauCeti.reductionLinearMap_apply`. -/
def reductionLinearMap [instM : Module O T]
    [instT : IsScalarTower O (IsLocalRing.ResidueField O) T] :
    X →ₗ[O] T where
  toFun := f
  map_add' := map_add f
  map_smul' r x := by
    rw [RingHom.id_apply,
      ← IsScalarTower.algebraMap_smul (A := IsLocalRing.ResidueField O) r (f x),
      IsLocalRing.ResidueField.algebraMap_eq]
    exact f.map_smul_of_mapRingHom r x

/-- The `O`-linear map `TauCeti.reductionLinearMap f` underlying a reduction map agrees
with `f` on every element. -/
@[simp]
theorem reductionLinearMap_apply [instM : Module O T]
    [instT : IsScalarTower O (IsLocalRing.ResidueField O) T] (x : X) :
    reductionLinearMap f x = f x := by
  rfl

variable {f} {ϖ : O} (hf : Function.Surjective f)
  (hfker : ∀ x, f x = 0 ↔ x ∈ Ideal.span {ϖ} • (⊤ : Submodule O X))

include hf hfker in
/-- The base-change map of the reduction map `f` is bijective: it is surjective because
`f` is, and its kernel is zero because an element mapping to zero lies in `ϖ X`, whose
image in the residue field vanishes. -/
theorem liftBaseChange_reductionLinearMap_bijective [instM : Module O T]
    [instT : IsScalarTower O (IsLocalRing.ResidueField O) T]
    (hϖ : ϖ ∈ IsLocalRing.maximalIdeal O) :
    Function.Bijective ((reductionLinearMap f).liftBaseChange
      (IsLocalRing.ResidueField O)) :=
  ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ by
      obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective _ _ _ IsLocalRing.residue_surjective z
      rw [TensorProduct.mk_apply, LinearMap.liftBaseChange_tmul, one_smul] at hz
      obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton_smul_top_iff.mp ((hfker x).mp hz)
      rw [TensorProduct.mk_apply, ← TensorProduct.smul_tmul]
      simp [Algebra.smul_def, (IsLocalRing.residue_eq_zero_iff ϖ).mpr hϖ],
    fun t ↦ by
      obtain ⟨x, rfl⟩ := hf t
      exact ⟨1 ⊗ₜ x, by
        rw [LinearMap.liftBaseChange_tmul, one_smul]
        exact reductionLinearMap_apply f x⟩⟩

include hf hfker in
/-- **The reduction of the lattice is `T`.** The base change `k ⊗_O X` of the representation read
off `X` is equivalent to the representation read off `T`, through the map
`a ⊗ x ↦ a • f x`. -/
noncomputable def baseChangeEquivOfReduction [instM : Module O T]
    [instT : IsScalarTower O (IsLocalRing.ResidueField O) T]
    (hϖ : ϖ ∈ IsLocalRing.maximalIdeal O) :
    (Representation.baseChange (IsLocalRing.ResidueField O)
      (Representation.ofModule' (k := O) (G := H) X)).Equiv
      (Representation.ofModule' (k := IsLocalRing.ResidueField O) (G := H) T) :=
  have hfO := (LinearMap.isIntertwiningMap_liftBaseChange_iff
    (Representation.ofModule' (k := O) (G := H) X)
    (Representation.ofModule' (k := IsLocalRing.ResidueField O) (G := H) T)
    (reductionLinearMap (instM := instM) (instT := instT) f)).mpr
    fun g x ↦ LinearMap.map_single_one_smul f g x
  .mk (LinearEquiv.ofBijective ((reductionLinearMap (instM := instM) (instT := instT)
        f).liftBaseChange _)
      (liftBaseChange_reductionLinearMap_bijective hf hfker hϖ))
    fun g ↦ LinearMap.ext (hfO.isIntertwining g)

/-- The reduction equivalence `TauCeti.baseChangeEquivOfReduction` sends a pure tensor
`a ⊗ x` to `a • f x`. -/
@[simp]
theorem baseChangeEquivOfReduction_tmul [instM : Module O T]
    [instT : IsScalarTower O (IsLocalRing.ResidueField O) T]
    (hϖ : ϖ ∈ IsLocalRing.maximalIdeal O)
    (a : IsLocalRing.ResidueField O) (x : X) :
    baseChangeEquivOfReduction hf hfker hϖ (a ⊗ₜ[O] x) = a • f x := by
  simp [baseChangeEquivOfReduction, LinearEquiv.ofBijective_apply]

include hfker in
/-- An `H`-stable submodule of a lattice `X` whose reduction `X ⧸ ϖ X ≃ T` is simple reduces to
`0` or to all of `T`: it is contained in `ϖ X`, or together with `ϖ X` it spans `X`. -/
theorem le_or_sup_eq_top_of_reduction [IsSimpleModule (IsLocalRing.ResidueField O)[H] T]
    (L : Submodule O X)
    (hL : ∀ g, ∀ x ∈ L, Representation.ofModule' (k := O) (G := H) X g x ∈ L) :
    L ≤ Ideal.span {ϖ} • ⊤ ∨ L ⊔ Ideal.span {ϖ} • ⊤ = ⊤ := by
  -- The image of `L` is a subrepresentation of `T`. Its underlying submodule is a
  -- `ResidueField O`-submodule, so it cannot be formed as `Submodule.map` along the
  -- `O`-linear `TauCeti.reductionLinearMap f` (which would give an `O`-submodule); its
  -- membership is instead recorded by the explicit lemmas `mem_M` and `of_mem_M` below.
  let M : Subrepresentation
      (Representation.ofModule' (k := IsLocalRing.ResidueField O) (G := H) T) :=
    { toSubmodule :=
        { carrier := f '' L
          add_mem' := by
            rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
            exact ⟨x + y, L.add_mem hx hy, map_add f x y⟩
          zero_mem' := ⟨0, L.zero_mem, map_zero f⟩
          smul_mem' := by
            rintro a _ ⟨x, hx, rfl⟩
            obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective a
            exact ⟨r • x, L.smul_mem r hx, f.map_smul_of_mapRingHom r x⟩ }
      apply_mem_toSubmodule := by
        rintro g _ ⟨x, hx, rfl⟩
        exact ⟨_, hL g x hx, LinearMap.map_single_one_smul f g x⟩ }
  have mem_M {x : X} (hx : x ∈ L) : f x ∈ M := ⟨x, hx, rfl⟩
  have of_mem_M {y : T} (hy : y ∈ M) : ∃ l ∈ L, f l = y := hy
  have hT := (TauCeti.Representation.isIrreducible_ofModule'_iff
    (k := IsLocalRing.ResidueField O) (G := H) T).mpr inferInstance
  rcases hT.eq_bot_or_eq_top M with h0 | h1
  · refine Or.inl fun x hx ↦ (hfker x).mp ?_
    have hxM : f x ∈ M := mem_M hx
    rw [h0] at hxM
    exact Subrepresentation.mem_bot.mp hxM
  · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
    have hxM : f x ∈ M := by
      rw [h1]
      exact Subrepresentation.mem_top
    obtain ⟨l, hl, hlx⟩ := of_mem_M hxM
    exact Submodule.mem_sup.mpr ⟨l, hl, x - l,
      (hfker _).mp (by rw [map_sub, hlx, sub_self]), add_sub_cancel l x⟩

end Reduction

section Lattice

open scoped _root_.MonoidAlgebra

variable {O G : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Monoid G] [Finite G]

/-- **A projective `k[G]`-module is the reduction of a projective lattice.** For a complete
discrete valuation ring `O` with residue field `k` and a finite group `G`, every finitely generated
projective `k[G]`-module `Y` is `X ⧸ ϖ X` for a uniformizer `ϖ` and an `O[G]`-submodule `X` of
`O[G]ⁿ` that is projective over `O[G]` and finite over `O`: there is a surjective semilinear map
`f : X → Y` whose kernel is `ϖ X`. This is
`TauCeti.exists_projective_reduction_residue_of_projective` with the kernel written through a
uniformizer, the form taken by `TauCeti.baseChangeEquivOfReduction`. -/
theorem exists_projective_reduction_residue_span_irreducible_of_projective
    (Y : Type*) [AddCommGroup Y] [Module (IsLocalRing.ResidueField O)[G] Y]
    [Module.Finite (IsLocalRing.ResidueField O)[G] Y]
    [Module.Projective (IsLocalRing.ResidueField O)[G] Y] :
    ∃ ϖ : O, Irreducible ϖ ∧ ∃ (n : ℕ) (X : Submodule O[G] (Fin n → O[G])),
      Module.Finite O X ∧ Module.Projective O[G] X ∧
      ∃ f : X →ₛₗ[MonoidAlgebra.mapRingHom G (IsLocalRing.residue O)] Y,
        Function.Surjective f ∧ ∀ x, f x = 0 ↔ x ∈ Ideal.span {ϖ} • (⊤ : Submodule O X) := by
  obtain ⟨n, X, _, hXp, f, hf, hfker⟩ :=
    exists_projective_reduction_residue_of_projective (O := O) (G := G) (Y := Y)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine ⟨ϖ, hϖ, n, X, .trans O[G] X, hXp, f, hf, fun x ↦ ?_⟩
  rw [hfker, MonoidAlgebra.ker_mapRingHom_eq_span_algebraMap
      (by rw [IsLocalRing.ker_residue, hϖ.maximalIdeal_eq]),
    Submodule.mem_span_algebraMap_smul_iff, Submodule.mem_span_singleton_smul_top_iff]
  simp

/-- **Projective `k[G]`-modules lift to `O`-lattices.** For a complete discrete valuation ring `O`
with residue field `k` and a finite group `G`, every finitely generated projective `k[G]`-module
`Y` is the reduction `k ⊗_O W` of a representation `ρ` of `G` on a free `O`-module `W` of finite
rank whose `O[G]`-module is projective. This is the representation form of
`TauCeti.exists_projective_reduction_residue_of_projective`. -/
theorem exists_representation_projective_nonempty_equiv_baseChange_ofModule'
    (Y : Type*) [AddCommGroup Y] [Module (IsLocalRing.ResidueField O) Y]
    [Module (IsLocalRing.ResidueField O)[G] Y]
    [IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[G] Y]
    [Module.Finite (IsLocalRing.ResidueField O)[G] Y]
    [Module.Projective (IsLocalRing.ResidueField O)[G] Y] :
    ∃ (n : ℕ) (W : Submodule O[G] (Fin n → O[G])) (ρ : _root_.Representation O G W),
      Module.Free O W ∧ Module.Finite O W ∧ Module.Projective O[G] ρ.asModule ∧
      Nonempty ((_root_.Representation.baseChange (IsLocalRing.ResidueField O) ρ).Equiv
        (_root_.Representation.ofModule' (k := IsLocalRing.ResidueField O) (G := G) Y)) := by
  obtain ⟨ϖ, hϖ, n, X, _, hXp, f, hf, hfker⟩ :=
    exists_projective_reduction_residue_span_irreducible_of_projective (O := O) (G := G) Y
  let _ : Module O Y := Module.compHom Y (algebraMap O (IsLocalRing.ResidueField O))
  have : IsScalarTower O (IsLocalRing.ResidueField O) Y := IsScalarTower.of_compHom _ _ _
  exact ⟨n, X, _root_.Representation.ofModule' (k := O) (G := G) X, inferInstance, inferInstance,
    .of_equiv (Representation.ofModule'AsModuleEquiv X).symm,
    ⟨baseChangeEquivOfReduction hf hfker ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit)⟩⟩

/-- **Projective covers lift to `O`-lattices.** For a complete discrete valuation ring `O` with
residue field `k` and a finite group `G`, every finitely generated `k[G]`-module `M` has a
projective cover by the reduction `k ⊗_O W` of a representation `ρ` of `G` on a free `O`-module `W`
of finite rank whose `O[G]`-module is projective. -/
theorem exists_representation_projective_isProjectiveCover (M : Type*) [AddCommGroup M]
    [Module (IsLocalRing.ResidueField O)[G] M] [Module.Finite (IsLocalRing.ResidueField O)[G] M] :
    ∃ (n : ℕ) (W : Submodule O[G] (Fin n → O[G])) (ρ : _root_.Representation O G W),
      Module.Free O W ∧ Module.Finite O W ∧ Module.Projective O[G] ρ.asModule ∧
      ∃ q : (_root_.Representation.baseChange (IsLocalRing.ResidueField O) ρ).asModule
        →ₗ[(IsLocalRing.ResidueField O)[G]] M, IsProjectiveCover q := by
  obtain ⟨P, hP⟩ := exists_isProjectiveCover_of_finite (IsLocalRing.ResidueField O)
    (IsLocalRing.ResidueField O)[G] M
  have := hP.projective
  have : Module.Finite (IsLocalRing.ResidueField O)[G] P := IsProjectiveCover.finite (P := P) hP
  obtain ⟨n, W, ρ, hfree, hfin, hproj, ⟨e⟩⟩ :=
    exists_representation_projective_nonempty_equiv_baseChange_ofModule' (O := O) (G := G) P
  exact ⟨n, W, ρ, hfree, hfin, hproj, _, hP.comp_linearEquiv
    ((Representation.asModuleLinearEquivOfEquiv e).trans
      (Representation.ofModule'AsModuleEquiv (k := IsLocalRing.ResidueField O) (G := G) P))⟩

end Lattice

end TauCeti

namespace Representation

open scoped _root_.MonoidAlgebra
open IsLocalRing (ResidueField)

section Reduction

variable {O G V W : Type*} [CommRing O] [IsLocalRing O] [Monoid G]
  [AddCommGroup V] [Module O V] [Module.Finite O V] [AddCommGroup W] [Module O W]
  [Module.Finite O W] (ρ : Representation O G V) (σ : Representation O G W)
  [Module.Projective O[G] ρ.asModule] [Module.Projective O[G] σ.asModule]

omit [Module.Projective O[G] σ.asModule] in
/-- A surjective intertwining map from a projective reduction lifts to a surjective intertwining
map. -/
private theorem exists_surjective_of_surjective_residueField
    (F : IntertwiningMap (baseChange (ResidueField O) ρ) (baseChange (ResidueField O) σ))
    (hF : Function.Surjective F) : ∃ f : IntertwiningMap ρ σ, Function.Surjective f := by
  have : Module.Finite O[G] ρ.asModule := .of_restrictScalars_finite O _ _
  obtain ⟨t, rfl⟩ := (intertwiningMapBaseChangeEquivOfProjective ρ σ).surjective F
  obtain ⟨f, rfl⟩ := TensorProduct.mk_surjective O _ _ IsLocalRing.residue_surjective t
  refine ⟨f, ?_⟩
  rw [TensorProduct.mk_apply, intertwiningMapBaseChangeEquivOfProjective_tmul, one_smul] at hF
  have hrange : (LinearMap.range f.toLinearMap).map
      (TensorProduct.mk O (ResidueField O) W 1) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hF y
    obtain ⟨v, rfl⟩ := TensorProduct.mk_surjective O _ _ IsLocalRing.residue_surjective x
    exact ⟨f v, ⟨v, rfl⟩, by simp⟩
  exact LinearMap.range_eq_top.mp (IsLocalRing.map_tensorProduct_mk_eq_top.mp hrange)

/-- **Projective representations are determined by their reductions.** Over a local ring `O`, two
representations on finitely generated modules that are projective over `O[G]` are equivalent if and
only if their reductions to the residue field are. -/
theorem nonempty_equiv_baseChange_residueField_iff_of_projective :
    Nonempty ((baseChange (ResidueField O) ρ).Equiv (baseChange (ResidueField O) σ)) ↔
      Nonempty (ρ.Equiv σ) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ⟨e.baseChange (ResidueField O)⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_of_surjective_residueField ρ σ e.toIntertwiningMap
    e.surjective
  obtain ⟨g, hg⟩ := exists_surjective_of_surjective_residueField σ ρ e.symm.toIntertwiningMap
    e.symm.surjective
  have hgf : Function.Injective (g.toLinearMap ∘ₗ f.toLinearMap) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (hg.comp hf)
  exact ⟨f.ofBijective ⟨Function.Injective.of_comp hgf, hf⟩⟩

end Reduction

end Representation
