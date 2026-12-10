/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.BaseChange.FractionRing
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.GroupAlgebra.ProjectiveLift
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RingTheory.Ideal.Operations

/-!
# Simple modules of order prime to `p` lift to simple lattices

Let `O` be a complete discrete valuation ring, with residue field `k` of
characteristic `p` and fraction field `K`, and let `H` be a group of order
prime to `p`. Every simple `k[H]`-module is the reduction of a
representation of `H` on a free `O`-module of finite rank whose generic
fibre is a simple `K[H]`-module.

This is the characteristic-zero lifting step for simple modules over groups
of order prime to `p`. Together with the descent of simple modules to a
`p'`-quotient, it produces the lattices whose reduction classes compute the
decomposition map on Grothendieck groups. The generic-fibre criterion used
here is recorded separately in
`TauCeti.RepresentationTheory.BaseChange.FractionRing`.

## Main results

* `TauCeti.exists_representation_and_baseChange_isSimpleModule_and_nonempty_linearEquiv_baseChange`:
  a simple `k[H]`-module, for `H` of order prime to `p`, is the reduction of
  a representation of `H` on a free `O`-module of finite rank with simple
  generic fibre.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §15.5 and §16.1.
* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  §9.4.
-/

public section

open scoped MonoidAlgebra

universe u

section Reduction

variable {O : Type u} [CommRing O] [IsLocalRing O] {H : Type u} [Monoid H]
  {X : Type u} [AddCommGroup X] [Module O X] [Module O[H] X] [IsScalarTower O O[H] X]
  {T : Type u} [AddCommGroup T] [Module (IsLocalRing.ResidueField O) T]
  [Module (IsLocalRing.ResidueField O)[H] T]
  [IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[H] T]
  (f : X →ₛₗ[MonoidAlgebra.mapRingHom H (IsLocalRing.residue O)] T)

/-- A reduction map is semilinear along the residue map `O → k`. -/
private theorem map_smul_residue (r : O) (x : X) :
    f (r • x) = IsLocalRing.residue O r • f x := by
  rw [← algebraMap_smul O[H] r x, f.map_smulₛₗ, MonoidAlgebra.coe_algebraMap,
    Function.comp_apply, MonoidAlgebra.mapRingHom_single, Algebra.algebraMap_self,
    RingHom.id_apply]
  exact algebraMap_smul (IsLocalRing.ResidueField O)[H] (IsLocalRing.residue O r) (f x)

omit [Module O X] [IsScalarTower O O[H] X] [Module (IsLocalRing.ResidueField O) T]
  [IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[H] T] in
/-- A reduction map is equivariant. -/
private theorem map_single_one_smul (g : H) (x : X) :
    f (MonoidAlgebra.single g (1 : O) • x) =
      MonoidAlgebra.single g (1 : IsLocalRing.ResidueField O) • f x := by
  rw [f.map_smulₛₗ, MonoidAlgebra.mapRingHom_single, map_one]

variable {f} {ϖ : O} (hf : Function.Surjective f)
  (hfker : ∀ x, f x = 0 ↔ x ∈ Ideal.span {ϖ} • (⊤ : Submodule O X))

include hfker in
/-- An `H`-stable submodule of a lattice `X` whose reduction `X ⧸ ϖ X ≃ T` is simple reduces to
`0` or to all of `T`. -/
private theorem le_or_sup_eq_top_of_reduction [IsSimpleModule (IsLocalRing.ResidueField O)[H] T]
    (L : Submodule O X)
    (hL : ∀ g, ∀ x ∈ L, Representation.ofModule' (k := O) (G := H) X g x ∈ L) :
    L ≤ Ideal.span {ϖ} • ⊤ ∨ L ⊔ Ideal.span {ϖ} • ⊤ = ⊤ := by
  -- The image of `L` is a subrepresentation of `T`.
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
            exact ⟨r • x, L.smul_mem r hx, map_smul_residue f r x⟩ }
      apply_mem_toSubmodule := by
        rintro g _ ⟨x, hx, rfl⟩
        exact ⟨_, hL g x hx, map_single_one_smul f g x⟩ }
  have hT := (TauCeti.Representation.isIrreducible_ofModule'_iff
    (k := IsLocalRing.ResidueField O) (G := H) T).mpr inferInstance
  rcases hT.eq_bot_or_eq_top M with h0 | h1
  · refine Or.inl fun x hx ↦ (hfker x).mp ?_
    have hxM : f x ∈ M := ⟨x, hx, rfl⟩
    rw [h0] at hxM
    exact (Submodule.mem_bot _).mp hxM
  · refine Or.inr (eq_top_iff.mpr fun x _ ↦ ?_)
    have hxM : f x ∈ M := by
      rw [h1]
      exact Submodule.mem_top
    obtain ⟨l, hl, hlx⟩ : f x ∈ f '' L := hxM
    exact Submodule.mem_sup.mpr ⟨l, hl, x - l,
      (hfker _).mp (by rw [map_sub, hlx, sub_self]), add_sub_cancel l x⟩

include hf hfker in
/-- **The reduction of the lattice is `T`.** The base change `k ⊗_O X` of the representation read
off `X` is equivalent to the representation read off `T`, through the map
`a ⊗ x ↦ a • f x`. -/
private noncomputable def baseChangeEquivOfReduction (hϖ : ϖ ∈ IsLocalRing.maximalIdeal O) :
    (Representation.baseChange (IsLocalRing.ResidueField O)
      (Representation.ofModule' (k := O) (G := H) X)).Equiv
      (Representation.ofModule' (k := IsLocalRing.ResidueField O) (G := H) T) :=
  letI : Module O T := Module.compHom T (algebraMap O (IsLocalRing.ResidueField O))
  haveI : IsScalarTower O (IsLocalRing.ResidueField O) T := IsScalarTower.of_compHom _ _ _
  let fO : X →ₗ[O] T :=
    { toFun := f, map_add' := map_add f, map_smul' := map_smul_residue f }
  have hfO := (LinearMap.isIntertwiningMap_liftBaseChange_iff
    (Representation.ofModule' (k := O) (G := H) X)
    (Representation.ofModule' (k := IsLocalRing.ResidueField O) (G := H) T) fO).mpr
    fun g x ↦ map_single_one_smul f g x
  .mk (LinearEquiv.ofBijective (fO.liftBaseChange _) ⟨(injective_iff_map_eq_zero _).mpr
    fun z hz ↦ by
      obtain ⟨x, rfl⟩ := TensorProduct.mk_surjective _ _ _ IsLocalRing.residue_surjective z
      rw [TensorProduct.mk_apply, LinearMap.liftBaseChange_tmul, one_smul] at hz
      obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton_smul_top_iff.mp ((hfker x).mp hz)
      rw [TensorProduct.mk_apply, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
        IsLocalRing.ResidueField.algebraMap_eq, (IsLocalRing.residue_eq_zero_iff ϖ).mpr hϖ,
        TensorProduct.zero_tmul],
    fun t ↦ by
      obtain ⟨x, rfl⟩ := hf t
      exact ⟨1 ⊗ₜ x, by rw [LinearMap.liftBaseChange_tmul, one_smul]; rfl⟩⟩)
    fun g ↦ LinearMap.ext (hfO.isIntertwining g)

end Reduction

namespace TauCeti

/-- A simple module over any ring is finite over that ring: it is spanned by
any single nonzero vector. -/
theorem moduleFinite_of_isSimpleModule {R : Type u} [Ring R] {M : Type u} [AddCommGroup M]
    [Module R M] [IsSimpleModule R M] : Module.Finite R M := by
  have : Nontrivial M := IsSimpleModule.nontrivial R M
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hspan : Submodule.span R {x} = ⊤ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top (Submodule.span R {x}) with h | h
    · exfalso
      apply hx
      have hmem : x ∈ Submodule.span R {x} := Submodule.mem_span_singleton_self x
      rw [h] at hmem
      exact (Submodule.mem_bot R).mp hmem
    · exact h
  rw [Module.finite_def, ← hspan]
  exact Submodule.fg_span_singleton x

/-- **A simple module of order prime to `p` lifts to a simple lattice.** Let `O` be a complete
discrete valuation ring, with residue field `k` of characteristic `p` and
fraction field `K`, and let `H` be a group of order prime to `p`. Every simple
`k[H]`-module `T` is the reduction of a representation `ρ` of `H` on a free
`O`-module `W` of finite rank, whose generic fibre `K ⊗_O W` is a simple `K[H]`-module: the
reduction `k ⊗_O W` is linearly equivalent to `T` over `k[H]`. -/
theorem exists_representation_and_baseChange_isSimpleModule_and_nonempty_linearEquiv_baseChange
    {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    {p : ℕ} [CharP (IsLocalRing.ResidueField O) p]
    {H : Type u} [Group H] (hpH : ¬ p ∣ Nat.card H)
    (T : Type u) [AddCommGroup T] [Module (IsLocalRing.ResidueField O) T]
    [Module (IsLocalRing.ResidueField O)[H] T]
    [IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[H] T]
    [IsSimpleModule (IsLocalRing.ResidueField O)[H] T] :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module O W) (ρ : Representation O H W),
      Module.Free O W ∧ Module.Finite O W ∧
      IsSimpleModule (FractionRing O)[H]
        (Representation.baseChange (FractionRing O) ρ).asModule ∧
      Nonempty ((Representation.baseChange (IsLocalRing.ResidueField O) ρ).asModule
        ≃ₗ[(IsLocalRing.ResidueField O)[H]] T) := by
  have : Finite H :=
    Nat.finite_of_card_ne_zero (fun h ↦ hpH (by rw [h]; exact dvd_zero p))
  -- By Maschke's theorem, `T` is a projective `k[H]`-module, so it lifts to `O[H]`.
  have : NeZero (Nat.card H : IsLocalRing.ResidueField O) :=
    ⟨fun h ↦ hpH ((CharP.cast_eq_zero_iff _ p _).mp h)⟩
  have : Module.Finite (IsLocalRing.ResidueField O)[H] T := moduleFinite_of_isSimpleModule
  have := Module.projective_of_isSemisimpleRing (IsLocalRing.ResidueField O)[H] T
  obtain ⟨n, X, hXf, -, f, hf, hfker⟩ :=
    TauCeti.exists_projective_reduction_residue_of_projective (O := O) (G := H) (Y := T)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hfker' (x : X) : f x = 0 ↔ x ∈ Ideal.span {ϖ} • (⊤ : Submodule O X) := by
    rw [hfker, TauCeti.MonoidAlgebra.ker_mapRingHom_eq_span_algebraMap
        (by rw [IsLocalRing.ker_residue, hϖ.maximalIdeal_eq]),
      Submodule.mem_span_algebraMap_smul_iff, Submodule.mem_span_singleton_smul_top_iff]
    simp
  have : Module.Finite O X := .trans O[H] X
  have := IsSimpleModule.nontrivial (IsLocalRing.ResidueField O)[H] T
  have : Nontrivial X := hf.nontrivial
  refine ⟨X, inferInstance, inferInstance, Representation.ofModule' (k := O) (G := H) X,
    inferInstance, inferInstance, ?_, ⟨?_⟩⟩
  · rw [← Representation.irreducible_iff_isSimpleModule_asModule]
    exact isIrreducible_baseChange_fractionRing _ hϖ (le_or_sup_eq_top_of_reduction hfker')
  · exact (TauCeti.Representation.asModuleLinearEquivOfEquiv (baseChangeEquivOfReduction hf hfker'
      ((IsLocalRing.mem_maximalIdeal ϖ).mpr hϖ.not_isUnit))).trans
      (TauCeti.Representation.ofModule'AsModuleEquiv T)

end TauCeti
