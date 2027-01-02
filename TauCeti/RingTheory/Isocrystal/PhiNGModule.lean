/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import TauCeti.LinearAlgebra.End.SemilinearCentralizer
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.Algebra.Group.Submonoid.MulAction
import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Module.LinearMap.Semilinear.Tower
public import TauCeti.Algebra.Group.Action.MulDistribMulAction
public import TauCeti.RepresentationTheory.Coinduced.Semilinear.Basic

/-!
# `(φ, N, G)`-modules and their endomorphism algebras

Let `L` be a field with an automorphism `σ` fixing a subring `F`, let `c ∈ L`, and let a monoid
`G` act on `L` by ring automorphisms. A *`(φ, N, G)`-module* is an `L`-vector space `D` with

* a bijective `σ`-semilinear map `φ : D → D`, the Frobenius;
* an `L`-linear map `N : D → D`, the monodromy, satisfying `N φ = c φ N`;
* a `G`-action on `D` that is semilinear (`g • (a • x) = (g • a) • (g • x)`) and commutes with
  `φ` and `N`.

The motivating case is Fontaine's category of `(φ, N, G_K)`-modules: `K` is a finite extension of
`ℚ_p`, `L = ℚ_p^nr` is the maximal unramified extension of `ℚ_p` inside an algebraic closure of
`K`, `σ` its arithmetic Frobenius, `F = ℚ_p`, `c = p` and `G = G_K` is the absolute Galois group
of `K`, acting on `L` by restriction. The potentially semistable Dieudonné module `D_pst(V)` of a
potentially semistable representation `V` of `G` is such a module. There one also asks that `D`
be finite-dimensional and that the action of `G` be *discrete*, that is, every vector has an open
stabilizer; the latter is the smoothness `Representation.IsSmooth` of the `F`-linear
representation of `G` on `D`. Neither condition enters the definition here: the dimension results
below assume finite-dimensionality, and none of them uses discreteness.

The morphisms from `D` to `D'` are the `L`-linear maps commuting with `φ`, `N` and the action of
`G`. Since `σ` and `G` fix `F` but not `L`, they form an `F`-submodule `homSubmodule M M'` of
`D →ₗ[L] D'`, not an `L`-submodule; the endomorphisms form an `F`-subalgebra `endSubalgebra M` of
`Module.End L D`, whose unit group is the group of automorphisms of `D`. The main result is that
`Hom(D, D')` descends from `L`: if every element of `L` fixed by `σ` lies in `F`, then the natural
map `L ⊗[F] Hom(D, D') → Hom_L(D, D')` is injective
(`TauCeti.PhiNGModule.liftBaseChange_subtype_homSubmodule_injective`). Consequently
`dim_F Hom(D, D') ≤ dim_L D · dim_L D'` (`TauCeti.PhiNGModule.finrank_homSubmodule_le`) and
`dim_F End(D) ≤ (dim_L D)²` (`TauCeti.PhiNGModule.finrank_endSubalgebra_le`). The proof uses only
the Frobenius, and the action of `G` alone would not suffice. On the unit module `L`, with
`φ = σ` and `N = 0`, multiplication by `a` is an endomorphism exactly when `a` is fixed by `σ` and
by `G` (`TauCeti.PhiNGModule.mulLeft_mem_endSubalgebra_tensorUnit_iff`). For `K` a quadratic
unramified extension of `ℚ_p`, the elements of `ℚ_p^nr` fixed by `G_K` form `K`, of dimension
`2` over `ℚ_p`, and only the condition with `σ` cuts them down to `ℚ_p`. When every element of
`L` fixed by `σ` lies in `F`, the unit module has endomorphism algebra `F`
(`TauCeti.PhiNGModule.endSubalgebra_tensorUnit_eq_bot`).

A `(φ, N, G)`-module restricts along any monoid homomorphism `H →* G`, for instance to a subgroup
of `G`, keeping its Frobenius and monodromy (`TauCeti.PhiNGModule.restrict`); morphisms restrict
to morphisms. Conversely, a `(φ, N, H)`-module `M` on `W` for a submonoid `H` of `G` coinduces to
the `(φ, N, G)`-module `TauCeti.PhiNGModule.coind` on the semilinear coinduced module
`TauCeti.SemilinearCoind L H W` of functions `ψ : G → W` with `ψ (h * g) = h • ψ g`, with
Frobenius and monodromy applied pointwise. This needs `σ` to commute with the action of `G` on
`L` and `c` to be fixed by `G`, as for `ℚ_p^nr`, its Frobenius and `c = p`. For a finite
extension `L_w / K_v` of `p`-adic fields this is the induction `Ind_{G_w}^{G_v}` of Betts–Stix on
the `D_pst` component. Coinduction is right adjoint to restriction (Frobenius reciprocity,
`TauCeti.PhiNGModule.homSubmoduleRestrictEquivCoind`):
`Hom(E|H, M) ≃ Hom(E, coind M)` as `F`-modules.

## Main definitions

* `TauCeti.PhiNGModule σ c G D`: a `(φ, N, G)`-module structure on the `L`-vector space `D`.
* `TauCeti.PhiNGModule.homSubmodule M M'`: the `F`-submodule of morphisms in `D →ₗ[L] D'`.
* `TauCeti.PhiNGModule.endSubalgebra M`: the `F`-subalgebra of endomorphisms in
  `Module.End L D`.
* `TauCeti.PhiNGModule.linearEquivOfUnit M` and `TauCeti.PhiNGModule.unitOfLinearEquiv M`: the
  passage between units of the endomorphism algebra and bijective endomorphisms.
* `TauCeti.PhiNGModule.operators M`: the scalars from `L`, the Frobenius, the monodromy and the
  elements of `G`, as `F`-linear maps, and `TauCeti.PhiNGModule.endSubalgebraEquivCentralizer M`:
  the endomorphism algebra is their centralizer.
* `TauCeti.PhiNGModule.restrict M f hD`: the restriction of `M` along `f : H →* G`, and
  `TauCeti.PhiNGModule.restrictSubmonoid H M` its special case for a submonoid `H` of `G`.
* `TauCeti.PhiNGModule.coind M hσ hc`: the coinduction of a `(φ, N, H)`-module to `G`.
* `TauCeti.PhiNGModule.tensorUnit`: the unit object `L`, with `φ = σ`, `N = 0` and the given action.

## Main results

* `TauCeti.PhiNGModule.endSubalgebra_le_semilinearCentralizer`: endomorphisms commute with `φ`.
* `TauCeti.PhiNGModule.linearIndependent_of_homSubmodule`: morphisms that are linearly
  independent over `F` are linearly independent over `L`.
* `TauCeti.PhiNGModule.liftBaseChange_subtype_homSubmodule_injective`: the natural map
  `L ⊗[F] Hom(D, D') → Hom_L(D, D')` is injective; for `D' = D` this is the map
  `L ⊗[F] End(D) → End_L(D)`, by `TauCeti.PhiNGModule.endSubalgebra_toSubmodule`.
* `TauCeti.PhiNGModule.finrank_homSubmodule_le`, `TauCeti.PhiNGModule.finrank_endSubalgebra_le`:
  `dim_F Hom(D, D') ≤ dim_L D · dim_L D'` and `dim_F End(D) ≤ (dim_L D)²`.
* `TauCeti.PhiNGModule.endSubalgebra_tensorUnit_eq_bot`: if every element of `L` fixed by `σ`
  lies in `F`, the unit object has endomorphism algebra `F`.
* `TauCeti.PhiNGModule.homSubmoduleRestrictEquivCoind`: Frobenius reciprocity,
  `Hom(E|H, M) ≃ₗ[F] Hom(E, coind M)`.
* `TauCeti.PhiNGModule.coindHom`, `TauCeti.PhiNGModule.coindHom_id`,
  `TauCeti.PhiNGModule.coindHom_comp`: coinduction is a functor on morphisms.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223
  (1994), 321–347.
* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Definitions 2.6 and
  2.13, §2.2.3 (induction), Proposition 2.16 and its proof.
* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, Invent. Math.
  221 (2020), §2.1, Lemma 2.1, whose descent argument is
  `TauCeti.linearIndependent_of_intertwining`.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti

/-- A **`(φ, N, G)`-module** structure on an `L`-vector space `D`, for a field automorphism
`σ : L ≃ₐ[F] L`, a scalar `c : L` and a semilinear action of a monoid `G` on `D`: a bijective
`σ`-semilinear Frobenius `φ` and a linear monodromy `N` with `N φ = c φ N`, both commuting with
the action of `G`. For `L = ℚ_p^nr`, `c = p` and `G` the absolute Galois group of a finite
extension of `ℚ_p`, these are Fontaine's `(φ, N, G)`-modules, up to finite-dimensionality and
discreteness of the action. -/
@[ext]
structure PhiNGModule {F L : Type*} [CommRing F] [Field L] [Algebra F L]
    (σ : L ≃ₐ[F] L) (c : L) (G : Type*) [Monoid G] [MulSemiringAction G L]
    (D : Type*) [AddCommGroup D] [Module L D] [DistribMulAction G D] [SMulDistribClass G L D] where
  /-- The Frobenius, a `σ`-semilinear map. -/
  frobenius : D →ₛₗ[(σ : L →+* L)] D
  /-- The Frobenius is bijective. -/
  frobenius_bijective : Function.Bijective frobenius
  /-- The monodromy operator. -/
  monodromy : Module.End L D
  /-- The Frobenius–monodromy relation `N φ = c φ N`. -/
  monodromy_frobenius (x : D) : monodromy (frobenius x) = c • frobenius (monodromy x)
  /-- The action of `G` commutes with the Frobenius. -/
  smul_frobenius (g : G) (x : D) : g • frobenius x = frobenius (g • x)
  /-- The action of `G` commutes with the monodromy. -/
  smul_monodromy (g : G) (x : D) : g • monodromy x = monodromy (g • x)

namespace PhiNGModule

variable {L : Type*} [Field L] {c : L} {G : Type*} [Monoid G] [MulSemiringAction G L]
  {D D' : Type*} [AddCommGroup D] [Module L D] [DistribMulAction G D] [SMulDistribClass G L D]
  [AddCommGroup D'] [Module L D'] [DistribMulAction G D'] [SMulDistribClass G L D']

section CommRing

variable {F : Type*} [CommRing F] [Algebra F L] {σ : L ≃ₐ[F] L}
  [Module F D'] [IsScalarTower F L D']

section Hom

variable [SMulCommClass G F L] (M : PhiNGModule σ c G D) (M' : PhiNGModule σ c G D')

/-- The **morphisms** of `(φ, N, G)`-modules from `M` to `M'`: the `L`-linear maps commuting with
the Frobenii, the monodromies and the actions of `G`, as an `F`-submodule of `D →ₗ[L] D'`. -/
def homSubmodule : Submodule F (D →ₗ[L] D') where
  carrier := {f | (∀ x, f (M.frobenius x) = M'.frobenius (f x)) ∧
    (∀ x, f (M.monodromy x) = M'.monodromy (f x)) ∧ ∀ (g : G) x, f (g • x) = g • f x}
  add_mem' {f f'} hf hf' := by
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun g x ↦ ?_⟩
    · simp [hf.1 x, hf'.1 x]
    · simp [hf.2.1 x, hf'.2.1 x]
    · simp [hf.2.2 g x, hf'.2.2 g x]
  zero_mem' := ⟨fun x ↦ by simp, fun x ↦ by simp, fun g x ↦ by simp⟩
  smul_mem' a f hf := by
    have := MulSemiringAction.smulCommClass_of_smulDistribClass F L G D'
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun g x ↦ ?_⟩
    · simp [hf.1 x, M'.frobenius.map_smul_of_tower_of_map_algebraMap (F := F) (by simp)]
    · simp [hf.2.1 x]
    · simp [hf.2.2 g x, smul_comm g a]

variable {M M'}

@[simp]
theorem mem_homSubmodule_iff {f : D →ₗ[L] D'} :
    f ∈ M.homSubmodule M' ↔ (∀ x, f (M.frobenius x) = M'.frobenius (f x)) ∧
      (∀ x, f (M.monodromy x) = M'.monodromy (f x)) ∧ ∀ (g : G) x, f (g • x) = g • f x :=
  Iff.rfl

variable (M) in
/-- The identity is a morphism of `(φ, N, G)`-modules. -/
theorem id_mem_homSubmodule [Module F D] [IsScalarTower F L D] : LinearMap.id ∈ M.homSubmodule M :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Morphisms of `(φ, N, G)`-modules compose. -/
theorem comp_mem_homSubmodule {D'' : Type*} [AddCommGroup D''] [Module L D'']
    [DistribMulAction G D''] [SMulDistribClass G L D''] [Module F D''] [IsScalarTower F L D'']
    {M'' : PhiNGModule σ c G D''} {f : D →ₗ[L] D'} {f' : D' →ₗ[L] D''}
    (hf : f ∈ M.homSubmodule M') (hf' : f' ∈ M'.homSubmodule M'') :
    f' ∘ₗ f ∈ M.homSubmodule M'' :=
  ⟨fun x ↦ by simp [hf.1, hf'.1], fun x ↦ by simp [hf.2.1, hf'.2.1],
    fun g x ↦ by simp [hf.2.2, hf'.2.2]⟩

/-- The inverse of a bijective morphism of `(φ, N, G)`-modules is a morphism. -/
theorem symm_mem_homSubmodule [Module F D] [IsScalarTower F L D] {e : D ≃ₗ[L] D'}
    (he : (e : D →ₗ[L] D') ∈ M.homSubmodule M') :
    (e.symm : D' →ₗ[L] D) ∈ M'.homSubmodule M := by
  simp only [mem_homSubmodule_iff, LinearEquiv.coe_toLinearMap] at he ⊢
  exact ⟨fun x ↦ by rw [LinearEquiv.symm_apply_eq, he.1, LinearEquiv.apply_symm_apply],
    fun x ↦ by rw [LinearEquiv.symm_apply_eq, he.2.1, LinearEquiv.apply_symm_apply],
    fun g x ↦ by rw [LinearEquiv.symm_apply_eq, he.2.2, LinearEquiv.apply_symm_apply]⟩

variable (M M')

/-- **Descent for morphisms.** If every element of `L` fixed by `σ` comes from `F`, a family of
morphisms of `(φ, N, G)`-modules that is linearly independent over `F` is linearly independent
over `L` in `D →ₗ[L] D'`. -/
theorem linearIndependent_of_homSubmodule
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range)
    {ι : Type*} {f : ι → M.homSubmodule M'} (hf : LinearIndependent F f) :
    LinearIndependent L fun i ↦ (f i : D →ₗ[L] D') :=
  linearIndependent_of_intertwining hfix
    (by rw [M.frobenius_bijective.surjective.range_eq, Submodule.span_univ]) (ψ := M'.frobenius)
    (fun i ↦ (f i).property.1) <| hf.map' (M.homSubmodule M').subtype (Submodule.ker_subtype _)

/-- If every element of `L` fixed by `σ` comes from `F`, then
`dim_F Hom(D, D') ≤ dim_L D · dim_L D'`, as a bound on the rank. -/
theorem rank_homSubmodule_le [FiniteDimensional L D] [FiniteDimensional L D']
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    Module.rank F (M.homSubmodule M') ≤ (finrank L D * finrank L D' : ℕ) :=
  rank_le_of_intertwining hfix
    (by rw [M.frobenius_bijective.surjective.range_eq, Submodule.span_univ]) fun _ hf ↦ hf.1

end Hom

section Endomorphism

variable [SMulCommClass G F L] [Module F D] [IsScalarTower F L D] (M : PhiNGModule σ c G D)

/-- The **endomorphisms** of a `(φ, N, G)`-module: the `L`-linear maps commuting with the
Frobenius, the monodromy and the action of `G`, as an `F`-subalgebra of `Module.End L D`. Its
unit group is the group of automorphisms of the module. -/
def endSubalgebra : Subalgebra F (Module.End L D) :=
  (M.homSubmodule M).toSubalgebra (id_mem_homSubmodule M) fun _ _ hf hf' ↦
    comp_mem_homSubmodule hf' hf

@[simp]
theorem endSubalgebra_toSubmodule : Subalgebra.toSubmodule M.endSubalgebra = M.homSubmodule M :=
  Submodule.toSubalgebra_toSubmodule _ _ _

variable {M} in
@[simp]
theorem mem_endSubalgebra_iff {f : Module.End L D} :
    f ∈ M.endSubalgebra ↔ (∀ x, f (M.frobenius x) = M.frobenius (f x)) ∧
      (∀ x, f (M.monodromy x) = M.monodromy (f x)) ∧ ∀ (g : G) x, f (g • x) = g • f x :=
  Iff.rfl

/-- Every endomorphism of a `(φ, N, G)`-module lies in the centralizer of its Frobenius. -/
theorem endSubalgebra_le_semilinearCentralizer :
    M.endSubalgebra ≤ semilinearCentralizer F (σ : L →+* L) (by simp) M.frobenius :=
  fun _ hf ↦ mem_semilinearCentralizer_iff.2 hf.1

/-- An **automorphism** of a `(φ, N, G)`-module, a unit of its endomorphism algebra, as an
`L`-linear automorphism of `D`. -/
def linearEquivOfUnit : M.endSubalgebraˣ →* (D ≃ₗ[L] D) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv L D).toMonoidHom.comp
    (Units.map (M.endSubalgebra.val : M.endSubalgebra →* Module.End L D))

@[simp]
theorem coe_linearEquivOfUnit (u : M.endSubalgebraˣ) :
    (M.linearEquivOfUnit u : D →ₗ[L] D) = (u : M.endSubalgebra) :=
  (rfl)

@[simp]
theorem coe_linearEquivOfUnit_symm (u : M.endSubalgebraˣ) :
    ((M.linearEquivOfUnit u).symm : D →ₗ[L] D) = (↑u⁻¹ : M.endSubalgebra) :=
  (rfl)

@[simp]
theorem linearEquivOfUnit_apply (u : M.endSubalgebraˣ) (x : D) :
    M.linearEquivOfUnit u x = (u : M.endSubalgebra).val x :=
  (rfl)

@[simp]
theorem linearEquivOfUnit_symm_apply (u : M.endSubalgebraˣ) (x : D) :
    (M.linearEquivOfUnit u).symm x = (↑u⁻¹ : M.endSubalgebra).val x :=
  (rfl)

theorem linearEquivOfUnit_mem_homSubmodule (u : M.endSubalgebraˣ) :
    (M.linearEquivOfUnit u : D →ₗ[L] D) ∈ M.homSubmodule M := by
  rw [coe_linearEquivOfUnit, mem_homSubmodule_iff, ← mem_endSubalgebra_iff]
  exact (u : M.endSubalgebra).property

/-- The automorphism of a `(φ, N, G)`-module given by a bijective endomorphism, as a unit of the
endomorphism algebra. -/
def unitOfLinearEquiv (e : D ≃ₗ[L] D) (he : (e : D →ₗ[L] D) ∈ M.homSubmodule M) :
    M.endSubalgebraˣ where
  val := ⟨e, mem_endSubalgebra_iff.2 (mem_homSubmodule_iff.1 he)⟩
  inv := ⟨e.symm, mem_endSubalgebra_iff.2 (mem_homSubmodule_iff.1 (symm_mem_homSubmodule he))⟩
  val_inv := Subtype.ext <| by
    rw [Subalgebra.coe_mul, Module.End.mul_eq_comp, e.comp_symm, Subalgebra.coe_one,
      Module.End.one_eq_id]
  inv_val := Subtype.ext <| by
    rw [Subalgebra.coe_mul, Module.End.mul_eq_comp, e.symm_comp, Subalgebra.coe_one,
      Module.End.one_eq_id]

@[simp]
theorem coe_unitOfLinearEquiv (e : D ≃ₗ[L] D) (he : (e : D →ₗ[L] D) ∈ M.homSubmodule M) :
    ((M.unitOfLinearEquiv e he : M.endSubalgebra) : Module.End L D) = e :=
  (rfl)

@[simp]
theorem linearEquivOfUnit_unitOfLinearEquiv (e : D ≃ₗ[L] D)
    (he : (e : D →ₗ[L] D) ∈ M.homSubmodule M) :
    M.linearEquivOfUnit (M.unitOfLinearEquiv e he) = e :=
  LinearEquiv.toLinearMap_injective (by rw [coe_linearEquivOfUnit, coe_unitOfLinearEquiv])

@[simp]
theorem unitOfLinearEquiv_linearEquivOfUnit (u : M.endSubalgebraˣ) :
    M.unitOfLinearEquiv (M.linearEquivOfUnit u) (M.linearEquivOfUnit_mem_homSubmodule u) = u :=
  Units.ext (Subtype.ext (by rw [coe_unitOfLinearEquiv, coe_linearEquivOfUnit]))

/-- The operators of a `(φ, N, G)`-module as `F`-linear maps: the scalars from `L`, the Frobenius,
the monodromy and the elements of `G`. -/
def operators : Set (Module.End F D) :=
  {T | (∃ a : L, ∀ x, T x = a • x) ∨ (∀ x, T x = M.frobenius x) ∨ (∀ x, T x = M.monodromy x) ∨
    ∃ g : G, ∀ x, T x = g • x}

omit [SMulCommClass G F L] [IsScalarTower F L D] in
theorem mem_operators_iff {T : Module.End F D} :
    T ∈ M.operators ↔ (∃ a : L, ∀ x, T x = a • x) ∨ (∀ x, T x = M.frobenius x) ∨
      (∀ x, T x = M.monodromy x) ∨ ∃ g : G, ∀ x, T x = g • x :=
  Iff.rfl

/-- An `F`-linear map commutes with the operators exactly when it is `L`-linear and commutes with
the Frobenius, the monodromy and the action of `G`. -/
theorem mem_centralizer_operators_iff {f : Module.End F D} :
    f ∈ Subalgebra.centralizer F M.operators ↔ (∀ (a : L) x, f (a • x) = a • f x) ∧
      (∀ x, f (M.frobenius x) = M.frobenius (f x)) ∧
      (∀ x, f (M.monodromy x) = M.monodromy (f x)) ∧ ∀ (g : G) x, f (g • x) = g • f x := by
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro h
    have key {T : Module.End F D} (hT : T ∈ M.operators) (x : D) : f (T x) = T (f x) :=
      (LinearMap.congr_fun (h T hT) x).symm
    have := MulSemiringAction.smulCommClass_of_smulDistribClass F L G D
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.End F D, ∀ x, φ x = M.frobenius x :=
      ⟨M.frobenius.restrictScalarsₛₗ (τ := RingHom.id F) (by simp), fun _ ↦ by simp⟩
    exact ⟨fun a ↦ key (T := Algebra.lsmul F F D a) (.inl ⟨a, fun _ ↦ rfl⟩),
      fun x ↦ by simpa only [hφ] using key (.inr (.inl hφ)) x,
      key (T := M.monodromy.restrictScalars F) (.inr (.inr (.inl fun _ ↦ rfl))),
      fun g ↦ key (T := DistribSMul.toLinearMap F D g) (.inr (.inr (.inr ⟨g, fun _ ↦ rfl⟩)))⟩
  · rintro ⟨hL, hφ, hN, hG⟩ T hT
    ext x
    obtain ⟨a, h⟩ | h | h | ⟨g, h⟩ := M.mem_operators_iff.1 hT <;> simp [h, hL, hφ, hN, hG]

/-- The endomorphism algebra of a `(φ, N, G)`-module is the centralizer of its operators. -/
def endSubalgebraEquivCentralizer :
    M.endSubalgebra ≃ₐ[F] Subalgebra.centralizer F M.operators where
  toFun f := ⟨f.val.restrictScalars F, M.mem_centralizer_operators_iff.2
    ⟨f.val.map_smul, mem_endSubalgebra_iff.1 f.property⟩⟩
  invFun f :=
    ⟨{ f.val with map_smul' := (M.mem_centralizer_operators_iff.1 f.property).1 },
      mem_endSubalgebra_iff.2 (M.mem_centralizer_operators_iff.1 f.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coe_endSubalgebraEquivCentralizer (f : M.endSubalgebra) :
    (M.endSubalgebraEquivCentralizer f : Module.End F D) = f.val.restrictScalars F :=
  (rfl)

@[simp]
theorem endSubalgebraEquivCentralizer_symm_apply (f : Subalgebra.centralizer F M.operators)
    (x : D) : (M.endSubalgebraEquivCentralizer.symm f).val x = f.val x :=
  (rfl)

end Endomorphism

end CommRing

section Field

variable {F : Type*} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L} [SMulCommClass G F L]
  [Module F D'] [IsScalarTower F L D'] (M : PhiNGModule σ c G D) (M' : PhiNGModule σ c G D')

/-- If every element of `L` fixed by `σ` comes from `F`, the natural map
`L ⊗[F] Hom(D, D') → Hom_L(D, D')` is injective. -/
theorem liftBaseChange_subtype_homSubmodule_injective
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    Function.Injective ((M.homSubmodule M').subtype.liftBaseChange L) := by
  let b := Basis.ofVectorSpace F (M.homSubmodule M')
  refine LinearMap.injective_of_linearIndependent (Algebra.TensorProduct.basis L b).span_eq ?_
  convert M.linearIndependent_of_homSubmodule M' hfix b.linearIndependent with i
  simp

/-- The morphisms between finite-dimensional `(φ, N, G)`-modules form a finite-dimensional
`F`-vector space when every element of `L` fixed by `σ` comes from `F`. -/
theorem finiteDimensional_homSubmodule [FiniteDimensional L D] [FiniteDimensional L D']
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    FiniteDimensional F (M.homSubmodule M') :=
  Module.rank_lt_aleph0_iff.1 <|
    (M.rank_homSubmodule_le M' hfix).trans_lt Cardinal.natCast_lt_aleph0

/-- **Dimension of the morphism space.** If every element of `L` fixed by `σ` comes from `F`,
then `dim_F Hom(D, D') ≤ dim_L D · dim_L D'`. -/
theorem finrank_homSubmodule_le [FiniteDimensional L D] [FiniteDimensional L D']
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    finrank F (M.homSubmodule M') ≤ finrank L D * finrank L D' :=
  Module.finrank_le_of_rank_le (M.rank_homSubmodule_le M' hfix)

/-- The endomorphism algebra of a finite-dimensional `(φ, N, G)`-module is finite-dimensional
over `F` when every element of `L` fixed by `σ` comes from `F`. -/
theorem finiteDimensional_endSubalgebra [Module F D] [IsScalarTower F L D] [FiniteDimensional L D]
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    FiniteDimensional F M.endSubalgebra := by
  have := M.finiteDimensional_homSubmodule M hfix
  rw [← endSubalgebra_toSubmodule] at this
  exact Subalgebra.finiteDimensional_toSubmodule.1 this

/-- **Dimension of the endomorphism algebra** (Betts–Stix, Proposition 2.16): if every element of
`L` fixed by `σ` comes from `F`, then `dim_F End(D) ≤ (dim_L D)²`. -/
theorem finrank_endSubalgebra_le [Module F D] [IsScalarTower F L D] [FiniteDimensional L D]
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    finrank F M.endSubalgebra ≤ finrank L D ^ 2 := by
  rw [← Subalgebra.finrank_toSubmodule, endSubalgebra_toSubmodule, sq]
  exact M.finrank_homSubmodule_le M hfix

end Field

section Restrict

variable {F : Type*} [CommRing F] [Algebra F L] {σ : L ≃ₐ[F] L} {H : Type*} [Monoid H]
  [MulSemiringAction H L] [DistribMulAction H D] [SMulDistribClass H L D]
  [DistribMulAction H D'] [SMulDistribClass H L D']

/-- The **restriction** of a `(φ, N, G)`-module along a monoid homomorphism `f : H →* G`, for an
action of `H` on `D` through `f`, such as the action of a subgroup of `G`: the same Frobenius
and monodromy, regarded as a `(φ, N, H)`-module. -/
def restrict (M : PhiNGModule σ c G D) (f : H →* G) (hD : ∀ (h : H) (x : D), h • x = f h • x) :
    PhiNGModule σ c H D where
  frobenius := M.frobenius
  frobenius_bijective := M.frobenius_bijective
  monodromy := M.monodromy
  monodromy_frobenius := M.monodromy_frobenius
  smul_frobenius h x := by rw [hD, hD, M.smul_frobenius]
  smul_monodromy h x := by rw [hD, hD, M.smul_monodromy]

variable (M : PhiNGModule σ c G D) (M' : PhiNGModule σ c G D') (f : H →* G)
  (hD : ∀ (h : H) (x : D), h • x = f h • x) (hD' : ∀ (h : H) (x : D'), h • x = f h • x)

@[simp]
theorem restrict_frobenius : (M.restrict f hD).frobenius = M.frobenius := (rfl)

@[simp]
theorem restrict_monodromy : (M.restrict f hD).monodromy = M.monodromy := (rfl)

/-- Restricting along the identity does nothing. -/
@[simp]
theorem restrict_id : M.restrict (MonoidHom.id G) (fun _ _ ↦ rfl) = M := by
  ext <;> simp

/-- Every morphism of `(φ, N, G)`-modules is a morphism of their restrictions. -/
theorem homSubmodule_le_homSubmodule_restrict [SMulCommClass G F L] [SMulCommClass H F L]
    [Module F D'] [IsScalarTower F L D'] :
    M.homSubmodule M' ≤ (M.restrict f hD).homSubmodule (M'.restrict f hD') :=
  fun _ hφ ↦ ⟨hφ.1, hφ.2.1, fun h x ↦ by rw [hD, hD', hφ.2.2]⟩

end Restrict

section Coind

/-! ### Coinduction from a submonoid -/

variable {F : Type*} [CommRing F] [Algebra F L] {σ : L ≃ₐ[F] L} {S : Type*} [SetLike S G]
  [SubmonoidClass S G] {H : S} {W W' : Type*} [AddCommGroup W] [Module L W]
  [DistribMulAction H W] [SMulDistribClass H L W] [AddCommGroup W'] [Module L W']
  [DistribMulAction H W'] [SMulDistribClass H L W']

variable (H) in
/-- The **restriction** of a `(φ, N, G)`-module to a submonoid `H` of `G`, such as the
restriction `D|G_w` from the absolute Galois group of a `p`-adic field to that of a finite
extension. -/
abbrev restrictSubmonoid (E : PhiNGModule σ c G D) : PhiNGModule σ c H D :=
  E.restrict (SubmonoidClass.subtype H) fun h x ↦ by
    rw [SubmonoidClass.coe_subtype, setLike_smul_def H h x]

/-- The **coinduction** of a `(φ, N, H)`-module `M` on `W` from a submonoid `H` of `G` to `G`:
the coinduced semilinear module `TauCeti.SemilinearCoind L H W` of functions `ψ : G → W` with
`ψ (h * g) = h • ψ g`, with the Frobenius and monodromy of `M` applied pointwise. This needs `σ`
to commute with the action of `G` on `L`, and `c` to be fixed by `G`. For a finite extension
`L_w / K_v` of `p`-adic fields it is the induction `Ind_{G_w}^{G_v}` of Betts–Stix, §2.2.3. -/
def coind (M : PhiNGModule σ c H W) (hσ : ∀ (g : G) (a : L), g • σ a = σ (g • a))
    (hc : ∀ g : G, g • c = c) : PhiNGModule σ c G (SemilinearCoind L H W) where
  frobenius := SemilinearCoind.map (σ := (σ : L →+* L)) (fun g a ↦ by simpa using hσ g a)
    M.frobenius fun h x ↦ (M.smul_frobenius h x).symm
  frobenius_bijective := SemilinearCoind.map_bijective _ _ _ M.frobenius_bijective
  monodromy := SemilinearCoind.map (σ := RingHom.id L) (fun _ _ ↦ rfl) M.monodromy
    fun h x ↦ (M.smul_monodromy h x).symm
  monodromy_frobenius ψ := by ext g; simp [M.monodromy_frobenius, hc]
  smul_frobenius k ψ := (SemilinearCoind.map_monoid_smul _ _ _ k ψ).symm
  smul_monodromy k ψ := (SemilinearCoind.map_monoid_smul _ _ _ k ψ).symm

variable (hσ : ∀ (g : G) (a : L), g • σ a = σ (g • a)) (hc : ∀ g : G, g • c = c)
  (M : PhiNGModule σ c H W) (M' : PhiNGModule σ c H W')

@[simp]
theorem coind_frobenius_apply_apply (ψ : SemilinearCoind L H W) (g : G) :
    (M.coind hσ hc).frobenius ψ g = M.frobenius (ψ g) :=
  SemilinearCoind.map_apply_apply ..

@[simp]
theorem coind_monodromy_apply_apply (ψ : SemilinearCoind L H W) (g : G) :
    (M.coind hσ hc).monodromy ψ g = M.monodromy (ψ g) :=
  SemilinearCoind.map_apply_apply ..

variable [SMulCommClass G F L] [Module F W] [IsScalarTower F L W] [Module F W']
  [IsScalarTower F L W']

omit [Module F W] [IsScalarTower F L W] in
variable {M M'} in
/-- Coinduction is functorial: a morphism of `(φ, N, H)`-modules, applied pointwise, is a morphism
of their coinductions. -/
theorem map_mem_homSubmodule_coind {f : W →ₗ[L] W'} (hf : f ∈ M.homSubmodule M') :
    SemilinearCoind.map (σ := RingHom.id L) (fun _ _ ↦ rfl) f (mem_homSubmodule_iff.1 hf).2.2 ∈
      (M.coind hσ hc).homSubmodule (M'.coind hσ hc) :=
  ⟨fun ψ ↦ by ext g; simp [hf.1], fun ψ ↦ by ext g; simp [hf.2.1],
    fun k ψ ↦ SemilinearCoind.map_monoid_smul _ _ _ k ψ⟩

omit [Module F W] [IsScalarTower F L W] in
/-- **Coinduction on morphisms**: a morphism of `(φ, N, H)`-modules, applied pointwise, as a
morphism of their coinductions. -/
def coindHom : M.homSubmodule M' →ₗ[F] (M.coind hσ hc).homSubmodule (M'.coind hσ hc) where
  toFun f := ⟨_, map_mem_homSubmodule_coind hσ hc f.property⟩
  map_add' f f' := by ext ψ g; simp
  map_smul' r f := by ext ψ g; simp

omit [Module F W] [IsScalarTower F L W] in
@[simp]
theorem coindHom_apply_apply_apply (f : M.homSubmodule M') (ψ : SemilinearCoind L H W) (g : G) :
    (coindHom hσ hc M M' f : SemilinearCoind L H W →ₗ[L] SemilinearCoind L H W') ψ g =
      (f : W →ₗ[L] W') (ψ g) :=
  SemilinearCoind.map_apply_apply ..

/-- Coinduction sends the identity morphism to the identity morphism. -/
@[simp]
theorem coindHom_id :
    coindHom hσ hc M M ⟨LinearMap.id, id_mem_homSubmodule M⟩ =
      ⟨LinearMap.id, id_mem_homSubmodule (M.coind hσ hc)⟩ := by
  ext; simp

omit [Module F W] [IsScalarTower F L W] in
/-- Coinduction is compatible with composition of morphisms. -/
theorem coindHom_comp {W'' : Type*} [AddCommGroup W''] [Module L W''] [DistribMulAction H W'']
    [SMulDistribClass H L W''] [Module F W''] [IsScalarTower F L W'']
    {M'' : PhiNGModule σ c H W''} (f : M.homSubmodule M') (f' : M'.homSubmodule M'') :
    coindHom hσ hc M M'' ⟨_, comp_mem_homSubmodule f.property f'.property⟩ =
      ⟨_, comp_mem_homSubmodule (coindHom hσ hc M M' f).property
        (coindHom hσ hc M' M'' f').property⟩ := by
  ext; simp

variable (E : PhiNGModule σ c G D)

/-- **Frobenius reciprocity**: coinduction from `H` to `G` is right adjoint to restriction from
`G` to `H`. A morphism `f` from the restriction of `E` to `M` corresponds to the morphism
`x ↦ (g ↦ f (g • x))` from `E` to the coinduction of `M`; conversely a morphism to the
coinduction gives a morphism to `M` by evaluation at `1`. -/
def homSubmoduleRestrictEquivCoind :
    (E.restrictSubmonoid H).homSubmodule M ≃ₗ[F]
      E.homSubmodule (M.coind hσ hc) where
  toFun f :=
    have hf := mem_homSubmodule_iff.1 f.property
    ⟨SemilinearCoind.lift f.val hf.2.2,
      fun x ↦ by ext g; simpa [E.smul_frobenius] using hf.1 (g • x),
      fun x ↦ by ext g; simpa [E.smul_monodromy] using hf.2.1 (g • x),
      SemilinearCoind.lift_smul _ _⟩
  invFun Φ :=
    have hΦ := mem_homSubmodule_iff.1 Φ.property
    ⟨SemilinearCoind.evalOne L H W ∘ₗ Φ.val, fun x ↦ by simp [hΦ.1 x],
      fun x ↦ by simp [hΦ.2.1 x], SemilinearCoind.evalOne_comp_map_smul hΦ.2.2⟩
  map_add' f f' := by ext x g; simp
  map_smul' r f := by ext x g; simp
  left_inv f := Subtype.ext <| SemilinearCoind.evalOne_comp_lift _ _
  right_inv Φ := Subtype.ext <|
    SemilinearCoind.lift_evalOne_comp (mem_homSubmodule_iff.1 Φ.property).2.2

@[simp]
theorem homSubmoduleRestrictEquivCoind_apply_apply_apply
    (f : (E.restrictSubmonoid H).homSubmodule M) (x : D) (g : G) :
    (homSubmoduleRestrictEquivCoind hσ hc M E f : D →ₗ[L] SemilinearCoind L H W) x g =
      (f : D →ₗ[L] W) (g • x) :=
  SemilinearCoind.lift_apply_apply ..

@[simp]
theorem homSubmoduleRestrictEquivCoind_symm_apply_apply
    (Φ : E.homSubmodule (M.coind hσ hc)) (x : D) :
    ((homSubmoduleRestrictEquivCoind hσ hc M E).symm Φ : D →ₗ[L] W) x =
      (Φ : D →ₗ[L] SemilinearCoind L H W) x 1 :=
  SemilinearCoind.evalOne_apply _

end Coind

section TensorUnit

variable {F : Type*} [CommRing F] [Algebra F L] {σ : L ≃ₐ[F] L}
variable (c)

/-- The **unit** `(φ, N, G)`-module: `L` itself with Frobenius `σ`, monodromy `0` and the given
action of `G`, which has to commute with `σ`. -/
def tensorUnit (hσ : ∀ (g : G) (a : L), g • σ a = σ (g • a)) : PhiNGModule σ c G L where
  frobenius := (σ : L →+* L).toSemilinearMap
  frobenius_bijective := σ.bijective
  monodromy := 0
  monodromy_frobenius x := by simp
  smul_frobenius := hσ
  smul_monodromy g x := by simp

variable {c} (hσ : ∀ (g : G) (a : L), g • σ a = σ (g • a))

@[simp]
theorem tensorUnit_frobenius_apply (a : L) : (tensorUnit c hσ).frobenius a = σ a := (rfl)

@[simp]
theorem tensorUnit_monodromy : (tensorUnit c hσ).monodromy = 0 := (rfl)

/-- The unit module restricted to a submonoid `H` of `G` is the unit module of `H`. -/
@[simp]
theorem restrictSubmonoid_tensorUnit {S : Type*} [SetLike S G] [SubmonoidClass S G] (H : S) :
    (tensorUnit c hσ).restrictSubmonoid H = tensorUnit c fun (h : H) a ↦ hσ h a := by
  ext <;> simp

variable [SMulCommClass G F L]

/-- Multiplication by `a` is an endomorphism of the unit `(φ, N, G)`-module exactly when `a` is
fixed by `σ` and by `G`. -/
theorem mulLeft_mem_endSubalgebra_tensorUnit_iff (a : L) :
    LinearMap.mulLeft L a ∈ (tensorUnit c hσ).endSubalgebra ↔ σ a = a ∧ ∀ g : G, g • a = a := by
  simp only [mem_endSubalgebra_iff, LinearMap.mulLeft_apply, tensorUnit_frobenius_apply, map_mul,
    tensorUnit_monodromy, LinearMap.zero_apply, mul_zero, implies_true, smul_mul', true_and]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, fun g ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun x ↦ by rw [h₁], fun g x ↦ ?_⟩⟩
  · simpa using (h₁ 1).symm
  · simpa using (h₂ g 1).symm
  · rw [h₂]

/-- **The unit object has endomorphism algebra `F`.** If every element of `L` fixed by `σ` comes
from `F`, the endomorphisms of the unit `(φ, N, G)`-module are the multiplications by elements
of `F`. -/
theorem endSubalgebra_tensorUnit_eq_bot (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    (tensorUnit c hσ).endSubalgebra = ⊥ := by
  refine eq_bot_iff.2 fun f hf ↦ ?_
  have hf₁ : σ (f 1) = f 1 := by simpa using ((mem_endSubalgebra_iff.1 hf).1 1).symm
  obtain ⟨a, ha⟩ := hfix _ hf₁
  exact Algebra.mem_bot.2 ⟨a, LinearMap.ext_ring (by simp [← ha, Algebra.smul_def])⟩

end TensorUnit

end PhiNGModule

end TauCeti
