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
public import TauCeti.Algebra.Group.Action.MulDistribMulAction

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
(`TauCeti.PhiNGModule.injective_liftBaseChange_homSubmodule`). Consequently
`dim_F Hom(D, D') ≤ dim_L D · dim_L D'` (`TauCeti.PhiNGModule.finrank_homSubmodule_le`) and
`dim_F End(D) ≤ (dim_L D)²` (`TauCeti.PhiNGModule.finrank_endSubalgebra_le`). The proof uses only
the Frobenius, and the action of `G` alone would not suffice. On the unit module `L`, with
`φ = σ` and `N = 0`, multiplication by `a` is an endomorphism exactly when `a` is fixed by `σ` and
by `G` (`TauCeti.PhiNGModule.mulLeft_mem_endSubalgebra_unit_iff`). For `K` a quadratic unramified
extension of `ℚ_p`, the elements of `ℚ_p^nr` fixed by `G_K` form `K`, of dimension `2` over
`ℚ_p`, and only the condition with `σ` cuts them down to `ℚ_p`. In general the unit module has
endomorphism algebra `F` (`TauCeti.PhiNGModule.endSubalgebra_unit_eq_bot`).

A `(φ, N, G)`-module restricts along any monoid homomorphism `H →* G`, for instance to a subgroup
of `G`, keeping its Frobenius and monodromy (`TauCeti.PhiNGModule.restrict`); morphisms restrict
to morphisms.

## Main definitions

* `TauCeti.PhiNGModule σ c G D`: a `(φ, N, G)`-module structure on the `L`-vector space `D`.
* `TauCeti.PhiNGModule.homSubmodule M M'`: the `F`-submodule of morphisms in `D →ₗ[L] D'`.
* `TauCeti.PhiNGModule.endSubalgebra M`: the `F`-subalgebra of endomorphisms in
  `Module.End L D`.
* `TauCeti.PhiNGModule.restrict M f hD`: the restriction of `M` along `f : H →* G`.
* `TauCeti.PhiNGModule.unit`: the unit object `L`, with `φ = σ`, `N = 0` and the given action.

## Main results

* `TauCeti.PhiNGModule.endSubalgebra_le_semilinearCentralizer`: endomorphisms commute with `φ`.
* `TauCeti.PhiNGModule.linearIndependent_of_homSubmodule`: morphisms that are linearly
  independent over `F` are linearly independent over `L`.
* `TauCeti.PhiNGModule.injective_liftBaseChange_homSubmodule`: the natural map
  `L ⊗[F] Hom(D, D') → Hom_L(D, D')` is injective; for `D' = D` this is the map
  `L ⊗[F] End(D) → End_L(D)`, by `TauCeti.PhiNGModule.endSubalgebra_toSubmodule`.
* `TauCeti.PhiNGModule.finrank_homSubmodule_le`, `TauCeti.PhiNGModule.finrank_endSubalgebra_le`:
  `dim_F Hom(D, D') ≤ dim_L D · dim_L D'` and `dim_F End(D) ≤ (dim_L D)²`.
* `TauCeti.PhiNGModule.endSubalgebra_unit_eq_bot`: the unit object has endomorphism algebra `F`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223
  (1994), 321–347.
* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, Definitions 2.6 and
  2.13, Proposition 2.16 and its proof.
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

/-- The Frobenius of a `(φ, N, G)`-module commutes with scalars from `F`, since `σ` fixes them. -/
theorem frobenius_smul_of_tower (M : PhiNGModule σ c G D') (a : F) (x : D') :
    M.frobenius (a • x) = a • M.frobenius x := by
  rw [← algebraMap_smul L a x, M.frobenius.map_smulₛₗ]
  simp [algebraMap_smul]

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
    · simp [hf.1 x, M'.frobenius_smul_of_tower]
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

variable (M M')

/-- **Descent for morphisms.** If every element of `L` fixed by `σ` comes from `F`, a family of
morphisms of `(φ, N, G)`-modules that is linearly independent over `F` is linearly independent
over `L` in `D →ₗ[L] D'`. -/
theorem linearIndependent_of_homSubmodule
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range)
    {ι : Type*} {f : ι → M.homSubmodule M'} (hf : LinearIndependent F f) :
    LinearIndependent L fun i ↦ (f i : D →ₗ[L] D') :=
  linearIndependent_of_intertwining hfix M.frobenius_bijective.surjective (ψ := M'.frobenius)
    (fun i ↦ (f i).property.1) <| hf.map' (M.homSubmodule M').subtype (Submodule.ker_subtype _)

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

end Endomorphism

end CommRing

section Field

variable {F : Type*} [Field F] [Algebra F L] {σ : L ≃ₐ[F] L} [SMulCommClass G F L]
  [Module F D'] [IsScalarTower F L D'] (M : PhiNGModule σ c G D) (M' : PhiNGModule σ c G D')

/-- If every element of `L` fixed by `σ` comes from `F`, the natural map
`L ⊗[F] Hom(D, D') → Hom_L(D, D')` is injective. -/
theorem injective_liftBaseChange_homSubmodule
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    Function.Injective ((M.homSubmodule M').subtype.liftBaseChange L) := by
  let b := Basis.ofVectorSpace F (M.homSubmodule M')
  refine LinearMap.injective_of_linearIndependent (Algebra.TensorProduct.basis L b).span_eq ?_
  convert M.linearIndependent_of_homSubmodule M' hfix b.linearIndependent with i
  simp

/-- If every element of `L` fixed by `σ` comes from `F`, then
`dim_F Hom(D, D') ≤ dim_L D · dim_L D'`, as a bound on the rank. -/
theorem rank_homSubmodule_le [FiniteDimensional L D] [FiniteDimensional L D']
    (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    Module.rank F (M.homSubmodule M') ≤ (finrank L D * finrank L D' : ℕ) := by
  refine rank_le fun s hs ↦ ?_
  have h := (M.linearIndependent_of_homSubmodule M' hfix hs).fintype_card_le_finrank
  rwa [Fintype.card_coe, Module.finrank_linearMap] at h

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

section Unit

variable {F : Type*} [CommRing F] [Algebra F L] {σ : L ≃ₐ[F] L}
variable (c)

/-- The **unit** `(φ, N, G)`-module: `L` itself with Frobenius `σ`, monodromy `0` and the given
action of `G`, which has to commute with `σ`. -/
def unit (hσ : ∀ (g : G) (a : L), g • σ a = σ (g • a)) : PhiNGModule σ c G L where
  frobenius := (σ : L →+* L).toSemilinearMap
  frobenius_bijective := σ.bijective
  monodromy := 0
  monodromy_frobenius x := by simp
  smul_frobenius := hσ
  smul_monodromy g x := by simp

variable {c} (hσ : ∀ (g : G) (a : L), g • σ a = σ (g • a))

@[simp]
theorem unit_frobenius_apply (a : L) : (unit c hσ).frobenius a = σ a := (rfl)

@[simp]
theorem unit_monodromy : (unit c hσ).monodromy = 0 := (rfl)

variable [SMulCommClass G F L]

/-- Multiplication by `a` is an endomorphism of the unit `(φ, N, G)`-module exactly when `a` is
fixed by `σ` and by `G`. -/
theorem mulLeft_mem_endSubalgebra_unit_iff (a : L) :
    LinearMap.mulLeft L a ∈ (unit c hσ).endSubalgebra ↔ σ a = a ∧ ∀ g : G, g • a = a := by
  simp only [mem_endSubalgebra_iff, LinearMap.mulLeft_apply, unit_frobenius_apply, map_mul,
    unit_monodromy, LinearMap.zero_apply, mul_zero, implies_true, smul_mul', true_and]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, fun g ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun x ↦ by rw [h₁], fun g x ↦ ?_⟩⟩
  · simpa using (h₁ 1).symm
  · simpa using (h₂ g 1).symm
  · rw [h₂]

/-- **The unit object has endomorphism algebra `F`.** If every element of `L` fixed by `σ` comes
from `F`, the endomorphisms of the unit `(φ, N, G)`-module are the multiplications by elements
of `F`. -/
theorem endSubalgebra_unit_eq_bot (hfix : ∀ x : L, σ x = x → x ∈ (algebraMap F L).range) :
    (unit c hσ).endSubalgebra = ⊥ := by
  refine eq_bot_iff.2 fun f hf ↦ ?_
  have hf₁ : σ (f 1) = f 1 := by simpa using ((mem_endSubalgebra_iff.1 hf).1 1).symm
  obtain ⟨a, ha⟩ := hfix _ hf₁
  refine Algebra.mem_bot.2 ⟨a, LinearMap.ext fun x ↦ ?_⟩
  rw [Module.algebraMap_end_apply, ← algebraMap_smul L a x, ha, smul_eq_mul, mul_comm,
    ← smul_eq_mul, ← f.map_smul, smul_eq_mul, mul_one]

end Unit

end PhiNGModule

end TauCeti
