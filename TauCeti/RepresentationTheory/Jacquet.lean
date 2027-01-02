/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic
public import TauCeti.RepresentationTheory.Coinduced.Reciprocity

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.DiagonalConjugation
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Intertwining.Restriction

/-!
# The unnormalised Jacquet module and its projection

For a ring `K`, a finite linearly ordered index type `m`, and an `R`-linear
representation `ρ` of `GL_m(K)` on an `R`-module `V`, the unnormalised Jacquet module is the
coinvariants module `V_𝒩 = Coinvariants (ρ.comp 𝒩.subtype)` for the upper-unitriangular subgroup
`𝒩 = TauCeti.upperUnitriangularGroup m K`. Since the diagonal torus `𝒯 = m → Kˣ` (embedded via
`Matrix.GeneralLinearGroup.diagonal`) normalises `𝒩`, `ρ` descends to a torus representation
`ρ.jacquetRep` on `V_𝒩`, and the projection `V → V_𝒩` intertwines the two actions of `𝒯`.

More generally, let `N` be a normal subgroup of a subgroup `P` of a group `G`, let `φ : M → P` be a
homomorphism, and let `ρ` be a representation of `G` on `V`. The Jacquet module is then the
representation of `M` along `φ` on the coinvariants `V_N`. For a parabolic subgroup `P` with
unipotent radical `N`, `φ` is the inclusion of a Levi factor.

## Main definitions

* `Representation.jacquetRep`: the diagonal torus representation `ρ_𝒩` on the unnormalised Jacquet
  module `Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)`.
* `Representation.jacquetRepMk`: the projection `V → V_𝒩` as an intertwining map for `𝒯`.
* `Representation.jacquetRepMkUpperTriangular`: the same projection, as an intertwining map for the
  upper triangular matrices.
* `Representation.jacquetRepHomEquiv`, `Representation.jacquetRepCoindHomEquiv`: the universal
  property of `V_𝒩`, and Frobenius reciprocity for coinduction from the upper triangular matrices.
* `Representation.jacquetMk`: the projection `V → V_N` for `N ⊴ P ≤ G` as an intertwining map for a
  homomorphism `M → P`.

## Main results

* `Representation.jacquetRep_apply_mk`:
  `ρ.jacquetRep t (pr_𝒩 v) = pr_𝒩 (ρ (GeneralLinearGroup.diagonal t) v)`.
* `Representation.ker_jacquetRepMk`, `Representation.ker_jacquetMk`,
  `Representation.ker_jacquetMk_subgroupOf`: the kernels of the projections are the spans of the
  vectors `n v - v`, for `n` in `𝒩` and in `N`.
* `Representation.IntertwiningMap.apply_mul_map_mul_apply`: if an intertwining map `pr` from `V`
  along `φ : M → G` kills the vectors `n v - v` for `n` in `N`, then `pr` sends `ρ (n φ(m) g) v` to
  `m (pr (ρ g v))`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups I*, Compositio Math. **40**
  (1980), §2.
* Adapted from `src/Lib/LocalGL/Iwahori/` in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace Representation

variable {R K m V : Type*} [CommRing R] [Ring K] [Fintype m] [LinearOrder m]
  [AddCommGroup V] [Module R V]

/-- The diagonal torus representation `ρ_𝒩` on the unnormalised Jacquet module
`V_𝒩 = Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)`. -/
noncomputable def jacquetRep (ρ : Representation R (GL m K) V) :
    Representation R (m → Kˣ)
      (Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)) where
  toFun t :=
    Coinvariants.lift (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
      ((Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)).comp
        (ρ (GeneralLinearGroup.diagonal t))) fun u ↦ by
      ext v
      have hconj : (TauCeti.UpperUnitriangularGroup.diagGLConj t u : GL m K) =
          GeneralLinearGroup.diagonal t * u.val * (GeneralLinearGroup.diagonal t)⁻¹ :=
        TauCeti.UpperUnitriangularGroup.coe_diagGLConj_apply t u
      have hmul : GeneralLinearGroup.diagonal t * u.val =
          (TauCeti.UpperUnitriangularGroup.diagGLConj t u).val * GeneralLinearGroup.diagonal t := by
        rw [hconj]; group
      have hv : ρ (GeneralLinearGroup.diagonal t) (ρ u.val v) =
          ρ (TauCeti.UpperUnitriangularGroup.diagGLConj t u).val
              (ρ (GeneralLinearGroup.diagonal t) v) := by
        rw [← mul_apply_eq_comp, ← map_mul, hmul, map_mul, mul_apply_eq_comp]
      simpa only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, hv] using
        Coinvariants.mk_self_apply (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
          (TauCeti.UpperUnitriangularGroup.diagGLConj t u) (ρ (GeneralLinearGroup.diagonal t) v)
  map_one' := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ y
    simp [Coinvariants.lift_mk, Module.End.one_eq_id]
  map_mul' t₁ t₂ := by
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ y
    simp [Coinvariants.lift_mk, map_mul, mul_apply_eq_comp]

/-- The diagonal torus action `ρ_𝒩` on a class `pr_𝒩 v` in the unnormalised Jacquet module is
`pr_𝒩 (ρ (GeneralLinearGroup.diagonal t) v)`. -/
@[simp]
theorem jacquetRep_apply_mk (ρ : Representation R (GL m K) V) (t : m → Kˣ) (v : V) :
    ρ.jacquetRep t (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) v) =
      Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
        (ρ (GeneralLinearGroup.diagonal t) v) := by
  simp [jacquetRep]

/-- The projection onto the unnormalised Jacquet module as an intertwining map for the diagonal
torus. -/
noncomputable def jacquetRepMk (ρ : Representation R (GL m K) V) :
    IntertwiningMap (ρ.comp (GeneralLinearGroup.diagonal (R := K) (n := m))) ρ.jacquetRep where
  toLinearMap := Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
  isIntertwining' _ := by
    ext
    simp

/-- The projection `Representation.jacquetRepMk` sends a vector to its class. -/
@[simp]
theorem jacquetRepMk_apply (ρ : Representation R (GL m K) V) (v : V) :
    ρ.jacquetRepMk v = Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) v :=
  (rfl)

/-- The projection `Representation.jacquetRepMk` is surjective. -/
theorem jacquetRepMk_surjective (ρ : Representation R (GL m K) V) :
    Function.Surjective ρ.jacquetRepMk :=
  Coinvariants.mk_surjective _

/-- The kernel of the projection `Representation.jacquetRepMk` is the span of the vectors `u v - v`
with `u` upper unitriangular. -/
theorem ker_jacquetRepMk (ρ : Representation R (GL m K) V) :
    LinearMap.ker ρ.jacquetRepMk.toLinearMap =
      Coinvariants.ker (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) :=
  Submodule.ker_mkQ _

section NormalSubgroup

variable {A G M W : Type*} [CommRing A] [Group G] [Group M] [AddCommGroup W] [Module A W]
  (ρ : Representation A G W) {P : Subgroup G} (N : Subgroup P) [N.Normal] (φ : M →* P)

/-- The projection `W → W_N` onto the coinvariants of a normal subgroup `N` of `P ≤ G`, as an
intertwining map of representations of `M` along `φ : M → P`. For a parabolic subgroup `P` with
unipotent radical `N` and Levi factor `M`, this is the projection onto the unnormalised Jacquet
module. -/
noncomputable def jacquetMk : IntertwiningMap (ρ.comp (P.subtype.comp φ))
    ((toCoinvariants (ρ.comp P.subtype) N).comp φ) :=
  (toCoinvariantsMkQ (ρ.comp P.subtype) N).res φ

/-- The projection `Representation.jacquetMk` sends a vector to its class. -/
@[simp]
theorem jacquetMk_apply (v : W) :
    ρ.jacquetMk N φ v = Coinvariants.mk ((ρ.comp P.subtype).comp N.subtype) v :=
  congrFun (IntertwiningMap.coe_res (toCoinvariantsMkQ (ρ.comp P.subtype) N) φ) v

/-- An element `φ m` of `P` sends the class of `v` under `Representation.jacquetMk` to the class of
`ρ (φ m) v`. -/
theorem toCoinvariants_jacquetMk (m : M) (v : W) :
    toCoinvariants (ρ.comp P.subtype) N (φ m) (ρ.jacquetMk N φ v) =
      Coinvariants.mk ((ρ.comp P.subtype).comp N.subtype) (ρ (φ m) v) := by
  simp

/-- The projection `Representation.jacquetMk` is surjective. -/
theorem jacquetMk_surjective : Function.Surjective (ρ.jacquetMk N φ) := fun x ↦
  (Coinvariants.mk_surjective _ x).imp fun v hv ↦ (ρ.jacquetMk_apply N φ v).trans hv

/-- The kernel of the projection `Representation.jacquetMk` is the span of the vectors `n v - v`
with `n` in `N`, regarded as a subgroup of `G`. -/
theorem ker_jacquetMk : LinearMap.ker (ρ.jacquetMk N φ).toLinearMap =
    Coinvariants.ker (ρ.comp (N.map P.subtype).subtype) := by
  have h : (ρ.comp P.subtype).comp N.subtype =
      (ρ.comp (N.map P.subtype).subtype).comp (P.subtype.subgroupMap N) := by
    ext
    simp
  have hmk : (ρ.jacquetMk N φ).toLinearMap = Coinvariants.mk ((ρ.comp P.subtype).comp N.subtype) :=
    LinearMap.ext (ρ.jacquetMk_apply N φ)
  rw [hmk, ← coinvariantsKer_comp_of_surjective _ _ (P.subtype.subgroupMap_surjective N), ← h]
  exact Submodule.ker_mkQ _

/-- For subgroups `N ≤ P` of `G` with `N` normal in `P`, the kernel of the projection
`Representation.jacquetMk` along `N` is the span of the vectors `n v - v` with `n` in `N`. -/
theorem ker_jacquetMk_subgroupOf {N : Subgroup G} [(N.subgroupOf P).Normal] (hNP : N ≤ P) :
    LinearMap.ker (ρ.jacquetMk (N.subgroupOf P) φ).toLinearMap =
      Coinvariants.ker (ρ.comp N.subtype) := by
  have h := ρ.ker_jacquetMk (N.subgroupOf P) φ
  rwa [Subgroup.map_subgroupOf_eq_of_le hNP] at h

end NormalSubgroup

section Coinvariants

/-- Let `pr` kill the vectors `n v - v` with `n ∈ N`. Then `pr (ρ (n φ(m) g) v) = J m (pr (ρ g v))`
for `n ∈ N`. -/
theorem IntertwiningMap.apply_mul_map_mul_apply {A G M V W : Type*} [CommRing A] [Group G]
    [Monoid M] [AddCommGroup V] [Module A V] [AddCommMonoid W] [Module A W]
    {ρ : Representation A G V} {φ : M →* G} {J : Representation A M W} {N : Subgroup G}
    (pr : IntertwiningMap (ρ.comp φ) J)
    (hN : Coinvariants.ker (ρ.comp N.subtype) ≤ LinearMap.ker pr.toLinearMap) {n : G} (hn : n ∈ N)
    (m : M) (g : G) (v : V) : pr (ρ (n * φ m * g) v) = J m (pr (ρ g v)) := by
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← pr.apply_map_apply]
  exact ρ.map_apply_eq_of_coinvariantsKer_comp_le hN ⟨n, hn⟩ _

end Coinvariants

section UpperTriangular

open TauCeti

variable {R K m V W : Type*} [CommRing R] [CommRing K] [Fintype m] [LinearOrder m]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- The projection onto the unnormalised Jacquet module as an intertwining map for the upper
triangular matrices, which act on the Jacquet module through their diagonal. -/
noncomputable def jacquetRepMkUpperTriangular (ρ : Representation R (GL m K) V) :
    IntertwiningMap (ρ.comp (upperTriangularGroup m K).subtype)
      (ρ.jacquetRep.comp UpperTriangularGroup.diag) where
  toLinearMap := ρ.jacquetRepMk.toLinearMap
  isIntertwining' b := by
    ext v
    have hb : (b : GL m K) * (GeneralLinearGroup.diagonal (UpperTriangularGroup.diag b))⁻¹ ∈
        upperUnitriangularGroup m K :=
      (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff b _).2 rfl
    simpa using ρ.jacquetRepMk.apply_mul_map_mul_apply ρ.ker_jacquetRepMk.ge hb
      (UpperTriangularGroup.diag b) 1 v

/-- The projection `Representation.jacquetRepMkUpperTriangular` sends a vector to its class. -/
@[simp]
theorem jacquetRepMkUpperTriangular_apply (ρ : Representation R (GL m K) V) (v : V) :
    ρ.jacquetRepMkUpperTriangular v =
      Coinvariants.mk (ρ.comp (upperUnitriangularGroup m K).subtype) v :=
  (rfl)

/-- The projections `Representation.jacquetRepMkUpperTriangular` and `Representation.jacquetRepMk`
have the same underlying linear map. So the first is surjective by
`Representation.jacquetRepMk_surjective`, and `Representation.ker_jacquetRepMk` gives its kernel. -/
@[simp]
theorem toLinearMap_jacquetRepMkUpperTriangular (ρ : Representation R (GL m K) V) :
    ρ.jacquetRepMkUpperTriangular.toLinearMap = ρ.jacquetRepMk.toLinearMap :=
  (rfl)

/-- **The universal property of the unnormalised Jacquet module**: the torus maps from `V_𝒩` to `τ`
are the maps from `V` to `τ` that are equivariant for the upper triangular matrices, acting on `τ`
through their diagonal. -/
noncomputable def jacquetRepHomEquiv (ρ : Representation R (GL m K) V)
    (τ : Representation R (m → Kˣ) W) :
    IntertwiningMap ρ.jacquetRep τ ≃ₗ[R]
      IntertwiningMap (ρ.comp (upperTriangularGroup m K).subtype)
        (τ.comp UpperTriangularGroup.diag) where
  toFun f := (f.res UpperTriangularGroup.diag).comp ρ.jacquetRepMkUpperTriangular
  map_add' _ _ := by
    ext
    simp
  map_smul' _ _ := by
    ext
    simp
  invFun f := (Coinvariants.lift _ f.toLinearMap fun u ↦ by
      ext v
      let b : upperTriangularGroup m K :=
        ⟨u, UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup u.property⟩
      have hb : UpperTriangularGroup.diag b = 1 :=
        UpperTriangularGroup.diag_eq_one_iff.2 u.property
      simpa [hb] using f.isIntertwining _ _ b v).intertwiningMap_of_isIntertwiningMap _ _
        fun t y ↦ by
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ y
    simpa using f.isIntertwining _ _ (UpperTriangularGroup.diagonalHom t) v
  left_inv f := by
    ext v
    simp
  right_inv f := by
    ext v
    simp

/-- The map corresponding to `f` is its composite with the projection. -/
@[simp]
theorem jacquetRepHomEquiv_apply_apply (ρ : Representation R (GL m K) V)
    (τ : Representation R (m → Kˣ) W) (f : IntertwiningMap ρ.jacquetRep τ) (v : V) :
    ρ.jacquetRepHomEquiv τ f v =
      f (Coinvariants.mk (ρ.comp (upperUnitriangularGroup m K).subtype) v) := by
  simp [jacquetRepHomEquiv]

/-- The map corresponding to `f` has the value `f v` at the class of `v`. -/
@[simp]
theorem jacquetRepHomEquiv_symm_apply_mk (ρ : Representation R (GL m K) V)
    (τ : Representation R (m → Kˣ) W)
    (f : IntertwiningMap (ρ.comp (upperTriangularGroup m K).subtype)
      (τ.comp UpperTriangularGroup.diag)) (v : V) :
    (ρ.jacquetRepHomEquiv τ).symm f
      (Coinvariants.mk (ρ.comp (upperUnitriangularGroup m K).subtype) v) = f v := by
  simp [jacquetRepHomEquiv]

/-- **Frobenius reciprocity for the unnormalised Jacquet module**: the torus maps from `V_𝒩` to `τ`
correspond to the `GL_m(K)`-maps from `V` to the representation coinduced from the upper triangular
matrices, acting on `τ` through their diagonal. A torus map `f` corresponds to
`v ↦ (g ↦ f (pr_𝒩 (ρ g v)))`. -/
noncomputable def jacquetRepCoindHomEquiv (ρ : Representation R (GL m K) V)
    (τ : Representation R (m → Kˣ) W) :
    IntertwiningMap ρ.jacquetRep τ ≃ₗ[R]
      IntertwiningMap ρ
        (coind (upperTriangularGroup m K).subtype (τ.comp UpperTriangularGroup.diag)) :=
  (ρ.jacquetRepHomEquiv τ).trans (coindLiftEquiv _ _ _)

/-- The map corresponding to `f` sends `v` to the function `g ↦ f (pr_𝒩 (ρ g v))`. -/
@[simp]
theorem jacquetRepCoindHomEquiv_apply_apply (ρ : Representation R (GL m K) V)
    (τ : Representation R (m → Kˣ) W)
    (f : IntertwiningMap ρ.jacquetRep τ) (v : V) (g : GL m K) :
    (ρ.jacquetRepCoindHomEquiv τ f v).val g =
      f (Coinvariants.mk (ρ.comp (upperUnitriangularGroup m K).subtype) (ρ g v)) := by
  simp [jacquetRepCoindHomEquiv]

/-- The torus map corresponding to `Φ` sends the class of `v` to the value of `Φ v` at `1`. -/
@[simp]
theorem jacquetRepCoindHomEquiv_symm_apply_mk (ρ : Representation R (GL m K) V)
    (τ : Representation R (m → Kˣ) W)
    (Φ : IntertwiningMap ρ (coind (upperTriangularGroup m K).subtype
      (τ.comp UpperTriangularGroup.diag))) (v : V) :
    (ρ.jacquetRepCoindHomEquiv τ).symm Φ
      (Coinvariants.mk (ρ.comp (upperUnitriangularGroup m K).subtype) v) = (Φ v).val 1 := by
  simp [jacquetRepCoindHomEquiv]

end UpperTriangular

end Representation
