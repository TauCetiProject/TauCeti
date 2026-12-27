/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Chains
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Functoriality of normalized Hochschild chains

An `R`-algebra homomorphism `f : A →ₐ[R] A'` induces the map
`a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ ↦ f a₀ ⊗ f a₁ ⊗ ⋯ ⊗ f aₙ` on normalized Hochschild chains: it preserves the
unit, so it kills degenerate tensors. It commutes with the Hochschild boundary `b`, since `f` is
multiplicative, and with Connes' boundary `B`. So it is a chain map and induces a map on
normalized Hochschild homology. These maps are functorial in `f` and commute with Connes' operator
on homology.

## Main definitions

* `TauCeti.normalizedHochschildChains.map f n`: the map on normalized chains of degree `n`.
* `TauCeti.normalizedHochschildChains.chainMap f`: the induced chain map.
* `TauCeti.normalizedHochschildChains.homologyMap f n`: the induced map on homology.

## Main results

* `TauCeti.normalizedHochschildChains.b_comp_map`, `TauCeti.normalizedHochschildChains.B_comp_map`:
  compatibility with `b` and `B`.
* `TauCeti.normalizedHochschildChains.homologyMap_homologyπ_of_chain`: the homology map is
  computed on representing cycles.
* `TauCeti.normalizedHochschildChains.homologyMap_id`,
  `TauCeti.normalizedHochschildChains.homologyMap_comp`: functoriality.
* `TauCeti.normalizedHochschildChains.homologyMap_homologyB`: the homology maps commute with
  Connes' operator `homologyB`.
-/

public section

open CategoryTheory

noncomputable section

namespace TauCeti.normalizedHochschildChains

universe u v w x

section Chains

variable {R : Type u} {A : Type v} {A' : Type w} {A'' : Type x} [CommRing R] [Ring A] [Ring A']
  [Ring A''] [Algebra R A] [Algebra R A'] [Algebra R A'']

/-- The map `a₀ ⊗ ⋯ ⊗ aₙ ↦ f a₀ ⊗ ⋯ ⊗ f aₙ` on normalized Hochschild chains induced by an
algebra homomorphism `f`. -/
def map (f : A →ₐ[R] A') (n : ℕ) :
    normalizedHochschildChains R A n →ₗ[R] normalizedHochschildChains R A' n :=
  lift ⟨(tensor R A' n).compLinearMap fun _ ↦ f.toLinearMap,
    f.toLinearMap.compLinearMap_mem_normalizedHochschildCochains (map_one f)
      (tensor_mem_normalizedHochschildCochains R A' n)⟩

/-- On tensors, the induced map applies `f` to every entry. -/
@[simp]
theorem map_tensor (f : A →ₐ[R] A') (n : ℕ) (a : Fin (n + 1) → A) :
    map f n (tensor R A n a) = tensor R A' n (f ∘ a) := by
  rw [map, lift_tensor, Submodule.coe_mk, MultilinearMap.compLinearMap_apply]
  simp only [AlgHom.toLinearMap_apply, Function.comp_def]

/-- The induced maps commute with the Hochschild boundary. -/
theorem b_comp_map (f : A →ₐ[R] A') (n : ℕ) :
    b R A' n ∘ₗ map f (n + 1) = map f n ∘ₗ b R A n := by
  apply hom_ext
  intro a
  simp only [LinearMap.comp_apply, map_tensor, b_tensor, map_sum, map_zsmul,
    comp_hochschildFace]

/-- The induced maps commute with Connes' boundary. -/
theorem B_comp_map (f : A →ₐ[R] A') (n : ℕ) :
    B R A' n ∘ₗ map f n = map f (n + 1) ∘ₗ B R A n := by
  apply hom_ext
  intro a
  simp only [LinearMap.comp_apply, map_tensor, B_tensor, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.comp_cons, map_one, Function.comp_assoc]

/-- The identity homomorphism induces the identity on chains. -/
@[simp]
theorem map_id (n : ℕ) : map (AlgHom.id R A) n = LinearMap.id := by
  apply hom_ext
  intro a
  simp

/-- The induced maps compose. -/
theorem map_comp (g : A' →ₐ[R] A'') (f : A →ₐ[R] A') (n : ℕ) :
    map (g.comp f) n = map g n ∘ₗ map f n := by
  apply hom_ext
  intro a
  simp only [LinearMap.comp_apply, map_tensor, AlgHom.coe_comp, Function.comp_assoc]

/-- The induced maps compose, on elements. -/
@[simp]
theorem map_comp_apply (g : A' →ₐ[R] A'') (f : A →ₐ[R] A') (n : ℕ)
    (x : normalizedHochschildChains R A n) : map (g.comp f) n x = map g n (map f n x) := by
  rw [map_comp, LinearMap.comp_apply]

end Chains

section Complex

variable {R : Type u} {A A' A'' : Type v} [CommRing R] [Ring A] [Ring A'] [Ring A'']
  [Algebra R A] [Algebra R A'] [Algebra R A'']

/-- The chain map of normalized Hochschild complexes induced by `f`. -/
def chainMap (f : A →ₐ[R] A') : chainComplex R A ⟶ chainComplex R A' :=
  chainMapOfComm (map f) (b_comp_map f)

/-- The components of the induced chain map are the induced maps of chains. -/
theorem chainMap_f (f : A →ₐ[R] A') (n : ℕ) :
    (chainMap f).f n ≫ (chainComplexXIso R A' n).hom =
      (chainComplexXIso R A n).hom ≫ ModuleCat.ofHom (map f n) :=
  chainMapOfComm_f _ _ n

/-- The components of the induced chain map are the induced maps of chains, on elements. -/
@[simp]
theorem chainMap_f_apply (f : A →ₐ[R] A') (n : ℕ) (x : (chainComplex R A).X n) :
    (chainComplexXIso R A' n).hom ((chainMap f).f n x) = map f n ((chainComplexXIso R A n).hom x) :=
  chainMapOfComm_f_apply _ _ n x

/-- The identity homomorphism induces the identity chain map. -/
@[simp]
theorem chainMap_id : chainMap (AlgHom.id R A) = 𝟙 (chainComplex R A) := by
  ext n : 1
  rw [← cancel_mono (chainComplexXIso R A n).hom]
  simp [chainMap_f]

/-- The induced chain maps compose. -/
theorem chainMap_comp (g : A' →ₐ[R] A'') (f : A →ₐ[R] A') :
    chainMap (g.comp f) = chainMap f ≫ chainMap g := by
  ext n : 1
  rw [← cancel_mono (chainComplexXIso R A'' n).hom]
  simp [chainMap_f, reassoc_of% chainMap_f, map_comp]

/-- The map on normalized Hochschild homology induced by `f`. -/
def homologyMap (f : A →ₐ[R] A') (n : ℕ) :
    (chainComplex R A).homology n →ₗ[R] (chainComplex R A').homology n :=
  (HomologicalComplex.homologyMap (chainMap f) n).hom

/-- The linear map underlying the map on homology of `chainMap f` is `homologyMap f n`. -/
theorem hom_homologyMap_chainMap (f : A →ₐ[R] A') (n : ℕ) :
    (HomologicalComplex.homologyMap (chainMap f) n).hom = homologyMap f n :=
  (rfl)

/-- The underlying chain of the image of a cycle is the image of its underlying chain. -/
theorem iCycles_cyclesMap_chainMap (f : A →ₐ[R] A') (n : ℕ) (z : (chainComplex R A).cycles n) :
    (chainComplexXIso R A' n).hom ((chainComplex R A').iCycles n
      (HomologicalComplex.cyclesMap (chainMap f) n z)) =
      map f n ((chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z)) :=
  iCycles_cyclesMap_chainMapOfComm _ _ n z

/-- The homology map sends the class of a cycle to the class of its image. -/
@[simp]
theorem homologyMap_homologyπ (f : A →ₐ[R] A') (n : ℕ) (z : (chainComplex R A).cycles n) :
    homologyMap f n ((chainComplex R A).homologyπ n z) =
      (chainComplex R A').homologyπ n (HomologicalComplex.cyclesMap (chainMap f) n z) :=
  HomologicalComplex.moduleCat_homologyMap_homologyπ (chainMap f) n z

/-- The homology map is computed by `map f` on any representing cycles. -/
theorem homologyMap_homologyπ_of_chain (f : A →ₐ[R] A') {n : ℕ}
    {z : (chainComplex R A).cycles n} {w : (chainComplex R A').cycles n}
    (h : (chainComplexXIso R A' n).hom ((chainComplex R A').iCycles n w) =
      map f n ((chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z))) :
    homologyMap f n ((chainComplex R A).homologyπ n z) = (chainComplex R A').homologyπ n w := by
  rw [homologyMap_homologyπ]
  congr 1
  exact cycles_ext R A' (by rw [iCycles_cyclesMap_chainMap, h])

/-- The identity homomorphism induces the identity on homology. -/
@[simp]
theorem homologyMap_id (n : ℕ) : homologyMap (AlgHom.id R A) n = LinearMap.id := by
  rw [homologyMap, chainMap_id, HomologicalComplex.homologyMap_id, ModuleCat.hom_id]

/-- The induced maps on homology compose. -/
theorem homologyMap_comp (g : A' →ₐ[R] A'') (f : A →ₐ[R] A') (n : ℕ) :
    homologyMap (g.comp f) n = homologyMap g n ∘ₗ homologyMap f n := by
  simp only [homologyMap, chainMap_comp, HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp]

/-- The induced maps on homology compose, on elements. -/
@[simp]
theorem homologyMap_comp_apply (g : A' →ₐ[R] A'') (f : A →ₐ[R] A') (n : ℕ)
    (h : (chainComplex R A).homology n) :
    homologyMap (g.comp f) n h = homologyMap g n (homologyMap f n h) := by
  rw [homologyMap_comp, LinearMap.comp_apply]

/-- **Connes' operator is natural**: the map on normalized Hochschild homology induced by `f`
commutes with `homologyB : HH_n → HH_{n+1}`. -/
theorem homologyMap_comp_homologyB (f : A →ₐ[R] A') (n : ℕ) :
    homologyMap f (n + 1) ∘ₗ homologyB R A n = homologyB R A' n ∘ₗ homologyMap f n := by
  ext h
  obtain ⟨z, rfl⟩ := (chainComplex R A).moduleCat_homologyπ_surjective n h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, homologyB_homologyπ,
    homologyMap_homologyπ, homologyMap_homologyπ]
  refine (homologyB_homologyπ_of_chain R A' ?_).symm
  rw [iCycles_cyclesMap_chainMap, iCycles_cyclesMap_chainMap, iCycles_cyclesB]
  exact (LinearMap.congr_fun (B_comp_map f n) _).symm

/-- Connes' operator is natural, on elements. -/
@[simp]
theorem homologyMap_homologyB (f : A →ₐ[R] A') (n : ℕ) (h : (chainComplex R A).homology n) :
    homologyMap f (n + 1) (homologyB R A n h) = homologyB R A' n (homologyMap f n h) :=
  LinearMap.congr_fun (homologyMap_comp_homologyB f n) h

end Complex

end TauCeti.normalizedHochschildChains
