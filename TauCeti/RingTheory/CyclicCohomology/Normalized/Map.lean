/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.Chains

/-!
# Functoriality of normalized Hochschild chains

An `R`-algebra homomorphism `f : A →ₐ[R] A'` induces the map
`a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ ↦ f a₀ ⊗ f a₁ ⊗ ⋯ ⊗ f aₙ` on normalized Hochschild chains: it preserves the
unit, so it kills degenerate tensors. It commutes with the Hochschild boundary `b`, since `f` is
multiplicative, and with Connes' boundary `B`. So it is a chain map and induces a map on
normalized Hochschild homology. These maps are functorial in `f`.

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
-/

public section

open CategoryTheory

noncomputable section

namespace TauCeti.normalizedHochschildChains

universe u v

variable {R : Type u} {A A' A'' : Type v} [CommRing R] [Ring A] [Ring A'] [Ring A'']
  [Algebra R A] [Algebra R A'] [Algebra R A'']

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
  rw [map, lift_tensor]
  rfl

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
  simp only [LinearMap.comp_apply, map_tensor, AlgHom.coe_comp]
  rfl

/-- The chain map of normalized Hochschild complexes induced by `f`. -/
def chainMap (f : A →ₐ[R] A') : chainComplex R A ⟶ chainComplex R A' :=
  ChainComplex.ofHom (fun n ↦ (chainComplexXIso R A n).hom ≫ ModuleCat.ofHom (map f n) ≫
    (chainComplexXIso R A' n).inv) fun n ↦ by
      rw [← cancel_mono (chainComplexXIso R A' n).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [chainComplex_d_assoc, chainComplex_d, Iso.inv_hom_id_assoc]
      congr 1
      exact ModuleCat.hom_ext (b_comp_map f n)

/-- The components of the induced chain map are the induced maps of chains. -/
theorem chainMap_f (f : A →ₐ[R] A') (n : ℕ) :
    (chainMap f).f n ≫ (chainComplexXIso R A' n).hom =
      (chainComplexXIso R A n).hom ≫ ModuleCat.ofHom (map f n) := by
  simp [chainMap, ChainComplex.ofHom]

/-- The identity homomorphism induces the identity chain map. -/
@[simp]
theorem chainMap_id : chainMap (AlgHom.id R A) = 𝟙 (chainComplex R A) := by
  apply HomologicalComplex.Hom.ext
  funext n
  rw [← cancel_mono (chainComplexXIso R A n).hom, chainMap_f, map_id, HomologicalComplex.id_f,
    Category.id_comp]
  exact Category.comp_id _

/-- The induced chain maps compose. -/
theorem chainMap_comp (g : A' →ₐ[R] A'') (f : A →ₐ[R] A') :
    chainMap (g.comp f) = chainMap f ≫ chainMap g := by
  apply HomologicalComplex.Hom.ext
  funext n
  rw [← cancel_mono (chainComplexXIso R A'' n).hom, chainMap_f, HomologicalComplex.comp_f,
    Category.assoc, chainMap_f, ← Category.assoc, chainMap_f, Category.assoc, map_comp]
  rfl

/-- The map on normalized Hochschild homology induced by `f`. -/
def homologyMap (f : A →ₐ[R] A') (n : ℕ) :
    (chainComplex R A).homology n →ₗ[R] (chainComplex R A').homology n :=
  (HomologicalComplex.homologyMap (chainMap f) n).hom

/-- The underlying chain of the image of a cycle is the image of its underlying chain. -/
theorem iCycles_cyclesMap_chainMap (f : A →ₐ[R] A') (n : ℕ) (z : (chainComplex R A).cycles n) :
    (chainComplexXIso R A' n).hom ((chainComplex R A').iCycles n
      (HomologicalComplex.cyclesMap (chainMap f) n z)) =
      map f n ((chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z)) := by
  have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (chainMap f) n) z
  simp only [ConcreteCategory.comp_apply] at h
  rw [h, ← ConcreteCategory.comp_apply, chainMap_f, ConcreteCategory.comp_apply,
    ModuleCat.ofHom_apply]

/-- The homology map sends the class of a cycle to the class of its image. -/
theorem homologyMap_homologyπ (f : A →ₐ[R] A') (n : ℕ) (z : (chainComplex R A).cycles n) :
    homologyMap f n ((chainComplex R A).homologyπ n z) =
      (chainComplex R A').homologyπ n (HomologicalComplex.cyclesMap (chainMap f) n z) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (chainMap f) n) z
  simp only [ConcreteCategory.comp_apply] at h
  exact h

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
  rw [homologyMap, chainMap_id, HomologicalComplex.homologyMap_id]
  rfl

/-- The induced maps on homology compose. -/
theorem homologyMap_comp (g : A' →ₐ[R] A'') (f : A →ₐ[R] A') (n : ℕ) :
    homologyMap (g.comp f) n = homologyMap g n ∘ₗ homologyMap f n := by
  rw [homologyMap, chainMap_comp, HomologicalComplex.homologyMap_comp]
  rfl

end TauCeti.normalizedHochschildChains
