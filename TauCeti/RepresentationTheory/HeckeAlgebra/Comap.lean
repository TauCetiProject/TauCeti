/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.RepresentationTheory.HeckeAlgebra.ParabolicDescent
import TauCeti.RepresentationTheory.HeckeOperator.Pullback

/-!
# Pulling back Hecke functions along a surjective homomorphism

Let `φ : M →* G` be a surjective homomorphism of groups, `K` a subgroup of `G`, and `L = φ⁻¹(K)`.
Then `f ↦ f ∘ φ` is an isomorphism from the algebra of Hecke functions of `(G, K)` to that of
`(M, L)`. If `π` is a representation of `G`, then the algebra of `(M, L)` acts on the `L`-fixed
vectors of `π ∘ φ` as the algebra of `(G, K)` acts on the `K`-fixed vectors of `π`. In particular
the two representations have the same spherical characters. The main example is an isomorphism `φ`.

The subgroup `L` is a variable, with a proof of `K.comap φ = L`, because in applications it is often
given in another way.

## Main definitions

* `Subgroup.HeckeFunctionAlgebra.comapAlgEquiv`: the isomorphism `f ↦ f ∘ φ`.

## Main results

* `Subgroup.HeckeFunctionAlgebra.comapAlgEquiv_indicatorDoubleCoset`: the indicator of `K φ(m) K`
  corresponds to that of `L m L`.
* `Subgroup.HeckeFunctionAlgebra.isMulCommutative_iff_of_comap_eq`: one algebra is commutative
  exactly when the other is.
* `Representation.heckeOp_comp_comapAlgEquiv`: corresponding functions have the same Hecke operator
  on fixed vectors.
* `Representation.hasSphericalCharacter_comp_iff`: the spherical characters of `π ∘ φ`.
-/

public section

open Function
open scoped Pointwise

variable {G M : Type*} [Group G] [Group M] {K : Subgroup G} {L : Subgroup M} {A : Type*}
  [CommSemiring A] {φ : M →* G}

namespace Subgroup.HeckeFunctionAlgebra

/-- A Hecke function of `(M, φ⁻¹(K))` depends only on the coset of `φ m` in `G ⧸ K`. -/
private theorem apply_eq_of_inv_mul_mem (hL : K.comap φ = L) (f : L.HeckeFunctionAlgebra A)
    {m m' : M} (h : (φ m)⁻¹ * φ m' ∈ K) : f m = f m' := by
  subst hL
  simpa using (f.isHeckeFunction.mul_right m (k := m⁻¹ * m') (by simpa using h)).symm

/-- A Hecke function of `(M, φ⁻¹(K))` descends along a surjective homomorphism `φ : M →* G`. -/
private theorem isHeckeFunction_comp_surjInv (hφ : Surjective φ) (hL : K.comap φ = L)
    (f : L.HeckeFunctionAlgebra A) : K.IsHeckeFunction (f ∘ surjInv hφ) := by
  have hf := f.isHeckeFunction
  have hfφ {m m' : M} := apply_eq_of_inv_mul_mem (m := m) (m' := m') hL f
  have hs (g : G) : φ (surjInv hφ g) = g := surjInv_eq hφ g
  have hmem (m : M) : m ∈ L ↔ φ m ∈ K := by rw [← hL, Subgroup.mem_comap]
  refine Subgroup.isHeckeFunction_iff.2 ⟨?_, fun g k hk ↦ ⟨?_, hfφ (by simp [hs, hk])⟩⟩
  · have hinj : Injective fun q : G ⧸ K ↦ QuotientGroup.mk (s := L) (surjInv hφ q.out) :=
      fun q q' h ↦ by
        rw [← q.out_eq', ← q'.out_eq']
        simpa only [QuotientGroup.eq, hmem, map_mul, map_inv, hs] using h
    refine (hf.finite_support.preimage hinj.injOn).subset fun q hq ↦ ?_
    simpa using hq
  · rw [comp_apply, comp_apply,
      ← hf.mul_left (surjInv hφ g) (k := surjInv hφ k) (by simpa [hmem, hs])]
    exact hfφ (by simp [hs])

variable (A) (hφ : Surjective φ) (hL : K.comap φ = L)

/-- Composition with `φ`, as a homomorphism of algebras: it is parabolic descent for the trivial
subgroup `N` and the trivial weight. -/
private noncomputable def comapAlgHom :
    K.HeckeFunctionAlgebra A →ₐ[A] (K.comap φ).HeckeFunctionAlgebra A :=
  parabolicDescentAlgHom (φ := φ) (N := ⊥)
    (fun _ ↦ (Subgroup.normalizer_eq_top (⊥ : Subgroup G)).ge (Subgroup.mem_top _))
    (fun _ _ hn h ↦ by simpa [Subgroup.mem_bot.1 hn] using h) 1 (fun _ _ ↦ rfl)
    (by simp [hφ.range_eq])

private theorem comapAlgHom_apply (f : K.HeckeFunctionAlgebra A) (m : M) :
    comapAlgHom A hφ f m = f (φ m) := by
  simp [comapAlgHom]

/-- **Hecke functions pull back along a surjective homomorphism** `φ : M →* G`: composition with `φ`
is an isomorphism from the algebra of Hecke functions of `(G, K)` to that of `(M, L)`, where
`L = φ⁻¹(K)`. -/
noncomputable def comapAlgEquiv : K.HeckeFunctionAlgebra A ≃ₐ[A] L.HeckeFunctionAlgebra A where
  toFun f := ⟨f ∘ φ, by
    subst hL
    exact (funext (comapAlgHom_apply A hφ f) : _ = f ∘ φ) ▸ (comapAlgHom A hφ f).isHeckeFunction⟩
  invFun f := ⟨f ∘ surjInv hφ, isHeckeFunction_comp_surjInv hφ hL f⟩
  left_inv f := ext fun g ↦ by simp [surjInv_eq]
  right_inv f := ext fun m ↦ apply_eq_of_inv_mul_mem hL f (by simp [surjInv_eq])
  map_mul' f f' := by
    subst hL
    have h (f : K.HeckeFunctionAlgebra A) (hf) :
        (⟨f ∘ φ, hf⟩ : (K.comap φ).HeckeFunctionAlgebra A) = comapAlgHom A hφ f :=
      ext fun m ↦ (comapAlgHom_apply A hφ f m).symm
    simp only [h, map_mul]
  map_add' f f' := ext fun m ↦ by simp
  map_smul' c f := ext fun m ↦ by simp

/-- The pullback of a Hecke function `f` is `f ∘ φ`. -/
@[simp]
theorem comapAlgEquiv_apply (f : K.HeckeFunctionAlgebra A) (m : M) :
    comapAlgEquiv A hφ hL f m = f (φ m) :=
  (rfl)

/-- The Hecke function on `G` which corresponds to `f` has the value `f m` at `φ m`. -/
@[simp]
theorem comapAlgEquiv_symm_apply_apply (f : L.HeckeFunctionAlgebra A) (m : M) :
    (comapAlgEquiv A hφ hL).symm f (φ m) = f m := by
  rw [← comapAlgEquiv_apply A hφ hL, AlgEquiv.apply_symm_apply]

/-- The pullback of the indicator of `K φ(m) K` is the indicator of `L m L`. -/
@[simp]
theorem comapAlgEquiv_indicatorDoubleCoset (m : M)
    [(ConjAct.toConjAct (φ m) • K).IsFiniteRelIndex K]
    [(ConjAct.toConjAct m • L).IsFiniteRelIndex L] :
    comapAlgEquiv A hφ hL (indicatorDoubleCoset K A (φ m)) = indicatorDoubleCoset L A m := by
  have h (x : M) : φ x ∈ DoubleCoset.doubleCoset (φ m) (K : Set G) K ↔
      x ∈ DoubleCoset.doubleCoset m (L : Set M) L := by
    subst hL
    simpa only [Subgroup.map_comap_eq_self_of_surjective hφ] using
      DoubleCoset.map_mem_doubleCoset_map_iff (K := K.comap φ) (φ.ker_le_comap K) (a := m) (x := x)
  ext x
  classical simp [Set.indicator_apply, h]

/-- The Hecke function on `G` which corresponds to the indicator of `L m L` is the indicator of
`K φ(m) K`. -/
@[simp]
theorem comapAlgEquiv_symm_indicatorDoubleCoset (m : M)
    [(ConjAct.toConjAct (φ m) • K).IsFiniteRelIndex K]
    [(ConjAct.toConjAct m • L).IsFiniteRelIndex L] :
    (comapAlgEquiv A hφ hL).symm (indicatorDoubleCoset L A m) =
      indicatorDoubleCoset K A (φ m) := by
  rw [AlgEquiv.symm_apply_eq, comapAlgEquiv_indicatorDoubleCoset]

include hφ hL in
/-- For `φ : M →* G` surjective and `L = φ⁻¹(K)`, the algebra of Hecke functions of `(M, L)` is
commutative exactly when that of `(G, K)` is. -/
theorem isMulCommutative_iff_of_comap_eq :
    IsMulCommutative (L.HeckeFunctionAlgebra A) ↔ IsMulCommutative (K.HeckeFunctionAlgebra A) :=
  (comapAlgEquiv A hφ hL).symm.toMulEquiv.isMulCommutative

end Subgroup.HeckeFunctionAlgebra

namespace Representation

open Subgroup.HeckeFunctionAlgebra

variable {V : Type*} [AddCommMonoid V] [Module A V] (π : Representation A G V)

/-- On a vector fixed by `K`, the pullback of a Hecke function `f` acts through `π ∘ φ` as `f` acts
through `π`. -/
theorem heckeOp_comp_comapAlgEquiv (hφ : Surjective φ) (hL : K.comap φ = L)
    (f : K.HeckeFunctionAlgebra A) {v : V} (hv : v ∈ weightSpace (π.comp K.subtype) 1) :
    heckeOp (π.comp φ) L (comapAlgEquiv A hφ hL f) v = π.heckeOp K f v := by
  rw [← heckeOperator_apply_eq_heckeOp _ (isHeckeFunction _).finite_support,
    ← heckeOperator_apply_eq_heckeOp _ f.isHeckeFunction.finite_support,
    ← heckeOperator_comp_apply φ (QuotientGroup.mk_surjective.comp hφ)
      (fun g _ hk ↦ f.isHeckeFunction.mul_right g hk) hv, hL]
  exact congr(heckeOperator _ L $(funext fun m ↦ comapAlgEquiv_apply A hφ hL f m) v)

/-- **Spherical characters pull back along a surjective homomorphism** `φ : M →* G`. Let
`L = φ⁻¹(K)`. The algebra of Hecke functions of `(G, K)` acts on the `K`-fixed vectors of `π`
through the character `χ` exactly when that of `(M, L)` acts on the `L`-fixed vectors of `π ∘ φ`
through the character which corresponds to `χ`. -/
theorem hasSphericalCharacter_comp_iff (hφ : Surjective φ) (hL : K.comap φ = L)
    {χ : K.HeckeFunctionAlgebra A →ₐ[A] A} :
    HasSphericalCharacter L (π.comp φ) (χ.comp (comapAlgEquiv A hφ hL).symm.toAlgHom) ↔
      π.HasSphericalCharacter K χ := by
  rw [hasSphericalCharacter_iff, hasSphericalCharacter_iff,
    weightSpace_comp_subtype_one_of_map_eq π (hL ▸ Subgroup.map_comap_eq_self_of_surjective hφ K),
    (comapAlgEquiv A hφ hL).surjective.forall]
  refine and_congr_right fun _ ↦ forall_congr' fun f ↦ forall₂_congr fun v hv ↦ ?_
  rw [heckeOp_comp_comapAlgEquiv π hφ hL f hv]
  simp

end Representation
