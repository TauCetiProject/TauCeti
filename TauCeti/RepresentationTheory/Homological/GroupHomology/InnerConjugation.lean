/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupHomology.LongExactSequence
import TauCeti.RepresentationTheory.Homological.GroupHomology.Induced.Basic
import TauCeti.RepresentationTheory.Induction.DimensionShift

/-!
# Inner automorphisms act trivially on group homology

The inner endomorphism `x ↦ g⁻¹ * x * g` and the coefficient action `A.ρ g⁻¹` induce
the identity on every `Hₙ(G, A)`. In degree zero this is the defining coinvariant relation.
In higher degrees, the connecting map of the downward dimension-shifting sequence is
injective and natural for the inner compatible pair.

Consequently two compatible pairs `H → G` conjugate by an element of `G` induce the same map on
homology (`TauCeti.groupHomology.map_eq_of_conj`).

The argument is the homological counterpart of the dimension-shifting proof in
`TauCeti.RepresentationTheory.Homological.GroupCohomology.InnerConjugation`.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter III, §8, Proposition 8.3.
-/

public section

open CategoryTheory Limits Rep

namespace TauCeti.groupHomology

open _root_.groupHomology

universe u

variable {k G : Type u} [CommRing k] [Group G]
  (g : G) (φ : G →* G) (hφ : ∀ x, φ x = g⁻¹ * x * g)

include hφ in
/-- The coefficient morphism for the inner homological pair acts by `g⁻¹`. -/
def innerConjCoeff (A : Rep k G) : A ⟶ res φ A :=
  Rep.ofHom ⟨A.ρ g⁻¹, fun x ↦ by
    simp only [MonoidHom.comp_apply, hφ, ← Module.End.mul_eq_comp, ← map_mul]
    congr 1
    group⟩

/-- The underlying linear map of the inner coefficient morphism is `A.ρ g⁻¹`. -/
@[simp]
theorem innerConjCoeff_hom_toLinearMap (A : Rep k G) :
    (innerConjCoeff g φ hφ A).hom.toLinearMap = A.ρ g⁻¹ := by
  rfl

/-- The inner homological coefficient morphism acts by `A.ρ g⁻¹`. -/
@[simp]
theorem innerConjCoeff_hom_apply (A : Rep k G) (a : A) :
    (innerConjCoeff g φ hφ A).hom a = A.ρ g⁻¹ a := by
  rfl

/-- Inner coefficient maps are natural in the coefficient representation. -/
private theorem innerConjCoeff_naturality {X Y : Rep k G} (f : X ⟶ Y) :
    innerConjCoeff g φ hφ X ≫ resMap φ f = f ≫ innerConjCoeff g φ hφ Y := by
  ext a
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap,
    LinearMap.coe_comp, Representation.IntertwiningMap.coe_toLinearMap,
    Function.comp_apply, resMap_hom_toLinearMap]
  rw [innerConjCoeff_hom_apply, innerConjCoeff_hom_apply]
  exact hom_comm_apply f g⁻¹ a

/-- The inner coefficient maps give a morphism to the restricted short complex. -/
private def innerConjCoeffShortComplex (X : ShortComplex (Rep k G)) :
    X ⟶ X.map (resFunctor φ) where
  τ₁ := innerConjCoeff g φ hφ X.X₁
  τ₂ := innerConjCoeff g φ hφ X.X₂
  τ₃ := innerConjCoeff g φ hφ X.X₃
  comm₁₂ := innerConjCoeff_naturality g φ hφ X.f
  comm₂₃ := innerConjCoeff_naturality g φ hφ X.g

/-- The inner pair is the identity on degree-zero homology. -/
private theorem map_innerConjCoeff_zero (A : Rep k G) :
    map φ (innerConjCoeff g φ hφ A) 0 = 𝟙 _ := by
  rw [← cancel_epi (H0π A), H0π_comp_map, Category.comp_id,
    ← cancel_mono (H0Iso A).hom, Category.assoc, H0π_comp_H0Iso_hom]
  ext a
  exact Representation.Coinvariants.mk_self_apply A.ρ g⁻¹ a

/-- Dimension shifting transports inner triviality from degree zero to every degree. -/
private theorem map_innerConjCoeff (n : ℕ) :
    ∀ A : Rep k G, map φ (innerConjCoeff g φ hφ A) n = 𝟙 _ := by
  induction n with
  | zero => exact map_innerConjCoeff_zero g φ hφ
  | succ n ih =>
    intro A
    let X := dimensionShiftDownSES A
    have hX : X.ShortExact := dimensionShiftDownSES_shortExact A
    have : Mono (δ hX (n + 1) n rfl) :=
      mono_δ_of_isZero hX n (isZero_indBot_succ A.V n)
    rw [← cancel_mono (δ hX (n + 1) n rfl)]
    calc map φ (innerConjCoeff g φ hφ A) (n + 1) ≫ δ hX (n + 1) n rfl
        = δ hX (n + 1) n rfl ≫ map φ (innerConjCoeff g φ hφ X.X₁) n :=
          (δ_naturality φ hX hX (innerConjCoeffShortComplex g φ hφ X) (n + 1) n rfl).symm
      _ = 𝟙 _ ≫ δ hX (n + 1) n rfl := by
        rw [ih, Category.id_comp, Category.comp_id]

include hφ in
/-- Inner automorphisms induce the identity on group homology in every degree.
The coefficient morphism acts by `g⁻¹` for the homomorphism `x ↦ g⁻¹ * x * g`. -/
theorem map_eq_id_of_inner (A : Rep k G) (f : A ⟶ res φ A)
    (hf : ∀ a, f.hom a = A.ρ g⁻¹ a) (n : ℕ) : map φ f n = 𝟙 _ := by
  have : f = innerConjCoeff g φ hφ A := by
    ext a
    exact hf a
  rw [this]
  exact map_innerConjCoeff g φ hφ n A

/-- **Conjugate compatible pairs induce the same map on homology.** Let `φ, ψ : H →* G` satisfy
`ψ x = g⁻¹ * φ x * g`, and let `f` and `f'` be coefficient morphisms from `A` to the restrictions of
`B` along `φ` and `ψ`, with `f' a = g⁻¹ • f a`. Then `(φ, f)` and `(ψ, f')` induce the same map
`Hₙ(H, A) ⟶ Hₙ(G, B)`. -/
theorem map_eq_of_conj {H : Type u} [Group H] {A : Rep k H} {B : Rep k G} {φ ψ : H →* G} (g : G)
    (f : A ⟶ res φ B) (f' : A ⟶ res ψ B) (h : ∀ x, ψ x = g⁻¹ * φ x * g)
    (hf : f'.hom.toLinearMap = B.ρ g⁻¹ ∘ₗ f.hom.toLinearMap) (n : ℕ) :
    map φ f n = map ψ f' n := by
  let c : G →* G := (MulAut.conj g⁻¹).toMonoidHom
  have hc (x : G) : c x = g⁻¹ * x * g := by simp [c]
  rw [← Category.comp_id (map φ f n), ← map_innerConjCoeff g c hc n B, ← map_comp]
  refine map_congr (MonoidHom.ext fun x ↦ by simp [hc, h]) ?_ n
  rw [Rep.hom_comp_toLinearMap, resMap_hom_toLinearMap, innerConjCoeff_hom_toLinearMap, hf]

end TauCeti.groupHomology
