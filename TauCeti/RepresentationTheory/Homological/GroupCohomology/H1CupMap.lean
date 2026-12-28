/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.H1Cup
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Naturality and skew symmetry of the degree-one cup product

The comparison for a change of groups allows simultaneous equivariant maps of
both coefficient representations. The sign for exchanging the factors comes
from the primitive given by their pointwise tensor.
-/

public noncomputable section

universe u

open CategoryTheory MonoidalCategory TauCeti.groupCohomology
open scoped TensorProduct

namespace groupCohomology

variable {k G H : Type u} [CommRing k] [Group G] [Group H]
  {M N : Rep k G} {A B : Rep k H}

variable {P : Rep k G} (f : G →* H) (φ : Rep.res f A ⟶ M) (ψ : Rep.res f B ⟶ N)
  (α : Rep.res f (A ⊗ B) ⟶ P) (β : M ⊗ N ⟶ P)
  (hab : ∀ (a : A) (b : B), α.hom (a ⊗ₜ[k] b) = β.hom (φ.hom a ⊗ₜ[k] ψ.hom b))

include hab in
theorem mapCocycles₂_cup (x : cocycles₁ A) (y : cocycles₁ B) :
    mapCocycles₂ f α (cocycles₁.cup x y) =
      mapCocycles₂ (MonoidHom.id G) (A := M ⊗ N) β
        (cocycles₁.cup (mapCocycles₁ f φ x) (mapCocycles₁ f ψ y)) := by
  apply Subtype.ext
  funext ⟨g, h⟩
  change α.hom (cocycles₁.cup x y (f g, f h)) =
    β.hom (cocycles₁.cup (mapCocycles₁ f φ x) (mapCocycles₁ f ψ y) (g, h))
  rw [cocycles₁.cup_apply, cocycles₁.cup_apply, hab]
  exact congrArg (fun v ↦ β.hom (φ.hom (x (f g)) ⊗ₜ[k] v))
    (Representation.IntertwiningMap.isIntertwining _ _ ψ.hom g (y (f h)))

include hab in
theorem map_H1Cup (x : H1 A) (y : H1 B) :
    map f α 2 (H1Cup x y) = map (MonoidHom.id G) (A := M ⊗ N) β 2
      (H1Cup (map f φ 1 x) (map f ψ 1 y)) := by
  refine H1_induction_on x fun a ↦ H1_induction_on y fun b ↦ ?_
  rw [H1Cup_π, H1π_comp_map_apply, H1π_comp_map_apply, H1Cup_π,
    H2π_comp_map_apply, H2π_comp_map_apply, mapCocycles₂_cup f φ ψ α β hab]

theorem H1Cup_swap (x : H1 M) (y : H1 N) :
    map (MonoidHom.id G) (A := M ⊗ N) (β_ M N).hom 2 (H1Cup x y) = -H1Cup y x := by
  refine H1_induction_on x fun a ↦ H1_induction_on y fun b ↦ ?_
  rw [H1Cup_π, H1Cup_π, H2π_comp_map_apply, ← map_neg, H2π_eq_iff]
  refine ⟨fun g ↦ -(b g ⊗ₜ[k] a g), ?_⟩
  funext ⟨g, h⟩
  simp only [d₁₂_hom_apply, map_neg, Rep.tensor_ρ, (mem_cocycles₁_iff a).mp a.property,
    (mem_cocycles₁_iff b).mp b.property, TensorProduct.tmul_add, TensorProduct.add_tmul,
    Pi.sub_apply]
  refine Eq.trans ?_ (congrArg₂ (fun u v : N ⊗[k] M ↦ u - -v)
    (mapCocycles₂_apply (A := M ⊗ N) (B := N ⊗ M) (MonoidHom.id G) (β_ M N).hom
      (cocycles₁.cup a b) (g, h)).symm (cocycles₁.cup_apply b a (g, h)).symm)
  rw [cocycles₁.cup_apply]
  change _ = N.ρ g (b h) ⊗ₜ[k] a g - -(b g ⊗ₜ[k] M.ρ g (a h))
  erw [TensorProduct.map_tmul (N.ρ g) (M.ρ g)]
  abel

end groupCohomology
