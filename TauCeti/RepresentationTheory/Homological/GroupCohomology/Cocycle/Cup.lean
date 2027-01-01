/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import TauCeti.RepresentationTheory.Rep.Tensor.Invariant
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# Cup product of two crossed homomorphisms

For representations `M` and `N` of a group `G`, the inhomogeneous cup product sends
`x ∈ Z¹(G, M)` and `y ∈ Z¹(G, N)` to the two-cocycle `(g, h) ↦ x(g) ⊗ g y(h)`.
This representative makes it possible to compare products with connecting maps
computed by lifting cochains.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter V, §3.
-/

public noncomputable section

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace groupCohomology.cocycles₁

variable {k G : Type u} [CommRing k] [Group G] {M N : Rep k G}

/-- The bilinear cup product of two one-cocycles with values in the tensor product
with diagonal action. -/
def cup : cocycles₁ M →ₗ[k] cocycles₁ N →ₗ[k] cocycles₂ (M ⊗ N) :=
  LinearMap.mk₂ k (fun x y ↦ ⟨fun p ↦ x p.1 ⊗ₜ[k] N.ρ p.1 (y p.2), by
    refine (mem_cocycles₂_iff _).2 fun g h j ↦ ?_
    simp only [(mem_cocycles₁_iff x).1 x.property, (mem_cocycles₁_iff y).1 y.property,
      map_mul, mul_apply_eq_comp, Rep.tensor_ρ, map_add,
      TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
    exact congrArg (· + _) (TensorProduct.map_tmul (M.ρ g) (N.ρ g) _ _).symm⟩)
    (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ TensorProduct.add_tmul ..))
    (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ TensorProduct.smul_tmul' ..))
    (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ (congrArg (TensorProduct.tmul k _)
      (map_add _ _ _)).trans (TensorProduct.tmul_add ..)))
    (fun _ _ _ ↦ Subtype.ext (funext fun _ ↦ (congrArg (TensorProduct.tmul k _)
      (map_smul _ _ _)).trans (TensorProduct.tmul_smul ..)))

/-- Evaluate the product on a pair of group elements. -/
@[simp]
theorem cup_apply (x : cocycles₁ M) (y : cocycles₁ N) (p : G × G) :
    cup x y p = x p.1 ⊗ₜ[k] N.ρ p.1 (y p.2) :=
  (rfl)

end groupCohomology.cocycles₁

namespace TauCeti.groupCohomology

open _root_.groupCohomology

variable {k G : Type u} [CommRing k] [Group G] {S : ShortComplex (Rep k G)} {N : Rep k G}

/-- Suppose an invariant `a` lifts to `b` with coboundary represented by `x` in the first
term of a short complex. If the sequence tensored with `N` is short exact, its connecting
map sends the class of `a ⊗ y` to that of `x ∪ y`. -/
theorem δ₁_tensorInvariant_cup (h : (S.map (tensorRight N)).ShortExact)
    (a : S.X₃.ρ.invariants) (b : S.X₂) (hb : S.g.hom b = a)
    (x : cocycles₁ S.X₁) (hx : S.f.hom ∘ x = d₀₁ S.X₂ b) (y : cocycles₁ N) :
    δ h 1 2 rfl (H1π (S.X₃ ⊗ N) (mapCocycles₁ (MonoidHom.id G)
      (N.tensorInvariant a ≫ (β_ N S.X₃).hom) y)) =
      H2π (S.X₁ ⊗ N) (cocycles₁.cup x y) := by
  -- Lift the one-cocycle to the cochain g ↦ b ⊗ y(g).
  refine δ₁_apply h _ (fun g ↦ b ⊗ₜ[k] y g) ?_ (cocycles₁.cup x y) ?_
  · funext g
    rw [Function.comp_apply, mapCocycles₁_apply, MonoidHom.id_apply]
    exact (Representation.IntertwiningMap.rTensor_apply (ρ := N.ρ) S.g.hom _ _).trans
      ((congrArg (· ⊗ₜ[k] y g) hb).trans
        (TauCeti.Rep.tensorInvariant_braiding_hom_apply (N := N) a _).symm)
  · funext ⟨g, l⟩
    have hxg := congrFun hx g
    rw [Function.comp_apply, d₀₁_hom_apply] at hxg
    rw [Function.comp_apply, cocycles₁.cup_apply, d₁₂_hom_apply]
    -- The map on the left is S.f tensored with the identity on N.
    refine (Representation.IntertwiningMap.rTensor_apply (ρ := N.ρ) S.f.hom _ _).trans ?_
    simp only [hxg, (mem_cocycles₁_iff y).1 y.property, TensorProduct.sub_tmul,
      TensorProduct.tmul_add, sub_add_eq_sub_sub, sub_add_cancel]
    exact congrArg (· - _) (TensorProduct.map_tmul (S.X₂.ρ g) (N.ρ g) b (y l)).symm

end TauCeti.groupCohomology
