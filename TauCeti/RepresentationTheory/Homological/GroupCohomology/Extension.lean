/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence

import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle
import TauCeti.RepresentationTheory.Rep.Tensor.ShortExact

/-!
# One-cocycles and extensions of the trivial representation

Let `G` be a group, `k` a commutative ring and `A` a representation of `G` over `k`. A one-cocycle
`c : G → A` defines the extension `0 ⟶ A ⟶ A × k ⟶ k ⟶ 0` of the trivial representation `k` by
`A`, with `g (a, t) = (ρ g a + t • c g, t)` (`groupCohomology.cocycleExtension`); the lift `(0, 1)`
of `1` has coboundary `g ↦ (c g, 0)`, so the connecting homomorphism sends `1 ∈ H⁰(G, k)` to the
class of `c`, and every class in `H¹(G, A)` is the class of an extension. Conversely, in any short
exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0`, a lift `y` of an invariant `z` gives a cocycle `x` of `X₁`
with `f (x g) = g y - y`, whose class is `δ z`; Mathlib's `groupCohomology.δ₀_apply` computes `δ z`
from such an `x`, and exactness provides it. Conversely every cocycle of class `δ z` arises so from
some lift of `z`, since changing the lift by `f v` changes `x` by the coboundary of `v`.

Tau Ceti's `Representation.cocycleExtension` is the analogous extension of a trivial representation
`W` by a family `W →ₗ[F] ρ.periodCocycles B` of period-trivialized cocycles over a field `F`; the
construction here takes an arbitrary one-cocycle over a commutative ring and quotient `k`, as
needed for the connecting homomorphism `H⁰(G, k) ⟶ H¹(G, A)`.

## Main definitions

* `groupCohomology.cocycleExtension`: the representation on `A × k` defined by a one-cocycle.
* `groupCohomology.cocycleExtensionSES`: the short exact sequence `0 ⟶ A ⟶ A × k ⟶ k ⟶ 0`.

## Main results

* `groupCohomology.cocycleExtensionSES_shortExact`: the sequence is short exact.
* `groupCohomology.cocycleExtensionSES_X₂_ρ_apply`: the action on its middle term.
* `groupCohomology.δ_cocycleExtensionSES`: its connecting homomorphism sends `1` to the class
  of `c`.
* `groupCohomology.exists_comp_eq_d₀₁_and_δ_eq`: the connecting class of an invariant `z` is the
  class of the cocycle `x` with `f (x g) = g y - y`, for any lift `y` of `z`.
* `groupCohomology.exists_lift_comp_eq_d₀₁_of_H1π_eq_δ`: every cocycle `c` of class `δ z` has
  `f (c g) = g y - y` for some lift `y` of `z`.
-/

public section

open CategoryTheory Rep

universe u

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G] {A : Rep.{u} k G}

/-- The **extension of the trivial representation `k` by `A` defined by a one-cocycle `c`**: the
representation of `G` on `A × k` with `g (a, t) = (ρ g a + t • c g, t)`. -/
noncomputable def cocycleExtension (c : cocycles₁ A) : Representation k G (A × k) where
  toFun g := ((A.ρ g).coprod (LinearMap.toSpanSingleton k A (c g))).prod (LinearMap.snd k A k)
  map_one' := LinearMap.ext fun p ↦ Prod.ext (by simp) rfl
  map_mul' g h := LinearMap.ext fun p ↦ Prod.ext (by
    simp [cocycles₁_map_mul, smul_add, add_assoc]) rfl

/-- The action on the extension of a one-cocycle `c`: `g (a, t) = (ρ g a + t • c g, t)`. -/
@[simp]
theorem cocycleExtension_apply (c : cocycles₁ A) (g : G) (p : A × k) :
    cocycleExtension c g p = (A.ρ g p.1 + p.2 • c g, p.2) := by
  simp [cocycleExtension]

/-- The **short exact sequence `0 ⟶ A ⟶ A × k ⟶ k ⟶ 0` of a one-cocycle `c`**, with `G` acting on
`A × k` through `groupCohomology.cocycleExtension c` and trivially on `k`; the maps are
`a ↦ (a, 0)` and `(a, t) ↦ t`. The body is exposed so that statements can name the endpoints of
its connecting homomorphism. -/
@[expose] noncomputable def cocycleExtensionSES (c : cocycles₁ A) : ShortComplex (Rep.{u} k G) where
  X₁ := A
  X₂ := Rep.of (cocycleExtension c)
  X₃ := trivial k G k
  f := ofHom <| (LinearMap.inl k A k).intertwiningMap_of_isIntertwiningMap _ _ fun g a ↦ by
    simp
  g := ofHom <| (LinearMap.snd k A k).intertwiningMap_of_isIntertwiningMap _ _ fun g p ↦ by
    simp
  -- `(a, 0)` has second coordinate `0`.
  zero := by
    ext a
    rfl

/-- The first map of the sequence of a cocycle is `a ↦ (a, 0)`. -/
@[simp]
theorem cocycleExtensionSES_f_hom_apply (c : cocycles₁ A) (a : A) :
    (cocycleExtensionSES c).f.hom a = ((a, 0) : A × k) :=
  rfl

/-- The last map of the sequence of a cocycle is `(a, t) ↦ t`. -/
@[simp]
theorem cocycleExtensionSES_g_hom_apply (c : cocycles₁ A) (p : A × k) :
    (cocycleExtensionSES c).g.hom p = p.2 :=
  rfl

/-- The action on the middle term of the sequence of a one-cocycle `c` is
`g (a, t) = (ρ g a + t • c g, t)`. -/
@[simp]
theorem cocycleExtensionSES_X₂_ρ_apply (c : cocycles₁ A) (g : G) (p : A × k) :
    (cocycleExtensionSES c).X₂.ρ g p = (A.ρ g p.1 + p.2 • c g, p.2) :=
  cocycleExtension_apply c g p

/-- The sequence `0 ⟶ A ⟶ A × k ⟶ k ⟶ 0` of a one-cocycle is short exact. -/
theorem cocycleExtensionSES_shortExact (c : cocycles₁ A) : (cocycleExtensionSES c).ShortExact where
  exact := (exact_iff_function_exact _).2 (Function.Exact.inl_snd (R := k) (M := A) (N := k))
  mono_f := (Rep.mono_iff_injective _).2 LinearMap.inl_injective
  epi_g := (Rep.epi_iff_surjective _).2 LinearMap.snd_surjective

/-- In the sequence of a one-cocycle `c`, the lift `(0, 1)` of `1` has coboundary
`g ↦ (c g, 0)`, the image of `c`. -/
theorem cocycleExtensionSES_f_comp (c : cocycles₁ A) :
    (cocycleExtensionSES c).f.hom ∘ ⇑c =
      (d₀₁ (cocycleExtensionSES c).X₂).hom ((0 : A), (1 : k)) := by
  funext g
  -- The goal applies `f` to `c g : A` and is type-correct only up to `X₁ = A`, which blocks `rw`;
  -- `change` states it in the coordinates of `A × k`.
  change ((c g, 0) : A × k) = cocycleExtension c g (0, 1) - (0, 1)
  simp

/-- **The extension of a one-cocycle represents its cohomology class.** The connecting
homomorphism of the sequence `0 ⟶ A ⟶ A × k ⟶ k ⟶ 0` of a one-cocycle `c` sends
`1 ∈ H⁰(G, k)` to the class of `c` in `H¹(G, A)`. -/
@[simp]
theorem δ_cocycleExtensionSES (c : cocycles₁ A) :
    δ (cocycleExtensionSES_shortExact c) 0 1 rfl
        ((H0Iso (trivial k G k)).inv ⟨1, fun _ ↦ by simp⟩) = H1π A c :=
  -- `δ₀_apply` gives the class of the cocycle `⟨⇑c, _⟩`, which is `c`.
  (δ₀_apply _ _ ((0 : A), (1 : k)) (cocycleExtensionSES_g_hom_apply c _) (⇑c)
    (cocycleExtensionSES_f_comp c)).trans rfl

/-- **The connecting class of an invariant through a lift.** Let `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short
exact sequence of representations, `z ∈ X₃` invariant and `y ∈ X₂` a lift of `z`. Then there is a
one-cocycle `x` of `X₁` with `f (x g) = g y - y` for all `g`, and `δ z` is the class of `x`. -/
theorem exists_comp_eq_d₀₁_and_δ_eq {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact)
    (z : S.X₃.ρ.invariants) {y : S.X₂} (hy : S.g.hom y = z) :
    ∃ x : cocycles₁ S.X₁, S.f.hom ∘ ⇑x = (d₀₁ S.X₂).hom y ∧
      δ hS 0 1 rfl ((H0Iso S.X₃).inv z) = H1π S.X₁ x := by
  -- Each `g y - y` lies in the kernel of `S.g`, which is the image of `S.f`.
  choose x hx using fun g : G ↦ ((exact_iff_function_exact S).1 hS.exact
    ((d₀₁ S.X₂).hom y g)).1 (by
      rw [d₀₁_hom_apply]
      simp [hom_comm_apply, hy, z.property g])
  have hx' : S.f.hom ∘ x = (d₀₁ S.X₂).hom y := funext hx
  exact ⟨⟨x, mem_cocycles₁_of_comp_eq_d₀₁ hS hx'⟩, hx', δ₀_apply hS z y hy x hx'⟩

/-- **Every cocycle representing a connecting class comes from a lift.** Let
`0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` be a short exact sequence of representations, `z ∈ X₃` invariant and `c`
a one-cocycle of `X₁` whose class is `δ z`. Then some lift `y ∈ X₂` of `z` has
`f (c g) = g y - y` for all `g`. -/
theorem exists_lift_comp_eq_d₀₁_of_H1π_eq_δ {S : ShortComplex (Rep.{u} k G)} (hS : S.ShortExact)
    (z : S.X₃.ρ.invariants) {c : cocycles₁ S.X₁}
    (hc : H1π S.X₁ c = δ hS 0 1 rfl ((H0Iso S.X₃).inv z)) :
    ∃ y : S.X₂, S.g.hom y = z ∧ S.f.hom ∘ ⇑c = (d₀₁ S.X₂).hom y := by
  obtain ⟨y₀, hy₀⟩ := (Rep.epi_iff_surjective _).1 hS.epi_g z
  obtain ⟨x, hx, hδ⟩ := exists_comp_eq_d₀₁_and_δ_eq hS z hy₀
  -- `c - x` is the coboundary of some `v`, so `c` is the cocycle of the lift `y₀ + f v`.
  rw [hδ, H1π_eq_iff] at hc
  obtain ⟨v, hv⟩ := LinearMap.mem_range.1 hc
  refine ⟨y₀ + S.f.hom v, ?_, funext fun g ↦ ?_⟩
  · rw [map_add, hy₀, ← Rep.comp_apply, S.zero]
    simp
  · have hcg : c g = x g + (S.X₁.ρ g v - v) := by
      rw [← d₀₁_hom_apply, hv, Pi.sub_apply]
      abel
    have hxg := congrFun hx g
    simp only [Function.comp_apply, d₀₁_hom_apply] at hxg ⊢
    simp only [hcg, map_add, map_sub, hxg, hom_comm_apply]
    abel

end groupCohomology
