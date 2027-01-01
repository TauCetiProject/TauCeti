/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Pushforward
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.RelationIdeal
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Extension

import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Rep.Tensor.ShortExact

/-!
# Ribet classes are the classes of extensions

Let `G` be a group, `k` a commutative ring, `R` a `k`-algebra and `u : G →* R` a homomorphism,
extended to the algebra map `u : k[G] → R`; for a family of representations
`u_x : G →* GL_n(k)` with a common `n`, take `R = ∏_x M_n(k)` and `u = (u_x)_x`. Let `I ⊆ k[G]`
be the augmentation ideal and `𝔨 = ker u`. The Ribet classes in `H¹(G, V)` relative to
`g ↦ u g - 1` (`TauCeti.ribetClasses`) are the classes of the Ribet cocycles.

In a short exact sequence `0 ⟶ V ⟶ X ⟶ Y ⟶ 0`, a lift `y` of an invariant `z` gives a cocycle `x`
with `f (x g) = g y - y`, whose class is the connecting class `δ z`
(`groupCohomology.exists_comp_eq_d₀₁_and_δ_eq`), and every cocycle of class `δ z` arises so from
some lift (`groupCohomology.exists_lift_comp_eq_d₀₁_of_H1π_eq_δ`). As `f` is injective, `x` is a
Ribet cocycle exactly when `I ∩ 𝔨` kills `y` (`TauCeti.mem_ribetCocycles_iff_of_comp_eq_d₀₁`). So
`δ z` is a Ribet class exactly when some lift of `z` is killed by `I ∩ 𝔨`. As every class is the
connecting class `δ 1` of the extension `0 ⟶ V ⟶ V × k ⟶ k ⟶ 0` of one of its cocycles
(`groupCohomology.δ_cocycleExtensionSES`), the Ribet classes are the classes of the extensions
`0 ⟶ V ⟶ X ⟶ k ⟶ 0` in which some lift of `1` is killed by `I ∩ 𝔨`. When `𝔨 ⊆ I` and `𝔨` acts as
`0` on `V`, such a lift `y` and the image of `V` span `X`, so `𝔨` kills `X`: the Ribet classes are
then the classes of the extensions that `𝔨` kills.

## Main results

* `TauCeti.δ_mem_ribetClasses_iff`: the connecting class `δ z` is a Ribet class exactly when some
  lift of `z` is killed by `I ∩ 𝔨`.
* `TauCeti.mem_ribetClasses_iff_exists_shortExact`: the Ribet classes are the connecting classes
  `δ 1` of the extensions `0 ⟶ V ⟶ X ⟶ k ⟶ 0` in which some lift of `1` is killed by `I ∩ 𝔨`.
* `TauCeti.mem_ribetClasses_iff_exists_shortExact_of_ker_le`: if `𝔨 ⊆ I` and `𝔨` acts as `0` on
  `V`, the Ribet classes are the connecting classes `δ 1` of the extensions killed by `𝔨`.

## References

* The folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207, whose Ribet cocycles are `New.Selmer.ribetCocyclesIn`.
-/

public section

open CategoryTheory groupCohomology Rep

universe u

namespace TauCeti

variable {k G V : Type u} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V} {R : Type*} [Ring R] [Algebra k R] {u : G →* R}

/-- **The connecting class of an extension is a Ribet class exactly when a lift is killed.** Let
`0 ⟶ V ⟶ X ⟶ Y ⟶ 0` be a short exact sequence of representations and `z ∈ Y` invariant. Then the
connecting class `δ z ∈ H¹(G, V)` is a Ribet class relative to `g ↦ u g - 1` exactly when some lift
`y ∈ X` of `z` is killed by every `a ∈ k[G]` with coefficient sum `0` that is killed by the algebra
map of `u`. -/
theorem δ_mem_ribetClasses_iff {X Y : Rep.{u} k G} {i : Rep.of ρ ⟶ X} {p : X ⟶ Y}
    {w : i ≫ p = 0} (hS : (ShortComplex.mk i p w).ShortExact) (z : Y.ρ.invariants) :
    δ hS 0 1 rfl ((H0Iso Y).inv z) ∈ ribetClasses (fun g ↦ u g - 1) ρ ↔
      ∃ y : X, p.hom y = z ∧ ∀ a ∈ RingHom.ker (MonoidAlgebra.augmentation k G) ⊓
        RingHom.ker (MonoidAlgebra.lift k R G u : MonoidAlgebra k G →+* R),
          X.ρ.asAlgebraHom a y = 0 := by
  have hi : Function.Injective i.hom := (Rep.mono_iff_injective _).1 hS.mono_f
  rw [mem_ribetClasses_iff]
  constructor
  · rintro ⟨c, hc, hcx⟩
    obtain ⟨y, hy, hyc⟩ := exists_lift_comp_eq_d₀₁_of_H1π_eq_δ hS z hcx
    exact ⟨y, hy, (mem_ribetCocycles_iff_of_comp_eq_d₀₁ hi hyc).1 hc⟩
  · rintro ⟨y, hy, hkill⟩
    obtain ⟨x, hx, hδ⟩ := exists_comp_eq_d₀₁_and_δ_eq hS z hy
    exact ⟨x, (mem_ribetCocycles_iff_of_comp_eq_d₀₁ hi hx).2 hkill, hδ.symm⟩

/-- **Ribet classes are the classes of extensions with a killed lift of `1`.** A class in
`H¹(G, V)` is a Ribet class relative to `g ↦ u g - 1` exactly when it is the connecting class
`δ 1` of a short exact sequence `0 ⟶ V ⟶ X ⟶ k ⟶ 0` of representations (`G` acting trivially on
`k`) in which some lift `y ∈ X` of `1` is killed by every `a ∈ k[G]` with coefficient sum `0` that
is killed by the algebra map of `u`. -/
theorem mem_ribetClasses_iff_exists_shortExact {x : H1 (Rep.of ρ)} :
    x ∈ ribetClasses (fun g ↦ u g - 1) ρ ↔
      ∃ (X : Rep.{u} k G) (i : Rep.of ρ ⟶ X) (p : X ⟶ trivial k G k) (w : i ≫ p = 0)
        (hS : (ShortComplex.mk i p w).ShortExact),
        (∃ y : X, p.hom y = 1 ∧ ∀ a ∈ RingHom.ker (MonoidAlgebra.augmentation k G) ⊓
          RingHom.ker (MonoidAlgebra.lift k R G u : MonoidAlgebra k G →+* R),
            X.ρ.asAlgebraHom a y = 0) ∧
        δ hS 0 1 rfl ((H0IsoOfIsTrivial (trivial k G k)).inv 1) = x := by
  constructor
  · intro hx
    obtain ⟨c, hc, rfl⟩ := mem_ribetClasses_iff.mp hx
    -- The extension of `c` and the lift `(0, 1)`, whose cocycle is `c`.
    refine ⟨_, _, _, _, cocycleExtensionSES_shortExact c,
      ⟨((0 : V), (1 : k)), cocycleExtensionSES_g_hom_apply c _, ?_⟩,
      δ_cocycleExtensionSES c⟩
    exact (mem_ribetCocycles_iff_of_comp_eq_d₀₁ (f := (cocycleExtensionSES c).f)
      ((Rep.mono_iff_injective _).1 (cocycleExtensionSES_shortExact c).mono_f)
      (cocycleExtensionSES_f_comp c)).1 hc
  · rintro ⟨X, i, p, w, hS, hy, rfl⟩
    rw [H0IsoOfIsTrivial_inv_apply]
    exact (δ_mem_ribetClasses_iff hS _).2 hy

/-- **If `ker u` lies in the augmentation ideal and kills `V`, the Ribet classes are the classes of
the extensions killed by `ker u`.** Suppose every element of `k[G]` killed by the algebra map of `u`
has coefficient sum `0` and acts as `0` on `V`. Then a class in `H¹(G, V)` is a Ribet class
relative to `g ↦ u g - 1` exactly when it is the connecting class `δ 1` of a short exact sequence
`0 ⟶ V ⟶ X ⟶ k ⟶ 0` of representations (`G` acting trivially on `k`) on whose middle term every
element of `k[G]` killed by the algebra map of `u` acts as `0`. -/
theorem mem_ribetClasses_iff_exists_shortExact_of_ker_le
    (hI : RingHom.ker (MonoidAlgebra.lift k R G u : MonoidAlgebra k G →+* R) ≤
      RingHom.ker (MonoidAlgebra.augmentation k G))
    (hρ : RingHom.ker (MonoidAlgebra.lift k R G u : MonoidAlgebra k G →+* R) ≤
      RingHom.ker (ρ.asAlgebraHom : MonoidAlgebra k G →+* Module.End k V))
    {x : H1 (Rep.of ρ)} :
    x ∈ ribetClasses (fun g ↦ u g - 1) ρ ↔
      ∃ (X : Rep.{u} k G) (i : Rep.of ρ ⟶ X) (p : X ⟶ trivial k G k) (w : i ≫ p = 0)
        (hS : (ShortComplex.mk i p w).ShortExact),
        (∀ a ∈ RingHom.ker (MonoidAlgebra.lift k R G u : MonoidAlgebra k G →+* R), ∀ y : X,
          X.ρ.asAlgebraHom a y = 0) ∧
        δ hS 0 1 rfl ((H0IsoOfIsTrivial (trivial k G k)).inv 1) = x := by
  rw [mem_ribetClasses_iff_exists_shortExact]
  constructor
  · rintro ⟨X, i, p, w, hS, ⟨y, hy, hkill⟩, hx⟩
    refine ⟨X, i, p, w, hS, fun a ha e ↦ ?_, hx⟩
    -- `e - (p e) • y` lies in the kernel of `p`, so it is `i v` for some `v ∈ V`.
    obtain ⟨v, hv⟩ := ((exact_iff_function_exact _).1 hS.exact (e - p.hom e • y)).1 (by
      simp [hy])
    -- `a ∈ I ∩ 𝔨` kills `y`, and `a` acts as `0` on `V`.
    have hav : ρ.asAlgebraHom a v = 0 := LinearMap.congr_fun (RingHom.mem_ker.mp (hρ ha)) v
    rw [← sub_add_cancel e (p.hom e • y), ← hv, map_add, ← i.hom.apply_asAlgebraHom]
    simp [hav, hkill a (Submodule.mem_inf.mpr ⟨hI ha, ha⟩)]
  · rintro ⟨X, i, p, w, hS, hkill, hx⟩
    obtain ⟨y, hy⟩ := (Rep.epi_iff_surjective _).1 hS.epi_g 1
    exact ⟨X, i, p, w, hS, ⟨y, hy, fun a ha ↦ hkill a (Submodule.mem_inf.mp ha).2 y⟩, hx⟩

end TauCeti
