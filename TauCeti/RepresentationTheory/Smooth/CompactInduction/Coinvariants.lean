/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius

/-!
# Vanishing of the coinvariants of a compact induction

Let `H` be an open subgroup of a topological group `G`, `τ` a smooth representation of `H`, and `N`
a subgroup of `G`. The representation `c-Ind_H^G τ` is spanned by the translates `g · w` of the
vectors `w` of `τ`, and for `h ∈ H` with `g h g⁻¹ ∈ N` the vector `g · (h w - w)` vanishes in the
`N`-coinvariants of `c-Ind_H^G τ`. So these coinvariants are zero as soon as, for each `g ∈ G`, the
coinvariants of `τ` under `H ∩ g⁻¹ N g` are zero. If `G = P H` for a subgroup `P` normalizing `N`,
it is enough that the coinvariants of `τ` under `H ∩ N` are zero.

When `N` is the unipotent radical of a parabolic subgroup `P` of a reductive `p`-adic group, this is
a criterion for the Jacquet module of a compactly induced representation to vanish. The condition
`G = P H` then comes from an Iwasawa decomposition.

## Main results

* `Representation.coinvariantsKer_compactInduction_eq_top`: the criterion for a general `N`.
* `Representation.coinvariantsKer_compactInduction_eq_top_of_normalizer`: the criterion when `G` is
  the product of the normalizer of `N` and `H`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren 335,
  Springer, 2006, §11.
-/

public section

open scoped Pointwise

namespace Representation

/-- Let `f` be an `H`-map from a representation `τ` of `H` to a representation `π` of `G`. If the
coinvariants of `τ` under `{h ∈ H | g h g⁻¹ ∈ N}` are zero, then the translates `π g (f w)` vanish
in the coinvariants of `π` under `N`. -/
private theorem apply_intertwiningMap_mem_coinvariantsKer {A G W U : Type*} [CommRing A]
    [Group G] [AddCommGroup W] [Module A W] [AddCommGroup U] [Module A U] {H N : Subgroup G}
    {τ : Representation A H W} {π : Representation A G U} (f : IntertwiningMap τ (π.comp H.subtype))
    {g : G}
    (h : Coinvariants.ker
      (τ.comp ((N.comap (MulAut.conj g).toMonoidHom).subgroupOf H).subtype) = ⊤) (w : W) :
    π g (f w) ∈ Coinvariants.ker (π.comp N.subtype) := by
  refine coinvariantsKer_map_le (k := A) (K := A) _ (fun x ↦ ⟨g * x.val * g⁻¹, x.property⟩)
    (π g ∘ₗ f.toLinearMap) (fun x v ↦ ?_)
    (Submodule.mem_map_of_mem (h ▸ Submodule.mem_top : w ∈ _))
  refine (congrArg (π g) (f.isIntertwining _ _ x v)).trans ?_
  simp [← mul_apply_eq_comp, ← map_mul]

variable {A G W : Type*} [CommRing A] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup W] [Module A W] {H : Subgroup G} {τ : Representation A H W} [IsSmooth τ]

/-- **Vanishing of the coinvariants of a compact induction.** Let `H` be an open subgroup of `G`,
`τ` a smooth representation of `H`, and `N` a subgroup of `G`. If for every `g ∈ G` the coinvariants
of `τ` under `{h ∈ H | g h g⁻¹ ∈ N}` are zero, then the coinvariants of `c-Ind_H^G τ` under `N` are
zero. -/
theorem coinvariantsKer_compactInduction_eq_top (hH : IsOpen (H : Set G)) {N : Subgroup G}
    (h : ∀ g : G, Coinvariants.ker
      (τ.comp ((N.comap (MulAut.conj g).toMonoidHom).subgroupOf H).subtype) = ⊤) :
    Coinvariants.ker (V := τ.compactInduction.toSubmodule)
      (τ.compactInduction.toRepresentation.comp N.subtype) = ⊤ := by
  have key (g : G) (w : W) := apply_intertwiningMap_mem_coinvariantsKer
    (U := τ.compactInduction.toSubmodule) (π := τ.compactInduction.toRepresentation)
    (compactInductionUnit (τ := τ) hH) (h g) w
  refine top_le_iff.mp ((span_range_compactInduction_compactInductionUnit_eq_top (τ := τ) hH
    (Submodule.span_univ (R := A) (M := W))).ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨p, rfl⟩
  exact key p.1 p.2

/-- **Vanishing of the coinvariants of a compact induction, for a decomposed group.** Let `H` be an
open subgroup of `G`, `τ` a smooth representation of `H`, and `N` a subgroup of `G`. If `G` is the
product of the normalizer of `N` and `H`, and the coinvariants of `τ` under `H ∩ N` are zero, then
the coinvariants of `c-Ind_H^G τ` under `N` are zero. -/
theorem coinvariantsKer_compactInduction_eq_top_of_normalizer (hH : IsOpen (H : Set G))
    {N : Subgroup G} (hG : ∀ g : G, ∃ p ∈ Subgroup.normalizer (N : Set G), ∃ x ∈ H, p * x = g)
    (h : Coinvariants.ker (τ.comp (N.subgroupOf H).subtype) = ⊤) :
    Coinvariants.ker (V := τ.compactInduction.toSubmodule)
      (τ.compactInduction.toRepresentation.comp N.subtype) = ⊤ := by
  refine coinvariantsKer_compactInduction_eq_top hH fun g ↦ ?_
  obtain ⟨p, hp, x, hx, rfl⟩ := hG g
  -- The operator `τ x⁻¹` carries the coinvariant kernel of `H ∩ N` to that of `x⁻¹ (H ∩ N) x`.
  have hN : (N.comap (MulAut.conj (p * x)).toMonoidHom).subgroupOf H =
      MulAut.conj (⟨x, hx⟩⁻¹ : H) • N.subgroupOf H := by
    ext y
    simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_subgroupOf,
      ← Subgroup.mem_normalizer_iff.mp hp, ← map_inv]
  rw [hN, ← map_coinvariantsKer_comp_subtype, h, Submodule.map_top, LinearMap.range_eq_top]
  exact (τ.apply_bijective _).2

end Representation
