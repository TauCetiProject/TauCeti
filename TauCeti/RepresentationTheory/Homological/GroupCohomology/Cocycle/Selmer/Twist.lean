/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
public import TauCeti.RepresentationTheory.MulDefectTwist

/-!
# Selmer modules of twists by maps that are multiplicative only modulo an ideal

Let `G` be a group, `R` a commutative ring, `ρ : G →* Mₙ(R)` and `ψ : G → R` a map that need not
be multiplicative, with multiplicativity defect ideal `𝔡 = (ψ(g)ψ(h) - ψ(gh) : g, h ∈ G)`
(`TauCeti.mulDefectIdeal ψ`). Every map `z : G → Mⁿ` with `z(gh) = z(g) + ψ(g)ρ(g) z(h)` takes
values in `Bⁿ`, for `B` the submodule of the `R`-module `M` killed by `𝔡`
(`TauCeti.apply_apply_mem_torsionBySet_mulDefectIdeal`). So the Selmer module of the cocycles
`G → Mⁿ` for the twist is that of the cocycles `G → Bⁿ`
(`TauCeti.cocycleSelmerModuleTwistEquiv`). When moreover `ψ(1) = 1`, the twist on `Bⁿ` is the
representation `TauCeti.twistRepresentationPi`.

## Main definitions

* `TauCeti.cocycleSelmerModuleTwistEquiv`: the Selmer modules of the twist with coefficients `Bⁿ`
  and `Mⁿ` are isomorphic.

## References

* B. Mazur and K. Rubin, *Organizing the arithmetic of elliptic curves*, Adv. Math. 198 (2005),
  504–546, and J. Nekovář, *Selmer complexes*, Astérisque 310 (2006), §6.1 and Theorem 7.8.6:
  Selmer modules presented by a matrix, the setting in which these statements are used; they do
  not treat the defect ideal itself.
* The formal proof of the one-matrix presentation of these Selmer modules,
  `New.Selmer.exists_matrix_selmerAtPoint_equiv` in the file
  `New/Congruences/Selmer/OneSystem.lean` of the folder `grh` of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.
-/

public section

noncomputable section

open Submodule
open scoped Matrix.Module

namespace TauCeti

section Matrix

variable {G R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {n : Type*} [Fintype n] [DecidableEq n] [Group G] [TopologicalSpace G]

/-- Composition with the inclusion `Bⁿ → Mⁿ` is bijective on the Selmer modules of the twist. -/
private theorem bijective_cocycleSelmerModuleMap_twist (ψ : G → R) (ρ : G →* Matrix n n R)
    (X : Set G) (L : Set (G →₀ Matrix n n R)) :
    Function.Bijective (cocycleSelmerModuleMap R (fun g ↦ ψ g • ρ g) X L
      ((torsionBySet R M (mulDefectIdeal ψ)).subtype.mapMatrixModule n)) := by
  have hinj := LinearMap.mapMatrixModule_injective (ι := n)
    (torsionBySet R M (mulDefectIdeal ψ)).injective_subtype
  refine ⟨cocycleSelmerModuleMap_injective R hinj, fun c ↦ ⟨⟨fun g p ↦
    ⟨_, apply_apply_mem_torsionBySet_mulDefectIdeal
      (apply_mul_of_mem_cocycleSelmerModule c.property) g p⟩,
    (comp_mem_cocycleSelmerModule_iff hinj).1 c.property⟩, Subtype.ext ?_⟩⟩
  -- composing with `Bⁿ → Mⁿ` forgets the membership proofs, giving back `c`
  ext
  simp

/-- **Selmer modules of a twist.** For `ρ : G →* Mₙ(R)` and `ψ : G → R`, composition with the
inclusion `Bⁿ → Mⁿ`, `B` the submodule of `M` killed by the defect ideal of `ψ`, is an isomorphism
from the Selmer module of the cocycles `G → Bⁿ` for `g ↦ ψ(g)ρ(g)` vanishing on `X` and obeying `L`
onto that of the cocycles `G → Mⁿ`: every cocycle with values in `Mⁿ` takes values in `Bⁿ`. When
`ψ(1) = 1`, the matrices `ψ(g)ρ(g)` act on `Bⁿ` as `TauCeti.twistRepresentationPi` does. -/
def cocycleSelmerModuleTwistEquiv (ψ : G → R) (ρ : G →* Matrix n n R) (X : Set G)
    (L : Set (G →₀ Matrix n n R)) :
    cocycleSelmerModule R (n → torsionBySet R M (mulDefectIdeal ψ)) (fun g ↦ ψ g • ρ g) X L ≃ₗ[R]
      cocycleSelmerModule R (n → M) (fun g ↦ ψ g • ρ g) X L :=
  LinearEquiv.ofBijective _ (bijective_cocycleSelmerModuleMap_twist ψ ρ X L)

/-- The isomorphism composes a cocycle with the inclusion `Bⁿ → Mⁿ`. -/
@[simp]
theorem coe_cocycleSelmerModuleTwistEquiv_apply (ψ : G → R) (ρ : G →* Matrix n n R) (X : Set G)
    (L : Set (G →₀ Matrix n n R))
    (c : cocycleSelmerModule R (n → torsionBySet R M (mulDefectIdeal ψ)) (fun g ↦ ψ g • ρ g) X L)
    (g : G) (p : n) :
    (cocycleSelmerModuleTwistEquiv ψ ρ X L c : G → n → M) g p =
      ((c : G → n → torsionBySet R M (mulDefectIdeal ψ)) g p : M) := by
  rw [cocycleSelmerModuleTwistEquiv, LinearEquiv.ofBijective_apply]
  exact congr_fun (congr_fun (coe_cocycleSelmerModuleMap_apply R c) g) p

/-- The inverse isomorphism reads a cocycle with values in `Mⁿ` as one with values in `Bⁿ`. -/
@[simp]
theorem coe_cocycleSelmerModuleTwistEquiv_symm_apply (ψ : G → R) (ρ : G →* Matrix n n R)
    (X : Set G) (L : Set (G →₀ Matrix n n R))
    (c : cocycleSelmerModule R (n → M) (fun g ↦ ψ g • ρ g) X L) (g : G) (p : n) :
    (((cocycleSelmerModuleTwistEquiv ψ ρ X L).symm c :
      G → n → torsionBySet R M (mulDefectIdeal ψ)) g p : M) = (c : G → n → M) g p := by
  rw [← coe_cocycleSelmerModuleTwistEquiv_apply, LinearEquiv.apply_symm_apply]

end Matrix

end TauCeti
