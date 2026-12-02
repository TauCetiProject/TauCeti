/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.IsPerfect
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect

/-!
# Continuous `H¹` of a perfect group with trivial coefficients

Let `G` be a perfect topological group, that is `[G, G] = G`, and `X` a topological representation
of `G` on which `G` acts trivially, with no topological hypothesis on `X`. Then
`H¹(G, X) = continuousCohomology 1 X` vanishes. On homogeneous cochains this is visible already on
cocycles: a homogeneous one-cocycle `a` with trivial coefficients is determined by `g ↦ a 1 g`,
and the cocycle equation `a 1 (g h) = a 1 g + a g (g h) = a 1 g + a 1 h` makes this map a
homomorphism to the commutative group `X`, which is trivial for a perfect group. So every
one-cocycle is zero, before passing to classes.

Special linear groups over infinite fields are perfect
(`Matrix.SpecialLinearGroup.isPerfect_of_infinite`), so this applies to `SL₂(ℚ_p)` for every
prime `p`, including `p = 2` and `p = 3`: `H¹(SL₂(ℚ_p), 𝔽_p) = 0`. In degree two the corresponding
group is computed by Moore's theorem from the roots of unity of `ℚ_p` and vanishes only for odd
`p`.

## Main results

* `TopRep.homogeneousCochains.eq_zero_of_d_eq_zero_of_isPerfect`: for a perfect group and a
  trivial action, every homogeneous one-cocycle is zero.
* `TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_one_of_isPerfect`: for a perfect
  group and a trivial action, `H¹(G, X)` vanishes.
* `TauCeti.subsingleton_cohomFp_one_of_isPerfect`: `H¹(G, 𝔽_p) = 0` for a perfect group, as an
  instance.

## References

* J.-P. Serre, *Galois Cohomology*, I §2.2: for a trivial action, `H¹(G, A)` is the group of
  continuous homomorphisms `G → A`.
* C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publ. Math. IHÉS 35 (1968),
  for the degree-two companion over local fields.
-/

public section

open CategoryTheory

namespace TopRep

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {X : TopRep k G}

/-- **Homogeneous one-cocycles of a perfect group with trivial coefficients vanish.** For a
trivial action, `g ↦ a 1 g` is a homomorphism to the commutative group `X`, hence trivial when
`G` is perfect, and `a g₀ g₁ = a 1 (g₀⁻¹ * g₁)`. -/
theorem homogeneousCochains.eq_zero_of_d_eq_zero_of_isPerfect [Group.IsPerfect G]
    (htriv : ∀ (g : G) (x : X.V), X.ρ g x = x) {a : (homogeneousCochains X).X 1}
    (ha : ((homogeneousCochains X).d 1 (1 + 1)).hom a = 0) : a = 0 := by
  -- the values at `(1, g)` form a homomorphism `G →* Multiplicative X.V`
  let f : G →* Multiplicative X.V :=
    MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (a.val 1 g)) fun g h ↦ by
      rw [← ofAdd_add, homogeneousCochains.apply_eq_add_of_d_eq_zero ha 1 g (g * h),
        homogeneousCochains.apply_eq_ρ_apply_one a g (g * h), htriv, inv_mul_cancel_left]
  have hf (g : G) : a.val 1 g = 0 := by
    simpa [f] using congrArg Multiplicative.toAdd (DFunLike.congr_fun (Subsingleton.elim f 1) g)
  refine Subtype.ext (ContinuousMap.ext fun g₀ ↦ ContinuousMap.ext fun g₁ ↦ ?_)
  rw [homogeneousCochains.apply_eq_ρ_apply_one a g₀ g₁, hf, map_zero, Submodule.coe_zero,
    ContinuousMap.zero_apply, ContinuousMap.zero_apply]

end TopRep

namespace TauCeti.ContinuousCohomology

open TopRep

variable {k G : Type*} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- **`H¹` of a perfect group with trivial coefficients vanishes.** For a perfect topological group
`G` and a topological representation `X` on which `G` acts trivially, `H¹(G, X)` is zero: every
homogeneous one-cocycle already vanishes. -/
theorem subsingleton_continuousCohomology_one_of_isPerfect [Group.IsPerfect G] {X : TopRep k G}
    (htriv : ∀ (g : G) (x : X.V), X.ρ g x = x) : Subsingleton (continuousCohomology 1 X) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  set K := homogeneousCochains X
  obtain ⟨z, rfl⟩ := K.homologyπ_surjective 1 x
  have hz : (K.iCycles 1).hom z = 0 :=
    homogeneousCochains.eq_zero_of_d_eq_zero_of_isPerfect htriv (K.d_iCycles_apply (1 + 1) z)
  obtain rfl : z = 0 := K.iCycles_injective 1 (hz.trans (map_zero (K.iCycles 1).hom).symm)
  exact map_zero (K.homologyπ 1).hom

end TauCeti.ContinuousCohomology

namespace TauCeti

universe u

/-- **`H¹(G, 𝔽_p) = 0` for a perfect group `G`**: a perfect group has no nonzero continuous
character to `𝔽_p`. -/
instance subsingleton_cohomFp_one_of_isPerfect (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group.IsPerfect G] : Subsingleton (cohomFp p G 1) :=
  ContinuousCohomology.subsingleton_continuousCohomology_one_of_isPerfect
    (trivialFp_ρ_apply_apply p G)

/-- `H¹(SL₂(ℚ_p), 𝔽_p) = 0` for every prime `p`: `SL₂(ℚ_p)` is perfect. -/
example (p : ℕ) [Fact p.Prime] :
    Subsingleton (cohomFp p (Matrix.SpecialLinearGroup (Fin 2) ℚ_[p]) 1) :=
  inferInstance

end TauCeti
