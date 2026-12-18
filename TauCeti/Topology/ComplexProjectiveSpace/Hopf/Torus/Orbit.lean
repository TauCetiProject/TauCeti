/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Borel
public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Torus.Character
public import TauCeti.Topology.VectorBundle.Associated.Circle.Section

/-!
# Weights trivial on a stabilizer vanish on the Borel construction of its orbits

Let `T = (S¹)^ι` be the torus of a finite type `ι`, and let `ETₙ = (S²ⁿ⁺¹)^ι → (CPⁿ)^ι` be its
`n`-th finite model. Write `pᵢ : (CPⁿ)^ι → CPⁿ` for the projections and `c ∈ H²(CPⁿ; ℤ)` for the
first Chern class of the Hopf line (`TauCeti.ComplexProjectiveSpace.hopfLineFirstChernClass`), so
that the weight `a ∈ ℤ^ι` has the class `∑ᵢ aᵢ pᵢ^* c ∈ H²((CPⁿ)^ι; ℤ)`, the first Chern class of
the line of the character `t ↦ ∏ᵢ tᵢ ^ aᵢ`
(`TauCeti.ComplexProjectiveSpace.characterFirstChernClass_torusModel_prod_zpow`).

Let `H` be a subgroup of `T`, and let `M` be a space with a continuous action of `T` and a
continuous `T`-equivariant map `f : M → T ⧸ H`: the orbit `T ⧸ H` itself, or a tube `T ×_H V`
around an orbit with stabilizer `H`. If the character of `a` is trivial on `H`, the class of `a`
pulls back to zero along the projection `π : ETₙ ×_T M → (CPⁿ)^ι` of the finite Borel construction

`π^* (∑ᵢ aᵢ pᵢ^* c) = 0` in `H²(ETₙ ×_T M; ℤ)`

(`singularCohomologyMap_projHom_sum_zsmul_hopfLineFirstChernClass_eq_zero`, in the namespace
`TauCeti.ComplexProjectiveSpace`). The map `[x, v] ↦ [x, χ(f v)]`, with `χ` the character of `a`
read on `T ⧸ H`, is a nowhere-vanishing section of the pulled back line of `a`
(`singularCohomologyMap_projHom_characterFirstChernClass_eq_zero_of_quotient`, in the namespace
`TauCeti.PrincipalBundle`).

Since the equivariant cohomology of `M` is a module over the cohomology of `(CPⁿ)^ι` through `π^*`
and cup product, this says that the weights trivial on `H` act by zero on the equivariant cohomology
of the spaces over `T ⧸ H`. For a closed subgroup `H ≠ T` such nonzero weights exist, so the
equivariant cohomology of an orbit that is not a fixed point is torsion. For instance, for the
circle acting on itself by translation (`H` trivial) every weight vanishes on `ETₙ ×_T S¹`, which is
the `2n`-connected sphere `S²ⁿ⁺¹`; for the circle acting on `S¹ ⧸ μₖ`, the `k`-th roots of unity,
the weight `k` vanishes on the lens space `ETₙ ×_T (S¹ ⧸ μₖ)`. These are the vanishing statements
on orbits on which the localization theorem for torus actions rests: away from the fixed points,
the equivariant cohomology is killed by a product of nonzero weights.

## Main results

* `singularCohomologyMap_projHom_sum_zsmul_hopfLineFirstChernClass_eq_zero`, in the namespace
  `TauCeti.ComplexProjectiveSpace`: a weight whose character is trivial on `H` has class zero on
  the Borel construction of a torus space over `T ⧸ H`.

## References

* M. F. Atiyah and R. Bott, *The moment map and equivariant cohomology*, Topology 23 (1984), 1–28,
  §3.
* D. Quillen, *The spectrum of an equivariant cohomology ring: I*, Annals of Mathematics 94
  (1971), 549–572, §§2–4.
-/

public section

noncomputable section

open Metric

namespace TauCeti.ComplexProjectiveSpace

variable {ι : Type} [Fintype ι] {n : ℕ} {M : Type} [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]

/-- **A weight trivial on a stabilizer vanishes on the Borel construction over its orbit.** Let `H`
be a subgroup of the torus `T = (S¹)^ι` and let `M` be a space with a continuous action of `T` and
a continuous equivariant map `f : M → T ⧸ H`. If the character `t ↦ ∏ᵢ tᵢ ^ aᵢ` of the weight `a`
is trivial on `H`, then the class `∑ᵢ aᵢ pᵢ^* c` of `a` pulls back to zero along the projection
`ETₙ ×_T M → (CPⁿ)^ι` of the `n`-th finite Borel construction. -/
theorem singularCohomologyMap_projHom_sum_zsmul_hopfLineFirstChernClass_eq_zero (a : ι → ℤ)
    {H : Subgroup (ι → sphere (0 : ℂ) 1)} (ha : ∀ t ∈ H, ∏ i, torusCoordinate i t ^ a i = 1)
    {f : M → (ι → sphere (0 : ℂ) 1) ⧸ H} (hf : Continuous f)
    (hfT : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), f (t • v) = t • f v) :
    TopCat.singularCohomologyMap
        (AssociatedBundle.projHom (ι → sphere (0 : ℂ) 1) (MapFiber (torusModelProj ι n)) M) 2
        (∑ i, a i • TopCat.singularCohomologyMap
          (TopCat.ofHom (ContinuousMap.eval (X := fun _ : ι ↦ ComplexProjectiveSpace n) i)) 2
          (hopfLineFirstChernClass n)) = 0 := by
  rw [← characterFirstChernClass_torusModel_prod_zpow]
  -- Evaluation at `t` is a homomorphism on characters, so the product character takes the value
  -- `∏ᵢ tᵢ ^ aᵢ` at `t`.
  let eval (t : ι → sphere (0 : ℂ) 1) : ((ι → sphere (0 : ℂ) 1) →ₜ* Circle) →* Circle :=
    { toFun χ := χ t
      map_one' := rfl
      map_mul' χ ψ := mul_apply χ ψ t }
  refine PrincipalBundle.singularCohomologyMap_projHom_characterFirstChernClass_eq_zero_of_quotient
    _ _ (fun t ht ↦ ?_) hf hfT
  rw [← ha t ht]
  exact (map_prod (eval t) _ _).trans (Finset.prod_congr rfl fun i _ ↦ map_zpow (eval t) _ _)

end TauCeti.ComplexProjectiveSpace
