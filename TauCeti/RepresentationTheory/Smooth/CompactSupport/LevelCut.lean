/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactSupport.ConvIndicator

/-!
# Cutting a level after removing a group component

Suppose `p : G →* H` reads one component of a group element and `q : G → G` removes it.
Replacing each group element in a finite linear combination by its image under `q`, and
cutting the level `K` to `K ∩ p⁻¹(J)`, cuts the original test function off to `p⁻¹(J)`.
The hypotheses are imposed only on the support of the group-algebra element: removal must
preserve its right `K`-coset, and the image under `p` of the resulting element must belong to `J`.

This is the algebraic change of test functions used when an auxiliary local level is imposed
in a trace comparison. The adelic instance removes a place together with its conjugate.

## Attribution

The test-function identity follows `New.convIndicator_mapDomain_offPlace` in
`src/Lib/Adelic/TraceFormula/OffPlace.lean` of [ShortProof], grh-lean
(https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0). Here it is proved for arbitrary groups
and semiring coefficients, using Tau Ceti's convolution-indicator API.
-/

public section

open MonoidAlgebra LocallyConstant TauCeti

namespace OpenSubgroup

/-- **Cutting a test function after removing a component.** If `q` sends each supported group
element to the same right `K`-coset and into `p⁻¹(J)`, the test function at
`L = K ∩ p⁻¹(J)` of the pushed-forward group-algebra element is the original test function
restricted to `p⁻¹(J)`. No injectivity of `q` is required. -/
theorem convIndicator_mapDomain_eq_indicator {R G H : Type*} [Semiring R] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
    (K L : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hL : IsCompact (L : Set G))
    (p : G →* H) (J : Subgroup H) (hLK : L.toSubgroup = K.toSubgroup ⊓ J.comap p)
    (q : G → G) (a : R[G])
    (hq : ∀ b ∈ a.coeff.support, b⁻¹ * q b ∈ K)
    (hJq : ∀ b ∈ a.coeff.support, p (q b) ∈ J) :
    ⇑(convIndicator R L hL (mapDomain q a) : LocallyConstant G R) =
      (p ⁻¹' (J : Set H)).indicator (convIndicator R K hK a : LocallyConstant G R) := by
  classical
  funext x
  have hmem (b : G) (hb : b ∈ a.coeff.support) :
      (q b)⁻¹ * x ∈ L.toSubgroup ↔ b⁻¹ * x ∈ K.toSubgroup ∧ p x ∈ J := by
    rw [hLK]
    have hcoset : (q b)⁻¹ * x ∈ K.toSubgroup ↔ b⁻¹ * x ∈ K.toSubgroup := by
      simpa only [mul_assoc, mul_inv_cancel_left] using
        (K.toSubgroup.mul_mem_cancel_left (hq b hb) :
          (b⁻¹ * q b) * ((q b)⁻¹ * x) ∈ K.toSubgroup ↔ (q b)⁻¹ * x ∈ K.toSubgroup).symm
    simp only [Subgroup.mem_inf, Subgroup.mem_comap, map_mul, map_inv,
      J.mul_mem_cancel_left (J.inv_mem (hJq b hb)), hcoset]
  simp only [convIndicator_apply, coeff_mapDomain, ← Finsupp.mapDomain_comp,
    Finsupp.mapDomain_apply, Finsupp.sum, Function.comp_apply, Set.indicator_apply,
    Set.mem_preimage, SetLike.mem_coe]
  split_ifs with hx
  · apply Finset.sum_congr rfl
    intro b hb
    simp only [Finsupp.single_apply, QuotientGroup.eq, hmem b hb, hx, and_true]
  · apply Finset.sum_eq_zero
    intro b hb
    simp only [Finsupp.single_apply, QuotientGroup.eq, hmem b hb, hx, and_false, ite_false]

end OpenSubgroup
