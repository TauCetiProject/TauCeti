/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Locus
public import TauCeti.Topology.Algebra.PointTopology.Basic
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Topology.Algebra.Module.PerfectSpace
import TauCeti.RingTheory.Localization.AlgHom
import TauCeti.RingTheory.QuasiFinite.Basic
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing
import TauCeti.Topology.Algebra.PointTopology.Smooth.Basic

/-!
# Neighbourhoods of a smooth point are Zariski dense

Let `K` be a complete nontrivially normed field, `k` a subring of `K`, and `X = Spec A` an integral
affine scheme of finite presentation over `k`. If `X` is smooth over `k` at a `K`-point `x`, then
every neighbourhood of `x` in `X(K)`, for the topology of `K`, is Zariski dense in `X`: a function
`f : A` that vanishes at all `K`-points near `x` is zero
(`TauCeti.PointTopology.eq_zero_of_eventually_apply_eq_zero`). For `k = K` this is a statement about
varieties over `ℝ`, `ℂ` and the nonarchimedean local fields, in every characteristic. The ring `k`
can also be a number field with completion `K`, or the valuation ring of `K`.

The reason is that `X` has étale coordinates near `x`, over which its functions are algebraic, so a
nonzero `f` divides a nonzero polynomial `p` in the coordinates. If `f` vanishes near `x`, then `p`
vanishes at the coordinates of the points near `x`. These fill an open subset of `Kⁿ`, because étale
maps are open on points, and a nonzero polynomial does not vanish on a nonempty open subset of `Kⁿ`.

Neither smoothness at `x` nor completeness can be dropped. The curve `v ^ 2 = u ^ 2 * (u - 1)` over
`ℝ` is integral, but its singular point `(0, 0)` is isolated among the real points, so the nonzero
function `u` vanishes near it. The field `ℚ` with a `p`-adic absolute value is not complete; the
affine curve `v ^ 2 = u ^ 3 - u` is smooth over `ℚ` but has only three rational points, so each of
them is isolated.

## References

* V. Platonov, A. Rapinchuk and I. Rapinchuk, *Algebraic Groups and Number Theory*, vol. 1,
  second edition, §3.1.
-/

public section

open Filter Topology

namespace TauCeti.PointTopology

variable {k K A : Type*} [CommRing k] [NontriviallyNormedField K] [CompleteSpace K] [Algebra k K]
  [FaithfulSMul k K] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FinitePresentation k A]

-- the kernel of a point with values in a field is prime, so smoothness at it makes sense
attribute [local instance] RingHom.ker_isPrime in
/-- **A neighbourhood of a smooth point is Zariski dense.** Let `k` be a subring of a complete
nontrivially normed field `K`, and `A` a finitely presented `k`-algebra that is an integral domain.
Let `x` be a `K`-point of `A` at which `A` is smooth over `k`. An element of `A` that vanishes at
every `K`-point near `x` is zero. If `A` is smooth over `k`, this applies at each of its
`K`-points. -/
theorem eq_zero_of_eventually_apply_eq_zero {x : A →ₐ[k] K}
    [Algebra.IsSmoothAt k (RingHom.ker (x : A →+* K))] {f : A} (hf : ∀ᶠ y in 𝓝 x, y f = 0) :
    f = 0 := by
  have hk := FaithfulSMul.algebraMap_injective k K
  have : IsDomain k := hk.isDomain
  -- `x` extends to a localization `A[1/g]` with étale coordinates, which contains `A`
  obtain ⟨g, hg, n, _, _, _⟩ := Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := k)
    (p := RingHom.ker (x : A →+* K))
  have hg0 : g ≠ 0 := fun h ↦ hg (h ▸ zero_mem _)
  have : IsDomain (Localization.Away g) := Localization.Away.isDomain hg0
  obtain ⟨y, rfl⟩ : x ∈ Set.range fun y : Localization.Away g →ₐ[k] K ↦
      y.comp (IsScalarTower.toAlgHom k A (Localization.Away g)) := by
    rw [IsLocalization.Away.range_comp_toAlgHom g]
    exact isUnit_iff_ne_zero.2 hg
  refine IsLocalization.injective (Localization.Away g)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hg0) ?_
  rw [map_zero]
  by_contra hf0
  -- `f` divides a nonzero polynomial `p` in the coordinates
  obtain ⟨p, hp, hdvd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial (Fin n) k)
    (algebraMap A (Localization.Away g) f)).exists_ne_zero_dvd (mem_nonZeroDivisors_of_ne_zero hf0)
  -- the coordinates of the points near `y` fill a neighbourhood in `Kⁿ`, on which `p` vanishes
  let φ := IsScalarTower.toAlgHom k (MvPolynomial (Fin n) k) (Localization.Away g)
  let e := mvPolynomialHomeomorph k K (Fin n)
  have hpv : ∀ᶠ v in 𝓝 (e (y.comp φ)), MvPolynomial.eval v (p.map (algebraMap k K)) = 0 := by
    refine (e.isOpenMap.comp (φ.isOpenMap_comap_of_smooth
      (RingHom.smooth_algebraMap.2 inferInstance))).nhds_le y (eventually_map.2 ?_)
    filter_upwards [((continuous_comap _).tendsto y).eventually hf] with z hz
    have hzf : z (algebraMap A (Localization.Away g) f) = 0 := by simpa using hz
    rw [Function.comp_apply, MvPolynomial.eval_map, ← MvPolynomial.aeval_def,
      ← mvPolynomialHomeomorph_symm_apply, e.symm_apply_apply]
    simpa [φ, hzf] using map_dvd z hdvd
  exact hp (MvPolynomial.map_injective _ hk
    ((MvPolynomial.eq_C_of_eventually_eval_eq hpv).trans (by simp)))

end TauCeti.PointTopology
