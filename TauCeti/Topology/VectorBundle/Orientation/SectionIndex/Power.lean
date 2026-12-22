/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.LocalIndex
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree

/-!
# The local index of a section vanishing to a given order

Let `s` be a continuous section of an oriented real plane bundle `E → M` with model fibre `ℂ`,
over a surface `M` with homological orientation `oM`. Suppose that near a point `z`, in a linear
trivialization `e` reading the orientation of the fibres as an orientation `ω` of `ℂ`, the fibre
coordinate of `s` is `u * g ^ m`, where `u` does not vanish at `z` and `g` vanishes at `z`. Then
`s` vanishes to order `m` along the zero set of the defining function `g`, and its
local index at `z` (`TauCeti.VectorBundleOrientation.sectionIndex`) is `m` times the local index of
`g` at `z`
(`TauCeti.VectorBundleOrientation.sectionIndex_eq_mul_localIndex_of_fiberCoord_eq_mul_pow`), for
any homological orientation of `ℂ` selecting `ω` at the origin.

When `g` is transverse, so that its local index is `±1`, this reads the local index of the
section as the multiplicity `m` of the component of the zero set met at `z`, up to the sign of the
crossing. This is how a section of the line `𝒪(Σ mᵢ Cᵢ)` of a weighted divisor, which reads
`v ^ mᵢ` in the normal coordinate `v` of the tube about `Cᵢ`, counts the incidences of a cycle with
the divisor with their multiplicities
(`TauCeti.sectionIndex_pullback_tubeDivisorSection_eq_mul_localIndex`).

The proof composes the local index of the section with that of its fibre coordinate
(`TauCeti.VectorBundleOrientation.sectionIndex_eq_localIndex_fiberCoord`) and the power law for
maps to `ℂ`
(`TauCeti.HomologicalOrientation.localIndex_eq_mul_localIndex_of_eventually_eq_mul_pow`).

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11 (the Euler class and the indices of the zeros of a section).
* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1,
  Section 1 (the order of vanishing of a section along a divisor).
-/

public section

noncomputable section

open Bundle Module Set Topology

namespace TauCeti

namespace VectorBundleOrientation

variable {M E' : Type} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [ChartedSpace E' M] {E : M → Type}
  [TopologicalSpace (TotalSpace ℂ E)] [∀ x, AddCommMonoid (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle ℂ E] [VectorBundle ℝ ℂ E]
  (o : VectorBundleOrientation ℂ E (Fin 2)) (oM : HomologicalOrientation M E' 2) {s : ∀ x, E x}
  (hs : Continuous fun x ↦ TotalSpace.mk' ℂ x (s x))
  (e : Trivialization ℂ (π ℂ E)) [e.IsLinear ℝ]

/-- **The local index of a section vanishing to order `m` along a defining function.** Let `e` be
a linear trivialization of a plane bundle with model fibre `ℂ`, reading the orientation of the
fibres near `z` as an orientation `ω` of `ℂ`, and `U` an open neighbourhood of `z` inside its base
set on which the fibre coordinate of `s` is `u * g ^ m`, with `u z ≠ 0` and `g z = 0`. Then the
local index of `s` at `z` is `m` times the local index of `g` at `z`, for the orientation of `U`
restricted from `oM` and any homological orientation `oℂ` of `ℂ` selecting `ω` at the origin. For
`m = 0` both sides vanish, `s` being nonzero at `z`. -/
theorem sectionIndex_eq_mul_localIndex_of_fiberCoord_eq_mul_pow {z : M}
    (U : TopologicalSpace.Opens M) (hz : z ∈ U) (hUe : (U : Set M) ⊆ e.baseSet)
    {ω : Orientation ℝ ℂ (Fin 2)}
    (ho : ∀ᶠ x in 𝓝 z, ∀ hx : x ∈ e.baseSet, e.mapOrientation (Fin 2) hx (o x) = ω)
    (oℂ : HomologicalOrientation ℂ ℂ 2)
    (hoℂ : oℂ 0 = ω.localOrientation Complex.finrank_real_complex) {u g : C(U, ℂ)} {m : ℕ}
    (hsug : ∀ x : U, (e (TotalSpace.mk' ℂ x.val (s x.val))).2 = u x * g x ^ m)
    (hu : u ⟨z, hz⟩ ≠ 0) (hg : g ⟨z, hz⟩ = 0) :
    o.sectionIndex Complex.finrank_real_complex oM hs z =
      m * (oM.comap U.isOpenEmbedding').localIndex oℂ g ⟨z, hz⟩ := by
  have hcoord : fiberCoord hs e hUe = u * g ^ m :=
    ContinuousMap.ext fun x ↦ (fiberCoord_apply hs e hUe x).trans (hsug x)
  rcases eq_or_ne m 0 with rfl | hm
  · -- The fibre coordinate of `s` at `z` is `u z ≠ 0`.
    rw [Nat.cast_zero, zero_mul]
    refine o.sectionIndex_of_ne_zero _ oM hs fun hsz ↦ hu ?_
    simpa [hcoord] using (fiberCoord_eq_zero_iff hs e hUe ⟨z, hz⟩).2 hsz
  have hsz : s z = 0 := by
    rw [← fiberCoord_eq_zero_iff hs e hUe ⟨z, hz⟩, hcoord]
    simp [hg, zero_pow hm]
  rw [o.sectionIndex_eq_localIndex_fiberCoord Complex.finrank_real_complex oM hs e U hz hsz hUe ho
    oℂ hoℂ]
  exact (oM.comap U.isOpenEmbedding').localIndex_eq_mul_localIndex_of_eventually_eq_mul_pow oℂ
    u.continuous.continuousAt hu hg hm
    (.of_forall fun x ↦ (fiberCoord_apply hs e hUe x).trans (hsug x))

end VectorBundleOrientation

end TauCeti
