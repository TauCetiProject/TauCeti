/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.PositiveDefinite.PositiveType
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Unitary.PositiveDefinite
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.InnerProductSpace.Continuous
import TauCeti.RepresentationTheory.Continuous.InvariantComplement
import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic
import TauCeti.RepresentationTheory.Continuous.WithLpProd

/-!
# Pure positive-definite functions and irreducible unitary representations

For a topological group `G`, the extreme points of the convex set `P₁(G)` of normalized continuous
functions of positive type (`TauCeti.positiveTypeOne`), for real convex combinations, are the
*pure* functions of positive type. They are exactly the coefficients of irreducible
representations: a normalized continuous function of positive type is an extreme point of `P₁(G)`
if and only if its GNS representation is topologically irreducible
(`Matrix.PosSemidef.mem_extremePoints_positiveTypeOne_iff`). By
`TauCeti.extremePoints_positiveTypeOne_subset_extremePoints_positiveTypeLeOne`, such coefficients
are also extreme in `P≤1(G)`.

The two directions of the characterization are proved for arbitrary unitary representations.

* If `ξ` is a cyclic unit vector with continuous orbit of a unitary representation `π` on a
  Hilbert space and its coefficient `g ↦ ⟪ξ, π g ξ⟫` is extreme, then `π` is topologically
  irreducible. A nontrivial
  closed invariant subspace `W` splits `ξ` into nonzero components in `W` and `Wᗮ`, and the
  normalized coefficients of the components write the coefficient of `ξ` as a proper convex
  combination. Were it trivial, the component of `ξ` in `W` would be a multiple of `ξ`, since
  `ξ` is cyclic, which puts `ξ` in `W`. This direction holds over any `RCLike` field.
* Conversely, every continuous coefficient of a unit vector in a topologically irreducible
  unitary representation on a complex Hilbert space is extreme. The key fact is a rigidity of such
  coefficients: if `η` is a vector of another unitary representation `ρ` with the same
  coefficient as `ξ`, then for every operator `S` commuting with `ρ` the function
  `g ↦ ⟪η, S (ρ g η)⟫` is a scalar multiple of the coefficient of `ξ`
  (`ContRepresentation.IsTopologicallyIrreducible.exists_inner_map_eq_mul_inner`). Indeed the
  GNS construction gives an isometric intertwiner `K` with `K ξ = η`, and `K† S K` commutes with
  `π`, so it is a scalar by Schur's lemma. A decomposition `φ = a φ₁ + b φ₂` is realized by the
  vector `η` of the direct sum of the GNS representations of `a φ₁` and `b φ₂`, and taking for
  `S` the projection onto the first summand shows `a φ₁ = c φ`.

## Main declarations

* `ContRepresentation.IsUnitary.inner_map_mem_positiveTypeOne`: coefficients of unit vectors of
  unitary representations lie in `P₁(G)` when they are continuous.
* `ContRepresentation.IsUnitary.isTopologicallyIrreducible_of_mem_extremePoints`: a unitary
  representation with a cyclic vector with continuous orbit whose coefficient is extreme is
  topologically irreducible.
* `ContRepresentation.IsTopologicallyIrreducible.unitarilyEquivalent_gnsRepresentation`: an
  irreducible unitary representation is unitarily equivalent to the GNS representation of the
  coefficient of any nonzero vector.
* `ContRepresentation.IsTopologicallyIrreducible.exists_inner_map_eq_mul_inner`: rigidity of
  coefficients of irreducible unitary representations.
* `ContRepresentation.IsTopologicallyIrreducible.mem_extremePoints_positiveTypeOne`: continuous
  coefficients of unit vectors of irreducible unitary representations are extreme.
* `Matrix.PosSemidef.mem_extremePoints_positiveTypeOne_iff`: a normalized continuous function of
  positive type is extreme exactly when its GNS representation is topologically irreducible.
* `TauCeti.one_mem_extremePoints_positiveTypeOne`: the constant function `1` is pure.

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Appendix C.5, Theorem C.5.2.
-/

public section

open InnerProductSpace
open scoped ComplexOrder

namespace ContRepresentation

section RCLike

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [NormedAddCommGroup V]
  [InnerProductSpace 𝕜 V] {π : ContRepresentation 𝕜 G V}

namespace IsUnitary

/-- The coefficient of a nonzero vector `v` of a unitary representation, divided by `‖v‖ ^ 2`,
lies in `P₁(G)` when it is continuous. -/
theorem smul_inner_map_mem_positiveTypeOne (hπ : π.IsUnitary) {v : V} (hv : v ≠ 0)
    (hcont : Continuous fun g ↦ ⟪v, π g v⟫_𝕜) :
    (‖v‖ ^ 2)⁻¹ • (fun g ↦ ⟪v, π g v⟫_𝕜) ∈ TauCeti.positiveTypeOne 𝕜 G := by
  refine TauCeti.mem_positiveTypeOne.2 ⟨hcont.const_smul _, ?_, ?_⟩
  · exact (hπ.posSemidef_inner_map_inv_mul v).inv_mul_smul (by positivity)
  · have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    simp [inner_self_eq_norm_sq_to_K, RCLike.real_smul_eq_coe_mul, hv']

/-- The coefficient `g ↦ ⟪ξ, π g ξ⟫` of a unit vector of a unitary representation lies in `P₁(G)`
when it is continuous. -/
theorem inner_map_mem_positiveTypeOne (hπ : π.IsUnitary) {ξ : V} (hξ : ‖ξ‖ = 1)
    (hcont : Continuous fun g ↦ ⟪ξ, π g ξ⟫_𝕜) :
    (fun g ↦ ⟪ξ, π g ξ⟫_𝕜) ∈ TauCeti.positiveTypeOne 𝕜 G := by
  simpa [hξ] using hπ.smul_inner_map_mem_positiveTypeOne (norm_ne_zero_iff.1 (by simp [hξ])) hcont

/-- If the coefficient of a cyclic vector `ξ` with continuous orbit is extreme in `P₁(G)`, then
`ξ` lies in every closed invariant subspace `W` or in its orthogonal complement. -/
private theorem mem_or_mem_orthogonal_of_mem_extremePoints [CompleteSpace V] (hπ : π.IsUnitary)
    {ξ : V} (hcyc : (Submodule.span 𝕜 (Set.range fun g ↦ π g ξ)).topologicalClosure = ⊤)
    (hcont : Continuous fun g ↦ π g ξ)
    (hext : (fun g ↦ ⟪ξ, π g ξ⟫_𝕜) ∈ Set.extremePoints ℝ (TauCeti.positiveTypeOne 𝕜 G))
    {W : Submodule 𝕜 V} (hW : IsClosed (W : Set V)) (hinv : ∀ g, ∀ v ∈ W, π g v ∈ W) :
    ξ ∈ W ∨ ξ ∈ Wᗮ := by
  have : CompleteSpace W := hW.completeSpace_coe
  have hinv' (g : G) (v : V) (hv : v ∈ Wᗮ) : π g v ∈ Wᗮ := hπ.apply_mem_orthogonal hinv g hv
  -- Split `ξ = ξ₁ + ξ₂` along `V = W ⊕ Wᗮ`; the coefficient of `ξ` splits accordingly.
  set ξ₁ := W.starProjection ξ
  set ξ₂ := ξ - ξ₁
  have h₁ : ξ₁ ∈ W := W.starProjection_apply_mem ξ
  have h₂ : ξ₂ ∈ Wᗮ := W.sub_starProjection_mem_orthogonal ξ
  have hξ : ξ₁ + ξ₂ = ξ := add_sub_cancel ξ₁ ξ
  have hc₁ (g : G) : ⟪ξ₁, π g ξ⟫_𝕜 = ⟪ξ₁, π g ξ₁⟫_𝕜 := by
    rw [← hξ, hπ.inner_map_add_of_mem_orthogonal hinv h₁ h₂]
  have hc₂ (g : G) : ⟪ξ₂, π g ξ⟫_𝕜 = ⟪ξ₂, π g ξ₂⟫_𝕜 := by
    rw [← hξ, add_comm,
      hπ.inner_map_add_of_mem_orthogonal hinv' h₂ (W.le_orthogonal_orthogonal h₁)]
  have hsplit (g : G) : ⟪ξ, π g ξ⟫_𝕜 = ⟪ξ₁, π g ξ₁⟫_𝕜 + ⟪ξ₂, π g ξ₂⟫_𝕜 := by
    rw [← hπ.inner_add_map_add_of_mem_orthogonal hinv h₁ h₂, hξ]
  rcases eq_or_ne ξ₂ 0 with h | hξ₂
  · exact .inl (by rwa [← sub_eq_zero.1 h] at h₁)
  rcases eq_or_ne ξ₁ 0 with h | hξ₁
  · exact .inr (by simpa [ξ₂, h] using h₂)
  -- Otherwise the coefficient of `ξ` is a proper convex combination of the normalized
  -- coefficients of `ξ₁` and `ξ₂`, so that of `ξ₁` is a multiple of it.
  have hs : 0 < ‖ξ₁‖ ^ 2 := by positivity
  have ht : 0 < ‖ξ₂‖ ^ 2 := by positivity
  have hst : ‖ξ₁‖ ^ 2 + ‖ξ₂‖ ^ 2 = 1 := by
    have h1 : ⟪ξ, π 1 ξ⟫_𝕜 = 1 := (TauCeti.mem_positiveTypeOne.1 hext.1).2.2
    rw [hsplit, map_one, one_apply_eq_self, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  have hcont₁ : Continuous fun g ↦ ⟪ξ₁, π g ξ₁⟫_𝕜 := by
    simpa only [← hc₁] using continuous_const.inner hcont
  have hcont₂ : Continuous fun g ↦ ⟪ξ₂, π g ξ₂⟫_𝕜 := by
    simpa only [← hc₂] using continuous_const.inner hcont
  have heq := mem_extremePoints_iff_left.1 hext |>.2 _
    (hπ.smul_inner_map_mem_positiveTypeOne hξ₁ hcont₁) _
    (hπ.smul_inner_map_mem_positiveTypeOne hξ₂ hcont₂)
    ⟨_, _, hs, ht, hst, by ext g; simp [smul_smul, hs.ne', ht.ne', hsplit g]⟩
  have hs' : ((‖ξ₁‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast hs.ne'
  -- Since `ξ` is cyclic, `ξ₁ = ‖ξ₁‖ ^ 2 • ξ`, so `ξ ∈ W`.
  have hmul : ξ₁ = ((‖ξ₁‖ ^ 2 : ℝ) : 𝕜) • ξ :=
    (Submodule.dense_iff_topologicalClosure_eq_top.2 hcyc).eq_of_inner_left_of_span
      (Set.forall_mem_range.2 fun g ↦ by
        have := congrFun heq g
        simp only [Pi.smul_apply, ← hc₁, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv] at this
        rw [inner_smul_left, RCLike.conj_ofReal, ← this, ← mul_assoc, mul_inv_cancel₀ hs',
          one_mul])
  rw [hmul] at h₁
  exact .inl ((W.smul_mem_iff hs').1 h₁)

/-- **Extreme coefficients come from irreducible representations.** If `ξ` is a cyclic vector of
a unitary representation `π` on a Hilbert space, with continuous orbit, and the coefficient
`g ↦ ⟪ξ, π g ξ⟫` is an extreme point of `P₁(G)`, then `π` is topologically irreducible. -/
theorem isTopologicallyIrreducible_of_mem_extremePoints [CompleteSpace V] (hπ : π.IsUnitary)
    {ξ : V} (hcyc : (Submodule.span 𝕜 (Set.range fun g ↦ π g ξ)).topologicalClosure = ⊤)
    (hcont : Continuous fun g ↦ π g ξ)
    (hext : (fun g ↦ ⟪ξ, π g ξ⟫_𝕜) ∈ Set.extremePoints ℝ (TauCeti.positiveTypeOne 𝕜 G)) :
    π.IsTopologicallyIrreducible := by
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simpa using (TauCeti.mem_positiveTypeOne.1 hext.1).2.2
  refine (isTopologicallyIrreducible_iff_forall_closed_invariant π).2
    ⟨⟨ξ, 0, hξ0⟩, fun W hW hinv ↦ ?_⟩
  rcases mem_or_mem_orthogonal_of_mem_extremePoints hπ hcyc hcont hext hW hinv with h | h
  · exact .inr (eq_top_of_cyclic_mem hcyc hW hinv h)
  · exact .inl <| (Submodule.orthogonal_eq_top_iff W).1 <| eq_top_of_cyclic_mem hcyc
      W.isClosed_orthogonal (fun g _ hv ↦ hπ.apply_mem_orthogonal hinv g hv) h

end IsUnitary

omit [TopologicalSpace G] in
/-- The GNS representation of the coefficient of a nonzero vector of a topologically irreducible
unitary representation `π` on a Hilbert space is unitarily equivalent to `π`. -/
theorem IsTopologicallyIrreducible.unitarilyEquivalent_gnsRepresentation [CompleteSpace V]
    (hirr : π.IsTopologicallyIrreducible) (hπ : π.IsUnitary) {v : V} (hv : v ≠ 0) {φ : G → 𝕜}
    (hφv : ∀ g, ⟪v, π g v⟫_𝕜 = φ g) (hφ : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef) :
    hφ.gnsRepresentation.UnitarilyEquivalent π :=
  hφ.unitarilyEquivalent_gnsRepresentation hπ hφv (hirr.topologicalClosure_span_eq_top hv)

end RCLike

namespace IsTopologicallyIrreducible

variable {G H V : Type*} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {π : ContRepresentation ℂ G H} {ρ : ContRepresentation ℂ G V}

/-- **Rigidity of coefficients of irreducible representations.** Let `ξ` be a vector of a
topologically irreducible unitary representation `π` on a complex Hilbert space, and `η` a vector
of another unitary representation `ρ` with the same coefficient as `ξ`. Then for every operator
`S` commuting with `ρ`, the function `g ↦ ⟪η, S (ρ g η)⟫` is a scalar multiple of the coefficient
of `ξ`. -/
theorem exists_inner_map_eq_mul_inner (hirr : π.IsTopologicallyIrreducible) (hπ : π.IsUnitary)
    (hρ : ρ.IsUnitary) {ξ : H} {η : V} (hηξ : ∀ g, ⟪η, ρ g η⟫_ℂ = ⟪ξ, π g ξ⟫_ℂ)
    {S : V →L[ℂ] V} (hS : ∀ g, ρ g * S = S * ρ g) :
    ∃ c : ℂ, ∀ g, ⟪η, S (ρ g η)⟫_ℂ = c * ⟪ξ, π g ξ⟫_ℂ := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · have : η = 0 := by simpa using hηξ 1
    exact ⟨0, fun g ↦ by simp [this]⟩
  -- Name the coefficient of `ξ`, so that the GNS API unifies with it.
  obtain ⟨φ, hφξ⟩ : ∃ φ : G → ℂ, ∀ g, ⟪ξ, π g ξ⟫_ℂ = φ g := ⟨_, fun _ ↦ rfl⟩
  have hφ : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef := by
    simpa only [hφξ] using hπ.posSemidef_inner_map_inv_mul ξ
  have hηφ (g : G) : ⟪η, ρ g η⟫_ℂ = φ g := (hηξ g).trans (hφξ g)
  have hcyc := hirr.topologicalClosure_span_eq_top hξ
  -- The isometric intertwiner `K` from `π` to `ρ` with `K ξ = η`, through the GNS space.
  obtain ⟨K, hKξ, hK⟩ : ∃ K : H →L[ℂ] V, K ξ = η ∧ ∀ g x, K (π g x) = ρ g (K x) := by
    set E := hφ.gnsEquiv hπ hφξ hcyc with hE
    have hEξ : E.symm ξ = hφ.gnsVector 1 := by
      rw [LinearIsometryEquiv.symm_apply_eq, hE, hφ.gnsEquiv_gnsVector, map_one,
        one_apply_eq_self]
    have hEπ (g : G) (x : H) : E.symm (π g x) = hφ.gnsRepresentation g (E.symm x) := by
      rw [LinearIsometryEquiv.symm_apply_eq, hE, hφ.gnsEquiv_gnsRepresentation, ← hE,
        LinearIsometryEquiv.apply_symm_apply]
    refine ⟨((hφ.gnsIsometry hρ hηφ).comp E.symm.toLinearIsometry).toContinuousLinearMap,
      ?_, fun g x ↦ ?_⟩
    · simp [hEξ]
    · simp [hEπ, hφ.gnsIsometry_gnsRepresentation]
  let Kᵢ : ContIntertwiningMap π ρ := ⟨K, fun g ↦ ContinuousLinearMap.ext (hK g)⟩
  have hK' (g : G) (y : V) : K.adjoint (ρ g y) = π g (K.adjoint y) := by
    simpa using DFunLike.congr_fun ((Kᵢ.adjoint hπ hρ).isIntertwining' g) y
  -- By Schur's lemma, `K† S K` is a scalar.
  obtain ⟨c, hc⟩ := hirr.exists_eq_smul_one hπ (T := K.adjoint ∘L S ∘L K) fun g ↦ by
    ext x
    have hSg : ρ g (S (K x)) = S (ρ g (K x)) := congr($(hS g) (K x))
    simp [hK, ← hK', hSg]
  refine ⟨c, fun g ↦ ?_⟩
  have := congr($hc (π g ξ))
  simp only [ContinuousLinearMap.comp_apply] at this
  rw [← hKξ, ← hK, ← ContinuousLinearMap.adjoint_inner_right, this]
  simp [inner_smul_right]

/-- **Coefficients of irreducible representations are pure.** The coefficient
`g ↦ ⟪ξ, π g ξ⟫` of a unit vector `ξ` of a topologically irreducible unitary representation on a
complex Hilbert space is an extreme point of `P₁(G)` when it is continuous. -/
theorem mem_extremePoints_positiveTypeOne [TopologicalSpace G]
    (hirr : π.IsTopologicallyIrreducible) (hπ : π.IsUnitary) {ξ : H} (hξ : ‖ξ‖ = 1)
    (hcont : Continuous fun g ↦ ⟪ξ, π g ξ⟫_ℂ) :
    (fun g ↦ ⟪ξ, π g ξ⟫_ℂ) ∈ Set.extremePoints ℝ (TauCeti.positiveTypeOne ℂ G) := by
  refine mem_extremePoints_iff_left.2 ⟨hπ.inner_map_mem_positiveTypeOne hξ hcont, ?_⟩
  rintro φ₁ hφ₁' φ₂ hφ₂' ⟨a, b, ha, hb, -, hab⟩
  obtain ⟨-, hφ₁, hφ₁1⟩ := TauCeti.mem_positiveTypeOne.1 hφ₁'
  obtain ⟨-, hφ₂, -⟩ := TauCeti.mem_positiveTypeOne.1 hφ₂'
  -- Realize `a • φ₁ + b • φ₂` by a vector `η` of the direct sum of two GNS representations.
  have hψ₁ := hφ₁.inv_mul_smul ha.le
  have hψ₂ := hφ₂.inv_mul_smul hb.le
  set ρ := hψ₁.gnsRepresentation.withLpProd 2 hψ₂.gnsRepresentation
  set η : WithLp 2 (hψ₁.gnsSpace × hψ₂.gnsSpace) :=
    WithLp.toLp 2 (hψ₁.gnsVector 1, hψ₂.gnsVector 1)
  set S : WithLp 2 (hψ₁.gnsSpace × hψ₂.gnsSpace) →L[ℂ] WithLp 2 (hψ₁.gnsSpace × hψ₂.gnsSpace) :=
    (ContinuousLinearMap.id ℂ hψ₁.gnsSpace).withLpProdMap 2 0
  have hηξ (g : G) : ⟪η, ρ g η⟫_ℂ = ⟪ξ, π g ξ⟫_ℂ := by
    simpa [ρ, η, WithLp.prod_inner_apply] using congrFun hab g
  obtain ⟨c, hc⟩ := hirr.exists_inner_map_eq_mul_inner hπ
    (hψ₁.isUnitary_gnsRepresentation.withLpProd hψ₂.isUnitary_gnsRepresentation) hηξ (S := S)
    fun g ↦ by ext x; simp [S]
  have hcoeff (g : G) : (a : ℂ) * φ₁ g = c * ⟪ξ, π g ξ⟫_ℂ := by
    simpa [ρ, η, S, WithLp.prod_inner_apply] using hc g
  have hca : c = a := by
    simpa [hφ₁1, inner_self_eq_norm_sq_to_K, hξ] using (hcoeff 1).symm
  ext g
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simpa [hca, ha'] using hcoeff g

end IsTopologicallyIrreducible

end ContRepresentation

namespace Matrix.PosSemidef

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] {φ : G → ℂ}

/-- **Pure functions of positive type.** A continuous function `φ` of positive type with
`φ 1 = 1` is an extreme point of `P₁(G)` if and only if its GNS representation is topologically
irreducible. -/
theorem mem_extremePoints_positiveTypeOne_iff
    (hφ : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef) (hcont : Continuous φ)
    (hφ1 : φ 1 = 1) :
    φ ∈ Set.extremePoints ℝ (TauCeti.positiveTypeOne ℂ G) ↔
      hφ.gnsRepresentation.IsTopologicallyIrreducible := by
  have heq : (fun g ↦ ⟪hφ.gnsVector 1, hφ.gnsRepresentation g (hφ.gnsVector 1)⟫_ℂ) = φ :=
    funext hφ.inner_gnsVector_one_gnsRepresentation
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact hφ.isUnitary_gnsRepresentation.isTopologicallyIrreducible_of_mem_extremePoints
      hφ.gnsRepresentation_gnsVector_one_dense
      (hφ.continuous_gnsRepresentation_apply hcont.continuousAt _) (by rwa [heq])
  · have := h.mem_extremePoints_positiveTypeOne hφ.isUnitary_gnsRepresentation
      (hφ.norm_gnsVector_one hφ1) (by rwa [heq])
    rwa [heq] at this

end Matrix.PosSemidef

namespace TauCeti

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The constant function `1` is a pure function of positive type. -/
theorem one_mem_extremePoints_positiveTypeOne :
    (1 : G → ℂ) ∈ Set.extremePoints ℝ (positiveTypeOne ℂ G) := by
  -- `1` is the coefficient of the unit vector `1` of the irreducible trivial representation on `ℂ`
  have heq : (fun g ↦ ⟪(1 : ℂ), ContRepresentation.trivial ℂ G ℂ g 1⟫_ℂ) = 1 := by
    ext g
    simp
  exact heq ▸ ContRepresentation.IsTopologicallyIrreducible.mem_extremePoints_positiveTypeOne
    ContRepresentation.isTopologicallyIrreducible_trivial_self ContRepresentation.isUnitary_trivial
    (by simp) (by simpa using continuous_const)

end TauCeti
