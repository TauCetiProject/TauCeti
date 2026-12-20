/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import TauCeti.RepresentationTheory.Continuous.Irreducible
public import TauCeti.RepresentationTheory.Continuous.Unitary.PositiveDefinite
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.RepresentationTheory.Continuous.InvariantComplement
import TauCeti.RepresentationTheory.Continuous.Unitary.HilbertSum
import TauCeti.RepresentationTheory.Continuous.Unitary.Schur.Basic
import TauCeti.RepresentationTheory.Continuous.WithLpProd

/-!
# Pure positive-definite functions and irreducible unitary representations

For a topological group `G`, `TauCeti.positiveTypeOne 𝕜 G` is the convex set `P₁(G)` of continuous
functions `φ : G → 𝕜` of positive type (the kernel `(g, h) ↦ φ (g⁻¹ * h)` is positive
semidefinite) normalized by `φ 1 = 1`, and `TauCeti.positiveTypeLeOne 𝕜 G` is the convex set
`P≤1(G)` of those with `re (φ 1) ≤ 1`. The extreme points of `P₁(G)`, for real convex
combinations, are the *pure* functions of positive type. They are exactly the coefficients of
irreducible representations: a normalized continuous function of positive type is an extreme point
of `P₁(G)` if and only if its GNS representation is topologically irreducible
(`Matrix.PosSemidef.mem_extremePoints_positiveTypeOne_iff`). The extreme points of `P≤1(G)` are
`0` and those of `P₁(G)` (`TauCeti.extremePoints_positiveTypeLeOne`).

The two directions of the characterization are proved for arbitrary unitary representations.

* If `ξ` is a cyclic unit vector of a unitary representation `π` on a Hilbert space and its
  coefficient `g ↦ ⟪ξ, π g ξ⟫` is extreme, then `π` is topologically irreducible. A nontrivial
  closed invariant subspace `W` splits `ξ` into nonzero components in `W` and `Wᗮ`, and the
  normalized coefficients of the components write the coefficient of `ξ` as a proper convex
  combination. Were it trivial, the component of `ξ` in `W` would be a multiple of `ξ`, since
  `ξ` is cyclic, which puts `ξ` in `W`. This direction holds over any `RCLike` field.
* Conversely, every coefficient of a unit vector in a topologically irreducible unitary
  representation on a complex Hilbert space is extreme. The key fact is a rigidity of such
  coefficients: if `η` is a vector of another unitary representation `ρ` with the same
  coefficient as `ξ`, then for every operator `S` commuting with `ρ` the function
  `g ↦ ⟪η, S (ρ g η)⟫` is a scalar multiple of the coefficient of `ξ`
  (`ContRepresentation.IsTopologicallyIrreducible.exists_inner_map_eq_mul_inner`). Indeed the
  GNS construction gives an isometric intertwiner `K` with `K ξ = η`, and `K† S K` commutes with
  `π`, so it is a scalar by Schur's lemma. A decomposition `φ = a φ₁ + b φ₂` is realized by the
  vector `η` of the direct sum of the GNS representations of `a φ₁` and `b φ₂`, and taking for
  `S` the projection onto the first summand shows `a φ₁ = c φ`.

## Main declarations

* `TauCeti.positiveTypeOne` and `TauCeti.positiveTypeLeOne`: the sets `P₁(G)` and `P≤1(G)`, with
  `TauCeti.convex_positiveTypeOne` and `TauCeti.convex_positiveTypeLeOne`.
* `TauCeti.extremePoints_positiveTypeLeOne`: the extreme points of `P≤1(G)` are `0` and the
  extreme points of `P₁(G)`.
* `ContRepresentation.IsUnitary.inner_map_mem_positiveTypeOne`: coefficients of unit vectors of
  unitary representations lie in `P₁(G)` when they are continuous.
* `ContRepresentation.IsUnitary.isTopologicallyIrreducible_of_mem_extremePoints`: a unitary
  representation with a cyclic vector whose coefficient is extreme is topologically irreducible.
* `ContRepresentation.IsTopologicallyIrreducible.exists_inner_map_eq_mul_inner`: rigidity of
  coefficients of irreducible unitary representations.
* `ContRepresentation.IsTopologicallyIrreducible.mem_extremePoints_positiveTypeOne`: coefficients
  of unit vectors of irreducible unitary representations are extreme.
* `Matrix.PosSemidef.mem_extremePoints_positiveTypeOne_iff`: a normalized continuous function of
  positive type is extreme exactly when its GNS representation is topologically irreducible.

## References

* B. Bekka, P. de la Harpe and A. Valette, *Kazhdan's Property (T)*, Appendix C.5, Theorems C.5.2
  and C.5.5.
-/

public section

open InnerProductSpace
open scoped ComplexOrder

namespace TauCeti

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G]

/-- Nonnegative real multiples of functions of positive type are of positive type. -/
private theorem posSemidef_inv_mul_smul {φ : G → 𝕜}
    (hφ : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef) {a : ℝ} (ha : 0 ≤ a) :
    (Matrix.of fun g h : G ↦ (a • φ) (g⁻¹ * h)).PosSemidef := by
  convert hφ.smul ha using 1
  ext
  simp

/-- Sums of functions of positive type are of positive type. -/
private theorem posSemidef_inv_mul_add {φ ψ : G → 𝕜}
    (hφ : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef)
    (hψ : (Matrix.of fun g h : G ↦ ψ (g⁻¹ * h)).PosSemidef) :
    (Matrix.of fun g h : G ↦ (φ + ψ) (g⁻¹ * h)).PosSemidef := by
  convert hφ.add hψ using 1
  ext
  simp

/-- The value at `1` of a function of positive type is a nonnegative real number, and the function
vanishes when this value does. -/
private theorem re_apply_one_nonneg_and {φ : G → 𝕜}
    (hp : (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef) :
    0 ≤ RCLike.re (φ 1) ∧ φ 1 = (RCLike.re (φ 1) : 𝕜) ∧ (RCLike.re (φ 1) = 0 → φ = 0) := by
  have h0 : 0 ≤ φ 1 := by simpa using hp.diag_nonneg (i := 1)
  obtain ⟨hre, him⟩ := RCLike.nonneg_iff.1 h0
  have h1 : φ 1 = (RCLike.re (φ 1) : 𝕜) := RCLike.ext (by simp) (by simp [him])
  refine ⟨hre, h1, fun hz ↦ funext fun g ↦ ?_⟩
  have h10 : φ 1 = 0 := by rw [h1, hz, RCLike.ofReal_zero]
  simpa using hp.eq_zero_of_apply_self_eq_zero_left (a := 1) (b := g) (by simpa using h10)

/-- The real part of `(a • φ) 1` for a real scalar `a`. -/
private theorem re_smul_apply_one (φ : G → 𝕜) (a : ℝ) :
    RCLike.re ((a • φ) 1) = a * RCLike.re (φ 1) := by
  simp [RCLike.smul_re]

variable [TopologicalSpace G]

variable (𝕜 G) in
/-- The set `P₁(G)` of continuous functions `φ : G → 𝕜` of positive type normalized by `φ 1 = 1`:
the kernel `(g, h) ↦ φ (g⁻¹ * h)` is positive semidefinite. -/
def positiveTypeOne : Set (G → 𝕜) :=
  {φ | Continuous φ ∧ (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef ∧ φ 1 = 1}

/-- Membership in `P₁(G)`. -/
@[simp]
theorem mem_positiveTypeOne {φ : G → 𝕜} :
    φ ∈ positiveTypeOne 𝕜 G ↔
      Continuous φ ∧ (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef ∧ φ 1 = 1 :=
  Iff.rfl

/-- `P₁(G)` is convex. -/
theorem convex_positiveTypeOne : Convex ℝ (positiveTypeOne 𝕜 G) := by
  rintro φ ⟨hc, hp, h1⟩ ψ ⟨hc', hp', h1'⟩ a b ha hb hab
  refine ⟨(hc.const_smul a).add (hc'.const_smul b),
    posSemidef_inv_mul_add (posSemidef_inv_mul_smul hp ha) (posSemidef_inv_mul_smul hp' hb), ?_⟩
  simp [h1, h1', ← add_smul, hab]

variable (𝕜 G) in
/-- The set `P≤1(G)` of continuous functions `φ : G → 𝕜` of positive type with
`re (φ 1) ≤ 1`. -/
def positiveTypeLeOne : Set (G → 𝕜) :=
  {φ | Continuous φ ∧ (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef ∧ RCLike.re (φ 1) ≤ 1}

/-- Membership in `P≤1(G)`. -/
@[simp]
theorem mem_positiveTypeLeOne {φ : G → 𝕜} :
    φ ∈ positiveTypeLeOne 𝕜 G ↔
      Continuous φ ∧ (Matrix.of fun g h : G ↦ φ (g⁻¹ * h)).PosSemidef ∧ RCLike.re (φ 1) ≤ 1 :=
  Iff.rfl

/-- `P≤1(G)` is convex. -/
theorem convex_positiveTypeLeOne : Convex ℝ (positiveTypeLeOne 𝕜 G) := by
  rintro φ ⟨hc, hp, h1⟩ ψ ⟨hc', hp', h1'⟩ a b ha hb hab
  refine ⟨(hc.const_smul a).add (hc'.const_smul b),
    posSemidef_inv_mul_add (posSemidef_inv_mul_smul hp ha) (posSemidef_inv_mul_smul hp' hb), ?_⟩
  rw [Pi.add_apply, map_add, re_smul_apply_one, re_smul_apply_one]
  nlinarith

/-- `P₁(G)` is contained in `P≤1(G)`. -/
theorem positiveTypeOne_subset_positiveTypeLeOne : positiveTypeOne 𝕜 G ⊆ positiveTypeLeOne 𝕜 G :=
  fun _ ⟨hc, hp, h1⟩ ↦ ⟨hc, hp, by simp [h1]⟩

/-- The zero function lies in `P≤1(G)`. -/
theorem zero_mem_positiveTypeLeOne : (0 : G → 𝕜) ∈ positiveTypeLeOne 𝕜 G :=
  ⟨continuous_const, Matrix.PosSemidef.zero, by simp⟩

/-- `0` is an extreme point of `P≤1(G)`. -/
theorem zero_mem_extremePoints_positiveTypeLeOne :
    (0 : G → 𝕜) ∈ Set.extremePoints ℝ (positiveTypeLeOne 𝕜 G) := by
  refine mem_extremePoints_iff_left.2 ⟨zero_mem_positiveTypeLeOne, ?_⟩
  rintro φ₁ ⟨-, hp₁, -⟩ φ₂ ⟨-, hp₂, -⟩ ⟨a, b, ha, hb, -, hab⟩
  have h := congrArg (fun ψ : G → 𝕜 ↦ RCLike.re (ψ 1)) hab
  simp only [Pi.add_apply, map_add, re_smul_apply_one, Pi.zero_apply, map_zero] at h
  have h₁ := (re_apply_one_nonneg_and hp₁).1
  have h₂ := (re_apply_one_nonneg_and hp₂).1
  exact (re_apply_one_nonneg_and hp₁).2.2 (by nlinarith)

/-- The extreme points of `P₁(G)` are extreme points of `P≤1(G)`. -/
theorem extremePoints_positiveTypeOne_subset_extremePoints_positiveTypeLeOne :
    Set.extremePoints ℝ (positiveTypeOne 𝕜 G) ⊆ Set.extremePoints ℝ (positiveTypeLeOne 𝕜 G) := by
  intro φ hφ
  obtain ⟨⟨hc, hp, h1⟩, hext⟩ := mem_extremePoints_iff_left.1 hφ
  refine mem_extremePoints_iff_left.2 ⟨positiveTypeOne_subset_positiveTypeLeOne ⟨hc, hp, h1⟩, ?_⟩
  rintro φ₁ ⟨hc₁, hp₁, hle₁⟩ φ₂ ⟨hc₂, hp₂, hle₂⟩ ⟨a, b, ha, hb, hab1, hab⟩
  -- Both endpoints have value `1` at `1`, so they lie in `P₁(G)`.
  have h := congrArg (fun ψ : G → 𝕜 ↦ RCLike.re (ψ 1)) hab
  simp only [Pi.add_apply, map_add, re_smul_apply_one, h1, RCLike.one_re] at h
  have hone {ψ : G → 𝕜} (hp : (Matrix.of fun g h : G ↦ ψ (g⁻¹ * h)).PosSemidef)
      (hψ : RCLike.re (ψ 1) = 1) : ψ 1 = 1 := by
    rw [(re_apply_one_nonneg_and hp).2.1, hψ, RCLike.ofReal_one]
  exact hext _ ⟨hc₁, hp₁, hone hp₁ (by nlinarith)⟩ _ ⟨hc₂, hp₂, hone hp₂ (by nlinarith)⟩
    ⟨a, b, ha, hb, hab1, hab⟩

/-- **Extreme points of `P≤1(G)`.** The extreme points of `P≤1(G)` are `0` and the extreme
points of `P₁(G)`. -/
theorem extremePoints_positiveTypeLeOne :
    Set.extremePoints ℝ (positiveTypeLeOne 𝕜 G) =
      insert 0 (Set.extremePoints ℝ (positiveTypeOne 𝕜 G)) := by
  refine subset_antisymm (fun φ hφ ↦ ?_) (Set.insert_subset zero_mem_extremePoints_positiveTypeLeOne
    extremePoints_positiveTypeOne_subset_extremePoints_positiveTypeLeOne)
  obtain ⟨⟨hc, hp, hle⟩, hext⟩ := mem_extremePoints_iff_left.1 hφ
  obtain ⟨hnn, h1, hzero⟩ := re_apply_one_nonneg_and hp
  rcases hnn.eq_or_lt with h | hpos
  · exact .inl (hzero h.symm)
  -- If `0 < r = re (φ 1) < 1`, then `φ` lies strictly between `r⁻¹ • φ` and `0`.
  have hr : RCLike.re (φ 1) = 1 := by
    by_contra hne
    have hlt : RCLike.re (φ 1) < 1 := lt_of_le_of_ne hle hne
    have hmem : (RCLike.re (φ 1))⁻¹ • φ ∈ positiveTypeLeOne 𝕜 G :=
      ⟨hc.const_smul _, posSemidef_inv_mul_smul hp (inv_nonneg.2 hnn),
        by rw [re_smul_apply_one, inv_mul_cancel₀ hpos.ne']⟩
    have := hext _ hmem 0 zero_mem_positiveTypeLeOne
      ⟨RCLike.re (φ 1), 1 - RCLike.re (φ 1), hpos, by linarith, by ring,
        by simp [smul_smul, hpos.ne']⟩
    have := congrArg (fun ψ : G → 𝕜 ↦ RCLike.re (ψ 1)) this
    simp only [re_smul_apply_one] at this
    exact hne (by rw [← this, inv_mul_cancel₀ hpos.ne'])
  refine .inr (inter_extremePoints_subset_extremePoints_of_subset
    positiveTypeOne_subset_positiveTypeLeOne ⟨⟨hc, hp, by rw [h1, hr, RCLike.ofReal_one]⟩, hφ⟩)

end TauCeti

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
  refine ⟨hcont.const_smul _, ?_, ?_⟩
  · exact TauCeti.posSemidef_inv_mul_smul (hπ.posSemidef_inner_map_inv_mul v) (by positivity)
  · have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    simp [inner_self_eq_norm_sq_to_K, RCLike.real_smul_eq_coe_mul, hv']

/-- The coefficient `g ↦ ⟪ξ, π g ξ⟫` of a unit vector of a unitary representation lies in `P₁(G)`
when it is continuous. -/
theorem inner_map_mem_positiveTypeOne (hπ : π.IsUnitary) {ξ : V} (hξ : ‖ξ‖ = 1)
    (hcont : Continuous fun g ↦ ⟪ξ, π g ξ⟫_𝕜) :
    (fun g ↦ ⟪ξ, π g ξ⟫_𝕜) ∈ TauCeti.positiveTypeOne 𝕜 G := by
  simpa [hξ] using hπ.smul_inner_map_mem_positiveTypeOne (norm_ne_zero_iff.1 (by simp [hξ])) hcont

omit [TopologicalSpace G] in
/-- A closed invariant subspace containing a cyclic vector is the whole space. -/
private theorem eq_top_of_cyclic_mem {ξ : V}
    (hcyc : (Submodule.span 𝕜 (Set.range fun g ↦ π g ξ)).topologicalClosure = ⊤)
    {W : Submodule 𝕜 V} (hW : IsClosed (W : Set V)) (hinv : ∀ g, ∀ v ∈ W, π g v ∈ W)
    (hξ : ξ ∈ W) : W = ⊤ := by
  rw [eq_top_iff, ← hcyc]
  exact Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hinv g ξ hξ)) hW

omit [TopologicalSpace G] in
/-- Two vectors with the same inner products against the orbit of a cyclic vector are equal. -/
private theorem eq_of_forall_inner_map_eq {ξ : V}
    (hcyc : (Submodule.span 𝕜 (Set.range fun g ↦ π g ξ)).topologicalClosure = ⊤) {u v : V}
    (h : ∀ g, ⟪u, π g ξ⟫_𝕜 = ⟪v, π g ξ⟫_𝕜) : u = v := by
  refine (Submodule.dense_iff_topologicalClosure_eq_top.2 hcyc).eq_of_inner_left 𝕜 fun w hw ↦ ?_
  induction hw using Submodule.span_induction with
  | mem _ hw => obtain ⟨g, rfl⟩ := hw; exact h g
  | zero => simp
  | add _ _ _ _ hx hy => rw [inner_add_right, inner_add_right, hx, hy]
  | smul c _ _ hx => rw [inner_smul_right, inner_smul_right, hx]

omit [TopologicalSpace G] in
/-- For `u ∈ W` and `v ∈ Wᗮ`, with `W` invariant, the coefficient `⟪u, π g (u + v)⟫` only sees
`u`. -/
private theorem inner_map_add_of_mem_orthogonal (hπ : π.IsUnitary) {W : Submodule 𝕜 V}
    (hinv : ∀ g, ∀ v ∈ W, π g v ∈ W) {u v : V} (hu : u ∈ W) (hv : v ∈ Wᗮ) (g : G) :
    ⟪u, π g (u + v)⟫_𝕜 = ⟪u, π g u⟫_𝕜 := by
  rw [map_add, inner_add_right,
    Submodule.inner_right_of_mem_orthogonal hu (hπ.apply_mem_orthogonal hinv g hv), add_zero]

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
    rw [← hξ, inner_map_add_of_mem_orthogonal hπ hinv h₁ h₂]
  have hc₂ (g : G) : ⟪ξ₂, π g ξ⟫_𝕜 = ⟪ξ₂, π g ξ₂⟫_𝕜 := by
    rw [← hξ, add_comm,
      inner_map_add_of_mem_orthogonal hπ hinv' h₂ (W.le_orthogonal_orthogonal h₁)]
  have hsplit (g : G) : ⟪ξ, π g ξ⟫_𝕜 = ⟪ξ₁, π g ξ₁⟫_𝕜 + ⟪ξ₂, π g ξ₂⟫_𝕜 := by
    rw [← hc₁, ← hc₂, ← inner_add_left, hξ]
  rcases eq_or_ne ξ₂ 0 with h | hξ₂
  · exact .inl (by rwa [← sub_eq_zero.1 h] at h₁)
  rcases eq_or_ne ξ₁ 0 with h | hξ₁
  · exact .inr (by simpa [ξ₂, h] using h₂)
  -- Otherwise the coefficient of `ξ` is a proper convex combination of the normalized
  -- coefficients of `ξ₁` and `ξ₂`, so that of `ξ₁` is a multiple of it.
  have hs : 0 < ‖ξ₁‖ ^ 2 := by positivity
  have ht : 0 < ‖ξ₂‖ ^ 2 := by positivity
  have hst : ‖ξ₁‖ ^ 2 + ‖ξ₂‖ ^ 2 = 1 := by
    have h1 : ⟪ξ, π 1 ξ⟫_𝕜 = 1 := hext.1.2.2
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
  have hmul : ξ₁ = ((‖ξ₁‖ ^ 2 : ℝ) : 𝕜) • ξ := eq_of_forall_inner_map_eq hcyc fun g ↦ by
    have := congrFun heq g
    simp only [Pi.smul_apply, ← hc₁, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv] at this
    rw [inner_smul_left, RCLike.conj_ofReal, ← this, ← mul_assoc, mul_inv_cancel₀ hs', one_mul]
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
    simpa using hext.1.2.2
  refine (isTopologicallyIrreducible_iff_forall_closed_invariant π).2
    ⟨⟨ξ, 0, hξ0⟩, fun W hW hinv ↦ ?_⟩
  rcases mem_or_mem_orthogonal_of_mem_extremePoints hπ hcyc hcont hext hW hinv with h | h
  · exact .inr (eq_top_of_cyclic_mem hcyc hW hinv h)
  · exact .inl <| (Submodule.orthogonal_eq_top_iff W).1 <| eq_top_of_cyclic_mem hcyc
      W.isClosed_orthogonal (fun g _ hv ↦ hπ.apply_mem_orthogonal hinv g hv) h

end IsUnitary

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
  rintro φ₁ ⟨-, hφ₁, hφ₁1⟩ φ₂ ⟨-, hφ₂, -⟩ ⟨a, b, ha, hb, -, hab⟩
  -- Realize `a • φ₁ + b • φ₂` by a vector `η` of the direct sum of two GNS representations.
  have hψ₁ := TauCeti.posSemidef_inv_mul_smul hφ₁ ha.le
  have hψ₂ := TauCeti.posSemidef_inv_mul_smul hφ₂ hb.le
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
