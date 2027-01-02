/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.AveragedConstantTerm
public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
public import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.ContinuousMap.Clopen

/-!
# Matrix coefficients of supercuspidal representations are strongly cuspidal

Let `N` be a subgroup of a topological group `G` that maps properly to the quotient of `G` by its
centre, with a right invariant measure `dn` that is finite on compact sets; for instance, the
unipotent radical of a parabolic subgroup of `GL_m` over a local field. Let `ρ` be a smooth
representation of `G` on `V`. Suppose that `ρ` is compact modulo the centre and that `V` is spanned
by the vectors `ρ(n) v - v` with `n ∈ N`, that is, `V` has no coinvariants under `N`. For `GL_m`
over a nonarchimedean local field and an irreducible admissible `ρ`, both conditions, the second one
for the unipotent radicals of all proper parabolic subgroups, are equivalent descriptions of
supercuspidal representations. This equivalence is not used here: both conditions are hypotheses.

Then every matrix coefficient `φ(g) = l(ρ(g) v)`, for a smooth linear form `l`, is strongly cuspidal
along `N`: `∫_N φ(x n y) dn = 0` for all `x, y ∈ G`. Indeed the integrals converge, because `φ` is
compactly supported modulo the centre and `N` maps properly to the quotient. So
`w ↦ ∫_N l(ρ(x n) w) dn` is a linear form on `V` which takes the same value at `w` and at `ρ(n) w`,
and it vanishes at `ρ(n) w - w`.

For `N` as above, the same argument applies to the matrix coefficients of a smooth representation
`σ` of an open subgroup `H` that is compact modulo the centre, extended by zero to `G`. These are
matrix coefficients of the compact induction of `σ`. The condition is now that `σ` has no
coinvariants under `H ∩ g N g⁻¹` for every `g ∈ G`. If `G` is the product of `H` and the normalizer
of `N`, as in an Iwasawa decomposition, it is enough to take `g = 1`.

## Main results

* `Representation.integral_eq_zero_of_mem_coinvariantsKer`: equivariant families of functions on a
  group have integral zero at the vectors that die in the coinvariants.
* `Representation.HasCompactMatrixCoefficientsModCenter.isStronglyCuspidal_matrixCoefficient`:
  the matrix coefficients `g ↦ l(ρ(g) v)`, with `l` smooth, of a representation `ρ` that is compact
  modulo the centre and has no coinvariants under `N` are strongly cuspidal along `N`, if `N` maps
  properly to the quotient by the centre.
* `Representation.isStronglyCuspidal_extend_matrixCoefficient`,
  `Representation.isStronglyCuspidal_extend_matrixCoefficient_of_forall_exists_mul`: the
  corresponding statements, for the same `N`, for matrix coefficients of an open subgroup, extended
  by zero.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16.
* Harish-Chandra, *Harmonic analysis on reductive p-adic groups*, notes by G. van Dijk, Lecture
  Notes in Mathematics 162, Springer (1970), Part I.
-/

public section

open Function MeasureTheory Measure Module Set
open scoped Pointwise

namespace Representation

/-! ### Integrals of equivariant families of functions -/

section Integral

variable {k M N V E : Type*} [CommRing k] [Monoid M] [Group N] [MeasurableSpace N] [MeasurableMul N]
  [AddCommGroup V] [Module k V] [NormedAddCommGroup E] [NormedSpace ℝ E] {τ : Representation k M V}
  {μ : Measure N} [μ.IsMulRightInvariant]

/-- Let `Φ` be an additive map from a representation `τ` of `M` to the integrable functions on a
group `N` with a right invariant measure, such that `τ m` acts on the functions `Φ v` as the right
translation by some `c m ∈ N`. Then `Φ v` has integral zero for every `v` in the span of the vectors
`τ m w - w`, that is, for every `v` that vanishes in the coinvariants of `τ`. -/
theorem integral_eq_zero_of_mem_coinvariantsKer (Φ : V →+ N → E) (c : M → N)
    (hΦ : ∀ m v n, Φ (τ m v) n = Φ v (n * c m)) (hi : ∀ v, Integrable (Φ v) μ) {v : V}
    (hv : v ∈ Coinvariants.ker τ) : ∫ n, Φ v n ∂μ = 0 := by
  suffices h : ∀ a : k, ∫ n, Φ (a • v) n ∂μ = 0 by simpa using h 1
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨m, v⟩, rfl⟩ := h
    intro a
    simp only [smul_sub, ← map_smul (τ m), map_sub, Pi.sub_apply, hΦ]
    rw [integral_sub ((hi _).comp_mul_right (c m)) (hi _),
      integral_mul_right_eq_self (Φ (a • v)), sub_self]
  | zero => simp
  | add v w _ _ hv hw =>
    intro a
    simp only [smul_add, map_add, Pi.add_apply]
    rw [integral_add (hi _) (hi _), hv, hw, add_zero]
  | smul b v _ hv => exact fun a ↦ by rw [smul_smul, hv]

end Integral

/-! ### Representations that are compact modulo the centre -/

section MatrixCoefficient

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace G] [AddCommGroup V] [Module 𝕜 V]
  {ρ : Representation 𝕜 G V} {N : Subgroup G} {lam : Measure N} [lam.IsMulRightInvariant]

/-- Matrix coefficients of a representation without coinvariants under `N` are strongly cuspidal
along `N`, if they are integrable over the cosets `x N`. -/
theorem isStronglyCuspidal_matrixCoefficient [MeasurableMul N]
    (hN : Coinvariants.ker (ρ.comp N.subtype) = ⊤) {l : Dual 𝕜 V}
    (hi : ∀ x v, Integrable (fun n : N ↦ ρ.matrixCoefficient l v (x * n)) lam) (v : V) :
    lam.IsStronglyCuspidal (ρ.matrixCoefficient l v) := by
  refine isStronglyCuspidal_iff.2 fun x y ↦ ?_
  have h (w : V) (n : N) : LinearMap.pi (fun n : N ↦ l ∘ₗ ρ (x * n)) w n =
      ρ.matrixCoefficient l w (x * n) := (ρ.matrixCoefficient_apply l w _).symm
  have h0 := integral_eq_zero_of_mem_coinvariantsKer (μ := lam) (τ := ρ.comp N.subtype)
    (LinearMap.pi fun n : N ↦ l ∘ₗ ρ (x * n)).toAddMonoidHom id (fun m v n ↦ by simp)
    (fun v ↦ (hi x v).congr (.of_forall fun n ↦ (h v n).symm))
    (v := ρ y v) (hN ▸ Submodule.mem_top)
  simpa [matrixCoefficient_apply] using h0

variable [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G]

/-- **Matrix coefficients of supercuspidal representations are strongly cuspidal.** Let `ρ` be a
smooth representation of `G` that is compact modulo the centre, and let `N` be a subgroup that maps
properly to the quotient of `G` by its centre, with a right invariant measure that is finite on
compact sets. If `ρ` has no coinvariants under `N`, then `∫_N l(ρ(x n y) v) dn = 0` for every smooth
linear form `l`, every vector `v` and all `x, y ∈ G`. -/
theorem HasCompactMatrixCoefficientsModCenter.isStronglyCuspidal_matrixCoefficient
    [HasCompactMatrixCoefficientsModCenter ρ] [IsFiniteMeasureOnCompacts lam]
    (hNZ : IsProperMap fun n : N ↦ ((n : G) : G ⧸ Subgroup.center G))
    (hN : Coinvariants.ker (ρ.comp N.subtype) = ⊤) {l : Dual 𝕜 V} (hl : l ∈ ρ.dual.smoothVectors)
    (v : V) : lam.IsStronglyCuspidal (ρ.matrixCoefficient l v) := by
  refine Representation.isStronglyCuspidal_matrixCoefficient hN (fun x v ↦ ?_) v
  simpa using integrable_comp_mul_mul_of_isProperMap hNZ
    (ρ.isLocallyConstant_matrixCoefficient l v).continuous
    (HasCompactMatrixCoefficientsModCenter.isCompact_closure_image_support_matrixCoefficient hl v)
    (fun g hg ↦ subset_closure (mem_image_of_mem _ hg)) x 1

end MatrixCoefficient

/-! ### Matrix coefficients of an open subgroup, extended by zero -/

section Extend

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [AddCommGroup V] [Module 𝕜 V] {H N : Subgroup G}
  {σ : Representation 𝕜 H V} [IsSmooth σ] {lam : Measure N} [lam.IsMulRightInvariant]
  [IsFiniteMeasureOnCompacts lam] [CompactSpace (H ⧸ (Subgroup.center G).subgroupOf H)]

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [IsSmooth σ]
  [CompactSpace (H ⧸ (Subgroup.center G).subgroupOf H)] in
/-- For a matrix coefficient extended by zero, translation of the vector by `h ∈ H` is right
translation by `h`. -/
private theorem extend_matrixCoefficient_apply (l : Dual 𝕜 V) (h : H) (w : V) (g : G) :
    extend ((↑) : H → G) (σ.matrixCoefficient l (σ h w)) 0 g =
      extend ((↑) : H → G) (σ.matrixCoefficient l w) 0 (g * h) := by
  by_cases hg : g ∈ H
  · lift g to H using hg
    rw [← Subgroup.coe_mul, Subtype.val_injective.extend_apply, Subtype.val_injective.extend_apply]
    simp [matrixCoefficient_apply]
  · rw [extend_apply' _ _ _ (by simpa using hg),
      extend_apply' _ _ _ (by simpa [H.mul_mem_cancel_right h.property] using hg),
      Pi.zero_apply, Pi.zero_apply]

/-- **Strongly cuspidal functions from an open subgroup.** Let `H` be an open subgroup of `G` that
is compact modulo the centre, and `σ` a smooth representation of `H`. Let `N` be a subgroup that
maps properly to the quotient of `G` by its centre, with a right invariant measure that is finite
on compact sets. If `σ` has no coinvariants under `H ∩ g N g⁻¹` for every `g ∈ G`, then the matrix
coefficients of `σ`, extended by zero to `G`, are strongly cuspidal along `N`. -/
theorem isStronglyCuspidal_extend_matrixCoefficient (hH : IsOpen (H : Set G))
    (hNZ : IsProperMap fun n : N ↦ ((n : G) : G ⧸ Subgroup.center G))
    (hN : ∀ g : G, Coinvariants.ker (σ.comp ((MulAut.conj g • N).subgroupOf H).subtype) = ⊤)
    (l : Dual 𝕜 V) (v : V) :
    lam.IsStronglyCuspidal (extend ((↑) : H → G) (σ.matrixCoefficient l v) 0) := by
  refine isStronglyCuspidal_iff.2 fun x y ↦ ?_
  -- The function `n ↦ σ(x n y) w`, composed with `l` and extended by zero, is additive in `w`.
  let Φ : V →+ N → 𝕜 := (LinearMap.funLeft 𝕜 𝕜 (fun n : N ↦ x * n * y) ∘ₗ
    ExtendByZero.linearMap 𝕜 𝕜 ((↑) : H → G) ∘ₗ LinearMap.pi fun h : H ↦ l ∘ₗ σ h).toAddMonoidHom
  have hΦ (w : V) (n : N) :
      Φ w n = extend ((↑) : H → G) (σ.matrixCoefficient l w) 0 (x * n * y) := by
    have : (LinearMap.pi fun h : H ↦ l ∘ₗ σ h) w = σ.matrixCoefficient l w :=
      funext fun h ↦ (σ.matrixCoefficient_apply l w h).symm
    simp [Φ, LinearMap.funLeft_apply, this]
  have hconj (m : (MulAut.conj y⁻¹ • N).subgroupOf H) : y * (m : H) * y⁻¹ ∈ N := by
    obtain ⟨n, hn, h⟩ := Subgroup.mem_subgroupOf.1 m.property
    rw [← h]
    simpa [mul_assoc] using hn
  have h0 := integral_eq_zero_of_mem_coinvariantsKer (μ := lam) Φ (fun m ↦ ⟨_, hconj m⟩)
    (fun m w n ↦ ?_) (fun w ↦ ?_) (hN y⁻¹ ▸ Submodule.mem_top (x := v))
  · simpa only [hΦ] using h0
  · rw [hΦ, hΦ, MonoidHom.comp_apply, extend_matrixCoefficient_apply]
    simp [mul_assoc]
  · have hc : Continuous (extend ((↑) : H → G) (σ.matrixCoefficient l w) 0) := by
      -- `S` is `H` as a clopen set, so that `c`, a function on `H`, is also a function on `S`.
      let S : TopologicalSpace.Clopens G := ⟨H, H.isClosed_of_isOpen hH, hH⟩
      let c : C(S, 𝕜) := ⟨_, (σ.isLocallyConstant_matrixCoefficient l w).continuous⟩
      refine (ContinuousMap.zeroExtendClopen 𝕜 S c).continuous.congr fun g ↦ ?_
      by_cases hg : g ∈ H
      · lift g to H using hg
        rw [ContinuousMap.zeroExtendClopen_apply_mem S c g.property]
        exact (Subtype.val_injective.extend_apply _ _ g).symm
      · rw [ContinuousMap.zeroExtendClopen_apply_not_mem S c hg,
          extend_apply' _ _ _ (by simpa using hg), Pi.zero_apply]
    have hK : IsCompact ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) '' H) := by
      rw [← QuotientGroup.preimage_mk_one]
      exact Subgroup.isCompact_image_mk_preimage_mk _ isCompact_singleton
    rw [funext (hΦ w)]
    refine integrable_comp_mul_mul_of_isProperMap hNZ hc hK (fun g hg ↦ ?_) x y
    obtain ⟨h, rfl⟩ : ∃ h : H, (h : G) = g := by
      by_contra hne
      exact hg (extend_apply' _ _ _ hne)
    exact mem_image_of_mem _ h.property

/-- **Strongly cuspidal functions from an open subgroup, with an Iwasawa decomposition.** Let `H` be
an open subgroup of `G` that is compact modulo the centre, such that `G` is the product of `H` and
the normalizer of `N`. Let `N` map properly to the quotient of `G` by its centre, with a right
invariant measure that is finite on compact sets. If a smooth representation `σ` of `H` has no
coinvariants under `H ∩ N`, then its matrix coefficients, extended by zero to `G`, are strongly
cuspidal along `N`. -/
theorem isStronglyCuspidal_extend_matrixCoefficient_of_forall_exists_mul (hH : IsOpen (H : Set G))
    (hNZ : IsProperMap fun n : N ↦ ((n : G) : G ⧸ Subgroup.center G))
    (hHN : ∀ g : G, ∃ h ∈ H, ∃ p ∈ Subgroup.normalizer (N : Set G), g = h * p)
    (hN : Coinvariants.ker (σ.comp (N.subgroupOf H).subtype) = ⊤) (l : Dual 𝕜 V) (v : V) :
    lam.IsStronglyCuspidal (extend ((↑) : H → G) (σ.matrixCoefficient l v) 0) := by
  refine isStronglyCuspidal_extend_matrixCoefficient hH hNZ (fun g ↦ ?_) l v
  obtain ⟨h, hh, p, hp, rfl⟩ := hHN g
  have : (MulAut.conj (h * p) • N).subgroupOf H =
      MulAut.conj (⟨h, hh⟩ : H) • N.subgroupOf H := by
    have hpN : MulAut.conj p • N = N :=
      (TauCeti.map_conj_eq_conj_smul p N).symm.trans (Subgroup.mem_normalizer_iff_map_conj_eq.1 hp)
    rw [map_mul, mul_smul, hpN]
    ext k
    simp [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
  rw [this, ← map_coinvariantsKer_comp_subtype, hN, Submodule.map_top, LinearMap.range_eq_top]
  exact (σ.apply_bijective _).surjective

end Extend

end Representation
