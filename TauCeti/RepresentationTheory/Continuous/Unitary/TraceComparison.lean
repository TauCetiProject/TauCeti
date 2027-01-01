/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Unitary.CharacterIndependence
import Mathlib.RingTheory.Finiteness.Cofinite
import TauCeti.MeasureTheory.Integral.Bochner.LocallyConstant
import TauCeti.Topology.Algebra.Group.DoubleCoset
import TauCeti.Topology.Algebra.Group.FiniteType

/-!
# Comparing traces up to a multiple of the value at the identity

Let `G` be a locally profinite group that is not compact, and let `(πᵢ)` be strongly continuous
representations of `G` on Hilbert spaces in which the vectors fixed by a compact open subgroup `J`
form finite-dimensional spaces. The space `C_c^∞(G)` of locally constant functions with compact
support acts on each of them. This file proves that the value `f(1)` is not a combination of the
characters of the `πᵢ` with integral coefficients: if `∑ᵢ cᵢ tr πᵢ(f) = z f(1)` for every `f`, with
a convergent series, and the nonzero `cᵢ` are bounded away from `0`, then `z = 0`.

This is a step in the comparison of two trace formulas. For matching functions on `GL(2)` and on the
unit group of a quaternion algebra the elliptic terms agree, and what is left is an identity
`∑ᵢ tr πᵢ(f) - a f(1) = ∑ⱼ tr ρⱼ(f) - b f(1)` for functions `f` on the group of points away from
finitely many places. Here `a` and `b` are the contributions of the central elements, a volume times
a value of the test function at the remaining places. The results below give `a = b`, and by
independence of characters the two families then contain the same irreducible unitary
representations with the same multiplicities.

The bound on the coefficients is needed. For the noncompact unimodular group `𝒪ˣ ⋉ F` of a
nonarchimedean local field `F`, the Plancherel formula expresses `f(1)` by the characters of
countably many irreducible representations, with coefficients that tend to `0` along a subsequence.
Noncompactness is needed as well: for the trivial group, `f(1)` is the character of the trivial
representation at `f`.

## Main results

* `ContRepresentation.compactSpace_of_finite_setOf_invariants_ne_bot`: if the functions that are
  bi-invariant under a compact open subgroup `J` act faithfully on a family of representations, of
  which only finitely many have nonzero `J`-fixed vectors, and these form finite-dimensional spaces,
  then `G` is compact.
* `ContRepresentation.eq_zero_of_hasSum_mul_trace_eq_mul_apply_one`: the scalar term `z` vanishes.
* `ContRepresentation.eq_of_hasSum_trace_add_mul_apply_one`: `a = b` for two families.
* `ContRepresentation.hasSum_unitarilyEquivalent_zero_of_hasSum_mul_trace`: independence of
  characters in the presence of a scalar term.
* `ContRepresentation.exists_equiv_unitarilyEquivalent_of_hasSum_trace`: two families with the same
  traces up to multiples of `f(1)` are equivalent member by member along a bijection of the index
  types.

The last two results assume that all `πᵢ(f)` are Hilbert–Schmidt. This holds if the vectors of `πᵢ`
fixed by each compact open subgroup form a finite-dimensional space, by
`ContRepresentation.locallyConstantIntegratedOperator_mem_hilbertSchmidt`.

## Proof

Let `e_J` be the normalized indicator of `J`. The trace of `πᵢ(e_J)` is the dimension of the space
of `J`-fixed vectors. Since `∑ᵢ cᵢ tr πᵢ(e_J)` converges and the coefficients are bounded below,
only finitely many `πᵢ` with `cᵢ ≠ 0` have a nonzero `J`-fixed vector. The `J`-bi-invariant
functions act on the finite-dimensional spaces of `J`-fixed vectors of these `πᵢ`. If `z ≠ 0`, then
a `J`-bi-invariant function `f` that acts by zero has `∫ ‖f‖² = (f ⋆ f^*)(1) = 0`. So the
`J`-bi-invariant functions form a finite-dimensional space, `J \ G / J` is finite, and `G` is
compact.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer (1970), §16, where the traces on `GL(2)` and on a quaternion algebra are compared up to
  such a scalar term. The argument given here is different: it uses a fixed level and the finiteness
  of `J \ G / J`.
-/

public section

open LocallyConstant MeasureTheory Module TauCeti TauCeti.OperatorIdealFamily
open scoped CompactlySupported

namespace ContRepresentation

/-! ### Bi-invariant functions as functions on double cosets -/

section DoubleCoset

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {J : OpenSubgroup G}

/-- A finitely supported function on `J \ G / J`, for a compact open subgroup `J`, as a locally
constant function with compact support on `G`. -/
private def doubleCosetFun (𝕜 : Type*) [RCLike 𝕜] (hJ : IsCompact (J : Set G)) :
    (DoubleCoset.Quotient (J : Set G) J →₀ 𝕜) →ₗ[𝕜] compactlySupported 𝕜 G 𝕜 where
  toFun a := ⟨⟨fun x ↦ a (DoubleCoset.mk J J x), by
      have := DoubleCoset.discreteTopology_quotient (H := (J : Subgroup G)) J.isOpen
      exact (IsLocallyConstant.of_discrete a).comp_continuous
        (DoubleCoset.isOpenQuotientMap_mk _ _).continuous⟩, by
      refine mem_compactlySupported.2 (.intro (a.support.isCompact_biUnion fun q _ ↦
        (hJ.mul isCompact_singleton).mul hJ : IsCompact (⋃ q ∈ a.support,
          DoubleCoset.doubleCoset q.out (J : Set G) J)) fun x hx ↦ ?_)
      by_contra h
      exact hx (Set.mem_biUnion (Finsupp.mem_support_iff.2 h)
        ((DoubleCoset.mem_quotToDoubleCoset_iff _ x).2 rfl))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {𝕜 : Type*} [RCLike 𝕜] (hJ : IsCompact (J : Set G))

private theorem doubleCosetFun_apply (a : DoubleCoset.Quotient (J : Set G) J →₀ 𝕜) (x : G) :
    (doubleCosetFun 𝕜 hJ a : LocallyConstant G 𝕜) x = a (DoubleCoset.mk J J x) :=
  rfl

private theorem doubleCosetFun_injective : Function.Injective (doubleCosetFun 𝕜 hJ) :=
  fun a b h ↦ Finsupp.ext fun q ↦ by
    rw [← DoubleCoset.out_eq' q, ← doubleCosetFun_apply hJ, h, doubleCosetFun_apply]

private theorem doubleCosetFun_mul_left (a : DoubleCoset.Quotient (J : Set G) J →₀ 𝕜) :
    ∀ u ∈ J, ∀ x, (doubleCosetFun 𝕜 hJ a : LocallyConstant G 𝕜) (u * x) =
      (doubleCosetFun 𝕜 hJ a : LocallyConstant G 𝕜) x := fun u hu x ↦ by
  rw [doubleCosetFun_apply, doubleCosetFun_apply]
  exact congrArg a (DoubleCoset.mk_mem_mul (H := (J : Subgroup G)) ⟨u, hu⟩ x)

private theorem doubleCosetFun_mul_right (a : DoubleCoset.Quotient (J : Set G) J →₀ 𝕜) :
    ∀ u ∈ J, ∀ x, (doubleCosetFun 𝕜 hJ a : LocallyConstant G 𝕜) (x * u) =
      (doubleCosetFun 𝕜 hJ a : LocallyConstant G 𝕜) x := fun u hu x ↦ by
  rw [doubleCosetFun_apply, doubleCosetFun_apply]
  exact congrArg a (DoubleCoset.mk_mul_mem (K := (J : Subgroup G)) ⟨u, hu⟩ x)

/-- If the functions on `J \ G / J` form a finite-dimensional space, then `G` is compact. -/
private theorem compactSpace_of_finite_finsupp
    [Module.Finite 𝕜 (DoubleCoset.Quotient (J : Set G) J →₀ 𝕜)] (hJ : IsCompact (J : Set G)) :
    CompactSpace G :=
  have : Finite (DoubleCoset.Quotient (J : Set G) J) :=
    Module.Finite.finite_basis (Finsupp.basisSingleOne (R := 𝕜))
  (J : Subgroup G).compactSpace_of_finite_doubleCoset J hJ hJ

end DoubleCoset

/-! ### The scalar term -/

section Group

variable {𝕜 G ι : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)] [∀ i, NormedSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)] {π : ∀ i, ContRepresentation 𝕜 G (H i)}
  (hπ : ∀ i v, Continuous fun g ↦ π i g v) (m : Measure G) [m.IsHaarMeasure]
  {J : OpenSubgroup G} (hJ : IsCompact (J : Set G))

/-- The functions on `J \ G / J` that act by zero in a representation form a subspace of finite
codimension, if the vectors fixed by `J` form a finite-dimensional space `W`: such a function acts
by zero if it acts by zero on `W`, and it maps `W` to itself. -/
private theorem coFG_ker_comp_doubleCosetFun (i : ι)
    [FiniteDimensional 𝕜 ((π i).restrict (J : Subgroup G).subtype).invariants] :
    (LinearMap.ker (locallyConstantIntegratedOperator (π i) (hπ i) m ∘ₗ
      doubleCosetFun 𝕜 hJ)).CoFG := by
  have hJu := HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply 𝕜 m J hJ
  have hP := isProj_locallyConstantIntegratedOperator_normalizedIndicator (π i) (hπ i) m hJu
  have hl a := locallyConstantIntegratedOperator_normalizedIndicator_comp (π i) (hπ i) m hJu
    (doubleCosetFun_mul_left (𝕜 := 𝕜) hJ a)
  have hr a := locallyConstantIntegratedOperator_comp_normalizedIndicator (π i) (hπ i) m hJu
    (doubleCosetFun_mul_right (𝕜 := 𝕜) hJ a)
  set W := ((π i).restrict (J : Subgroup G).subtype).invariants
  set Φ := locallyConstantIntegratedOperator (π i) (hπ i) m ∘ₗ doubleCosetFun 𝕜 hJ
  have hmem a v : Φ a v ∈ W := congr($(hl a) v) ▸ hP.map_mem _
  let F : (DoubleCoset.Quotient (J : Set G) J →₀ 𝕜) →ₗ[𝕜] W →ₗ[𝕜] W :=
    { toFun a := (Φ a).toLinearMap.restrict fun v _ ↦ hmem a v
      map_add' a a' := by ext; simp
      map_smul' c a := by ext; simp }
  refine (Submodule.CoFG.ker F).of_le fun a ha ↦ ?_
  rw [LinearMap.mem_ker] at ha ⊢
  ext v
  have h0 := congr(($ha ⟨_, hP.map_mem v⟩ : H i))
  exact congr($(hr a) v).symm.trans (by simpa [F, Φ] using h0)

/-- The functions on `J \ G / J` that act by zero in every `πᵢ` form a subspace of finite
codimension, if only finitely many `πᵢ` have nonzero vectors fixed by `J`. -/
private theorem coFG_iInf_ker_comp_doubleCosetFun
    (hfd : ∀ i, FiniteDimensional 𝕜 ((π i).restrict (J : Subgroup G).subtype).invariants)
    (hfin : {i | ((π i).restrict (J : Subgroup G).subtype).invariants ≠ ⊥}.Finite) :
    (⨅ i, LinearMap.ker (locallyConstantIntegratedOperator (π i) (hπ i) m ∘ₗ
      doubleCosetFun 𝕜 hJ)).CoFG := by
  refine (Submodule.CoFG.sInf_of_finite (hfin.image fun i ↦ LinearMap.ker
    (locallyConstantIntegratedOperator (π i) (hπ i) m ∘ₗ doubleCosetFun 𝕜 hJ)) ?_).of_le
      (le_iInf fun i ↦ ?_)
  · rintro _ ⟨i, -, rfl⟩
    exact coFG_ker_comp_doubleCosetFun hπ m hJ i
  by_cases hi : ((π i).restrict (J : Subgroup G).subtype).invariants = ⊥
  · refine le_top.trans_eq (LinearMap.ker_eq_top.2 (LinearMap.ext fun a ↦ ?_)).symm
    have hJu := HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply 𝕜 m J hJ
    ext v
    have h := (isProj_locallyConstantIntegratedOperator_normalizedIndicator (π i) (hπ i) m
      hJu).map_mem (locallyConstantIntegratedOperator (π i) (hπ i) m (doubleCosetFun 𝕜 hJ a) v)
    rw [hi, Submodule.mem_bot, ← ContinuousLinearMap.comp_apply,
      locallyConstantIntegratedOperator_normalizedIndicator_comp _ _ m hJu
        (doubleCosetFun_mul_left hJ a)] at h
    simpa using h
  · exact sInf_le ⟨i, hi, rfl⟩

include hJ in
/-- **A compactness criterion.** Let `J` be a compact open subgroup of `G`, and let `(πᵢ)` be
strongly continuous representations on Hilbert spaces, of which only finitely many have nonzero
vectors fixed by `J`, and these vectors form finite-dimensional spaces. If no nonzero
`J`-bi-invariant function acts by zero in every `πᵢ`, then `G` is compact. -/
theorem compactSpace_of_finite_setOf_invariants_ne_bot
    (hfd : ∀ i, FiniteDimensional 𝕜 ((π i).restrict (J : Subgroup G).subtype).invariants)
    (hfin : {i | ((π i).restrict (J : Subgroup G).subtype).invariants ≠ ⊥}.Finite)
    (hinj : ∀ f : compactlySupported 𝕜 G 𝕜,
      (∀ u ∈ J, ∀ x, (f : LocallyConstant G 𝕜) (u * x) = (f : LocallyConstant G 𝕜) x) →
      (∀ u ∈ J, ∀ x, (f : LocallyConstant G 𝕜) (x * u) = (f : LocallyConstant G 𝕜) x) →
      (∀ i, locallyConstantIntegratedOperator (π i) (hπ i) m f = 0) → f = 0) :
    CompactSpace G := by
  have := (Module.Finite.iff_cofg_bot 𝕜 _).1 <|
    (coFG_iInf_ker_comp_doubleCosetFun hπ m hJ hfd hfin).of_le fun a ha ↦ by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply] at ha
      refine (Submodule.mem_bot 𝕜).2 (doubleCosetFun_injective hJ ?_)
      rw [map_zero]
      exact hinj _ (doubleCosetFun_mul_left hJ a) (doubleCosetFun_mul_right hJ a) ha
  exact compactSpace_of_finite_finsupp (𝕜 := 𝕜) hJ

omit [T2Space G] in
/-- If the series `∑ᵢ cᵢ tr πᵢ(e_J)` converges, where the nonzero `cᵢ` are bounded away from `0`,
then only finitely many `πᵢ` with `cᵢ ≠ 0` have nonzero vectors fixed by `J`. -/
private theorem finite_setOf_invariants_ne_bot {c : ι → 𝕜} {δ : ℝ} (hδ : 0 < δ)
    (hc : ∀ i, c i ≠ 0 → δ ≤ ‖c i‖) (hfd : ∀ i, c i ≠ 0 →
      FiniteDimensional 𝕜 ((π i).restrict (J : Subgroup G).subtype).invariants)
    (hs : Summable fun i ↦ c i * (locallyConstantIntegratedOperator (π i) (hπ i) m
      (HeckeAlgebra.normalizedIndicator _ J hJ (HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply
        𝕜 m J hJ)).toCompactlySupported).trace) :
    {i | c i ≠ 0 ∧ ((π i).restrict (J : Subgroup G).subtype).invariants ≠ ⊥}.Finite := by
  simp only [trace_locallyConstantIntegratedOperator_normalizedIndicator] at hs
  refine (Filter.eventually_cofinite.1 (hs.norm.tendsto_cofinite_zero.eventually_lt_const
    hδ)).subset fun i ⟨hi, hne⟩ ↦ not_lt.2 ?_
  have := hfd i hi
  have h1 : (1 : ℝ) ≤ finrank 𝕜 ((π i).restrict (J : Subgroup G).subtype).invariants :=
    mod_cast Submodule.one_le_finrank_iff.2 hne
  rw [norm_mul, RCLike.norm_natCast]
  exact (hc i hi).trans (le_mul_of_one_le_right (norm_nonneg _) h1)

include hJ in
/-- **The scalar term vanishes.** Let `J` be a compact open subgroup of a noncompact group `G`, let
`(πᵢ)` be strongly continuous representations of `G` on Hilbert spaces, and let `(cᵢ)` be
coefficients whose nonzero values are bounded away from `0`, for instance integers. Suppose that the
vectors of `πᵢ` fixed by `J` form a finite-dimensional space whenever `cᵢ ≠ 0`. If
`∑ᵢ cᵢ tr πᵢ(f) = z f(1)` for every locally constant `f` with compact support, then `z = 0`. -/
theorem eq_zero_of_hasSum_mul_trace_eq_mul_apply_one [NoncompactSpace G]
    {c : ι → 𝕜} {δ : ℝ} (hδ : 0 < δ) (hc : ∀ i, c i ≠ 0 → δ ≤ ‖c i‖)
    (hfd : ∀ i, c i ≠ 0 →
      FiniteDimensional 𝕜 ((π i).restrict (J : Subgroup G).subtype).invariants) {z : 𝕜}
    (h : ∀ f : compactlySupported 𝕜 G 𝕜,
      HasSum (fun i ↦ c i * (locallyConstantIntegratedOperator (π i) (hπ i) m f).trace)
        (z * (f : LocallyConstant G 𝕜) 1)) : z = 0 := by
  by_contra hz
  refine not_compactSpace_iff.2 ‹_› (compactSpace_of_finite_setOf_invariants_ne_bot
    (π := fun i : {i // c i ≠ 0} ↦ π i) (fun i ↦ hπ i) m hJ (fun i ↦ hfd i i.property) ?_ ?_)
  · exact ((finite_setOf_invariants_ne_bot hπ m hJ hδ hc hfd (h _).summable).preimage
      Subtype.val_injective.injOn).subset fun i hi ↦ ⟨i.property, hi⟩
  · intro f _ _ hf
    -- `f ⋆ f^*` acts by zero, and its value at `1` is `∫ ‖f‖²`.
    have h0 := (h ((HaarMeasureWithValues.ofMeasureRCLike 𝕜 m).convolution f
      (compactlySupported.involution 𝕜 G f))).unique (hasSum_zero.congr_fun fun i ↦ by
        by_cases hi : c i = 0
        · simp [hi]
        · simp [locallyConstantIntegratedOperator_convolution, hf ⟨i, hi⟩])
    rw [HaarMeasureWithValues.convolution_ofMeasureRCLike_self_involution_apply_one] at h0
    exact (compactlySupported.integral_sq_norm_eq_zero_iff m).1 (by simpa [hz] using h0)

include hJ in
/-- **The scalar terms agree.** Let `J` be a compact open subgroup of a noncompact group `G`, and
let `(πᵢ)` and `(ρⱼ)` be families of strongly continuous representations of `G` on Hilbert spaces,
in each of which the vectors fixed by `J` form a finite-dimensional space. If for every locally
constant `f` with compact support the numbers `∑ᵢ tr πᵢ(f) - a f(1)` and `∑ⱼ tr ρⱼ(f) - b f(1)`
agree, then `a = b`. Their common value `t` may depend on `f` in any way. -/
theorem eq_of_hasSum_trace_add_mul_apply_one [NoncompactSpace G] {κ : Type*}
    {K : κ → Type*} [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace 𝕜 (K j)]
    [∀ j, NormedSpace ℝ (K j)] [∀ j, CompleteSpace (K j)] {ρ : ∀ j, ContRepresentation 𝕜 G (K j)}
    (hρ : ∀ j v, Continuous fun g ↦ ρ j g v)
    (hπJ : ∀ i, FiniteDimensional 𝕜 ((π i).restrict (J : Subgroup G).subtype).invariants)
    (hρJ : ∀ j, FiniteDimensional 𝕜 ((ρ j).restrict (J : Subgroup G).subtype).invariants) {a b : 𝕜}
    (h : ∀ f : compactlySupported 𝕜 G 𝕜, ∃ t,
      HasSum (fun i ↦ (locallyConstantIntegratedOperator (π i) (hπ i) m f).trace)
        (t + a * (f : LocallyConstant G 𝕜) 1) ∧
      HasSum (fun j ↦ (locallyConstantIntegratedOperator (ρ j) (hρ j) m f).trace)
        (t + b * (f : LocallyConstant G 𝕜) 1)) : a = b := by
  by_contra hab
  obtain ⟨t, h1, h2⟩ := h (HeckeAlgebra.normalizedIndicator _ J hJ
    (HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply 𝕜 m J hJ)).toCompactlySupported
  have hπf := finite_setOf_invariants_ne_bot (c := fun _ ↦ 1) hπ m hJ one_pos (by simp)
    (fun i _ ↦ hπJ i) (by simpa using h1.summable)
  have hρf := finite_setOf_invariants_ne_bot (c := fun _ ↦ 1) hρ m hJ one_pos (by simp)
    (fun j _ ↦ hρJ j) (by simpa using h2.summable)
  simp only [ne_eq, one_ne_zero, not_false_eq_true, true_and] at hπf hρf
  -- A function on `J \ G / J` that acts by zero in both families has `∫ ‖f‖² = 0`.
  have := (Module.Finite.iff_cofg_bot 𝕜 _).1 <|
    ((coFG_iInf_ker_comp_doubleCosetFun hπ m hJ hπJ hπf).inf
      (coFG_iInf_ker_comp_doubleCosetFun hρ m hJ hρJ hρf)).of_le fun x hx ↦ by
      simp only [Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
        LinearMap.comp_apply] at hx
      obtain ⟨t, h1, h2⟩ := h ((HaarMeasureWithValues.ofMeasureRCLike 𝕜 m).convolution
        (doubleCosetFun 𝕜 hJ x) (compactlySupported.involution 𝕜 G (doubleCosetFun 𝕜 hJ x)))
      simp only [locallyConstantIntegratedOperator_convolution, hx.1, hx.2,
        ContinuousLinearMap.zero_comp, ContinuousLinearMap.trace_zero,
        HaarMeasureWithValues.convolution_ofMeasureRCLike_self_involution_apply_one] at h1 h2
      have h0 := (h1.unique hasSum_zero).trans (h2.unique hasSum_zero).symm
      refine (Submodule.mem_bot 𝕜).2 (doubleCosetFun_injective hJ ?_)
      rw [map_zero]
      refine (compactlySupported.integral_sq_norm_eq_zero_iff m).1 ?_
      simpa [hab] using h0
  exact not_compactSpace_iff.2 ‹_› (compactSpace_of_finite_finsupp (𝕜 := 𝕜) hJ)

end Group

/-! ### Irreducible unitary representations -/

section LocallyProfinite

variable {G ι : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (m : Measure G) [m.IsHaarMeasure] [m.IsInvInvariant]

section Irreducible

variable {H : ι → Type*} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
  [∀ i, CompleteSpace (H i)] {π : ∀ i, ContRepresentation ℂ G (H i)}

omit [T2Space G] [WeaklyLocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The locally constant functions in `C_c(G)` are stable under left translation. -/
private theorem exists_mem_range_translate (g : G) {f : C_c(G, ℂ)}
    (hf : f ∈ LinearMap.range (compactlySupported.toCompactlySupportedContinuousMap ℂ G ℂ)) :
    ∃ f' ∈ LinearMap.range (compactlySupported.toCompactlySupportedContinuousMap ℂ G ℂ),
      ∀ x, f' x = f (g⁻¹ * x) := by
  obtain ⟨f, rfl⟩ := hf
  exact ⟨_, ⟨compactlySupportedRep ℂ G G ℂ g f, rfl⟩, fun x ↦ by simp⟩

omit [T2Space G] [m.IsInvInvariant] in
/-- Some locally constant function acts by a nonzero operator in an irreducible representation. -/
private theorem exists_mem_range_integratedOperatorCc_ne_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] {σ : ContRepresentation ℂ G V}
    (hσ : ∀ v, Continuous fun g ↦ σ g v) (hi : σ.IsTopologicallyIrreducible) :
    ∃ f ∈ LinearMap.range (compactlySupported.toCompactlySupportedContinuousMap ℂ G ℂ),
      integratedOperatorCc σ hσ m f ≠ 0 := by
  have := hi.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨f, hf⟩ := exists_locallyConstantIntegratedOperator_apply_ne_zero σ hσ m hv
  exact ⟨_, ⟨f, rfl⟩, fun h ↦ hf (by
    rw [locallyConstantIntegratedOperator_eq_integratedOperatorCc, h, zero_apply])⟩

/-- **Independence of characters with a scalar term.** Let `(πᵢ)` be strongly continuous
irreducible unitary representations of a noncompact locally profinite unimodular group `G`, possibly
equivalent to each other, and let `(cᵢ)` be coefficients whose nonzero values are bounded away from
`0`, for instance integers. Suppose that `πᵢ(f)` is Hilbert–Schmidt for every test function `f`
whenever `cᵢ ≠ 0`. If `∑ᵢ cᵢ tr πᵢ(f) = z f(1)` for every locally constant `f` with compact support,
then the coefficients of each unitary equivalence class add up to zero; also `z = 0`, by
`ContRepresentation.eq_zero_of_hasSum_mul_trace_eq_mul_apply_one`. -/
theorem hasSum_unitarilyEquivalent_zero_of_hasSum_mul_trace [NoncompactSpace G]
    (hu : ∀ i, (π i).IsUnitary) (hπ : ∀ i v, Continuous fun g ↦ π i g v)
    (hirr : ∀ i, (π i).IsTopologicallyIrreducible)
    {c : ι → ℂ} {δ : ℝ} (hδ : 0 < δ) (hc : ∀ i, c i ≠ 0 → δ ≤ ‖c i‖)
    (hHS : ∀ i, c i ≠ 0 → ∀ f, locallyConstantIntegratedOperator (π i) (hπ i) m f ∈
      ((hilbertSchmidt ℂ).operatorGauge (H i) (H i)).finiteSubmodule) {z : ℂ}
    (h : ∀ f : compactlySupported ℂ G ℂ,
      HasSum (fun i ↦ c i * (locallyConstantIntegratedOperator (π i) (hπ i) m f).trace)
        (z * (f : LocallyConstant G ℂ) 1)) (i : ι) :
    HasSum (fun j : {j // (π j).UnitarilyEquivalent (π i)} ↦ c j) 0 := by
  obtain ⟨J, hJ, -⟩ := NonarchimedeanGroup.isCoinitial_isCompact_openSubgroup (⊤ : OpenSubgroup G)
  have hz := eq_zero_of_hasSum_mul_trace_eq_mul_apply_one hπ m hJ hδ hc (fun i hi ↦
    (locallyConstantIntegratedOperator_normalizedIndicator_mem_hilbertSchmidt_iff m (hπ i)
      (HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply ℂ m J hJ)).1 (hHS i hi _)) h
  refine hasSum_unitarilyEquivalent_zero m (fun g f hf ↦ exists_mem_range_translate g hf) hu hπ hirr
    ?_ (fun i _ ↦ exists_mem_range_integratedOperatorCc_ne_zero m (hπ i) (hirr i)) ?_ i
  · rintro i hi _ ⟨f, rfl⟩
    rw [← locallyConstantIntegratedOperator_eq_integratedOperatorCc]
    exact hHS i hi f
  · rintro _ ⟨f, rfl⟩
    simp only [← locallyConstantIntegratedOperator_eq_integratedOperatorCc]
    simpa [hz, (hu _).trace_locallyConstantIntegratedOperator_convolution_involution_self m] using
      h ((HaarMeasureWithValues.ofMeasureRCLike ℂ m).convolution
        (compactlySupported.involution ℂ G f) f)

/-- **Comparison of two families of representations.** Let `(πᵢ)` and `(ρⱼ)` be families of
strongly continuous irreducible unitary representations of a noncompact locally profinite unimodular
group `G`, all acting by Hilbert–Schmidt operators on locally constant functions with compact
support. If for every such `f` the numbers `∑ᵢ tr πᵢ(f) - a f(1)` and `∑ⱼ tr ρⱼ(f) - b f(1)` agree,
then there is a bijection `e` of the index types such that `πᵢ` is unitarily equivalent to `ρ (e i)`
for every `i`. Moreover `a = b`, by `ContRepresentation.eq_of_hasSum_trace_add_mul_apply_one`. -/
theorem exists_equiv_unitarilyEquivalent_of_hasSum_trace [NoncompactSpace G] {κ : Type*}
    {K : κ → Type*} [∀ j, NormedAddCommGroup (K j)] [∀ j, InnerProductSpace ℂ (K j)]
    [∀ j, CompleteSpace (K j)] {ρ : ∀ j, ContRepresentation ℂ G (K j)}
    (hπ : ∀ i, (π i).IsUnitary) (hπc : ∀ i v, Continuous fun g ↦ π i g v)
    (hπi : ∀ i, (π i).IsTopologicallyIrreducible)
    (hπHS : ∀ i f, locallyConstantIntegratedOperator (π i) (hπc i) m f ∈
      ((hilbertSchmidt ℂ).operatorGauge (H i) (H i)).finiteSubmodule)
    (hρ : ∀ j, (ρ j).IsUnitary) (hρc : ∀ j v, Continuous fun g ↦ ρ j g v)
    (hρi : ∀ j, (ρ j).IsTopologicallyIrreducible)
    (hρHS : ∀ j f, locallyConstantIntegratedOperator (ρ j) (hρc j) m f ∈
      ((hilbertSchmidt ℂ).operatorGauge (K j) (K j)).finiteSubmodule) {a b : ℂ}
    (h : ∀ f : compactlySupported ℂ G ℂ, ∃ t,
      HasSum (fun i ↦ (locallyConstantIntegratedOperator (π i) (hπc i) m f).trace)
        (t + a * (f : LocallyConstant G ℂ) 1) ∧
      HasSum (fun j ↦ (locallyConstantIntegratedOperator (ρ j) (hρc j) m f).trace)
        (t + b * (f : LocallyConstant G ℂ) 1)) :
    ∃ e : ι ≃ κ, ∀ i, (π i).UnitarilyEquivalent (ρ (e i)) := by
  obtain ⟨J, hJ, -⟩ := NonarchimedeanGroup.isCoinitial_isCompact_openSubgroup (⊤ : OpenSubgroup G)
  have hJu := HaarMeasureWithValues.isUnit_ofMeasureRCLike_apply ℂ m J hJ
  have hab := eq_of_hasSum_trace_add_mul_apply_one hπc m hJ hρc
    (fun i ↦ (locallyConstantIntegratedOperator_normalizedIndicator_mem_hilbertSchmidt_iff m (hπc i)
      hJu).1 (hπHS i _))
    (fun j ↦ (locallyConstantIntegratedOperator_normalizedIndicator_mem_hilbertSchmidt_iff m (hρc j)
      hJu).1 (hρHS j _)) h
  refine exists_equiv_unitarilyEquivalent_of_hasSum_sq_hilbertSchmidtNorm m
    (fun g f hf ↦ exists_mem_range_translate g hf) hπ hπc hπi ?_
    (fun i ↦ exists_mem_range_integratedOperatorCc_ne_zero m (hπc i) (hπi i)) hρ hρc hρi ?_
    (fun j ↦ exists_mem_range_integratedOperatorCc_ne_zero m (hρc j) (hρi j)) ?_
  · rintro i _ ⟨f, rfl⟩
    rw [← locallyConstantIntegratedOperator_eq_integratedOperatorCc]
    exact hπHS i f
  · rintro j _ ⟨f, rfl⟩
    rw [← locallyConstantIntegratedOperator_eq_integratedOperatorCc]
    exact hρHS j f
  · rintro _ ⟨f, rfl⟩
    obtain ⟨t, h1, h2⟩ := h ((HaarMeasureWithValues.ofMeasureRCLike ℂ m).convolution
      (compactlySupported.involution ℂ G f) f)
    simp only [(hπ _).trace_locallyConstantIntegratedOperator_convolution_involution_self m,
      (hρ _).trace_locallyConstantIntegratedOperator_convolution_involution_self m, ← hab] at h1 h2
    have hs := ((RCLike.summable_ofReal ℂ).1 h1.summable).hasSum
    simp only [← locallyConstantIntegratedOperator_eq_integratedOperatorCc]
    refine ⟨_, hs, Complex.hasSum_ofReal.1 ?_⟩
    rwa [← h1.unique (Complex.hasSum_ofReal.2 hs)]

end Irreducible

end LocallyProfinite

end ContRepresentation
