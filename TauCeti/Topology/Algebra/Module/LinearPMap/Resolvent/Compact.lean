/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.Normed.Operator.Compact.Eigenspace
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Conj
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Shift
import Mathlib.Analysis.Real.Cardinality
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.SpectralMapping

/-!
# Partial linear maps with compact resolvent

A partial linear map `A : X →ₗ.[𝕜] X` has *compact resolvent* when its resolvent
`R(lambda) = (lambda • I - A)⁻¹` is a compact operator at some point `lambda` of its resolvent set.
By the resolvent identity `R(mu) = R(lambda) - (mu - lambda) R(lambda) R(mu)` and the ideal property
of compact operators, the resolvent is then compact at every point of the resolvent set, when `X` is
a topological module over a ring; off the resolvent set it is `0`, hence compact as
well. So the choice of the point is immaterial, and compactness can be tested at any convenient one,
such as `lambda = i` for a self-adjoint operator.

The inverse `(A - lambda)⁻¹` of the opposite shift is the resolvent of `-A` at `-lambda`, and
`R(-lambda, -A) = -R(lambda, A)` (`LinearPMap.resolvent_neg`). Hence, when addition and negation on
`X` are continuous, `-A` has compact resolvent exactly when `A` does, and the convention
`(A - lambda)⁻¹` defines the same class of operators as `(lambda - A)⁻¹`.

On a complex Banach space, an operator with compact resolvent has discrete spectrum made of
eigenvalues of finite multiplicity; for self-adjoint operators on a Hilbert space the converse also
holds (Reed–Simon XIII.64). Examples include Dirac and Laplace-type operators on closed manifolds
and the Dirac operators of spectral triples. On a Hausdorff topological vector space over a complete
nontrivially normed field, the kernel of an operator with compact resolvent is finite-dimensional:
for `lambda ≠ 0` the resolvent `R(lambda)` acts on it as multiplication by `lambda⁻¹`. On a normed
space its range is closed, being the range of the compact perturbation `1 - lambda R(lambda)` of the
identity.

## Main definitions

* `LinearPMap.HasCompactResolvent`: some resolvent of `A` is a compact operator.

## Main results

* `LinearPMap.isCompactOperator_resolvent_of_isCompactOperator_resolvent`: on a topological module
  over a ring, compactness of one resolvent gives compactness of the resolvent at
  every scalar.
* `LinearPMap.hasCompactResolvent_iff_isCompactOperator_resolvent`: on such a module, compact
  resolvent can be tested at any single point of the resolvent set.
* `LinearPMap.hasCompactResolvent_neg_iff`: when `X` is a topological additive group, `-A` has
  compact resolvent exactly when `A` does.
* `LinearPMap.hasCompactResolvent_conj_iff`: conjugation by a continuous linear equivalence
  preserves compact resolvent.
* `LinearPMap.HasCompactResolvent.finiteDimensional_ker`: on a Hausdorff topological vector space
  over a complete nontrivially normed field, an operator with compact resolvent has a
  finite-dimensional kernel.
* `LinearPMap.HasCompactResolvent.isClosed_range`: an operator with compact resolvent on a normed
  space has closed range.
* `LinearPMap.HasCompactResolvent.separableSpace`: a topological vector space over a nontrivially
  normed field that carries a densely defined operator with compact resolvent is separable.
* `LinearPMap.finiteDimensional_of_hasCompactResolvent_toPMap_top`: on a Hausdorff topological
  vector space over a complete nontrivially normed field, a continuous linear operator defined on
  the entire space has compact resolvent only in finite dimensions.
* `LinearPMap.HasCompactResolvent.countable_spectrum`: on a Banach space, an operator with compact
  resolvent has countable spectrum. A point `w` of the spectrum of `A` is `z - μ⁻¹` for the point
  `μ = (z - w)⁻¹` of the spectrum of the compact operator `R(z)`
  (`TauCeti.LinearPMap.notMem_spectrum_resolvent_iff`), whose spectrum is countable
  (`IsCompactOperator.countable_spectrum`).
* `LinearPMap.HasCompactResolvent.exists_mem_Ioo_ofReal_mem_continuousResolventSet`: over `ℝ` or
  `ℂ`, every nonempty open real interval then contains a resolvent point.
* `LinearPMap.exists_real_norm_le_mul_norm_resolvent`: over `ℝ` or `ℂ`, a lower bound for `c - A`,
  for some real `c`, through a compact resolvent of `A`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Chapter III, §6.8.
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics IV: Analysis of Operators*,
  §XIII.14.
-/

public section

noncomputable section

open Filter Topology Pointwise

namespace LinearPMap

/-! ## Compact resolvents -/

section Definition

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {lambda : 𝕜}

variable (A) in
/-- A partial linear map `A` has **compact resolvent** if its resolvent
`R(lambda) = (lambda • I - A)⁻¹` is a compact operator at some point `lambda` of its resolvent
set. When `X` is a topological module over a ring, it is then compact at every scalar
(`LinearPMap.HasCompactResolvent.isCompactOperator_resolvent`). -/
def HasCompactResolvent : Prop :=
  ∃ lambda ∈ A.continuousResolventSet, IsCompactOperator (A.resolvent lambda)

/-- Unfolding of `LinearPMap.HasCompactResolvent`. -/
theorem hasCompactResolvent_def :
    A.HasCompactResolvent ↔
      ∃ lambda ∈ A.continuousResolventSet, IsCompactOperator (A.resolvent lambda) :=
  Iff.rfl

/-- A compact resolvent at a single resolvent point gives a compact resolvent. -/
theorem HasCompactResolvent.of_isCompactOperator_resolvent (hl : lambda ∈ A.continuousResolventSet)
    (hc : IsCompactOperator (A.resolvent lambda)) : A.HasCompactResolvent :=
  ⟨lambda, hl, hc⟩

/-- An operator with compact resolvent has a nonempty resolvent set. -/
theorem HasCompactResolvent.nonempty_continuousResolventSet (h : A.HasCompactResolvent) :
    A.continuousResolventSet.Nonempty :=
  let ⟨lambda, hl, _⟩ := h
  ⟨lambda, hl⟩

end Definition

section Compact

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [IsTopologicalAddGroup X] [ContinuousConstSMul 𝕜 X]
variable {A : X →ₗ.[𝕜] X} {lambda : 𝕜}

/-- If the resolvent of `A` is compact at one point of the resolvent set, then it is compact at
every scalar. -/
theorem isCompactOperator_resolvent_of_isCompactOperator_resolvent
    (hl : lambda ∈ A.continuousResolventSet) (hc : IsCompactOperator (A.resolvent lambda))
    (mu : 𝕜) : IsCompactOperator (A.resolvent mu) := by
  by_cases hm : mu ∈ A.continuousResolventSet
  swap
  · rw [resolvent_of_notMem_continuousResolventSet hm]
    exact isCompactOperator_zero
  -- The resolvent identity gives `R(mu) = R(lambda) - (mu - lambda) R(lambda) R(mu)`.
  have hR : ⇑(A.resolvent mu) =
      ⇑(A.resolvent lambda) - (mu - lambda) • (A.resolvent lambda ∘ A.resolvent mu) := by
    ext y
    rw [Pi.sub_apply, Pi.smul_apply, Function.comp_apply, ← resolvent_sub_resolvent_apply hl hm,
      sub_sub_cancel]
  rw [hR]
  exact hc.sub ((hc.comp_clm (A.resolvent mu)).smul (mu - lambda))

/-- The resolvent of an operator with compact resolvent is compact at every scalar. -/
theorem HasCompactResolvent.isCompactOperator_resolvent (h : A.HasCompactResolvent) (mu : 𝕜) :
    IsCompactOperator (A.resolvent mu) :=
  let ⟨_, hl, hc⟩ := h
  isCompactOperator_resolvent_of_isCompactOperator_resolvent hl hc mu

/-- Compact resolvent can be tested at any single point of the resolvent set. -/
theorem hasCompactResolvent_iff_isCompactOperator_resolvent
    (hl : lambda ∈ A.continuousResolventSet) :
    A.HasCompactResolvent ↔ IsCompactOperator (A.resolvent lambda) :=
  ⟨fun h => h.isCompactOperator_resolvent lambda,
    HasCompactResolvent.of_isCompactOperator_resolvent hl⟩

/-- An operator has compact resolvent exactly when its resolvent set is nonempty and its
resolvent is compact at every scalar. -/
theorem hasCompactResolvent_iff_forall_isCompactOperator_resolvent :
    A.HasCompactResolvent ↔
      A.continuousResolventSet.Nonempty ∧ ∀ mu, IsCompactOperator (A.resolvent mu) :=
  ⟨fun h => ⟨h.nonempty_continuousResolventSet, h.isCompactOperator_resolvent⟩,
    fun ⟨⟨lambda, hl⟩, h⟩ => ⟨lambda, hl, h lambda⟩⟩

end Compact

section ClosedRange

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {A : X →ₗ.[𝕜] X}

/-- **An operator with compact resolvent has closed range**, on a normed space. -/
theorem HasCompactResolvent.isClosed_range (h : A.HasCompactResolvent) :
    _root_.IsClosed (LinearMap.range A.toFun : Set X) := by
  -- At a point `lambda` of the resolvent set, the range of `A` is the range of the compact
  -- perturbation `1 - lambda R(lambda)` of the identity, which is closed: for `x` in the domain,
  -- `A x = (1 - lambda R(lambda)) (A x - lambda x)`, and
  -- `(1 - lambda R(lambda)) z = A (-R(lambda) z)`.
  obtain ⟨lambda, hl, hc⟩ := h
  have hK : IsCompactOperator (lambda • A.resolvent lambda) := by
    rw [FunLike.coe_smul]
    exact hc.smul lambda
  convert hK.isClosed_range_one_sub using 1
  ext y
  simp only [SetLike.mem_coe, LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨A x - lambda • (x : X), ?_⟩
    have hx : A.resolvent lambda (A x - lambda • (x : X)) = -(x : X) := by
      rw [← neg_sub, _root_.map_neg, resolvent_smul_sub_apply hl]
    simp [hx]
  · rintro ⟨z, rfl⟩
    refine ⟨-⟨_, A.resolvent_mem_domain lambda z⟩, ?_⟩
    rw [toFun_eq_coe, map_neg, apply_resolvent hl, neg_sub]
    simp

end ClosedRange

section Separable

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup X] [TopologicalSpace X]
  [Module 𝕜 X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] {A : X →ₗ.[𝕜] X}

/-- A topological vector space over a nontrivially normed field that carries a densely defined
operator with compact resolvent is separable. No norm, completeness or separation axiom is
assumed. -/
theorem HasCompactResolvent.separableSpace (h : A.HasCompactResolvent)
    (hd : Dense (A.domain : Set X)) : TopologicalSpace.SeparableSpace X := by
  -- On a normed space the range of a compact operator is separable, but a compact subset of a
  -- topological vector space need not be. Instead, let the resolvent `R` map the neighbourhood `U`
  -- of `0` into the compact set `K`, and let `‖c‖ > 1`. The range of `R` is dense and lies in the
  -- union of the compact sets `c ^ m • K`, so for each `n` countably many translates of
  -- `c ^ (-n) • U` cover `X`. The images under `R` of their centres, for all `n`, are dense in the
  -- range of `R`, because `c ^ (-n) • K` shrinks to `0`.
  obtain ⟨z, hz, K, hK, hU⟩ := h
  set R := A.resolvent z
  have hR : DenseRange R := hd.mono fun x hx ↦ ⟨_, resolvent_smul_sub_apply hz ⟨x, hx⟩⟩
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc0 (n : ℕ) : c ^ n ≠ 0 := pow_ne_zero n (norm_pos_iff.1 (zero_lt_one.trans hc))
  have hlim : Tendsto (fun n : ℕ ↦ (c ^ n)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (x := c⁻¹) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc)
  -- The range of `R` lies in the union of the compact sets `c ^ m • K`.
  have hS : IsLindelof (⋃ m : ℕ, c ^ m • K) :=
    isLindelof_iUnion fun m ↦ (hK.smul (c ^ m)).isLindelof
  have hRS (x : X) : R x ∈ ⋃ m : ℕ, c ^ m • K := by
    have hx : Tendsto (fun n : ℕ ↦ (c ^ n)⁻¹ • x) atTop (𝓝 0) := by
      simpa using hlim.smul_const x
    obtain ⟨m, hm⟩ := (hx.eventually hU).exists
    exact Set.mem_iUnion.2 ⟨m, (Set.mem_smul_set_iff_inv_smul_mem₀ (hc0 m) _ _).2 <| by
      simpa using hm⟩
  -- For each `n`, countably many translates of `c ^ (-n) • R ⁻¹' K` cover the space.
  have hcover (n : ℕ) : ∃ t : Set X, t.Countable ∧ ∀ x, ∃ y ∈ t, R (c ^ n • (x - y)) ∈ K := by
    obtain ⟨W, hW, hWU⟩ := exists_nhds_zero_half hU
    obtain ⟨t, htc, -, ht⟩ := hS.elim_nhds_subcover (fun y ↦ {x | c ^ n • (x - y) ∈ W}) fun y _ ↦
      (by fun_prop : Continuous fun x ↦ c ^ n • (x - y)).continuousAt.preimage_mem_nhds
        (by simpa using hW)
    refine ⟨t, htc, fun x ↦ ?_⟩
    obtain ⟨_, hxu, u, rfl⟩ := mem_closure_iff_nhds.1 (hR x) {v | c ^ n • (x - v) ∈ W} <|
      (by fun_prop : Continuous fun v ↦ c ^ n • (x - v)).continuousAt.preimage_mem_nhds
        (by simpa using hW)
    obtain ⟨y, hy, huy⟩ := Set.mem_iUnion₂.1 (ht (hRS u))
    refine ⟨y, hy, ?_⟩
    simpa [← smul_add] using hWU _ hxu _ huy
  choose t htc ht using hcover
  refine ⟨R '' ⋃ n, t n, (Set.countable_iUnion htc).image R, .of_closure (hR.mono ?_)⟩
  rintro _ ⟨x, rfl⟩
  refine mem_closure_iff_nhds.2 fun V hV ↦ ?_
  have hV' : ∀ᶠ a : 𝕜 in 𝓝 0, ∀ k ∈ K, R x - a • k ∈ V :=
    hK.eventually_forall_of_forall_eventually fun k _ ↦
      (by fun_prop : Continuous fun p : 𝕜 × X ↦ R x - p.1 • p.2).continuousAt.preimage_mem_nhds
        (by simpa using hV)
  obtain ⟨n, hn⟩ := (hlim.eventually hV').exists
  obtain ⟨y, hy, hyK⟩ := ht n x
  refine ⟨R y, ?_, y, Set.mem_iUnion.2 ⟨n, hy⟩, rfl⟩
  simpa [inv_smul_smul₀ (hc0 n)] using hn _ hyK

end Separable

section Neg

variable {𝕜 X : Type*} [Ring 𝕜] [AddCommGroup X] [TopologicalSpace X] [Module 𝕜 X]
  [IsTopologicalAddGroup X] {A : X →ₗ.[𝕜] X}

/-- When `X` is a topological additive group, `-A` has compact resolvent exactly when `A` does: the
inverses `(A - lambda)⁻¹` and
`(lambda - A)⁻¹` differ by a sign. -/
@[simp]
theorem hasCompactResolvent_neg_iff : (-A).HasCompactResolvent ↔ A.HasCompactResolvent := by
  suffices ∀ B : X →ₗ.[𝕜] X, B.HasCompactResolvent → (-B).HasCompactResolvent from
    ⟨fun h => by simpa only [neg_neg] using this _ h, this A⟩
  rintro B ⟨lambda, hl, hc⟩
  refine ⟨-lambda, mem_continuousResolventSet_neg_iff.mpr hl, ?_⟩
  rw [resolvent_neg, FunLike.coe_neg]
  exact hc.neg

end Neg

section Conj

variable {𝕜 E F : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {A : E →ₗ.[𝕜] E}

private theorem hasCompactResolvent_conj (e : E ≃L[𝕜] F) (h : A.HasCompactResolvent) :
    (A.conj (e : E ≃ₗ[𝕜] F)).HasCompactResolvent := by
  obtain ⟨z, hz, hc⟩ := hasCompactResolvent_def.1 h
  refine hasCompactResolvent_def.2 ⟨z, (continuousResolventSet_conj e A).symm ▸ hz, ?_⟩
  rw [resolvent_conj e, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
  exact (hc.comp_clm _).clm_comp _

/-- Conjugation by a continuous linear equivalence preserves compact resolvent. -/
@[simp]
theorem hasCompactResolvent_conj_iff (e : E ≃L[𝕜] F) :
    (A.conj (e : E ≃ₗ[𝕜] F)).HasCompactResolvent ↔ A.HasCompactResolvent :=
  ⟨fun h ↦ by
    have h' := hasCompactResolvent_conj e.symm h
    rwa [ContinuousLinearEquiv.toLinearEquiv_symm, conj_conj_symm] at h',
    hasCompactResolvent_conj e⟩

end Conj

section FiniteDimensional

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup X]
  [TopologicalSpace X] [Module 𝕜 X] [T2Space X] [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X]
  {A : X →ₗ.[𝕜] X}

/-- **An operator with compact resolvent has a finite-dimensional kernel**, on a Hausdorff
topological vector space over a complete nontrivially normed field. At a point `lambda` of the
resolvent set, `R(lambda)` acts on the kernel as multiplication by `lambda⁻¹`, and the eigenspaces
of a compact operator at nonzero scalars are finite-dimensional. If `0` is a resolvent point, the
kernel is trivial. -/
theorem HasCompactResolvent.finiteDimensional_ker (h : A.HasCompactResolvent) :
    FiniteDimensional 𝕜 A.ker := by
  obtain ⟨lambda, hl, hc⟩ := h
  rcases eq_or_ne lambda 0 with rfl | hne
  · have hker : A.ker = ⊥ := ker_eq_bot'.2 fun x hx ↦
      eq_zero_of_apply_eq_smul hl x (by rw [hx, zero_smul])
    rw [hker]
    infer_instance
  · have := hc.finiteDimensional_eigenspace (inv_ne_zero hne)
    refine Submodule.finiteDimensional_of_le
      (S₂ := Module.End.eigenspace (A.resolvent lambda : X →ₗ[𝕜] X) lambda⁻¹) fun x hx ↦ ?_
    obtain ⟨y, rfl, hy⟩ := mem_ker_iff.1 hx
    have hR := resolvent_apply_of_apply_eq_smul hl y (c := 0) (by rw [hy, zero_smul])
    rw [sub_zero] at hR
    exact Module.End.mem_eigenspace_iff.2 hR

/-- On a Hausdorff topological vector space over a complete nontrivially normed field, a continuous
linear operator defined on the entire space has compact resolvent only if the space is
finite-dimensional. -/
theorem finiteDimensional_of_hasCompactResolvent_toPMap_top {T : X →L[𝕜] X}
    (h : ((T : X →ₗ[𝕜] X).toPMap ⊤).HasCompactResolvent) :
    FiniteDimensional 𝕜 X := by
  obtain ⟨z, hz, hcomp⟩ := hasCompactResolvent_def.1 h
  have hres := isResolventAt_resolvent hz
  have hid : ((z • ContinuousLinearMap.id 𝕜 X - T) ∘L
      ((T : X →ₗ[𝕜] X).toPMap ⊤).resolvent z : X → X) = id := funext fun y ↦ by
    simpa using hres.smul_sub_apply y
  exact FiniteDimensional.of_isCompactOperator_id
    (hid ▸ hcomp.clm_comp (z • ContinuousLinearMap.id 𝕜 X - T))

end FiniteDimensional

section Spectrum

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] {A : E →ₗ.[𝕜] E}

/-- **The spectrum of an operator with compact resolvent is countable**, on a Banach space over a
nontrivially normed field. -/
theorem HasCompactResolvent.countable_spectrum (h : A.HasCompactResolvent) :
    A.spectrum.Countable := by
  obtain ⟨z, hz, hc⟩ := hasCompactResolvent_def.1 h
  refine (hc.countable_spectrum.image fun μ ↦ z - μ⁻¹).mono fun w hw ↦ ?_
  rw [mem_spectrum_iff] at hw
  have hwz : z - w ≠ 0 := fun h0 ↦ hw (sub_eq_zero.1 h0 ▸ hz)
  refine ⟨(z - w)⁻¹, ?_, by simp only [inv_inv, sub_sub_cancel]⟩
  by_contra hμ
  refine hw ?_
  rw [← sub_sub_cancel z w, ← inv_inv (z - w)]
  exact (TauCeti.LinearPMap.notMem_spectrum_resolvent_iff hz (inv_ne_zero hwz)).1 hμ

end Spectrum

section RealShift

variable {𝕜 K : Type*} [RCLike 𝕜] [NormedAddCommGroup K] [NormedSpace 𝕜 K] {A : K →ₗ.[𝕜] K} {z : 𝕜}

/-- An operator with compact resolvent on a Banach space over `ℝ` or `ℂ` has a resolvent point in
every nonempty open real interval. -/
theorem HasCompactResolvent.exists_mem_Ioo_ofReal_mem_continuousResolventSet [CompleteSpace K]
    (h : A.HasCompactResolvent) {a b : ℝ} (hab : a < b) :
    ∃ s ∈ Set.Ioo a b, (s : 𝕜) ∈ A.continuousResolventSet := by
  -- Otherwise the interval lies in the spectrum, which is countable.
  by_contra! hs
  have hc := (h.countable_spectrum.preimage RCLike.ofReal_injective).mono
    (s₁ := Set.Ioo a b) fun s hsab ↦ (mem_spectrum_iff A _).2 (hs s hsab)
  exact (Cardinal.Real.Ioo_countable_iff.1 hc).not_gt hab

/-- **A real resolvent estimate.** Let `A` be an operator on a normed space over `𝕜 = ℝ` or `ℂ`
whose resolvent `R` at `z` is compact. For some real `c`, the shift `c - A` is bounded below in the
strong sense that `‖v‖ ≤ B ‖R (c v - A v)‖` on the domain of `A`. No completeness is assumed. -/
theorem exists_real_norm_le_mul_norm_resolvent (hz : z ∈ A.continuousResolventSet)
    (hR : IsCompactOperator (A.resolvent z)) :
    ∃ c B : ℝ, 0 ≤ B ∧
      ∀ v : A.domain, ‖(v : K)‖ ≤ B * ‖A.resolvent z ((c : 𝕜) • (v : K) - A v)‖ := by
  set R := A.resolvent z
  -- Choose `c ≠ z` such that `(z - c)⁻¹` is not one of the countably many eigenvalues of `R`.
  obtain ⟨c, hzc, hc⟩ : ∃ c : ℝ, z - (c : 𝕜) ≠ 0 ∧
      ¬ Module.End.HasEigenvalue (R : Module.End 𝕜 K) (z - (c : 𝕜))⁻¹ := by
    by_contra! h
    have hinj : Function.Injective fun c : ℝ ↦ (z - (c : 𝕜))⁻¹ :=
      inv_injective.comp (sub_right_injective.comp RCLike.ofReal_injective)
    refine Cardinal.not_countable_real
      (((hR.countable_eigenvalues.insert 0).preimage hinj).mono fun c _ ↦ ?_)
    exact (eq_or_ne (z - (c : 𝕜)) 0).imp inv_eq_zero.2 (h c)
  -- Then `R - (z - c)⁻¹` is bounded below, as `R` is compact.
  obtain ⟨C, hC⟩ := hR.antilipschitz_of_not_hasEigenvalue (inv_ne_zero hzc) hc
  refine ⟨c, C * ‖(z - (c : 𝕜))⁻¹‖, by positivity, fun v ↦ ?_⟩
  -- On the domain of `A`, it is `-(z - c)⁻¹ • R (c - A)`.
  have hv : (R - (z - (c : 𝕜))⁻¹ • 1) (v : K) =
      -((z - (c : 𝕜))⁻¹ • R ((c : 𝕜) • (v : K) - A v)) := by
    rw [resolvent_apply_eq_sub_of_smul_sub_apply_eq hz v (z := (z - (c : 𝕜)) • (v : K)) (by module),
      _root_.map_smul, smul_sub, inv_smul_smul₀ hzc, neg_sub]
    simp [R]
  have h := ZeroHomClass.bound_of_antilipschitz _ hC (v : K)
  rwa [hv, norm_neg, norm_smul, ← mul_assoc] at h

end RealShift

end LinearPMap
