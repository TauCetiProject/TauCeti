/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.TwoSided
public import TauCeti.RepresentationTheory.Smooth.ExternalLinHom.IntegratedAction
import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.RepresentationTheory.HeckeAlgebra.Convolution
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Lifting
import TauCeti.RepresentationTheory.Smooth.Dual.Invariants

/-!
# Schur orthogonality and the formal degree of a compact representation

Let `ρ` be a smooth representation of a topological group `G` on `V` whose matrix coefficients
have compact support (`Representation.HasCompactMatrixCoefficients`), and let `μ` be a Haar measure
on `G` with values in the coefficients. For a smooth linear form `l` and a vector `v`, the function
`c_{l,v}(g) = l(ρ(g⁻¹) v)` is a test function (`Representation.compactMatrixCoefficient`).

A *formal degree* of `ρ` for `μ` is a scalar `d` for which **Schur orthogonality** holds:
`d • ∫ l(ρ(g⁻¹) v) ρ(g) w dμ(g) = l(w) • v` for all `l`, `v` and `w`
(`Representation.HasFormalDegree`). It exists and is nonzero when `ρ` is irreducible with scalar
endomorphisms only, `μ ≠ 0` is invariant under left and right translation, and the coefficients are
a star-ordered field such as `ℂ`. Over a field it is unique if `ρ` has a nonzero smooth linear form.

Suppose that `ρ` has a formal degree `d`, over a field `k`. Then the matrix coefficients of `ρ` span
a complement in `C_c^∞(G)` of the test functions that act by zero on `V`. If moreover `μ` is
bi-invariant and `G` has a compact open subgroup of pro-order invertible in `k`, then `T ↦ d • c_T`,
with `c_T` the test function attached to a smooth endomorphism `T ∈ End(V)^∞ ≅ V^∨ ⊗ V`, is an
equivariant section of the map `f ↦ ρ(f)` from `C_c^∞(G)` to `End(V)^∞`
(`Representation.formalDegreeSection`). Over a commutative ring the splitting holds if `V` is
projective, `ρ` is admissible and there is such a subgroup, and the section property holds if
moreover `μ` is bi-invariant.

Existence and nonvanishing of the formal degree, its value for compact `G`, the section property and
the splitting of `C_c^∞(G)` are proved for Hausdorff `G`. Uniqueness, and the irreducibility and
admissibility of a representation with a formal degree, do not need `G` to be Hausdorff; their other
hypotheses are listed below.

The formal degree here is defined algebraically and takes values in the coefficients.
`ContRepresentation.formalDegree` is the formal degree, a real number, of a unitary representation
on an inner product space.

## Main definitions

* `Representation.HasFormalDegree ρ μ d`: Schur orthogonality with the scalar `d`.
* `Representation.formalDegree ρ μ`: the formal degree, with value `0` if there is none.
* `Representation.formalDegreeSection ρ μ hG`: the map `End(V)^∞ → C_c^∞(G)`, for `V` projective,
  `ρ` admissible and `G` with a compact open subgroup of invertible pro-order.

## Main results

* `Representation.hasFormalDegree_formalDegree`, `Representation.formalDegree_ne_zero`: existence
  and nonvanishing of the formal degree over a star-ordered field, for `ρ` irreducible with scalar
  endomorphisms only and `μ ≠ 0` invariant under left and right translation.
* `Representation.HasFormalDegree.unique`: uniqueness, over a domain and for a representation with a
  nonzero smooth linear form.
* `Representation.HasFormalDegree.smul_measure`, `Representation.HasFormalDegree.of_equiv`:
  the dependence on `μ` and on `ρ`; `Representation.formalDegree_smul_measure` and
  `Representation.formalDegree_eq_of_equiv` are the same laws for `Representation.formalDegree`.
* `Representation.HasFormalDegree.isIrreducible`: over a field, a representation with a formal
  degree and a nonzero smooth linear form is irreducible.
* `Representation.HasFormalDegree.isAdmissible`: over a field, a representation with a formal degree
  is admissible if `G` has a compact open subgroup of invertible pro-order.
* `Representation.HasFormalDegree.mul_apply_top_eq_finrank`: if `G` is compact and `V ≠ 0` is free
  of finite rank, then `d * μ(G)` is the rank of `V`.
* `Representation.HasFormalDegree.integratedActionTwoSided_comp_formalDegreeSection`: the section
  property, if `ρ` has a formal degree and `μ` is invariant under left and right translation.
* `Representation.HasFormalDegree.compactMatrixCoefficient_injective`: if `ρ` has a formal degree
  and `V` is projective, the span of the matrix coefficients is a copy of `V^∨ ⊗ V`.
* `Representation.HasFormalDegree.isCompl`: the splitting of `C_c^∞(G)` for a representation with a
  formal degree over a field, and `Representation.HasFormalDegree.isCompl_of_isAdmissible` over a
  commutative ring, for `V` projective, `ρ` admissible and `G` with a compact open subgroup of
  invertible pro-order.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §5.2, Lemma 10, p. 23, Proposition 13, p. 24, and Theorem 8, p. 25.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §10a.
-/

public section

open LocallyConstant Module TauCeti TauCeti.HaarMeasureWithValues
open scoped TensorProduct

namespace Representation

section Coefficient

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module A V] (ρ : Representation A G V) [ρ.HasCompactMatrixCoefficients]

variable {ρ} in
/-- `∫ l(ρ(x⁻¹) v) ρ(x) w dμ(x)` is equivariant in `v`. -/
theorem integratedAction_compactMatrixCoefficient_apply_right (μ : HaarMeasureWithValues A G)
    [T2Space G] (l : ρ.dual.smoothVectors.toSubmodule) (v w : V) (g : G) :
    integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ ρ g v)) w =
      ρ g (integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v)) w) := by
  rw [← integratedAction_compactlySupportedRep]
  congr 2
  ext x
  simp [← mul_apply_eq_comp, ← map_mul]

/-- **Schur orthogonality** for a representation `ρ` with compactly supported matrix coefficients:
`ρ` has formal degree `d` for the Haar measure `μ` if
`d • ∫ l(ρ(g⁻¹) v) ρ(g) w dμ(g) = l(w) • v` for every smooth linear form `l` and all vectors `v`
and `w`. -/
def HasFormalDegree (μ : HaarMeasureWithValues A G) (d : A) : Prop :=
  ∀ (l : ρ.dual.smoothVectors.toSubmodule) (v w : V),
    d • integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v)) w = (l : Dual A V) w • v

variable {ρ} {μ : HaarMeasureWithValues A G}

/-- The defining identity of `Representation.HasFormalDegree`. -/
theorem hasFormalDegree_iff {d : A} :
    ρ.HasFormalDegree μ d ↔ ∀ (l : ρ.dual.smoothVectors.toSubmodule) (v w : V),
      d • integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v)) w = (l : Dual A V) w • v :=
  Iff.rfl

open Classical in
variable (ρ μ) in
/-- The **formal degree** of a representation with compactly supported matrix coefficients for the
Haar measure `μ`: a scalar `d` with `ρ.HasFormalDegree μ d`, or `0` if there is none. -/
noncomputable def formalDegree : A :=
  if h : ∃ d, ρ.HasFormalDegree μ d then h.choose else 0

open Classical in
variable (ρ μ) in
/-- The definition of `Representation.formalDegree`. -/
theorem formalDegree_def :
    ρ.formalDegree μ = if h : ∃ d, ρ.HasFormalDegree μ d then h.choose else 0 :=
  (rfl)

/-- If Schur orthogonality holds for no scalar, the formal degree is `0` by convention. -/
theorem formalDegree_eq_zero (h : ¬ ∃ d, ρ.HasFormalDegree μ d) : ρ.formalDegree μ = 0 := by
  rw [formalDegree_def, dite_eq_right h]

/-- If `ρ` has a formal degree, then `ρ.formalDegree μ` is one. -/
theorem HasFormalDegree.hasFormalDegree_formalDegree {d : A} (h : ρ.HasFormalDegree μ d) :
    ρ.HasFormalDegree μ (ρ.formalDegree μ) := by
  rw [formalDegree_def, dite_eq_left ⟨d, h⟩]
  exact Exists.choose_spec ⟨d, h⟩

/-- Schur orthogonality as an identity of operators: `d • ρ(c_t)` is the smooth endomorphism
attached to `t ∈ V^∨ ⊗ V`. -/
theorem HasFormalDegree.smul_integratedAction_compactMatrixCoefficient {d : A}
    (h : ρ.HasFormalDegree μ d) (t : ρ.dual.smoothVectors.toSubmodule ⊗[A] V) :
    d • integratedAction μ ρ (ρ.compactMatrixCoefficient t) = smoothDualTensorHom ρ ρ t := by
  induction t using TensorProduct.inductionOn with
  | tmul l v => exact LinearMap.ext fun w ↦ by simpa using h l v w
  | add s t hs ht => simp only [map_add, smul_add, hs, ht, Submodule.coe_add]

/-- If `ρ` has a formal degree and `V` is projective, a tensor in `V^∨ ⊗ V` is determined by its
matrix coefficient. -/
theorem HasFormalDegree.compactMatrixCoefficient_injective [Module.Projective A V] {d : A}
    (h : ρ.HasFormalDegree μ d) : Function.Injective ρ.compactMatrixCoefficient := fun s t hst ↦
  smoothDualTensorHom_injective ρ ρ <| Subtype.ext <| by
    rw [← h.smul_integratedAction_compactMatrixCoefficient, hst,
      h.smul_integratedAction_compactMatrixCoefficient]

/-- Equivalent representations have the same formal degree. -/
theorem HasFormalDegree.of_equiv {W : Type*} [AddCommMonoid W] [Module A W]
    {σ : Representation A G W} [σ.HasCompactMatrixCoefficients] {d : A}
    (h : ρ.HasFormalDegree μ d) (e : ρ.Equiv σ) : σ.HasFormalDegree μ d := fun l v w ↦ by
  let l' : ρ.dual.smoothVectors.toSubmodule := e.toIntertwiningMap.smoothDualMap l
  have hc : σ.compactMatrixCoefficient (l ⊗ₜ v) =
      ρ.compactMatrixCoefficient (l' ⊗ₜ e.symm v) := by
    ext g
    have he := e.toIntertwiningMap.isIntertwining _ _ g⁻¹ (e.symm v)
    simpa [l'] using congrArg (l : Dual A W) he.symm
  have hw : e (integratedAction μ ρ (ρ.compactMatrixCoefficient (l' ⊗ₜ e.symm v)) (e.symm w)) =
      integratedAction μ σ (ρ.compactMatrixCoefficient (l' ⊗ₜ e.symm v)) w := by
    simpa using map_integratedAction μ ρ e.toIntertwiningMap
      (ρ.compactMatrixCoefficient (l' ⊗ₜ e.symm v)) (e.symm w)
  rw [hc, ← hw, ← map_smul, h]
  simp [l']

/-- The formal degree depends on `ρ` only up to equivalence. -/
theorem formalDegree_eq_of_equiv {W : Type*} [AddCommMonoid W] [Module A W]
    {σ : Representation A G W} [σ.HasCompactMatrixCoefficients] (e : ρ.Equiv σ) :
    ρ.formalDegree μ = σ.formalDegree μ := by
  have h : ρ.HasFormalDegree μ = σ.HasFormalDegree μ :=
    funext fun _ ↦ propext ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩
  rw [formalDegree_def, formalDegree_def, h]

/-- Scaling the Haar measure by a unit `c` divides the formal degree by `c`. -/
theorem HasFormalDegree.smul_measure {d : A} (h : ρ.HasFormalDegree μ d) (c : Aˣ) :
    ρ.HasFormalDegree ((c : A) • μ) ((c⁻¹ : Aˣ) * d) := fun l v w ↦ by
  rw [integratedAction_smul_measure, smul_smul, mul_right_comm, Units.inv_mul, one_mul, h]

section Uniqueness

variable [Nontrivial ρ.dual.smoothVectors.toSubmodule] {d d' : A}

/-- Over a reduced semiring, a formal degree of a representation with a nonzero smooth linear form
is nonzero. -/
theorem HasFormalDegree.ne_zero [IsReduced A] (h : ρ.HasFormalDegree μ d) : d ≠ 0 := by
  rintro rfl
  obtain ⟨l, hl⟩ := exists_ne (0 : ρ.dual.smoothVectors.toSubmodule)
  refine hl (Subtype.ext (LinearMap.ext fun w ↦ IsReduced.eq_zero _ ⟨2, ?_⟩))
  have hw := congrArg (l : Dual A V) (h l w w)
  rwa [zero_smul, map_zero, map_smul, smul_eq_mul, ← sq, eq_comm] at hw

/-- Over a reduced semiring, a representation with a nonzero smooth linear form has no formal degree
for the zero Haar measure. -/
theorem HasFormalDegree.measure_ne_zero [IsReduced A] (h : ρ.HasFormalDegree μ d) : μ ≠ 0 := by
  rintro rfl
  have h0 : ρ.HasFormalDegree 0 0 := fun l v w ↦ by simp [← h l v w]
  exact h0.ne_zero rfl

/-- Over a semiring with cancellation, for instance a domain, a representation with a nonzero smooth
linear form has at most one formal degree. -/
theorem HasFormalDegree.unique [IsCancelMulZero A] (h : ρ.HasFormalDegree μ d)
    (h' : ρ.HasFormalDegree μ d') : d = d' := by
  obtain ⟨l, hl⟩ := exists_ne (0 : ρ.dual.smoothVectors.toSubmodule)
  obtain ⟨w, hw⟩ : ∃ w, (l : Dual A V) w ≠ 0 := by
    by_contra! h0
    exact hl (Subtype.ext (LinearMap.ext h0))
  have key {d : A} (h : ρ.HasFormalDegree μ d) :
      d * (l : Dual A V) (integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ w)) w) =
        (l : Dual A V) w * (l : Dual A V) w := by
    rw [← smul_eq_mul, ← map_smul, h l w w, map_smul, smul_eq_mul]
  refine mul_right_cancel₀ (fun h0 ↦ mul_ne_zero hw hw ?_) ((key h).trans (key h').symm)
  rw [← key h, h0, mul_zero]

/-- If `d` is a formal degree of a representation with a nonzero smooth linear form, over a semiring
with cancellation, then `ρ.formalDegree μ = d`. -/
theorem HasFormalDegree.formalDegree_eq [IsCancelMulZero A] (h : ρ.HasFormalDegree μ d) :
    ρ.formalDegree μ = d :=
  h.hasFormalDegree_formalDegree.unique h

/-- Scaling the Haar measure by a unit `c` divides `ρ.formalDegree` by `c`, for a representation
with a nonzero smooth linear form over a semiring with cancellation. -/
theorem formalDegree_smul_measure [IsCancelMulZero A] (c : Aˣ) :
    ρ.formalDegree ((c : A) • μ) = (c⁻¹ : Aˣ) * ρ.formalDegree μ := by
  by_cases h : ∃ d, ρ.HasFormalDegree μ d
  · obtain ⟨d, h⟩ := h
    rw [(h.smul_measure c).formalDegree_eq, h.formalDegree_eq]
  · rw [formalDegree_eq_zero h, mul_zero]
    exact formalDegree_eq_zero fun ⟨d, hd⟩ ↦
      h ⟨_, by simpa [smul_smul] using hd.smul_measure c⁻¹⟩

end Uniqueness

end Coefficient

section Compact

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [AddCommMonoid V] [Module A V] {ρ : Representation A G V}
  [ρ.HasCompactMatrixCoefficients] {μ : HaarMeasureWithValues A G} {d : A}

/-- **Compact groups.** If `G` is compact and `V ≠ 0` is free of finite rank, for instance a nonzero
finite-dimensional vector space, a formal degree times the volume of `G` is the rank of `V`. -/
theorem HasFormalDegree.mul_apply_top_eq_finrank [Module.Free A V] [Module.Finite A V]
    [Nontrivial V] (h : ρ.HasFormalDegree μ d) : d * μ ⊤ = finrank A V := by
  have := Module.nontrivial A V
  let b := Free.chooseBasis A V
  obtain ⟨i₀⟩ := b.index_nonempty
  let l (i) : ρ.dual.smoothVectors.toSubmodule :=
    ⟨b.coord i, by rw [smoothVectors_dual_eq_top]; trivial⟩
  -- `∑ᵢ bᵢ^*(ρ(g⁻¹) v) ρ(g) bᵢ = v` for every `g`; take `v` to be a basis vector.
  have hsum : ∑ i, integratedAction μ ρ (ρ.compactMatrixCoefficient (l i ⊗ₜ b i₀)) (b i) =
      μ ⊤ • b i₀ := by
    rw [← μ.integral_compactOpenIndicator]
    simp_rw [integratedAction_apply]
    rw [← map_sum]
    congr 1
    ext g
    have hg : ∑ i, b.repr (ρ g⁻¹ (b i₀)) i • ρ g (b i) = b i₀ := by
      simp_rw [← map_smul, ← map_sum, b.sum_repr]
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    simp [l, hg]
  have key : (d * μ ⊤) • b i₀ = (finrank A V : A) • b i₀ := by
    rw [mul_smul, ← hsum, Finset.smul_sum, Finset.sum_congr rfl fun i _ ↦ h (l i) (b i₀) (b i)]
    simp [l, Nat.cast_smul_eq_nsmul, finrank_eq_card_basis b]
  simpa using congrArg (b.coord i₀) key

end Compact

section Splitting

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module A V] [Module.Projective A V] {ρ : Representation A G V}
  [ρ.HasCompactMatrixCoefficients] [ρ.IsAdmissible] {μ : HaarMeasureWithValues A G} {d : A}
  (hG : ∃ U₀ : OpenSubgroup G, IsCompact (U₀ : Set G) ∧ HasUnitProOrder A U₀)

variable (ρ μ) in
/-- The equivariant map `End(V)^∞ → C_c^∞(G)` sending the rank-one operator `w ↦ l(w) • v` to the
test function `g ↦ d l(ρ(g⁻¹) v)`, where `d` is the formal degree of `ρ` for `μ`. -/
noncomputable def formalDegreeSection :
    IntertwiningMap (externalLinHom ρ ρ).smoothVectors.toRepresentation
      (compactlySupportedTwoSidedRep A G A) :=
  ρ.formalDegree μ • ρ.compactMatrixCoefficient.comp
    (smoothDualTensorHomEquiv ρ ρ hG).symm.toIntertwiningMap

/-- The value of the section at `T` is the formal degree times the matrix coefficient of the tensor
in `V^∨ ⊗ V` that corresponds to `T`. -/
theorem formalDegreeSection_apply (T : (externalLinHom ρ ρ).smoothVectors.toSubmodule) :
    ρ.formalDegreeSection μ hG T = ρ.formalDegree μ •
      ρ.compactMatrixCoefficient ((smoothDualTensorHomEquiv ρ ρ hG).symm T) := by
  simp [formalDegreeSection]

@[simp]
theorem formalDegreeSection_smoothDualTensorHom (t : ρ.dual.smoothVectors.toSubmodule ⊗[A] V) :
    ρ.formalDegreeSection μ hG (smoothDualTensorHom ρ ρ t) =
      ρ.formalDegree μ • ρ.compactMatrixCoefficient t := by
  rw [formalDegreeSection_apply, smoothDualTensorHomEquiv_symm_smoothDualTensorHom]

variable [T2Space G]

/-- **The splitting given by the formal degree**: for an admissible representation with a formal
degree, on a projective module over `A`, a Haar measure invariant under left and right translation,
and `G` with a compact open subgroup whose pro-order is invertible in `A`,
`ρ.formalDegreeSection μ hG` is a section of `C_c^∞(G) → End(V)^∞`, `f ↦ ρ(f)`. Over a field,
admissibility follows from `Representation.HasFormalDegree.isAdmissible`. -/
theorem HasFormalDegree.integratedActionTwoSided_comp_formalDegreeSection
    (h : ρ.HasFormalDegree μ d) (hμr : ∀ g, rightTranslation A A G g μ = μ) :
    (integratedActionTwoSided μ ρ hμr).comp (ρ.formalDegreeSection μ hG) =
      IntertwiningMap.id _ := by
  refine IntertwiningMap.ext <| LinearMap.ext fun T ↦ Subtype.ext ?_
  obtain ⟨t, rfl⟩ := (smoothDualTensorHomEquiv ρ ρ hG).surjective T
  have ht := h.hasFormalDegree_formalDegree.smul_integratedAction_compactMatrixCoefficient t
  simpa using ht

include hG in
/-- For an admissible representation with a formal degree, on a projective module over a commutative
ring `A`, `C_c^∞(G)` is the direct sum of the span of the matrix coefficients and the space of test
functions acting by zero, if `G` has a compact open subgroup whose pro-order is invertible in `A`.
The first summand is a copy of `V^∨ ⊗ V` by
`Representation.HasFormalDegree.compactMatrixCoefficient_injective`. Over a field see
`Representation.HasFormalDegree.isCompl`. -/
theorem HasFormalDegree.isCompl_of_isAdmissible (h : ρ.HasFormalDegree μ d) :
    IsCompl (LinearMap.range ρ.compactMatrixCoefficient.toLinearMap)
      (LinearMap.ker (integratedAction μ ρ)) := by
  -- On smooth endomorphisms, `T ↦ ρ(c_T)` is bijective with inverse `d • -`.
  let e := (smoothDualTensorHomEquiv ρ ρ hG).symm.toLinearEquiv
  let P := (integratedAction μ ρ).codRestrict (externalLinHom ρ ρ).smoothVectors.toSubmodule
    (integratedAction_mem_smoothVectors_externalLinHom μ ρ)
  let L := ρ.compactMatrixCoefficient.toLinearMap ∘ₗ e.toLinearMap
  have hP (T) : d • P (L T) = T := Subtype.ext <| by
    simpa [P, L, e] using h.smul_integratedAction_compactMatrixCoefficient (e T)
  have hbij : Function.Bijective (P ∘ₗ L) :=
    Function.bijective_iff_has_inverse.2 ⟨(d • ·), hP, fun T ↦ by
      rw [map_smul, LinearMap.comp_apply, hP]⟩
  simpa only [P, L, LinearMap.ker_codRestrict, LinearEquiv.range_comp] using
    (LinearMap.bijective_comp_iff.1 hbij).2.1

end Splitting

section Field

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [AddCommGroup V] [Module k V] {ρ : Representation k G V} [ρ.HasCompactMatrixCoefficients]
  {μ : HaarMeasureWithValues k G}

/-- The pairing `(l, w) ↦ ξ(∫ l(ρ(g⁻¹) v₀) ρ(g) w dμ(g))` is a multiple of `l(w)`, if the only
endomorphisms of `ρ` are the scalars and `μ` is invariant under left and right translation. -/
private theorem exists_apply_integratedAction_compactMatrixCoefficient_eq_mul
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)))
    (hμ : ∀ g, rightTranslation k k G g μ = μ) (ξ : ρ.dual.smoothVectors.toSubmodule) (v₀ : V) :
    ∃ c : k, ∀ (l : ρ.dual.smoothVectors.toSubmodule) (w : V),
      (ξ : Dual k V) (integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v₀)) w) =
        c * (l : Dual k V) w := by
  -- `w ↦ ∫ ξ(ρ(g) w) ρ(g⁻¹) v₀ dμ(g)` commutes with `G` by right invariance, so it is a scalar `c`.
  let F (w : V) : compactlySupported k G V := compactlySupported.congrLeftₗ k V (Homeomorph.inv G)
    (ρ.orbitIntegrand (ρ.compactMatrixCoefficient (ξ ⊗ₜ w)) v₀)
  have hF (w : V) (g : G) : (F w).val g = (ξ : Dual k V) (ρ g w) • ρ g⁻¹ v₀ := by simp [F]
  let T : IntertwiningMap ρ ρ :=
    { toFun w := μ.integral (F w)
      map_add' w w' := by
        rw [← map_add]
        exact congrArg _ (compactlySupported.ext fun g ↦ by simp [hF, add_smul])
      map_smul' a w := by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg _ (compactlySupported.ext fun g ↦ by simp [hF, mul_smul])
      isIntertwining' h := LinearMap.ext fun w ↦ by
        calc μ.integral (F (ρ h w)) = (rightTranslation k k G h μ).integral (F (ρ h w)) := by
              rw [hμ]
          _ = μ.integral (compactlySupported.map (ρ h) (F w)) := by
              rw [integral_rightTranslation]
              congr 1
              ext x
              simp [hF, compactlySupportedRep_apply_coe, MulOpposite.smul_eq_mul_unop,
                ← mul_apply_eq_comp, ← map_mul]
          _ = ρ h (μ.integral (F w)) := CompactOpensAddContent.integral_comp_comm .. }
  obtain ⟨c, hc⟩ := hEnd T
  have hT (w : V) : μ.integral (F w) = c • w := by
    have hw := DFunLike.congr_fun hc w
    simpa [T, IntertwiningMap.algebraMap_apply, eq_comm] using hw
  refine ⟨c, fun l w ↦ ?_⟩
  -- The left side is `∫ l(ρ(g⁻¹) v₀) ξ(ρ(g) w) dμ(g) = l(T w)`.
  rw [← smul_eq_mul, ← map_smul, ← hT, integratedAction_apply,
    ← CompactOpensAddContent.integral_comp_comm, ← CompactOpensAddContent.integral_comp_comm]
  congr 1
  ext g
  simp [hF, mul_comm]

/-- **Schur orthogonality up to a scalar**: if the only endomorphisms of a compact representation
over a field are the scalars and `μ` is invariant under left and right translation, then
`∫ l(ρ(g⁻¹) v) ρ(g) w dμ(g) = c l(w) • v` for one scalar `c`, which could a priori be zero. -/
theorem exists_integratedAction_compactMatrixCoefficient_eq_smul
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)))
    (hμ : ∀ g, rightTranslation k k G g μ = μ) :
    ∃ c : k, ∀ (l : ρ.dual.smoothVectors.toSubmodule) (v w : V),
      integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v)) w =
        (c * (l : Dual k V) w) • v := by
  rcases subsingleton_or_nontrivial ρ.dual.smoothVectors.toSubmodule with _ | _
  · exact ⟨0, fun l v w ↦ by simp [Subsingleton.elim l 0]⟩
  obtain ⟨ξ, hξ0⟩ := exists_ne (0 : ρ.dual.smoothVectors.toSubmodule)
  obtain ⟨v₀, hξ⟩ : ∃ v₀, (ξ : Dual k V) v₀ = 1 :=
    LinearMap.surjective_of_ne_zero (fun h ↦ hξ0 (Subtype.ext h)) 1
  -- `v ↦ ρ(c_{l,v}) w` commutes with `G`, so it is a scalar, read off by `ξ` at `v₀`.
  have hB (l : ρ.dual.smoothVectors.toSubmodule) (v w : V) :
      integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v)) w =
        (ξ : Dual k V) (integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v₀)) w) • v := by
    let ψ : IntertwiningMap ρ ρ :=
      { toLinearMap := (integratedAction μ ρ).flip w ∘ₗ ρ.compactMatrixCoefficient.toLinearMap ∘ₗ
          TensorProduct.mk k _ V l
        isIntertwining' g := LinearMap.ext fun v ↦ by
          simpa using integratedAction_compactMatrixCoefficient_apply_right μ l v w g }
    obtain ⟨b, hb⟩ := hEnd ψ
    have hψ (v : V) : integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v)) w = b • v := by
      have hv := DFunLike.congr_fun hb v
      simpa [ψ, IntertwiningMap.algebraMap_apply, eq_comm] using hv
    simp [hψ, hξ]
  obtain ⟨c, hc⟩ := exists_apply_integratedAction_compactMatrixCoefficient_eq_mul hEnd hμ ξ v₀
  exact ⟨c, fun l v w ↦ by rw [hB, hc]⟩

end Field

section Degree

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] {ρ : Representation k G V} [ρ.HasCompactMatrixCoefficients]
  {μ : HaarMeasureWithValues k G} {d : k} {U₀ : OpenSubgroup G}

/-- **A representation with a formal degree and a nonzero smooth linear form is irreducible**, over
a field. No compact open subgroup of `G` has to be assumed. -/
theorem HasFormalDegree.isIrreducible [Nontrivial ρ.dual.smoothVectors.toSubmodule]
    (h : ρ.HasFormalDegree μ d) : ρ.IsIrreducible := by
  have : Nontrivial V := not_subsingleton_iff_nontrivial.1 fun _ ↦
    not_subsingleton ρ.dual.smoothVectors.toSubmodule inferInstance
  obtain ⟨U₀, hU₀, hA⟩ := exists_hasUnitProOrder_of_ne_zero h.measure_ne_zero
  refine ⟨fun N ↦ or_iff_not_imp_left.2 fun hN ↦ eq_top_iff.2 fun v _ ↦ ?_⟩
  obtain ⟨w, hwN, hw⟩ : ∃ w ∈ N, w ≠ 0 := by
    by_contra! h0
    exact hN (eq_bot_iff.2 fun w hw ↦ by simpa using h0 w hw)
  -- For a smooth `l` with `l(w) ≠ 0`, Schur orthogonality writes every vector `v` as the action of
  -- a test function on `w`.
  obtain ⟨l, hls, hl⟩ := ρ.exists_mem_smoothVectors_dual_apply_ne_zero hU₀ hA hw
  have hv := N.toSubmodule.smul_mem d <| integratedAction_mem μ ρ
    (fun g _ hx ↦ N.apply_mem_toSubmodule g hx) (ρ.compactMatrixCoefficient (⟨l, hls⟩ ⊗ₜ v)) hwN
  rw [h ⟨l, hls⟩ v w] at hv
  exact (N.toSubmodule.smul_mem_iff hl).1 hv

/-- A representation with a formal degree is admissible, over a field if `G` has a compact open
subgroup of invertible pro-order. -/
theorem HasFormalDegree.isAdmissible (hU₀ : IsCompact (U₀ : Set G)) (hA : HasUnitProOrder k U₀)
    (h : ρ.HasFormalDegree μ d) : ρ.IsAdmissible := by
  rcases subsingleton_or_nontrivial V with _ | _
  · infer_instance
  have := ρ.nontrivial_smoothDual hU₀ hA
  have := h.isIrreducible
  exact HasCompactMatrixCoefficients.isAdmissible hU₀ hA

/-- **The matrix coefficients of a compact representation split off the test functions.** If `ρ` has
a formal degree over a field, then `C_c^∞(G)` is the direct sum of the span of the functions
`g ↦ l(ρ(g⁻¹) v)`, with `l` smooth, and the space of test functions acting by zero on `V`. The first
summand is a copy of `V^∨ ⊗ V` by
`Representation.HasFormalDegree.compactMatrixCoefficient_injective`. -/
theorem HasFormalDegree.isCompl [T2Space G] (h : ρ.HasFormalDegree μ d) :
    IsCompl (LinearMap.range ρ.compactMatrixCoefficient.toLinearMap)
      (LinearMap.ker (integratedAction μ ρ)) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · -- For `μ = 0` there is no nonzero smooth linear form, and every test function acts by zero.
    have : Subsingleton ρ.dual.smoothVectors.toSubmodule :=
      not_nontrivial_iff_subsingleton.1 fun _ ↦ h.measure_ne_zero rfl
    have hc : ρ.compactMatrixCoefficient.toLinearMap = 0 := TensorProduct.ext' fun l v ↦ by
      simp [Subsingleton.elim l 0]
    rw [hc, LinearMap.range_zero, integratedAction_zero_measure, LinearMap.ker_zero]
    exact isCompl_bot_top
  obtain ⟨U₀, hU₀, hA⟩ := exists_hasUnitProOrder_of_ne_zero hμ
  have := h.isAdmissible hU₀ hA
  exact h.isCompl_of_isAdmissible ⟨U₀, hU₀, hA⟩

end Degree

section StarOrdered

variable {𝕜 G V : Type*} [Field 𝕜] [StarRing 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module 𝕜 V] {ρ : Representation 𝕜 G V} [ρ.HasCompactMatrixCoefficients]
  [ρ.IsIrreducible] {μ : HaarMeasureWithValues 𝕜 G}

/-- For an irreducible compact representation over a star-ordered field and a smooth linear form
`l ≠ 0` fixed by the open subgroup `K`, the subgroup `K` is compact and some vector `w` satisfies
`∫ l(ρ(g⁻¹) v) ρ(g) w dμ(g) = μ(K) • v` for every `v`. -/
private theorem exists_isCompact_and_integratedAction_compactMatrixCoefficient_eq_apply_smul
    (K : OpenSubgroup G)
    {l : ρ.dual.smoothVectors.toSubmodule}
    (hl : (K : Subgroup G) ≤ ρ.dual.stabilizer (l : Dual 𝕜 V)) (hl0 : l ≠ 0) :
    ∃ (hK : IsCompact (K : Set G)) (w : V), ∀ v,
      integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v)) w =
        μ (K.toCompactOpens hK) • v := by
  have hl0' : (l : Dual 𝕜 V) ≠ 0 := fun h ↦ hl0 (Subtype.ext h)
  have hK := HasCompactMatrixCoefficients.isCompact_of_le_stabilizer_dual hl hl0'
  obtain ⟨w, hw, h⟩ := exists_cosetLift_comp_cosetMatrixCoefficient_eq_id K hl hl0'
  refine ⟨hK, w, fun v ↦ ?_⟩
  have hc (g : G) : (ρ.compactMatrixCoefficient (l ⊗ₜ v)).val g =
      (ρ.cosetMatrixCoefficient K l hl v).coeff (g : G ⧸ (K : Subgroup G)) := by
    rw [ρ.coeff_cosetMatrixCoefficient_apply K l hl, compactMatrixCoefficient_tmul_apply]
  rw [integratedAction_eq_smul_heckeOp μ K hK ρ _
    (fun u hu y ↦ by rw [hc, hc, QuotientGroup.mk_mul_of_mem y hu])
    fun u hu ↦ mem_stabilizer.1 (hw hu), heckeOp_def]
  congr 1
  have hv := DFunLike.congr_fun h v
  rw [IntertwiningMap.comp_apply, cosetLift_apply_eq_sum, IntertwiningMap.id_apply] at hv
  simp only [hc, QuotientGroup.out_eq']
  refine Eq.trans (finsum_eq_sum_of_support_subset _ fun q hq ↦ ?_) hv
  exact Finsupp.mem_support_iff.2 fun h0 ↦ hq (by simp [h0])

variable [T2Space G] (hEnd : Function.Surjective (algebraMap 𝕜 (IntertwiningMap ρ ρ)))
  (hμ : μ ≠ 0) (hμr : ∀ g, rightTranslation 𝕜 𝕜 G g μ = μ)

include hEnd hμ hμr

/-- **Existence of the formal degree.** An irreducible representation with compactly supported
matrix coefficients over a star-ordered field, whose only endomorphisms are the scalars, satisfies
Schur orthogonality with the scalar `ρ.formalDegree μ`, for every nonzero Haar measure `μ`
invariant under left and right translation. -/
theorem hasFormalDegree_formalDegree : ρ.HasFormalDegree μ (ρ.formalDegree μ) := by
  have := IsIrreducible.nontrivial (ρ := ρ) ‹_›
  obtain ⟨c, hc⟩ := exists_integratedAction_compactMatrixCoefficient_eq_smul hEnd hμr
  obtain ⟨U₀, hU₀, hA⟩ := exists_hasUnitProOrder_of_ne_zero hμ
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨l, hls, hl⟩ := ρ.exists_mem_smoothVectors_dual_apply_ne_zero hU₀ hA hv
  obtain ⟨U, hU⟩ := mem_smoothVectors_iff_exists_openSubgroup.1 hls
  obtain ⟨hK, w, hw⟩ :=
    exists_isCompact_and_integratedAction_compactMatrixCoefficient_eq_apply_smul (μ := μ) (U₀ ⊓ U)
      (l := ⟨l, hls⟩) (fun _ hx ↦ hU hx.2)
      (fun h ↦ hl (by simpa using LinearMap.congr_fun (congrArg Subtype.val h) v))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact smul_ne_zero
      (apply_toCompactOpens_ne_zero hK (hA.mono_openSubgroup hU₀ inf_le_left) hμ) hv
      ((hw v).symm.trans (by rw [hc, zero_mul, zero_smul]))
  exact HasFormalDegree.hasFormalDegree_formalDegree (d := c⁻¹) fun l v w ↦ by
    rw [hc, smul_smul, inv_mul_cancel_left₀ hc0]

/-- The formal degree is nonzero for an irreducible representation with compactly supported matrix
coefficients over a star-ordered field, whose only endomorphisms are the scalars, and a nonzero Haar
measure invariant under left and right translation. -/
theorem formalDegree_ne_zero : ρ.formalDegree μ ≠ 0 := by
  have := IsIrreducible.nontrivial (ρ := ρ) ‹_›
  obtain ⟨U₀, hU₀, hA⟩ := exists_hasUnitProOrder_of_ne_zero hμ
  have := ρ.nontrivial_smoothDual hU₀ hA
  exact (hasFormalDegree_formalDegree hEnd hμ hμr).ne_zero

end StarOrdered

end Representation
