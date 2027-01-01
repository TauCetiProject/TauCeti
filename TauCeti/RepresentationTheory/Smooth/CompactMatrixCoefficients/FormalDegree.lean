/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
public import TauCeti.RepresentationTheory.Smooth.ExternalLinHom.IntegratedAction
import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients.Projective
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality

/-!
# Schur orthogonality and the formal degree of a compact representation

Let `ρ` be a smooth representation of a locally profinite group `G` on `V` whose matrix coefficients
have compact support (`Representation.HasCompactMatrixCoefficients`), and let `μ` be a Haar measure
on `G` with values in the coefficients. For a smooth linear form `l` and a vector `v`, the function
`c_{l,v}(g) = l(ρ(g⁻¹) v)` is a test function, and `l ⊗ v ↦ c_{l,v}` is an equivariant map
`V^∨ ⊗ V → C_c^∞(G)` for `G × G` (`Representation.compactMatrixCoefficient`).

The *formal degree* of `ρ` for `μ` is the scalar `d` for which **Schur orthogonality** holds:
`d • ∫ l(ρ(g⁻¹) v) ρ(g) w dμ(g) = l(w) • v` for all `l`, `v` and `w`
(`Representation.HasFormalDegree`). It exists and is nonzero when `ρ` is irreducible with scalar
endomorphisms only, `μ ≠ 0` is invariant under left and right translation, and the coefficients are
a star-ordered field such as `ℂ`.

Hence `T ↦ d • c_T`, with `c_T` the test function attached to a smooth endomorphism
`T ∈ End(V)^∞ ≅ V^∨ ⊗ V`, is an equivariant section of the map `f ↦ ρ(f)` from `C_c^∞(G)` to
`End(V)^∞` (`Representation.formalDegreeSection`), and the matrix coefficients of `ρ` span a
complement in `C_c^∞(G)` of the test functions that act by zero on `V`.

The formal degree here is defined algebraically and takes values in the coefficient field.
`ContRepresentation.formalDegree` is the formal degree, a real number, of a unitary representation
on an inner product space.

## Main definitions

* `Representation.compactMatrixCoefficient ρ`: the map `V^∨ ⊗ V → C_c^∞(G)`.
* `Representation.HasFormalDegree ρ μ d`: Schur orthogonality with the scalar `d`.
* `Representation.formalDegree ρ μ`: the formal degree, with value `0` if there is none.
* `Representation.formalDegreeSection ρ μ hG`: the map `End(V)^∞ → C_c^∞(G)`.

## Main results

* `Representation.hasFormalDegree_formalDegree`, `Representation.formalDegree_ne_zero`: existence
  and nonvanishing of the formal degree.
* `Representation.HasFormalDegree.unique`, `Representation.HasFormalDegree.smul_measure`,
  `Representation.HasFormalDegree.congr`: uniqueness, and the dependence on `μ` and on `ρ`.
* `Representation.HasFormalDegree.isIrreducible`, `Representation.HasFormalDegree.isAdmissible`: a
  nonzero representation with a formal degree is irreducible, and admissible.
* `Representation.HasFormalDegree.mul_apply_top_eq_finrank`: if `G` is compact and `V` is
  finite-dimensional, then `d * μ(G) = dim V`.
* `Representation.HasFormalDegree.integratedActionTwoSided_comp_formalDegreeSection`: the section
  property.
* `Representation.HasFormalDegree.isCompl`: the splitting of `C_c^∞(G)`.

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

/-- **The matrix coefficients of a compact representation as test functions**: the
`G × G`-equivariant map `V^∨ ⊗ V → C_c^∞(G)` sending `l ⊗ v` to `g ↦ l(ρ(g⁻¹) v)`. -/
noncomputable def compactMatrixCoefficient :
    IntertwiningMap (ρ.smoothDual.externalTensor ρ) (compactlySupportedTwoSidedRep A G A) where
  toLinearMap := TensorProduct.lift <| LinearMap.mk₂ A
    (fun l v ↦ ⟨⟨fun g ↦ (l : Dual A V) (ρ g⁻¹ v),
        ((ρ.isLocallyConstant_orbit v).comp_continuous continuous_inv).comp _⟩,
      mem_compactlySupported.2 <| by
        simpa [Function.comp_def, matrixCoefficient_apply] using
          (HasCompactMatrixCoefficients.hasCompactSupport_matrixCoefficient l.property
            v).comp_homeomorph (Homeomorph.inv G)⟩)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
    (fun _ _ _ ↦ by ext; simp) (fun _ _ _ ↦ by ext; simp)
  isIntertwining' p := TensorProduct.ext' fun l v ↦ by
    ext g
    simp [dual_apply, Dual.transpose_apply, ← mul_apply_eq_comp, ← map_mul, mul_assoc]

/-- The test function attached to `l ⊗ v` is `g ↦ l(ρ(g⁻¹) v)`. -/
@[simp]
theorem compactMatrixCoefficient_tmul_apply (l : ρ.dual.smoothVectors.toSubmodule) (v : V)
    (g : G) :
    (ρ.compactMatrixCoefficient (l ⊗ₜ v) : LocallyConstant G A) g = (l : Dual A V) (ρ g⁻¹ v) := by
  simp [compactMatrixCoefficient]

variable {ρ} in
/-- `∫ l(ρ(x⁻¹) v) ρ(x) w dμ(x)` is equivariant in `v`. -/
theorem integratedAction_compactMatrixCoefficient_apply_left (μ : HaarMeasureWithValues A G)
    [T2Space G] (l : ρ.dual.smoothVectors.toSubmodule) (v w : V) (g : G) :
    integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ ρ g v)) w =
      ρ g (integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v)) w) := by
  rw [← integratedAction_compactlySupportedRep]
  congr 2
  ext x
  simp [← mul_apply_eq_comp, ← map_mul]

variable {ρ} in
/-- For a right-invariant Haar measure, `∫ l(ρ(x⁻¹) v) ρ(x) w dμ(x)` is invariant under the
simultaneous action of `G` on `l` and `w`. -/
theorem integratedAction_compactMatrixCoefficient_smoothDual {μ : HaarMeasureWithValues A G}
    [T2Space G] (hμ : ∀ g, rightTranslation A A G g μ = μ)
    (l : ρ.dual.smoothVectors.toSubmodule) (v w : V) (g : G) :
    integratedAction μ ρ (ρ.compactMatrixCoefficient (ρ.smoothDual g l ⊗ₜ v)) w =
      integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v)) (ρ g⁻¹ w) := by
  have h := integratedAction_compactlySupportedRightRep μ ρ g
    (ρ.compactMatrixCoefficient (l ⊗ₜ v)) w
  rw [hμ] at h
  rw [← h]
  congr 2
  ext x
  simp [dual_apply, Dual.transpose_apply, ← mul_apply_eq_comp, ← map_mul]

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

/-- If `ρ` has a formal degree, then `ρ.formalDegree μ` is one. -/
theorem HasFormalDegree.hasFormalDegree_formalDegree {d : A} (h : ρ.HasFormalDegree μ d) :
    ρ.HasFormalDegree μ (ρ.formalDegree μ) := by
  rw [formalDegree, dite_eq_left ⟨d, h⟩]
  exact Exists.choose_spec ⟨d, h⟩

/-- Schur orthogonality as an identity of operators: `d • ρ(c_t)` is the smooth endomorphism
attached to `t ∈ V^∨ ⊗ V`. -/
theorem HasFormalDegree.smul_integratedAction_compactMatrixCoefficient {d : A}
    (h : ρ.HasFormalDegree μ d) (t : ρ.dual.smoothVectors.toSubmodule ⊗[A] V) :
    d • integratedAction μ ρ (ρ.compactMatrixCoefficient t) = smoothDualTensorHom ρ ρ t := by
  induction t using TensorProduct.inductionOn with
  | tmul l v => exact LinearMap.ext fun w ↦ by simpa using h l v w
  | add s t hs ht => simp only [map_add, smul_add, hs, ht, Submodule.coe_add]

/-- Equivalent representations have the same formal degree. -/
theorem HasFormalDegree.congr {W : Type*} [AddCommMonoid W] [Module A W]
    {σ : Representation A G W} [σ.HasCompactMatrixCoefficients] (e : ρ.Equiv σ) {d : A}
    (h : ρ.HasFormalDegree μ d) : σ.HasFormalDegree μ d := fun l v w ↦ by
  let l' : ρ.dual.smoothVectors.toSubmodule := e.toIntertwiningMap.smoothDualMap l
  have hc : σ.compactMatrixCoefficient (l ⊗ₜ v) =
      ρ.compactMatrixCoefficient (l' ⊗ₜ e.symm v) := by
    ext g
    have he := e.toIntertwiningMap.isIntertwining _ _ g⁻¹ (e.symm v)
    simp_all [l']
  have hw : e (integratedAction μ ρ (ρ.compactMatrixCoefficient (l' ⊗ₜ e.symm v)) (e.symm w)) =
      integratedAction μ σ (ρ.compactMatrixCoefficient (l' ⊗ₜ e.symm v)) w := by
    simpa using map_integratedAction μ ρ e.toIntertwiningMap
      (ρ.compactMatrixCoefficient (l' ⊗ₜ e.symm v)) (e.symm w)
  rw [hc, ← hw, ← map_smul, h]
  simp [l']

end Coefficient

section Field

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [AddCommGroup V] [Module k V] {ρ : Representation k G V} [ρ.HasCompactMatrixCoefficients]
  {μ : HaarMeasureWithValues k G}

/-- **Schur orthogonality up to a scalar**: if the only endomorphisms of an admissible compact
representation are the scalars and `μ` is invariant under left and right translation, then
`∫ l(ρ(g⁻¹) v) ρ(g) w dμ(g) = c l(w) • v` for one scalar `c`, which could a priori be zero. -/
theorem exists_integratedAction_compactMatrixCoefficient_eq_smul [ρ.IsAdmissible]
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)))
    (hG : HasCofinalUnitProOrder k G) (hμ : ∀ g, rightTranslation k k G g μ = μ) :
    ∃ c : k, ∀ (l : ρ.dual.smoothVectors.toSubmodule) (v w : V),
      integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v)) w =
        (c * (l : Dual k V) w) • v := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact ⟨0, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨ξ, hξ⟩ := Projective.exists_dual_eq_one k hv₀
  -- `v ↦ ρ(c_{l,v}) w` commutes with `G`, so it is a scalar, read off at `v₀`.
  have hB (l : ρ.dual.smoothVectors.toSubmodule) (v w : V) :
      integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v)) w =
        ξ (integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v₀)) w) • v := by
    let ψ : IntertwiningMap ρ ρ :=
      { toLinearMap := (integratedAction μ ρ).flip w ∘ₗ ρ.compactMatrixCoefficient.toLinearMap ∘ₗ
          TensorProduct.mk k _ V l
        isIntertwining' g := LinearMap.ext fun v ↦
          integratedAction_compactMatrixCoefficient_apply_left μ l v w g }
    obtain ⟨b, hb⟩ := hEnd ψ
    have hψ (v : V) : integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v)) w = b • v :=
      (DFunLike.congr_fun hb v).symm
    simp [hψ, hξ]
  -- The scalar is a `G`-invariant pairing of `l` and `w`, so it is a multiple of `l(w)`.
  let B : IntertwiningMap ρ.smoothDual ρ.dual :=
    { toLinearMap := LinearMap.compRight k ξ ∘ₗ integratedAction μ ρ ∘ₗ
        ρ.compactMatrixCoefficient.toLinearMap ∘ₗ (TensorProduct.mk k _ V).flip v₀
      isIntertwining' g := LinearMap.ext fun l ↦ LinearMap.ext fun w ↦
        congrArg ξ (integratedAction_compactMatrixCoefficient_smoothDual hμ l v₀ w g) }
  obtain ⟨c, hc⟩ := ρ.algebraMap_intertwiningMap_smoothDual_surjective hG hEnd
    (intertwiningMapSmoothDualEquiv.symm B)
  refine ⟨c, fun l v w ↦ ?_⟩
  have h := LinearMap.congr_fun (congrArg Subtype.val (DFunLike.congr_fun hc l)) w
  rw [intertwiningMapSmoothDualEquiv_symm_apply_coe] at h
  rw [hB]
  exact congrArg (· • v) h.symm

end Field

section Degree

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] {ρ : Representation k G V} [ρ.HasCompactMatrixCoefficients]
  {μ : HaarMeasureWithValues k G} {d d' : k}

/-- Some smooth linear form is nonzero at some vector. -/
private theorem exists_smooth_apply_ne_zero [Nontrivial V] (hG : HasCofinalUnitProOrder k G) :
    ∃ (l : ρ.dual.smoothVectors.toSubmodule) (v : V), (l : Dual k V) v ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  by_contra! h
  refine hv (ρ.smoothDualEval_injective hG (Subtype.ext (LinearMap.ext fun l ↦ ?_)))
  simp [h l v]

/-- A formal degree of a nonzero representation is nonzero. -/
theorem HasFormalDegree.ne_zero [Nontrivial V] (hG : HasCofinalUnitProOrder k G)
    (h : ρ.HasFormalDegree μ d) : d ≠ 0 := by
  rintro rfl
  obtain ⟨l, v, hv⟩ := exists_smooth_apply_ne_zero (ρ := ρ) hG
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  exact smul_ne_zero hv hv0 ((h l v v).symm.trans (zero_smul k _))

/-- The formal degree of a nonzero representation is unique. -/
theorem HasFormalDegree.unique [Nontrivial V] (hG : HasCofinalUnitProOrder k G)
    (h : ρ.HasFormalDegree μ d) (h' : ρ.HasFormalDegree μ d') : d = d' := by
  obtain ⟨l, v, hv⟩ := exists_smooth_apply_ne_zero (ρ := ρ) hG
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have h1 := (h l v v).trans (h' l v v).symm
  refine smul_left_injective k (fun h0 ↦ smul_ne_zero hv hv0 ?_) h1
  rw [← h l v v, h0, smul_zero]

/-- `ρ.formalDegree μ` is the scalar for which Schur orthogonality holds. -/
theorem HasFormalDegree.formalDegree_eq [Nontrivial V] (hG : HasCofinalUnitProOrder k G)
    (h : ρ.HasFormalDegree μ d) : ρ.formalDegree μ = d :=
  h.hasFormalDegree_formalDegree.unique hG h

/-- **Compact groups.** If `G` is compact and `V` is finite-dimensional and nonzero, the formal
degree times the volume of `G` is the dimension of `V`. -/
theorem HasFormalDegree.mul_apply_top_eq_finrank [CompactSpace G] [FiniteDimensional k V]
    [Nontrivial V] [T2Space G] (h : ρ.HasFormalDegree μ d) : d * μ ⊤ = finrank k V := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let b := finBasis k V
  let l (i) : ρ.dual.smoothVectors.toSubmodule :=
    ⟨b.coord i, by rw [smoothVectors_dual_eq_top]; trivial⟩
  -- `∑ᵢ bᵢ^*(ρ(g⁻¹) v) ρ(g) bᵢ = v` for every `g`.
  have hsum : ∑ i, integratedAction μ ρ (ρ.compactMatrixCoefficient (l i ⊗ₜ v)) (b i) =
      μ ⊤ • v := by
    rw [← μ.integral_compactOpenIndicator]
    simp_rw [integratedAction_apply]
    rw [← map_sum]
    congr 1
    ext g
    have hg : ∑ i, b.repr (ρ g⁻¹ v) i • ρ g (b i) = v := by
      simp_rw [← map_smul, ← map_sum, b.sum_repr]
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    simp [l, hg]
  refine smul_left_injective k hv ?_
  simp only
  rw [mul_smul, ← hsum, Finset.smul_sum, Finset.sum_congr rfl fun i _ ↦ h (l i) v (b i)]
  simp [l, ← Nat.cast_smul_eq_nsmul k]

/-- Scaling the Haar measure by `c ≠ 0` divides the formal degree by `c`. -/
theorem HasFormalDegree.smul_measure (h : ρ.HasFormalDegree μ d) {c : k} (hc : c ≠ 0) :
    ρ.HasFormalDegree (c • μ) (c⁻¹ * d) := fun l v w ↦ by
  rw [integratedAction_smul_measure, smul_smul, mul_right_comm, inv_mul_cancel₀ hc, one_mul, h]

/-- **A representation with a formal degree is irreducible**: for `w ≠ 0` and `l(w) ≠ 0`, Schur
orthogonality writes every vector `v` as the action of a test function on `w`. -/
theorem HasFormalDegree.isIrreducible [Nontrivial V] (hG : HasCofinalUnitProOrder k G)
    (h : ρ.HasFormalDegree μ d) : ρ.IsIrreducible := by
  refine ⟨fun N ↦ or_iff_not_imp_left.2 fun hN ↦ eq_top_iff.2 fun v _ ↦ ?_⟩
  obtain ⟨w, hwN, hw⟩ : ∃ w ∈ N, w ≠ 0 := by
    by_contra! h0
    exact hN (eq_bot_iff.2 fun w hw ↦ by simpa using h0 w hw)
  obtain ⟨l, hl⟩ : ∃ l : ρ.dual.smoothVectors.toSubmodule, (l : Dual k V) w ≠ 0 := by
    by_contra! h0
    exact hw (ρ.smoothDualEval_injective hG <| Subtype.ext <| LinearMap.ext fun l ↦ by simp [h0 l])
  have hv := N.toSubmodule.smul_mem d <| integratedAction_mem μ ρ
    (fun g _ hx ↦ N.apply_mem_toSubmodule g hx) (ρ.compactMatrixCoefficient (l ⊗ₜ v)) hwN
  rw [h l v w] at hv
  exact (N.toSubmodule.smul_mem_iff hl).1 hv

/-- A representation with a formal degree is admissible. -/
theorem HasFormalDegree.isAdmissible (hG : HasCofinalUnitProOrder k G)
    (h : ρ.HasFormalDegree μ d) : ρ.IsAdmissible := by
  rcases subsingleton_or_nontrivial V with _ | _
  · infer_instance
  · have := h.isIrreducible hG
    exact HasCompactMatrixCoefficients.isAdmissible hG

/-- **The matrix coefficients of a compact representation split off the test functions.** If `ρ` has
a formal degree, then `C_c^∞(G)` is the direct sum of the span of the functions
`g ↦ l(ρ(g⁻¹) v)`, with `l` smooth, and the space of test functions acting by zero on `V`. -/
theorem HasFormalDegree.isCompl (hG : HasCofinalUnitProOrder k G) [T2Space G]
    (h : ρ.HasFormalDegree μ d) :
    IsCompl (LinearMap.range ρ.compactMatrixCoefficient.toLinearMap)
      (LinearMap.ker (integratedAction μ ρ)) := by
  have := h.isAdmissible hG
  refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun f _ ↦ ?_⟩
  · rintro _ ⟨t, rfl⟩ ht
    have h0 : smoothDualTensorHom ρ ρ t = 0 := Subtype.ext <| by
      rw [← h.smul_integratedAction_compactMatrixCoefficient t]
      exact (congrArg (d • ·) (LinearMap.mem_ker.1 ht)).trans (smul_zero d)
    have ht0 : t = 0 := smoothDualTensorHom_injective ρ ρ (h0.trans (map_zero _).symm)
    rw [ht0, map_zero]
  · obtain ⟨t, ht⟩ := smoothDualTensorHom_surjective (σ := ρ) hG
      ⟨_, integratedAction_mem_smoothVectors_externalLinHom μ ρ hG f⟩
    have ht' := (h.smul_integratedAction_compactMatrixCoefficient t).trans (congrArg Subtype.val ht)
    refine Submodule.mem_sup.2 ⟨ρ.compactMatrixCoefficient (d • t), ⟨d • t, rfl⟩,
      f - ρ.compactMatrixCoefficient (d • t), ?_, add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, ht', sub_self]

variable [ρ.IsAdmissible]

variable (ρ) in
/-- The equivariant map `End(V)^∞ → C_c^∞(G)` sending the rank-one operator `w ↦ l(w) • v` to the
test function `g ↦ d l(ρ(g⁻¹) v)`, where `d` is the formal degree of `ρ` for `μ`. -/
noncomputable def formalDegreeSection (μ : HaarMeasureWithValues k G)
    (hG : HasCofinalUnitProOrder k G) :
    IntertwiningMap (externalLinHom ρ ρ).smoothVectors.toRepresentation
      (compactlySupportedTwoSidedRep k G k) :=
  ρ.formalDegree μ • ρ.compactMatrixCoefficient.comp
    (smoothDualTensorHomEquiv ρ hG).symm.toIntertwiningMap

@[simp]
theorem formalDegreeSection_smoothDualTensorHom (hG : HasCofinalUnitProOrder k G)
    (t : ρ.dual.smoothVectors.toSubmodule ⊗[k] V) :
    ρ.formalDegreeSection μ hG (smoothDualTensorHom ρ ρ t) =
      ρ.formalDegree μ • ρ.compactMatrixCoefficient t := by
  have h := (smoothDualTensorHomEquiv ρ hG).symm_apply_apply t
  rw [smoothDualTensorHomEquiv_apply] at h
  simp [formalDegreeSection, h]

/-- **The splitting given by the formal degree**: for a Haar measure invariant under left and right
translation, `ρ.formalDegreeSection μ hG` is a section of `C_c^∞(G) → End(V)^∞`, `f ↦ ρ(f)`. -/
theorem HasFormalDegree.integratedActionTwoSided_comp_formalDegreeSection [T2Space G]
    (h : ρ.HasFormalDegree μ d) (hG : HasCofinalUnitProOrder k G)
    (hμr : ∀ g, rightTranslation k k G g μ = μ) :
    (integratedActionTwoSided ρ hμr).comp (ρ.formalDegreeSection μ hG) = IntertwiningMap.id _ := by
  refine IntertwiningMap.ext <| LinearMap.ext fun T ↦ Subtype.ext ?_
  obtain ⟨t, rfl⟩ := smoothDualTensorHom_surjective (σ := ρ) hG T
  have ht := h.hasFormalDegree_formalDegree.smul_integratedAction_compactMatrixCoefficient t
  simpa using ht

end Degree

section StarOrdered

variable {𝕜 G V : Type*} [Field 𝕜] [StarRing 𝕜] [PartialOrder 𝕜] [StarOrderedRing 𝕜]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module 𝕜 V] {ρ : Representation 𝕜 G V} [ρ.HasCompactMatrixCoefficients]
  [ρ.IsIrreducible] {μ : HaarMeasureWithValues 𝕜 G}

/-- For an irreducible compact representation over a star-ordered field and a smooth linear form
`l ≠ 0` fixed by the compact open subgroup `K`, some vector `w` satisfies
`∫ l(ρ(g⁻¹) v) ρ(g) w dμ(g) = μ(K) • v` for every `v`. -/
theorem exists_integratedAction_compactMatrixCoefficient_eq (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) {l : ρ.dual.smoothVectors.toSubmodule}
    (hl : (K : Subgroup G) ≤ ρ.dual.stabilizer (l : Dual 𝕜 V)) (hl0 : l ≠ 0) :
    ∃ w, ∀ v, integratedAction μ ρ (ρ.compactMatrixCoefficient (l ⊗ₜ v)) w =
      μ (K.toCompactOpens hK) • v := by
  obtain ⟨w, hw, h⟩ := exists_cosetLift_comp_cosetMatrixCoefficient_eq_id K hl
    fun h ↦ hl0 (Subtype.ext h)
  refine ⟨w, fun v ↦ ?_⟩
  rw [integratedAction_apply, integral_eq_smul_finsum_of_mul_right_invariant μ K hK]
  · congr 1
    have hv := DFunLike.congr_fun h v
    rw [IntertwiningMap.comp_apply, cosetLift_apply_eq_sum, IntertwiningMap.id_apply] at hv
    have hcoeff (q : G ⧸ (K : Subgroup G)) :
        (ρ.cosetMatrixCoefficient K l hl v).coeff q = (l : Dual 𝕜 V) (ρ q.out⁻¹ v) := by
      conv_lhs => rw [← q.out_eq']
      exact ρ.coeff_cosetMatrixCoefficient_apply K l hl v q.out
    refine Eq.trans ?_ hv
    rw [Finsupp.sum, finsum_eq_sum_of_support_subset]
    · exact Finset.sum_congr rfl fun q _ ↦ by simp [hcoeff]
    · intro q hq
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hcoeff]
      exact fun h0 ↦ hq (by simp [h0])
  · intro u hu y
    have hl' := LinearMap.congr_fun (mem_stabilizer.1 (hl hu)) (ρ y⁻¹ v)
    have hwu := mem_stabilizer.1 (hw hu)
    simp_all [dual_apply, Dual.transpose_apply]

variable [T2Space G] (hEnd : Function.Surjective (algebraMap 𝕜 (IntertwiningMap ρ ρ)))
  (hG : HasCofinalUnitProOrder 𝕜 G) (hμ : μ ≠ 0) (hμr : ∀ g, rightTranslation 𝕜 𝕜 G g μ = μ)

include hEnd hG hμ hμr

/-- **Existence of the formal degree.** An irreducible representation with compactly supported
matrix coefficients over a star-ordered field, whose only endomorphisms are the scalars, satisfies
Schur orthogonality with the scalar `ρ.formalDegree μ`, for every nonzero Haar measure `μ`
invariant under left and right translation. -/
theorem hasFormalDegree_formalDegree : ρ.HasFormalDegree μ (ρ.formalDegree μ) := by
  have := HasCompactMatrixCoefficients.isAdmissible (ρ := ρ) hG
  have := IsIrreducible.nontrivial (ρ := ρ) ‹_›
  obtain ⟨c, hc⟩ := exists_integratedAction_compactMatrixCoefficient_eq_smul hEnd hG hμr
  obtain ⟨l, v₁, hl⟩ := exists_smooth_apply_ne_zero (ρ := ρ) hG
  have hl0 : l ≠ 0 := by rintro rfl; simp at hl
  obtain ⟨U, hU⟩ := mem_smoothVectors_iff_exists_openSubgroup.1 l.property
  obtain ⟨K, hK, hKu, hKU⟩ := hG.exists_le U
  obtain ⟨w, hw⟩ := exists_integratedAction_compactMatrixCoefficient_eq (μ := μ) K hK
    (fun _ hx ↦ hU (hKU hx)) hl0
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact smul_ne_zero (apply_toCompactOpens_ne_zero hK hKu hμ) hv
      ((hw v).symm.trans (by rw [hc, zero_mul, zero_smul]))
  exact HasFormalDegree.hasFormalDegree_formalDegree (d := c⁻¹) fun l v w ↦ by
    rw [hc, smul_smul, inv_mul_cancel_left₀ hc0]

/-- The formal degree of an irreducible compact representation is nonzero. -/
theorem formalDegree_ne_zero : ρ.formalDegree μ ≠ 0 :=
  have := IsIrreducible.nontrivial (ρ := ρ) ‹_›
  HasFormalDegree.ne_zero hG (hasFormalDegree_formalDegree hEnd hG hμ hμr)

end StarOrdered

end Representation
