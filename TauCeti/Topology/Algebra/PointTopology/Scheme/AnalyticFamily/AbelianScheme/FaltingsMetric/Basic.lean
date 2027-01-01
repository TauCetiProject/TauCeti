/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import TauCeti.Algebra.Module.ZLattice.TopForm
public import TauCeti.AlgebraicGeometry.AbelianVariety.CotangentSpace
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Tangent.Space
import TauCeti.Algebra.Module.Submodule.Lattice

/-!
# The Faltings metric of a complex abelian scheme

Let `A` be an abelian scheme over `Spec ℂ` of relative dimension `g`, with cotangent space
`ω = 𝔪₀ / 𝔪₀²` at zero. An element `α` of the line `⋀ᵍ ω` is an alternating form of degree `g` on
the tangent space `T₀A`, that is an invariant holomorphic `g`-form on the complex torus
`A(ℂ) = T₀A / Λ`. The Faltings metric is the hermitian metric on this line with

`‖α‖² = 2⁻ᵍ |(α ∧ conj α)(λ₁, …, λ₂g)|`

for a `ℤ`-basis `λ` of the period lattice `Λ`; the absolute value is the volume of `A(ℂ)` for the
invariant form `α ∧ conj α` of top degree. It is defined here through the covolume of `Λ`: in the
coordinates of a `ℂ`-basis `b` of `T₀A`, for Lebesgue measure on `ℂᵍ`,

`⟨α, β⟩ = conj (α(b)) β(b) covol(Λ)`.

The definition uses the chosen uniformisation of `A`, and the same formula holds for every
uniformisation `e : V → A(ℂ)`. It is given in every degree `n`, and it is the zero form unless `n`
is the relative dimension of `A`.

## Main definitions

The names are in the namespace `TauCeti.AlgebraicGeometry.AbelianScheme`.

* `uniformizationFormEquiv`: elements of `⋀ⁿ ω` as alternating forms on a uniformising space.
* `faltingsForm`: the hermitian form of the Faltings metric on `⋀ⁿ ω`.
* `faltingsCore`: the resulting inner product structure on `⋀ᵍ ω`.

## Main results

* `uniformizationFormEquiv_map`: pulling back along a homomorphism is composition with its linear
  lift to the uniformising spaces.
* `faltingsForm_eq_topFormInner`: the formula for every uniformisation.
* `faltingsForm_apply`: the formula `⟨α, β⟩ = conj (α(b)) β(b) covol(Λ)` for a `ℂ`-basis `b` of the
  tangent space.
* `faltingsForm_self_pos`: the hermitian form is positive definite.
* `faltingsForm_self_eq_inv_two_pow_mul_norm_wedgeConj`: `‖α‖² = 2⁻ᵍ |(α ∧ conj α)(λ₁, …, λ₂g)|`.
* `faltingsForm_self_eq_normSq_mul_abs_det_fromRows_re_im`,
  `faltingsForm_self_eq_normSq_mul_abs_det_im`: the metric in terms of a period matrix,
  `‖α‖² = |α(b)|² |det (Im τ)|` for a period lattice with the `ℤ`-basis `(b, bτ)`.

## References

The factor `2⁻ᵍ` is that of Faltings' *Endlichkeitssätze*. The other two references use different
constants, so their formulas differ from the ones here by the stated factors.

* G. Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Invent. Math. **73**
  (1983), 349–366, § 2, for the normalisation used here. The form is printed there as
  `(i/2)ᵍ ∫ α ∧ conj α`, which agrees with `‖α‖²` up to sign.
* G. Faltings, C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter V, Definition 4.1,
  and the proof of Proposition 4.5 for the formula by period matrix. The squared norm there has no
  factor `2⁻ᵍ`, so it is `2ᵍ ‖α‖²`.
* P. Deligne, *Preuve des conjectures de Tate et de Shafarevitch (d'après G. Faltings)*, Séminaire
  Bourbaki, exposé 616, § 1.2. The squared norm there has the factor `(2π)⁻ᵍ`, so it is
  `π⁻ᵍ ‖α‖²`.
-/

public section

open CategoryTheory AlgebraicGeometry Module exteriorPower ZLattice Matrix
open scoped ComplexConjugate

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

variable {A B : AbelianScheme (Spec (.of ℂ))}

/-! ### Forms on a uniformising space -/

section Uniformization

variable {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V']
  [NormedSpace ℂ V'] {e : V →+ Additive (Points (R := ℂ) A.toOver.hom)}
  {e' : V' →+ Additive (Points (R := ℂ) A.toOver.hom)}

/-- For a uniformisation `e : V → A(ℂ)`, elements of the `n`-th exterior power of the cotangent
space of `A` at zero correspond to alternating `ℂ`-multilinear forms of degree `n` on `V`, through
the isomorphism of `V` with the tangent space. -/
noncomputable def uniformizationFormEquiv (h : IsUniformization e) (n : ℕ) :
    ⋀[ℂ]^n A.toAbelianVariety.CotangentSpace ≃ₗ[ℂ] V [⋀^Fin n]→ₗ[ℂ] ℂ :=
  (A.toAbelianVariety.exteriorPowerCotangentEquiv n).trans
    (AlternatingMap.domLCongr ℂ ℂ (Fin n) ℂ (toAbelianVarietyTangentSpaceEquiv h).symm)

/-- The form on `V` is the form on the tangent space, composed with the isomorphism of `V` with the
tangent space. -/
theorem uniformizationFormEquiv_eq_compLinearMap (h : IsUniformization e) {n : ℕ}
    (α : ⋀[ℂ]^n A.toAbelianVariety.CotangentSpace) :
    uniformizationFormEquiv h n α =
      (A.toAbelianVariety.exteriorPowerCotangentEquiv n α).compLinearMap
        (toAbelianVarietyTangentSpaceEquiv h).toLinearMap := by
  rw [uniformizationFormEquiv, LinearEquiv.trans_apply, AlternatingMap.domLCongr_apply,
    LinearEquiv.symm_symm]

@[simp]
theorem uniformizationFormEquiv_apply (h : IsUniformization e) {n : ℕ}
    (α : ⋀[ℂ]^n A.toAbelianVariety.CotangentSpace) (v : Fin n → V) :
    uniformizationFormEquiv h n α v = A.toAbelianVariety.exteriorPowerCotangentEquiv n α
      fun i ↦ toAbelianVarietyTangentSpaceEquiv h (v i) := by
  simp only [uniformizationFormEquiv_eq_compLinearMap, AlternatingMap.compLinearMap_apply,
    LinearEquiv.coe_toLinearMap]

/-- **Pullback of forms on uniformising spaces.** For a homomorphism `f : A ⟶ B`, the pullback along
`f` of an element of an exterior power of the cotangent space corresponds to the composite of its
alternating form with the `ℂ`-linear lift of `f` to the uniformising spaces. -/
theorem uniformizationFormEquiv_map {e' : V' →+ Additive (Points (R := ℂ) B.toOver.hom)}
    (h : IsUniformization e) (h' : IsUniformization e') (f : A ⟶ B) {n : ℕ}
    (α : ⋀[ℂ]^n B.toAbelianVariety.CotangentSpace) :
    uniformizationFormEquiv h n
        (map n (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom f)) α) =
      (uniformizationFormEquiv h' n α).compLinearMap (h.linearLift h' (toOverHom f)) := by
  ext v
  rw [uniformizationFormEquiv_apply, AbelianVariety.exteriorPowerCotangentEquiv_map,
    AlternatingMap.compLinearMap_apply, AlternatingMap.compLinearMap_apply,
    uniformizationFormEquiv_apply]
  exact congrArg _ (funext fun i ↦ (toAbelianVarietyTangentSpaceEquiv_linearLift h h' f (v i)).symm)

end Uniformization

/-! ### The hermitian form -/

variable (A) in
/-- **The Faltings metric** of a complex abelian scheme `A`, as a hermitian form on the `n`-th
exterior power of its cotangent space at zero: the hermitian form `ZLattice.topFormInner` of the
period lattice on the alternating forms of degree `n`. For `n` the relative dimension of `A` it is
positive definite (`faltingsForm_self_pos`), and `⟨α, α⟩ = 2⁻ⁿ |(α ∧ conj α)(λ₁, …, λ₂ₙ)|` for a
`ℤ`-basis `λ` of the period lattice (`faltingsForm_self_eq_inv_two_pow_mul_norm_wedgeConj`). In all
other degrees it is zero. -/
noncomputable def faltingsForm (n : ℕ) :
    ⋀[ℂ]^n A.toAbelianVariety.CotangentSpace →ₗ⋆[ℂ]
      ⋀[ℂ]^n A.toAbelianVariety.CotangentSpace →ₗ[ℂ] ℂ :=
  ((topFormInner (Fin n) A.periodLattice).compl₂
      (uniformizationFormEquiv A.isUniformization_uniformization n).toLinearMap).comp
    (uniformizationFormEquiv A.isUniformization_uniformization n).toLinearMap

/-- The Faltings metric is the hermitian form of the period lattice of the chosen uniformisation. -/
theorem faltingsForm_def {n : ℕ} (α β : ⋀[ℂ]^n A.toAbelianVariety.CotangentSpace) :
    A.faltingsForm n α β = topFormInner (Fin n) A.periodLattice
      (uniformizationFormEquiv A.isUniformization_uniformization n α)
      (uniformizationFormEquiv A.isUniformization_uniformization n β) :=
  (rfl)

/-- **The Faltings metric through any uniformisation**: for a uniformisation `e : V → A(ℂ)`, the
Faltings metric is the hermitian form of the lattice `ker e` in `V`. -/
theorem faltingsForm_eq_topFormInner {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {e : V →+ Additive (Points (R := ℂ) A.toOver.hom)} (h : IsUniformization e) {n : ℕ}
    (α β : ⋀[ℂ]^n A.toAbelianVariety.CotangentSpace) :
    A.faltingsForm n α β = topFormInner (Fin n) e.ker.toIntSubmodule
      (uniformizationFormEquiv h n α) (uniformizationFormEquiv h n β) := by
  have := h.discreteTopology_ker
  have := h.isZLattice_toIntSubmodule_ker
  obtain ⟨F, hF⟩ := A.isUniformization_uniformization.exists_linearEquiv h
  have hα (γ : ⋀[ℂ]^n A.toAbelianVariety.CotangentSpace) : uniformizationFormEquiv h n γ =
      (uniformizationFormEquiv A.isUniformization_uniformization n γ).compLinearMap
        F.toLinearMap := by
    ext v
    simp only [uniformizationFormEquiv_apply, AlternatingMap.compLinearMap_apply]
    exact congrArg _ (funext fun i ↦ (toAbelianVarietyTangentSpaceEquiv_apply_of_eq
      A.isUniformization_uniformization h (F := F.toLinearMap) hF (v i)).symm)
  have hΛ : e.ker.toIntSubmodule =
      A.periodLattice.comap (F.toLinearMap.restrictScalars ℤ) := by
    ext v
    simp [hF]
  rw [faltingsForm_def, hα, hα, topFormInner_compLinearMap_of_eq F hΛ]

/-- **The Faltings metric is hermitian.** -/
theorem isSymm_faltingsForm (n : ℕ) : (A.faltingsForm n).IsSymm := by
  refine ⟨fun α β ↦ ?_⟩
  rw [faltingsForm_def, faltingsForm_def]
  exact (isSymm_topFormInner A.periodLattice).eq _ _

/-- **The Faltings metric is positive definite** on `⋀ⁿ ω`, for `n` the relative dimension. -/
theorem faltingsForm_self_pos {n : ℕ} (hn : A.relativeDimension (IsLocalRing.closedPoint ℂ) = n)
    {α : ⋀[ℂ]^n A.toAbelianVariety.CotangentSpace} (hα : α ≠ 0) :
    0 < (A.faltingsForm n α α).re := by
  subst hn
  rw [faltingsForm_def]
  exact topFormInner_self_pos _ (Pi.basisFun ℂ _) (by simpa using hα)

/-- In degrees other than the relative dimension, the Faltings form is zero. -/
theorem faltingsForm_eq_zero {n : ℕ}
    (hn : A.relativeDimension (IsLocalRing.closedPoint ℂ) ≠ n) : A.faltingsForm n = 0 := by
  refine LinearMap.ext₂ fun α β ↦ ?_
  rw [faltingsForm_def, topFormInner_of_isEmpty _ ⟨fun b ↦ hn ?_⟩]
  · simp
  · simpa using finrank_eq_card_basis b

variable (A) in
/-- **The inner product of the Faltings metric** on the top exterior power of the cotangent space at
zero. -/
@[reducible]
noncomputable def faltingsCore :
    InnerProductSpace.Core ℂ (⋀[ℂ]^(A.relativeDimension (IsLocalRing.closedPoint ℂ))
      A.toAbelianVariety.CotangentSpace) where
  inner α β := A.faltingsForm _ α β
  conj_inner_symm α β := (isSymm_faltingsForm _).eq β α
  re_inner_nonneg α := by
    rcases eq_or_ne α 0 with rfl | hα
    · simp
    · exact (faltingsForm_self_pos rfl hα).le
  add_left α β γ := by simp
  smul_left α β c := by simp
  definite α hα := by
    by_contra h
    exact (faltingsForm_self_pos rfl h).ne' (by simp [hα])

/-- The inner product of `faltingsCore` is the Faltings metric. -/
@[simp]
theorem faltingsCore_inner (α β : ⋀[ℂ]^(A.relativeDimension (IsLocalRing.closedPoint ℂ))
    A.toAbelianVariety.CotangentSpace) :
    A.faltingsCore.inner α β = A.faltingsForm _ α β :=
  (rfl)

/-! ### Period matrices -/

/-- **The Faltings metric in a basis of the tangent space**: `⟨α, β⟩ = conj (α(b)) β(b) covol(Λ)`
for a `ℂ`-basis `b` of `T₀A`, where `covol(Λ)` is the covolume of the period lattice in the
coordinates of `b`. -/
theorem faltingsForm_apply {n : ℕ} (b : Basis (Fin n) ℂ A.toAbelianVariety.TangentSpace)
    (α β : ⋀[ℂ]^n A.toAbelianVariety.CotangentSpace) :
    A.faltingsForm n α β = conj (A.toAbelianVariety.exteriorPowerCotangentEquiv n α b) *
      A.toAbelianVariety.exteriorPowerCotangentEquiv n β b * basisCovolume A.periodLattice
        (b.map (toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization).symm) := by
  rw [faltingsForm_def, topFormInner_apply A.periodLattice
    (b.map (toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization).symm),
    uniformizationFormEquiv_apply, uniformizationFormEquiv_apply]
  simp only [Basis.map_apply, LinearEquiv.apply_symm_apply]

/-- The squared norm in terms of the covolume of the period lattice, in the coordinates of a
`ℂ`-basis of the tangent space. -/
theorem faltingsForm_self_eq_normSq_mul_basisCovolume {n : ℕ}
    (b : Basis (Fin n) ℂ A.toAbelianVariety.TangentSpace)
    (α : ⋀[ℂ]^n A.toAbelianVariety.CotangentSpace) :
    A.faltingsForm n α α = ((Complex.normSq (A.toAbelianVariety.exteriorPowerCotangentEquiv n α b) *
      basisCovolume A.periodLattice
        (b.map (toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization).symm) : ℝ) :
          ℂ) := by
  rw [faltingsForm_apply b, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]

/-- **The Faltings metric of a period matrix.** For a `ℂ`-basis `b` of `T₀A` and a `ℤ`-basis `l` of
the period lattice whose vectors have coordinates `x k + i y k` in `b`, one has
`⟨α, α⟩ = |α(b)|² |det (x, y)|`. -/
theorem faltingsForm_self_eq_normSq_mul_abs_det_fromRows_re_im {n : ℕ}
    (b : Basis (Fin n) ℂ A.toAbelianVariety.TangentSpace)
    (l : Basis (Fin n ⊕ Fin n) ℤ A.tangentPeriodLattice)
    (α : ⋀[ℂ]^n A.toAbelianVariety.CotangentSpace) :
    A.faltingsForm n α α = ((Complex.normSq (A.toAbelianVariety.exteriorPowerCotangentEquiv n α b) *
      |(fromRows (of fun i k ↦ (b.repr (l k : A.toAbelianVariety.TangentSpace) i).re)
        (of fun i k ↦ (b.repr (l k : A.toAbelianVariety.TangentSpace) i).im)).det| : ℝ) : ℂ) := by
  rw [faltingsForm_self_eq_normSq_mul_basisCovolume b,
    basisCovolume_eq_abs_det_fromRows_re_im _ _ (l.map A.periodLatticeEquiv.symm)]
  simp only [Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, Basis.map_apply,
    coe_periodLatticeEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- **The Faltings metric of a normalised period matrix.** Let `b` be a `ℂ`-basis of `T₀A` and `τ` a
complex matrix, such that the vectors `b j` and `∑ i, τ i j • b i` are a `ℤ`-basis of the period
lattice. Then `⟨α, α⟩ = |α(b)|² |det (Im τ)|`. -/
theorem faltingsForm_self_eq_normSq_mul_abs_det_im {n : ℕ}
    (b : Basis (Fin n) ℂ A.toAbelianVariety.TangentSpace)
    (l : Basis (Fin n ⊕ Fin n) ℤ A.tangentPeriodLattice) (τ : Matrix (Fin n) (Fin n) ℂ)
    (h₁ : ∀ j, (l (.inl j) : A.toAbelianVariety.TangentSpace) = b j)
    (h₂ : ∀ j, (l (.inr j) : A.toAbelianVariety.TangentSpace) = ∑ i, τ i j • b i)
    (α : ⋀[ℂ]^n A.toAbelianVariety.CotangentSpace) :
    A.faltingsForm n α α = ((Complex.normSq (A.toAbelianVariety.exteriorPowerCotangentEquiv n α b) *
      |(τ.map Complex.im).det| : ℝ) : ℂ) := by
  rw [faltingsForm_self_eq_normSq_mul_basisCovolume b,
    basisCovolume_eq_abs_det_im _ _ (l.map A.periodLatticeEquiv.symm) τ (fun j ↦ ?_) fun j ↦ ?_]
  · rw [Basis.map_apply, coe_periodLatticeEquiv_symm_apply, h₁, Basis.map_apply]
  · simp only [Basis.map_apply, coe_periodLatticeEquiv_symm_apply, h₂, map_sum, map_smul]

/-- **The Faltings metric and `α ∧ conj α`**: for a `ℤ`-basis `l` of the period lattice in the
tangent space, `⟨α, α⟩ = 2⁻ⁿ |(α ∧ conj α)(l)|`. The number `|(α ∧ conj α)(l)|` is the volume of
`A(ℂ) = T₀A / Λ` for the invariant form `α ∧ conj α`. -/
theorem faltingsForm_self_eq_inv_two_pow_mul_norm_wedgeConj {n : ℕ}
    (l : Basis (Fin n ⊕ Fin n) ℤ A.tangentPeriodLattice)
    (α : ⋀[ℂ]^n A.toAbelianVariety.CotangentSpace) :
    A.faltingsForm n α α = (((2 : ℝ) ^ n)⁻¹ *
      ‖(A.toAbelianVariety.exteriorPowerCotangentEquiv n α).wedgeConj
        (A.toAbelianVariety.exteriorPowerCotangentEquiv n α)
          fun k ↦ (l k : A.toAbelianVariety.TangentSpace)‖ : ℝ) := by
  let T := toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization
  let l' := l.map A.periodLatticeEquiv.symm
  have hl : (fun k ↦ (l k : A.toAbelianVariety.TangentSpace)) =
      T.toLinearMap ∘ fun k ↦ ((l' k : A.periodLattice) :
        Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) := by
    funext k
    simp only [l', T, Function.comp_apply, Basis.map_apply, coe_periodLatticeEquiv_symm_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  rw [faltingsForm_def, topFormInner_self_eq_inv_two_pow_mul_norm_wedgeConj A.periodLattice l',
    Fintype.card_fin, hl,
    ← AlternatingMap.wedgeConj_compLinearMap_apply, uniformizationFormEquiv_eq_compLinearMap]

end TauCeti.AlgebraicGeometry.AbelianScheme
