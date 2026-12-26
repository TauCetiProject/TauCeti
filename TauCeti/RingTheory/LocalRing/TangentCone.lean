/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Ideal.AssociatedGraded.SymmetricAlgebra
public import TauCeti.RingTheory.LocalRing.FormalCurve
import TauCeti.RingTheory.GradedAlgebra.Rescale
import TauCeti.RingTheory.Ideal.Cotangent.Basic
import TauCeti.RingTheory.LocalRing.AssociatedGraded
import TauCeti.RingTheory.LocalRing.Retraction
import TauCeti.RingTheory.PowerSeries.AssociatedGraded

/-!
# The rational points of the tangent cone of a local ring

Let `A` be a local algebra over a field `k`, with maximal ideal `𝔪`. The tangent cone of `A` is the
spectrum of the associated graded ring `gr_𝔪 A = ⨁ n, 𝔪 ^ n ⧸ 𝔪 ^ (n + 1)`. This ring is generated
by its degree-one part `𝔪 ⧸ 𝔪 ^ 2`, so a `k`-point of the tangent cone, that is, a ring
homomorphism `gr_𝔪 A → k` which is the identity on `k`, is determined by a functional on
`𝔪 ⧸ 𝔪 ^ 2`. In this way the `k`-points of the tangent cone are vectors of the tangent space.
They are also the `k`-points of the reduced tangent cone.

The set of these vectors is described by equations: if `aᵢ` generate `𝔪` and `k` is the residue
field of `A`, a tangent vector `v` belongs to it exactly when `P(v(aᵢ)) = 0` for every homogeneous
polynomial `P` over `k`, of some degree `n`, with `P(a) ∈ 𝔪 ^ (n + 1)`. In particular it is stable
under scalar multiplication, but in general it is not a subspace.

The derivative of a formal curve `φ : A → k⟦X⟧` is a `k`-point of the tangent cone: the map of
associated graded rings induced by `φ`, followed by evaluation at one, sends the class of
`a ∈ 𝔪 ^ n` to the coefficient of `X ^ n` in `φ a`, and in degree one this is the derivative. So the
tangent cone bounds the directions of formal curves.

## Main declarations

* `TauCeti.IsLocalRing.tangentConePoints`: the `k`-points of the tangent cone, as a set of
  functionals on `𝔪 ⧸ 𝔪 ^ 2`.
* `TauCeti.IsLocalRing.mem_tangentConePoints_iff_exists_nilradical_le_ker`: they are the `k`-points
  of the reduced tangent cone.
* `TauCeti.IsLocalRing.apply_eq_zero_of_mem_tangentConePoints_of_isNilpotent`: points of the
  tangent cone vanish on the cotangent vectors whose degree-one class is nilpotent.
* `TauCeti.IsLocalRing.mem_tangentConePoints_iff_forall_isHomogeneous`: the equations of the tangent
  cone.
* `TauCeti.IsLocalRing.zero_mem_tangentConePoints`,
  `TauCeti.IsLocalRing.smul_mem_tangentConePoints`: the vertex, and stability under scalar
  multiplication.
* `AlgHom.dualMap_cotangentSpaceMap_mem_tangentConePoints`: functoriality for local homomorphisms.
* `AlgHom.curveDerivative_mem_tangentConePoints`: derivatives of formal curves are points of the
  tangent cone.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, Remark 4.1.5.
-/

public section

open IsLocalRing MvPolynomial Ideal.AssociatedGraded

namespace TauCeti.IsLocalRing

section Functoriality

variable (k A : Type*) [CommRing k] [CommRing A] [IsLocalRing A] [Algebra k A]

/-- The `k`-points of the tangent cone `Spec (gr_𝔪 A)` of a local `k`-algebra `A`, as vectors of
the tangent space: the functionals on `𝔪 ⧸ 𝔪 ^ 2` that extend to a ring homomorphism `gr_𝔪 A → k`
which is the identity on `k`. -/
def tangentConePoints : Set (Module.Dual k (CotangentSpace A)) :=
  {v | ∃ χ : (maximalIdeal A).AssociatedGraded →+* k,
    (∀ c, χ (algebraMap A _ (algebraMap k A c)) = c) ∧ ∀ w, χ (ofCotangent _ w) = v w}

variable {k A} {v : Module.Dual k (CotangentSpace A)}

/-- A functional on `𝔪 ⧸ 𝔪 ^ 2` belongs to `tangentConePoints` exactly when it extends to a ring
homomorphism `gr_𝔪 A → k` over `k`. -/
theorem mem_tangentConePoints_iff :
    v ∈ tangentConePoints k A ↔ ∃ χ : (maximalIdeal A).AssociatedGraded →+* k,
      (∀ c, χ (algebraMap A _ (algebraMap k A c)) = c) ∧ ∀ w, χ (ofCotangent _ w) = v w :=
  .rfl

/-- If the tangent cone of `A` has a `k`-point, then `k` is the residue field of `A`. -/
theorem algebraMap_residueField_bijective_of_mem_tangentConePoints
    (hv : v ∈ tangentConePoints k A) :
    Function.Bijective (algebraMap k (ResidueField A)) := by
  obtain ⟨χ, h, -⟩ := hv
  have : Nontrivial k := (algebraMap k A).domain_nontrivial
  let ψ : ResidueField A →+* k := χ.comp (algebraMap _ _)
  have hψ : Function.LeftInverse ψ (algebraMap k (ResidueField A)) := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k A, ResidueField.algebraMap_eq, RingHom.comp_apply,
      algebraMap_associatedGraded_residue, h]
  exact ⟨hψ.injective, (hψ.rightInverse_of_injective ψ.injective).surjective⟩

/-- The `k`-points of the tangent cone are those of the reduced tangent cone, the closed subscheme
of `Spec (gr_𝔪 A)` defined by the nilradical. No hypothesis on `k` is needed: if there is a
`k`-point, then `k` is the residue field of `A`. -/
theorem mem_tangentConePoints_iff_exists_nilradical_le_ker :
    v ∈ tangentConePoints k A ↔ ∃ χ : (maximalIdeal A).AssociatedGraded →+* k,
      nilradical (maximalIdeal A).AssociatedGraded ≤ RingHom.ker χ ∧
        (∀ c, χ (algebraMap A _ (algebraMap k A c)) = c) ∧ ∀ w, χ (ofCotangent _ w) = v w := by
  refine ⟨fun hv ↦ ?_, fun ⟨χ, _, h⟩ ↦ ⟨χ, h⟩⟩
  have := isReduced_of_injective _
    (algebraMap_residueField_bijective_of_mem_tangentConePoints hv).injective
  obtain ⟨χ, h⟩ := hv
  exact ⟨χ, fun a ha ↦ ((mem_nilradical.mp ha).map χ).eq_zero, h⟩

/-- A cotangent vector whose degree-one class is nilpotent vanishes at every `k`-point of the
tangent cone. -/
theorem apply_eq_zero_of_mem_tangentConePoints_of_isNilpotent
    (hv : v ∈ tangentConePoints k A) {w : CotangentSpace A}
    (hw : IsNilpotent (ofCotangent (maximalIdeal A) w)) : v w = 0 := by
  obtain ⟨χ, hχ, -, hv⟩ := mem_tangentConePoints_iff_exists_nilradical_le_ker.mp hv
  rw [← hv]
  exact hχ (mem_nilradical.mpr hw)

/-- The tangent cone is stable under scalar multiplication. -/
theorem smul_mem_tangentConePoints (c : k) (hv : v ∈ tangentConePoints k A) :
    c • v ∈ tangentConePoints k A := by
  obtain ⟨f, h, hf⟩ := hv
  -- Compose with the endomorphism of `gr_𝔪 A` that multiplies the degree-`n` part by `c ^ n`.
  let χ : AddChar ℕ A := AddChar.toMonoidHomEquiv.symm (powersHom _ (algebraMap k A c))
  let 𝒜 := DirectSum.summand A (maximalIdeal A).GradedPiece
  let g := TauCeti.GradedAlgebra.rescale 𝒜 χ
  refine ⟨f.comp g.toAlgHom.toRingHom, fun r ↦ ?_, fun w ↦ ?_⟩
  · simpa using h r
  · obtain ⟨a, rfl⟩ := (maximalIdeal A).toCotangent_surjective w
    have hχ : χ 1 = algebraMap k A c := by simp [χ, AddChar.toMonoidHomEquiv_symm_apply]
    simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, AlgHom.toRingHom_eq_coe,
      GradedAlgHom.coe_toAlgHom, LinearMap.smul_apply, ← hf, ofCotangent_toCotangent, mk_apply]
    rw [TauCeti.GradedAlgebra.rescale_of_mem 𝒜 χ (DirectSum.of_mem_summand _ _), hχ,
      Algebra.smul_def, map_mul, h, smul_eq_mul]

variable {B : Type*} [CommRing B] [IsLocalRing B] [Algebra k B]

/-- **Functoriality of the tangent cone.** The map of tangent spaces dual to the map of cotangent
spaces induced by a local homomorphism takes points of the tangent cone to points of the tangent
cone. -/
theorem _root_.AlgHom.dualMap_cotangentSpaceMap_mem_tangentConePoints (φ : A →ₐ[k] B)
    [IsLocalHom φ] {v : Module.Dual k (CotangentSpace B)} (hv : v ∈ tangentConePoints k B) :
    φ.cotangentSpaceMap.dualMap v ∈ tangentConePoints k A := by
  obtain ⟨χ, h, hv⟩ := hv
  refine ⟨χ.comp (map (φ : A →+* B) (maximalIdeal_comap _).ge), fun c ↦ ?_, fun w ↦ ?_⟩
  · rw [RingHom.comp_apply, map_algebraMap, RingHom.coe_coe, AlgHom.commutes, h]
  · obtain ⟨a, rfl⟩ := (maximalIdeal A).toCotangent_surjective w
    rw [LinearMap.dualMap_apply, AlgHom.cotangentSpaceMap_toCotangent, ← hv]
    simp

/-- An isomorphism of local `k`-algebras identifies the points of the tangent cones. -/
theorem _root_.AlgHom.image_dualMap_cotangentSpaceMap_tangentConePoints {φ : A →ₐ[k] B}
    [IsLocalHom φ] (hφ : Function.Bijective φ) :
    φ.cotangentSpaceMap.dualMap '' tangentConePoints k B = tangentConePoints k A := by
  refine Set.Subset.antisymm
    (Set.image_subset_iff.mpr fun _ ↦ φ.dualMap_cotangentSpaceMap_mem_tangentConePoints)
    fun w hw ↦ ?_
  let e := AlgEquiv.ofBijective φ hφ
  refine ⟨_, (e.symm : B →ₐ[k] A).dualMap_cotangentSpaceMap_mem_tangentConePoints hw,
    LinearMap.ext fun a ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (maximalIdeal A).toCotangent_surjective a
  simp [e]

end Functoriality

variable {k A : Type*} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
  {v : Module.Dual k (CotangentSpace A)}

/-! ### The equations of the tangent cone -/

section Equations

variable {σ : Type*} {a : σ → A} (ha : ∀ i, a i ∈ maximalIdeal A)

/-- The presentation `k[Xᵢ] → gr_𝔪 A` sending `Xᵢ` to the degree-one class of `aᵢ ∈ 𝔪`: the map
`Ideal.AssociatedGraded.mvPolynomialHom`, restricted to polynomials with coefficients in `k`. -/
private noncomputable def presentation :
    MvPolynomial σ k →+* (maximalIdeal A).AssociatedGraded :=
  (mvPolynomialHom _ ha : _ →+* _).comp
    (MvPolynomial.map ((Ideal.Quotient.mk (maximalIdeal A)).comp (algebraMap k A)))

private theorem presentation_C (c : k) :
    presentation ha (C c) = algebraMap A _ (algebraMap k A c) := by
  rw [presentation, RingHom.comp_apply, map_C, RingHom.coe_coe, ← algebraMap_eq,
    AlgHom.commutes, RingHom.comp_apply, algebraMap_quotient_mk]

private theorem presentation_X (i : σ) :
    presentation (k := k) ha (X i) = ofCotangent _ (Ideal.toCotangent _ ⟨a i, ha i⟩) := by
  simp [presentation]

/-- The presentation sends a homogeneous polynomial `P` of degree `n` to the degree-`n` class of
`P(a)`, so `P` is an equation of the tangent cone exactly when `P(a) ∈ 𝔪 ^ (n + 1)`. -/
private theorem presentation_eq_zero_iff {n : ℕ} {P : MvPolynomial σ k} (hP : P.IsHomogeneous n) :
    presentation ha P = 0 ↔ aeval a P ∈ maximalIdeal A ^ (n + 1) := by
  have h := mvPolynomialHom_map_of_isHomogeneous ha (hP.map (algebraMap k A))
  rw [MvPolynomial.map_map] at h
  have h' : eval a (P.map (algebraMap k A)) = aeval a P := by rw [eval_map, aeval_def]
  rw [presentation, RingHom.comp_apply, RingHom.coe_coe, h, mk_eq_zero_iff, ← h']

/-- A tangent vector `v` is a point of the tangent cone as soon as evaluation at the coordinates
`v(aᵢ)` kills the kernel of the presentation. -/
private theorem mem_tangentConePoints_of_ker_le
    (hk : Function.Surjective (algebraMap k (ResidueField A)))
    (hspan : maximalIdeal A ≤ Ideal.span (Set.range a))
    (hker : RingHom.ker (presentation (k := k) ha) ≤
      RingHom.ker (eval fun i ↦ v (Ideal.toCotangent _ ⟨a i, ha i⟩))) :
    v ∈ tangentConePoints k A := by
  -- `ResidueField A` is by definition the quotient `A ⧸ 𝔪`, the degree-zero part of `gr_𝔪 A`.
  have hk' : Function.Surjective (algebraMap k (A ⧸ maximalIdeal A)) := hk
  have hsurj : Function.Surjective (presentation (k := k) ha) :=
    (mvPolynomialHom_surjective ha hspan).comp (map_surjective _ hk')
  let χ := (Ideal.Quotient.lift _ _ hker).comp
    (RingHom.quotientKerEquivOfSurjective hsurj).symm.toRingHom
  have hχ (P) : χ (presentation ha P) =
      eval (fun i ↦ v (Ideal.toCotangent _ ⟨a i, ha i⟩)) P := by
    rw [RingHom.comp_apply]
    exact (congrArg _ (RingHom.quotientKerEquivOfSurjective_symm_apply hsurj P)).trans
      (Ideal.Quotient.lift_mk _ _ _)
  have hC (c : k) : χ (algebraMap A _ (algebraMap k A c)) = c := by
    rw [← presentation_C ha, hχ, eval_C]
  refine ⟨χ, hC, fun w ↦ ?_⟩
  have hw : w ∈ Submodule.span (A ⧸ maximalIdeal A)
      (Set.range fun i ↦ Ideal.toCotangent (maximalIdeal A) ⟨a i, ha i⟩) := by
    rw [Ideal.span_range_toCotangent_eq_top (f := fun i ↦ ⟨a i, ha i⟩) (le_antisymm
      (Ideal.span_le.mpr (Set.range_subset_iff.mpr ha)) hspan)]
    exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    rw [← presentation_X (k := k) ha, hχ, eval_X]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul c x _ hx =>
    obtain ⟨c, rfl⟩ := hk' c
    have hcx : algebraMap k (A ⧸ maximalIdeal A) c • x = c • x :=
      algebraMap_smul (ResidueField A) c x
    have hχc : χ (algebraMap (A ⧸ maximalIdeal A) _ (algebraMap k _ c)) = c := by
      rw [← Ideal.Quotient.mk_algebraMap, algebraMap_quotient_mk, hC]
    calc χ (ofCotangent _ (algebraMap k (A ⧸ maximalIdeal A) c • x))
      _ = c * χ (ofCotangent _ x) := by rw [map_smul, Algebra.smul_def, map_mul, hχc]
      _ = v (algebraMap k (A ⧸ maximalIdeal A) c • x) := by rw [hx, hcx, map_smul, smul_eq_mul]

/-- **The equations of the tangent cone.** Let `A` be a local `k`-algebra with residue field `k`
whose maximal ideal `𝔪` is generated by the elements `aᵢ`. A tangent vector `v` is a point of the
tangent cone exactly when its coordinates `v(aᵢ)` are a zero of each homogeneous polynomial `P` over
`k`, of some degree `n`, such that `P(a) ∈ 𝔪 ^ (n + 1)`. -/
theorem mem_tangentConePoints_iff_forall_isHomogeneous
    (hk : Function.Surjective (algebraMap k (ResidueField A)))
    (hspan : maximalIdeal A ≤ Ideal.span (Set.range a)) :
    v ∈ tangentConePoints k A ↔ ∀ (n : ℕ) (P : MvPolynomial σ k), P.IsHomogeneous n →
      aeval a P ∈ maximalIdeal A ^ (n + 1) →
        eval (fun i ↦ v (Ideal.toCotangent _ ⟨a i, ha i⟩)) P = 0 := by
  refine ⟨fun ⟨χ, h, hv⟩ n P hP hmem ↦ ?_,
    fun H ↦ mem_tangentConePoints_of_ker_le ha hk hspan fun P hP ↦ ?_⟩
  · have hχ : χ.comp (presentation ha) = eval fun i ↦ v (Ideal.toCotangent _ ⟨a i, ha i⟩) :=
      MvPolynomial.ringHom_ext (fun c ↦ by rw [RingHom.comp_apply, presentation_C, h, eval_C])
        fun i ↦ by rw [RingHom.comp_apply, presentation_X, hv, eval_X]
    rw [← hχ, RingHom.comp_apply, (presentation_eq_zero_iff ha hP).mpr hmem, map_zero]
  · -- The kernel of the presentation is homogeneous.
    rw [RingHom.mem_ker] at hP ⊢
    rw [← sum_homogeneousComponent P, map_sum]
    refine Finset.sum_eq_zero fun n _ ↦ H n _ (homogeneousComponent_isHomogeneous n P) <|
      (presentation_eq_zero_iff ha (homogeneousComponent_isHomogeneous n P)).mp ?_
    rw [presentation, RingHom.comp_apply, RingHom.coe_coe] at hP ⊢
    rw [map_homogeneousComponent, mvPolynomialHom_homogeneousComponent, hP, DirectSum.zero_apply,
      map_zero]

end Equations

/-- The equation criterion for the family of all elements of the maximal ideal. -/
private theorem mem_tangentConePoints_iff_forall_maximalIdeal
    (hk : Function.Surjective (algebraMap k (ResidueField A))) :
    v ∈ tangentConePoints k A ↔ ∀ (n : ℕ) (P : MvPolynomial (maximalIdeal A) k),
      P.IsHomogeneous n → aeval ((↑) : maximalIdeal A → A) P ∈ maximalIdeal A ^ (n + 1) →
        eval (fun a ↦ v (Ideal.toCotangent _ a)) P = 0 :=
  mem_tangentConePoints_iff_forall_isHomogeneous (fun a ↦ a.property) hk
    (by rw [Subtype.range_coe, Ideal.span_eq])

/-- The vertex of the tangent cone: if `k` is the residue field, the zero vector is a point of the
tangent cone. -/
theorem zero_mem_tangentConePoints (hk : Function.Surjective (algebraMap k (ResidueField A))) :
    0 ∈ tangentConePoints k A := by
  refine (mem_tangentConePoints_iff_forall_maximalIdeal hk).mpr fun n P _ hmem ↦ ?_
  obtain ⟨ρ, hρ⟩ := exists_algHom_ker_eq_maximalIdeal hk
  have h (x) (hx : x ∈ maximalIdeal A) : ρ x = 0 := RingHom.mem_ker.mp (hρ ▸ hx)
  have h0 := h _ (Ideal.pow_le_self n.succ_ne_zero hmem)
  rw [← AlgHom.comp_apply, comp_aeval] at h0
  simpa [h, ← aeval_eq_eval] using h0

/-! ### Derivatives of formal curves -/

open _root_.PowerSeries in
/-- **Derivatives of formal curves lie in the tangent cone.** The derivative of a homomorphism
`φ : A → k⟦X⟧` is a point of the tangent cone of `A`: it is the restriction to degree one of the
point obtained by evaluating the induced map of associated graded rings at one. -/
theorem _root_.AlgHom.curveDerivative_mem_tangentConePoints (φ : A →ₐ[k] k⟦X⟧) :
    φ.curveDerivative ∈ tangentConePoints k A := by
  have h : maximalIdeal A ≤ (Ideal.span {PowerSeries.X}).comap (φ : A →+* k⟦X⟧) := by
    rw [← maximalIdeal_eq_span_X, maximalIdeal_comap]
  refine ⟨(associatedGradedEvalOne k).comp (Ideal.AssociatedGraded.map _ h), fun c ↦ by simp,
    fun w ↦ ?_⟩
  obtain ⟨a, rfl⟩ := (maximalIdeal A).toCotangent_surjective w
  simp [AlgHom.curveDerivative_toCotangent]

end TauCeti.IsLocalRing
