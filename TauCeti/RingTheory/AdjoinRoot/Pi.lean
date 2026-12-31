/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.IsAdjoinRoot
public import TauCeti.LinearAlgebra.Eigenspace.Action
import TauCeti.Algebra.Polynomial.Eval.Pi
import TauCeti.RingTheory.AdjoinRoot.Basic
import TauCeti.RingTheory.Ideal.Quotient.Pi

/-!
# Splitting `AdjoinRoot` over a finite product

Let `W` be an algebra over a commutative ring `Z`, let `Q` be a polynomial over `W`, and let
`B = W[X] ⧸ (Q)`. Suppose that over a `Z`-algebra `R` the algebra `W` splits: a finite family of
maps `ψ i : W → R` induces an isomorphism of `R ⊗[Z] W` with the product of copies of `R`. Then
`R ⊗[Z] B` is the product of the rings `R[X] ⧸ (ψ i Q)`.

The main case is the ring of integers `B` of a finite extension `F` of a nonarchimedean local field
with ring of integers `Z`: there `W` is the ring of integers of the maximal unramified subextension,
`Q` is the minimal polynomial over `W` of a uniformizer of `F`, and the `ψ i` are the embeddings of
`W` in a ring of integers `R` which is large enough.

Let the product of the rings `R[X] ⧸ (p i)`, for polynomials `p i`, act on a module `L`. If the maps
`ψ i` split `W`, then `L` is the direct sum of its components, on which `W` acts through the `ψ i`:
these are the eigenspaces `RingHom.actionEigenspace` of the action of `W` at the maps `ψ i`. The
action of the factor `R[X] ⧸ (p i)` is described on the component of `ψ i` by polynomials in the
operator which the family of roots gives.

## Main definitions

* `AdjoinRoot.piAlgEquiv`: `AdjoinRoot p` for a polynomial `p` over a finite product of rings.
* `IsAdjoinRoot.toPiAdjoinRoot`: the map from `B` to the product of the rings `R[X] ⧸ (ψ i Q)`.
* `IsAdjoinRoot.tensorAlgEquivPi`: the isomorphism of `R ⊗[Z] B` with this product which it induces,
  if `W` splits over `R`.

## Main results

* `AlgHom.apply_mul_eq_zero_and_exteriorPower_map_eq_zero_iff_single`: for the action of any product
  of rings, the conditions `u v = 0` and `⋀ ^ k u = 0` in terms of the components of `u` and `v`, if
  `v` is `1` outside one index.
* `AlgHom.apply_single_mk_eq_zero_iff` and
  `AlgHom.exteriorPower_map_apply_single_mk_eq_zero_iff`: the action of the class of a polynomial in
  one factor `R[X] ⧸ (p i)`, or its exterior power, is zero if and only if this holds for the
  polynomial in the operator given by the family of roots, on the component of `ψ i`.
-/

public section

open Polynomial TensorProduct

namespace AdjoinRoot

section Pi

variable (R : Type*) {ι : Type*} [CommRing R] [Finite ι] {S : ι → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra R (S i)]

omit [∀ i, Algebra R (S i)] in
private theorem span_eq_map_piEquiv (p : (∀ i, S i)[X]) :
    Ideal.span {fun i ↦ p.map (Pi.evalRingHom S i)} =
      (Ideal.span {p}).map (piEquiv S : (∀ i, S i)[X] →+* ∀ i, (S i)[X]) := by
  rw [Ideal.map_span, Set.image_singleton, RingHom.coe_coe]
  exact congrArg (Ideal.span {·}) (funext fun i ↦ (Polynomial.piEquiv_apply S p i).symm)

-- by definition, `AdjoinRoot p` is the quotient by `Ideal.span {p}`
private noncomputable def piRingEquiv (p : (∀ i, S i)[X]) :
    AdjoinRoot p ≃+* ∀ i, AdjoinRoot (p.map (Pi.evalRingHom S i)) :=
  (Ideal.quotientEquiv _ _ (piEquiv S) (span_eq_map_piEquiv p)).trans
    (Ideal.quotientSpanSingletonPiEquiv fun i ↦ p.map (Pi.evalRingHom S i))

private theorem piRingEquiv_mk (p f : (∀ i, S i)[X]) (i : ι) :
    piRingEquiv p (mk p f) i = mk _ (f.map (Pi.evalRingHom S i)) :=
  -- by definition, `mk p` is the quotient map
  (congr_fun ((congrArg _ (Ideal.quotientEquiv_mk _ _ _ (span_eq_map_piEquiv p) f)).trans
    (Ideal.quotientSpanSingletonPiEquiv_mk _ _)) i).trans
      (congrArg (mk _) (Polynomial.piEquiv_apply S f i))

/-- **`AdjoinRoot` over a finite product of rings.** For a polynomial `p` over a finite product of
rings `S i` with components `p i`, the ring `(∏ S i)[X] ⧸ (p)` is the product of the rings
`(S i)[X] ⧸ (p i)`. -/
noncomputable def piAlgEquiv (p : (∀ i, S i)[X]) :
    AdjoinRoot p ≃ₐ[R] ∀ i, AdjoinRoot (p.map (Pi.evalRingHom S i)) :=
  .ofCommutes (piRingEquiv p) fun r ↦ by
    ext i
    simp [AdjoinRoot.algebraMap_eq', ← mk_C, piRingEquiv_mk, -algebraMap_smul]

/-- `AdjoinRoot.piAlgEquiv` sends the class of `f` to the classes of its components. -/
@[simp]
theorem piAlgEquiv_mk (p f : (∀ i, S i)[X]) (i : ι) :
    piAlgEquiv R p (mk p f) i = mk _ (f.map (Pi.evalRingHom S i)) := by
  rw [piAlgEquiv, AlgEquiv.ofCommutes_apply, piRingEquiv_mk]

/-- `AdjoinRoot.piAlgEquiv` sends a constant to the family of its components. -/
@[simp]
theorem piAlgEquiv_of (p : (∀ i, S i)[X]) (s : ∀ i, S i) (i : ι) :
    piAlgEquiv R p (of p s) i = of _ (s i) := by
  simp [← mk_C]

/-- `AdjoinRoot.piAlgEquiv` sends the root to the family of roots. -/
@[simp]
theorem piAlgEquiv_root (p : (∀ i, S i)[X]) (i : ι) : piAlgEquiv R p (root p) i = root _ := by
  simp [← mk_X]

end Pi

end AdjoinRoot

namespace IsAdjoinRoot

open AdjoinRoot

variable {Z W B R ι : Type*} [CommRing Z] [CommRing W] [Algebra Z W] [CommRing B] [Algebra W B]
  [Algebra Z B] [IsScalarTower Z W B] [CommRing R] [Algebra Z R] {Q : W[X]}
  (hB : IsAdjoinRoot B Q) (ψ : ι → W →ₐ[Z] R)

omit [Algebra Z W] [Algebra Z B] [IsScalarTower Z W B] in
/-- The inverse of `IsAdjoinRoot.adjoinRootAlgEquiv` sends the image of a polynomial to its
class. -/
@[simp]
theorem adjoinRootAlgEquiv_symm_map (f : W[X]) :
    hB.adjoinRootAlgEquiv.symm (hB.map f) = AdjoinRoot.mk Q f := by
  rw [AlgEquiv.symm_apply_eq, adjoinRootAlgEquiv_apply_mk]

/-- For `B = W[X] ⧸ (Q)` and a family of maps `ψ i : W → R`, the map from `B` to the product of the
rings `R[X] ⧸ (ψ i Q)` which applies `ψ i` to the coefficients of polynomials. -/
noncomputable def toPiAdjoinRoot : B →ₐ[Z] ∀ i, AdjoinRoot (Q.map (ψ i : W →+* R)) :=
  (AlgHom.pi fun i ↦ mapAlgHom (ψ i) Q _ dvd_rfl).comp
    (hB.adjoinRootAlgEquiv.symm.restrictScalars Z).toAlgHom

/-- `IsAdjoinRoot.toPiAdjoinRoot` applies the maps `ψ i` to the coefficients of a polynomial. -/
@[simp]
theorem toPiAdjoinRoot_map (f : W[X]) (i : ι) :
    hB.toPiAdjoinRoot ψ (hB.map f) i = AdjoinRoot.mk _ (f.map (ψ i : W →+* R)) := by
  simp [toPiAdjoinRoot]

/-- `IsAdjoinRoot.toPiAdjoinRoot` sends the root to the family of roots. -/
@[simp]
theorem toPiAdjoinRoot_root (i : ι) : hB.toPiAdjoinRoot ψ hB.root i = AdjoinRoot.root _ := by
  simpa using hB.toPiAdjoinRoot_map ψ X i

/-- On `W` the map `IsAdjoinRoot.toPiAdjoinRoot` is the family of the maps `ψ i`. -/
@[simp]
theorem toPiAdjoinRoot_algebraMap (w : W) (i : ι) :
    hB.toPiAdjoinRoot ψ (algebraMap W B w) i = AdjoinRoot.of _ (ψ i w) := by
  have h := hB.toPiAdjoinRoot_map ψ (C w) i
  rwa [← hB.algebraMap_apply, Polynomial.map_C, mk_C] at h

variable {ψ} [Finite ι]

/-- **Base change of `W[X] ⧸ (Q)` when `W` splits.** Let the maps `ψ i : W → R`, for `i` in a finite
type `ι`, be such that `R ⊗[Z] W → (ι → R)`, `r ⊗ w ↦ (r ψ i w)ᵢ`, is bijective. Then for
`B = W[X] ⧸ (Q)` the ring `R ⊗[Z] B` is the product of the rings `R[X] ⧸ (ψ i Q)`. -/
theorem bijective_productLeftAlgHom_toPiAdjoinRoot
    (hψ : Function.Bijective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId R (ι → R))
      (AlgHom.pi ψ))) :
    Function.Bijective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId R _)
      (hB.toPiAdjoinRoot ψ)) := by
  obtain ⟨e, he⟩ : ∃ e : R ⊗[Z] W ≃ₐ[R] (ι → R), ∀ w i, e (1 ⊗ₜ w) i = ψ i w :=
    ⟨.ofBijective _ hψ, fun w i ↦ by simp⟩
  -- the images of `Q` over `R ⊗ W` and over `ι → R`
  obtain ⟨q, hq⟩ : ∃ q,
      Q.map (Algebra.TensorProduct.includeRight : W →ₐ[Z] R ⊗[Z] W).toRingHom = q := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, q.map (e : R ⊗[Z] W →+* (ι → R)) = p := ⟨_, rfl⟩
  have hpQ (i : ι) : p.map (Pi.evalRingHom (fun _ ↦ R) i) = Q.map (ψ i : W →+* R) := by
    rw [← hp, ← hq, Polynomial.map_map, Polynomial.map_map]
    congr 1
    ext w
    simp [he]
  let E : R ⊗[Z] B ≃ₐ[R] ∀ i, AdjoinRoot (Q.map (ψ i : W →+* R)) :=
    (Algebra.TensorProduct.congr .refl (hB.adjoinRootAlgEquiv.symm.restrictScalars Z)).trans <|
    (tensorAlgEquiv Q q hq).trans <| (mapAlgEquiv e q p (.of_eq hp)).trans <|
    (piAlgEquiv R p).trans <| .piCongrRight fun i ↦ algEquivOfEq R _ _ (hpQ i)
  have hE (i : ι) : (Pi.evalRingHom (fun i ↦ AdjoinRoot (Q.map (ψ i : W →+* R))) i).comp
      (((E : R ⊗[Z] B →+* _).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[Z] R ⊗[Z] B).toRingHom).comp hB.map.toRingHom) =
      (AdjoinRoot.mk (Q.map (ψ i : W →+* R))).comp (mapRingHom (ψ i : W →+* R)) := by
    refine Polynomial.ringHom_ext (fun w ↦ ?_) ?_
    · simp [E, he, coe_algEquivOfEq]
    · simp [E, coe_algEquivOfEq]
  convert E.bijective
  ext x i
  induction x with
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul r b =>
    obtain ⟨f, rfl⟩ := hB.map_surjective b
    have hr : r ⊗ₜ[Z] hB.map f = r • (1 ⊗ₜ[Z] hB.map f) := by simp [smul_tmul']
    have := congr($(hE i) f)
    rw [hr, map_smul, map_smul, Pi.smul_apply, Pi.smul_apply]
    congr 1
    refine Eq.trans ?_ this.symm
    simp

/-- For `B = W[X] ⧸ (Q)` and maps `ψ i : W → R` which split `W` over `R`, the isomorphism of
`R ⊗[Z] B` with the product of the rings `R[X] ⧸ (ψ i Q)`. -/
noncomputable def tensorAlgEquivPi
    (hψ : Function.Bijective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId R (ι → R))
      (AlgHom.pi ψ))) :
    R ⊗[Z] B ≃ₐ[R] ∀ i, AdjoinRoot (Q.map (ψ i : W →+* R)) :=
  .ofBijective _ (hB.bijective_productLeftAlgHom_toPiAdjoinRoot hψ)

/-- `IsAdjoinRoot.tensorAlgEquivPi` is `r ⊗ x ↦ r • toPiAdjoinRoot ψ x`. -/
@[simp]
theorem tensorAlgEquivPi_tmul
    (hψ : Function.Bijective (Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId R (ι → R))
      (AlgHom.pi ψ))) (r : R) (x : B) :
    hB.tensorAlgEquivPi hψ (r ⊗ₜ x) = r • hB.toPiAdjoinRoot ψ x := by
  simp [tensorAlgEquivPi, Algebra.smul_def, Algebra.ofId_apply]

end IsAdjoinRoot

section Product

variable {R ι : Type*} [CommSemiring R] [_root_.Finite ι] [DecidableEq ι] {i₀ : ι}
  {S : ι → Type*} [∀ i, Semiring (S i)] [∀ i, Algebra R (S i)] {A L : Type*} [CommRing A]
  [Algebra R A] [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]

/-- **Eisenstein conditions over a product of rings.** Let a product of rings `S i` act on a
module `L` over an `R`-algebra `A`, and let `v` be a family with `v i = 1` for `i ≠ i₀`. Then `u v`
and `⋀ ^ k u` act as zero on `L` if and only if the same holds for the components of `u v` and of
`u` at `i₀`, and the component of `u` at every other index acts as zero. -/
theorem AlgHom.apply_mul_eq_zero_and_exteriorPower_map_eq_zero_iff_single
    (ρ : (∀ i, S i) →ₐ[R] Module.End A L) (u : ∀ i, S i) {v : ∀ i, S i} (hv : ∀ i ≠ i₀, v i = 1)
    (k : ℕ) :
    (ρ (u * v) = 0 ∧ exteriorPower.map k (ρ u) = 0) ↔
      (∀ i ≠ i₀, ρ (Pi.single i (u i)) = 0) ∧ ρ (Pi.single i₀ (u i₀ * v i₀)) = 0 ∧
        exteriorPower.map k (ρ (Pi.single i₀ (u i₀))) = 0 := by
  have := Fintype.ofFinite ι
  have hsum (y : ∀ i, S i) : ρ y = ∑ i, ρ (Pi.single i (y i)) := by
    rw [← map_sum, Finset.univ_sum_single]
  -- the condition `ρ y = 0` can be tested on the components of `y`
  have hcomp (y : ∀ i, S i) : ρ y = 0 ↔ ∀ i, ρ (Pi.single i (y i)) = 0 := by
    refine ⟨fun H i ↦ ?_, fun H ↦ by rw [hsum]; exact Finset.sum_eq_zero fun i _ ↦ H i⟩
    rw [show Pi.single i (y i) = y * Pi.single i 1 by rw [← Pi.single_mul_right, mul_one],
      map_mul, H, zero_mul]
  have hsplit : (∀ i, ρ (Pi.single i ((u * v) i)) = 0) ↔
      (∀ i ≠ i₀, ρ (Pi.single i (u i)) = 0) ∧ ρ (Pi.single i₀ (u i₀ * v i₀)) = 0 := by
    refine ⟨fun H ↦ ⟨fun i hi ↦ by simpa [hv i hi] using H i, H i₀⟩, fun H i ↦ ?_⟩
    obtain rfl | hi := eq_or_ne i i₀
    exacts [H.2, by simpa [hv i hi] using H.1 i hi]
  rw [hcomp, hsplit, and_assoc]
  refine and_congr_right fun H ↦ ?_
  rw [hsum u, Finset.sum_eq_single i₀ (fun i _ hi ↦ H i hi) (by simp)]

end Product

namespace AlgHom

open LinearMap

variable {W R A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
  [CommRing R] [Algebra R A] {Z ι : Type*} [CommSemiring Z] [CommSemiring W] [Algebra Z W]
  [Algebra Z R] [DecidableEq ι] [Module R L] [IsScalarTower R A L] {ψ : ι → W →ₐ[Z] R}
  {p : ι → R[X]}
  (ρ : (∀ i, AdjoinRoot (p i)) →ₐ[R] Module.End A L) {θ : W →+* Module.End A L}
  (hθ : ∀ w, θ w = ρ fun j ↦ .of (p j) (ψ j w))

include hθ

/-- Let `W` act on `L` by `θ`, through its images `(ψ j w)ⱼ` in the product of the rings
`R[X] ⧸ (p j)`. The idempotent of the factor `i` maps `L` to the component of `ψ i`. -/
theorem apply_single_one_mem_actionEigenspace (i : ι) (l : L) :
    ρ (Pi.single i 1) l ∈ θ.actionEigenspace ((algebraMap R A).comp (ψ i : W →+* R)) := by
  rw [RingHom.mem_actionEigenspace]
  intro w
  rw [hθ, RingHom.comp_apply, RingHom.coe_coe, ← mul_apply_eq_comp, ← map_mul, algebraMap_smul,
    ← LinearMap.smul_apply, ← map_smul]
  congr 2
  ext j
  obtain rfl | hj := eq_or_ne j i <;> simp [Algebra.smul_def, *]

section Split

variable (hψ : Function.Surjective (Algebra.TensorProduct.productLeftAlgHom
  (Algebra.ofId R (ι → R)) (AlgHom.pi ψ))) {i : ι}

include hψ

/-- If the `ψ i` split `W`, then the idempotent of the factor `i` is the identity on the component
of `ψ i`. -/
theorem apply_single_one_eq_self_of_mem_actionEigenspace {l : L}
    (hl : l ∈ θ.actionEigenspace ((algebraMap R A).comp (ψ i : W →+* R))) :
    ρ (Pi.single i 1) l = l := by
  rw [RingHom.mem_actionEigenspace] at hl
  set φ := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId R (ι → R)) (AlgHom.pi ψ)
  -- a tensor acts on the component through the coordinate `i` of its image in `ι → R`
  have key (t : R ⊗[Z] W) : ρ (fun j ↦ .of (p j) (φ t j)) l = φ t i • l := by
    induction t with
    | add x y hx hy =>
      rw [map_add, Pi.add_apply, add_smul, ← hx, ← hy, ← LinearMap.add_apply, ← map_add ρ]
      congr 2
      ext j
      simp
    | tmul r w =>
      have h : (fun j ↦ .of (p j) (φ (r ⊗ₜ w) j)) = r • fun j ↦ AdjoinRoot.of (p j) (ψ j w) := by
        ext j
        simp [φ, Algebra.smul_def, Algebra.ofId_apply]
      rw [h, map_smul, LinearMap.smul_apply, ← hθ, hl, RingHom.comp_apply, RingHom.coe_coe,
        algebraMap_smul, smul_smul]
      simp [φ, Algebra.ofId_apply]
  obtain ⟨t, ht⟩ := hψ (Pi.single i 1)
  have := key t
  rw [ht, Pi.single_eq_same, one_smul] at this
  refine (congrArg (ρ · l) (funext fun j ↦ ?_)).trans this
  obtain rfl | hj := eq_or_ne j i <;> simp [*]

/-- On the component of `ψ i`, the class of `f` in the factor `R[X] ⧸ (p i)` acts as the polynomial
`f` in the operator given by the family of roots. -/
theorem apply_single_mk_eq_aeval_of_mem_actionEigenspace {l : L}
    (hl : l ∈ θ.actionEigenspace ((algebraMap R A).comp (ψ i : W →+* R))) (f : R[X]) :
    ρ (Pi.single i (.mk (p i) f)) l = aeval (ρ fun j ↦ .root (p j)) f l := by
  rw [aeval_algHom_apply]
  conv_rhs => rw [← apply_single_one_eq_self_of_mem_actionEigenspace ρ hθ hψ hl]
  rw [← mul_apply_eq_comp, ← map_mul]
  congr 2
  ext j
  obtain rfl | hj := eq_or_ne j i
  · have := aeval_algHom_apply (Pi.evalAlgHom R (fun j ↦ AdjoinRoot (p j)) j)
      (fun j ↦ .root (p j)) f
    simpa [AdjoinRoot.aeval_eq] using this
  · simp [hj]

/-- The class of `f` in the factor `R[X] ⧸ (p i)` acts as zero on `L` if and only if the polynomial
`f` in the operator given by the family of roots is zero on the component of `ψ i`. -/
theorem apply_single_mk_eq_zero_iff (f : R[X]) :
    ρ (Pi.single i (.mk (p i) f)) = 0 ↔
      ∀ l ∈ θ.actionEigenspace ((algebraMap R A).comp (ψ i : W →+* R)),
        aeval (ρ fun j ↦ .root (p j)) f l = 0 := by
  refine ⟨fun H l hl ↦ ?_, fun H ↦ LinearMap.ext fun l ↦ ?_⟩
  · rw [← apply_single_mk_eq_aeval_of_mem_actionEigenspace ρ hθ hψ hl, H, LinearMap.zero_apply]
  · rw [← mul_one (AdjoinRoot.mk (p i) f), Pi.single_mul, map_mul, mul_apply_eq_comp,
      apply_single_mk_eq_aeval_of_mem_actionEigenspace ρ hθ hψ
        (apply_single_one_mem_actionEigenspace ρ hθ i l),
      H _ (apply_single_one_mem_actionEigenspace ρ hθ i l), LinearMap.zero_apply]

/-- The exterior power `⋀ ^ k` of the action of the class of `f` in the factor `R[X] ⧸ (p i)`
vanishes on `L` if and only if `⋀ ^ k` of the polynomial `f` in the operator given by the family of
roots, restricted to the component of `ψ i`, vanishes. -/
theorem exteriorPower_map_apply_single_mk_eq_zero_iff (f : R[X]) (k : ℕ) :
    exteriorPower.map k (ρ (Pi.single i (.mk (p i) f))) = 0 ↔
      exteriorPower.map k (aeval (ρ fun j ↦ .root (p j)) f ∘ₗ
        (θ.actionEigenspace ((algebraMap R A).comp (ψ i : W →+* R))).subtype) = 0 := by
  have hmem := apply_single_one_mem_actionEigenspace ρ hθ i
  have h₁ : aeval (ρ fun j ↦ .root (p j)) f ∘ₗ
      (θ.actionEigenspace ((algebraMap R A).comp (ψ i : W →+* R))).subtype =
        ρ (Pi.single i (.mk (p i) f)) ∘ₗ Submodule.subtype _ :=
    LinearMap.ext fun l ↦
      (apply_single_mk_eq_aeval_of_mem_actionEigenspace ρ hθ hψ l.property f).symm
  have h₂ : ρ (Pi.single i (.mk (p i) f)) = (aeval (ρ fun j ↦ .root (p j)) f ∘ₗ
      Submodule.subtype _) ∘ₗ (ρ (Pi.single i 1)).codRestrict _ hmem := by
    ext l
    rw [h₁, LinearMap.comp_assoc, LinearMap.subtype_comp_codRestrict, ← Module.End.mul_eq_comp,
      ← map_mul, ← Pi.single_mul, mul_one]
  constructor <;> intro H
  · rw [h₁, exteriorPower.map_comp, H, LinearMap.zero_comp]
  · rw [h₂, exteriorPower.map_comp, H, LinearMap.zero_comp]

end Split

end AlgHom
