/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.IntegralClosure
public import TauCeti.RingTheory.Etale.IndEtale
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing

/-!
# Ind-étale base change commutes with integral closure

Let `S` be an ind-étale `R`-algebra and `B` any `R`-algebra. Then the comparison map
`TensorProduct.toIntegralClosure R S B : S ⊗[R] integralClosure R B → integralClosure S (S ⊗[R] B)`
is bijective. This extends Mathlib's theorem for smooth base change
(`TensorProduct.toIntegralClosure_bijective_of_smooth`, Stacks 0CBF) to filtered colimits of
étale algebras, such as henselizations and strict henselizations. In particular, the integral
closure of a ring in an algebra base changes to the integral closure of its strict henselization
in the base-changed algebra, which is how normalizations of covers are carried to a strictly
henselian base.

## Mathematical overview

Injectivity is flatness of `S`. For surjectivity, let `x = ∑ᵢ sᵢ ⊗ bᵢ` be a root of a monic
polynomial `p` of degree `n` over `S`. In the universal situation over the polynomial ring
`P = R[c₀, …, cₙ₋₁, t₁, …, tᵣ]`, the element `z = ∑ᵢ tᵢ ⊗ bᵢ` of `P ⊗[R] B` and the free monic
polynomial `Q = Xⁿ + ∑ⱼ cⱼ Xʲ` give an element `E = Q(z) = ∑ₗ eₗ ⊗ βₗ` of `P ⊗[R] B`, which maps
to `p(x) = 0` in `S ⊗[R] B` under the specialization `φ : P → S`. As `S` is flat, the equational
criterion makes this vanishing trivial: `φ(eₗ) = ∑ₖ aₗₖ yₖ` for some `yₖ ∈ S` and `aₗₖ ∈ R`
with `∑ₗ aₗₖ βₗ = 0` in `B`. These finitely many polynomial equations over `R` are solved at an
étale stage `D → S` (`TauCeti.Algebra.IndEtale.exists_etale_forall_aeval_eq_zero`), where the
same computation shows that the image of `z` in `D ⊗[R] B` is integral over `D`. By smooth base
change it comes from `D ⊗[R] integralClosure R B`, and mapping to `S` finishes the proof.

## Main results

* `TensorProduct.toIntegralClosure_bijective_of_indEtale`: for an ind-étale `R`-algebra `S`,
  base change to `S` commutes with integral closure.

## References

* [Stacks Project, Lemma 10.147.5](https://stacks.math.columbia.edu/tag/0CBF), the smooth case.
* [Stacks Project, Tag 00HK](https://stacks.math.columbia.edu/tag/00HK), the equational
  criterion of flatness.
-/

public section

open Polynomial
open scoped TensorProduct

universe u

open TauCeti.Algebra (IndEtale)

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] {B : Type*} [CommRing B]
  [Algebra R B]

/-- Base change along `ψ : P → T` carries the value of a polynomial `q` over `P` at an element of
`P ⊗[R] B` to the value of `q.map ψ` at its image in `T ⊗[R] B`. -/
private theorem map_aeval_tensorProduct {P T : Type*} [CommRing P] [Algebra R P] [CommRing T]
    [Algebra R T] (ψ : P →ₐ[R] T) (q : P[X]) (z : P ⊗[R] B) :
    Algebra.TensorProduct.map ψ (AlgHom.id R B) (aeval z q) =
      aeval (Algebra.TensorProduct.map ψ (AlgHom.id R B) z) (q.map (ψ : P →+* T)) := by
  refine map_aeval_eq_aeval_map (ψ := (Algebra.TensorProduct.map ψ (AlgHom.id R B)).toRingHom)
    ?_ q z
  ext a
  simp [Algebra.TensorProduct.algebraMap_apply]

/-- **A vanishing tensor descends to an étale stage.** Let `φ : R[X_ι] → S` specialize finitely many
indeterminates into the ind-étale `R`-algebra `S`, and let `E ∈ R[X_ι] ⊗[R] B` map to zero in
`S ⊗[R] B`. Then `φ` factors through an étale `R`-algebra `D` by a specialization `φD` under which
`E` already maps to zero in `D ⊗[R] B`. -/
private theorem exists_etale_comp_eq_map_eq_zero [IndEtale R S] {ι : Type*} [Finite ι]
    (φ : MvPolynomial ι R →ₐ[R] S) {E : MvPolynomial ι R ⊗[R] B}
    (hE : Algebra.TensorProduct.map φ (AlgHom.id R B) E = 0) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra R D) (_ : Algebra.Etale R D) (g : D →ₐ[R] S)
      (φD : MvPolynomial ι R →ₐ[R] D),
      g.comp φD = φ ∧ Algebra.TensorProduct.map φD (AlgHom.id R B) E = 0 := by
  -- Write `E = ∑ₗ eₗ ⊗ βₗ`. As `S` is flat, the vanishing of `∑ₗ φ(eₗ) ⊗ βₗ` is trivial:
  -- `φ(eₗ) = ∑ⱼ aₗⱼ yⱼ` with `∑ₗ aₗⱼ βₗ = 0`.
  obtain ⟨m, e, β, rfl⟩ := TensorProduct.exists_sum_tmul_eq E
  have hφE : ∑ l, β l ⊗ₜ[R] φ (e l) = 0 := by
    simpa using congrArg (TensorProduct.comm R S B) hE
  obtain ⟨k, a, y, hy, ha⟩ :=
    TensorProduct.vanishesTrivially_of_sum_tmul_eq_zero_of_rTensor_injective R
      (Module.Flat.rTensor_preserves_injective_linearMap _ Subtype.val_injective) hφE
  -- These relations are polynomial equations over `R`, so they hold at an étale stage `D`.
  let F (l : Fin m) : MvPolynomial (ι ⊕ Fin k) R :=
    MvPolynomial.rename Sum.inl (e l) - ∑ j, MvPolynomial.C (a l j) * MvPolynomial.X (Sum.inr j)
  have hF (l : Fin m) {T : Type u} [CommRing T] [Algebra R T] (t : ι ⊕ Fin k → T) :
      MvPolynomial.aeval t (F l) = 0 ↔
        MvPolynomial.aeval (t ∘ Sum.inl) (e l) = ∑ j, a l j • t (Sum.inr j) := by
    simp [F, MvPolynomial.aeval_rename, sub_eq_zero, Algebra.smul_def]
  have hφ : φ = MvPolynomial.aeval fun i ↦ φ (MvPolynomial.X i) := MvPolynomial.aeval_unique φ
  have hyF (l : Fin m) :
      MvPolynomial.aeval (Sum.elim (fun i ↦ φ (MvPolynomial.X i)) y) (F l) = 0 := by
    rw [hF, Sum.elim_comp_inl, ← hφ]
    simpa using hy l
  obtain ⟨D, _, _, _, g, t, hgt, htF⟩ :=
    TauCeti.Algebra.IndEtale.exists_etale_forall_aeval_eq_zero _ F hyF
  refine ⟨D, inferInstance, inferInstance, inferInstance, g, MvPolynomial.aeval (t ∘ Sum.inl),
    ?_, ?_⟩
  · rw [hφ, MvPolynomial.comp_aeval]
    congr 1
    ext i
    simpa using congrFun hgt (Sum.inl i)
  · refine (TensorProduct.comm R D B).injective ?_
    simpa using TensorProduct.sum_tmul_eq_zero_of_vanishesTrivially R
      ⟨k, a, t ∘ Sum.inr, fun l ↦ (hF l t).mp (htF l), ha⟩

/-- **An integral element descends to an étale stage.** If `x ∈ S ⊗[R] B` is integral over the
ind-étale `R`-algebra `S`, then there are an étale `R`-algebra `D` with an `R`-algebra map
`g : D → S` and an element of `D ⊗[R] B`, integral over `D`, which maps to `x`. -/
private theorem exists_etale_map_eq_of_isIntegral [IndEtale R S] {x : S ⊗[R] B}
    (hx : IsIntegral S x) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra R D) (_ : Algebra.Etale R D) (g : D →ₐ[R] S)
      (y : D ⊗[R] B), IsIntegral D y ∧ Algebra.TensorProduct.map g (AlgHom.id R B) y = x := by
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨r, s, b, rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  set n := p.natDegree
  -- The universal situation: the free monic polynomial `Q` of degree `n`, with indeterminate
  -- coefficients, evaluated at `z = ∑ᵢ tᵢ ⊗ bᵢ`, specializes to `p(x) = 0` under `φ`.
  let Q : (MvPolynomial (Fin n ⊕ Fin r) R)[X] :=
    (freeMonic R n).map (MvPolynomial.rename Sum.inl).toRingHom
  let z : MvPolynomial (Fin n ⊕ Fin r) R ⊗[R] B := ∑ i, MvPolynomial.X (Sum.inr i) ⊗ₜ b i
  let φ : MvPolynomial (Fin n ⊕ Fin r) R →ₐ[R] S :=
    MvPolynomial.aeval (Sum.elim (fun i ↦ p.coeff i) s)
  have hQ : Q.map (φ : MvPolynomial (Fin n ⊕ Fin r) R →+* S) = p := by
    conv_rhs => rw [hp.as_sum]
    simp [Q, φ, freeMonic, Polynomial.map_sum, Finset.sum_range, n]
  have hφz : Algebra.TensorProduct.map φ (AlgHom.id R B) z = ∑ i, s i ⊗ₜ b i := by
    simp [z, φ]
  have hE : Algebra.TensorProduct.map φ (AlgHom.id R B) (aeval z Q) = 0 := by
    rw [map_aeval_tensorProduct, hQ, hφz, aeval_def, hpx]
  -- The vanishing of `Q(z)` descends to an étale stage, where the image of `z` is integral.
  obtain ⟨D, _, _, _, g, φD, hgφ, hφD⟩ := exists_etale_comp_eq_map_eq_zero φ hE
  refine ⟨D, inferInstance, inferInstance, inferInstance, g,
    Algebra.TensorProduct.map φD (AlgHom.id R B) z,
    ⟨Q.map φD, ((monic_freeMonic R n).map _).map _, ?_⟩, ?_⟩
  · rw [← aeval_def, ← map_aeval_tensorProduct, hφD]
  · rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, hgφ, AlgHom.comp_id, hφz]

/-- **Ind-étale base change commutes with integral closure.** For an ind-étale `R`-algebra `S`
and any `R`-algebra `B`, the comparison map
`S ⊗[R] integralClosure R B → integralClosure S (S ⊗[R] B)` is bijective. -/
theorem TensorProduct.toIntegralClosure_bijective_of_indEtale [IndEtale R S] :
    Function.Bijective (toIntegralClosure R S B) := by
  refine ⟨toIntegralClosure_injective_of_flat, ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨D, _, _, _, g, y, hy, rfl⟩ := exists_etale_map_eq_of_isIntegral hx
  -- By smooth base change, `y` comes from `D ⊗[R] integralClosure R B`.
  obtain ⟨w, hw⟩ := (toIntegralClosure_bijective_of_smooth (R := R) (S := D) (B := B)).2 ⟨y, hy⟩
  have hw' : (toIntegralClosure R D B w : D ⊗[R] B) = y := congrArg Subtype.val hw
  refine ⟨Algebra.TensorProduct.map g (AlgHom.id R _) w, Subtype.ext ?_⟩
  dsimp only
  rw [← hw']
  clear hw hw'
  induction w with
  | tmul d c => simp [toIntegralClosure]
  | add w₁ w₂ h₁ h₂ => simp only [map_add, Subalgebra.coe_add, h₁, h₂]
