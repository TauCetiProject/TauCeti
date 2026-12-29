/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Free
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Cokernel
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Resolution.Scalar.Action
public import TauCeti.RingTheory.Polynomial.Projective
public import TauCeti.Algebra.Module.Projective.Regular
public import TauCeti.RingTheory.Idempotents.Corner.Projective

/-!
# Projectivity of cyclotomic quiver Hecke algebras over smaller ones

Let `R^Λₙ` be the cyclotomic quotient on `n` strands, with finitely many colours. Placing it on
the first `n` of `n + 1` strands makes `R^Λₙ₊₁` a right `R^Λₙ`-module. This file proves
Kang–Kashiwara's Theorem 4.5: this right module is projective
(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.projective_initialBlockModule`). Finite generation is
proved in `TauCeti.RepresentationTheory.KLR.Cyclotomic.Concatenation.Finite`.
As a right module over `R^Λₙ = ⊕_ν R^Λ(ν)`, `R^Λₙ₊₁` is the direct sum of the
modules `R^Λ(ν + αᵢ)e(ν, i)` over contents `ν` of height `n` and colours `i`, so this is the
summed form of the projectivity of each `R^Λ(ν + αᵢ)e(ν, i)` over `R^Λ(ν)`.

The proof follows Kang–Kashiwara §4.3. The presentation `K₁ → K₀ → R^Λₙ₊₁` of the cyclotomic
algebra by partial cyclotomic quotients consists of free modules over `(R^Λₙ)ᵐᵒᵖ[X]`, the
variable acting by the extra dot (`TauCeti.KLR.BlockCyclotomicModule.free_polynomialModule`).
Its cokernel is killed by a central monic polynomial. So it remains to prove that the
differential `K₁ → K₀` is injective
(`TauCeti.KLR.BlockCyclotomicModule.injective_resolutionDifferential`, Kang–Kashiwara
Lemma 4.17), after which `LinearMap.projective_of_monic_annihilator` applies.

For injectivity, on the summand of `K₁` where the extra strand has colour `c`, the
differential followed by the reverse map is the action of a polynomial scalar
`resolutionPolynomialScalar P Λ n (X ^ Λ c * resolutionParameterPolynomial P n c)`. Cut down to
each content of `R^Λₙ`, this scalar is a regular element; hence it is left regular in
`(R^Λₙ)ᵐᵒᵖ[X]` (`TauCeti.KLR.BlockCyclotomicModule.isLeftRegular_resolutionPolynomialScalar`)
and acts injectively on the free module `K₁`.

Composing these steps, `R^Λₘ` is projective as a right `R^Λₙ`-module for every `n ≤ m`
(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.projective_initialBlockModule_of_le`). Starting from
`R^Λ₀ = k`, it follows that `R^Λₙ` is a projective `k`-module (Kang–Kashiwara Remark 4.20(ii)),
and so is every fixed-content quotient `R^Λ(ν)`, a corner of it.

Everything holds over every commutative coefficient ring and for all parameters, including
when the cyclotomic quotients vanish.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Theorem 4.5, Lemmas 4.17–4.18 and Remark 4.20.
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open _root_.Polynomial QuiverHeckeAlgebra

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

/-- The extra-strand colour idempotents decompose the identity of the terminal-block partial
quotient. -/
private theorem sum_disjointBlockRight_e (n : ℕ)
    (v : BlockCyclotomicModule P Λ 1 n (n + 1) (by omega)) :
    ∑ i : Fin 1 → I, disjointBlockRight P Λ 1 n (n + 1) (by omega) (b := 0) (l := 1)
      (by omega) (.inr (by omega)) (e i) v = v := by
  obtain ⟨x, rfl⟩ := mk_surjective P Λ 1 n (n + 1) (by omega) v
  simp only [disjointBlockRight_mk, ← map_sum, ← Finset.mul_sum, sum_e, map_one, mul_one]

/-- **Kang–Kashiwara, Lemma 4.17.** The differential of the cyclotomic induction presentation
is injective. -/
theorem injective_resolutionDifferential (n : ℕ) :
    Function.Injective (resolutionDifferential P Λ n) := by
  let _ := polynomialModule P Λ 1 n (n + 1) (by omega) (b := 0) (by omega) (.inr (by omega))
  have := free_polynomialModule P Λ 1 n (by omega) (b := 0) (by omega) (.inr (by omega))
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  rw [← sum_disjointBlockRight_e P Λ n v]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : (fun _ : Fin 1 => i 0) = i := (eq_const_of_subsingleton i 0).symm
  have h := resolutionIntertwinerMap_resolutionDifferential_disjointBlockRight P Λ n (i 0) v
  rw [hi, resolutionDifferential_disjointBlockRight, hv, map_zero, map_zero] at h
  apply (isLeftRegular_resolutionPolynomialScalar P Λ n (i 0)).isSMulRegular_of_projective
    |>.right_eq_zero_of_smul
  rw [polynomialModule_smul]
  exact h.symm

end TauCeti.KLR.BlockCyclotomicModule

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open _root_.Polynomial BlockCyclotomicModule

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

/-- **Kang–Kashiwara, Theorem 4.5.** With finitely many colours, `R^Λₙ₊₁` is projective as a
right `R^Λₙ`-module, the smaller algebra acting through the first `n` strands; this is the
form summed over all contents and colours. It holds over every commutative ring and for all
parameters. -/
theorem projective_initialBlockModule (n : ℕ) :
    letI := initialBlockModule P Λ n (n + 1) (by omega)
    Module.Projective (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ
      (CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) := by
  let _ := polynomialModule P Λ 1 n (n + 1) (by omega) (b := 0) (by omega) (.inr (by omega))
  let _ := polynomialModule P Λ 0 n (n + 1) (by omega) (b := n) (by omega) (.inl (by omega))
  let _ := inductionPolynomialModule P Λ n
  let _ := initialBlockModule P Λ n (n + 1) (by omega)
  have := free_polynomialModule P Λ 1 n (by omega) (b := 0) (by omega) (.inr (by omega))
  have := free_polynomialModule P Λ 0 n (by omega) (b := n) (by omega) (.inl (by omega))
  have := polynomialModule_isScalarTower P Λ 1 n (n + 1) (by omega) (b := 0) (by omega)
    (.inr (by omega))
  have := polynomialModule_isScalarTower P Λ 0 n (n + 1) (by omega) (b := n) (by omega)
    (.inl (by omega))
  have := inductionPolynomialModule_isScalarTower P Λ n
  obtain ⟨p, hp, hc, hann⟩ := exists_monic_smul_resolutionCokernel_eq_zero P Λ n
  refine LinearMap.projective_of_monic_annihilator (resolutionDifferentialPolynomial P Λ n)
    (toCyclotomicPolynomial P Λ n) ?_ (toCyclotomicPolynomial_surjective P Λ n)
    (LinearMap.exact_iff.mpr (range_resolutionDifferentialPolynomial P Λ n).symm) hp hc
    fun x => ?_
  · intro x y hxy
    rw [resolutionDifferentialPolynomial_apply, resolutionDifferentialPolynomial_apply] at hxy
    exact injective_resolutionDifferential P Λ n hxy
  · rw [← (resolutionCokernelEquiv P Λ n).apply_symm_apply x, ← map_smul, hann, map_zero]

/-- **Kang–Kashiwara, Theorem 4.5, iterated.** With finitely many colours, for `n ≤ m` the
algebra `R^Λₘ` is projective as a right `R^Λₙ`-module, the smaller algebra acting through the
first `n` strands. It holds over every commutative ring and for all parameters. -/
theorem projective_initialBlockModule_of_le {n m : ℕ} (h : n ≤ m) :
    letI := initialBlockModule P Λ n m h
    Module.Projective (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ
      (CyclotomicQuiverHeckeAlgebra P m Λ) := by
  induction m, h using Nat.le_induction with
  | base =>
    let _ := initialBlockModule P Λ n n le_rfl
    exact .of_equiv' ({ MulOpposite.opAddEquiv with
      map_smul' := fun z x => by
        simp [initialBlockModule_smul, MulOpposite.op_mul] } :
        CyclotomicQuiverHeckeAlgebra P n Λ ≃ₗ[(CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ]
          (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ).symm
  | succ m hnm ih =>
    let _ := initialBlockModule P Λ n m hnm
    let _ := initialBlockModule P Λ m (m + 1) (by omega)
    let _ := initialBlockModule P Λ n (m + 1) (by omega)
    have : Module.Projective (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ
        (CyclotomicQuiverHeckeAlgebra P m Λ)ᵐᵒᵖ :=
      .of_equiv' (MulOpposite.opLinearEquiv _)
    have : IsScalarTower (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ
        (CyclotomicQuiverHeckeAlgebra P m Λ)ᵐᵒᵖ (CyclotomicQuiverHeckeAlgebra P m Λ)ᵐᵒᵖ :=
      ⟨fun z x y => MulOpposite.unop_injective (by
        simp [initialBlockModule_smul, mul_assoc])⟩
    have : IsScalarTower (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ
        (CyclotomicQuiverHeckeAlgebra P m Λ)ᵐᵒᵖ (CyclotomicQuiverHeckeAlgebra P (m + 1) Λ) :=
      ⟨fun z x y => by simp [initialBlockModule_smul, mul_assoc]⟩
    have := projective_initialBlockModule P Λ m
    exact .trans _ (CyclotomicQuiverHeckeAlgebra P m Λ)ᵐᵒᵖ _

/-- **Kang–Kashiwara, Remark 4.20(ii).** With finitely many colours, the cyclotomic quotient
`R^Λₙ` is a projective module over the coefficient ring, for every commutative ring and all
parameters. It is finitely generated by the instance of
`TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite`, and every fixed-content quotient `R^Λ(ν)`,
a corner of it, is projective too, by `IsIdempotentElem.projective_corner`. -/
instance (n : ℕ) : Module.Projective k (CyclotomicQuiverHeckeAlgebra P n Λ) := by
  induction n with
  | zero => exact .of_equiv' (zeroStrandAlgEquiv P Λ).toLinearEquiv.symm
  | succ n ih =>
    let _ := initialBlockModule P Λ n (n + 1) (by omega)
    have := initialBlockModule_isScalarTower P Λ n (n + 1) (by omega)
    have := projective_initialBlockModule P Λ n
    have : Module.Projective k (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ :=
      .of_equiv' (MulOpposite.opLinearEquiv k)
    exact .trans k (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ _

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
