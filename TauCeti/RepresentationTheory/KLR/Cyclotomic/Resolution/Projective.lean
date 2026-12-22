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
public import Mathlib.Algebra.Ring.Regular
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Finite

/-!
# Projectivity of cyclotomic quiver Hecke algebras over smaller ones

Let `R^Λₙ` be the cyclotomic quotient on `n` strands, with finitely many colours. Placing it on
the first `n` of `n + 1` strands makes `R^Λₙ₊₁` a right `R^Λₙ`-module. This file proves
Kang–Kashiwara's Theorem 4.5: this right module is projective
(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.projective_initialBlockModule`), and it is finitely
generated. As a right module over `R^Λₙ = ⊕_ν R^Λ(ν)`, `R^Λₙ₊₁` is the direct sum of the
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

Everything holds over every commutative coefficient ring and for all parameters, including
when the cyclotomic quotients vanish.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, Theorem 4.5, Lemmas 4.17–4.18 and Remark 4.20(i).
-/

public section

noncomputable section

namespace TauCeti.KLR.BlockCyclotomicModule

open Polynomial QuiverHeckeAlgebra MulOpposite
open CyclotomicQuiverHeckeAlgebra
  (isIdempotentElem_mkAlgHom_contentIdempotent isMulCentral_mkAlgHom_contentIdempotent)

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

/-- Cut down to a content `β`, a polynomial killed by the resolution scalar of colour `c`
vanishes. This uses regularity of the fixed-content resolution polynomial. -/
private theorem coeff_mul_contentIdempotent_eq_zero {n : ℕ} (c : I) (β : I →₀ ℕ)
    (hβ : β.degree = n) (r : Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (hr : resolutionPolynomialScalar P Λ n (X ^ Λ c * resolutionParameterPolynomial P n c) *
      r = 0) (d : ℕ) :
    r.coeff d * op (CyclotomicQuiverHeckeAlgebra.mkAlgHom (contentIdempotent β)) = 0 := by
  subst hβ
  let φ := Polynomial.mapRingHom
    (((isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ)
      β).compressAlgHom k (isMulCentral_mkAlgHom_contentIdempotent β)).toRingHom.op)
  have hreg := (isRegular_op.mpr
    (CyclotomicQuiverHeckeAlgebra.isRegular_contentResolutionPolynomial P β Λ c)).left
  have hφ : φ r = 0 := by
    have h := congrArg φ hr
    rw [map_mul, map_zero, coe_mapRingHom, map_resolutionPolynomialScalar] at h
    rw [← (Polynomial.opRingEquiv _).apply_symm_apply (φ r),
      ← (Polynomial.opRingEquiv _).map_zero]
    congr 1
    apply hreg
    dsimp only
    rw [mul_zero, ← (Polynomial.opRingEquiv _).injective.eq_iff, map_mul,
      RingEquiv.apply_symm_apply, map_zero]
    exact h
  have h := congrArg (fun p => (unop (p.coeff d)).val) hφ
  simp only [φ, coe_mapRingHom, coeff_map, RingHom.op_apply_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, IsIdempotentElem.val_compressAlgHom, unop_op, coeff_zero, unop_zero] at h
  rw [← op_unop (r.coeff d), ← op_mul, h]
  simp

/-- The resolution scalar of colour `c` is left regular in `(R^Λₙ)ᵐᵒᵖ[X]`. It is not monic in
general, since its leading coefficient depends on the content, but it becomes monic after
normalization on each content. -/
theorem isLeftRegular_resolutionPolynomialScalar (n : ℕ) (c : I) :
    IsLeftRegular
      (resolutionPolynomialScalar P Λ n (X ^ Λ c * resolutionParameterPolynomial P n c)) := by
  refine isLeftRegular_of_non_zero_divisor _ fun r hr => ?_
  ext d
  rw [coeff_zero, ← mul_one (r.coeff d), ← op_one,
    ← map_one CyclotomicQuiverHeckeAlgebra.mkAlgHom, ← sum_contentIdempotent, map_sum,
    Finset.op_sum, Finset.mul_sum]
  refine Finset.sum_eq_zero fun β hβ => ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hβ
  exact coeff_mul_contentIdempotent_eq_zero P Λ c _ (degree_content i) r hr d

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
  have hi : (fun _ => i 0) = i := funext fun r => congrArg i (Subsingleton.elim _ _)
  set w := disjointBlockRight P Λ 1 n (n + 1) (by omega) (b := 0) (l := 1)
    (by omega) (.inr (by omega)) (e i) v with hw
  have hww : disjointBlockRight P Λ 1 n (n + 1) (by omega) (b := 0) (l := 1)
      (by omega) (.inr (by omega)) (e (fun _ => i 0)) w = w := by
    obtain ⟨x, rfl⟩ := mk_surjective P Λ 1 n (n + 1) (by omega) v
    rw [hw, hi, disjointBlockRight_mk, disjointBlockRight_mk, mul_assoc, ← map_mul,
      (isIdempotentElem_e P 1 i).eq]
  have hdw : resolutionDifferential P Λ n w = 0 := by
    rw [hw, resolutionDifferential_disjointBlockRight, hv, map_zero]
  have hs := resolutionPolynomialScalar_smul_eq_zero_of_resolutionDifferential_eq_zero
    P Λ n (i 0) w hww hdw
  exact (isLeftRegular_resolutionPolynomialScalar P Λ n (i 0)).isSMulRegular_of_projective
    (hs.trans (smul_zero _).symm)

end TauCeti.KLR.BlockCyclotomicModule

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open Polynomial BlockCyclotomicModule

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ)

/-- `R^Λₙ₊₁` as a right `R^Λₙ`-module, the smaller algebra acting through the first `n`
strands. -/
@[instance_reducible]
def initialBlockModule (n : ℕ) :
    Module (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ (CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) :=
  Module.compHom _ (initialBlockMap P Λ n (n + 1) (by omega)).toRingHom.op

/-- In `initialBlockModule`, an element of `R^Λₙ` acts by right multiplication by its placement
on the first `n` strands. -/
@[simp]
theorem initialBlockModule_smul (n : ℕ) (z : (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
    (x : CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) :
    letI := initialBlockModule P Λ n
    z • x = x * initialBlockMap P Λ n (n + 1) (by omega) z.unop :=
  (rfl)

/-- With finitely many colours, `R^Λₙ₊₁` is finitely generated as a right `R^Λₙ`-module,
since it is already finitely generated over the coefficient ring. -/
theorem finite_initialBlockModule (n : ℕ) :
    letI := initialBlockModule P Λ n
    Module.Finite (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ
      (CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) := by
  let _ := initialBlockModule P Λ n
  have : IsScalarTower k (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ
      (CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) :=
    ⟨fun c z x => by
      rw [initialBlockModule_smul, initialBlockModule_smul, MulOpposite.unop_smul, map_smul,
        mul_smul_comm]⟩
  exact Module.Finite.of_restrictScalars_finite k _ _

/-- **Kang–Kashiwara, Theorem 4.5.** With finitely many colours, `R^Λₙ₊₁` is projective as a
right `R^Λₙ`-module, the smaller algebra acting through the first `n` strands; this is the
form summed over all contents and colours. It holds over every commutative ring and for all
parameters. -/
theorem projective_initialBlockModule (n : ℕ) :
    letI := initialBlockModule P Λ n
    Module.Projective (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ
      (CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) := by
  let _ := polynomialModule P Λ 1 n (n + 1) (by omega) (b := 0) (by omega) (.inr (by omega))
  let _ := polynomialModule P Λ 0 n (n + 1) (by omega) (b := n) (by omega) (.inl (by omega))
  let _ := inductionPolynomialModule P Λ n
  let _ := initialBlockModule P Λ n
  have := free_polynomialModule P Λ 1 n (by omega) (b := 0) (by omega) (.inr (by omega))
  have := free_polynomialModule P Λ 0 n (by omega) (b := n) (by omega) (.inl (by omega))
  have := polynomialModule_isScalarTower P Λ 1 n (n + 1) (by omega) (b := 0) (by omega)
    (.inr (by omega))
  have := polynomialModule_isScalarTower P Λ 0 n (n + 1) (by omega) (b := n) (by omega)
    (.inl (by omega))
  have : IsScalarTower (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ
      (Polynomial (CyclotomicQuiverHeckeAlgebra P n Λ)ᵐᵒᵖ)
      (CyclotomicQuiverHeckeAlgebra P (n + 1) Λ) := by
    refine ⟨fun z p x => ?_⟩
    rw [smul_eq_C_mul, mul_smul, inductionPolynomialModule_C_smul,
      initialBlockModule_smul]
  obtain ⟨p, hp, hc, hann⟩ := exists_monic_smul_resolutionCokernel_eq_zero P Λ n
  refine LinearMap.projective_of_monic_annihilator (resolutionDifferentialPolynomial P Λ n)
    (toCyclotomicPolynomial P Λ n) ?_ (toCyclotomicPolynomial_surjective P Λ n)
    (LinearMap.exact_iff.mpr (range_resolutionDifferentialPolynomial P Λ n).symm) hp hc
    fun x => ?_
  · intro x y hxy
    rw [resolutionDifferentialPolynomial_apply, resolutionDifferentialPolynomial_apply] at hxy
    exact injective_resolutionDifferential P Λ n hxy
  · rw [← (resolutionCokernelEquiv P Λ n).apply_symm_apply x, ← map_smul, hann, map_zero]

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
