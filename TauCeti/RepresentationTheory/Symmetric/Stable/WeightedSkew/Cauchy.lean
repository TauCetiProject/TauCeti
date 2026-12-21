/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedCauchy
public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedSkew
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Cauchy

/-!
# Skewing the weighted Cauchy kernel

Let `R` be a `ℚ`-algebra, `c, d : ℕ → R` weights with `c(r) d(r) = 1` for all `r ≥ 1`, and
`f ↦ f^⊥_c` the adjoint of multiplication for the weighted Hall inner product
`⟨p_μ, p_ν⟩_c = δ_(μν) z_μ ∏ᵢ c(μᵢ)` (`TauCeti.SymmetricFunction.weightedSkew`). Write
`Kₙ = Kₙ(d)` for the weighted Cauchy element of degree `n`, the tensor dual to `⟨·, ·⟩_c`
(`TauCeti.SymmetricFunction.weightedCauchy`), placed in `Λ_R ⊗ Λ_R`. This file proves that
skewing one tensor factor of `K_(r + n)` by a function `f` of degree `r` gives `Kₙ` with the other
factor multiplied by `f`:

`(id ⊗ f^⊥_c)(K_(r + n)) = (f ⊗ 1) Kₙ`  and  `(f^⊥_c ⊗ id)(K_(r + n)) = (1 ⊗ f) Kₙ`.

For Macdonald's weights `c(r) = (1 - qʳ)/(1 - tʳ)` and `d(r) = (1 - tʳ)/(1 - qʳ)`, with neither `q`
nor `t` a root of unity, `∑ₙ Kₙ` is the kernel `Π(x, y; q, t)`, which is `∑_λ P_λ(x) Q_λ(y)` for
any pair of homogeneous dual bases `(P_λ)`, `(Q_λ)` of the `(q, t)`-scalar product, with `P_λ` and
`Q_λ` of degree `|λ|`. Since
`P_(λ/μ) = Q_μ^⊥ P_λ`, the second identity for `f = Q_μ` reads

`∑_λ P_(λ/μ)(x) Q_λ(y) = Q_μ(y) Π(x, y; q, t)`,

and the first one for `f = P_μ` reads `∑_λ P_λ(x) Q_(λ/μ)(y) = P_μ(x) Π(x, y; q, t)`, both
taken degree by degree. No construction of the Macdonald functions is needed for these
statements.

The proofs reduce to the weight `1`: `Kₙ(d)` is the Cauchy element `Cₙ` with its first factor
scaled by `psumScale d` (`TauCeti.SymmetricFunction.map_lof_weightedCauchy_eq_rTensor`),
`f^⊥_c` is the Hall skewing operator of `psumScale c f`, and the two scalings are inverse.

## Main results

* `TauCeti.SymmetricFunction.lTensor_weightedSkew_map_lof_weightedCauchy`,
  `TauCeti.SymmetricFunction.rTensor_weightedSkew_map_lof_weightedCauchy`: for `f` of degree
  `r`, `(id ⊗ f^⊥_c)(K_(r + n)) = (f ⊗ 1) Kₙ` and `(f^⊥_c ⊗ id)(K_(r + n)) = (1 ⊗ f) Kₙ`.
* `TauCeti.SymmetricFunction.lTensor_macdonaldSkew_map_lof_macdonaldCauchy`,
  `TauCeti.SymmetricFunction.rTensor_macdonaldSkew_map_lof_macdonaldCauchy`: the same for
  Macdonald's kernel and the skewing operators of the `(q, t)`-scalar product.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VI,
  Section 7: the skew functions `P_(λ/μ)`, `Q_(λ/μ)` and the skew form of the Cauchy identity
  for `Π(x, y; q, t)`; Chapter I, Section 5, for the Schur case.

The statements and the shape of the proofs follow the weight `1` case,
`TauCeti.SymmetricFunction.lTensor_skew_map_lof_stableCauchy` and
`TauCeti.SymmetricFunction.rTensor_skew_map_lof_stableCauchy`, from which they are derived.
-/

public section

open DirectSum TensorProduct

namespace TauCeti.SymmetricFunction

/-! ### A general weight -/

section Weighted

variable {R : Type*} [CommRing R] [Algebra ℚ R] {c d : ℕ → R}

/-- **Skewing the second factor of the weighted Cauchy element multiplies the first**: if
`c(r) d(r) = 1` for all `r ≥ 1`, then for `f` of degree `r`,
`(id ⊗ f^⊥_c)(K_(r + n)(d)) = (f ⊗ 1) Kₙ(d)` in `Λ_R ⊗ Λ_R`. -/
theorem lTensor_weightedSkew_map_lof_weightedCauchy (hcd : ∀ r, 0 < r → c r * d r = 1)
    {n r : ℕ} (f : stableSymmetricSubmodule R r) :
    (weightedSkew c (of _ r f)).lTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + n))
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + n))
          (weightedCauchy R d (r + n))) =
      (LinearMap.mulLeft R (of _ r f : SymmetricFunction R)).rTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (weightedCauchy R d n)) := by
  -- `f^⊥_c` is the Hall skewing operator of `g = psumScale c f`, again of degree `r`.
  obtain ⟨g, hg⟩ : ∃ g, psumScale c (of _ r f) = of _ r g :=
    ⟨_, by rw [← psumScale_of_apply, of_eq_same]⟩
  -- The scalings by `c` and by `d` are inverse to each other, so `psumScale d g = f`.
  have hdg : psumScale d (of _ r g) = of _ r f := by
    rw [← hg, psumScale_psumScale, psumScale_congr (c' := fun _ => 1) fun r hr => by
      rw [Pi.mul_apply, mul_comm, hcd r hr], psumScale_one, AlgHom.id_apply]
  have hmul : (psumScale d).toLinearMap ∘ₗ LinearMap.mulLeft R (of _ r g : SymmetricFunction R) =
      LinearMap.mulLeft R (of _ r f : SymmetricFunction R) ∘ₗ (psumScale d).toLinearMap :=
    LinearMap.ext fun x => by simp [hdg]
  calc _ = (psumScale d).toLinearMap.rTensor _ ((skew R (of _ r g)).lTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + n))
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + n)) (stableCauchy R (r + n)))) := by
        -- the scaling of the first factor commutes with the skewing of the second
        rw [map_lof_weightedCauchy_eq_rTensor, weightedSkew_apply, hg, ← LinearMap.comp_apply,
          LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
    _ = ((psumScale d).toLinearMap ∘ₗ
          LinearMap.mulLeft R (of _ r g : SymmetricFunction R)).rTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (stableCauchy R n)) := by
        rw [lTensor_skew_map_lof_stableCauchy, LinearMap.rTensor_comp_apply]
    _ = _ := by rw [hmul, LinearMap.rTensor_comp_apply, map_lof_weightedCauchy_eq_rTensor]

/-- **Skewing the first factor of the weighted Cauchy element multiplies the second**: if
`c(r) d(r) = 1` for all `r ≥ 1`, then for `f` of degree `r`,
`(f^⊥_c ⊗ id)(K_(r + n)(d)) = (1 ⊗ f) Kₙ(d)` in `Λ_R ⊗ Λ_R`. -/
theorem rTensor_weightedSkew_map_lof_weightedCauchy (hcd : ∀ r, 0 < r → c r * d r = 1)
    {n r : ℕ} (f : stableSymmetricSubmodule R r) :
    (weightedSkew c (of _ r f)).rTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + n))
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) (r + n))
          (weightedCauchy R d (r + n))) =
      (LinearMap.mulLeft R (of _ r f : SymmetricFunction R)).lTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) n)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) n) (weightedCauchy R d n)) := by
  -- The weighted Cauchy element is symmetric, so this is the previous statement read through the
  -- swap of the two factors.
  have hcomm (m : ℕ) : TensorProduct.comm R _ _
      (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) m)
        (lof R ℕ (fun i => stableSymmetricSubmodule R i) m) (weightedCauchy R d m)) =
        TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) m)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) m) (weightedCauchy R d m) := by
    rw [← TensorProduct.map_comm, comm_weightedCauchy]
  rw [← hcomm (r + n), LinearMap.rTensor_comm, lTensor_weightedSkew_map_lof_weightedCauchy hcd,
    ← LinearMap.lTensor_comm, hcomm]

end Weighted

/-! ### Macdonald's kernel -/

section Macdonald

variable {F : Type*} [Field F] [CharZero F] {q t : F}

/-- **Skewing the second factor of Macdonald's kernel multiplies the first**: if neither `q` nor `t`
is a root of unity, then for `f` of degree `r`, applying `id ⊗ f^⊥` to the term of degree `r + n`
of `Π(x, y; q, t)` gives `(f ⊗ 1)` times its term of degree `n`, where `f^⊥` is the adjoint of
multiplication by `f` for the `(q, t)`-scalar product. For homogeneous dual bases `P_λ`, `Q_λ`,
with `P_λ` and `Q_λ` of degree `|λ|`, and `f = P_μ` this is
`∑_λ P_λ(x) Q_(λ/μ)(y) = P_μ(x) Π(x, y; q, t)` in each degree. -/
theorem lTensor_macdonaldSkew_map_lof_macdonaldCauchy (hq : ∀ r, 0 < r → q ^ r ≠ 1)
    (ht : ∀ r, 0 < r → t ^ r ≠ 1) {n r : ℕ} (f : stableSymmetricSubmodule F r) :
    (macdonaldSkew q t (of _ r f)).lTensor _
        (TensorProduct.map (lof F ℕ (fun i => stableSymmetricSubmodule F i) (r + n))
          (lof F ℕ (fun i => stableSymmetricSubmodule F i) (r + n))
          (macdonaldCauchy F q t (r + n))) =
      (LinearMap.mulLeft F (of _ r f : SymmetricFunction F)).rTensor _
        (TensorProduct.map (lof F ℕ (fun i => stableSymmetricSubmodule F i) n)
          (lof F ℕ (fun i => stableSymmetricSubmodule F i) n) (macdonaldCauchy F q t n)) := by
  rw [macdonaldSkew_def, macdonaldCauchy_def, macdonaldCauchy_def]
  exact lTensor_weightedSkew_map_lof_weightedCauchy (macdonald_weight_mul_weight hq ht) f

/-- **Skewing the first factor of Macdonald's kernel multiplies the second**: if neither `q` nor `t`
is a root of unity, then for `f` of degree `r`, applying `f^⊥ ⊗ id` to the term of degree `r + n`
of `Π(x, y; q, t)` gives `(1 ⊗ f)` times its term of degree `n`, where `f^⊥` is the adjoint of
multiplication by `f` for the `(q, t)`-scalar product. For homogeneous dual bases `P_λ`, `Q_λ`,
with `P_λ` and `Q_λ` of degree `|λ|`, and `f = Q_μ` this is
`∑_λ P_(λ/μ)(x) Q_λ(y) = Q_μ(y) Π(x, y; q, t)` in each degree. -/
theorem rTensor_macdonaldSkew_map_lof_macdonaldCauchy (hq : ∀ r, 0 < r → q ^ r ≠ 1)
    (ht : ∀ r, 0 < r → t ^ r ≠ 1) {n r : ℕ} (f : stableSymmetricSubmodule F r) :
    (macdonaldSkew q t (of _ r f)).rTensor _
        (TensorProduct.map (lof F ℕ (fun i => stableSymmetricSubmodule F i) (r + n))
          (lof F ℕ (fun i => stableSymmetricSubmodule F i) (r + n))
          (macdonaldCauchy F q t (r + n))) =
      (LinearMap.mulLeft F (of _ r f : SymmetricFunction F)).lTensor _
        (TensorProduct.map (lof F ℕ (fun i => stableSymmetricSubmodule F i) n)
          (lof F ℕ (fun i => stableSymmetricSubmodule F i) n) (macdonaldCauchy F q t n)) := by
  rw [macdonaldSkew_def, macdonaldCauchy_def, macdonaldCauchy_def]
  exact rTensor_weightedSkew_map_lof_weightedCauchy (macdonald_weight_mul_weight hq ht) f

end Macdonald

end TauCeti.SymmetricFunction
