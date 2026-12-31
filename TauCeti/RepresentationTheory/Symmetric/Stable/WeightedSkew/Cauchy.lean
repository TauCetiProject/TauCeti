/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedCauchy
public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedSkew
import TauCeti.LinearAlgebra.TensorProduct.Basic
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
taken degree by degree.

Skewing both factors gives the **two-sided skew Cauchy identity**: for `f` of degree `r`, `g` of
degree `s` and a natural number `a`,

`(f^⊥_c ⊗ g^⊥_c)(K_(a + r)) = ∑_j K_(a + j - s) · (σ_g ⊗ σ_f)(K_j)`,

where `σ_g` is the linear map `x ↦ x^⊥_c g`, `j` runs over the numbers `j ≤ r` with `s ≤ a + j`,
and the product is that of the algebra `Λ_R ⊗ Λ_R`. Expanding the kernels in dual families, and
taking `f = P_μ`, `g = Q_ν`, this is

`∑_ρ Q_(ρ/μ)(x) P_(ρ/ν)(y) = Π(x, y; q, t) ∑_τ Q_(ν/τ)(x) P_(μ/τ)(y)`,

degree by degree. No construction of the Macdonald functions is needed for these statements.

The one-sided identities reduce to the weight `1`: `Kₙ(d)` is the Cauchy element `Cₙ` with its
first factor scaled by `psumScale d`
(`TauCeti.SymmetricFunction.map_lof_weightedCauchy_eq_rTensor`),
`f^⊥_c` is the Hall skewing operator of `psumScale c f`, and the two scalings are inverse. The
two-sided identity follows from them and the Leibniz rule
`TauCeti.SymmetricFunction.weightedSkew_comp_mulLeft`, applied to the coproduct of `f` in the
power-sum basis and its dual family.

## Main results

* `TauCeti.SymmetricFunction.lTensor_weightedSkew_map_lof_weightedCauchy`,
  `TauCeti.SymmetricFunction.rTensor_weightedSkew_map_lof_weightedCauchy`: for `f` of degree
  `r`, `(id ⊗ f^⊥_c)(K_(r + n)) = (f ⊗ 1) Kₙ` and `(f^⊥_c ⊗ id)(K_(r + n)) = (1 ⊗ f) Kₙ`.
* `TauCeti.SymmetricFunction.map_weightedSkew_map_lof_weightedCauchy`: **the two-sided skew
  Cauchy identity** `(f^⊥_c ⊗ g^⊥_c)(K_(a + r)) = ∑_j K_(a + j - s) · (σ_g ⊗ σ_f)(K_j)`.
* `TauCeti.SymmetricFunction.sum_weightedSkew_tmul_weightedSkew`: the same identity in dual
  families, `∑_ρ f^⊥_c u_ρ ⊗ g^⊥_c v_ρ = ∑_τ K_k · (v_τ^⊥_c g ⊗ u_τ^⊥_c f)`.
* `TauCeti.SymmetricFunction.lTensor_macdonaldSkew_map_lof_macdonaldCauchy`,
  `TauCeti.SymmetricFunction.rTensor_macdonaldSkew_map_lof_macdonaldCauchy`,
  `TauCeti.SymmetricFunction.map_macdonaldSkew_map_lof_macdonaldCauchy`,
  `TauCeti.SymmetricFunction.sum_macdonaldSkew_tmul_macdonaldSkew`: the same for Macdonald's
  kernel and the skewing operators of the `(q, t)`-scalar product.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VI,
  Section 7: the skew functions `P_(λ/μ)`, `Q_(λ/μ)` and the skew forms of the Cauchy identity
  for `Π(x, y; q, t)`; Chapter I, Section 5, Example 26, due to A. V. Zelevinsky, for the Schur
  case of the two-sided identity.

The statements and the shape of the proofs follow the weight `1` case,
`TauCeti.SymmetricFunction.lTensor_skew_map_lof_stableCauchy` and
`TauCeti.SymmetricFunction.rTensor_skew_map_lof_stableCauchy`, from which the one-sided
identities are derived, and `YoungDiagram.sum_skewSchur_tmul_skewSchur`, whose proof the
two-sided identity follows.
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
        rw [map_lof_weightedCauchy_eq_rTensor, weightedSkew_apply, hg,
          LinearMap.lTensor_rTensor_comm]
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

/-- Multiplying the first factor of `(f^⊥_c ⊗ id)(K_b(d))` by `u`, for `f` of degree `r`: this is
`K_(b - r)(d) · (u ⊗ f)` when `r ≤ b`, and `0` when `b < r`. -/
private theorem rTensor_mulLeft_rTensor_weightedSkew_map_lof_weightedCauchy
    (hcd : ∀ r, 0 < r → c r * d r = 1) {b r : ℕ} (u : SymmetricFunction R)
    (f : stableSymmetricSubmodule R r) :
    (LinearMap.mulLeft R u).rTensor _ ((weightedSkew c (of _ r f)).rTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) b)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) b) (weightedCauchy R d b))) =
      if r ≤ b then
        TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (b - r))
            (lof R ℕ (fun i => stableSymmetricSubmodule R i) (b - r))
            (weightedCauchy R d (b - r)) * (u ⊗ₜ[R] of _ r f)
      else 0 := by
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, rTensor_weightedSkew_map_lof_weightedCauchy hcd,
      ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
    -- `(u · ⊗ f ·)` is multiplication by `u ⊗ f` in the algebra `Λ_R ⊗ Λ_R`.
    rw [← LinearMap.mulLeft_tmul, LinearMap.mulLeft_apply, mul_comm]
  · -- Each term `f^⊥_c p_μ ⊗ p_μ` of `(f^⊥_c ⊗ id)(K_b(d))` vanishes, since `f^⊥_c` lowers degrees
    -- by `r`.
    have hz (x : stableSymmetricSubmodule R b) : weightedSkew c (of _ r f) (of _ b x) = 0 :=
      weightedSkew_of_of_eq_zero_of_lt c f x (by omega)
    simp [weightedCauchy_def, lof_eq_of, hz]

/-- The representation `Δ f = ∑_(|μ| ≤ r) p_μ ⊗ (z_μ⁻¹ ∏ᵢ d(μᵢ) p_μ)^⊥_c f` of the coproduct of `f`
of degree `r`, from the power-sum basis and its dual family `(z_μ⁻¹ ∏ᵢ d(μᵢ) p_μ)` for
`⟨·, ·⟩_c`. -/
private noncomputable def psumReprWeightedSkew (hcd : ∀ r, 0 < r → c r * d r = 1) {r : ℕ}
    (f : stableSymmetricSubmodule R r) :
    Coalgebra.Repr R (of _ r f : SymmetricFunction R) (Σ k : ℕ, k.Partition) where
  index := (Finset.range (r + 1)).sigma fun _ => Finset.univ
  left μ := of _ μ.1 (stablePsumPart R μ.2)
  right μ := weightedSkew c (of _ μ.1 ((algebraMap ℚ R (zPart μ.2 : ℚ)⁻¹ *
    (μ.2.parts.map d).prod) • stablePsumPart R μ.2)) (of _ r f)
  eq := by
    -- The power sums of degree `k` and their rescalings are dual families, as their tensors add
    -- up to `K_k(d)`; the families of different degrees are orthogonal.
    have hb (μ ν : Σ k : ℕ, k.Partition) : weightedHallInner R c (psumPartBasis R μ)
        (of _ ν.1 ((algebraMap ℚ R (zPart ν.2 : ℚ)⁻¹ * (ν.2.parts.map d).prod) •
          stablePsumPart R ν.2)) = if μ = ν then 1 else 0 := by
      obtain ⟨m, μ⟩ := μ
      obtain ⟨n, ν⟩ := ν
      rw [psumPartBasis_apply]
      by_cases h : m = n
      · subst h
        have := (sum_tmul_eq_weightedCauchy_iff_weightedHallInner hcd (stablePsumPart R)
          fun μ => (algebraMap ℚ R (zPart μ : ℚ)⁻¹ * (μ.parts.map d).prod) • stablePsumPart R μ).mp
          (by simp only [weightedCauchy_def, tmul_smul]) μ ν
        simpa [Sigma.mk.inj_iff] using this
      · simp [weightedHallInner_of_of_of_ne c h, h]
    have h := comul_of_eq_sum_tmul_weightedSkew (b := psumPartBasis R)
      (b' := fun k μ => (algebraMap ℚ R (zPart μ : ℚ)⁻¹ * (μ.parts.map d).prod) •
        stablePsumPart R μ) hb f
    simp only [psumPartBasis_apply] at h
    rw [Finset.sum_sigma, h]

/-- **The two-sided skew Cauchy identity for a weighted kernel**: if `c(r) d(r) = 1` for all
`r ≥ 1`, then for `f` of degree `r`, `g` of degree `s` and a natural number `a`,

`(f^⊥_c ⊗ g^⊥_c)(K_(a + r)) = ∑_j K_(a + j - s) · (σ_g ⊗ σ_f)(K_j)`

in `Λ_R ⊗ Λ_R`, where `Kₙ = Kₙ(d)` is the weighted Cauchy element of degree `n`, `σ_g` is the
linear map `x ↦ x^⊥_c g`, the sum runs over the `j ≤ r` with `s ≤ a + j`, and the product is that
of the algebra `Λ_R ⊗ Λ_R`. Both sides vanish when `a + r < s`. For homogeneous dual families this
is `TauCeti.SymmetricFunction.sum_weightedSkew_tmul_weightedSkew`. -/
theorem map_weightedSkew_map_lof_weightedCauchy (hcd : ∀ r, 0 < r → c r * d r = 1) {r s : ℕ}
    (f : stableSymmetricSubmodule R r) (g : stableSymmetricSubmodule R s) (a : ℕ) :
    TensorProduct.map (weightedSkew c (of _ r f)) (weightedSkew c (of _ s g))
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + r))
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + r))
          (weightedCauchy R d (a + r))) =
      ∑ j ∈ Finset.range (r + 1) with s ≤ a + j,
        TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + j - s))
            (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + j - s))
            (weightedCauchy R d (a + j - s)) *
          TensorProduct.map ((weightedSkew c).toLinearMap.flip (of _ s g))
            ((weightedSkew c).toLinearMap.flip (of _ r f))
            (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) j)
              (lof R ℕ (fun i => stableSymmetricSubmodule R i) j) (weightedCauchy R d j)) := by
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
  by_cases hs : s ≤ a + r
  swap
  · -- Both sides vanish: `g^⊥_c` kills the functions of degree `a + r < s`, and the sum over `j`
    -- is empty.
    rw [Finset.sum_eq_zero fun j hj => by
      rw [Finset.mem_filter, Finset.mem_range] at hj
      omega]
    have hz (x : stableSymmetricSubmodule R (a + r)) :
        weightedSkew c (of _ s g) (of _ (a + r) x) = 0 :=
      weightedSkew_of_of_eq_zero_of_lt c g x (by omega)
    simp [weightedCauchy_def, lof_eq_of, hz]
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le hs
  -- `(id ⊗ g^⊥_c)(K_(s + M)) = (g ⊗ 1) K_M`, and `f^⊥_c ∘ g` obeys the Leibniz rule.
  rw [hM, lTensor_weightedSkew_map_lof_weightedCauchy hcd, ← LinearMap.rTensor_comp_apply,
    weightedSkew_comp_mulLeft c (psumReprWeightedSkew hcd f), Finset.sum_filter]
  simp only [psumReprWeightedSkew, LinearMap.rTensor_sum, LinearMap.sum_apply,
    LinearMap.rTensor_comp_apply, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk => ?_
  -- `x^⊥_c f` has degree `r - k` for `x` of degree `k`, and `r - k ≤ M` exactly when `s ≤ a + k`.
  have hterm (x : stableSymmetricSubmodule R k) (u : SymmetricFunction R) :
      (LinearMap.mulLeft R u).rTensor _
        ((weightedSkew c (weightedSkew c (of _ k x) (of _ r f))).rTensor _
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) M)
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) M) (weightedCauchy R d M))) =
      if s ≤ a + k then
        TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + k - s))
            (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + k - s))
            (weightedCauchy R d (a + k - s)) *
          (u ⊗ₜ[R] weightedSkew c (of _ k x) (of _ r f))
      else 0 := by
    have hk : k ≤ r := Finset.mem_range_succ_iff.1 hk
    conv_lhs => rw [← of_weightedSkew_of_of_apply c x f]
    rw [rTensor_mulLeft_rTensor_weightedSkew_map_lof_weightedCauchy hcd,
      of_weightedSkew_of_of_apply, show M - (r - k) = a + k - s by omega]
    exact if_congr (by omega) rfl rfl
  simp only [hterm, Finset.sum_ite_irrel, Finset.sum_const_zero]
  refine if_congr Iff.rfl ?_ rfl
  -- Expand `K_k(d)` in the power sums, and compare terms.
  rw [← Finset.mul_sum]
  refine congrArg (_ * ·) ?_
  simp [weightedCauchy_def, lof_eq_of, map_sum, smul_tmul', tmul_smul, DirectSum.of_smul]

/-- **The two-sided skew Cauchy identity in dual families**: let `c(r) d(r) = 1` for all `r ≥ 1`,
and let `u_λ` and `v_λ`, of degree `|λ|`, satisfy `⟨u_λ, v_μ⟩_c = δ_(λμ)` for partitions `λ`, `μ`
of the same size. Then for `f` of degree `r`, `g` of degree `s` and a natural number `a`,

`∑_ρ f^⊥_c u_ρ ⊗ g^⊥_c v_ρ = ∑_τ K_k · (v_τ^⊥_c g ⊗ u_τ^⊥_c f)`

in `Λ_R ⊗ Λ_R`, where `ρ` runs over the partitions of `a + r`, `τ` over the partitions of the
numbers `j ≤ r` with `s ≤ a + j`, `k = a + j - s`, and `K_k = K_k(d)` is the weighted Cauchy
element. For Macdonald's weights and `u = Q`, `v = P`, `f = P_μ`, `g = Q_ν`, this is
`∑_ρ Q_(ρ/μ)(x) P_(ρ/ν)(y) = Π(x, y; q, t) ∑_τ Q_(ν/τ)(x) P_(μ/τ)(y)`, taken degree by degree. -/
theorem sum_weightedSkew_tmul_weightedSkew (hcd : ∀ r, 0 < r → c r * d r = 1)
    {u v : ∀ k : ℕ, k.Partition → stableSymmetricSubmodule R k}
    (huv : ∀ k (μ ν : k.Partition),
      weightedHallInner R c (of _ k (u k μ)) (of _ k (v k ν)) = if μ = ν then 1 else 0)
    {r s : ℕ} (f : stableSymmetricSubmodule R r) (g : stableSymmetricSubmodule R s) (a : ℕ) :
    ∑ ρ : (a + r).Partition, weightedSkew c (of _ r f) (of _ (a + r) (u (a + r) ρ)) ⊗ₜ[R]
        weightedSkew c (of _ s g) (of _ (a + r) (v (a + r) ρ)) =
      ∑ j ∈ Finset.range (r + 1) with s ≤ a + j, ∑ τ : j.Partition,
        TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + j - s))
            (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + j - s))
            (weightedCauchy R d (a + j - s)) *
          (weightedSkew c (of _ j (v j τ)) (of _ s g) ⊗ₜ[R]
            weightedSkew c (of _ j (u j τ)) (of _ r f)) := by
  -- `∑_ρ u_ρ ⊗ v_ρ` and `∑_τ v_τ ⊗ u_τ` are weighted Cauchy elements.
  have hvu (k : ℕ) : ∑ μ, v k μ ⊗ₜ[R] u k μ = weightedCauchy R d k :=
    (sum_tmul_eq_weightedCauchy_iff_weightedHallInner hcd _ _).mpr fun μ ν => by
      rw [weightedHallInner_comm, huv]
      exact if_congr eq_comm rfl rfl
  calc _ = TensorProduct.map (weightedSkew c (of _ r f)) (weightedSkew c (of _ s g))
        (TensorProduct.map (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + r))
          (lof R ℕ (fun i => stableSymmetricSubmodule R i) (a + r))
          (weightedCauchy R d (a + r))) := by
        rw [← (sum_tmul_eq_weightedCauchy_iff_weightedHallInner hcd _ _).mpr (huv (a + r))]
        simp [map_sum, lof_eq_of]
    _ = _ := by
      rw [map_weightedSkew_map_lof_weightedCauchy hcd]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hvu j]
      simp [map_sum, Finset.mul_sum, lof_eq_of]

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

/-- **The two-sided skew Cauchy identity for Macdonald's kernel**: if neither `q` nor `t` is a root
of unity, then for `f` of degree `r`, `g` of degree `s` and a natural number `a`, applying
`f^⊥ ⊗ g^⊥` to the term `Π_(a + r)` of degree `a + r` of `Π(x, y; q, t)` gives
`∑_j Π_(a + j - s) · (σ_g ⊗ σ_f)(Π_j)`, where `f^⊥` is the adjoint of multiplication by `f` for the
`(q, t)`-scalar product, `σ_g` is the linear map `x ↦ x^⊥ g`, and the sum runs over the `j ≤ r`
with `s ≤ a + j`. -/
theorem map_macdonaldSkew_map_lof_macdonaldCauchy (hq : ∀ r, 0 < r → q ^ r ≠ 1)
    (ht : ∀ r, 0 < r → t ^ r ≠ 1) {r s : ℕ} (f : stableSymmetricSubmodule F r)
    (g : stableSymmetricSubmodule F s) (a : ℕ) :
    TensorProduct.map (macdonaldSkew q t (of _ r f)) (macdonaldSkew q t (of _ s g))
        (TensorProduct.map (lof F ℕ (fun i => stableSymmetricSubmodule F i) (a + r))
          (lof F ℕ (fun i => stableSymmetricSubmodule F i) (a + r))
          (macdonaldCauchy F q t (a + r))) =
      ∑ j ∈ Finset.range (r + 1) with s ≤ a + j,
        TensorProduct.map (lof F ℕ (fun i => stableSymmetricSubmodule F i) (a + j - s))
            (lof F ℕ (fun i => stableSymmetricSubmodule F i) (a + j - s))
            (macdonaldCauchy F q t (a + j - s)) *
          TensorProduct.map ((macdonaldSkew q t).toLinearMap.flip (of _ s g))
            ((macdonaldSkew q t).toLinearMap.flip (of _ r f))
            (TensorProduct.map (lof F ℕ (fun i => stableSymmetricSubmodule F i) j)
              (lof F ℕ (fun i => stableSymmetricSubmodule F i) j) (macdonaldCauchy F q t j)) := by
  simp only [macdonaldSkew_def, macdonaldCauchy_def]
  exact map_weightedSkew_map_lof_weightedCauchy (macdonald_weight_mul_weight hq ht) f g a

/-- **The two-sided skew Cauchy identity for Macdonald's kernel, in dual families**: if neither `q`
nor `t` is a root of unity, and `u_λ` and `v_λ`, of degree `|λ|`, satisfy
`⟨u_λ, v_μ⟩_(q,t) = δ_(λμ)` for partitions `λ`, `μ` of the same size, then for `f` of degree `r`,
`g` of degree `s` and a natural number `a`,

`∑_ρ f^⊥ u_ρ ⊗ g^⊥ v_ρ = ∑_τ Π_k · (v_τ^⊥ g ⊗ u_τ^⊥ f)`

in `Λ_F ⊗ Λ_F`, where `f^⊥` is the adjoint of multiplication by `f` for the `(q, t)`-scalar
product, `ρ` runs over the partitions of `a + r`, `τ` over the partitions of the numbers `j ≤ r`
with `s ≤ a + j`, `k = a + j - s`, and `Π_k` is the term of degree `k` of `Π(x, y; q, t)`. For
`u = Q`, `v = P`, `f = P_μ` and `g = Q_ν` this is Macdonald's skew Cauchy identity
`∑_ρ Q_(ρ/μ)(x) P_(ρ/ν)(y) = Π(x, y; q, t) ∑_τ Q_(ν/τ)(x) P_(μ/τ)(y)`, taken degree by degree. -/
theorem sum_macdonaldSkew_tmul_macdonaldSkew (hq : ∀ r, 0 < r → q ^ r ≠ 1)
    (ht : ∀ r, 0 < r → t ^ r ≠ 1) {u v : ∀ k : ℕ, k.Partition → stableSymmetricSubmodule F k}
    (huv : ∀ k (μ ν : k.Partition),
      macdonaldHallInner F q t (of _ k (u k μ)) (of _ k (v k ν)) = if μ = ν then 1 else 0)
    {r s : ℕ} (f : stableSymmetricSubmodule F r) (g : stableSymmetricSubmodule F s) (a : ℕ) :
    ∑ ρ : (a + r).Partition, macdonaldSkew q t (of _ r f) (of _ (a + r) (u (a + r) ρ)) ⊗ₜ[F]
        macdonaldSkew q t (of _ s g) (of _ (a + r) (v (a + r) ρ)) =
      ∑ j ∈ Finset.range (r + 1) with s ≤ a + j, ∑ τ : j.Partition,
        TensorProduct.map (lof F ℕ (fun i => stableSymmetricSubmodule F i) (a + j - s))
            (lof F ℕ (fun i => stableSymmetricSubmodule F i) (a + j - s))
            (macdonaldCauchy F q t (a + j - s)) *
          (macdonaldSkew q t (of _ j (v j τ)) (of _ s g) ⊗ₜ[F]
            macdonaldSkew q t (of _ j (u j τ)) (of _ r f)) := by
  simp only [macdonaldSkew_def, macdonaldCauchy_def]
  rw [macdonaldHallInner_def] at huv
  exact sum_weightedSkew_tmul_weightedSkew (macdonald_weight_mul_weight hq ht) huv f g a

end Macdonald

end TauCeti.SymmetricFunction
