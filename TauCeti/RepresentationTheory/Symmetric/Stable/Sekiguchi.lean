/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedHallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Sekiguchi
import TauCeti.RepresentationTheory.Symmetric.Stable.Macdonald.SelfAdjoint
import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedHallInner.JackDegeneration
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.BaseChange
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.SekiguchiDegeneration
import TauCeti.RingTheory.MvPolynomial.Symmetric.Sekiguchi.Eigenpolynomial
import TauCeti.RingTheory.PowerSeries.Basic
import TauCeti.RingTheory.PowerSeries.Exp.Trunc

/-!
# Sekiguchi's differential operators are self-adjoint for the `α`-scalar product

Let `R` be a commutative `ℚ`-algebra and `α u : R`. The `α`-scalar product
`⟨p_λ, p_μ⟩_α = δ_(λμ) z_λ α^ℓ(λ)` on the symmetric functions over `R` is
`TauCeti.SymmetricFunction.jackHallInner`. A symmetric function of degree `n ≤ N` is determined by
its polynomial in `N` variables, so Sekiguchi's operator `S(u)` in `N` variables
(`TauCeti.Jack.sekiguchi`) acts on the symmetric functions of degree `n`. We prove that this action
is self-adjoint. Consequently eigenfunctions of `S(u)` with eigenvalues `a` and `b` are orthogonal,
as soon as `a - b` is not a zero divisor.

The action on symmetric functions depends on `N`, so the results are stated for symmetric functions
`f`, `f'` such that `f'` in `N` variables is `S(u) f`.

Suppose now that `R` is a domain in which `a α + b ≠ 0` for all positive integers `a` and `b`. Then
the dominance-triangular eigenfunctions `c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν`, with `c_λ ≠ 0`, of the
Laplace–Beltrami operator `D(α)` (`TauCeti.Jack.laplaceBeltrami`), such as the Jack symmetric
functions in any normalization, are eigenfunctions of every `S(u)`. If moreover `α ≠ 0`, then the
eigenvalues of the family `S(u)` in `N ≥ n` variables separate all partitions of `n`, while those of
`D(α)` can agree, as at `(4, 1, 1)` and `(3, 3)`. It follows that these eigenfunctions are
orthogonal for different partitions. For `α = 0` they are orthogonal because the scalar product
vanishes in positive degree.

## Main results

* `TauCeti.Jack.jackHallInner_left_eq_right_of_eq_sekiguchi`: `S(u)` is self-adjoint,
  `⟨S(u) f, g⟩_α = ⟨f, S(u) g⟩_α`, on symmetric functions of degree `n ≤ N`.
* `TauCeti.Jack.jackHallInner_eq_zero_of_sekiguchi_eq_smul`: eigenfunctions of `S(u)` are
  orthogonal if the difference of their eigenvalues is not a zero divisor.
* `TauCeti.Jack.sekiguchi_stableSymmetricProj_eq_smul_of_laplaceBeltrami_eq_smul`: over a domain,
  dominance-triangular eigenfunctions of `D(α)` with nonzero leading coefficients are eigenfunctions
  of every `S(u)`, if `a α + b ≠ 0` for all positive integers `a` and `b`.
* `TauCeti.Jack.jackHallInner_eq_zero_of_laplaceBeltrami_eq_smul`: over a domain,
  dominance-triangular eigenfunctions of `D(α)` with nonzero leading coefficients, for two different
  partitions, are orthogonal if `a α + b ≠ 0` for all positive integers `a` and `b`.

## Proof

Suppose first that `R` is a domain and `α ≠ 0`. For `q = exp (α h)` and `t = exp h`, Macdonald's
operators `D_N^r` are self-adjoint for the `(q, t)`-scalar product. Hence so is the combination
`∑_{r ≤ N} (-exp (u h))^r D_N^r`, whose leading coefficient in `h` is `S(u)` up to sign, by
`TauCeti.Macdonald.exists_sum_smul_differenceEnd_eq_and_map_eq_sekiguchi_map`. As the
constant term in `h` of the `(q, t)`-scalar product is the `α`-scalar product, `S(u)` is
self-adjoint. In general, the products `⟨S(u) p_λ, p_μ⟩_α` and `⟨p_λ, S(u) p_μ⟩_α` are the images of
those over the domain `ℚ[α, u]`, in which `α` and `u` are variables.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, Example 3, pp. 319–320, for the operators; Section 10, for the `α`-scalar
  product and the limit `t → 1` with `q = t^α`, and for the orthogonality of the Jack symmetric
  functions.
* J. Sekiguchi, *Zonal spherical functions on some symmetric spaces*, Publ. RIMS Kyoto Univ. 12
  (1977), Suppl., 455–459, for the operators.

The statements follow
`TauCeti.Macdonald.macdonaldHallInner_left_eq_right_of_algebraMap_eq_difference` and
`TauCeti.Macdonald.macdonaldHallInner_eq_zero_of_difference_eq_mul`.
-/

public section

namespace TauCeti.Jack

open Finset MvPolynomial SymmetricFunction
open PowerSeries (exp)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {n N : ℕ}

/-- `TauCeti.Macdonald.exists_sum_smul_differenceEnd_eq_and_map_eq_sekiguchi_map` for
`q = exp (α h)`, `t = exp h` and `v = exp (u h)`, and for a symmetric function `f` of degree `n ≤ N`
with coefficients in `R`: here `P r` is `D_N^r f`, and the constant term of `g` in `h` is
`S(u) f`. -/
private theorem exists_sum_smul_eq_and_sekiguchi_eq [IsDomain R] (hn : n ≤ N) (α u : R)
    (f : stableSymmetricSubmodule R n) :
    ∃ (P : ℕ → stableSymmetricSubmodule (PowerSeries R) n)
      (g : stableSymmetricSubmodule (PowerSeries R) n),
      (∀ r, algebraMap _ (FractionRing (MvPolynomial (Fin N) (PowerSeries R)))
          (stableSymmetricProj _ n N (P r) : MvPolynomial (Fin N) (PowerSeries R)) =
        Macdonald.difference (PowerSeries.rescale α (exp R)) (exp R) r (stableSymmetricProj _ n N
          (stableSymmetricMap PowerSeries.C n f) : MvPolynomial (Fin N) (PowerSeries R))) ∧
      ∑ r ∈ range (N + 1), (-PowerSeries.rescale u (exp R)) ^ r • P r =
        (-PowerSeries.X : PowerSeries R) ^ N • g ∧
      (stableSymmetricProj R n N (stableSymmetricMap PowerSeries.constantCoeff n g) :
        MvPolynomial (Fin N) R) = sekiguchi α u (stableSymmetricProj R n N f) := by
  let e := stableSymmetricProjEquiv (PowerSeries R) hn
  let p := stableSymmetricProj (PowerSeries R) n N (stableSymmetricMap PowerSeries.C n f)
  have he (x) : stableSymmetricProj (PowerSeries R) n N (e.symm x) = x :=
    (stableSymmetricProjEquiv_apply hn _).symm.trans (e.apply_symm_apply x)
  have hexp (z : R) : PowerSeries.X ^ 2 ∣
      PowerSeries.rescale z (exp R) - (1 + PowerSeries.C z * PowerSeries.X) := by
    simpa [sum_range_succ] using X_pow_dvd_rescale_exp_sub_sum z 2
  obtain ⟨g, hg, hg₀⟩ :=
    Macdonald.exists_sum_smul_differenceEnd_eq_and_map_eq_sekiguchi_map PowerSeries.constantCoeff
      PowerSeries.constantCoeff_X (hexp α) (by simpa using hexp 1) (hexp u) p
  refine ⟨fun r ↦ e.symm (Macdonald.differenceEnd N (PowerSeries.rescale α (exp R)) (exp R) r n p),
    e.symm g, fun r ↦ ?_, ?_, ?_⟩
  · rw [he, Macdonald.algebraMap_differenceEnd_apply]
  · simpa only [map_sum, map_smul] using congrArg e.symm hg
  · rw [coe_stableSymmetricProj_stableSymmetricMap, he, hg₀,
      coe_stableSymmetricProj_stableSymmetricMap, MvPolynomial.map_map]
    simp [MvPolynomial.map_id]

/-- Let `ι` embed a domain `A` in a field `K` of characteristic zero, and let `q t : A` not be roots
of unity. If a linear combination of the operators `D_N^r(q, t)`, acting on the symmetric functions
of degree `n ≤ N` over `A`, maps `x` to `a x'` and `y` to `a y'`, with `a ≠ 0`, then
`⟨x', y⟩ = ⟨x, y'⟩` for the `(q, t)`-scalar product over `K`. -/
private theorem macdonaldHallInner_map_eq_of_sum_smul_eq {A K : Type*} [CommRing A] [IsDomain A]
    [Field K] [CharZero K] {ι : A →+* K} (hι : Function.Injective ι) (hn : n ≤ N) {q t : A}
    (hq : ∀ k, 0 < k → q ^ k ≠ 1) (ht : ∀ k, 0 < k → t ^ k ≠ 1) {s : Finset ℕ} {c : ℕ → A} {a : A}
    (ha : a ≠ 0) {x x' y y' : stableSymmetricSubmodule A n}
    {P Q : ℕ → stableSymmetricSubmodule A n}
    (hP : ∀ r, algebraMap _ (FractionRing (MvPolynomial (Fin N) A))
        (stableSymmetricProj A n N (P r) : MvPolynomial (Fin N) A) =
      Macdonald.difference q t r (stableSymmetricProj A n N x : MvPolynomial (Fin N) A))
    (hQ : ∀ r, algebraMap _ (FractionRing (MvPolynomial (Fin N) A))
        (stableSymmetricProj A n N (Q r) : MvPolynomial (Fin N) A) =
      Macdonald.difference q t r (stableSymmetricProj A n N y : MvPolynomial (Fin N) A))
    (hx : ∑ r ∈ s, c r • P r = a • x') (hy : ∑ r ∈ s, c r • Q r = a • y') :
    macdonaldHallInner K (ι q) (ι t) (map ι (.of _ n x')) (map ι (.of _ n y)) =
      macdonaldHallInner K (ι q) (ι t) (map ι (.of _ n x)) (map ι (.of _ n y')) := by
  have hroot {b : A} (hb : ∀ k, 0 < k → b ^ k ≠ 1) (k : ℕ) (hk : 0 < k) : ι b ^ k ≠ 1 := by
    rw [← map_pow]
    exact (map_ne_one_iff ι hι).2 (hb k hk)
  have h (r : ℕ) := Macdonald.macdonaldHallInner_left_eq_right_of_algebraMap_eq_difference hn
    (hroot hq) (hroot ht) (r := r) (f := stableSymmetricMap ι n x)
    (f' := stableSymmetricMap ι n (P r)) (g := stableSymmetricMap ι n y)
    (g' := stableSymmetricMap ι n (Q r))
    (by simpa only [coe_stableSymmetricProj_stableSymmetricMap] using
      Macdonald.algebraMap_map_eq_difference_map ι (hP r))
    (by simpa only [coe_stableSymmetricProj_stableSymmetricMap] using
      Macdonald.algebraMap_map_eq_difference_map ι (hQ r))
  refine mul_left_cancel₀ ((map_ne_zero_iff ι hι).2 ha) ?_
  calc
    _ = macdonaldHallInner K (ι q) (ι t) (map ι (.of _ n (∑ r ∈ s, c r • P r)))
        (map ι (.of _ n y)) := by
      rw [hx, DirectSum.of_smul, SymmetricFunction.map_smul, map_smul, LinearMap.smul_apply,
        smul_eq_mul]
    _ = macdonaldHallInner K (ι q) (ι t) (map ι (.of _ n x))
        (map ι (.of _ n (∑ r ∈ s, c r • Q r))) := by
      simp only [map_sum, DirectSum.of_smul, SymmetricFunction.map_smul, map_smul,
        LinearMap.sum_apply, LinearMap.smul_apply, SymmetricFunction.map_of, h]
    _ = _ := by
      rw [hy, DirectSum.of_smul, SymmetricFunction.map_smul, map_smul, smul_eq_mul]

/-- Sekiguchi's operator `S(u)` in `N` variables, acting on the symmetric functions of degree
`n ≤ N`. -/
private noncomputable def stableEnd (hn : n ≤ N) (α u : R) :
    Module.End R (stableSymmetricSubmodule R n) :=
  (stableSymmetricProjEquiv R hn).symm.conj <| (sekiguchi α u).restrict fun _ hp ↦
    sekiguchi_mem_symmetricHomogeneousSubmodule α u (mem_symmetricHomogeneousSubmodule.1 hp).2

omit [Algebra ℚ R] in
/-- `stableEnd` is characterized by its polynomials in `N` variables. -/
private theorem eq_stableEnd_iff (hn : n ≤ N) (α u : R) {f f' : stableSymmetricSubmodule R n} :
    f' = stableEnd hn α u f ↔ (stableSymmetricProj R n N f' : MvPolynomial (Fin N) R) =
      sekiguchi α u (stableSymmetricProj R n N f) := by
  rw [← (stableSymmetricProjEquiv R hn).injective.eq_iff, stableEnd, LinearEquiv.conj_apply_apply]
  simp only [LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply, Subtype.ext_iff,
    LinearMap.coe_restrict_apply, stableSymmetricProjEquiv_apply]

/-- The self-adjointness of `S(u)` over a domain, for `α ≠ 0`. -/
private theorem jackHallInner_stableEnd_of_isDomain [IsDomain R] (hn : n ≤ N) {α : R}
    (hα : α ≠ 0) (u : R) (f g : stableSymmetricSubmodule R n) :
    jackHallInner R α (.of _ n (stableEnd hn α u f)) (.of _ n g) =
      jackHallInner R α (.of _ n f) (.of _ n (stableEnd hn α u g)) := by
  let ι : PowerSeries R →+* FractionRing (PowerSeries R) := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  have hX : ι PowerSeries.X ≠ 0 := (map_ne_zero_iff ι hι).2 PowerSeries.X_ne_zero
  have : CharZero R := algebraRat.charZero R
  have hroot {s : PowerSeries R} (hs₀ : PowerSeries.constantCoeff s = 1)
      (hs : PowerSeries.coeff 1 s ≠ 0) (k : ℕ) (hk : 0 < k) : s ^ k ≠ 1 := fun h ↦ by
    simpa [PowerSeries.coeff_one_pow, PowerSeries.coeff_one, hs₀, hs, hk.ne'] using
      congrArg (PowerSeries.coeff 1) h
  obtain ⟨P, F, hP, hPF, hF⟩ := exists_sum_smul_eq_and_sekiguchi_eq hn α u f
  obtain ⟨Q, G, hQ, hQG, hG⟩ := exists_sum_smul_eq_and_sekiguchi_eq hn α u g
  have h := macdonaldHallInner_map_eq_of_sum_smul_eq hι hn
    (hroot (s := PowerSeries.rescale α (exp R)) (by simp) (by simpa [PowerSeries.coeff_exp]))
    (hroot (s := exp R) (by simp) (by simp [PowerSeries.coeff_exp]))
    (pow_ne_zero N (neg_ne_zero.2 PowerSeries.X_ne_zero)) hP hQ hPF hQG
  -- Take the constant terms in `h` of the two sides.
  obtain ⟨c, hc, hc₀⟩ := exists_map_eq_macdonaldHallInner_exp_and_constantCoeff_eq ι hX α
    (.of _ n F) (.of _ n (stableSymmetricMap PowerSeries.C n g))
  obtain ⟨d, hd, hd₀⟩ := exists_map_eq_macdonaldHallInner_exp_and_constantCoeff_eq ι hX α
    (.of _ n (stableSymmetricMap PowerSeries.C n f)) (.of _ n G)
  have hid (x : stableSymmetricSubmodule R n) : stableSymmetricMap PowerSeries.constantCoeff n
      (stableSymmetricMap PowerSeries.C n x) = x := by
    rw [stableSymmetricMap_stableSymmetricMap, PowerSeries.constantCoeff_comp_C,
      stableSymmetricMap_id, LinearMap.id_apply]
  simp only [SymmetricFunction.map_of, hid, (eq_stableEnd_iff hn α u).2 hF,
    (eq_stableEnd_iff hn α u).2 hG] at hc₀ hd₀
  rw [← hc₀, ← hd₀, hι (hc.trans (h.trans hd.symm))]

/-- **Sekiguchi's operators are self-adjoint** for the `α`-scalar product,
`⟨S(u) f, g⟩_α = ⟨f, S(u) g⟩_α`, over any commutative `ℚ`-algebra `R` and for all `α u : R`. Here
`f` and `g` are symmetric functions of degree `n`, and `f'` and `g'` are the symmetric functions of
degree `n` whose polynomials in `N ≥ n` variables are the values of `S(u)` at those of `f` and
`g`. -/
theorem jackHallInner_left_eq_right_of_eq_sekiguchi (hn : n ≤ N) {α u : R}
    {f f' g g' : stableSymmetricSubmodule R n}
    (hf : (stableSymmetricProj R n N f' : MvPolynomial (Fin N) R) =
      sekiguchi α u (stableSymmetricProj R n N f))
    (hg : (stableSymmetricProj R n N g' : MvPolynomial (Fin N) R) =
      sekiguchi α u (stableSymmetricProj R n N g)) :
    jackHallInner R α (DirectSum.of _ n f') (DirectSum.of _ n g) =
      jackHallInner R α (DirectSum.of _ n f) (DirectSum.of _ n g') := by
  obtain rfl := (eq_stableEnd_iff hn α u).2 hf
  obtain rfl := (eq_stableEnd_iff hn α u).2 hg
  -- By linearity, `f` and `g` may be taken to be power sums, which are defined over `ℚ`.
  let φ : MvPolynomial (Fin 2) ℚ →+* R := (aeval ![α, u]).toRingHom
  have hφ (μ : n.Partition) : stableEnd hn α u (stablePsumPart R μ) =
      stableSymmetricMap φ n (stableEnd hn (X 0) (X 1) (stablePsumPart _ μ)) := by
    refine ((eq_stableEnd_iff hn α u).2 ?_).symm
    rw [coe_stableSymmetricProj_stableSymmetricMap, (eq_stableEnd_iff hn _ _).1 rfl,
      RingHom.map_sekiguchi, ← coe_stableSymmetricProj_stableSymmetricMap,
      stableSymmetricMap_stablePsumPart]
    simp [φ]
  suffices h : (jackHallInner R α).compl₁₂ (DirectSum.lof R ℕ _ n ∘ₗ stableEnd hn α u)
      (DirectSum.lof R ℕ _ n) = (jackHallInner R α).compl₁₂ (DirectSum.lof R ℕ _ n)
        (DirectSum.lof R ℕ _ n ∘ₗ stableEnd hn α u) by
    simpa [DirectSum.lof_eq_of] using LinearMap.congr_fun₂ h f g
  refine LinearMap.BilinForm.ext_basis (stablePsumPartBasis R n) fun μ ν ↦ ?_
  have h := congrArg φ (jackHallInner_stableEnd_of_isDomain hn (X_ne_zero 0) (X 1)
    (stablePsumPart (MvPolynomial (Fin 2) ℚ) μ) (stablePsumPart _ ν))
  simp only [← jackHallInner_map, SymmetricFunction.map_of, ← hφ,
    stableSymmetricMap_stablePsumPart] at h
  simpa [φ, DirectSum.lof_eq_of] using h

/-- **Orthogonality of the eigenfunctions of a Sekiguchi operator** for the
`α`-scalar product: here `f` and `g` are symmetric functions of degree `n` whose polynomials in
`N ≥ n` variables are eigenvectors of `S(u)`, with eigenvalues `a` and `b` such that `a - b` is not
a zero divisor. -/
theorem jackHallInner_eq_zero_of_sekiguchi_eq_smul (hn : n ≤ N) {α u : R}
    {f g : stableSymmetricSubmodule R n} {a b : R} (hab : IsLeftRegular (a - b))
    (hf : sekiguchi α u (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) =
      a • (stableSymmetricProj R n N f : MvPolynomial (Fin N) R))
    (hg : sekiguchi α u (stableSymmetricProj R n N g : MvPolynomial (Fin N) R) =
      b • (stableSymmetricProj R n N g : MvPolynomial (Fin N) R)) :
    jackHallInner R α (DirectSum.of _ n f) (DirectSum.of _ n g) = 0 := by
  have h := jackHallInner_left_eq_right_of_eq_sekiguchi hn (f' := a • f) (g' := b • g)
    (by rw [hf, map_smul, Submodule.coe_smul]) (by rw [hg, map_smul, Submodule.coe_smul])
  simp only [DirectSum.of_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  exact hab (by linear_combination h)

omit [Algebra ℚ R] in
/-- **The Jack symmetric functions are eigenfunctions of Sekiguchi's operators.** Over a domain, let
`a α + b ≠ 0` for all positive integers `a` and `b`. Let `f = c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν`, with
`c_λ ≠ 0`, be a symmetric function of degree `n` whose polynomial in `N` variables is an eigenvector
of `D(α)`. Then that polynomial is an eigenvector of every `S(u)`, with eigenvalue
`∏_{i < N} (u + N - 1 - i + α λᵢ)`, where `λᵢ` is the `i`-th largest part of `λ`. This is
`TauCeti.Jack.sekiguchi_eq_smul_of_laplaceBeltrami_eq_smul` for symmetric functions. -/
theorem sekiguchi_stableSymmetricProj_eq_smul_of_laplaceBeltrami_eq_smul [IsDomain R] {α : R}
    (hα : ∀ a b : ℕ, 0 < a → 0 < b → (a : R) * α + b ≠ 0) {lam : n.Partition}
    {f : stableSymmetricSubmodule R n} (hflam : (stableMsymmBasis R n).repr f lam ≠ 0)
    (hf : ∀ ν, (stableMsymmBasis R n).repr f ν ≠ 0 → lam.Dominates ν) {a : R}
    (ha : laplaceBeltrami α (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) =
      a • (stableSymmetricProj R n N f : MvPolynomial (Fin N) R)) (u : R) :
    sekiguchi α u (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) =
      (∏ i : Fin N, (u + ((Fin.rev i).val : R) +
          α * (YoungDiagram.ofPartition lam).rowLen i)) •
        (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) := by
  rw [coe_stableSymmetricProj_eq_sum_smul_msymm] at ha ⊢
  exact sekiguchi_eq_smul_of_laplaceBeltrami_eq_smul hα hflam hf ha u

/-- **Orthogonality of the Jack symmetric functions for the `α`-scalar product**, for all pairs of
different partitions. Over a domain, let `a α + b ≠ 0` for all positive integers `a` and `b`; for
instance `α ≥ 0` in an ordered field, or `α` is transcendental over `ℚ`. Let
`f = c_λ m_λ + ∑_{ν ◁ λ} c_ν m_ν` and `g = d_μ m_μ + ∑_{ν ◁ μ} d_ν m_ν`, with `c_λ ≠ 0` and
`d_μ ≠ 0`, be symmetric functions of degree `n`, with `λ ≠ μ`, whose polynomials in `N ≥ n`
variables are eigenvectors of the Laplace–Beltrami operator `D(α)`. Then `⟨f, g⟩_α = 0`, even if the
two eigenvalues agree. -/
theorem jackHallInner_eq_zero_of_laplaceBeltrami_eq_smul [IsDomain R] (hn : n ≤ N) {α : R}
    (hα : ∀ a b : ℕ, 0 < a → 0 < b → (a : R) * α + b ≠ 0) {lam μ : n.Partition} (hne : lam ≠ μ)
    {f g : stableSymmetricSubmodule R n} (hflam : (stableMsymmBasis R n).repr f lam ≠ 0)
    (hf : ∀ ν, (stableMsymmBasis R n).repr f ν ≠ 0 → lam.Dominates ν)
    (hgμ : (stableMsymmBasis R n).repr g μ ≠ 0)
    (hg : ∀ ν, (stableMsymmBasis R n).repr g ν ≠ 0 → μ.Dominates ν) {a b : R}
    (hfa : laplaceBeltrami α (stableSymmetricProj R n N f : MvPolynomial (Fin N) R) =
      a • (stableSymmetricProj R n N f : MvPolynomial (Fin N) R))
    (hgb : laplaceBeltrami α (stableSymmetricProj R n N g : MvPolynomial (Fin N) R) =
      b • (stableSymmetricProj R n N g : MvPolynomial (Fin N) R)) :
    jackHallInner R α (DirectSum.of _ n f) (DirectSum.of _ n g) = 0 := by
  have : CharZero R := algebraRat.charZero R
  obtain rfl | h0 := eq_or_ne α 0
  · exact jackHallInner_zero_of_of (fun h ↦ by subst h; exact hne (Subsingleton.elim _ _)) f g
  · have hcard (ν : n.Partition) : ν.parts.card ≤ N := ν.card_parts_le.trans hn
    have hα' (a b : ℕ) (hb : 0 < b) : (a : R) + b * α ≠ 0 := by
      obtain rfl | ha := a.eq_zero_or_pos
      · simp [h0, hb.ne']
      · rw [add_comm]
        exact hα b a hb ha
    obtain ⟨u, hu⟩ := not_forall.1 (mt (eq_of_forall_prod_add_mul_rowLen_eq hα' (hcard lam)
      (hcard μ)) hne)
    exact jackHallInner_eq_zero_of_sekiguchi_eq_smul hn
      (IsRegular.of_ne_zero (sub_ne_zero.2 hu)).left
      (sekiguchi_stableSymmetricProj_eq_smul_of_laplaceBeltrami_eq_smul hα hflam hf hfa u)
      (sekiguchi_stableSymmetricProj_eq_smul_of_laplaceBeltrami_eq_smul hα hgμ hg hgb u)

end TauCeti.Jack
