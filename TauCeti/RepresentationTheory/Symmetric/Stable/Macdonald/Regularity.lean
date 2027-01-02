/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.Macdonald.Basis
public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedHallInner.DominanceOrthogonal
import TauCeti.Algebra.Field.Hom
import TauCeti.RingTheory.Algebraic.Basic
import TauCeti.RingTheory.Localization.Rat

/-!
# Regularity of the Macdonald symmetric functions at `q = 0`

The coefficients of the Macdonald symmetric function `P_λ(q, t)` in the monomial symmetric functions
are rational functions of `q` and `t`. We prove that they have no pole at `q = 0` when `t` stays
generic, and characterize the value `P_λ(0, t)`: it is the only symmetric function
`m_λ + ∑_{μ ◁ λ} a_μ m_μ` that is orthogonal to `m_μ` for every `μ` strictly dominated by `λ`, for
the scalar product `⟨p_μ, p_ν⟩ = δ_(μν) z_μ ∏ᵢ (1 - t^μᵢ)⁻¹`. This is the scalar product for which
the Hall–Littlewood functions `P_λ(x; t)` are orthogonal. Here `P_λ(0, t)` denotes the value at
`q = 0` of the coefficients of the generic `P_λ(q, t)`, not the function
`TauCeti.Macdonald.stableMacdonaldP` with parameter `q = 0`, which in general is not
characterized by its eigenvalue.

At `t = q` and at `t = 1` regularity follows from the eigenvalues of Macdonald's first difference
operator (`TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Specialization`), which
still separate comparable partitions there. At `q = 0` they do not: the eigenvalue at `λ` only
depends on the number of parts of `λ`. We use the scalar product instead. For generic `q` and `t`,
`P_λ` is orthogonal to the `m_μ` with `μ` strictly dominated by `λ`, so its coefficients solve a
linear system, and they are regular wherever the scalar product is and the determinant of the
system does not vanish.

As in `TauCeti.Macdonald.exists_map_eq_and_map_eq_schurPoly`, a specialization is given by two ring
homomorphisms: `φ : A →+* K`, to the domain over which the generic `P_λ` is considered, and a local
homomorphism `ψ : A →+* k` to a field, which means that every element of `A` with nonzero image
under `ψ` is a unit. Regularity is the existence of a symmetric function over `A` that `φ` maps to
`P_λ`, and `ψ` maps it to the value. In the case `q = 0` over `ℚ(q, t)`, the ring `A` is the
localization of `ℚ[q, t]` at the prime ideal `(q)`, `φ` is its inclusion in `ℚ(q, t)`, and `ψ` is
the evaluation at `q = 0` with values in `ℚ(t)`.

## Main results

In all of them the parameter `t`, or the element of `A` that specializes to it, is a unit, the
eigenvalue of `D_n^1` at `λ` for the generic parameters is assumed to differ from those at the
partitions that `λ` strictly dominates, and the coefficients have characteristic zero. In the first
result the coefficients form a field. In the last three `K` is any integral domain, where the
differences of eigenvalues need not be units, and the characteristic is a condition on the target
`k` of `ψ`, from which it follows for `K`.

* `TauCeti.Macdonald.isDominanceOrthogonal_stableMacdonaldP`: when `t ≠ 0` is not a root of
  unity, `P_λ` is orthogonal to `m_μ` for every `μ` strictly dominated by `λ`.
* `RingHom.exists_map_eq_stableMacdonaldP_and_isDominanceOrthogonal`: `P_λ` is regular at every
  specialization at which `ψ t ≠ 0` is not a root of unity and the Gram determinant of the `m_μ`,
  `μ` strictly dominated by `λ`, is nonzero.
* `RingHom.exists_map_eq_stableMacdonaldP_and_isDominanceOrthogonal_of_map_eq_zero`: `P_λ` is
  regular at `q = 0` with `t` transcendental over `ℚ`.
* `RingHom.exists_map_eq_stableMacdonaldP_and_isDominanceOrthogonal_of_abs_lt_one`: `P_λ` is
  regular at all parameters `|q| < 1`, `|t| < 1`, `t ≠ 0`, in an ordered field.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VI,
  Section 4, (4.7), p. 322, for the characterization of `P_λ` by triangularity and orthogonality,
  and (4.14), p. 324, for its specializations; Chapter III, Section 4, for the scalar product of the
  Hall–Littlewood functions.
-/

public section

open DirectSum TauCeti.SymmetricFunction

namespace TauCeti.Macdonald

variable {n : ℕ}

/-- **`P_λ` is orthogonal to the lower monomial symmetric functions**: over a field of
characteristic zero in which `t` is not a root of unity, if the eigenvalues of `D_n^1` separate `λ`
from the partitions that it strictly dominates, then `P_λ = m_λ + ∑_{μ ◁ λ} c_{λμ} m_μ` satisfies
`⟨P_λ, m_μ⟩_(q,t) = 0` for every `μ` strictly dominated by `λ`. Nothing is assumed about the
eigenvalues at two partitions different from `λ`. -/
theorem isDominanceOrthogonal_stableMacdonaldP {K : Type*} [Field K] [CharZero K] {q : K} {t : Kˣ}
    (ht : ∀ r, 0 < r → (t : K) ^ r ≠ 1) {lam : n.Partition}
    (hsep : ∀ ν, lam.StrictlyDominates ν →
      eigenvalue q (t : K) n 1 lam ≠ eigenvalue q (t : K) n 1 ν) :
    IsDominanceOrthogonal (fun r ↦ (1 - q ^ r) / (1 - (t : K) ^ r)) lam
      (stableMacdonaldP q t lam) where
  repr_self := stableMsymmBasis_repr_stableMacdonaldP_self fun ν hν ↦
    .mk0 _ (sub_ne_zero.2 (hsep ν hν))
  dominates _ := not_imp_comm.1 (stableMsymmBasis_repr_stableMacdonaldP_eq_zero q t)
  orthogonal μ hμ := by
    rw [← macdonaldHallInner_def]
    let := DominanceOrder.partitionPartialOrder (n := n)
    induction μ using WellFoundedLT.induction with | _ μ ih
    -- Compare the coefficients of `⟨P_λ, m_μ⟩` in `⟨E P_λ, m_μ⟩ = ⟨P_λ, E m_μ⟩`.
    have h := isSelfAdjoint_symmetricFunctionDifference q ht
      (of _ n (stableMacdonaldP q t lam)) (of _ n (stableMsymm K μ))
    simp only [symmetricFunctionDifference_of, stableDifference_stableMacdonaldP,
      ← stableMsymmBasis_repr_stableDifference_stableMsymm_self] at h
    rw [← (stableMsymmBasis K n).sum_repr (stableDifference q t n (stableMsymm K μ)), map_sum,
      map_sum, Finset.sum_eq_single μ ?_ (by simp)] at h
    · simp only [of_smul, map_smul, LinearMap.smul_apply, stableMsymmBasis_apply,
        stableMsymmBasis_repr_stableDifference_stableMsymm_self_eq_mul_eigenvalue_sub,
        smul_eq_mul] at h
      have h' : ((t⁻¹ : Kˣ) : K) ^ n * (eigenvalue q (t : K) n 1 lam - eigenvalue q (t : K) n 1 μ) *
          macdonaldHallInner K q t (of _ n (stableMacdonaldP q t lam)) (of _ n (stableMsymm K μ)) =
          0 := by
        linear_combination h
      simpa [sub_ne_zero.2 (hsep μ hμ)] using h'
    · intro ν _ hν
      rw [of_smul, map_smul, stableMsymmBasis_apply]
      by_cases hd : μ.Dominates ν
      · have hs := Nat.Partition.strictlyDominates_iff.2 ⟨hd, hν.symm⟩
        rw [ih ν (DominanceOrder.partition_lt_iff.2 ⟨hd, hν⟩) (_root_.trans hμ hs), smul_zero]
      · simp [hd]

section Specialization

variable {A K k : Type*} [CommRing A] [CommRing K] [IsDomain K] [Field k]

/-- **Regularity of `P_λ` where the Gram determinant is nonzero.** Let `q` and `t` be elements of a
ring `A`, with `t` a unit, let `φ : A →+* K` be a homomorphism to an integral domain, and let
`ψ : A →+* k` be a local homomorphism to a field of characteristic zero. Suppose that `ψ t` is not a
root of unity and that the Gram determinant of the `m_μ`, `μ` strictly dominated by `λ`, for the
`(ψ q, ψ t)`-scalar product is nonzero. If the eigenvalue of `D_n^1` at `λ` with parameters
`φ q, φ t` differs from those at the partitions that `λ` strictly dominates, then `P_λ(φ q, φ t)` is
the image of a symmetric function over `A`, which `ψ` maps to the dominance-orthogonal symmetric
function at `λ` for the `(ψ q, ψ t)`-scalar product. The latter is unique, by
`TauCeti.SymmetricFunction.existsUnique_isDominanceOrthogonal`. -/
theorem _root_.RingHom.exists_map_eq_stableMacdonaldP_and_isDominanceOrthogonal [CharZero k]
    (φ : A →+* K) (ψ : A →+* k) [IsLocalHom ψ] {q : A} {t : Aˣ} (ht : ∀ r, 0 < r → ψ t ^ r ≠ 1)
    {lam : n.Partition}
    (hD : dominanceGramDet (fun r ↦ (1 - ψ q ^ r) / (1 - ψ t ^ r)) lam ≠ 0)
    (hsep : ∀ ν, lam.StrictlyDominates ν →
      eigenvalue (φ q) (φ t) n 1 lam ≠ eigenvalue (φ q) (φ t) n 1 ν) :
    ∃ f : stableSymmetricSubmodule A n,
      stableSymmetricMap φ n f = stableMacdonaldP (φ q) (Units.map φ t) lam ∧
        IsDominanceOrthogonal (fun r ↦ (1 - ψ q ^ r) / (1 - ψ t ^ r)) lam
          (stableSymmetricMap ψ n f) := by
  -- The nonzero integers are units of `A`, since `ψ` is local.
  obtain ⟨_⟩ := nonempty_algebra_of_isUnit_natCast_succ (R := A) fun m ↦
    isUnit_of_map_unit ψ _ (IsUnit.mk0 _ (by simpa using Nat.cast_add_one_ne_zero (R := k) m))
  -- We compare over the fraction field of `K`, which contains the weights `(1 - qʳ) / (1 - tʳ)`.
  let j := algebraMap K (FractionRing K)
  let φ' := j.comp φ
  have : CharZero (FractionRing K) :=
    charZero_of_injective_ringHom (φ'.comp (algebraMap ℚ A)).injective
  -- The `1 - tʳ` are units of `A` too, so the weights come from elements `c r` of `A`.
  have hunit (r : ℕ) (hr : 0 < r) : IsUnit (1 - (t : A) ^ r) :=
    isUnit_of_map_unit ψ _ (IsUnit.mk0 _ (by simpa [sub_ne_zero] using (ht r hr).symm))
  have htφ (r : ℕ) (hr : 0 < r) : φ' t ^ r ≠ 1 := fun h ↦
    ((hunit r hr).map φ').ne_zero (by simp [h])
  choose! c hc using fun r hr ↦
    exists_eq_mul_left_of_dvd ((hunit r hr).dvd (a := 1 - q ^ r))
  have hcφ (r : ℕ) (hr : 0 < r) :=
    φ'.map_eq_one_sub_pow_div_one_sub_pow (hc r hr).symm (htφ r hr)
  have hcψ (r : ℕ) (hr : 0 < r) := ψ.map_eq_one_sub_pow_div_one_sub_pow (hc r hr).symm (ht r hr)
  have hDA : IsUnit (dominanceGramDet c lam) := isUnit_of_map_unit ψ _ <| by
    rw [ψ.map_dominanceGramDet, dominanceGramDet_congr hcψ]
    exact hD.isUnit
  obtain ⟨f, hf, -⟩ := existsUnique_isDominanceOrthogonal hDA
  refine ⟨f, ?_, (hf.map ψ).congr hcψ⟩
  have hj : Function.Injective j := IsFractionRing.injective K (FractionRing K)
  have hT : Units.map (j : K →* FractionRing K) (Units.map (φ : A →* K) t) =
      Units.map (φ' : A →* FractionRing K) t := Units.ext (by simp [φ'])
  have hsep' (ν) (hν : lam.StrictlyDominates ν) :
      eigenvalue (φ' q) (Units.map (φ' : A →* FractionRing K) t : FractionRing K) n 1 lam ≠
        eigenvalue (φ' q) (Units.map (φ' : A →* FractionRing K) t : FractionRing K) n 1 ν := by
    simpa [φ'] using hj.ne (hsep ν hν)
  have hP := isDominanceOrthogonal_stableMacdonaldP (by simpa using htφ) hsep'
  have hfP : stableSymmetricMap φ' n f = stableMacdonaldP (φ' q) (Units.map φ' t) lam := by
    refine (existsUnique_isDominanceOrthogonal ?_).unique ((hf.map φ').congr hcφ)
      (by simpa using hP)
    rw [← dominanceGramDet_congr hcφ, ← φ'.map_dominanceGramDet]
    exact hDA.map φ'
  -- The eigenvector equation descends to `K`, where it characterizes `P_λ`.
  refine eq_stableMacdonaldP hsep (by simp [hf.repr_self])
    (fun μ hμ ↦ hf.dominates μ fun h ↦ hμ (by simp [h])) (stableSymmetricMap_injective j hj ?_)
    (c := φ (∑ i ∈ Finset.range n, (q ^ (YoungDiagram.ofPartition lam).rowLen i - 1) *
      (↑t⁻¹ : A) ^ (i + 1)))
  rw [stableSymmetricMap_stableDifference, map_smulₛₗ, stableSymmetricMap_stableSymmetricMap, hT,
    hfP, ← RingHom.comp_apply, stableDifference_stableMacdonaldP]
  simp only [φ', RingHom.comp_apply, map_sum, map_mul, map_sub, map_pow, map_one,
    Units.coe_map_inv, MonoidHom.coe_ofClass]

/-- **`P_λ` is regular at `q = 0`**: let `φ : A →+* K` be a homomorphism to an integral domain, and
let `ψ : A →+* k` be a local homomorphism to a field of characteristic zero, such that `ψ q = 0` and
`ψ t` is transcendental over `ℚ`. If the eigenvalue of `D_n^1` at `λ` with parameters `φ q, φ t`
differs from those at the partitions that `λ` strictly dominates, then `P_λ(φ q, φ t)` is the image
of a symmetric function over `A`, which `ψ` maps to the dominance-orthogonal symmetric function at
`λ` for the scalar product `⟨p_μ, p_ν⟩ = δ_(μν) z_μ ∏ᵢ (1 - (ψ t)^μᵢ)⁻¹` of the Hall–Littlewood
functions. This is the value of `P_λ` at `q = 0`. -/
theorem _root_.RingHom.exists_map_eq_stableMacdonaldP_and_isDominanceOrthogonal_of_map_eq_zero
    [CharZero k] (φ : A →+* K) (ψ : A →+* k) [IsLocalHom ψ] {q : A} {t : Aˣ} (hq : ψ q = 0)
    (ht : Transcendental ℚ (ψ t)) {lam : n.Partition} (hsep : ∀ ν, lam.StrictlyDominates ν →
      eigenvalue (φ q) (φ t) n 1 lam ≠ eigenvalue (φ q) (φ t) n 1 ν) :
    ∃ f : stableSymmetricSubmodule A n,
      stableSymmetricMap φ n f = stableMacdonaldP (φ q) (Units.map φ t) lam ∧
        IsDominanceOrthogonal (fun r ↦ (1 - ψ t ^ r)⁻¹) lam (stableSymmetricMap ψ n f) := by
  have h (r : ℕ) (hr : 0 < r) : (1 - ψ q ^ r) / (1 - ψ t ^ r) = (1 - ψ t ^ r)⁻¹ := by
    simp [hq, hr.ne']
  obtain ⟨f, hf, hf'⟩ := φ.exists_map_eq_stableMacdonaldP_and_isDominanceOrthogonal (n := n) ψ
    (q := q) (fun r hr ↦ ht.pow_ne_one hr)
    (by
      rw [dominanceGramDet_congr h]
      exact dominanceGramDet_inv_one_sub_pow_ne_zero ht lam) hsep
  exact ⟨f, hf, hf'.congr h⟩

/-- **`P_λ` is regular for `|q| < 1` and `|t| < 1`**, `t ≠ 0`, in an ordered field `k`, where the
`(q, t)`-scalar product is positive definite: if `φ : A →+* K` is a homomorphism to an integral
domain, `ψ : A →+* k` is a local homomorphism such that `|ψ q| < 1` and `|ψ t| < 1`, and the
eigenvalue of `D_n^1` at `λ` with parameters `φ q, φ t` differs from those at the partitions that
`λ` strictly dominates, then `P_λ(φ q, φ t)` is the image of a symmetric function over `A`, which
`ψ` maps to the dominance-orthogonal symmetric function at `λ` for the `(ψ q, ψ t)`-scalar product.
-/
theorem _root_.RingHom.exists_map_eq_stableMacdonaldP_and_isDominanceOrthogonal_of_abs_lt_one
    [LinearOrder k] [IsStrictOrderedRing k] (φ : A →+* K) (ψ : A →+* k) [IsLocalHom ψ]
    {q : A} {t : Aˣ} (hq : |ψ q| < 1) (ht : |ψ t| < 1)
    {lam : n.Partition} (hsep : ∀ ν, lam.StrictlyDominates ν →
      eigenvalue (φ q) (φ t) n 1 lam ≠ eigenvalue (φ q) (φ t) n 1 ν) :
    ∃ f : stableSymmetricSubmodule A n,
      stableSymmetricMap φ n f = stableMacdonaldP (φ q) (Units.map φ t) lam ∧
        IsDominanceOrthogonal (fun r ↦ (1 - ψ q ^ r) / (1 - ψ t ^ r)) lam
          (stableSymmetricMap ψ n f) := by
  refine φ.exists_map_eq_stableMacdonaldP_and_isDominanceOrthogonal ψ (fun r hr h ↦
    (pow_lt_one₀ (abs_nonneg _) ht hr.ne').ne (by rw [← abs_pow, h, abs_one])) ?_ hsep
  refine dominanceGramDet_ne_zero_of_anisotropic ?_ lam
  rw [← macdonaldHallInner_def]
  exact (posDef_toQuadraticMap_macdonaldHallInner hq ht).anisotropic

end Specialization

end TauCeti.Macdonald
