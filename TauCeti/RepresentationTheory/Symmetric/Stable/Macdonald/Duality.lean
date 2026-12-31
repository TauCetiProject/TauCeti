/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.Macdonald.Basis
public import TauCeti.RepresentationTheory.Symmetric.Stable.Macdonald.Omega
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Dual.Basis
import TauCeti.RingTheory.AlgebraicIndependent.Inversion
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Inversion

/-!
# The dual Macdonald functions and conjugation of partitions

The dual Macdonald function `Q_λ(q,t)` is `P_λ(q,t)` divided by its squared norm for the
`(q,t)`-scalar product. Over a field of characteristic zero with algebraically independent
parameters these functions form the basis dual to the Macdonald basis in each degree.
In a fixed degree it suffices that neither parameter is a root of unity and the eigenvalues
of the first difference operator are pairwise distinct. Conjugation uses this separation
also for the swapped parameters.
The construction uses `LinearMap.BilinForm.dualBasis` for the restriction of the scalar product
to that degree. Pairing against `Q_λ` gives the coefficient of `P_λ`, and conversely.

Macdonald's endomorphism `ω_(q,t)` exchanges the two bases, swapping the parameters and
conjugating the partition. Its inverse is `ω_(t,q)`.
For the triangularity in this duality, the coefficient of `m_μ` in `ω_(q,t) Q_λ` is the
coefficient of `P_λ` in `e_μ`. The latter is zero unless `μ'` dominates `λ`, and is one
when `μ' = λ`, by the unitriangularity of both the elementary and the Macdonald functions
in the monomial basis.

Simultaneous inversion of unit parameters over a domain leaves `P_λ` fixed. At both parameter
pairs, the eigenvalue of the first difference operator at `λ` need only differ by a unit from
those at partitions strictly dominated by `λ`. The joint eigenpolynomials are preserved by
inversion (`TauCeti.Macdonald.forall_exists_difference_inv_inv_eq_iff`), so the same monic
triangular polynomial represents `P_λ` at both pairs. Over a field of characteristic zero,
the scalar product in degree `n` scales by `(t/q)^n`, so `b_λ` and `Q_λ` scale by `(q/t)^n`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995],
  Chapter VI, §§4–5, for the normalization and duality of the Macdonald functions.
-/

public section

namespace TauCeti.Macdonald

open TauCeti.SymmetricFunction

variable {n : ℕ} {K : Type*} [Field K] [CharZero K]

/-- The normalization factor `b_λ(q,t) = ⟨P_λ, P_λ⟩_(q,t)⁻¹`. It is zero if the norm vanishes. -/
noncomputable def macdonaldB (q : K) (t : Kˣ) (lam : n.Partition) : K :=
  (macdonaldHallInner K q t (DirectSum.of _ n (stableMacdonaldP q t lam))
    (DirectSum.of _ n (stableMacdonaldP q t lam)))⁻¹

/-- The defining inverse norm of the Macdonald normalization factor. -/
theorem macdonaldB_def (q : K) (t : Kˣ) (lam : n.Partition) :
    macdonaldB q t lam = (macdonaldHallInner K q t (DirectSum.of _ n (stableMacdonaldP q t lam))
      (DirectSum.of _ n (stableMacdonaldP q t lam)))⁻¹ :=
  (rfl)

/-- The dual Macdonald function `Q_λ(q,t) = b_λ(q,t) P_λ(q,t)`. As for `stableMacdonaldP`,
agreement with the classical function is asserted for generic parameters. In particular this
definition returns zero at a vanishing norm. -/
noncomputable def stableMacdonaldQ (q : K) (t : Kˣ) (lam : n.Partition) :
    stableSymmetricSubmodule K n :=
  macdonaldB q t lam • stableMacdonaldP q t lam

/-- The normalization relating the two Macdonald functions. -/
theorem stableMacdonaldQ_def (q : K) (t : Kˣ) (lam : n.Partition) :
    stableMacdonaldQ q t lam = macdonaldB q t lam • stableMacdonaldP q t lam :=
  (rfl)

section DualBasis

variable {q : K} {t : Kˣ} (hq : ∀ r, 0 < r → q ^ r ≠ 1)
  (ht : ∀ r, 0 < r → (t : K) ^ r ≠ 1)
  (hinj : Function.Injective (eigenvalue q (t : K) n 1 : n.Partition → K))
include hq ht hinj

/-- The Macdonald normalization factor is nonzero under eigenvalue separation when neither
parameter is a root of unity. -/
theorem macdonaldB_ne_zero (lam : n.Partition) : macdonaldB q t lam ≠ 0 := by
  rw [macdonaldB_def]
  exact inv_ne_zero (macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldP_self_ne_zero
    hq ht hinj lam)

/-- The basis of the symmetric functions of degree `n` formed by the `Q_λ(q,t)`. -/
noncomputable def stableMacdonaldQBasis :
    Module.Basis n.Partition K (stableSymmetricSubmodule K n) :=
  LinearMap.BilinForm.dualBasis (V := stableSymmetricSubmodule K n) (K := K) _
    (nondegenerate_macdonaldHallInner_compl₁₂_lof hq ht n)
    (stableMacdonaldPBasis (isUnit_eigenvalue_one_sub_of_strictlyDominates hinj))

/-- The vectors of the dual Macdonald basis are the functions `Q_λ`. -/
@[simp]
theorem stableMacdonaldQBasis_apply (lam : n.Partition) :
    stableMacdonaldQBasis hq ht hinj lam = stableMacdonaldQ q t lam := by
  rw [stableMacdonaldQBasis, LinearMap.BilinForm.dualBasis_apply_of_isOrthoᵢ _ _
    (isOrthoᵢ_stableMacdonaldPBasis hq ht hinj)]
  simp only [stableMacdonaldPBasis_apply, LinearMap.compl₁₂_apply, DirectSum.lof_eq_of,
    stableMacdonaldQ_def, macdonaldB_def]

/-- Pairing with `Q_μ` extracts the coefficient of `P_μ`. -/
theorem macdonaldHallInner_of_of_stableMacdonaldQ (x : stableSymmetricSubmodule K n)
    (μ : n.Partition) :
    macdonaldHallInner K q t (DirectSum.of _ n x) (DirectSum.of _ n (stableMacdonaldQ q t μ)) =
      (stableMacdonaldPBasis (isUnit_eigenvalue_one_sub_of_strictlyDominates hinj)).repr x μ := by
  rw [← stableMacdonaldQBasis_apply hq ht hinj, stableMacdonaldQBasis,
    LinearMap.BilinForm.repr_apply_eq_apply_dualBasis (V := stableSymmetricSubmodule K n)
      (nondegenerate_macdonaldHallInner_compl₁₂_lof hq ht n)]
  simp only [LinearMap.compl₁₂_apply, DirectSum.lof_eq_of]
  exact (isSymm_macdonaldHallInner q t).eq _ _

/-- **Duality of the Macdonald functions** for the `(q,t)`-scalar product. -/
theorem macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldQ (lam μ : n.Partition) :
    macdonaldHallInner K q t (DirectSum.of _ n (stableMacdonaldP q t lam))
      (DirectSum.of _ n (stableMacdonaldQ q t μ)) = if lam = μ then 1 else 0 := by
  rw [← stableMacdonaldQBasis_apply hq ht hinj, stableMacdonaldQBasis]
  simpa only [LinearMap.compl₁₂_apply, DirectSum.lof_eq_of, stableMacdonaldPBasis_apply] using
    LinearMap.BilinForm.apply_dualBasis_right (V := stableSymmetricSubmodule K n)
      (nondegenerate_macdonaldHallInner_compl₁₂_lof hq ht n)
      ((isSymm_macdonaldHallInner q t).compl₁₂ _)
      (stableMacdonaldPBasis (isUnit_eigenvalue_one_sub_of_strictlyDominates hinj)) lam μ

/-- Pairing with `P_μ` extracts the coefficient of `Q_μ`. -/
theorem macdonaldHallInner_of_of_stableMacdonaldP_eq_repr (x : stableSymmetricSubmodule K n)
    (μ : n.Partition) :
    macdonaldHallInner K q t (DirectSum.of _ n x) (DirectSum.of _ n (stableMacdonaldP q t μ)) =
      (stableMacdonaldQBasis hq ht hinj).repr x μ := by
  simp only [stableMacdonaldQBasis, LinearMap.BilinForm.dualBasis_repr_apply,
    LinearMap.compl₁₂_apply, DirectSum.lof_eq_of, stableMacdonaldPBasis_apply]

end DualBasis

section Conjugation

/-- The monomial coordinates of the image of `Q_λ` under Macdonald's endomorphism are
the coefficients of `P_λ` in the products of elementary symmetric functions. -/
theorem stableMsymmBasis_repr_macdonaldOmega_of_stableMacdonaldQ
    {q : K} {t : Kˣ} (hq : ∀ r, 0 < r → q ^ r ≠ 1) (ht : ∀ r, 0 < r → (t : K) ^ r ≠ 1)
    (hinj : Function.Injective (eigenvalue q (t : K) n 1 : n.Partition → K))
    (lam μ : n.Partition) :
    (stableMsymmBasis K n).repr
        (macdonaldOmega K q t (DirectSum.of _ n (stableMacdonaldQ q t lam)) n) μ =
      (stableMacdonaldPBasis (isUnit_eigenvalue_one_sub_of_strictlyDominates hinj)).repr
        (stableEsymmPart K μ) lam := by
  rw [← stableHallInner_stableHsymmPart_left, ← hallInner_of_of, of_macdonaldOmega_of]
  rw [macdonaldOmega_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← hallInner_omega_left,
    omega_of_stableHsymmPart, hallInner_psumScale_right]
  rw [← macdonaldHallInner_of_of_stableMacdonaldQ hq ht hinj, macdonaldHallInner_def]

variable {q t : Kˣ} (hq : ∀ r, 0 < r → (q : K) ^ r ≠ 1)
  (ht : ∀ r, 0 < r → (t : K) ^ r ≠ 1)
  (hinj : Function.Injective (eigenvalue (q : K) (t : K) n 1 : n.Partition → K))
include hq ht hinj

/-- The image of `Q_(λ')` is monic triangular at `λ`: outside the strictly lower terms its
monomial coordinates are those of `e_μ` at `λ'`. -/
private theorem repr_omegaQ_of_not_strictlyDominates {lam μ : n.Partition}
    (h : ¬ lam.StrictlyDominates μ) :
    (stableMsymmBasis K n).repr
        (macdonaldOmega K q t (DirectSum.of _ n (stableMacdonaldQ (q : K) t lam.conjugate)) n) μ =
      (μ.zeroOneMatrixCount lam.conjugate : K) := by
  rw [stableMsymmBasis_repr_macdonaldOmega_of_stableMacdonaldQ hq ht hinj,
    stableMacdonaldPBasis_repr_eq_of_forall_strictlyDominates,
    stableMsymmBasis_repr_stableEsymmPart]
  intro ν hν
  have hz : μ.zeroOneMatrixCount ν = 0 := by
    by_contra hn
    have hle := Nat.Partition.zeroOneMatrixCount_ne_zero_iff.mp hn
    obtain ⟨h₁, h₂⟩ := Nat.Partition.strictlyDominates_iff.mp hν
    have hlt : μ.conjugate.StrictlyDominates lam.conjugate :=
      Nat.Partition.strictlyDominates_iff.mpr
        ⟨hle.trans h₁, fun he ↦ h₂ (h₁.antisymm (he ▸ hle))⟩
    exact h (by simpa only [Nat.Partition.conjugate_conjugate] using hlt.conjugate)
  rw [stableMsymmBasis_repr_stableEsymmPart, hz, Nat.cast_zero]

variable (hinj' : Function.Injective (eigenvalue (t : K) (q : K) n 1 : n.Partition → K))
include hinj'

/-- **Macdonald duality for `Q`**: the image of `Q_λ(q,t)` under `ω_(q,t)` is `P_(λ')(t,q)`. -/
theorem macdonaldOmega_of_stableMacdonaldQ (lam : n.Partition) :
    macdonaldOmega K q t (DirectSum.of _ n (stableMacdonaldQ (q : K) t lam)) =
      DirectSum.of _ n (stableMacdonaldP (t : K) q lam.conjugate) := by
  let f (μ : n.Partition) :=
    macdonaldOmega K q t (DirectSum.of _ n (stableMacdonaldQ (q : K) t μ.conjugate)) n
  have hf (μ : n.Partition) : DirectSum.of _ n (f μ) =
      macdonaldOmega K q t (DirectSum.of _ n (stableMacdonaldQ (q : K) t μ.conjugate)) :=
    of_macdonaldOmega_of _ _ _
  suffices f lam.conjugate = stableMacdonaldP (t : K) q lam.conjugate by
    rw [← this, hf, Nat.Partition.conjugate_conjugate]
  apply eq_stableMacdonaldP_of_macdonaldHallInner_eq_zero ht hq hinj'
  · intro μ
    rw [repr_omegaQ_of_not_strictlyDominates hq ht hinj (lam := μ) (μ := μ) (by simp)]
    simp
  · intro μ ν hne
    by_contra h
    have hz : ν.zeroOneMatrixCount μ.conjugate = 0 := by
      simpa only [← not_ne_iff, Nat.Partition.zeroOneMatrixCount_ne_zero_iff,
        Nat.Partition.conjugate_dominates_conjugate_iff] using h
    apply hne
    rw [repr_omegaQ_of_not_strictlyDominates hq ht hinj
      (fun hs ↦ h (Nat.Partition.strictlyDominates_iff.mp hs).1), hz, Nat.cast_zero]
  · intro μ ν h
    have hne := (Nat.Partition.strictlyDominates_iff.mp h.conjugate).2.symm
    rw [hf, hf, macdonaldHallInner_macdonaldOmega_macdonaldOmega, stableMacdonaldQ_def,
      DirectSum.of_smul, map_smul, LinearMap.smul_apply,
      macdonaldHallInner_of_stableMacdonaldP_of_stableMacdonaldQ hq ht hinj,
      ite_eq_right hne, smul_zero]

/-- **Macdonald duality for `P`**: the image of `P_λ(q,t)` under `ω_(q,t)` is `Q_(λ')(t,q)`. -/
theorem macdonaldOmega_of_stableMacdonaldP (lam : n.Partition) :
    macdonaldOmega K q t (DirectSum.of _ n (stableMacdonaldP q t lam)) =
      DirectSum.of _ n (stableMacdonaldQ (t : K) q lam.conjugate) := by
  have h := macdonaldOmega_of_stableMacdonaldQ ht hq hinj' hinj lam.conjugate
  rw [Nat.Partition.conjugate_conjugate] at h
  rw [← h, macdonaldOmega_macdonaldOmega ht hq]

end Conjugation

section Inversion

/-- **Simultaneous inversion of the parameters** leaves `P_λ` fixed over a domain when the
first difference operator separates `λ` by units from the partitions it strictly dominates
at both parameter pairs. -/
theorem stableMacdonaldP_inv_inv {R : Type*} [CommRing R] [IsDomain R] {q t : Rˣ}
    {lam : n.Partition}
    (hsep : ∀ ν, lam.StrictlyDominates ν →
      IsUnit (eigenvalue (q : R) (t : R) n 1 lam - eigenvalue (q : R) (t : R) n 1 ν))
    (hsep' : ∀ ν, lam.StrictlyDominates ν →
      IsUnit (eigenvalue (↑q⁻¹ : R) (↑t⁻¹ : R) n 1 lam - eigenvalue (↑q⁻¹ : R) (↑t⁻¹ : R) n 1 ν)) :
    stableMacdonaldP (↑q⁻¹ : R) t⁻¹ lam = stableMacdonaldP (q : R) t lam := by
  apply stableSymmetricProj_injective (d := n) le_rfl
  apply Subtype.ext
  symm
  apply (eq_stableSymmetricProj_stableMacdonaldP_iff hsep' n).2
  obtain ⟨htri, heig⟩ := (eq_stableSymmetricProj_stableMacdonaldP_iff hsep n).1 rfl
  exact ⟨htri, forall_exists_difference_inv_inv_eq_iff.2 heig⟩

variable {q t : Kˣ} {lam : n.Partition}
  (hsep : ∀ ν, lam.StrictlyDominates ν →
    IsUnit (eigenvalue (q : K) (t : K) n 1 lam - eigenvalue (q : K) (t : K) n 1 ν))
  (hsep' : ∀ ν, lam.StrictlyDominates ν →
    IsUnit (eigenvalue (↑q⁻¹ : K) (↑t⁻¹ : K) n 1 lam - eigenvalue (↑q⁻¹ : K) (↑t⁻¹ : K) n 1 ν))
include hsep hsep'

/-- Under simultaneous inversion the inverse squared norm scales by `(q/t)^n`. -/
theorem macdonaldB_inv_inv :
    macdonaldB (↑q⁻¹ : K) t⁻¹ lam = ((q : K) / t) ^ n * macdonaldB (q : K) t lam := by
  rw [macdonaldB_def, stableMacdonaldP_inv_inv hsep hsep', Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val, macdonaldHallInner_inv_inv_of_of q.ne_zero t.ne_zero]
  simp only [mul_inv, ← inv_pow, inv_div, macdonaldB_def]

/-- Under simultaneous inversion the dual Macdonald functions scale by `(q/t)^n`. -/
theorem stableMacdonaldQ_inv_inv :
    stableMacdonaldQ (↑q⁻¹ : K) t⁻¹ lam = ((q : K) / t) ^ n • stableMacdonaldQ (q : K) t lam := by
  rw [stableMacdonaldQ_def, macdonaldB_inv_inv hsep hsep',
    stableMacdonaldP_inv_inv hsep hsep', mul_smul, stableMacdonaldQ_def]

end Inversion

omit [CharZero K] in
/-- Algebraic independence gives eigenvalue separation at both parameter pairs, hence
simultaneous inversion fixes `P_λ` over the generic parameter field. -/
theorem stableMacdonaldP_inv_inv_of_algebraicIndependent
    {k : Type*} [CommRing k] [Algebra k K] {q : K} {t : Kˣ}
    (hqt : AlgebraicIndependent k ![q, (t : K)]) (lam : n.Partition) :
    stableMacdonaldP q⁻¹ t⁻¹ lam = stableMacdonaldP q t lam := by
  have hi : AlgebraicIndependent k ![q⁻¹, (↑t⁻¹ : K)] := by
    convert hqt.inv using 1
    ext i
    fin_cases i <;> simp
  have : Nontrivial k := (algebraMap k K).domain_nontrivial
  have hq₀ : q ≠ 0 := by simpa using hqt.ne_zero 0
  exact stableMacdonaldP_inv_inv (q := Units.mk0 q hq₀) (t := t)
    (isUnit_eigenvalue_one_sub_of_strictlyDominates (eigenvalue_one_injective hqt) lam)
    (isUnit_eigenvalue_one_sub_of_strictlyDominates (eigenvalue_one_injective hi) lam)

end TauCeti.Macdonald
