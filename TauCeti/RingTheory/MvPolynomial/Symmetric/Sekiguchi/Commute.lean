/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.JackLaplaceBeltrami.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Sekiguchi
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.Commute
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.JackDegeneration
import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference.SekiguchiDegeneration

/-!
# Sekiguchi's differential operators commute

Sekiguchi's differential operators `S(u)` with parameter `α` (`TauCeti.Jack.sekiguchi`) commute
with each other, for different values of `u`, on the symmetric polynomials in `N` variables. They
also commute there with Stanley's Laplace–Beltrami operator `D(α)`
(`TauCeti.Jack.laplaceBeltrami`). Both statements hold over every commutative ring and for all
values of the parameters. They can fail for polynomials that are not symmetric, on which `S(u)` is
extended by a choice.

Commutation is what makes the monic dominance-triangular eigenvectors of `D(α)`, such as the Jack
polynomials for generic `α`, eigenvectors of the whole family `S(u)`; see
`TauCeti.Jack.sekiguchi_eq_smul_of_laplaceBeltrami_eq_smul` for the precise conditions.

## Main results

* `TauCeti.Jack.sekiguchi_commutes`: `S(u) S(v) f = S(v) S(u) f` for symmetric `f`.
* `TauCeti.Jack.laplaceBeltrami_commutes_sekiguchi`: `D(α) S(u) f = S(u) D(α) f` for symmetric `f`.

## Proof

Macdonald's difference operators `D_N^r(q, t)` commute (`TauCeti.Macdonald.differenceEnd_commute`).
For `q = 1 + α h` and `t = 1 + h`, and on the symmetric polynomials homogeneous of degree `n`, the
operator `S(u)` is, up to sign, the coefficient of the lowest power of `h` in a linear combination
of the `D_N^r`, and `α D(α)` is that of `D_N^1` minus a scalar depending on `n`. Lowest coefficients
of commuting operators commute. The parameters are taken to be indeterminates over `ℤ`, and
specialized afterwards. This proves the statements for the Schur polynomials, which are defined over
`ℤ` and span the symmetric polynomials.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §3, Example 3, pp. 319–320, for the operators as limits of Macdonald's
  difference operators.
* J. Sekiguchi, *Zonal spherical functions on some symmetric spaces*, Publ. RIMS Kyoto Univ. 12
  (1977), Suppl., 455–459, for the operators `S(u)`.
* R. P. Stanley, *Some combinatorial properties of Jack symmetric functions*, Adv. Math. 77
  (1989), 76–115, §3, for the operator `D(α)`.
-/

public section

open MvPolynomial Finset YoungDiagram

namespace TauCeti.Jack

variable {R S : Type*} [CommRing R] [CommRing S] {n N : ℕ}

/-- **Leading terms of commuting operators commute.** Let `T` and `T'` commute on the symmetric
polynomials homogeneous of degree `|μ|`, and suppose that `T = c G` and `T' = c' G'` with nonzero
scalars `c` and `c'`, where `G` and `G'` induce `L` and `L'` under the change of coefficients `φ`.
Then `L` and `L'` commute at the Schur polynomial `s_μ`. -/
private theorem apply_apply_diagramSchurPoly_comm_of_commute [IsDomain R] (φ : R →+* S)
    (μ : YoungDiagram) {T T' : Module.End R (symmetricHomogeneousSubmodule (Fin N) R μ.card)}
    (hT : Commute T T') {c c' : R} (hc : c ≠ 0) (hc' : c' ≠ 0)
    {L L' : MvPolynomial (Fin N) S → MvPolynomial (Fin N) S}
    (h : ∀ p, ∃ g : symmetricHomogeneousSubmodule (Fin N) R μ.card, T p = c • g ∧
      map φ (g : MvPolynomial (Fin N) R) = L (map φ (p : MvPolynomial (Fin N) R)))
    (h' : ∀ p, ∃ g : symmetricHomogeneousSubmodule (Fin N) R μ.card, T' p = c' • g ∧
      map φ (g : MvPolynomial (Fin N) R) = L' (map φ (p : MvPolynomial (Fin N) R))) :
    L (L' (diagramSchurPoly N S μ)) = L' (L (diagramSchurPoly N S μ)) := by
  let p : symmetricHomogeneousSubmodule (Fin N) R μ.card :=
    ⟨diagramSchurPoly N R μ, mem_symmetricHomogeneousSubmodule.2
      ⟨diagramSchurPoly_mem_symmetricSubalgebra N R μ, isHomogeneous_diagramSchurPoly⟩⟩
  obtain ⟨g, hg, hgL⟩ := h p
  obtain ⟨g', hg', hgL'⟩ := h' p
  obtain ⟨k, hk, hkL⟩ := h g'
  obtain ⟨k', hk', hkL'⟩ := h' g
  have hkk : k = k' := by
    refine smul_right_injective _ (mul_ne_zero hc' hc) ?_
    simpa only [mul_apply_eq_comp, hg, hg', map_smul, hk, hk', smul_smul, mul_comm c c'] using
      LinearMap.congr_fun hT.eq p
  rw [← map_diagramSchurPoly φ, ← hgL', ← hkL, hkk, hkL', hgL]

/-- Two endomorphisms commute on the symmetric polynomials if they commute on the Schur
polynomials, which span them. -/
private theorem apply_apply_comm_of_diagramSchurPoly {L L' : Module.End R (MvPolynomial (Fin N) R)}
    (h : ∀ μ : YoungDiagram,
      L (L' (diagramSchurPoly N R μ)) = L' (L (diagramSchurPoly N R μ)))
    {f : MvPolynomial (Fin N) R} (hf : f.IsSymmetric) : L (L' f) = L' (L f) := by
  have := map_mem_of_forall_symmetricDiagramSchurPoly
    ((L * L' - L' * L) ∘ₗ (symmetricSubalgebra (Fin N) R).val.toLinearMap) (T := ⊥)
    (fun μ ↦ by simp [h]) ⟨f, hf⟩
  simpa [sub_eq_zero] using this

section Lift

variable [IsDomain R] {h : R} (φ : R →+* S)

/-- The combination `∑_{r ≤ N} (-(1 + u h))^r D_N^r` of Macdonald's operators at `q = 1 + α h` and
`t = 1 + h`, whose leading term in `h` is `(-h)^N S(u)`. -/
private noncomputable def sekiguchiLift (N n : ℕ) (h α u : R) :
    Module.End R (symmetricHomogeneousSubmodule (Fin N) R n) :=
  ∑ r ∈ range (N + 1), (-(1 + u * h)) ^ r • Macdonald.differenceEnd N (1 + α * h) (1 + h) r n

/-- `sekiguchiLift` commutes with Macdonald's operators at the same parameters. -/
private theorem commute_differenceEnd_sekiguchiLift (h α u : R) (r : ℕ) :
    Commute (Macdonald.differenceEnd N (1 + α * h) (1 + h) r n) (sekiguchiLift N n h α u) := by
  rw [sekiguchiLift]
  exact Commute.sum_right _ _ _ fun _ _ ↦
    (Macdonald.differenceEnd_commute _ _ r _ n).smul_right _

/-- The operators `sekiguchiLift` for different values of `u` commute. -/
private theorem commute_sekiguchiLift_sekiguchiLift (h α u v : R) :
    Commute (sekiguchiLift N n h α u) (sekiguchiLift N n h α v) := by
  rw [sekiguchiLift]
  exact Commute.sum_left _ _ _ fun r _ ↦
    (commute_differenceEnd_sekiguchiLift h α v r).smul_left _

/-- The leading term of `sekiguchiLift` is Sekiguchi's operator. -/
private theorem exists_sekiguchiLift_eq_smul (hφ : φ h = 0) (α u : R)
    (p : symmetricHomogeneousSubmodule (Fin N) R n) :
    ∃ g : symmetricHomogeneousSubmodule (Fin N) R n, sekiguchiLift N n h α u p = (-h) ^ N • g ∧
      map φ (g : MvPolynomial (Fin N) R) =
        sekiguchi (φ α) (φ u) (map φ (p : MvPolynomial (Fin N) R)) := by
  simpa [sekiguchiLift] using
    Macdonald.exists_sum_smul_differenceEnd_eq_and_map_eq_sekiguchi_map φ hφ
      (q := 1 + α * h) (t := 1 + h) (v := 1 + u * h) (α := α) (u := u)
      (by simp) (by simp) (by simp) p

/-- Macdonald's operator `D_N^1` at `q = 1 + α (α h)` and `t = 1 + α h`, minus its scalar part up to
second order. Its leading term in `h` is `α (α h)² D(α)`; with `α h` in place of `h`, the remainder
is divisible by the factor `α` too. -/
private noncomputable def laplaceBeltramiLift (N n : ℕ) (h α : R) :
    Module.End R (symmetricHomogeneousSubmodule (Fin N) R n) :=
  Macdonald.differenceEnd N (1 + α * (α * h)) (1 + α * h) 1 n -
    (N + (N.choose 2 + α * n) * (α * h) + N.choose 3 * (α * h) ^ 2 : R) • 1

/-- `laplaceBeltramiLift` and `sekiguchiLift` commute. -/
private theorem commute_laplaceBeltramiLift_sekiguchiLift (h α u : R) :
    Commute (laplaceBeltramiLift N n h α) (sekiguchiLift N n (α * h) α u) := by
  rw [laplaceBeltramiLift]
  exact Commute.sub_left (R := Module.End R (symmetricHomogeneousSubmodule (Fin N) R n))
    (commute_differenceEnd_sekiguchiLift _ _ _ 1) ((Commute.one_left _).smul_left _)

/-- The leading term of `laplaceBeltramiLift` is the Laplace–Beltrami operator. -/
private theorem exists_laplaceBeltramiLift_eq_smul {α : R} (hα : α ≠ 0) (h0 : h ≠ 0)
    (hφ : φ h = 0) (p : symmetricHomogeneousSubmodule (Fin N) R n) :
    ∃ g : symmetricHomogeneousSubmodule (Fin N) R n,
      laplaceBeltramiLift N n h α p = (α * (α * h) ^ 2) • g ∧
      map φ (g : MvPolynomial (Fin N) R) =
        laplaceBeltrami (φ α) (map φ (p : MvPolynomial (Fin N) R)) := by
  obtain ⟨hp, hpn⟩ := mem_symmetricHomogeneousSubmodule.1 p.property
  obtain ⟨k, hk⟩ := Macdonald.C_pow_three_dvd_sub_of_algebraMap_eq_difference_one
    (h := α * h) (q := 1 + α * (α * h)) (t := 1 + α * h) (α := α) (β := 0) (b := 0)
    (by simp) (by simp) hp hpn (Macdonald.algebraMap_differenceEnd_apply _ _ 1 n p)
  have hsum : (laplaceBeltramiLift N n h α p : MvPolynomial (Fin N) R) =
      (α * (α * h) ^ 2) • (laplaceBeltrami α (p : MvPolynomial (Fin N) R) + C h * k) := by
    rw [laplaceBeltramiLift, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
      Submodule.coe_sub, Submodule.coe_smul, smul_eq_C_mul, smul_eq_C_mul]
    simp only [C_mul, C_pow, zero_mul, add_zero] at hk ⊢
    linear_combination hk
  exact ⟨⟨_, (IsRegular.of_ne_zero (by simp [hα, h0])
    ).left.smul_mem_symmetricHomogeneousSubmodule_iff.1 (hsum ▸ Subtype.prop _)⟩,
    Subtype.ext hsum, by simp [hφ, laplaceBeltrami_map]⟩

end Lift

/-- **Sekiguchi's operators commute** on symmetric polynomials: `S(u) S(v) f = S(v) S(u) f` for
every symmetric polynomial `f` in `N` variables, over any commutative ring and for all `α`, `u`
and `v`. -/
theorem sekiguchi_commutes (α u v : R) {f : MvPolynomial (Fin N) R} (hf : f.IsSymmetric) :
    sekiguchi α u (sekiguchi α v f) = sekiguchi α v (sekiguchi α u f) := by
  refine apply_apply_comm_of_diagramSchurPoly (fun μ ↦ ?_) hf
  let φ := (aeval ![0, α, u, v] : MvPolynomial (Fin 4) ℤ →ₐ[ℤ] R).toRingHom
  have hne : (-X 0 : MvPolynomial (Fin 4) ℤ) ^ N ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 (X_ne_zero 0))
  simpa [φ] using apply_apply_diagramSchurPoly_comm_of_commute φ μ
    (commute_sekiguchiLift_sekiguchiLift (X 0) (X 1) (X 2) (X 3)) hne hne
    (exists_sekiguchiLift_eq_smul φ (by simp [φ]) (X 1) (X 2))
    (exists_sekiguchiLift_eq_smul φ (by simp [φ]) (X 1) (X 3))

/-- **The Laplace–Beltrami operator commutes with Sekiguchi's operators** on symmetric polynomials:
`D(α) S(u) f = S(u) D(α) f` for every symmetric polynomial `f` in `N` variables, over any
commutative ring and for all `α` and `u`. -/
theorem laplaceBeltrami_commutes_sekiguchi (α u : R) {f : MvPolynomial (Fin N) R}
    (hf : f.IsSymmetric) :
    laplaceBeltrami α (sekiguchi α u f) = sekiguchi α u (laplaceBeltrami α f) := by
  refine apply_apply_comm_of_diagramSchurPoly (fun μ ↦ ?_) hf
  let φ := (aeval ![0, α, u] : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] R).toRingHom
  simpa [φ] using apply_apply_diagramSchurPoly_comm_of_commute φ μ
    (commute_laplaceBeltramiLift_sekiguchiLift (X 0) (X 1) (X 2)) (by simp)
    (pow_ne_zero _ (by simp))
    (exists_laplaceBeltramiLift_eq_smul φ (X_ne_zero 1) (X_ne_zero 0) (by simp [φ]))
    (exists_sekiguchiLift_eq_smul φ (by simp [φ]) (X 1) (X 2))

end TauCeti.Jack
