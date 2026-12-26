/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.QuotSMulTop
import TauCeti.LinearAlgebra.Dual.FiniteProjective
import TauCeti.RingTheory.QuotSMulTop

/-!
# Consequences of the equational criterion for flatness

Let `p : F → V` be a surjection from a projective module onto a flat module. By the equational
criterion for flatness, each element of the kernel of `p` is killed by an endomorphism of `F`
over `V`.

The equational criterion also has a relative form. Let `J` be an ideal of `R` with `M ⧸ J M` flat
over `R ⧸ J`. A solution modulo `J M` of a finite system of linear forms is then, modulo `J M`, a
combination of solutions of the system modulo `J`.

## Main results

* `Module.Flat.exists_comp_eq_and_apply_eq_zero`: if `p m = 0`, then some endomorphism `h` of `F`
  satisfies `p ∘ h = p` and `h m = 0`.
* `Module.Flat.exists_sub_sum_smul_mem_of_sum_smul_mem`: the relative equational criterion modulo
  an ideal `J`.
* `Module.Flat.exists_eq_sum_smul_add_smul_of_sum_smul_mem`: its case `J = (x)`, with the error
  term written as `x` times a vector.
* `Module.Flat.isTrivialRelation_of_isTrivialRelation_smul`: if `M ⧸ x M` is flat over `R ⧸ (x)`
  and `x` is regular on `R` and `M`, a vector `v` with `x • v` a trivial relation is itself a
  trivial relation. In terms of `Tor`, `x` is a nonzerodivisor on `Tor₁ ^ R (R ⧸ I, M)` for
  every finitely generated ideal `I`.

## References

* [The Stacks Project, Tag 058D](https://stacks.math.columbia.edu/tag/058D), the equational
  criterion for flatness in terms of maps from free modules.
-/

public section

open Pointwise

namespace Module.Flat

/-- For a surjection `p : F → V` from a projective module onto a flat module, each `m` in the
kernel of `p` is killed by some endomorphism `h` of `F` over `V`. -/
theorem exists_comp_eq_and_apply_eq_zero {R V F : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Flat R V] [AddCommGroup F] [Module R F] [Module.Projective R F] {p : F →ₗ[R] V}
    (hp : Function.Surjective p) {m : F} (hm : p m = 0) :
    ∃ h : F →ₗ[R] F, p ∘ₗ h = p ∧ h m = 0 := by
  -- The dual basis lemma writes `m` as a finite combination `∑ⱼ φⱼ(m) bⱼ`. The map `q` takes the
  -- coefficients `φⱼ` and `i` forms the combination of the `bⱼ`.
  obtain ⟨_, b, φ, hm'⟩ := TauCeti.exists_sum_dual_smul_eq_self (R := R) m
  let q := LinearMap.pi φ
  let i := Fintype.linearCombination R b
  have hi : i (q m) = m := by simpa [i, q, Fintype.linearCombination_apply] using hm'
  -- By flatness `p ∘ i` factors as `y ∘ a` through a free module, with `a (q m) = 0`.
  obtain ⟨n, a, y, hy, ha⟩ := exists_factorization_of_apply_eq_zero_of_free (f := q m) (x := p ∘ₗ i)
    (by rw [LinearMap.comp_apply, hi, hm])
  obtain ⟨y', rfl⟩ := Module.projective_lifting_property p y hp
  have hp' : p ∘ₗ (y' ∘ₗ a - i) = 0 := by
    rw [LinearMap.comp_sub, ← LinearMap.comp_assoc, ← hy, sub_self]
  refine ⟨LinearMap.id + (y' ∘ₗ a - i) ∘ₗ q, ?_, by simp [ha, hi]⟩
  rw [LinearMap.comp_add, ← LinearMap.comp_assoc, hp', LinearMap.zero_comp, add_zero,
    LinearMap.comp_id]

section Relative

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Flatness modulo `J`** for systems of relations: if `M ⧸ J M` is flat over `R ⧸ J` and `v`
solves the system of linear forms `f` modulo `J M`, then modulo `J M` it is a combination
`∑ t, A · t • Y t` of vectors `A · t : ι → R` solving the system modulo `J`. -/
theorem exists_sub_sum_smul_mem_of_sum_smul_mem {J : Ideal R}
    [Flat (R ⧸ J) (M ⧸ J • (⊤ : Submodule R M))] {ι κ : Type*} [Fintype ι] [Finite κ]
    (f : κ → ι → R) (v : ι → M) (hv : ∀ s, ∑ i, f s i • v i ∈ J • (⊤ : Submodule R M)) :
    ∃ (k : ℕ) (A : ι → Fin k → R) (Y : Fin k → M),
      (∀ i, v i - ∑ t, A i t • Y t ∈ J • (⊤ : Submodule R M)) ∧ ∀ s t, ∑ i, f s i * A i t ∈ J := by
  classical
  have := Fintype.ofFinite κ
  let Q := J • (⊤ : Submodule R M)
  have hmk (r : R) (m : M) : Ideal.Quotient.mk J r • Q.mkQ m = Q.mkQ (r • m) :=
    Module.Quotient.mk_smul_mk M J r m
  -- The reduction of `v` vanishes on the image of the reduced system, so it factors through a
  -- finite free module killing that image.
  let x : (ι → R ⧸ J) →ₗ[R ⧸ J] M ⧸ Q := Fintype.linearCombination _ fun i ↦ Q.mkQ (v i)
  let F : (κ → R ⧸ J) →ₗ[R ⧸ J] ι → R ⧸ J :=
    Fintype.linearCombination _ fun s i ↦ Ideal.Quotient.mk _ (f s i)
  have hxF : x ∘ₗ F = 0 := by
    refine LinearMap.pi_ext' fun s ↦ LinearMap.ext_ring ?_
    simp only [x, F, LinearMap.zero_comp, LinearMap.zero_apply, LinearMap.comp_apply,
      LinearMap.single_apply, Fintype.linearCombination_apply_single, one_smul]
    rw [Fintype.linearCombination_apply]
    simp_rw [hmk, ← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hv s
  obtain ⟨k, a, y, hxa, haF⟩ := Flat.exists_factorization_of_comp_eq_zero_of_free hxF
  choose A hA using fun i t ↦ Ideal.Quotient.mk_surjective (a (Pi.single i 1) t)
  choose Y hY using fun t ↦ Q.mkQ_surjective (y (Finsupp.single t 1))
  refine ⟨k, A, Y, fun i ↦ ?_, fun s t ↦ ?_⟩
  · have hy (z : Fin k →₀ R ⧸ J) : y z = ∑ t, z t • y (Finsupp.single t 1) := by
      conv_lhs => rw [← Finsupp.univ_sum_single z]
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [← Finsupp.smul_single_one, map_smul]
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
    have hxi : Q.mkQ (v i) = x (Pi.single i 1) := by
      simp [x, Fintype.linearCombination_apply_single]
    rw [hxi, hxa, LinearMap.comp_apply, hy, sub_eq_zero]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← hmk, hA, hY]
  · have h0 : a (F (Pi.single s 1)) t = 0 := by
      rw [← LinearMap.comp_apply, haF, LinearMap.zero_apply, FunLike.coe_zero, Pi.zero_apply]
    rw [Fintype.linearCombination_apply_single, one_smul,
      pi_eq_sum_univ' fun i ↦ Ideal.Quotient.mk J (f s i), map_sum] at h0
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← h0]
    simp [hA]

variable {x : R}

/-- **Flatness modulo `x`** for systems of relations: if `M ⧸ x M` is flat over `R ⧸ (x)` and `v`
solves the system of linear forms `f` modulo `x M`, then `v` is a combination `∑ t, A · t • Y t`
of vectors `A · t : ι → R` solving the system modulo `x`, plus `x` times a vector. This is the
case `J = (x)` of `Module.Flat.exists_sub_sum_smul_mem_of_sum_smul_mem`. -/
theorem exists_eq_sum_smul_add_smul_of_sum_smul_mem
    [Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)] {ι κ : Type*} [Fintype ι] [Finite κ]
    (f : κ → ι → R) (v : ι → M) (hv : ∀ s, ∑ i, f s i • v i ∈ x • (⊤ : Submodule R M)) :
    ∃ (k : ℕ) (A : ι → Fin k → R) (Y : Fin k → M) (z : ι → M),
      (∀ i, v i = ∑ t, A i t • Y t + x • z i) ∧ ∀ s t, x ∣ ∑ i, f s i * A i t := by
  have : Flat (R ⧸ Ideal.span {x}) (M ⧸ Ideal.span {x} • (⊤ : Submodule R M)) :=
    .of_linearEquiv (QuotSMulTop.quotSpanSingletonSMulTopEquiv x M)
  have hx := Submodule.ideal_span_singleton_smul x (⊤ : Submodule R M)
  obtain ⟨k, A, Y, hA, hfA⟩ := exists_sub_sum_smul_mem_of_sum_smul_mem f v fun s ↦ hx ▸ hv s
  choose z hz using fun i ↦ (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hx ▸ hA i)
  refine ⟨k, A, Y, z, fun i ↦ ?_, fun s t ↦ Ideal.mem_span_singleton.mp (hfA s t)⟩
  rw [(hz i).2]
  abel

/-- If `x` is a nonzerodivisor on `R` and on `M` and `M ⧸ x M` is flat over `R ⧸ (x)`, then a
vector `v` for which `x • v` is a trivial relation for `c` is itself a trivial relation for `c`.
In particular, `x` is a nonzerodivisor on `Tor₁ ^ R (R ⧸ I, M)` for every finitely generated
ideal `I`, as the quotient of the relations of `c` by the trivial ones is this `Tor` group for
`I` spanned by the entries of `c`. -/
theorem isTrivialRelation_of_isTrivialRelation_smul
    [Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)] (hxR : IsSMulRegular R x)
    (hxM : IsSMulRegular M x) {ι : Type*} [Fintype ι] {c : ι → R} {v : ι → M}
    (h : IsTrivialRelation c (x • v)) : IsTrivialRelation c v := by
  obtain ⟨l, a, y, hy, ha⟩ := h
  -- `y` solves the system `a` modulo `x M`, so up to `x M` it is a combination of solutions of
  -- the system modulo `x`.
  obtain ⟨k, A, Y, w, hyw, haA⟩ := exists_eq_sum_smul_add_smul_of_sum_smul_mem a y fun s ↦ by
    rw [← hy s]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  choose E hE using haA
  -- Cancelling `x` writes `v` through the generators `Y` and `w`.
  have hv (s : ι) : v s = ∑ t, E s t • Y t + ∑ j, a s j • w j := by
    refine hxM ?_
    calc x • v s = ∑ j, a s j • y j := hy s
      _ = ∑ t, (∑ j, a s j * A j t) • Y t + x • ∑ j, a s j • w j := by
        simp only [hyw, smul_add, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul,
          smul_smul]
        rw [Finset.sum_comm]
        simp only [mul_comm x, ← smul_smul]
      _ = x • (∑ t, E s t • Y t + ∑ j, a s j • w j) := by
        simp only [hE, smul_add, Finset.smul_sum, smul_smul]
  refine ⟨k + l, fun s ↦ Fin.append (E s) (a s), Fin.append Y w, fun s ↦ ?_, fun t ↦ ?_⟩
  · simp [Fin.sum_univ_add, hv s]
  · refine Fin.addCases (fun t ↦ hxR ?_) (fun j ↦ by simpa using ha j) t
    simp only [Fin.append_left, smul_eq_mul, mul_zero, Finset.mul_sum]
    calc ∑ s, x * (c s * E s t) = ∑ s, c s * ∑ j, a s j * A j t :=
          Finset.sum_congr rfl fun s _ ↦ by rw [hE]; ring
      _ = ∑ j, (∑ s, c s * a s j) * A j t := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ = 0 := by simp [ha]

end Relative

end Module.Flat
