/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Expand
public import TauCeti.RingTheory.GradedAlgebra.CoeffSubalgebra.Basic
public import TauCeti.RingTheory.GradedAlgebra.Veronese.Basic
public import TauCeti.RingTheory.GradedAlgebra.Veronese.Subalgebra
public import TauCeti.RingTheory.ReesAlgebra.Grading

/-!
# Veronese subalgebras of `⨁ₙ Mₙ Xⁿ`

Let `B` be a commutative `R`-algebra and `M : ℕ → Submodule R B` a graded family, so that
`TauCeti.coeffSubalgebra M = ⨁ₙ Mₙ Xⁿ ⊆ B[X]` is an `ℕ`-graded `R`-algebra. For `d ≠ 0`, its `d`-th
Veronese subalgebra `⨁ₖ M_{dk} X^{dk}`, regraded so that `M_{dk} X^{dk}` has degree `k`, is again of
this form: substituting `X ^ d` for `X` (`Polynomial.expand`) is an isomorphism of graded algebras

`⨁ₖ M_{dk} Xᵏ ≃ ⨁ₖ M_{dk} X^{dk}`,

whose inverse is `Polynomial.contract d`. The source is `coeffSubalgebra N` for the graded family
`N k = M (d k)`; it is stated for any graded family `N` with `N k = M (d k)` for all `k`, so that
it applies to families such as the powers `k ↦ (M d)ᵏ` that are only propositionally of this form.

If `⨁ₙ Mₙ Xⁿ` is of finite type over its degree-zero part, then for a sufficiently divisible `d`
the family satisfies `M (m d) = (M d)ᵐ` for every `m ≠ 0`. For a family of ideals `I` of a ring `A`
this identifies the Veronese subalgebra `⨁ₖ I_{dk} X^{dk}` with the Rees algebra of the ideal
`I_d`; on `Proj` this is the comparison of a weighted blow-up with the blow-up of `I_d`
(`TauCeti.AlgebraicGeometry.exists_proj_coeffSubalgebra_iso_proj_reesAlgebra`).

## Main definitions

* `TauCeti.coeffSubalgebra.expand d h`: the algebra map `⨁ₖ Nₖ Xᵏ → ⨁ₙ Mₙ Xⁿ`, `X ↦ X ^ d`,
  defined when `N k ≤ M (d k)` for every `k`.
* `TauCeti.coeffSubalgebra.veroneseEquiv d h`: for `d ≠ 0` and `N k = M (d k)`, the isomorphism
  `⨁ₖ Nₖ Xᵏ ≃ₐ[R] (⨁ₙ Mₙ Xⁿ)^{(d)}` onto the `d`-th Veronese subalgebra.
* `TauCeti.coeffSubalgebra.reesAlgebraEquivVeronese I d h`: for a graded family of ideals `I` with
  `I_{dk} = (I_d)ᵏ` for every `k`, the isomorphism from the Rees algebra `A[I_d t]` onto the `d`-th
  Veronese subalgebra of `⨁ₙ Iₙ tⁿ`.

## Main results

* `TauCeti.coeffSubalgebra.veroneseEquiv_mem_veroneseGrading_iff` and
  `TauCeti.coeffSubalgebra.veroneseEquiv_symm_mem_grade_iff`: the isomorphism and its inverse
  preserve degrees, the degree `k` part of the Veronese subalgebra being `M_{dk} X^{dk}`.
* `TauCeti.coeffSubalgebra.coe_veroneseEquiv_symm_apply`: the inverse is `Polynomial.contract d`.
* `TauCeti.coeffSubalgebra.reesAlgebraEquivVeronese_mem_veroneseGrading_iff` and
  `TauCeti.coeffSubalgebra.reesAlgebraEquivVeronese_symm_mem_grade_iff`: that isomorphism sends
  the degree `k` part `(I_d)ᵏ tᵏ` onto `I_{dk} t^{dk}`, and its inverse preserves degrees.
* `TauCeti.coeffSubalgebra.exists_mul_eq_pow`: if `⨁ₙ Mₙ Xⁿ` is of finite type over its
  degree-zero part, there is `e > 0` with `M (m d) = (M d)ᵐ` for every multiple `d` of `e` and
  every `m ≠ 0`.

## References

* A. Grothendieck, *Éléments de géométrie algébrique II*, Publ. Math. IHÉS 8 (1961), §2.1 and
  §2.4.7.
* N. Bourbaki, *Commutative Algebra*, Chapter III, §1.3.
-/

public section

open Polynomial TauCeti.GradedAlgebra

namespace TauCeti.coeffSubalgebra

section Family

variable {R B : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]
  {M N : ℕ → Submodule R B} [SetLike.GradedMonoid M] [SetLike.GradedMonoid N] {d : ℕ}

/-- Substituting `X ^ d` for `X` maps `⨁ₖ Nₖ Xᵏ` into `⨁ₙ Mₙ Xⁿ` when `N k ≤ M (d k)` for every
`k`. For `d = 0` the image is the constant `∑ₖ bₖ ∈ M 0`. -/
theorem expand_mem (h : ∀ k, N k ≤ M (d * k)) {f : B[X]} (hf : f ∈ coeffSubalgebra N) :
    Polynomial.expand B d f ∈ coeffSubalgebra M := by
  rw [mem_coeffSubalgebra_iff] at hf ⊢
  intro n
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- `expand B 0 f` is the constant `f.eval 1 = ∑ₖ f.coeff k`.
    rw [expand_zero, coeff_C]
    split_ifs with hn
    · subst hn
      rw [eval_eq_sum_range]
      exact Submodule.sum_mem _ fun k _ ↦ by
        simpa using h k (hf k)
    · exact zero_mem _
  · rw [coeff_expand hd]
    split_ifs with hdn
    · obtain ⟨k, rfl⟩ := hdn
      rw [Nat.mul_div_cancel_left k hd]
      exact h k (hf k)
    · exact zero_mem _

variable (d) in
/-- The `R`-algebra map `⨁ₖ Nₖ Xᵏ → ⨁ₙ Mₙ Xⁿ` substituting `X ^ d` for `X`, when `N k ≤ M (d k)`
for every `k`. -/
noncomputable def expand (h : ∀ k, N k ≤ M (d * k)) : coeffSubalgebra N →ₐ[R] coeffSubalgebra M :=
  (((Polynomial.expand B d).restrictScalars R).comp (coeffSubalgebra N).val).codRestrict _
    fun f ↦ expand_mem h f.property

@[simp]
theorem coe_expand_apply (h : ∀ k, N k ≤ M (d * k)) (f : coeffSubalgebra N) :
    (expand d h f : B[X]) = Polynomial.expand B d f :=
  (rfl)

/-- Substituting `X ^ d` for `X` sends the degree `k` part to the degree `d k` part. -/
theorem expand_mem_grade (h : ∀ k, N k ≤ M (d * k)) {k : ℕ} {f : coeffSubalgebra N}
    (hf : f ∈ grade N k) : expand d h f ∈ grade M (d * k) := by
  obtain ⟨b, hb, hf⟩ := mem_grade_iff.mp hf
  refine mem_grade_iff.mpr ⟨b, h k hb, ?_⟩
  rw [coe_expand_apply, ← hf, expand_monomial, mul_comm]

/-- The image of substituting `X ^ d` for `X` lies in the `d`-th Veronese subalgebra. -/
theorem expand_mem_veronese (h : ∀ k, N k ≤ M (d * k)) (f : coeffSubalgebra N) :
    expand d h f ∈ veronese (grade M) d := by
  have hf : f ∈ ⨆ k, grade N k := by
    rw [(isInternal_grade N).submodule_iSup_eq_top]
    exact Submodule.mem_top
  induction hf using Submodule.iSup_induction' with
  | mem k f hf => exact mem_veronese_of_mem (expand_mem_grade h hf)
  | zero => simp
  | add f g _ _ hf hg => simpa using add_mem hf hg

/-- The coefficients of an element of the `d`-th Veronese subalgebra vanish in the degrees not
divisible by `d`. -/
theorem coeff_eq_zero_of_mem_veronese (g : veronese (grade M) d) {n : ℕ}
    (hn : ¬d ∣ n) : ((g : coeffSubalgebra M) : B[X]).coeff n = 0 := by
  have h := congrArg (fun x : coeffSubalgebra M ↦ (x : B[X]).coeff n)
    (decompose_coe_eq_zero_of_not_dvd g hn)
  simpa using h

variable (d) in
/-- For `d ≠ 0` and a graded family `N` with `N k = M (d k)`, substituting `X ^ d` for `X` is an
isomorphism `⨁ₖ Nₖ Xᵏ ≃ₐ[R] ⨁ₖ M_{dk} X^{dk}` onto the `d`-th Veronese subalgebra of
`⨁ₙ Mₙ Xⁿ`. Its inverse is `Polynomial.contract d` (`coe_veroneseEquiv_symm_apply`), and it is
graded (`veroneseEquiv_mem_veroneseGrading_iff`). -/
noncomputable def veroneseEquiv [NeZero d] (h : ∀ k, N k = M (d * k)) :
    coeffSubalgebra N ≃ₐ[R] veronese (grade M) d :=
  AlgEquiv.ofBijective
    ((expand d fun k ↦ (h k).le).codRestrict _ (expand_mem_veronese fun k ↦ (h k).le)) <| by
    refine ⟨fun f g hfg ↦ ?_, fun g ↦ ?_⟩
    · have hfg := congrArg (fun x : veronese (grade M) d ↦ ((x : coeffSubalgebra M) : B[X])) hfg
      exact Subtype.ext (expand_injective (Nat.pos_of_ne_zero (NeZero.ne d)) hfg)
    · -- The preimage of `g` is its contraction, whose `k`-th coefficient lies in `M (d k) = N k`.
      refine ⟨⟨contract d (g : coeffSubalgebra M), mem_coeffSubalgebra_iff.mpr fun k ↦ ?_⟩, ?_⟩
      · rw [coeff_contract (NeZero.ne d), h, mul_comm]
        exact mem_coeffSubalgebra_iff.mp (g : coeffSubalgebra M).property (k * d)
      · refine Subtype.ext (Subtype.ext ?_)
        exact expand_contract_of_coeff_eq_zero fun n hn ↦ coeff_eq_zero_of_mem_veronese g hn

@[simp]
theorem coe_veroneseEquiv_apply [NeZero d] (h : ∀ k, N k = M (d * k)) (f : coeffSubalgebra N) :
    (((veroneseEquiv d h f : veronese (grade M) d) : coeffSubalgebra M) : B[X]) =
      Polynomial.expand B d f :=
  (rfl)

/-- The inverse of `veroneseEquiv d h` is `Polynomial.contract d`. -/
@[simp]
theorem coe_veroneseEquiv_symm_apply [NeZero d] (h : ∀ k, N k = M (d * k))
    (g : veronese (grade M) d) :
    ((veroneseEquiv d h).symm g : B[X]) = contract d ((g : coeffSubalgebra M) : B[X]) := by
  rw [← contract_expand d (f := ((veroneseEquiv d h).symm g : B[X])) (NeZero.ne d),
    ← coe_veroneseEquiv_apply h, AlgEquiv.apply_symm_apply]

/-- `veroneseEquiv d h` preserves degrees: it sends `Nₖ Xᵏ` onto the degree `k` part
`M_{dk} X^{dk}` of the Veronese subalgebra. -/
theorem veroneseEquiv_mem_veroneseGrading_iff [NeZero d] (h : ∀ k, N k = M (d * k))
    {f : coeffSubalgebra N} {k : ℕ} :
    veroneseEquiv d h f ∈ veroneseGrading (grade M) d k ↔ f ∈ grade N k := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [mem_veroneseGrading, mem_grade_iff_monomial_coeff, mem_grade_iff_monomial_coeff,
    coe_veroneseEquiv_apply, coeff_expand_mul' hd, mul_comm, ← expand_monomial,
    (expand_injective hd).eq_iff]

/-- The inverse of `veroneseEquiv d h` preserves degrees. -/
@[simp]
theorem veroneseEquiv_symm_mem_grade_iff [NeZero d] (h : ∀ k, N k = M (d * k))
    {g : veronese (grade M) d} {k : ℕ} :
    (veroneseEquiv d h).symm g ∈ grade N k ↔ g ∈ veroneseGrading (grade M) d k := by
  rw [← veroneseEquiv_mem_veroneseGrading_iff h, AlgEquiv.apply_symm_apply]

variable (M) in
/-- **Sufficiently divisible Veronese subalgebras of `⨁ₙ Mₙ Xⁿ` are generated in degree one.** If
`⨁ₙ Mₙ Xⁿ` is of finite type over its degree-zero part, then there is `e > 0` such that for every
multiple `d` of `e`, `M (m d) = (M d)ᵐ` for every `m ≠ 0`. -/
theorem exists_mul_eq_pow [Algebra.FiniteType (grade M 0) (coeffSubalgebra M)] :
    ∃ e, 0 < e ∧ ∀ ⦃d⦄, e ∣ d → ∀ ⦃m⦄, m ≠ 0 → M (m * d) = M d ^ m := by
  obtain ⟨e, he, hgen⟩ := exists_grade_mul_eq_pow (grade M)
  refine ⟨e, he, fun d hd m hm ↦ ?_⟩
  -- Evaluating at `X = 1` maps the degree `n` part onto `M n`.
  simpa only [map_evalOne_grade, Submodule.map_pow] using
    congrArg (Submodule.map (evalOne M).toLinearMap) (hgen hd hm)

end Family

section ReesAlgebra

variable {A : Type*} [CommRing A] (I : ℕ → Ideal A) [SetLike.GradedMonoid I] (d : ℕ) [NeZero d]

/-- **The Veronese subalgebra generated in degree one is a Rees algebra.** For a graded family `I`
of ideals of `A` and `d ≠ 0` with `I_{dk} = (I_d)ᵏ` for every `k`, substituting `X ^ d` for `X`
is an isomorphism from the Rees algebra `A[I_d t]` onto the `d`-th Veronese subalgebra
`⨁ₖ I_{dk} t^{dk}` of `⨁ₙ Iₙ tⁿ`, graded by
`reesAlgebraEquivVeronese_mem_veroneseGrading_iff`. -/
noncomputable def reesAlgebraEquivVeronese (h : ∀ k, I (d * k) = I d ^ k) :
    reesAlgebra (I d) ≃ₐ[A] veronese (grade I) d :=
  (Subalgebra.equivOfEq _ _ (reesAlgebra_eq_coeffSubalgebra (I d))).trans
    (veroneseEquiv d fun k ↦ (h k).symm)

@[simp]
theorem coe_reesAlgebraEquivVeronese_apply (h : ∀ k, I (d * k) = I d ^ k)
    (f : reesAlgebra (I d)) :
    (((reesAlgebraEquivVeronese I d h f : veronese (grade I) d) : coeffSubalgebra I) : A[X]) =
      Polynomial.expand A d f :=
  (rfl)

/-- The inverse of `reesAlgebraEquivVeronese I d h` is `Polynomial.contract d`. -/
@[simp]
theorem coe_reesAlgebraEquivVeronese_symm_apply (h : ∀ k, I (d * k) = I d ^ k)
    (g : veronese (grade I) d) :
    ((reesAlgebraEquivVeronese I d h).symm g : A[X]) =
      contract d ((g : coeffSubalgebra I) : A[X]) := by
  rw [← contract_expand d (f := ((reesAlgebraEquivVeronese I d h).symm g : A[X])) (NeZero.ne d),
    ← coe_reesAlgebraEquivVeronese_apply I d h, AlgEquiv.apply_symm_apply]

/-- `reesAlgebraEquivVeronese I d h` sends the degree `k` part `(I_d)ᵏ tᵏ` of the Rees algebra
onto the degree `k` part `I_{dk} t^{dk}` of the Veronese subalgebra. -/
theorem reesAlgebraEquivVeronese_mem_veroneseGrading_iff (h : ∀ k, I (d * k) = I d ^ k)
    {f : reesAlgebra (I d)} {k : ℕ} :
    reesAlgebraEquivVeronese I d h f ∈ veroneseGrading (grade I) d k ↔
      f ∈ reesAlgebra.grade (I d) k := by
  rw [reesAlgebraEquivVeronese, AlgEquiv.trans_apply, veroneseEquiv_mem_veroneseGrading_iff,
    mem_grade_iff, reesAlgebra.mem_grade_iff, Subalgebra.equivOfEq_apply]

/-- The inverse of `reesAlgebraEquivVeronese I d h` preserves degrees. -/
@[simp]
theorem reesAlgebraEquivVeronese_symm_mem_grade_iff (h : ∀ k, I (d * k) = I d ^ k)
    {g : veronese (grade I) d} {k : ℕ} :
    (reesAlgebraEquivVeronese I d h).symm g ∈ reesAlgebra.grade (I d) k ↔
      g ∈ veroneseGrading (grade I) d k := by
  rw [← reesAlgebraEquivVeronese_mem_veroneseGrading_iff I d h, AlgEquiv.apply_symm_apply]

end ReesAlgebra

end TauCeti.coeffSubalgebra
