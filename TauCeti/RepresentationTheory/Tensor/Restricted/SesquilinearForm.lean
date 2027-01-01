/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Admissible.SesquilinearForm
public import TauCeti.RepresentationTheory.Tensor.Restricted.Factor
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Invariant sesquilinear forms on restricted tensor products

Let `ρ i` be irreducible admissible representations of groups `G i` over an algebraically closed
field `k` with an involution, for instance `ℂ`, and let `⨂'ᵢ ρ i` be their restricted tensor product
with respect to references `w i`, a representation of the restricted product of the `G i`. Let each
`G i` have a compact open subgroup of pro-order invertible in `k`, which is automatic from a compact
open subgroup in characteristic zero, and let each `ρ i` carry a nonzero invariant sesquilinear form
`C i`, normalised by `C i (w i) (w i) = 1` for almost all `i`. This file proves that every invariant
sesquilinear form `B` on `⨂'ᵢ ρ i` is, on pure tensors, the product of these local forms up to one
constant:

`B (⨂ₜ f) (⨂ₜ g) = c * ∏ᶠ i, C i (f i) (g i)`.

Only finitely many factors of the product differ from `1`. Over `ℂ`, if `B` and the `C i` are
positive definite, then `c` is a positive real number, and conversely a positive definite `B`
provides positive definite invariant forms on the `ρ i`.

The proof replaces the entries of the pure tensors one at a time. As a function of the entries at
`j`, with the others fixed, `B (⨂ₜ f) (⨂ₜ g)` is an invariant form on `ρ j`, hence a multiple of
`C j` by Schur's lemma (`Representation.IsInvariantSesqForm.exists_eq_smul`).

The spherical references of the local components of an automorphic representation are the main
example, with `B` the Petersson product. There the restricted tensor product is only the part at the
finite places. The results with a further tensor factor `N`, on which the restricted product acts
trivially, cover this case.

## Main results

* `Representation.IsInvariantSesqForm.comp_tprodUpdate`: as a function of the entries at `j`, an
  invariant form on the restricted tensor product is an invariant form on `ρ j`.
* `Representation.IsInvariantSesqForm.apply_tprod_mul_finprod`: the factorization, as an equality
  of cross products for two pairs of pure tensors.
* `Representation.IsInvariantSesqForm.exists_forall_apply_tprod_eq`: the factorization with a
  constant.
* `Representation.IsInvariantSesqForm.exists_forall_apply_tmul_tprod_eq`: the factorization with a
  further tensor factor.
* `Representation.IsInvariantSesqForm.exists_pos_forall_apply_tprod_eq`: the constant is positive
  for positive definite forms.
* `Representation.IsInvariantSesqForm.exists_isPosDef_forall_apply_tmul_tprod_eq`: the factorization
  of a positive definite form with a further tensor factor.
* `Representation.IsInvariantSesqForm.exists_isPosDef_apply_eq_one`: a positive definite invariant
  form on the restricted tensor product gives one on each factor, with the value `1` on a given
  nonzero vector.

## References

* D. Flath, *Decomposition of representations into tensor products*, in *Automorphic forms,
  representations and L-functions*, Proc. Sympos. Pure Math. **33**, Part 1 (1979), 179–183.
* J. Bernstein (notes by K. Rumelhart), *Draft of: Representations of p-adic groups*, Harvard
  lectures (1992), for Schur's lemma for irreducible admissible representations.
-/

public section

noncomputable section

open Filter TauCeti TauCeti.RestrictedTensor
open scoped RestrictedProduct TensorProduct

namespace Representation

section CommSemiring

variable {ι : Type*} [DecidableEq ι] {R : Type*} [CommSemiring R] [StarRing R] {G : ι → Type*}
  [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)} {W : ι → Type*} [∀ i, AddCommMonoid (W i)]
  [∀ i, Module R (W i)] {ρ : ∀ i, Representation R (G i) (W i)} {w : ∀ i, W i}
  {hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i}
  {B : RestrictedTensor R W w →ₗ⋆[R] RestrictedTensor R W w →ₗ[R] R}

/-- **An invariant form as a function of the entries at one index**: with the entries of two pure
tensors away from `j` fixed, an invariant sesquilinear form on the restricted tensor product is an
invariant sesquilinear form on the factor `ρ j`. -/
theorem IsInvariantSesqForm.comp_tprodUpdate (hB : IsInvariantSesqForm (restrictedTensor ρ w hw) B)
    {f g : ∀ i, W i} (hf : {i | f i ≠ w i}.Finite) (hg : {i | g i ≠ w i}.Finite) (j : ι) :
    IsInvariantSesqForm (ρ j) ((B.comp (tprodUpdate R f hf j)).compl₂ (tprodUpdate R g hg j)) := by
  simpa only [restrictedTensorFactor_toLinearMap] using
    (hB.comp (RestrictedProduct.mulSingleMonoidHom K j)).comp_compl₂
      (restrictedTensorFactor hw f hf j) (restrictedTensorFactor hw g hg j)

end CommSemiring

variable {ι : Type*} [DecidableEq ι] {k : Type*} [Field k] [StarRing k] {G : ι → Type*}
  [∀ i, Group (G i)] {K : ∀ i, Subgroup (G i)} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
  [∀ i, Module k (W i)] {ρ : ∀ i, Representation k (G i) (W i)} {w : ∀ i, W i}
  {hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i}
  {B : RestrictedTensor k W w →ₗ⋆[k] RestrictedTensor k W w →ₗ[k] k}
  {C : ∀ i, W i →ₗ⋆[k] W i →ₗ[k] k}

omit [DecidableEq ι] in
/-- If local forms are nonzero and have the value `1` at almost all references, there are two
families, almost everywhere equal to the references, on which the product of the local forms does
not vanish. -/
private theorem exists_finprod_apply_ne_zero (hC0 : ∀ i, C i ≠ 0)
    (hC1 : ∀ᶠ i in cofinite, C i (w i) (w i) = 1) :
    ∃ u u' : ∀ i, W i, {i | u i ≠ w i}.Finite ∧ {i | u' i ≠ w i}.Finite ∧
      ∏ᶠ i, C i (u i) (u' i) ≠ 0 := by
  have h (i : ι) : ∃ x y : W i, C i x y ≠ 0 ∧ (C i (w i) (w i) = 1 → x = w i ∧ y = w i) := by
    by_cases h1 : C i (w i) (w i) = 1
    · exact ⟨w i, w i, by simp [h1], fun _ ↦ ⟨rfl, rfl⟩⟩
    · obtain ⟨x, y, hxy⟩ : ∃ x y, C i x y ≠ 0 := by
        by_contra! h0
        exact hC0 i (LinearMap.ext₂ h0)
      exact ⟨x, y, hxy, fun h ↦ absurd h h1⟩
  choose u u' h0 hu using h
  exact ⟨u, u', (eventually_cofinite.1 hC1).subset fun i hi h ↦ hi (hu i h).1,
    (eventually_cofinite.1 hC1).subset fun i hi h ↦ hi (hu i h).2,
    finprod_induction (· ≠ 0) one_ne_zero (fun _ _ ↦ mul_ne_zero) h0⟩

section Factorization

variable [∀ i, TopologicalSpace (G i)] [∀ i, SeparatelyContinuousMul (G i)] [IsAlgClosed k]
  [∀ i, (ρ i).IsIrreducible] [∀ i, IsAdmissible (ρ i)]

/-- **Factorization of invariant forms on pure tensors**, as an equality of cross products: the
ratio of `B (⨂ₜ f) (⨂ₜ g)` to the product of the local forms `C i (f i) (g i)` does not depend on
`f` and `g`. The `ρ i` are irreducible admissible representations over an algebraically closed field
`k`, each `G i` has a compact open subgroup of pro-order invertible in `k`, and the `C i` take the
value `1` at almost all references. -/
theorem IsInvariantSesqForm.apply_tprod_mul_finprod
    (hG : ∀ i, ∃ U : OpenSubgroup (G i), IsCompact (U : Set (G i)) ∧ HasUnitProOrder k U)
    (hB : IsInvariantSesqForm (restrictedTensor ρ w hw) B)
    (hC : ∀ i, IsInvariantSesqForm (ρ i) (C i))
    (hC1 : ∀ᶠ i in cofinite, C i (w i) (w i) = 1) {f g f' g' : ∀ i, W i}
    (hf : {i | f i ≠ w i}.Finite) (hg : {i | g i ≠ w i}.Finite)
    (hf' : {i | f' i ≠ w i}.Finite) (hg' : {i | g' i ≠ w i}.Finite) :
    B (RestrictedTensor.tprod k w f hf) (RestrictedTensor.tprod k w g hg) *
        ∏ᶠ i, C i (f' i) (g' i) =
      B (RestrictedTensor.tprod k w f' hf') (RestrictedTensor.tprod k w g' hg') *
        ∏ᶠ i, C i (f i) (g i) := by
  classical
  -- Replace the entries of `f` and `g` by those of `f'` and `g'` one after the other.
  have key (T : Finset ι) :
      B (RestrictedTensor.tprod k w f hf) (RestrictedTensor.tprod k w g hg) *
          ∏ i ∈ T, C i (f' i) (g' i) =
      B (RestrictedTensor.tprod k w (T.piecewise f' f) (hf.setOf_piecewise_ne T f'))
        (RestrictedTensor.tprod k w (T.piecewise g' g) (hg.setOf_piecewise_ne T g')) *
          ∏ i ∈ T, C i (f i) (g i) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      by_cases h0 : C j = 0
      · simp [Finset.prod_insert hj, h0]
      obtain ⟨c, hc⟩ := (hC j).exists_eq_smul (hG j) h0 (hB.comp_tprodUpdate
        (hf.setOf_piecewise_ne T f') (hg.setOf_piecewise_ne T g') j)
      have hval (x y : W j) : B (tprodUpdate k (T.piecewise f' f)
          (hf.setOf_piecewise_ne T f') j x) (tprodUpdate k (T.piecewise g' g)
          (hg.setOf_piecewise_ne T g') j y) = c * C j x y := by
        simpa using LinearMap.congr_fun₂ hc x y
      -- The entries at `j` before and after the replacement.
      have h₁ := hval (T.piecewise f' f j) (T.piecewise g' g j)
      rw [tprodUpdate_self, tprodUpdate_self, T.piecewise_eq_of_notMem f' f hj,
        T.piecewise_eq_of_notMem g' g hj] at h₁
      have h₂ := hval (f' j) (g' j)
      simp only [tprodUpdate_apply, ← Finset.piecewise_insert] at h₂
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      linear_combination C j (f' j) (g' j) * ih +
        (∏ i ∈ T, C i (f i) (g i)) * (C j (f' j) (g' j) * h₁ - C j (f j) (g j) * h₂)
  -- Outside a finite set `S` all entries are the references, at which `C` has the value `1`.
  let S : Finset ι := ((hf.union hg).union ((hf'.union hg').union
    (eventually_cofinite.1 hC1))).toFinset
  have hS (i : ι) (hi : i ∉ S) :
      f i = w i ∧ g i = w i ∧ f' i = w i ∧ g' i = w i ∧ C i (w i) (w i) = 1 := by
    simp only [S, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hi
    tauto
  have h := key S
  have hp {a b : ∀ i, W i} (hab : ∀ i ∉ S, a i = b i) : S.piecewise a b = a := funext fun i ↦ by
    by_cases hi : i ∈ S <;> simp [hi, hab]
  simp only [hp (a := f') (b := f) fun i hi ↦ by simp [hS i hi],
    hp (a := g') (b := g) fun i hi ↦ by simp [hS i hi]] at h
  rwa [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun i hi ↦ by_contra fun h ↦ hi (by
      simp [hS i h]), finprod_eq_prod_of_mulSupport_subset (s := S) _ fun i hi ↦ by_contra
      fun h ↦ hi (by simp [hS i h])]

/-- **Factorization of invariant forms on pure tensors.** An invariant sesquilinear form on a
restricted tensor product of irreducible admissible representations over an algebraically closed
field `k` is, on pure tensors, the product of given nonzero invariant forms on the factors, up to
one constant, if the given forms take the value `1` at almost all references and each `G i` has a
compact open subgroup of pro-order invertible in `k`. -/
theorem IsInvariantSesqForm.exists_forall_apply_tprod_eq
    (hG : ∀ i, ∃ U : OpenSubgroup (G i), IsCompact (U : Set (G i)) ∧ HasUnitProOrder k U)
    (hB : IsInvariantSesqForm (restrictedTensor ρ w hw) B)
    (hC : ∀ i, IsInvariantSesqForm (ρ i) (C i)) (hC0 : ∀ i, C i ≠ 0)
    (hC1 : ∀ᶠ i in cofinite, C i (w i) (w i) = 1) :
    ∃ c : k, ∀ (f g : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) (hg : {i | g i ≠ w i}.Finite),
      B (RestrictedTensor.tprod k w f hf) (RestrictedTensor.tprod k w g hg) =
        c * ∏ᶠ i, C i (f i) (g i) := by
  obtain ⟨u, u', hu, hu', hP⟩ := exists_finprod_apply_ne_zero hC0 hC1
  refine ⟨B (RestrictedTensor.tprod k w u hu) (RestrictedTensor.tprod k w u' hu') /
    ∏ᶠ i, C i (u i) (u' i), fun f g hf hg ↦ ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hP]
  exact hB.apply_tprod_mul_finprod hG hC hC1 hf hg hu hu'

/-- **Factorization of invariant forms on pure tensors, with a further tensor factor** `N` on which
the restricted product acts trivially, as an equality of cross products: for fixed `n` and `n'` in
`N`, the ratio of `B (n ⊗ ⨂ₜ f) (n' ⊗ ⨂ₜ g)` to the product of the local forms does not depend on
`f` and `g`. The hypotheses are those of
`Representation.IsInvariantSesqForm.apply_tprod_mul_finprod`: the `ρ i` are irreducible admissible
representations over an algebraically closed field `k`, each `G i` has a compact open subgroup of
pro-order invertible in `k`, and the local forms take the value `1` at almost all references. -/
theorem IsInvariantSesqForm.apply_tmul_tprod_mul_finprod {N : Type*} [AddCommGroup N] [Module k N]
    {B : N ⊗[k] RestrictedTensor k W w →ₗ⋆[k] N ⊗[k] RestrictedTensor k W w →ₗ[k] k}
    (hG : ∀ i, ∃ U : OpenSubgroup (G i), IsCompact (U : Set (G i)) ∧ HasUnitProOrder k U)
    (hB : IsInvariantSesqForm
      ((Representation.trivial k (Πʳ i, [G i, K i]) N).tprod (restrictedTensor ρ w hw)) B)
    (hC : ∀ i, IsInvariantSesqForm (ρ i) (C i))
    (hC1 : ∀ᶠ i in cofinite, C i (w i) (w i) = 1) (n n' : N) {f g f' g' : ∀ i, W i}
    (hf : {i | f i ≠ w i}.Finite) (hg : {i | g i ≠ w i}.Finite)
    (hf' : {i | f' i ≠ w i}.Finite) (hg' : {i | g' i ≠ w i}.Finite) :
    B (n ⊗ₜ RestrictedTensor.tprod k w f hf) (n' ⊗ₜ RestrictedTensor.tprod k w g hg) *
        ∏ᶠ i, C i (f' i) (g' i) =
      B (n ⊗ₜ RestrictedTensor.tprod k w f' hf') (n' ⊗ₜ RestrictedTensor.tprod k w g' hg') *
        ∏ᶠ i, C i (f i) (g i) := by
  have h : IsInvariantSesqForm (restrictedTensor ρ w hw)
      ((B.comp (TensorProduct.mk k N _ n)).compl₂ (TensorProduct.mk k N _ n')) :=
    isInvariantSesqForm_iff.2 fun x y z ↦ by simpa using hB.apply x (n ⊗ₜ y) (n' ⊗ₜ z)
  simpa only [LinearMap.compl₂_apply, LinearMap.comp_apply, TensorProduct.mk_apply] using
    h.apply_tprod_mul_finprod hG hC hC1 hf hg hf' hg'

/-- **Factorization of invariant forms, with a further tensor factor** `N` on which the restricted
product acts trivially: on pure tensors such a form is the product of a form on `N` and of given
nonzero invariant forms on the factors. The `ρ i` are irreducible admissible representations over an
algebraically closed field `k`, each `G i` has a compact open subgroup of pro-order invertible in
`k`, and the given forms take the value `1` at almost all references. -/
theorem IsInvariantSesqForm.exists_forall_apply_tmul_tprod_eq {N : Type*} [AddCommGroup N]
    [Module k N] {B : N ⊗[k] RestrictedTensor k W w →ₗ⋆[k] N ⊗[k] RestrictedTensor k W w →ₗ[k] k}
    (hG : ∀ i, ∃ U : OpenSubgroup (G i), IsCompact (U : Set (G i)) ∧ HasUnitProOrder k U)
    (hB : IsInvariantSesqForm
      ((Representation.trivial k (Πʳ i, [G i, K i]) N).tprod (restrictedTensor ρ w hw)) B)
    (hC : ∀ i, IsInvariantSesqForm (ρ i) (C i)) (hC0 : ∀ i, C i ≠ 0)
    (hC1 : ∀ᶠ i in cofinite, C i (w i) (w i) = 1) :
    ∃ D : N →ₗ⋆[k] N →ₗ[k] k, ∀ (n n' : N) (f g : ∀ i, W i)
      (hf : {i | f i ≠ w i}.Finite) (hg : {i | g i ≠ w i}.Finite),
        B (n ⊗ₜ RestrictedTensor.tprod k w f hf) (n' ⊗ₜ RestrictedTensor.tprod k w g hg) =
          D n n' * ∏ᶠ i, C i (f i) (g i) := by
  obtain ⟨u, u', hu, hu', hP⟩ := exists_finprod_apply_ne_zero hC0 hC1
  -- The form on `N` is the pullback of `B` along `n ↦ n ⊗ ⨂ₜ u` and `n ↦ n ⊗ ⨂ₜ u'`, rescaled.
  refine ⟨(∏ᶠ i, C i (u i) (u' i))⁻¹ •
    (B.comp ((TensorProduct.mk k N _).flip (RestrictedTensor.tprod k w u hu))).compl₂
      ((TensorProduct.mk k N _).flip (RestrictedTensor.tprod k w u' hu')), fun n n' f g hf hg ↦ ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, smul_eq_mul]
  rw [mul_assoc, ← div_eq_inv_mul, eq_div_iff hP]
  exact hB.apply_tmul_tprod_mul_finprod hG hC hC1 n n' hf hg hu hu'

end Factorization

section Complex

variable {W : ι → Type*} [∀ i, AddCommGroup (W i)] {w : ∀ i, W i}

/-- **Positive definite invariant forms on the factors.** A positive definite invariant form on a
nonzero restricted tensor product gives a positive definite invariant form on each factor, with the
value `1` on any given nonzero vector. -/
theorem IsInvariantSesqForm.exists_isPosDef_apply_eq_one {𝕜 : Type*} [RCLike 𝕜]
    [∀ i, Module 𝕜 (W i)] {ρ : ∀ i, Representation 𝕜 (G i) (W i)}
    {hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i} [Nontrivial (RestrictedTensor 𝕜 W w)]
    {B : RestrictedTensor 𝕜 W w →ₗ⋆[𝕜] RestrictedTensor 𝕜 W w →ₗ[𝕜] 𝕜} [B.IsPosDef]
    (hB : IsInvariantSesqForm (restrictedTensor ρ w hw) B) {j : ι} {v : W j} (hv : v ≠ 0) :
    ∃ C : W j →ₗ⋆[𝕜] W j →ₗ[𝕜] 𝕜, IsInvariantSesqForm (ρ j) C ∧ C.IsPosDef ∧ C v v = 1 := by
  obtain ⟨f, hf, hf0⟩ := exists_forall_ne_zero 𝕜 (w := w)
  let D := (B.comp (tprodUpdate 𝕜 f hf j)).compl₂ (tprodUpdate 𝕜 f hf j)
  have : D.IsPosDef := .comp_compl₂ B (tprodUpdate_injective f hf j fun i _ ↦ hf0 i)
  open scoped ComplexOrder in
  exact ⟨(D v v)⁻¹ • D, (hB.comp_tprodUpdate hf hf j).smul _,
    .smul D (RCLike.inv_pos.2 (LinearMap.IsPosDef.apply_self_pos hv)),
    by rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      inv_mul_cancel₀ (LinearMap.IsPosDef.apply_self_ne_zero hv)]⟩

variable [∀ i, Module ℂ (W i)] {ρ : ∀ i, Representation ℂ (G i) (W i)}
  {hw : ∀ᶠ i in cofinite, ∀ g ∈ K i, ρ i g (w i) = w i} [∀ i, TopologicalSpace (G i)]
  [∀ i, SeparatelyContinuousMul (G i)] [∀ i, (ρ i).IsIrreducible] [∀ i, IsAdmissible (ρ i)]
  {B : RestrictedTensor ℂ W w →ₗ⋆[ℂ] RestrictedTensor ℂ W w →ₗ[ℂ] ℂ}
  {C : ∀ i, W i →ₗ⋆[ℂ] W i →ₗ[ℂ] ℂ}

open scoped ComplexOrder in
omit [DecidableEq ι] in
/-- If positive definite local forms have the value `1` at almost all references, there is a family
without zero entries, almost everywhere equal to the references, on which the product of the local
forms is positive. -/
private theorem exists_forall_ne_zero_and_finprod_apply_self_pos [∀ i, Nontrivial (W i)]
    [∀ i, (C i).IsPosDef] (hC1 : ∀ᶠ i in cofinite, C i (w i) (w i) = 1) :
    ∃ u : ∀ i, W i, {i | u i ≠ w i}.Finite ∧ (∀ i, u i ≠ 0) ∧ 0 < ∏ᶠ i, C i (u i) (u i) := by
  classical
  have : Nontrivial (RestrictedTensor ℂ W w) := nontrivial_iff.2 <|
    (eventually_cofinite.1 hC1).subset fun i hi h ↦ by simp_all
  obtain ⟨u, hu, hu0⟩ := exists_forall_ne_zero ℂ (w := w)
  exact ⟨u, hu, hu0, finprod_induction (0 < ·) one_pos (fun _ _ ↦ mul_pos) fun i ↦
    LinearMap.IsPosDef.apply_self_pos (hu0 i)⟩

/-- **Factorization of positive definite invariant forms on pure tensors.** A positive definite
invariant form on a restricted tensor product of irreducible admissible complex representations of
groups with compact open subgroups is, on pure tensors, the product of given positive definite
invariant forms on the factors, up to one positive constant, if the given forms take the value `1`
at almost all references. -/
theorem IsInvariantSesqForm.exists_pos_forall_apply_tprod_eq [B.IsPosDef] [∀ i, (C i).IsPosDef]
    (hG : ∀ i, ∃ U : OpenSubgroup (G i), IsCompact (U : Set (G i)))
    (hB : IsInvariantSesqForm (restrictedTensor ρ w hw) B)
    (hC : ∀ i, IsInvariantSesqForm (ρ i) (C i))
    (hC1 : ∀ᶠ i in cofinite, C i (w i) (w i) = 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (f g : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) (hg : {i | g i ≠ w i}.Finite),
        B (RestrictedTensor.tprod ℂ w f hf) (RestrictedTensor.tprod ℂ w g hg) =
          c * ∏ᶠ i, C i (f i) (g i) := by
  open scoped ComplexOrder in
  have (i : ι) : Nontrivial (W i) := IsIrreducible.nontrivial (ρ := ρ i) inferInstance
  obtain ⟨c, hc⟩ := hB.exists_forall_apply_tprod_eq
    (fun i ↦ (hG i).imp fun _ hU ↦ ⟨hU, hU.hasUnitProOrder_of_algebra ℚ⟩) hC
    (fun i ↦ LinearMap.IsPosDef.ne_zero (C i)) hC1
  -- Evaluate at a pure tensor without zero entries.
  obtain ⟨u, hu, hu0, hP⟩ := exists_forall_ne_zero_and_finprod_apply_self_pos hC1
  obtain ⟨c, hc0, rfl⟩ := RCLike.pos_iff_exists_ofReal.1 <| pos_of_mul_pos_left
    ((LinearMap.IsPosDef.apply_self_pos (tprod_ne_zero hu hu0)).trans_eq (hc u u hu hu)) hP.le
  exact ⟨c, hc0, hc⟩

/-- **Factorization of positive definite invariant forms, with a further tensor factor** `N` on
which the restricted product acts trivially: on pure tensors such a form is the product of a
positive definite form on `N` and of given positive definite invariant forms on the factors. The
factors are irreducible admissible complex representations of groups with compact open subgroups,
and the given forms take the value `1` at almost all references. -/
theorem IsInvariantSesqForm.exists_isPosDef_forall_apply_tmul_tprod_eq {N : Type*}
    [AddCommGroup N] [Module ℂ N]
    {B : N ⊗[ℂ] RestrictedTensor ℂ W w →ₗ⋆[ℂ] N ⊗[ℂ] RestrictedTensor ℂ W w →ₗ[ℂ] ℂ} [B.IsPosDef]
    [∀ i, (C i).IsPosDef] (hG : ∀ i, ∃ U : OpenSubgroup (G i), IsCompact (U : Set (G i)))
    (hB : IsInvariantSesqForm
      ((Representation.trivial ℂ (Πʳ i, [G i, K i]) N).tprod (restrictedTensor ρ w hw)) B)
    (hC : ∀ i, IsInvariantSesqForm (ρ i) (C i))
    (hC1 : ∀ᶠ i in cofinite, C i (w i) (w i) = 1) :
    ∃ D : N →ₗ⋆[ℂ] N →ₗ[ℂ] ℂ, D.IsPosDef ∧ ∀ (n n' : N) (f g : ∀ i, W i)
      (hf : {i | f i ≠ w i}.Finite) (hg : {i | g i ≠ w i}.Finite),
        B (n ⊗ₜ RestrictedTensor.tprod ℂ w f hf) (n' ⊗ₜ RestrictedTensor.tprod ℂ w g hg) =
          D n n' * ∏ᶠ i, C i (f i) (g i) := by
  open scoped ComplexOrder in
  have (i : ι) : Nontrivial (W i) := IsIrreducible.nontrivial (ρ := ρ i) inferInstance
  obtain ⟨D, hD⟩ := hB.exists_forall_apply_tmul_tprod_eq
    (fun i ↦ (hG i).imp fun _ hU ↦ ⟨hU, hU.hasUnitProOrder_of_algebra ℚ⟩) hC
    (fun i ↦ LinearMap.IsPosDef.ne_zero (C i)) hC1
  -- Up to a positive scalar, `D` is the pullback of `B` along the injection `n ↦ n ⊗ ⨂ₜ u`.
  obtain ⟨u, hu, hu0, hP⟩ := exists_forall_ne_zero_and_finprod_apply_self_pos hC1
  let j : N →ₗ[ℂ] N ⊗[ℂ] RestrictedTensor ℂ W w :=
    (TensorProduct.mk ℂ N _).flip (RestrictedTensor.tprod ℂ w u hu)
  have hj : Function.Injective j := (injective_iff_map_eq_zero j).2 fun n hn ↦
    of_not_not fun hn0 ↦ tmul_ne_zero hn0 (tprod_ne_zero hu hu0) hn
  have : ((B.comp j).compl₂ j).IsPosDef := .comp_compl₂ B hj
  have hDj : D = (∏ᶠ i, C i (u i) (u i))⁻¹ • (B.comp j).compl₂ j := LinearMap.ext₂ fun n n' ↦ by
    simp [j, hD, mul_comm, hP.ne']
  exact ⟨D, hDj ▸ .smul _ (RCLike.inv_pos.2 hP), hD⟩

end Complex

end Representation
