/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PiTensorProduct.Restricted.LinearForm
public import TauCeti.RepresentationTheory.Tensor.Restricted.GeneralLinearGroup
public import TauCeti.RepresentationTheory.Whittaker.Model
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place.HasSum

/-!
# Whittaker functionals of a restricted tensor product

Let `K` be the fraction field of a Dedekind domain `R`, with finite adeles `𝔸_f`, and let
`τ = ⨂'_v ρ v` be the representation of `GLₙ₊₁(𝔸_f)` on a restricted tensor product of
representations of the groups `GLₙ₊₁(K_v)` (`Representation.restrictedTensorGL`). Let `ψ` be an
additive character of `𝔸_f`, with local components `ψ_v`
(`IsDedekindDomain.FiniteAdeleRing.localAddChar`).

A `ψ`-Whittaker functional `ℓ` of `τ` gives `ψ_v`-Whittaker functionals of `ρ v`, by varying one
entry of a pure tensor. So if `τ` is generic, every `ρ v` is generic. If in addition the local
Whittaker functionals are unique up to scalars, then `ℓ` is a multiple of a product
`⨂ₜ f ↦ ∏_v λ_v (f v)` of local ones, and the Whittaker functions of pure tensors are products of
local Whittaker functions. Local uniqueness is a hypothesis here, in the form that the space of
Whittaker functionals of each `ρ v` has dimension at most one.

Conversely, for continuous `ψ` a product of local Whittaker functionals is a Whittaker functional,
provided that `λ_v (w v) = 1` for almost all `v`.

## Main results

* `Representation.comp_tprodUpdate_mem_whittakerFunctionals`: restricting a Whittaker functional of
  `⨂'_v ρ v` to one variable gives a Whittaker functional of `ρ v`.
* `Representation.dualProd_mem_whittakerFunctionals`: products of local Whittaker functionals are
  Whittaker functionals.
* `Representation.isWhittakerGeneric_restrictedTensorGL_iff`: `⨂'_v ρ v` is generic exactly when
  all the `ρ v` are generic and, for almost all `v`, some Whittaker functional of `ρ v` is nonzero
  at the reference vector.
* `Representation.rank_whittakerFunctionals_restrictedTensorGL_le_one`: local uniqueness of
  Whittaker functionals implies global uniqueness.
* `Representation.whittakerMap_restrictedTensorGL_tprod`: under local uniqueness, the Whittaker
  function of a pure tensor is a product of local Whittaker functions.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for `GLₙ`*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 4, §2.
* J. A. Shalika, *The multiplicity one theorem for `GLₙ`*, Ann. of Math. 100 (1974), 171–193.
-/

public section

open Filter IsDedekindDomain FiniteAdeleRing Matrix Module TauCeti TauCeti.RestrictedTensor

namespace Representation

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] [DecidableEq (HeightOneSpectrum R)] {n : ℕ} {k : Type*}

omit [DecidableEq (HeightOneSpectrum R)] in
/-- An upper unitriangular matrix over `K_v`, extended by the identity to the other places, is upper
unitriangular. -/
private theorem ofAdicCompletionGL_mem (v : HeightOneSpectrum R)
    {u : GL (Fin (n + 1)) (v.adicCompletion K)} (hu : u ∈ upperUnitriangularGroup _ _) :
    ofAdicCompletionGL K v u ∈ upperUnitriangularGroup (Fin (n + 1)) (FiniteAdeleRing R K) := by
  rw [UpperUnitriangularGroup.mem_iff] at hu ⊢
  refine (isUpperUnitriangular_iff _).2 ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · simp [ofAdicCompletionMatrix_apply, hu.isUpperTriangular hij, one_apply_ne (ne_of_gt hij)]
  · simp [ofAdicCompletionMatrix_apply, hu.apply_diag i]

omit [DecidableEq (HeightOneSpectrum R)] in
private theorem ofAdicCompletionGL_apply_succ (v : HeightOneSpectrum R)
    (u : GL (Fin (n + 1)) (v.adicCompletion K)) (i : Fin n) :
    (ofAdicCompletionGL K v u) i.castSucc i.succ = single K v (u i.castSucc i.succ) := by
  simp [ofAdicCompletionMatrix_apply, one_apply_ne i.castSucc_lt_succ.ne]

section CommRing

variable [CommRing k] {W : HeightOneSpectrum R → Type*} [∀ v, AddCommGroup (W v)]
  [∀ v, Module k (W v)]
  {ρ : ∀ v : HeightOneSpectrum R, Representation k (GL (Fin (n + 1)) (v.adicCompletion K)) (W v)}
  {w : ∀ v, W v}
  {hw : ∀ᶠ v in cofinite, ∀ g ∈ (GeneralLinearGroup.map (n := Fin (n + 1))
    (v.adicCompletionIntegers K).subtype).range, ρ v g (w v) = w v}
  {ψ : AddChar (FiniteAdeleRing R K) kˣ}

/-- **The Whittaker functionals of a restricted tensor product in one variable**: if all entries of
a pure tensor but the one at `v` are held fixed, a `ψ`-Whittaker functional of `⨂'_v ρ v` becomes a
`ψ_v`-Whittaker functional of `ρ v`. -/
theorem comp_tprodUpdate_mem_whittakerFunctionals {ℓ : Dual k (RestrictedTensor k W w)}
    (hℓ : ℓ ∈ (restrictedTensorGL ρ w hw).whittakerFunctionals ψ) (f : ∀ v, W v)
    (hf : {v | f v ≠ w v}.Finite) (v : HeightOneSpectrum R) :
    ℓ ∘ₗ tprodUpdate k f hf v ∈ (ρ v).whittakerFunctionals (localAddChar ψ v) := by
  refine mem_whittakerFunctionals_iff.2 fun u hu x ↦ ?_
  have h := mem_whittakerFunctionals_iff.1 hℓ _ (ofAdicCompletionGL_mem v hu)
    (tprodUpdate k f hf v x)
  rw [restrictedTensorGL_ofAdicCompletionGL_tprodUpdate] at h
  simpa only [ofAdicCompletionGL_apply_succ, ← map_sum, localAddChar_apply, LinearMap.comp_apply]
    using h

/-- **A product of local Whittaker functionals is a Whittaker functional** of the restricted tensor
product, for a continuous character `ψ` of the finite adeles. -/
theorem dualProd_mem_whittakerFunctionals [TopologicalSpace k] [T2Space k] (hψ : Continuous ψ)
    {l : ∀ v, Dual k (W v)} (h : ∀ v, l v ∈ (ρ v).whittakerFunctionals (localAddChar ψ v))
    (hl : {v | l v (w v) ≠ 1}.Finite) :
    dualProd l hl ∈ (restrictedTensorGL ρ w hw).whittakerFunctionals ψ := by
  refine mem_whittakerFunctionals_iff.2 fun u hu t ↦ ?_
  refine LinearMap.congr_fun (f := dualProd l hl ∘ₗ restrictedTensorGL ρ w hw u)
    (g := (ψ (∑ i : Fin n, u i.castSucc i.succ) : k) • dualProd l hl)
    (hom_ext_tprod fun f hf ↦ ?_) t
  -- `ψ_N (u) = ψ (a)`, and `ψ (a)` is the product of the local factors `ψ_v (a_v)`.
  set a : FiniteAdeleRing R K := ∑ i : Fin n, u i.castSucc i.succ
  have hloc (v : HeightOneSpectrum R) :
      l v (ρ v (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) u) (f v)) =
        (localAddChar ψ v (a v) : k) * l v (f v) := by
    rw [mem_whittakerFunctionals_iff.1 (h v) _ (by
      rw [UpperUnitriangularGroup.mem_iff] at hu ⊢
      exact hu.map (proj K v : _ →+* v.adicCompletion K))]
    congr 3
    simp [a, ← proj_apply, map_sum]
  have hfin {f : ∀ v, W v} (hf : {v | f v ≠ w v}.Finite) :
      {v | l v (f v) ≠ 1}.Finite :=
    (hf.union hl).subset fun v hv ↦ by
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hv (by rw [h.1, h.2])
  -- At almost all `v` both `f v` and its translate have value `1`, which forces `ψ_v (a_v) = 1`.
  have hψfin : {v | localAddChar ψ v (a v) ≠ 1}.Finite := by
    refine ((hfin hf).union (hfin (finite_setOf_map_ne _
      (finite_setOf_map_proj_apply_ref_ne hw u) hf))).subset fun v hv ↦ ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    rw [hloc, h.1, mul_one, Units.val_eq_one] at h
    exact hv h.2
  have hprod : ψ a = ∏ᶠ v, localAddChar ψ v (a v) := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := hψfin.toFinset) _
      (by simp [Function.mulSupport])]
    exact (hasProd_localAddChar hψ a).unique (hasProd_prod_of_ne_finset_one fun v hv ↦ by
      simpa using hv)
  rw [LinearMap.comp_apply, restrictedTensorGL_tprod, dualProd_tprod, LinearMap.smul_apply,
    dualProd_tprod, smul_eq_mul, hprod, ← Units.coeHom_apply,
    MonoidHom.map_finprod _ hψfin, ← finprod_mul_distrib _ (hfin hf)]
  · exact finprod_congr hloc
  · exact hψfin.subset fun v hv h ↦ hv (by simp [h])

/-- **The factors of a generic restricted tensor product are generic.** -/
theorem IsWhittakerGeneric.of_restrictedTensorGL
    (h : (restrictedTensorGL ρ w hw).IsWhittakerGeneric ψ) (v : HeightOneSpectrum R) :
    (ρ v).IsWhittakerGeneric (localAddChar ψ v) := by
  obtain ⟨ℓ, hℓ, h0⟩ := isWhittakerGeneric_iff_exists.1 h
  obtain ⟨f, hf, hne⟩ := exists_apply_tprod_ne_zero h0
  exact isWhittakerGeneric_iff_exists.2 ⟨_, comp_tprodUpdate_mem_whittakerFunctionals hℓ f hf v,
    fun h ↦ hne (by simpa using LinearMap.congr_fun h (f v))⟩

/-- **Local uniqueness of Whittaker functionals implies global uniqueness**, for a restricted
tensor product over the finite places. -/
theorem rank_whittakerFunctionals_restrictedTensorGL_le_one [IsDomain k]
    (h : ∀ v, Module.rank k ((ρ v).whittakerFunctionals (localAddChar ψ v)) ≤ 1) :
    Module.rank k ((restrictedTensorGL ρ w hw).whittakerFunctionals ψ) ≤ 1 :=
  rank_le_one h fun _ ↦ comp_tprodUpdate_mem_whittakerFunctionals

/-- **Factorization of Whittaker functions.** Suppose that the Whittaker functionals of each `ρ v`
are unique up to scalars. Let `l v` be Whittaker functionals of `ρ v`, and `⨂ₜ f₀` a pure tensor
with `l v (f₀ v) = 1` for all `v`. Then the Whittaker function of `⨂ₜ f` for `ℓ` is the constant
`ℓ (⨂ₜ f₀)` times the product of the Whittaker functions of the `f v` for `l v`. -/
theorem whittakerMap_restrictedTensorGL_tprod [IsDomain k]
    (h : ∀ v, Module.rank k ((ρ v).whittakerFunctionals (localAddChar ψ v)) ≤ 1)
    (ℓ : (restrictedTensorGL ρ w hw).whittakerFunctionals ψ)
    (l : ∀ v, (ρ v).whittakerFunctionals (localAddChar ψ v)) {f₀ : ∀ v, W v}
    (hf₀ : {v | f₀ v ≠ w v}.Finite) (h₀ : ∀ v, (l v : Dual k (W v)) (f₀ v) = 1) (f : ∀ v, W v)
    (hf : {v | f v ≠ w v}.Finite) (g : GL (Fin (n + 1)) (FiniteAdeleRing R K)) :
    (whittakerMap ℓ (RestrictedTensor.tprod k w f hf)).val g =
      (ℓ : Dual k _) (RestrictedTensor.tprod k w f₀ hf₀) * ∏ᶠ v, (whittakerMap (l v) (f v)).val
        (GeneralLinearGroup.map (proj K v : _ →+* v.adicCompletion K) g) := by
  have hℓ := eq_smul_dualProd_of_rank_le_one h
    (comp_tprodUpdate_mem_whittakerFunctionals ℓ.property) (fun v ↦ (l v).property) hf₀ h₀
  rw [whittakerMap_apply_apply, restrictedTensorGL_tprod]
  refine (LinearMap.congr_fun hℓ _).trans ?_
  simp

end CommRing

section Field

variable [Field k] {W : HeightOneSpectrum R → Type*} [∀ v, AddCommGroup (W v)]
  [∀ v, Module k (W v)]
  {ρ : ∀ v : HeightOneSpectrum R, Representation k (GL (Fin (n + 1)) (v.adicCompletion K)) (W v)}
  {w : ∀ v, W v}
  {hw : ∀ᶠ v in cofinite, ∀ g ∈ (GeneralLinearGroup.map (n := Fin (n + 1))
    (v.adicCompletionIntegers K).subtype).range, ρ v g (w v) = w v}
  {ψ : AddChar (FiniteAdeleRing R K) kˣ}

/-- A nonzero Whittaker functional of a restricted tensor product gives Whittaker functionals `l v`
of the factors, and a pure tensor `⨂ₜ f₀` with `l v (f₀ v) = 1` for all `v`. -/
theorem exists_whittakerFunctionals_apply_eq_one {ℓ : Dual k (RestrictedTensor k W w)}
    (hℓ : ℓ ∈ (restrictedTensorGL ρ w hw).whittakerFunctionals ψ) (h0 : ℓ ≠ 0) :
    ∃ (l : ∀ v, (ρ v).whittakerFunctionals (localAddChar ψ v)) (f₀ : ∀ v, W v),
      {v | f₀ v ≠ w v}.Finite ∧ ∀ v, (l v : Dual k (W v)) (f₀ v) = 1 := by
  obtain ⟨l, f₀, hf₀, h⟩ :=
    exists_mem_and_apply_eq_one h0 (comp_tprodUpdate_mem_whittakerFunctionals hℓ)
  exact ⟨fun v ↦ ⟨l v, (h v).1⟩, f₀, hf₀, fun v ↦ (h v).2⟩

/-- **Genericity of a restricted tensor product** for a continuous character `ψ`: all the factors
must be generic, and at almost all places some Whittaker functional must be nonzero at the reference
vector. -/
theorem isWhittakerGeneric_restrictedTensorGL_iff [TopologicalSpace k] [T2Space k]
    (hψ : Continuous ψ) :
    (restrictedTensorGL ρ w hw).IsWhittakerGeneric ψ ↔
      (∀ v, (ρ v).IsWhittakerGeneric (localAddChar ψ v)) ∧
        ∀ᶠ v in cofinite, ∃ ℓ ∈ (ρ v).whittakerFunctionals (localAddChar ψ v), ℓ (w v) ≠ 0 := by
  refine ⟨fun h ↦ ⟨h.of_restrictedTensorGL, ?_⟩, fun ⟨hgen, hw1⟩ ↦ ?_⟩
  · obtain ⟨ℓ, hℓ, h0⟩ := isWhittakerGeneric_iff_exists.1 h
    obtain ⟨l, f₀, hf₀, hl⟩ := exists_whittakerFunctionals_apply_eq_one hℓ h0
    filter_upwards [hf₀.eventually_cofinite_notMem] with v hv
    exact ⟨l v, (l v).property, by simp [← not_not.1 hv, hl]⟩
  · -- Choose local functionals that are normalised on the reference vector wherever possible.
    have hex (v : HeightOneSpectrum R) : ∃ l ∈ (ρ v).whittakerFunctionals (localAddChar ψ v),
        l ≠ 0 ∧ ((∃ ℓ ∈ (ρ v).whittakerFunctionals (localAddChar ψ v), ℓ (w v) ≠ 0) →
          l (w v) = 1) := by
      by_cases h : ∃ ℓ ∈ (ρ v).whittakerFunctionals (localAddChar ψ v), ℓ (w v) ≠ 0
      · obtain ⟨ℓ, hℓ, h1⟩ := h
        have h2 : ((ℓ (w v))⁻¹ • ℓ) (w v) = 1 := by simp [h1]
        exact ⟨_, Submodule.smul_mem _ _ hℓ, fun h ↦ by simp [h] at h2, fun _ ↦ h2⟩
      · obtain ⟨ℓ, hℓ, h0⟩ := isWhittakerGeneric_iff_exists.1 (hgen v)
        exact ⟨ℓ, hℓ, h0, fun h' ↦ absurd h' h⟩
    choose l hl h0 h1 using hex
    have hfin : {v | l v (w v) ≠ 1}.Finite :=
      (eventually_cofinite.1 hw1).subset fun v hv h ↦ hv (h1 v h)
    exact isWhittakerGeneric_iff_exists.2
      ⟨_, dualProd_mem_whittakerFunctionals hψ hl hfin, dualProd_ne_zero hfin h0⟩

end Field

end Representation
