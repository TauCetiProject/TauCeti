/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.CompactSupport.OpenClosed
public import TauCeti.Topology.LocallyConstant.Free

/-!
# Base change of locally constant functions with compact support

Let `X` be a Hausdorff space, `R` a commutative semiring and `N` an `R`-module. The natural map

`N ⊗[R] C_c^∞(X, R) → C_c^∞(X, N)`, `n ⊗ f ↦ (x ↦ f x • n)`

(`LocallyConstant.compactlySupported.scalarRightHom`) is a linear equivalence
(`LocallyConstant.compactlySupported.scalarRight`). For compact `X` this is
`TauCeti.locallyConstantScalarRight`. In general, every element of `N ⊗[R] C_c^∞(X, R)` is pulled
back from `N ⊗[R] C_c^∞(K, R)` along extension by zero, for a compact open `K ⊆ X` containing the
supports of the functions involved, and extension by zero is compatible with the two maps and
injective. No hypothesis on `X` beyond Hausdorffness is needed: the supports of compactly supported
locally constant functions are themselves compact open.

Taking `N = S` a commutative `R`-algebra gives the base change `S ⊗[R] C_c^∞(X, R) ≅ C_c^∞(X, S)`
of test functions, the module part of `H(G, A) ⊗_A B ≅ H(G, B)` for Hecke algebras.

## Main definitions and results

* `LocallyConstant.compactlySupported.scalarRightHom`: the natural map
  `N ⊗[R] C_c^∞(X, R) →ₗ[S] C_c^∞(X, N)`.
* `LocallyConstant.compactlySupported.scalarRightHom_bijective`: it is bijective on a Hausdorff
  space.
* `LocallyConstant.compactlySupported.scalarRight`: the resulting linear equivalence.
* `LocallyConstant.compactlySupported.coe_scalarRightHom_eq_locallyConstantScalarRightHom`,
  `LocallyConstant.compactlySupported.coe_scalarRight_eq_locallyConstantScalarRight`: after
  forgetting compact supports, they agree with `TauCeti.locallyConstantScalarRightHom` and, on a
  compact space, with `TauCeti.locallyConstantScalarRight`.
* `LocallyConstant.compactlySupported.scalarRightHom_lTensor_extendByZero`,
  `LocallyConstant.compactlySupported.scalarRight_lTensor_extendByZero`: both commute with extension
  by zero from an open subset.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §2.1, pp. 11–12.
-/

public section

open Function Set TensorProduct

namespace LocallyConstant.compactlySupported

section ScalarRight

variable (R : Type*) [CommSemiring R] (S : Type*) [CommSemiring S] [Algebra R S]
  (N : Type*) [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
  (X : Type*) [TopologicalSpace X]

/-- The bilinear map `(n, f) ↦ (x ↦ f x • n)` underlying `scalarRightHom`. -/
private def scalarRightBil :
    N →ₗ[S] compactlySupported R X R →ₗ[R] compactlySupported S X N where
  toFun n :=
    { toFun f := ⟨(f : LocallyConstant X R).map (· • n),
        map_mem_compactlySupported f.property (zero_smul R n)⟩
      map_add' f g := by
        ext x
        simp [add_smul]
      map_smul' c f := by
        ext x
        simp [mul_smul] }
  map_add' n m := by
    ext f x
    simp
  map_smul' s n := by
    ext f x
    simpa using smul_comm ((f : LocallyConstant X R) x) s n

/-- The natural map `N ⊗[R] C_c^∞(X, R) → C_c^∞(X, N)`, `n ⊗ f ↦ (x ↦ f x • n)`. On a Hausdorff
space it is a linear equivalence, `scalarRight`. -/
def scalarRightHom : N ⊗[R] compactlySupported R X R →ₗ[S] compactlySupported S X N :=
  AlgebraTensorModule.lift (scalarRightBil R S N X)

variable {R S N X}

@[simp]
theorem scalarRightHom_tmul_apply (n : N) (f : compactlySupported R X R) (x : X) :
    (scalarRightHom R S N X (n ⊗ₜ f) : LocallyConstant X N) x =
      (f : LocallyConstant X R) x • n := by
  simp [scalarRightHom, scalarRightBil]

/-- After forgetting compact supports, `scalarRightHom` is
`TauCeti.locallyConstantScalarRightHom` precomposed with the inclusion
`C_c^∞(X, R) → C^∞(X, R)`. -/
theorem coe_scalarRightHom_eq_locallyConstantScalarRightHom (t : N ⊗[R] compactlySupported R X R) :
    (scalarRightHom R S N X t : LocallyConstant X N) =
      TauCeti.locallyConstantScalarRightHom R S N X
        ((compactlySupported R X R).subtype.lTensor N t) := by
  induction t using TensorProduct.inductionOn with
  | tmul n f => ext; simp
  | add t₁ t₂ h₁ h₂ => simp only [map_add, Submodule.coe_add, h₁, h₂]

/-- **On a compact space `scalarRightHom` is bijective**, by
`TauCeti.locallyConstantScalarRightHom_bijective`. -/
private theorem scalarRightHom_bijective_of_compactSpace [CompactSpace X] :
    Bijective (scalarRightHom R S N X) := by
  set e := LinearEquiv.ofTop (compactlySupported R X R) (compactlySupported_eq_top ..) with he
  have hcomp : Bijective (TauCeti.locallyConstantScalarRightHom R S N X ∘ (e.lTensor N)) :=
    (TauCeti.locallyConstantScalarRightHom_bijective R S N X).comp (e.lTensor N).bijective
  have heq (t : N ⊗[R] compactlySupported R X R) :
      (scalarRightHom R S N X t : LocallyConstant X N) =
        TauCeti.locallyConstantScalarRightHom R S N X (e.lTensor N t) := by
    rw [coe_scalarRightHom_eq_locallyConstantScalarRightHom, ← LinearEquiv.coe_coe,
      LinearEquiv.coe_lTensor, he, LinearEquiv.toLinearMap_ofTop]
  refine ⟨fun t₁ t₂ h ↦ hcomp.1 ?_, fun g ↦ ?_⟩
  · simp only [comp_apply, ← heq, h]
  · obtain ⟨t, ht⟩ := hcomp.2 (g : LocallyConstant X N)
    exact ⟨t, Subtype.ext (by rw [heq]; exact ht)⟩

variable [T2Space X]

/-- Extension by zero from an open subset `K` is compatible with `scalarRightHom`. -/
theorem scalarRightHom_lTensor_extendByZero {K : Set X} (hK : IsOpen K)
    (t : N ⊗[R] compactlySupported R K R) :
    scalarRightHom R S N X ((extendByZero R R hK).lTensor N t) =
      extendByZero S N hK (scalarRightHom R S N K t) := by
  induction t using TensorProduct.inductionOn with
  | tmul n f =>
    ext x
    by_cases hx : x ∈ K
    · simp [extendByZero_apply_coe hK _ ⟨x, hx⟩]
    · simp [extendByZero_apply_of_notMem hK _ hx]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]

/-- If restricting to a compact open `L` and extending by zero fixes a tensor, so does restricting
to any larger compact open `K` and extending by zero. -/
private theorem lTensor_extendByZero_restrict_of_subset {K L : Set X} (hKo : IsOpen K)
    (hKc : IsCompact K) (hLo : IsOpen L) (hLc : IsCompact L) (hL : L ⊆ K)
    {s : N ⊗[R] compactlySupported R X R}
    (hs : (extendByZero R R hLo).lTensor N ((restrict R R hLc.isClosed).lTensor N s) = s) :
    (extendByZero R R hKo).lTensor N ((restrict R R hKc.isClosed).lTensor N s) = s := by
  have hcomp : (extendByZero R R hKo ∘ₗ restrict R R hKc.isClosed) ∘ₗ
      (extendByZero R R hLo ∘ₗ restrict R R hLc.isClosed) =
      extendByZero R R hLo ∘ₗ restrict R R hLc.isClosed := by
    refine LinearMap.ext fun f ↦ extendByZero_restrict_of_support_subset ⟨hKc.isClosed, hKo⟩ ?_
    intro x hx
    by_contra hxK
    exact hx (by simp [extendByZero_apply_of_notMem hLo _ fun h ↦ hxK (hL h)])
  have hs' : (extendByZero R R hLo ∘ₗ restrict R R hLc.isClosed).lTensor N s = s := by
    rwa [LinearMap.lTensor_comp_apply]
  rw [← LinearMap.lTensor_comp_apply]
  conv_lhs => rw [← hs']
  rw [← LinearMap.lTensor_comp_apply, hcomp, hs']

/-- Every tensor is fixed by restricting to some compact open `K` and extending by zero. -/
private theorem exists_lTensor_extendByZero_restrict (t : N ⊗[R] compactlySupported R X R) :
    ∃ (K : Set X) (hKo : IsOpen K) (hKc : IsCompact K),
      ((extendByZero R R hKo).lTensor N ((restrict R R hKc.isClosed).lTensor N t)) = t := by
  induction t using TensorProduct.inductionOn with
  | tmul n f =>
    have hf := (f : LocallyConstant X R).isClopen_support
    have hc := hasCompactSupport_iff_isCompact_support.1 (mem_compactlySupported.1 f.property)
    refine ⟨_, hf.isOpen, hc, ?_⟩
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      extendByZero_restrict_of_support_subset ⟨hc.isClosed, hf.isOpen⟩ subset_rfl]
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨K₁, hK₁o, hK₁c, h₁⟩ := h₁
    obtain ⟨K₂, hK₂o, hK₂c, h₂⟩ := h₂
    have hKo := hK₁o.union hK₂o
    have hKc := hK₁c.union hK₂c
    refine ⟨K₁ ∪ K₂, hKo, hKc, ?_⟩
    rw [map_add, map_add,
      lTensor_extendByZero_restrict_of_subset hKo hKc hK₁o hK₁c subset_union_left h₁,
      lTensor_extendByZero_restrict_of_subset hKo hKc hK₂o hK₂c subset_union_right h₂]

variable (R S N X)

/-- **Base change of test functions.** On a Hausdorff space, `n ⊗ f ↦ (x ↦ f x • n)` is a
bijection `N ⊗[R] C_c^∞(X, R) → C_c^∞(X, N)`. -/
theorem scalarRightHom_bijective : Bijective (scalarRightHom R S N X) := by
  refine ⟨?_, fun g ↦ ?_⟩
  · intro t₁ t₂ h
    obtain ⟨K₁, hK₁o, hK₁c, h₁⟩ := exists_lTensor_extendByZero_restrict (N := N) t₁
    obtain ⟨K₂, hK₂o, hK₂c, h₂⟩ := exists_lTensor_extendByZero_restrict (N := N) t₂
    have hKo := hK₁o.union hK₂o
    have hKc := hK₁c.union hK₂c
    have : CompactSpace ↥(K₁ ∪ K₂) := isCompact_iff_compactSpace.1 hKc
    rw [← lTensor_extendByZero_restrict_of_subset hKo hKc hK₁o hK₁c subset_union_left h₁,
      ← lTensor_extendByZero_restrict_of_subset hKo hKc hK₂o hK₂c subset_union_right h₂] at h ⊢
    rw [scalarRightHom_lTensor_extendByZero, scalarRightHom_lTensor_extendByZero] at h
    rw [(scalarRightHom_bijective_of_compactSpace (R := R) (S := S) (N := N)).1
      (extendByZero_injective hKo h)]
  · -- `g` is the extension by zero of its restriction to its compact open support.
    have hg := (g : LocallyConstant X N).isClopen_support
    have hKc : IsCompact (support (g : LocallyConstant X N)) :=
      hasCompactSupport_iff_isCompact_support.1 (mem_compactlySupported.1 g.property)
    have : CompactSpace (support (g : LocallyConstant X N)) := isCompact_iff_compactSpace.1 hKc
    obtain ⟨s, hs⟩ := (scalarRightHom_bijective_of_compactSpace (R := R) (S := S) (N := N)).2
      (restrict S N hKc.isClosed g)
    refine ⟨(extendByZero R R hg.isOpen).lTensor N s, ?_⟩
    rw [scalarRightHom_lTensor_extendByZero, hs,
      extendByZero_restrict_of_support_subset hg subset_rfl]

/-- **Base change of test functions**: on a Hausdorff space `X`,
`N ⊗[R] C_c^∞(X, R) ≃ C_c^∞(X, N)` by `n ⊗ f ↦ (x ↦ f x • n)`. -/
noncomputable def scalarRight : N ⊗[R] compactlySupported R X R ≃ₗ[S] compactlySupported S X N :=
  .ofBijective _ (scalarRightHom_bijective R S N X)

@[simp]
theorem scalarRight_apply (t : N ⊗[R] compactlySupported R X R) :
    scalarRight R S N X t = scalarRightHom R S N X t :=
  (rfl)

variable {R S N X} in
/-- On a compact space, `scalarRight` is `TauCeti.locallyConstantScalarRight` precomposed with the
inclusion `C_c^∞(X, R) → C^∞(X, R)`, after forgetting compact supports. -/
theorem coe_scalarRight_eq_locallyConstantScalarRight [CompactSpace X]
    (t : N ⊗[R] compactlySupported R X R) :
    (scalarRight R S N X t : LocallyConstant X N) =
      TauCeti.locallyConstantScalarRight R S N X
        ((compactlySupported R X R).subtype.lTensor N t) := by
  rw [scalarRight_apply, TauCeti.locallyConstantScalarRight_apply,
    coe_scalarRightHom_eq_locallyConstantScalarRightHom]

variable {R S N X} in
/-- Extension by zero from an open subset `K` is compatible with `scalarRight`. -/
theorem scalarRight_lTensor_extendByZero {K : Set X} (hK : IsOpen K)
    (t : N ⊗[R] compactlySupported R K R) :
    scalarRight R S N X ((extendByZero R R hK).lTensor N t) =
      extendByZero S N hK (scalarRight R S N K t) :=
  scalarRightHom_lTensor_extendByZero hK t

end ScalarRight

end LocallyConstant.compactlySupported
