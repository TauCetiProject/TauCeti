/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import TauCeti.RingTheory.Derivation.PCurvature.Flat
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The `p`-curvature of a flat connection as a Frobenius-semilinear map

Katz's `p`-linearity `ψ(a • D) = a ^ p • ψ(D)` and additivity `ψ(D + E) = ψ(D) + ψ(E)` say that the
`p`-curvature of a flat connection is a map from derivations to `A`-linear endomorphisms that is
semilinear along the Frobenius of `A`. Hence it vanishes as soon as it vanishes on derivations
spanning `Derivation R A A` over `A`. When `Ω[A⁄R]` has a basis of exact differentials `ds_i`, it
vanishes exactly when `(∇_{∂_i}) ^ p = 0` for every dual derivation `∂_i`.

## Main declarations

* `TauCeti.ModuleConnection.IsFlat.pCurvatureSemilinear`: the `p`-curvature of a flat connection
  as a Frobenius-semilinear map.
* `TauCeti.ModuleConnection.IsFlat.pCurvature_eq_zero_of_span_derivation_eq_top`: vanishing of the
  `p`-curvature is detected on a spanning set of derivations.
* `LinearMap.prod_map_mem_of_span_eq_top`: submodule membership of `ν`-fold products of values of a
  semilinear map into an algebra is detected on a spanning set.
* `TauCeti.ModuleConnection.IsFlat.prod_pCurvature_eq_zero_of_span_derivation_eq_top`: vanishing of
  all `ν`-fold products of `p`-curvatures is detected on a spanning set of derivations.
* `TauCeti.ModuleConnection.IsFlat.forall_pCurvature_eq_zero_iff`: the criterion in coordinates.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Proposition 5.2.
  <https://www.numdam.org/item/PMIHES_1970__39__175_0/>
-/

public section

open TensorProduct

namespace TauCeti.ModuleConnection

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  {c : ModuleConnection (KaehlerDifferential.D R A) M}

/-- The `p`-curvature `D ↦ ψ(D)` of a flat connection, as a map semilinear along the Frobenius
of `A`. -/
noncomputable def IsFlat.pCurvatureSemilinear (hc : c.IsFlat) (p : ℕ) [ExpChar A p] :
    Derivation R A A →ₛₗ[frobenius A p] Module.End A M where
  toFun := c.pCurvature p
  map_add' := hc.pCurvature_add p
  map_smul' a D := by rw [pCurvature_smul, frobenius_def]

@[simp]
theorem IsFlat.pCurvatureSemilinear_apply (hc : c.IsFlat) (p : ℕ) [ExpChar A p]
    (D : Derivation R A A) : hc.pCurvatureSemilinear p D = c.pCurvature p D :=
  (rfl)

/-- The `p`-curvature of a flat connection vanishes if it vanishes along derivations that span
all derivations over `A`. -/
theorem IsFlat.pCurvature_eq_zero_of_span_derivation_eq_top (hc : c.IsFlat) (p : ℕ) [ExpChar A p]
    {s : Set (Derivation R A A)} (hs : Submodule.span A s = ⊤)
    (h : ∀ D ∈ s, c.pCurvature p D = 0) (D : Derivation R A A) : c.pCurvature p D = 0 := by
  have h0 : hc.pCurvatureSemilinear p = 0 := LinearMap.ext_on hs fun E hE ↦ by simpa using h E hE
  simpa using LinearMap.congr_fun h0 D

/-- If `f : V →ₛₗ[σ] B` is a semilinear map into an `A`-algebra `B` and every `ν`-fold product
of values of `f` on a spanning set `s` lies in an `A`-submodule `T` of `B`, then every `ν`-fold
product of values of `f` lies in `T`. -/
theorem _root_.LinearMap.prod_map_mem_of_span_eq_top {A V B : Type*} [CommSemiring A]
    [AddCommMonoid V] [Module A V] [Semiring B] [Algebra A B] {σ : A →+* A}
    (f : V →ₛₗ[σ] B) {s : Set V} (hs : Submodule.span A s = ⊤) :
    ∀ {ν : ℕ} (T : Submodule A B),
      (∀ L : List V, L.length = ν → (∀ v ∈ L, v ∈ s) → (L.map f).prod ∈ T) →
      ∀ L : List V, L.length = ν → (L.map f).prod ∈ T
  | 0, _, h, L, hlen => h L hlen fun _ hm ↦ by simp [List.eq_nil_of_length_eq_zero hlen] at hm
  | _ + 1, _, _, [], hlen => by simp at hlen
  | ν + 1, T, h, v :: vs, hlen => by
    have hvs : vs.length = ν := Nat.succ_injective hlen
    have hstep : ∀ w ∈ s, f w ∈ T.comap (LinearMap.mulRight A (vs.map f).prod) := fun w hw ↦ by
      have hrec := f.prod_map_mem_of_span_eq_top hs (T.comap (LinearMap.mulLeft A (f w)))
        (fun L₁ hL₁ hL₁s ↦ by
          simpa only [Submodule.mem_comap, LinearMap.mulLeft_apply, List.map_cons,
            List.prod_cons] using
            h (w :: L₁) (by simp [hL₁]) (List.forall_mem_cons.mpr ⟨hw, hL₁s⟩))
        vs hvs
      simpa only [Submodule.mem_comap, LinearMap.mulRight_apply, LinearMap.mulLeft_apply] using hrec
    have hmem : v ∈ Submodule.span A s := hs.symm ▸ Submodule.mem_top
    have hv := (Submodule.image_span_subset f s
      (T.comap (LinearMap.mulRight A (vs.map f).prod))).2 hstep ⟨v, hmem, rfl⟩
    simpa only [List.map_cons, List.prod_cons, SetLike.mem_coe, Submodule.mem_comap,
      LinearMap.mulRight_apply] using hv

/-- For a flat connection, if every `ν`-fold product of `p`-curvatures along derivations in a
spanning set `s` vanishes, then every `ν`-fold product of `p`-curvatures vanishes. -/
theorem IsFlat.prod_pCurvature_eq_zero_of_span_derivation_eq_top (hc : c.IsFlat) (p : ℕ)
    [ExpChar A p] {s : Set (Derivation R A A)} (hs : Submodule.span A s = ⊤) {ν : ℕ}
    (h : ∀ L : List (Derivation R A A), L.length = ν → (∀ D ∈ L, D ∈ s) →
      (L.map (c.pCurvature p)).prod = 0)
    (L : List (Derivation R A A)) (hlen : L.length = ν) :
    (L.map (c.pCurvature p)).prod = 0 := by
  have hfun : c.pCurvature p = hc.pCurvatureSemilinear p :=
    funext fun D ↦ (hc.pCurvatureSemilinear_apply p D).symm
  rw [hfun] at h ⊢
  exact (Submodule.mem_bot A).mp <| (hc.pCurvatureSemilinear p).prod_map_mem_of_span_eq_top hs ⊥
    (fun L₁ hL₁ hL₁s ↦ (Submodule.mem_bot A).mpr (h L₁ hL₁ hL₁s)) L hlen

/-- If `Ω[A⁄R]` has a basis of exact differentials, possibly infinite, with dual derivations `∂_i`,
the `p`-curvature of a flat connection vanishes if and only if `(∇_{∂_i}) ^ p = 0` for all `i`. -/
theorem IsFlat.forall_pCurvature_eq_zero_iff {ι : Type*} {b : Module.Basis ι A Ω[A⁄R]} {s : ι → A}
    (hs : ∀ i, KaehlerDifferential.D R A (s i) = b i) (hc : c.IsFlat) (p : ℕ) [Fact p.Prime]
    [CharP A p] :
    (∀ D, c.pCurvature p D = 0) ↔ ∀ i, c.evalDerivation (b.dualDerivation i) ^ p = 0 := by
  classical
  simp only [← pCurvature_dualDerivation_restrictScalars c hs]
  refine ⟨fun h i ↦ by rw [h, LinearMap.restrictScalars_zero], fun h D ↦ LinearMap.ext fun m ↦ ?_⟩
  obtain ⟨f, hf⟩ := TensorProduct.eq_repr_basis_right b (c m)
  let J := f.support
  let E := D - ∑ i ∈ J, D (s i) • b.dualDerivation i
  have hE : ∀ j ∈ J, E (s j) = 0 := fun j hj ↦ by
    simp [E, Module.Basis.dualDerivation_apply_of_kaehlerD_eq hs, hj]
  have hz (F : Derivation R A A) (hF : ∀ j ∈ J, F (s j) = 0) : c.evalDerivation F m = 0 := by
    rw [evalDerivation_apply, ← hf, Finsupp.sum, map_sum,
      Finset.sum_eq_zero fun j hj ↦ by simp [← hs, hF j hj], map_zero]
  have h0 (i : ι) : hc.pCurvatureSemilinear p (b.dualDerivation i) = 0 :=
    LinearMap.restrictScalars_injective R (h i)
  have hD : c.pCurvature p D = c.pCurvature p E := by
    simp only [← hc.pCurvatureSemilinear_apply, E, map_sub, map_sum, LinearMap.map_smulₛₗ, h0,
      smul_zero, Finset.sum_const_zero, sub_zero]
  rw [hD, pCurvature_apply, hz _ fun j hj ↦ E.pPow_apply_eq_zero_of_apply_eq_zero p (hE j hj),
    Module.End.pow_map_zero_of_le (Fact.out : p.Prime).one_le (by simpa using hz E hE), sub_zero,
    LinearMap.zero_apply]

end TauCeti.ModuleConnection
