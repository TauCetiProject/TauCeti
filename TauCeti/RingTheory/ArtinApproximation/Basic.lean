/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.RingTheory.AdicCompletion.AlgHom

/-!
# The Artin approximation property of a local ring

Let `A` be a local ring with maximal ideal `𝔪` and `𝔪`-adic completion `Â`. We say that `A` has
the *Artin approximation property* (`TauCeti.HasArtinApproximation`) if formal solutions of
polynomial systems over `A` can be approximated to every order by genuine solutions: for every
finitely presented `A`-algebra `B`, every `A`-algebra map `φ : B → Â` and every `n`, there is an
`A`-algebra map `ψ : B → A` such that `φ b ≡ ψ b` modulo `(𝔪Â)ⁿ` for every `b : B`.

The definition asks neither that `A` be Noetherian, complete nor henselian. Artin's approximation
theorem gives the property for henselian Noetherian local rings whose completion map is regular
(Stacks, Tag 07QY); without henselianity it fails in general, see
`TauCeti/Examples/RingTheory/ArtinApproximation.lean`.

## Main definitions and results

* `TauCeti.HasArtinApproximation`: the approximation property of a local ring.
* `TauCeti.hasArtinApproximation_iff_aeval`: the approximation property in coordinates. A formal
  solution `x : Fin k → Â` of finitely many polynomial equations `f : Fin m → A[X₀, …, Xₖ₋₁]` can
  be approximated modulo `(𝔪Â)ⁿ` by a solution `y : Fin k → A`. Congruence of the solutions on
  the chosen generators gives congruence on all of `B` by `MvPolynomial.aeval_sub_aeval_mem`.
* `TauCeti.HasArtinApproximation.of_ringEquiv`: the property is invariant under ring isomorphism.
* `TauCeti.HasArtinApproximation.of_isAdicComplete`: an `𝔪`-adically complete local ring has the
  property, with exact solutions at every order; in particular every field has it
  (`TauCeti.hasArtinApproximation_of_field`).

## References

* M. Artin, *Algebraic approximation of structures over complete local rings*, Publ. Math.
  IHÉS 36 (1969), 23–58.
* The Stacks Project, Smoothing Ring Maps, Section 16.13, Tags 07QY and 07QZ.
-/

public section

universe u

open IsLocalRing

namespace TauCeti

open MvPolynomial

variable (A : Type u) [CommRing A] [IsLocalRing A]

/-- A local ring `A` has the **Artin approximation property** if every formal solution of a finite
system of polynomial equations over `A` can be approximated to every order by a solution in `A`.
Without coordinates: for every finitely presented `A`-algebra `B`, every `A`-algebra map `φ` from
`B` to the completion `Â` of `A` at its maximal ideal `𝔪`, and every `n`, there is an `A`-algebra
map `ψ : B → A` with `φ b ≡ ψ b` modulo `(𝔪Â)ⁿ` for all `b : B`.
See `TauCeti.hasArtinApproximation_iff_aeval` for the formulation in coordinates. -/
def HasArtinApproximation : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B]
    (φ : B →ₐ[A] AdicCompletion (maximalIdeal A) A) (n : ℕ),
    ∃ ψ : B →ₐ[A] A, ∀ b : B,
      φ b - algebraMap A (AdicCompletion (maximalIdeal A) A) (ψ b) ∈
        (maximalIdeal A).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) ^ n

/-- Unfolding `TauCeti.HasArtinApproximation`: every `A`-algebra map from a finitely presented
`A`-algebra to the completion `Â` agrees modulo every `(𝔪Â)ⁿ` with an `A`-algebra map to `A`. -/
theorem hasArtinApproximation_iff :
    HasArtinApproximation A ↔
      ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B]
        (φ : B →ₐ[A] AdicCompletion (maximalIdeal A) A) (n : ℕ),
        ∃ ψ : B →ₐ[A] A, ∀ b : B,
          φ b - algebraMap A (AdicCompletion (maximalIdeal A) A) (ψ b) ∈
            (maximalIdeal A).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) ^ n :=
  Iff.rfl

/-- **The Artin approximation property in coordinates.** A local ring `A` has the Artin
approximation property if and only if, for every finite system of polynomial equations
`f : Fin m → MvPolynomial (Fin k) A`, every solution `x` in the completion `Â` and every `n`, there
is a solution `y` in `A` with `x j ≡ y j` modulo `(𝔪Â)ⁿ` for every coordinate `j`. -/
theorem hasArtinApproximation_iff_aeval :
    HasArtinApproximation A ↔
      ∀ (k m : ℕ) (f : Fin m → MvPolynomial (Fin k) A)
        (x : Fin k → AdicCompletion (maximalIdeal A) A), (∀ i, aeval x (f i) = 0) → ∀ n : ℕ,
        ∃ y : Fin k → A, (∀ i, aeval y (f i) = 0) ∧ ∀ j,
          x j - algebraMap A (AdicCompletion (maximalIdeal A) A) (y j) ∈
            (maximalIdeal A).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) ^ n := by
  constructor
  · intro h k m f x hx n
    -- Apply the property to `B = A[X] ⧸ (f)` and the map `B → Â` given by evaluation at `x`.
    let I := Ideal.span (Set.range f)
    have : Algebra.FinitePresentation A (MvPolynomial (Fin k) A ⧸ I) :=
      .quotient (Submodule.fg_span (Set.finite_range f))
    have hxI : I ≤ RingHom.ker (aeval (R := A) x : MvPolynomial (Fin k) A →+* _) :=
      Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ RingHom.mem_ker.mpr (by exact hx i))
    obtain ⟨ψ, hψ⟩ := h _
      (Ideal.Quotient.liftₐ I (aeval x) fun p hp ↦ RingHom.mem_ker.mp (hxI hp)) n
    have hψX : ψ.comp (Ideal.Quotient.mkₐ A I) =
        aeval fun j ↦ ψ (Ideal.Quotient.mkₐ A I (X j)) := aeval_unique _
    refine ⟨fun j ↦ ψ (Ideal.Quotient.mkₐ A I (X j)), fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [← hψX, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self i)), map_zero]
    · have := hψ (Ideal.Quotient.mkₐ A I (X j))
      rwa [← AlgHom.comp_apply _ (Ideal.Quotient.mkₐ A I), Ideal.Quotient.liftₐ_comp,
        aeval_X] at this
  · intro h B _ _ hB φ n
    -- Present `B` as `A[X] ⧸ (g)` and approximate the formal solution given by the images of the
    -- variables.
    obtain ⟨k, I, e, hI⟩ := Algebra.FinitePresentation.iff.mp hB
    obtain ⟨m, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
    let π : MvPolynomial (Fin k) A →ₐ[A] B := (e : _ →ₐ[A] B).comp (Ideal.Quotient.mkₐ A I)
    have hπ : ∀ p ∈ I, π p = 0 := fun p hp ↦ by
      simp [π, Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    have hφπ : φ.comp π = aeval fun j ↦ φ (π (X j)) := aeval_unique _
    obtain ⟨y, hy, hxy⟩ := h k m g (fun j ↦ φ (π (X j)))
      (fun i ↦ by rw [← hφπ, AlgHom.comp_apply, hπ _ (hg ▸ Submodule.subset_span ⟨i, rfl⟩),
        map_zero]) n
    have hyI : I ≤ RingHom.ker (aeval (R := A) y : MvPolynomial (Fin k) A →+* A) := hg ▸
      Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ RingHom.mem_ker.mpr (hy i))
    let ψ := Ideal.Quotient.liftₐ I (aeval y) fun p hp ↦ RingHom.mem_ker.mp (hyI hp)
    refine ⟨ψ.comp (e.symm : B →ₐ[A] _), fun b ↦ ?_⟩
    -- Write `b` as the class of a polynomial `p`; both maps evaluate `p` at the respective
    -- solutions, which agree modulo `(𝔪Â)ⁿ`.
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (e.symm b)
    have hφb : φ b = aeval (fun j ↦ φ (π (X j))) p := by
      rw [← hφπ, AlgHom.comp_apply]
      simp [π, hp]
    have hψb : ψ.comp (e.symm : B →ₐ[A] _) b = aeval y p := by
      simp [ψ, ← hp]
    rw [hφb, hψb, ← aeval_algebraMap_apply]
    exact aeval_sub_aeval_mem p hxy

namespace HasArtinApproximation

variable {A}

/-- The Artin approximation property is invariant under isomorphism of local rings. -/
theorem of_ringEquiv {A' : Type*} [CommRing A'] [IsLocalRing A'] (e : A ≃+* A')
    (h : HasArtinApproximation A) : HasArtinApproximation A' := by
  rw [hasArtinApproximation_iff_aeval] at h ⊢
  intro k m f' x' hx' n
  -- The isomorphism of completions induced by `e`, compatible with the maps from `A` and `A'`.
  let ê := AdicCompletion.congrₐ e.toIntAlgEquiv (map_ringEquiv_maximalIdeal e)
  have hê : ∀ a : A, ê (algebraMap A _ a) = algebraMap A' _ (e a) := fun a ↦ by
    simpa [ê, AdicCompletion.algebraMap_apply, RingEquiv.coe_toIntAlgEquiv] using
      AdicCompletion.congrₐ_of e.toIntAlgEquiv (map_ringEquiv_maximalIdeal e) a
  have hêsymm : ∀ a' : A', ê.symm (algebraMap A' _ a') = algebraMap A _ (e.symm a') := fun a' ↦ by
    simpa [ê, AdicCompletion.algebraMap_apply, RingEquiv.symm_toIntAlgEquiv,
      RingEquiv.coe_toIntAlgEquiv] using
      AdicCompletion.congrₐ_symm_of e.toIntAlgEquiv (map_ringEquiv_maximalIdeal e) a'
  -- Transport the system along `e.symm`, and its formal solution along `ê.symm`.
  have hval : ∀ p : MvPolynomial (Fin k) A',
      aeval (fun j ↦ ê.symm (x' j)) (map (e.symm : A' →+* A) p) = ê.symm (aeval x' p) := fun p ↦
    (map_aeval_eq_aeval_map (e.symm : A' →+* A)
      (ê.symm : AdicCompletion (maximalIdeal A') A' →+* AdicCompletion (maximalIdeal A) A)
      (RingHom.ext fun a' ↦ (hêsymm a').symm) p x').symm
  have hval' : ∀ p : MvPolynomial (Fin k) A', ∀ y : Fin k → A,
      e (aeval y (map (e.symm : A' →+* A) p)) = aeval (fun j ↦ e (y j)) p := by
    intro p y
    have := map_aeval_eq_aeval_map (e : A →+* A') (e : A →+* A') rfl (map (e.symm : A' →+* A) p) y
    rw [map_map, RingEquiv.comp_symm, map_id] at this
    exact this
  obtain ⟨y, hy, hxy⟩ := h k m (fun i ↦ map (e.symm : A' →+* A) (f' i)) (fun j ↦ ê.symm (x' j))
    (fun i ↦ by rw [hval, hx', map_zero]) n
  refine ⟨fun j ↦ e (y j), fun i ↦ by rw [← hval', hy, map_zero], fun j ↦ ?_⟩
  -- The isomorphism `ê` carries `(𝔪Â)ⁿ` onto `(𝔪'Â')ⁿ`.
  have hmap : ((maximalIdeal A).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) ^ n).map
      (ê : AdicCompletion (maximalIdeal A) A →+* AdicCompletion (maximalIdeal A') A') =
      (maximalIdeal A').map (algebraMap A' (AdicCompletion (maximalIdeal A') A')) ^ n := by
    have hm : (maximalIdeal A').map (algebraMap A' (AdicCompletion (maximalIdeal A') A')) =
        ((maximalIdeal A).map (e : A →+* A')).map (algebraMap A' _) := by
      rw [map_ringEquiv_maximalIdeal]
    rw [Ideal.map_pow, Ideal.map_map, hm, Ideal.map_map]
    congr 2
    exact RingHom.ext hê
  rw [← hmap]
  convert Ideal.mem_map_of_mem (ê : _ →+* AdicCompletion (maximalIdeal A') A') (hxy j) using 1
  simp [hê]

/-- An `𝔪`-adically complete local ring has the Artin approximation property: a formal solution
is already a solution in `A`, which agrees with it modulo every power of `𝔪Â`. -/
theorem of_isAdicComplete [IsAdicComplete (maximalIdeal A) A] : HasArtinApproximation A :=
  fun _ _ _ _ φ _ ↦ ⟨((AdicCompletion.ofAlgEquiv (maximalIdeal A)).symm : _ →ₐ[A] A).comp φ,
    fun b ↦ by simp [AdicCompletion.algebraMap_apply]⟩

end HasArtinApproximation

/-- A field has the Artin approximation property: its maximal ideal is zero, so it is its own
completion. -/
theorem hasArtinApproximation_of_field (K : Type u) [Field K] : HasArtinApproximation K := by
  have : IsAdicComplete (maximalIdeal K) K := by
    rw [maximalIdeal_eq_bot]
    infer_instance
  exact .of_isAdicComplete

end TauCeti
