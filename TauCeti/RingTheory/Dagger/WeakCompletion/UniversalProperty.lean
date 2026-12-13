/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.IntegralWashnitzer.WeaklyCompleteFG
public import TauCeti.RingTheory.Dagger.WeakCompletion.Presentation
import TauCeti.RingTheory.Dagger.WeakCompletion.Quotient
import TauCeti.RingTheory.FiniteType.Generators

/-!
# The universal property of the Monsky–Washnitzer weak completion

Let `K` be a complete ultrametric field whose valuation unit ball `O = K°` is noetherian (for
instance a complete discretely valued field), and let `π ∈ O` be nonzero with `‖π‖ < 1`. Recall
(`TauCeti.Dagger.IsWeaklyCompleteFG`, in `IntegralWashnitzer/WeaklyCompleteFG`) that an
`O`-algebra `B` is *weakly complete finitely generated* if it is isomorphic to a quotient
`O⟨Y₁, …, Y_m⟩† ⧸ J` of an integral Monsky–Washnitzer algebra; such a `B` is `π`-adically
separated, and polynomial evaluation `O[X₁, …, X_k] → B` extends uniquely to `O⟨X₁, …, X_k⟩†`.

For a finitely generated `O`-algebra `S`, the weak completion `S†` is weakly complete finitely
generated, by the Monsky–Washnitzer presentation `S† ≅ O⟨X⟩† ⧸ (I · O⟨X⟩†)`
(`TauCeti.Dagger.weakCompletion.presentationAlgEquiv`). Every `O`-algebra homomorphism `S → B`
into a weakly complete finitely generated `B` extends uniquely to `S†`: evaluate the generators
of `S` by integral analytic substitution, which kills `I` and hence `I · O⟨X⟩†`; uniqueness is
`π`-adic separatedness of `B` together with the density of `S` in `S†` modulo every `πⁿ`
(`TauCeti.Dagger.weakCompletion.algHom_ext`). Thus restriction along `S → S†` is a bijection
`Hom_O(S†, B) ≃ Hom_O(S, B)` for every finitely generated `S` and every weakly complete finitely
generated `B`, and the functorial map `S† → T†` is the extension of `S → T → T†`.

## Main definitions

* `TauCeti.Dagger.weakCompletion.lift`: the extension `S† → B` of `φ : S → B`, and
  `TauCeti.Dagger.weakCompletion.liftEquiv`: the bijection
  `Hom_O(S, B) ≃ Hom_O(S†, B)`.

## Main results

* `TauCeti.Dagger.weakCompletion.isWeaklyCompleteFG`: `S†` is weakly complete finitely generated.
* `TauCeti.Dagger.weakCompletion.existsUnique_lift`: the universal property of `S → S†`.
* `TauCeti.Dagger.weakCompletion.map_eq_lift`: functoriality of `S ↦ S†` is the extension of
  `S → T → T†`.

## References

* P. Monsky and G. Washnitzer, *Formal cohomology. I*, Ann. of Math. 88 (1968), §2.
* M. van der Put, *The cohomology of Monsky and Washnitzer*, Mém. Soc. Math. France 23 (1986),
  §2, (2.1)–(2.2).
-/

public section

namespace TauCeti.Dagger

open MvPolynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

local notation "O" => Subring.unitClosedBall K

namespace weakCompletion

variable {S T B : Type*} [CommRing S] [Algebra (Subring.unitClosedBall K) S]
  [Algebra.FiniteType (Subring.unitClosedBall K) S] [CommRing T]
  [Algebra (Subring.unitClosedBall K) T] [Algebra.FiniteType (Subring.unitClosedBall K) T]
  [CommRing B] [Algebra (Subring.unitClosedBall K) B]

variable [CompleteSpace K] {π : Subring.unitClosedBall K}

/-- **The weak completion is weakly complete.** For nonzero `π ∈ K°` with `‖π‖ < 1`, the weak
completion `S†` of a finitely generated `K°`-algebra is weakly complete finitely generated: it is
a quotient of `K°⟨X₁, …, X_n⟩†`. No noetherian hypothesis on `K°` is needed. -/
theorem isWeaklyCompleteFG (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    IsWeaklyCompleteFG K (weakCompletion π S) := by
  obtain ⟨n, x, hx⟩ := Algebra.FiniteType.exists_fin_adjoin_range_eq_top O S
  exact isWeaklyCompleteFG_iff.2 ⟨n, _, ⟨(Ideal.quotientKerAlgEquivOfSurjective
    (evalIntWashnitzerAlgebra_surjective hπ hπ1 _ hx)).symm⟩⟩

variable [IsNoetherianRing (Subring.unitClosedBall K)]

/-- Existence of the extension: present `S†` as `K°⟨X⟩† ⧸ (I · K°⟨X⟩†)` and evaluate the
generators of `S` in `B` by integral analytic substitution, which kills `I`. -/
private theorem exists_algHom_comp_of_eq (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (hB : IsWeaklyCompleteFG K B) (φ : S →ₐ[O] B) :
    ∃ ψ : weakCompletion π S →ₐ[O] B, ψ.comp (of π S) = φ := by
  obtain ⟨n, x, hx⟩ := Algebra.FiniteType.exists_fin_adjoin_range_eq_top O S
  obtain ⟨Φ, hΦ⟩ := hB.exists_algHom_comp_ofMvPolynomial_eq (fun i ↦ φ (x i))
  have hΦp (p : MvPolynomial (Fin n) O) :
      Φ (intWashnitzerAlgebra.ofMvPolynomial (Fin n) K p) = φ (aeval x p) := by
    rw [← AlgHom.comp_apply, hΦ, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  -- `Φ` kills the polynomial relations among the `xᵢ`, hence the ideal they generate.
  have hI : ∀ g ∈ (RingHom.ker (aeval (R := O) x : _ →+* S)).map
      (intWashnitzerAlgebra.ofMvPolynomial (Fin n) K :
        MvPolynomial (Fin n) O →+* intWashnitzerAlgebra (Fin n) K),
      Φ g = 0 := by
    refine fun g hg ↦ RingHom.mem_ker.1 (Ideal.map_le_iff_le_comap.2 (fun p hp ↦ ?_) hg)
    have hp' : aeval x p = 0 := RingHom.mem_ker.1 hp
    simp [hΦp, hp']
  have hlift (g : intWashnitzerAlgebra (Fin n) K) :
      Ideal.Quotient.liftₐ _ Φ hI (Ideal.Quotient.mk _ g) = Φ g :=
    DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp _ Φ hI) g
  refine ⟨(Ideal.Quotient.liftₐ _ Φ hI).comp (presentationAlgEquiv hπ hπ1 x hx).symm.toAlgHom,
    AlgHom.ext fun s ↦ ?_⟩
  obtain ⟨p, rfl⟩ : ∃ p : MvPolynomial (Fin n) O, aeval x p = s := by
    rw [← AlgHom.mem_range, ← Algebra.adjoin_range_eq_range_aeval, hx]
    exact Algebra.mem_top
  simp [hlift, hΦp]

/-- The extension `S† → B` of an `O`-algebra homomorphism `φ : S → B` into a weakly complete
finitely generated algebra `B` (`TauCeti.Dagger.weakCompletion.existsUnique_lift`). -/
noncomputable def lift (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) (hB : IsWeaklyCompleteFG K B)
    (φ : S →ₐ[O] B) : weakCompletion π S →ₐ[O] B :=
  (exists_algHom_comp_of_eq hπ hπ1 hB φ).choose

/-- The extension of `φ` restricts to `φ` along `S → S†`. -/
@[simp]
theorem lift_comp_of (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) (hB : IsWeaklyCompleteFG K B)
    (φ : S →ₐ[O] B) : (lift hπ hπ1 hB φ).comp (of π S) = φ :=
  (exists_algHom_comp_of_eq hπ hπ1 hB φ).choose_spec

/-- The extension of `φ` agrees with `φ` on the image of `S`. -/
@[simp]
theorem lift_of (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) (hB : IsWeaklyCompleteFG K B)
    (φ : S →ₐ[O] B) (s : S) : lift hπ hπ1 hB φ (of π S s) = φ s :=
  DFunLike.congr_fun (lift_comp_of hπ hπ1 hB φ) s

/-- Every homomorphism `S† → B` into a weakly complete finitely generated algebra is the extension
of its restriction to `S`. -/
theorem lift_unique (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) (hB : IsWeaklyCompleteFG K B)
    {φ : S →ₐ[O] B} {ψ : weakCompletion π S →ₐ[O] B} (h : ψ.comp (of π S) = φ) :
    ψ = lift hπ hπ1 hB φ := by
  have := hB.isHausdorff hπ1
  refine TauCeti.Dagger.weakCompletion.algHom_ext π fun s ↦ ?_
  rw [lift_of, ← h, AlgHom.comp_apply]

/-- **Universal property of the weak completion.** Over a noetherian `K°`, for nonzero `π ∈ K°`
with `‖π‖ < 1`, every `K°`-algebra homomorphism `φ : S → B` from a finitely generated algebra
into a weakly complete finitely generated algebra extends uniquely along `S → S†` (Monsky and
Washnitzer, §2). -/
theorem existsUnique_lift (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) (hB : IsWeaklyCompleteFG K B)
    (φ : S →ₐ[O] B) : ∃! ψ : weakCompletion π S →ₐ[O] B, ψ.comp (of π S) = φ :=
  ⟨lift hπ hπ1 hB φ, lift_comp_of hπ hπ1 hB φ, fun _ h ↦ lift_unique hπ hπ1 hB h⟩

/-- **Extension along `S → S†` is a bijection.** Restriction along `S → S†` is a bijection
`Hom_O(S†, B) ≃ Hom_O(S, B)` for every weakly complete finitely generated algebra `B`; this is
its inverse. -/
noncomputable def liftEquiv (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) (hB : IsWeaklyCompleteFG K B) :
    (S →ₐ[O] B) ≃ (weakCompletion π S →ₐ[O] B) where
  toFun := lift hπ hπ1 hB
  invFun ψ := ψ.comp (of π S)
  left_inv φ := lift_comp_of hπ hπ1 hB φ
  right_inv _ := (lift_unique hπ hπ1 hB rfl).symm

@[simp]
theorem liftEquiv_apply (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) (hB : IsWeaklyCompleteFG K B)
    (φ : S →ₐ[O] B) : liftEquiv hπ hπ1 hB φ = lift hπ hπ1 hB φ :=
  (rfl)

@[simp]
theorem liftEquiv_symm_apply (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) (hB : IsWeaklyCompleteFG K B)
    (ψ : weakCompletion π S →ₐ[O] B) : (liftEquiv hπ hπ1 hB).symm ψ = ψ.comp (of π S) :=
  (rfl)

/-- The functorial map `S† → T†` is the extension of `S → T → T†`. -/
theorem map_eq_lift (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) (f : S →ₐ[O] T) :
    map π f = lift hπ hπ1 (isWeaklyCompleteFG hπ hπ1) ((of π T).comp f) :=
  lift_unique hπ hπ1 _ (AlgHom.ext fun s ↦ map_of π f s)

end weakCompletion

end TauCeti.Dagger
