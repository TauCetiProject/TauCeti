/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.IntegralWashnitzer.AnalyticSubst
public import TauCeti.RingTheory.Dagger.WeakCompletion.Presentation
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.RingTheory.Dagger.WeakCompletion.Quotient

/-!
# The universal property of the Monsky–Washnitzer weak completion

Let `K` be a complete ultrametric field whose valuation unit ball `O = K°` is noetherian (for
instance a complete discretely valued field), and let `π ∈ O` be nonzero with `‖π‖ < 1`. Following
van der Put, an `O`-algebra `B` is *weakly complete finitely generated* if it is isomorphic to a
quotient `O⟨Y₁, …, Y_m⟩† ⧸ J` of an integral Monsky–Washnitzer algebra
(`TauCeti.Dagger.IsWeaklyCompleteFG`).

Such a `B` is noetherian, `π` lies in its Jacobson radical, and so `B` is `π`-adically separated
by Krull's intersection theorem. Integral analytic substitution
(`TauCeti.Dagger.intWashnitzerAlgebra.analyticSubst`) shows that for every finite family
`b₁, …, b_k ∈ B` the evaluation `O[X₁, …, X_k] → B`, `Xᵢ ↦ bᵢ`, extends uniquely to
`O⟨X₁, …, X_k⟩† → B`.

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

* `TauCeti.Dagger.IsWeaklyCompleteFG K B`: `B ≃ₐ[K°] K°⟨Y₁, …, Y_m⟩† ⧸ J` for some `m` and `J`.
* `TauCeti.Dagger.weakCompletion.lift`: the extension `S† → B` of `φ : S → B`, and
  `TauCeti.Dagger.weakCompletion.liftEquiv`: the bijection
  `Hom_O(S, B) ≃ Hom_O(S†, B)`.

## Main results

* `TauCeti.Dagger.isWeaklyCompleteFG_intWashnitzerAlgebra_quotient`: the model algebras
  `K°⟨Y⟩† ⧸ J` are weakly complete finitely generated, and so is `K°` itself
  (`TauCeti.Dagger.isWeaklyCompleteFG_unitClosedBall`, zero variables).
* `TauCeti.Dagger.IsWeaklyCompleteFG.of_surjective`, `TauCeti.Dagger.IsWeaklyCompleteFG.quotient`:
  quotients of weakly complete finitely generated algebras are weakly complete finitely generated.
* `TauCeti.Dagger.IsWeaklyCompleteFG.isHausdorff`: weakly complete finitely generated algebras
  are `π`-adically separated.
* `TauCeti.Dagger.IsWeaklyCompleteFG.existsUnique_algHom_comp_ofMvPolynomial_eq`: polynomial
  evaluation into such an algebra extends uniquely to `O⟨X⟩†`.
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

variable (K) in
/-- An algebra `B` over the valuation unit ball `K°` is **weakly complete finitely generated** if
it is isomorphic to a quotient `K°⟨Y₁, …, Y_m⟩† ⧸ J` of an integral Monsky–Washnitzer algebra in
finitely many variables (van der Put, §2, (2.1)). -/
def IsWeaklyCompleteFG (B : Type*) [CommRing B] [Algebra (Subring.unitClosedBall K) B] : Prop :=
  ∃ (m : ℕ) (J : Ideal (intWashnitzerAlgebra (Fin m) K)),
    Nonempty (B ≃ₐ[Subring.unitClosedBall K] intWashnitzerAlgebra (Fin m) K ⧸ J)

/-- The model quotients `K°⟨Y₁, …, Y_m⟩† ⧸ J` are weakly complete finitely generated. -/
theorem isWeaklyCompleteFG_intWashnitzerAlgebra_quotient {m : ℕ}
    (J : Ideal (intWashnitzerAlgebra (Fin m) K)) :
    IsWeaklyCompleteFG K (intWashnitzerAlgebra (Fin m) K ⧸ J) :=
  ⟨m, J, ⟨AlgEquiv.refl⟩⟩

variable (K) in
/-- The integral Monsky–Washnitzer algebra `K°⟨Y₁, …, Y_m⟩†` is weakly complete finitely
generated. -/
theorem isWeaklyCompleteFG_intWashnitzerAlgebra (m : ℕ) :
    IsWeaklyCompleteFG K (intWashnitzerAlgebra (Fin m) K) :=
  ⟨m, ⊥, ⟨(AlgEquiv.quotientBot O _).symm⟩⟩

variable (K) in
/-- The unit ball `K°` itself is weakly complete finitely generated: it is `K°⟨⟩†`, the integral
Monsky–Washnitzer algebra in zero variables. -/
theorem isWeaklyCompleteFG_unitClosedBall : IsWeaklyCompleteFG K O :=
  ⟨0, ⊥, ⟨(intWashnitzerAlgebra.isEmptyAlgEquiv (Fin 0) K).symm.trans
    (AlgEquiv.quotientBot O _).symm⟩⟩

namespace IsWeaklyCompleteFG

variable {B C : Type*} [CommRing B] [Algebra (Subring.unitClosedBall K) B] [CommRing C]
  [Algebra (Subring.unitClosedBall K) C]

/-- Being weakly complete finitely generated is invariant under `K°`-algebra isomorphisms. -/
theorem of_algEquiv (hB : IsWeaklyCompleteFG K B) (e : B ≃ₐ[O] C) : IsWeaklyCompleteFG K C := by
  obtain ⟨m, J, ⟨e'⟩⟩ := hB
  exact ⟨m, J, ⟨e.symm.trans e'⟩⟩

/-- A `K°`-algebra quotient of a weakly complete finitely generated algebra is weakly complete
finitely generated. -/
theorem of_surjective (hB : IsWeaklyCompleteFG K B) (f : B →ₐ[O] C)
    (hf : Function.Surjective f) : IsWeaklyCompleteFG K C := by
  obtain ⟨m, J, ⟨e⟩⟩ := hB
  have hg : Function.Surjective (f.comp (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ O J))) :=
    hf.comp (e.symm.surjective.comp (Ideal.Quotient.mkₐ_surjective O J))
  exact ⟨m, _, ⟨(Ideal.quotientKerAlgEquivOfSurjective hg).symm⟩⟩

/-- The quotient `B ⧸ I` of a weakly complete finitely generated algebra is weakly complete
finitely generated. -/
theorem quotient (hB : IsWeaklyCompleteFG K B) (I : Ideal B) : IsWeaklyCompleteFG K (B ⧸ I) :=
  hB.of_surjective (Ideal.Quotient.mkₐ O I) (Ideal.Quotient.mkₐ_surjective O I)

/-- In a weakly complete finitely generated algebra, every `π ∈ K°` with `‖π‖ < 1` lies in the
Jacobson radical. -/
theorem algebraMap_mem_jacobson (hB : IsWeaklyCompleteFG K B) {π : O} (hπ1 : ‖(π : K)‖ < 1) :
    algebraMap O B π ∈ Ring.jacobson B := by
  obtain ⟨m, J, ⟨e⟩⟩ := hB
  have hπ : algebraMap O (intWashnitzerAlgebra (Fin m) K) π ∈
      Ring.jacobson (intWashnitzerAlgebra (Fin m) K) :=
    mem_jacobson_intWashnitzerAlgebra_iff.2 fun t ↦ by
      rw [intWashnitzerAlgebra.coe_algebraMap, MvPowerSeries.coeff_C]
      split_ifs
      · exact hπ1
      · simp
  refine Ring.mem_jacobson_iff.2 fun y ↦ ?_
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (e y)
  convert (Ring.mem_jacobson_iff.1 hπ f).map (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ O J))
  apply e.injective
  simp [hf]

variable [CompleteSpace K]

/-- A weakly complete finitely generated algebra over a noetherian `K°` is noetherian. -/
theorem isNoetherianRing [IsNoetherianRing O] (hB : IsWeaklyCompleteFG K B) :
    IsNoetherianRing B := by
  obtain ⟨m, J, ⟨e⟩⟩ := hB
  exact isNoetherianRing_of_ringEquiv _ e.symm.toRingEquiv

/-- **Weakly complete finitely generated algebras are separated.** Over a noetherian `K°`, a
weakly complete finitely generated algebra is `π`-adically separated for every `π ∈ K°` with
`‖π‖ < 1`, by Krull's intersection theorem. -/
theorem isHausdorff [IsNoetherianRing O] (hB : IsWeaklyCompleteFG K B) {π : O}
    (hπ1 : ‖(π : K)‖ < 1) : IsHausdorff (Ideal.span {algebraMap O B π}) B :=
  have := hB.isNoetherianRing
  .of_le_jacobson _ _
    ((Ring.jacobson B).span_singleton_le_iff_mem.2 (hB.algebraMap_mem_jacobson hπ1))

/-- Polynomial evaluation `K°[X₁, …, X_k] → B` at any family in a weakly complete finitely
generated algebra `B` extends to the integral Monsky–Washnitzer algebra `K°⟨X₁, …, X_k⟩†`. -/
theorem exists_algHom_comp_ofMvPolynomial_eq (hB : IsWeaklyCompleteFG K B) {k : ℕ}
    (b : Fin k → B) : ∃ φ : intWashnitzerAlgebra (Fin k) K →ₐ[O] B,
      φ.comp (intWashnitzerAlgebra.ofMvPolynomial (Fin k) K) = aeval b := by
  obtain ⟨m, J, ⟨e⟩⟩ := hB
  choose g hg using fun i ↦ Ideal.Quotient.mk_surjective (e (b i))
  refine ⟨e.symm.toAlgHom.comp
    ((Ideal.Quotient.mkₐ O J).comp (intWashnitzerAlgebra.analyticSubst g)), ?_⟩
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp [hg]

/-- **Weak completeness.** Over a noetherian `K°` with a nonzero `π ∈ K°` of norm `< 1`, the
polynomial evaluation `K°[X₁, …, X_k] → B` at any family in a weakly complete finitely
generated algebra `B` extends uniquely to `K°⟨X₁, …, X_k⟩†`. -/
theorem existsUnique_algHom_comp_ofMvPolynomial_eq [IsNoetherianRing O]
    (hB : IsWeaklyCompleteFG K B) {π : O} (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) {k : ℕ}
    (b : Fin k → B) : ∃! φ : intWashnitzerAlgebra (Fin k) K →ₐ[O] B,
      φ.comp (intWashnitzerAlgebra.ofMvPolynomial (Fin k) K) = aeval b := by
  obtain ⟨φ, hφ⟩ := hB.exists_algHom_comp_ofMvPolynomial_eq b
  have := hB.isHausdorff hπ1
  refine ⟨φ, hφ, fun ψ hψ ↦ intWashnitzerAlgebra.algHom_ext hπ fun i ↦ ?_⟩
  rw [← AlgHom.comp_apply, hψ, ← AlgHom.comp_apply, hφ]

end IsWeaklyCompleteFG

namespace weakCompletion

variable {S T B : Type*} [CommRing S] [Algebra (Subring.unitClosedBall K) S]
  [Algebra.FiniteType (Subring.unitClosedBall K) S] [CommRing T]
  [Algebra (Subring.unitClosedBall K) T] [Algebra.FiniteType (Subring.unitClosedBall K) T]
  [CommRing B] [Algebra (Subring.unitClosedBall K) B]

variable (K S) in
/-- A finitely generated `K°`-algebra has a generating family indexed by some `Fin n`. -/
private theorem exists_fin_adjoin_range_eq_top :
    ∃ (n : ℕ) (x : Fin n → S), Algebra.adjoin O (Set.range x) = ⊤ := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType O S›
  refine ⟨n, f ∘ X, ?_⟩
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.range_eq_top, ← aeval_unique f]
  exact hf

variable [CompleteSpace K] {π : Subring.unitClosedBall K}

/-- **The weak completion is weakly complete.** For nonzero `π ∈ K°` with `‖π‖ < 1`, the weak
completion `S†` of a finitely generated `K°`-algebra is weakly complete finitely generated: it is
a quotient of `K°⟨X₁, …, X_n⟩†`. No noetherian hypothesis on `K°` is needed. -/
theorem isWeaklyCompleteFG (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1) :
    IsWeaklyCompleteFG K (weakCompletion π S) := by
  obtain ⟨n, x, hx⟩ := exists_fin_adjoin_range_eq_top K S
  exact ⟨n, _, ⟨(Ideal.quotientKerAlgEquivOfSurjective
    (evalIntWashnitzerAlgebra_surjective hπ hπ1 _ hx)).symm⟩⟩

variable [IsNoetherianRing (Subring.unitClosedBall K)]

/-- Existence of the extension: present `S†` as `K°⟨X⟩† ⧸ (I · K°⟨X⟩†)` and evaluate the
generators of `S` in `B` by integral analytic substitution, which kills `I`. -/
private theorem exists_algHom_comp_of_eq (hπ : π ≠ 0) (hπ1 : ‖(π : K)‖ < 1)
    (hB : IsWeaklyCompleteFG K B) (φ : S →ₐ[O] B) :
    ∃ ψ : weakCompletion π S →ₐ[O] B, ψ.comp (of π S) = φ := by
  obtain ⟨n, x, hx⟩ := exists_fin_adjoin_range_eq_top K S
  obtain ⟨Φ, hΦ⟩ := hB.exists_algHom_comp_ofMvPolynomial_eq (fun i ↦ φ (x i))
  have hΦp (p : MvPolynomial (Fin n) O) :
      Φ (intWashnitzerAlgebra.ofMvPolynomial (Fin n) K p) = φ (aeval x p) := by
    rw [← AlgHom.comp_apply, hΦ, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  -- `Φ` kills the polynomial relations among the `xᵢ`, hence the ideal they generate.
  have hI : ∀ g ∈ (RingHom.ker (aeval x)).map (intWashnitzerAlgebra.ofMvPolynomial (Fin n) K),
      Φ g = 0 := by
    refine fun g hg ↦ RingHom.mem_ker.1 (Ideal.map_le_iff_le_comap.2 (fun p hp ↦ ?_) hg)
    simp [hΦp, RingHom.mem_ker.1 hp]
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
