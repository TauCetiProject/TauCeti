/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.IntegralWashnitzer.AnalyticSubst
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import TauCeti.RingTheory.Dagger.IntegralWashnitzer.Noetherian

/-!
# Weakly complete finitely generated algebras

Let `K` be an ultrametric field with valuation unit ball `O = K°`. Following van der Put, an
`O`-algebra `B` is *weakly complete finitely generated* if it is isomorphic to a quotient
`O⟨Y₁, …, Y_m⟩† ⧸ J` of an integral Monsky–Washnitzer algebra
(`TauCeti.Dagger.IsWeaklyCompleteFG`).

Every `π ∈ O` with `‖π‖ < 1` lies in the Jacobson radical of such a `B`. When `K` is complete
and `O` is noetherian, `B` is noetherian, and so `B` is `π`-adically separated by Krull's
intersection theorem. For complete `K`, integral analytic substitution
(`TauCeti.Dagger.intWashnitzerAlgebra.analyticSubst`) shows that for every finite family
`b₁, …, b_k ∈ B` the evaluation `O[X₁, …, X_k] → B`, `Xᵢ ↦ bᵢ`, extends to
`O⟨X₁, …, X_k⟩† → B`. If moreover `O` is noetherian and `π ≠ 0`, the extension is unique, by
`π`-adic separatedness and `TauCeti.Dagger.intWashnitzerAlgebra.algHom_ext`.

## Main definitions

* `TauCeti.Dagger.IsWeaklyCompleteFG K B`: `B ≃ₐ[K°] K°⟨Y₁, …, Y_m⟩† ⧸ J` for some `m` and `J`.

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

## References

* M. van der Put, *The cohomology of Monsky and Washnitzer*, Mém. Soc. Math. France 23 (1986),
  §2, (2.1).
-/

public section

namespace TauCeti.Dagger

open MvPolynomial

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

local notation "O" => Subring.unitClosedBall K

variable (K) in
/-- An algebra `B` over the valuation unit ball `K°` is **weakly complete finitely generated** if
it is isomorphic to a quotient `K°⟨Y₁, …, Y_m⟩† ⧸ J` of an integral Monsky–Washnitzer algebra in
finitely many variables (van der Put, §2, (2.1)). Use `TauCeti.Dagger.isWeaklyCompleteFG_iff` to
unfold it. -/
def IsWeaklyCompleteFG (B : Type*) [CommRing B]
    [Algebra (Subring.unitClosedBall K) B] : Prop :=
  ∃ (m : ℕ) (J : Ideal (intWashnitzerAlgebra (Fin m) K)),
    Nonempty (B ≃ₐ[Subring.unitClosedBall K] intWashnitzerAlgebra (Fin m) K ⧸ J)

/-- `B` is weakly complete finitely generated if and only if `B ≃ₐ[K°] K°⟨Y₁, …, Y_m⟩† ⧸ J` for
some `m` and some ideal `J`. -/
theorem isWeaklyCompleteFG_iff {B : Type*} [CommRing B] [Algebra (Subring.unitClosedBall K) B] :
    IsWeaklyCompleteFG K B ↔ ∃ (m : ℕ) (J : Ideal (intWashnitzerAlgebra (Fin m) K)),
      Nonempty (B ≃ₐ[Subring.unitClosedBall K] intWashnitzerAlgebra (Fin m) K ⧸ J) :=
  Iff.rfl

/-- The model quotients `K°⟨Y₁, …, Y_m⟩† ⧸ J` are weakly complete finitely generated. -/
theorem isWeaklyCompleteFG_intWashnitzerAlgebra_quotient {m : ℕ}
    (J : Ideal (intWashnitzerAlgebra (Fin m) K)) :
    IsWeaklyCompleteFG K (intWashnitzerAlgebra (Fin m) K ⧸ J) :=
  isWeaklyCompleteFG_iff.2 ⟨m, J, ⟨AlgEquiv.refl⟩⟩

variable (K) in
/-- The integral Monsky–Washnitzer algebra `K°⟨Y₁, …, Y_m⟩†` is weakly complete finitely
generated. -/
theorem isWeaklyCompleteFG_intWashnitzerAlgebra (m : ℕ) :
    IsWeaklyCompleteFG K (intWashnitzerAlgebra (Fin m) K) :=
  isWeaklyCompleteFG_iff.2 ⟨m, ⊥, ⟨(AlgEquiv.quotientBot O _).symm⟩⟩

variable (K) in
/-- The unit ball `K°` itself is weakly complete finitely generated: it is `K°⟨⟩†`, the integral
Monsky–Washnitzer algebra in zero variables. -/
theorem isWeaklyCompleteFG_unitClosedBall : IsWeaklyCompleteFG K O :=
  isWeaklyCompleteFG_iff.2 ⟨0, ⊥, ⟨(intWashnitzerAlgebra.isEmptyAlgEquiv (Fin 0) K).symm.trans
    (AlgEquiv.quotientBot O _).symm⟩⟩

namespace IsWeaklyCompleteFG

variable {B C : Type*} [CommRing B] [Algebra (Subring.unitClosedBall K) B] [CommRing C]
  [Algebra (Subring.unitClosedBall K) C]

/-- Being weakly complete finitely generated is invariant under `K°`-algebra isomorphisms. -/
theorem of_algEquiv (hB : IsWeaklyCompleteFG K B) (e : B ≃ₐ[O] C) : IsWeaklyCompleteFG K C := by
  obtain ⟨m, J, ⟨e'⟩⟩ := isWeaklyCompleteFG_iff.1 hB
  exact isWeaklyCompleteFG_iff.2 ⟨m, J, ⟨e.symm.trans e'⟩⟩

/-- A `K°`-algebra quotient of a weakly complete finitely generated algebra is weakly complete
finitely generated. -/
theorem of_surjective (hB : IsWeaklyCompleteFG K B) (f : B →ₐ[O] C)
    (hf : Function.Surjective f) : IsWeaklyCompleteFG K C := by
  obtain ⟨m, J, ⟨e⟩⟩ := isWeaklyCompleteFG_iff.1 hB
  have hg : Function.Surjective (f.comp (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ O J))) :=
    hf.comp (e.symm.surjective.comp (Ideal.Quotient.mkₐ_surjective O J))
  exact isWeaklyCompleteFG_iff.2 ⟨m, _, ⟨(Ideal.quotientKerAlgEquivOfSurjective hg).symm⟩⟩

/-- The quotient `B ⧸ I` of a weakly complete finitely generated algebra is weakly complete
finitely generated. -/
theorem quotient (hB : IsWeaklyCompleteFG K B) (I : Ideal B) : IsWeaklyCompleteFG K (B ⧸ I) :=
  hB.of_surjective (Ideal.Quotient.mkₐ O I) (Ideal.Quotient.mkₐ_surjective O I)

/-- In a weakly complete finitely generated algebra, every `π ∈ K°` with `‖π‖ < 1` lies in the
Jacobson radical. -/
theorem algebraMap_mem_jacobson (hB : IsWeaklyCompleteFG K B) {π : O} (hπ1 : ‖(π : K)‖ < 1) :
    algebraMap O B π ∈ Ring.jacobson B := by
  obtain ⟨m, J, ⟨e⟩⟩ := isWeaklyCompleteFG_iff.1 hB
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
  obtain ⟨m, J, ⟨e⟩⟩ := isWeaklyCompleteFG_iff.1 hB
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
  obtain ⟨m, J, ⟨e⟩⟩ := isWeaklyCompleteFG_iff.1 hB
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

end TauCeti.Dagger
