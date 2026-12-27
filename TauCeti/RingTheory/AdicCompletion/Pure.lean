/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.AlgHom
public import TauCeti.RingTheory.RingHom.Pure
import Mathlib.RingTheory.Filtration
import TauCeti.LinearAlgebra.TensorProduct.Basic
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.AdicCompletion.Torsion

/-!
# Purity and adic completion

Let `I` be a finitely generated ideal of a commutative ring `R` with `R ⧸ I` Noetherian, and let
`R̂` be the `I`-adic completion of `R`. This file shows that purity of a ring map passes from `R`
to `R̂`: if `S` is an `R̂`-algebra and `R → S` is pure, then so is `R̂ → S`. For a pure local
homomorphism `B → B'` of Noetherian local rings it follows that the induced map `B̂ → B̂'` of
maximal-ideal-adic completions is pure, which is how purity questions about local rings are
reduced to complete ones.

The proof tests purity of `R̂ → S` on a finite `R̂`-module `P`. A module `Q` over `R̂` killed by
`I ^ n` has `Q ⊗[R̂] S = Q ⊗[R] S`, because every element of `R̂` is congruent modulo `I ^ n R̂` to
an element of `R`. Applying this to `Q = P ⧸ I ^ n P`, an element of `P` that dies in `P ⊗[R̂] S`
dies in every `(P ⧸ I ^ n P) ⊗[R] S`, so by purity of `R → S` it lies in every `I ^ n P`, and it
vanishes by Krull's intersection theorem over the Noetherian ring `R̂`.

## Main results

* `AdicCompletion.compatibleSMul_of_pow_le_annihilator`: scalars of `R̂` move across `⊗[R]` when
  one factor is killed by a power of `I`.
* `AdicCompletion.isPure_algebraMap_of_isPure`: if `R → S` is pure for an `R̂`-algebra `S`, then
  `R̂ → S` is pure.
* `AdicCompletion.isPure_algebraMap_iff`: for `R` Noetherian and `I` in the Jacobson radical,
  `R̂ → S` is pure if and only if `R → S` is.
* `AdicCompletion.isPure_mapₐ`: a pure map `B → B'` with `I ≤ f⁻¹ I'` induces a pure map of
  completions `AdicCompletion I B → AdicCompletion I' B'` when `B'` is Noetherian and `I'` lies in
  its Jacobson radical. For maximal ideals of Noetherian local rings: purity survives completion.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), Annexe A.2,
  Lemme A.2.2.
-/

public section

open TensorProduct

namespace AdicCompletion

variable {R : Type*} [CommRing R] {I : Ideal R}

/-- Let `I` be a finitely generated ideal of `R` and `R̂` the `I`-adic completion. If an
`R̂`-module `Q` is killed by `I ^ n`, then scalars of `R̂` move across `M ⊗[R] Q` for every
`R̂`-module `M`, so that `M ⊗[R̂] Q = M ⊗[R] Q`: every element of `R̂` is congruent modulo
`I ^ n R̂` to an element of `R`. -/
theorem compatibleSMul_of_pow_le_annihilator (hI : I.FG) {n : ℕ} (M Q : Type*) [AddCommGroup M]
    [Module R M] [Module (AdicCompletion I R) M] [IsScalarTower R (AdicCompletion I R) M]
    [AddCommGroup Q] [Module R Q] [Module (AdicCompletion I R) Q]
    [IsScalarTower R (AdicCompletion I R) Q] (hQ : I ^ n ≤ Module.annihilator R Q) :
    CompatibleSMul R (AdicCompletion I R) M Q where
  smul_tmul a m q := by
    obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem_map_pow hI n a
    -- The difference `e = a - r` lies in `I ^ n • R̂`, so it kills `Q` and `(e • m) ⊗ q = 0`.
    have he : a - algebraMap R _ r ∈ (I ^ n • ⊤ : Submodule R (AdicCompletion I R)) := by
      rwa [Ideal.smul_top_eq_map]
    have key : ∀ m : M, ((a - algebraMap R _ r) • m) ⊗ₜ[R] q = 0 := by
      refine Submodule.smul_induction_on he (fun i hi b _ m ↦ ?_) fun x y hx hy m ↦ ?_
      · rw [smul_assoc, smul_tmul, Module.mem_annihilator.mp (hQ hi) q, tmul_zero]
      · rw [add_smul, add_tmul, hx, hy, add_zero]
    -- On `q`, killed by `I ^ n`, the scalar `a` acts as `r`.
    have hq : a • q = r • q := a.smul_eq_of_sub_mem_map_pow r
      ((Submodule.mem_torsionBySet_iff _ _).mpr fun ⟨_, hi⟩ ↦ Module.mem_annihilator.mp (hQ hi) q)
      hr
    rw [hq, ← smul_tmul, ← sub_add_cancel a (algebraMap R _ r)]
    simp only [add_smul, add_tmul, key, zero_add, algebraMap_smul]

variable {S : Type*} [CommRing S] [Algebra (AdicCompletion I R) S] [Algebra R S]
  [IsScalarTower R (AdicCompletion I R) S]

/-- **Purity extends to the adic completion.** Let `I` be a finitely generated ideal of `R` with
`R ⧸ I` Noetherian, for instance any ideal of a Noetherian ring, and let `S` be an algebra over
the `I`-adic completion `R̂`. If `R → S` is pure, then so is `R̂ → S`. -/
theorem isPure_algebraMap_of_isPure (hI : I.FG) [IsNoetherianRing (R ⧸ I)]
    (h : (algebraMap R S).IsPure) : (algebraMap (AdicCompletion I R) S).IsPure := by
  have := Ideal.isNoetherianRing_adicCompletion_of_fg I hI
  have := isAdicComplete_self I hI
  rw [RingHom.isPure_algebraMap_iff, LinearMap.isPure_iff_forall_finitePresentation]
  intro P _ _ _
  rw [LinearMap.lTensor_inj_iff_rTensor_inj, ← TensorProduct.injective_mk_one_iff,
    injective_iff_map_eq_zero]
  intro x hx
  -- `R` acts on `P` through `R → R̂`.
  let : Module R P := Module.compHom P (algebraMap R (AdicCompletion I R))
  have : IsScalarTower R (AdicCompletion I R) P := .of_algebraMap_smul fun _ _ ↦ rfl
  -- `x` lies in `(I R̂) ^ n • P` for every `n`, by purity of `R → S` modulo `(I R̂) ^ n`.
  have hmem : ∀ n : ℕ, x ∈ (I.map (algebraMap R (AdicCompletion I R))) ^ n •
      (⊤ : Submodule (AdicCompletion I R) P) := by
    intro n
    set N := (I.map (algebraMap R (AdicCompletion I R))) ^ n •
      (⊤ : Submodule (AdicCompletion I R) P)
    have hQ : I ^ n ≤ Module.annihilator R (P ⧸ N) := fun i hi ↦
      Module.mem_annihilator.mpr fun q ↦ (Submodule.mem_torsionBySet_iff _ _).mp
        ((Submodule.mem_torsionBySet_map_iff (S := AdicCompletion I R) (I ^ n)).mp <| by
          rw [Ideal.map_pow, (Module.isTorsionBySet_iff_torsionBySet_eq_top _).mp
            (Module.isTorsionBySet_quotient_ideal_smul P _)]
          exact Submodule.mem_top) ⟨i, hi⟩
    have := compatibleSMul_of_pow_le_annihilator hI S (P ⧸ N) hQ
    rw [← Submodule.ker_mkQ N, LinearMap.mem_ker]
    apply h.injective_tensorProduct_mk (P ⧸ N)
    -- Push `hx` along `S ⊗[R̂] P → S ⊗[R̂] (P ⧸ N) → S ⊗[R] (P ⧸ N)`.
    simpa using congr(mapOfCompatibleSMulAddMonoidHom R (AdicCompletion I R) S (P ⧸ N)
      (LinearMap.lTensor S N.mkQ $hx))
  -- Krull's intersection theorem over the Noetherian ring `R̂`, complete for `I R̂`.
  rw [← Submodule.mem_bot (AdicCompletion I R), ← Ideal.iInf_pow_smul_eq_bot_of_le_jacobson _
    (IsAdicComplete.le_jacobson (I.map (algebraMap R (AdicCompletion I R)))), Submodule.mem_iInf]
  exact hmem

/-- Let `R` be Noetherian, `I` an ideal in its Jacobson radical and `R̂` the `I`-adic completion.
An `R̂`-algebra `S` is pure over `R̂` if and only if it is pure over `R`: the completion `R → R̂` is
faithfully flat. -/
theorem isPure_algebraMap_iff [IsNoetherianRing R] (hI : I ≤ Ring.jacobson R) :
    (algebraMap (AdicCompletion I R) S).IsPure ↔ (algebraMap R S).IsPure := by
  refine ⟨fun h ↦ ?_, isPure_algebraMap_of_isPure (IsNoetherian.noetherian I)⟩
  have : Module.FaithfullyFlat R (AdicCompletion I R) := faithfullyFlat_of_le_jacobson hI
  rw [IsScalarTower.algebraMap_eq R (AdicCompletion I R) S]
  exact (RingHom.faithfullyFlat_algebraMap_iff.mpr this).isPure.comp h

/-- **Purity survives completion.** Let `f : B →ₐ[R] B'` be a pure homomorphism with
`I ≤ f⁻¹ I'`, where `I` is finitely generated with `B ⧸ I` Noetherian, `B'` is Noetherian and
`I'` lies in the Jacobson radical of `B'`. Then the induced map of completions
`AdicCompletion I B → AdicCompletion I' B'` is pure. In particular, a pure local homomorphism of
Noetherian local rings induces a pure map of their maximal-ideal-adic completions. -/
theorem isPure_mapₐ {R B B' : Type*} [CommRing R] [CommRing B] [CommRing B'] [Algebra R B]
    [Algebra R B'] {I : Ideal B} {I' : Ideal B'} (hI : I.FG) [IsNoetherianRing (B ⧸ I)]
    [IsNoetherianRing B'] (hI' : I' ≤ Ring.jacobson B') (f : B →ₐ[R] B') (hf : I ≤ I'.comap f)
    (hpure : (f : B →+* B').IsPure) :
    (mapₐ f hf : AdicCompletion I B →+* AdicCompletion I' B').IsPure := by
  let := (mapₐ f hf : AdicCompletion I B →+* AdicCompletion I' B').toAlgebra
  let : Algebra B (AdicCompletion I' B') :=
    ((algebraMap B' (AdicCompletion I' B')).comp (f : B →+* B')).toAlgebra
  have : IsScalarTower B (AdicCompletion I B) (AdicCompletion I' B') :=
    .of_algebraMap_eq fun x ↦ (mapₐ_of f hf x).symm
  have : Module.FaithfullyFlat B' (AdicCompletion I' B') := faithfullyFlat_of_le_jacobson hI'
  exact isPure_algebraMap_of_isPure hI
    (hpure.comp (RingHom.faithfullyFlat_algebraMap_iff.mpr this).isPure)

end AdicCompletion
