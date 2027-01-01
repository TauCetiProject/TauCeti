/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Dual
public import TauCeti.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Homology.ModuleCat.FiberVanishing
import TauCeti.LinearAlgebra.Dual.KernelBaseChange
import TauCeti.LinearAlgebra.TensorProduct.TensorKer
import TauCeti.RingTheory.Depth.Acyclicity
import TauCeti.RingTheory.Flat.Fiber.Injective
import TauCeti.RingTheory.Flat.Noetherian

/-!
# Flatness from acyclicity on the closed fibre

Let `A → R` be a flat local homomorphism of local rings with `R` Noetherian, with closed fibre
`F = R ⧸ 𝔪_A R`, and `P` a bounded complex of finite projective `R`-modules in degrees `≥ 0`.
Suppose that for every field `k` over `F` whose kernel is not the closed point of `F`, the complex
`k ⊗ P` has no homology in positive degrees, and that at the closed point it has no homology in
degrees larger than the depth of `F`. This file shows that there is then a finite `R`-module `Q`,
*flat over `A`*, with `H⁰(B ⊗ P) ≃ Hom_R(Q, B)` for every `R`-algebra `B`. The isomorphisms are
stated for each `B` separately, without naturality in `B`
(`CochainComplex.exists_finite_flat_linearEquiv_homology_zero`).

After replacing `P` by a homotopy equivalent complex, it has no term in degrees larger than the
depth of `F`. The module `Q` is the cokernel of the dual `(P¹)^* → (P⁰)^*`. The complex
`F ⊗ (P^•)^*` has terms of depth at least their degree, and its homology in positive degrees is
supported at the closed point, so by the acyclicity lemma of Peskine and Szpiro it is a resolution
of `F ⊗ Q` (`ChainComplex.exactAt_of_exact_lTensor_residueField`). Hence
`F ⊗ ((P¹)^* ⧸ im (P²)^*) → F ⊗ (P⁰)^*` is injective, and a form of the local criterion for flatness
(`LinearMap.flat_quotient_range_of_lTensor_quotient_map_injective`) shows that `Q` is flat over `A`.

When `P` computes the cohomology of the fibres of a line bundle `L` in a proper flat family over
`Spec R`, the hypothesis says that `L` has no higher cohomology on the fibres over the closed fibre
of `Spec R → Spec A` other than the closed point.

## Main results

* `ChainComplex.exactAt_of_exact_lTensor_residueField`: a complex of finite projective modules over
  a Noetherian local ring, no longer than the depth of the ring, which is exact on the fibres at the
  nonmaximal primes is a resolution.
* `CochainComplex.flat_quotient_range_dualMap`,
  `CochainComplex.exists_finite_flat_linearEquiv_homology_zero`: flatness over `A` of the cokernel
  `Q` of `(K¹)^* → (K⁰)^*`, and `H⁰(B ⊗ P) ≃ Hom_R(Q, B)`.

## References

* C. Peskine and L. Szpiro, *Dimension projective finie et cohomologie locale*,
  Publ. Math. IHÉS 42 (1973), Chapitre I, Lemme 1.8.
* Stacks Project, Lemma 10.102.8 (Tag 00N0).
* D. Mumford, *Abelian Varieties*, §13.
-/

public section

open CategoryTheory IsLocalRing LinearMap TensorProduct

universe u

namespace ChainComplex

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  (C : ChainComplex (ModuleCat.{u} R) ℕ) [∀ j, Module.Finite R (C.X j)]
  [∀ j, Module.Projective R (C.X j)]

/-- **Complexes exact off the closed point are resolutions.** Let `C` be a chain complex of finite
projective modules over a Noetherian local ring `R`, with no terms in degrees larger than the depth
of `R`. If `C` is exact in positive degrees on the fibre at every nonmaximal prime of `R`, then it
is exact in positive degrees. -/
theorem exactAt_of_exact_lTensor_residueField
    (hC : ∀ j : ℕ, depth (ModuleCat.of R R) < j → Subsingleton (C.X j))
    (h : ∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R → ∀ j : ℕ, Function.Exact
      ((C.d (j + 2) (j + 1)).hom.lTensor p.ResidueField)
      ((C.d (j + 1) j).hom.lTensor p.ResidueField)) {i : ℕ} (hi : 0 < i) :
    C.ExactAt i := by
  refine C.exactAt_of_le_depth (fun j _ ↦ ?_) (fun j hj ↦ ?_) hi
  · rcases lt_or_ge (depth (ModuleCat.of R R)) j with hj | hj
    · have := hC j hj
      rw [depth_eq_top_of_subsingleton]
      exact le_top
    · exact hj.trans (Ideal.depth_self_le_depth_of_projective _ _)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 hj
    have hle : range (C.d (j + 2) (j + 1)).hom ≤ ker (C.d (j + 1) j).hom :=
      LinearMap.range_le_ker_iff.2 (C.hom_d_comp_hom_d)
    let ψ := (range (C.d (j + 2) (j + 1)).hom).liftQ _ hle
    let e : C.homology (j + 1) ≃ₗ[R] ker ψ := (C.homologyLinearEquiv (by simp) (by simp)).trans
      (LinearEquiv.ofEq _ _ (Submodule.ker_liftQ _ _ hle).symm)
    rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton,
      depth_eq_of_linearEquiv e, e.toEquiv.subsingleton_congr]
    rcases subsingleton_or_nontrivial (ker ψ) with hs | hs
    · exact .inl hs
    · obtain ⟨p, hp⟩ := associatedPrimes.nonempty R (ker ψ)
      have := hp.isPrime
      refine .inr (((maximalIdeal R).fg_of_isNoetherianRing
        ).depth_eq_zero_iff_maximalIdeal_mem_associatedPrimes.2 ?_)
      by_cases hpm : p = maximalIdeal R
      · rwa [← hpm]
      · exact absurd hp (ψ.notMem_associatedPrimes_ker_of_lTensor_residueField_injective p
          ((exact_lTensor_iff_injective_lTensor_liftQ _ hle).1 (h p hpm j)))

end ChainComplex

namespace CochainComplex

variable {A R : Type u} [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R]
  [IsNoetherianRing R] [Algebra A R] [IsLocalHom (algebraMap A R)] [Module.Flat A R]
  (K : CochainComplex (ModuleCat.{u} R) ℕ) [∀ j, Module.Finite R (K.X j)]
  [∀ j, Module.Projective R (K.X j)]

/-- **Flatness of the cokernel of the dual complex.** Let `A → R` be a flat local homomorphism of
local rings with `R` Noetherian and closed fibre `F = R ⧸ 𝔪_A R`, and `K` a cochain complex of
finite projective `R`-modules with no terms in degrees larger than the depth of `F`. If `k ⊗ K` is
exact in positive degrees for every field `k` over `F` whose kernel is not the closed point, then
the cokernel of `(K¹)^* → (K⁰)^*` is flat over `A`. -/
theorem flat_quotient_range_dualMap
    (hK : ∀ j : ℕ, depth (ModuleCat.of R (R ⧸ (maximalIdeal A).map (algebraMap A R))) < j →
      Subsingleton (K.X j))
    (h : ∀ (k : Type u) [Field k] [Algebra R k],
      (maximalIdeal A).map (algebraMap A R) ≤ RingHom.ker (algebraMap R k) →
      RingHom.ker (algebraMap R k) ≠ maximalIdeal R → ∀ j : ℕ,
        Function.Exact ((K.d j (j + 1)).hom.lTensor k) ((K.d (j + 1) (j + 2)).hom.lTensor k)) :
    Module.Flat A (Module.Dual R (K.X 0) ⧸ range (K.d 0 1).hom.dualMap) := by
  have : Module.FaithfullyFlat A R := .of_flat_of_isLocalHom
  have : IsNoetherianRing A := .of_faithfullyFlat R
  set J := (maximalIdeal A).map (algebraMap A R)
  let F := R ⧸ J
  have : Nontrivial F := Ideal.Quotient.nontrivial_iff.2 (map_maximalIdeal_lt_top _).ne
  have : IsLocalRing F := .of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : IsNoetherianRing F :=
    isNoetherianRing_of_surjective R F (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let C : ChainComplex (ModuleCat.{u} F) ℕ :=
    ((ModuleCat.extendScalars (algebraMap R F)).mapHomologicalComplex _).obj K.dual
  -- By definition, `HomologicalComplex.dual` has the dual maps as differentials, and
  -- `ModuleCat.extendScalars` sends a linear map to its base change.
  have hCd (i j : ℕ) : (C.d i j).hom = (K.d j i).hom.dualMap.baseChange F := rfl
  have (j : ℕ) : Module.Finite F (C.X j) :=
    inferInstanceAs (Module.Finite F (F ⊗[R] Module.Dual R (K.X j)))
  have (j : ℕ) : Module.Projective F (C.X j) :=
    inferInstanceAs (Module.Projective F (F ⊗[R] Module.Dual R (K.X j)))
  have hex : C.ExactAt 1 := by
    refine C.exactAt_of_exact_lTensor_residueField (fun j hj ↦ ?_) (fun p _ hp j ↦ ?_) one_pos
    · have := hK j ((depth_eq_depth_of_surjective (R := R) (T := F) (M := F)
        Ideal.Quotient.mk_surjective).trans_lt hj)
      exact inferInstanceAs (Subsingleton (F ⊗[R] Module.Dual R (K.X j)))
    · have hker : RingHom.ker (algebraMap R p.ResidueField) = p.comap (algebraMap R F) := by
        rw [IsScalarTower.algebraMap_eq R F, ← RingHom.comap_ker, Ideal.ker_algebraMap_residueField]
      rw [hCd, hCd]
      refine (LinearMap.exact_lTensor_baseChange_iff _ _).2
        (Function.Exact.lTensor_dualMap (h _ ?_ (fun hm ↦ hp ?_) j))
      · rw [hker]
        exact Ideal.mk_ker.ge.trans (Ideal.comap_mono bot_le)
      · have := eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective (algebraMap R F)
          Ideal.Quotient.mk_surjective (K := maximalIdeal F))
        exact Ideal.comap_injective_of_surjective (algebraMap R F) Ideal.Quotient.mk_surjective
          ((hker.symm.trans hm).trans this.symm)
  -- As for `hCd`, the terms and differentials of `C` are `F ⊗ (Kʲ)^*` and the base changes of the
  -- dual maps by definition, so `hex` is exactness of the latter.
  have hle : range (K.d 1 2).hom.dualMap ≤ ker (K.d 0 1).hom.dualMap :=
    LinearMap.range_le_ker_iff.2 (K.dual.hom_d_comp_hom_d)
  have hψ := (exact_lTensor_iff_injective_lTensor_liftQ F hle).1
    (HomologicalComplex.ExactAt.function_exact (i := 2) (k := 0) (by simp) (by simp) hex)
  have : Module.Flat A (Module.Dual R (K.X 0)) := .trans A R _
  let := Ideal.Quotient.field (maximalIdeal A)
  have := LinearMap.flat_quotient_range_of_lTensor_quotient_map_injective _ (maximalIdeal A)
    (by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
      exact map_maximalIdeal_le (algebraMap A R)) hψ
  rwa [Submodule.range_liftQ] at this

/-- **`H⁰` is computed by a module flat over `A`.** Let `A → R` be a flat local homomorphism
of local rings with `R` Noetherian and closed fibre `F = R ⧸ 𝔪_A R`, and `P` a bounded complex of
finite projective `R`-modules in degrees `≥ 0`. Let `d` be at most the depth of `F`. Suppose that
the fibre of `P` at the closed point of `Spec R` has no homology in degrees larger than `d`, and
that `k ⊗ P` has no homology in positive degrees for the other field-valued points `k` of `Spec F`.
Then there is a finite `R`-module `Q`, flat over `A`, such that `H⁰(B ⊗ P) ≃ Hom_R(Q, B)` for each
`R`-algebra `B` separately. Naturality in `B` is not stated. -/
theorem exists_finite_flat_linearEquiv_homology_zero
    (P : CochainComplex (ModuleCat.{u} R) ℤ) [P.IsStrictlyGE 0] {c : ℤ}
    [P.IsStrictlyLE c] [∀ i, Module.Finite R (P.X i)] [∀ i, Module.Projective R (P.X i)] {d : ℕ}
    (hd : d ≤ depth (ModuleCat.of R (R ⧸ (maximalIdeal A).map (algebraMap A R))))
    (hm : ∀ i : ℤ, d < i → Subsingleton
      ((((ModuleCat.extendScalars
        (algebraMap R (maximalIdeal R).ResidueField)).mapHomologicalComplex
          (.up ℤ)).obj P).homology i))
    (h : ∀ (k : Type u) [Field k] [Algebra R k],
      (maximalIdeal A).map (algebraMap A R) ≤ RingHom.ker (algebraMap R k) →
      RingHom.ker (algebraMap R k) ≠ maximalIdeal R → ∀ i : ℤ, 0 < i → Subsingleton
        ((((ModuleCat.extendScalars (algebraMap R k)).mapHomologicalComplex
          (.up ℤ)).obj P).homology i)) :
    ∃ (Q : Type u) (_ : AddCommGroup Q) (_ : Module R Q) (_ : Module A Q),
      IsScalarTower A R Q ∧ Module.Finite R Q ∧ Module.Flat A Q ∧
      ∀ (B : Type u) [CommRing B] [Algebra R B], Nonempty ((Q →ₗ[R] B) ≃ₗ[B]
        (((ModuleCat.extendScalars (algebraMap R B)).mapHomologicalComplex
          (.up ℤ)).obj P).homology 0) := by
  obtain ⟨L, hL0, _, hL, ⟨e⟩⟩ := P.exists_homotopyEquiv_finite_projective_of_fiber_vanishing
    (b := d) (c := c) fun m _ i hi ↦ by
      obtain rfl := IsLocalRing.eq_maximalIdeal ‹m.IsMaximal›
      exact hm i hi
  have := hL0 0 inferInstance
  have hLP (B : Type u) [CommRing B] [Algebra R B] (i : ℤ) :
      Nonempty ((((ModuleCat.extendScalars (algebraMap R B)).mapHomologicalComplex
          (.up ℤ)).obj L).homology i ≃ₗ[B] (((ModuleCat.extendScalars
            (algebraMap R B)).mapHomologicalComplex (.up ℤ)).obj P).homology i) :=
    ⟨(((ModuleCat.extendScalars (algebraMap R B)).mapHomotopyEquiv e).toHomologyIso
      i).toLinearEquiv⟩
  -- By definition, `HomologicalComplex.restriction` has the terms and differentials of `L`: below,
  -- `K.X j` is `L.X j` and `K.d i j` is `L.d i j`.
  let K : CochainComplex (ModuleCat.{u} R) ℕ := L.restriction ComplexShape.embeddingUpNat
  have (j : ℕ) : Module.Finite R (K.X j) := (hL j).1
  have (j : ℕ) : Module.Projective R (K.X j) := (hL j).2
  have hflat := K.flat_quotient_range_dualMap (A := A) (fun j hj ↦ ?_) (fun k _ _ hk hk' j ↦ ?_)
  · refine ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hflat,
      fun B _ _ ↦ ?_⟩
    obtain ⟨e'⟩ := hLP B 0
    have h0 : L.d (-1) 0 = 0 := (L.isZero_of_isStrictlyGE 0 (-1) (by lia)).eq_of_src _ _
    have hinj : Function.Injective (range ((L.d (-1) 0).hom.baseChange B)).mkQ := by
      simp [← LinearMap.ker_eq_bot, h0]
    exact ⟨((K.d 0 1).hom.kerBaseChangeEquivHomDualCokernel B).symm.trans
      ((Submodule.equivMapOfInjective _ hinj _).trans
        ((L.homologyExtendScalarsLinearEquiv B (i := -1) (j := 0) (k := 1) (by simp)
          (by simp)).symm.trans e'))⟩
  · exact ModuleCat.subsingleton_of_isZero (L.isZero_of_isStrictlyLE d _ (by
      simpa using hd.trans_lt hj))
  · obtain ⟨e'⟩ := hLP k (j + 1)
    have := h k hk hk' (j + 1) (by lia)
    have := (e'.symm.trans (L.homologyExtendScalarsLinearEquiv k (i := j) (j := j + 1)
      (k := j + 2) (by simp) (by simp; lia))).symm.toEquiv.subsingleton
    exact (exact_lTensor_iff_injective_lTensor_liftQ _ (LinearMap.range_le_ker_iff.2
      L.hom_d_comp_hom_d)).2 ((injective_baseChange_liftQ_iff _ L.hom_d_comp_hom_d).2 this)

end CochainComplex
