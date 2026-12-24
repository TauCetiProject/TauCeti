/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.CochainComplex

/-!
# Twisting a Koszul complex by commuting automorphisms

Let `D : ι → Module.End R M` be a family of endomorphisms of a module `M`, and let
`u : ι → Module.End R M` be a pairwise commuting family such that `u i` commutes with `D j`
whenever `i ≠ j`. Multiplying the coefficient of each index set `J` of a Koszul cochain by
`∏_{i ∈ J} u i` (`TauCeti.koszulCochainTwist`) intertwines the Koszul differentials of `D` and of
the twisted family `fun i ↦ u i * D i` (`TauCeti.koszulCochainTwist_koszulCochainDifferential`).

If the `u i` are automorphisms, the twist is a linear equivalence
(`TauCeti.koszulCochainTwistEquiv`). It maps the cochains of each degree onto themselves and the
cocycles and coboundaries of `D` onto those of the twisted family, so it induces an isomorphism of
Koszul cohomology (`TauCeti.koszulCohomologyTwistEquiv`). If the `D i` commute pairwise, so do
the `u i * D i` (`Pairwise.pairwise_commute_mul` in `TauCeti.Algebra.Group.Commute.Pairwise`), and
the twist is an isomorphism of cochain complexes (`TauCeti.koszulCochainComplexTwistIso`).

No commutation of `u i` with `D i` is assumed. In the comparison of framed q-de Rham and de Rham
complexes after rationalisation, `D i` is the partial derivative `∂ᵢ` and `u i` is a power series
in `∂ᵢ ∘ Tᵢ`, which does not commute with `∂ᵢ`.

## Main definitions

* `TauCeti.koszulCochainTwist u hu`: the twist of the Koszul cochains by a pairwise commuting
  family of endomorphisms `u`, multiplying the coefficient of `J` by `∏_{i ∈ J} u i`.
* `TauCeti.koszulCochainTwistEquiv u hu`: the twist by a pairwise commuting family of
  automorphisms, as a linear equivalence.
* `TauCeti.koszulCohomologyTwistEquiv`: the isomorphism of Koszul cohomology induced by the twist.
* `TauCeti.koszulCochainComplexTwistIso`: the twist as an isomorphism of cochain complexes.

## Main results

* `TauCeti.koszulCochainTwist_koszulCochainDifferential`,
  `TauCeti.koszulCochainTwistEquiv_koszulCochainDifferential`: the twist intertwines the Koszul
  differentials of `D` and of `fun i ↦ u i * D i`.
* `TauCeti.map_koszulCochainTwistEquiv_koszulCocycles`,
  `TauCeti.map_koszulCochainTwistEquiv_koszulCoboundaries`: the twist by automorphisms maps the
  cocycles and the coboundaries of `D` onto those of the twisted family.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Appendix A,
  Paragraph A.8.
-/

public section

open CategoryTheory Finset Function

namespace TauCeti

section AddCommMonoid

variable {R ι M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- The **twist of the Koszul cochains** by a pairwise commuting family of endomorphisms `u`: the
coefficient of the index set `J` is multiplied by `∏_{i ∈ J} u i`. -/
noncomputable def koszulCochainTwist (u : ι → Module.End R M) (hu : Pairwise (Commute on u)) :
    Module.End R (Finset ι → M) :=
  LinearMap.pi fun J ↦ J.noncommProd u (hu.set_pairwise _) ∘ₗ LinearMap.proj J

/-- The twist multiplies the coefficient of `J` by `∏_{i ∈ J} u i`. -/
@[simp]
theorem koszulCochainTwist_apply (u : ι → Module.End R M) (hu : Pairwise (Commute on u))
    (ω : Finset ι → M) (J : Finset ι) :
    koszulCochainTwist u hu ω J = J.noncommProd u (hu.set_pairwise _) (ω J) := by
  simp [koszulCochainTwist]

/-- The **twist of the Koszul cochains** by a pairwise commuting family of automorphisms `u`, as a
linear equivalence: the coefficient of `J` is multiplied by the automorphism `∏_{i ∈ J} u i`. -/
noncomputable def koszulCochainTwistEquiv (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) : (Finset ι → M) ≃ₗ[R] (Finset ι → M) :=
  LinearEquiv.piCongrRight fun J ↦
    LinearMap.GeneralLinearGroup.toLinearEquiv (J.noncommProd u (hu.set_pairwise _))

/-- The twist by a family of automorphisms is the twist by the underlying endomorphisms. -/
@[simp]
theorem coe_koszulCochainTwistEquiv (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) :
    ⇑(koszulCochainTwistEquiv u hu) =
      koszulCochainTwist (fun i ↦ (u i : Module.End R M)) (hu.mono fun _ _ h ↦ h.units_val) := by
  ext ω J
  have h := map_noncommProd J u (hu.set_pairwise _) (Units.coeHom (Module.End R M))
  simp only [Units.coeHom_apply] at h
  simp [koszulCochainTwistEquiv, h]

/-- The inverse of the twist multiplies the coefficient of `J` by `(∏_{i ∈ J} u i)⁻¹`. -/
@[simp]
theorem koszulCochainTwistEquiv_symm_apply (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) (ω : Finset ι → M) (J : Finset ι) :
    (koszulCochainTwistEquiv u hu).symm ω J =
      (((J.noncommProd u (hu.set_pairwise _))⁻¹ : (Module.End R M)ˣ) : Module.End R M) (ω J) := by
  simp [koszulCochainTwistEquiv, LinearEquiv.symm_apply_eq, ← mul_apply_eq_comp]

end AddCommMonoid

section AddCommGroup

variable {R ι M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- The twist preserves the degree of a Koszul cochain. -/
theorem koszulCochainTwist_mem_koszulCochains (u : ι → Module.End R M)
    (hu : Pairwise (Commute on u)) {q : ℕ} {ω : Finset ι → M} (hω : ω ∈ koszulCochains R ι M q) :
    koszulCochainTwist u hu ω ∈ koszulCochains R ι M q := by
  simp_all [mem_koszulCochains]

/-- The twist by a family of automorphisms maps the cochains of degree `q` onto themselves. -/
theorem map_koszulCochainTwistEquiv_koszulCochains (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) (q : ℕ) :
    (koszulCochains R ι M q).map
        (koszulCochainTwistEquiv u hu : (Finset ι → M) →ₗ[R] Finset ι → M) =
      koszulCochains R ι M q := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun ω hω ↦ ?_) fun ω hω ↦ ?_
  · simpa using koszulCochainTwist_mem_koszulCochains _ (hu.mono fun _ _ h ↦ h.units_val) hω
  · rw [Submodule.mem_map_equiv]
    simp_all [mem_koszulCochains]

/-- The twist by a family of automorphisms maps the cochains of integer degree `n` onto
themselves. -/
theorem map_koszulCochainTwistEquiv_koszulCochainsInt (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) (n : ℤ) :
    (koszulCochainsInt R ι M n).map
        (koszulCochainTwistEquiv u hu : (Finset ι → M) →ₗ[R] Finset ι → M) =
      koszulCochainsInt R ι M n := by
  obtain ⟨q, rfl⟩ | hn := (le_or_gt 0 n).imp_left Int.eq_ofNat_of_zero_le
  · simpa using map_koszulCochainTwistEquiv_koszulCochains u hu q
  · rw [koszulCochainsInt_eq_bot hn, Submodule.map_bot]

variable [LinearOrder ι]

/-- **The twist intertwines the Koszul differentials.** Let `u` be a pairwise
commuting family of endomorphisms such that `u i` commutes with `D j` whenever `i ≠ j`.
Multiplying the coefficient of `J` by `∏_{i ∈ J} u i` intertwines the Koszul differential of `D`
with that of the twisted family `fun i ↦ u i * D i`. -/
theorem koszulCochainTwist_koszulCochainDifferential (u : ι → Module.End R M)
    (hu : Pairwise (Commute on u)) (D : ι → Module.End R M)
    (huD : Pairwise fun i j ↦ Commute (u i) (D j)) (ω : Finset ι → M) :
    koszulCochainTwist u hu (koszulCochainDifferential D ω) =
      koszulCochainDifferential (fun i ↦ u i * D i) (koszulCochainTwist u hu ω) := by
  classical
  funext J
  simp only [koszulCochainTwist_apply, koszulCochainDifferential_apply, map_sum, map_zsmul_unit]
  refine sum_congr rfl fun j hj ↦ congrArg _ ?_
  -- `∏_{i ∈ J} u i = u j * ∏_{i ∈ J.erase j} u i`, and `D j` commutes with the second factor.
  have hc : Commute ((J.erase j).noncommProd u (hu.set_pairwise _)) (D j) :=
    (noncommProd_commute _ _ _ _ fun i hi ↦ (huD (ne_of_mem_erase hi)).symm).symm
  have key : J.noncommProd u (hu.set_pairwise _) * D j =
      u j * D j * (J.erase j).noncommProd u (hu.set_pairwise _) := by
    rw [← mul_noncommProd_erase J hj u (hu.set_pairwise _)]
    exact hc.right_comm (u j)
  simpa only [mul_apply_eq_comp] using LinearMap.congr_fun key (ω (J.erase j))

/-- The twist by a family of automorphisms `u`, where `u i` commutes with `D j` whenever `i ≠ j`,
intertwines the Koszul differential of `D` with that of the twisted family `fun i ↦ u i * D i`. -/
theorem koszulCochainTwistEquiv_koszulCochainDifferential (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) (D : ι → Module.End R M)
    (huD : Pairwise fun i j ↦ Commute (u i : Module.End R M) (D j)) (ω : Finset ι → M) :
    koszulCochainTwistEquiv u hu (koszulCochainDifferential D ω) =
      koszulCochainDifferential (fun i ↦ (u i : Module.End R M) * D i)
        (koszulCochainTwistEquiv u hu ω) := by
  simpa using koszulCochainTwist_koszulCochainDifferential _ (hu.mono fun _ _ h ↦ h.units_val) D
    huD ω

/-- `TauCeti.koszulCochainTwistEquiv_koszulCochainDifferential` as an equality of linear maps. -/
theorem koszulCochainTwistEquiv_comp_koszulCochainDifferential (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) (D : ι → Module.End R M)
    (huD : Pairwise fun i j ↦ Commute (u i : Module.End R M) (D j)) :
    (koszulCochainTwistEquiv u hu : (Finset ι → M) →ₗ[R] Finset ι → M) ∘ₗ
        koszulCochainDifferential D =
      koszulCochainDifferential (fun i ↦ (u i : Module.End R M) * D i) ∘ₗ
        (koszulCochainTwistEquiv u hu : (Finset ι → M) →ₗ[R] Finset ι → M) :=
  LinearMap.ext fun ω ↦ by
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] using
      koszulCochainTwistEquiv_koszulCochainDifferential u hu D huD ω

/-- The twist by a family of automorphisms `u`, where `u i` commutes with `D j` whenever `i ≠ j`,
maps the Koszul cocycles of `D` onto those of the twisted family `fun i ↦ u i * D i`. -/
theorem map_koszulCochainTwistEquiv_koszulCocycles (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) (D : ι → Module.End R M)
    (huD : Pairwise fun i j ↦ Commute (u i : Module.End R M) (D j)) (q : ℕ) :
    (koszulCocycles D q).map
        (koszulCochainTwistEquiv u hu : (Finset ι → M) →ₗ[R] Finset ι → M) =
      koszulCocycles (fun i ↦ (u i : Module.End R M) * D i) q := by
  ext ω
  rw [Submodule.mem_map_equiv, mem_koszulCocycles, mem_koszulCocycles]
  refine and_congr ?_ ?_
  · rw [← Submodule.mem_map_equiv, map_koszulCochainTwistEquiv_koszulCochains]
  · rw [← (koszulCochainTwistEquiv u hu).map_eq_zero_iff,
      koszulCochainTwistEquiv_koszulCochainDifferential u hu D huD, LinearEquiv.apply_symm_apply]

/-- The twist by a family of automorphisms `u`, where `u i` commutes with `D j` whenever `i ≠ j`,
maps the Koszul coboundaries of `D` onto those of the twisted family `fun i ↦ u i * D i`. -/
theorem map_koszulCochainTwistEquiv_koszulCoboundaries (u : ι → (Module.End R M)ˣ)
    (hu : Pairwise (Commute on u)) (D : ι → Module.End R M)
    (huD : Pairwise fun i j ↦ Commute (u i : Module.End R M) (D j)) (q : ℕ) :
    (koszulCoboundaries D q).map
        (koszulCochainTwistEquiv u hu : (Finset ι → M) →ₗ[R] Finset ι → M) =
      koszulCoboundaries (fun i ↦ (u i : Module.End R M) * D i) q := by
  cases q with
  | zero => simp
  | succ q =>
    rw [koszulCoboundaries_succ, koszulCoboundaries_succ, ← Submodule.map_comp,
      koszulCochainTwistEquiv_comp_koszulCochainDifferential u hu D huD, Submodule.map_comp,
      map_koszulCochainTwistEquiv_koszulCochains]

end AddCommGroup

section Ring

variable {R ι M : Type*} [Ring R] [AddCommGroup M] [Module R M] [LinearOrder ι]
  (u : ι → (Module.End R M)ˣ) (hu : Pairwise (Commute on u)) (D : ι → Module.End R M)
  (huD : Pairwise fun i j ↦ Commute (u i : Module.End R M) (D j))

/-- **Twisting by commuting automorphisms does not change Koszul cohomology.** If `u` is a
pairwise commuting family of automorphisms such that `u i` commutes with `D j` whenever `i ≠ j`,
the twist of the Koszul cochains induces an isomorphism from the Koszul cohomology of `D` in
degree `q` to that of the twisted family `fun i ↦ u i * D i`. -/
noncomputable def koszulCohomologyTwistEquiv (q : ℕ) :
    (koszulCocycles D q ⧸ (koszulCoboundaries D q).comap (koszulCocycles D q).subtype) ≃ₗ[R]
      (koszulCocycles (fun i ↦ (u i : Module.End R M) * D i) q ⧸
        (koszulCoboundaries (fun i ↦ (u i : Module.End R M) * D i) q).comap
          (koszulCocycles (fun i ↦ (u i : Module.End R M) * D i) q).subtype) :=
  Submodule.Quotient.equiv _ _
    (((koszulCochainTwistEquiv u hu).submoduleMap (koszulCocycles D q)).trans
      (LinearEquiv.ofEq _ _ (map_koszulCochainTwistEquiv_koszulCocycles u hu D huD q))) (by
    ext ω
    simp [Submodule.mem_map_equiv, ← map_koszulCochainTwistEquiv_koszulCoboundaries u hu D huD])

/-- The isomorphism `TauCeti.koszulCohomologyTwistEquiv` sends the class of a cocycle `ω` to the
class of its twist. -/
@[simp]
theorem koszulCohomologyTwistEquiv_mk (q : ℕ) (ω : koszulCocycles D q) :
    koszulCohomologyTwistEquiv u hu D huD q (Submodule.Quotient.mk ω) =
      Submodule.Quotient.mk ⟨koszulCochainTwistEquiv u hu ω, by
        rw [← map_koszulCochainTwistEquiv_koszulCocycles u hu D huD q]
        exact Submodule.mem_map_of_mem ω.prop⟩ := by
  simp only [koszulCohomologyTwistEquiv, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply]
  exact congrArg _ (Subtype.ext (by
    simp only [LinearEquiv.coe_ofEq_apply, LinearEquiv.submoduleMap_apply]))

end Ring

section Complex

universe u v w

variable {R : Type u} [Ring R] {ι : Type w} [LinearOrder ι] {M : Type v} [AddCommGroup M]
  [Module R M] (u : ι → (Module.End R M)ˣ) (hu : Pairwise (Commute on u))
  {D D' : ι → Module.End R M} (hD : Pairwise fun i j ↦ Commute (D i) (D j))
  (hD' : Pairwise fun i j ↦ Commute (D' i) (D' j))

/-- The twist of the cochains of degree `n`, between the terms of the two Koszul complexes. -/
private noncomputable def koszulCochainComplexTwistX (n : ℤ) :
    (koszulCochainComplex D hD).X n ≅ (koszulCochainComplex D' hD').X n :=
  (((koszulCochainTwistEquiv u hu).submoduleMap (koszulCochainsInt R ι M n)).trans
    (LinearEquiv.ofEq _ _ (map_koszulCochainTwistEquiv_koszulCochainsInt u hu n))).toModuleIso

-- The terms of both complexes are, by definition, the module of cochains of degree `n`.
private theorem val_koszulCochainComplexTwistX_hom (n : ℤ)
    (ω : (koszulCochainComplex D hD).X n) :
    Subtype.val ((koszulCochainComplexTwistX u hu hD hD' n).hom ω) =
      koszulCochainTwistEquiv u hu (Subtype.val ω) :=
  rfl

/-- **Twisting by commuting automorphisms does not change the Koszul complex.** Let `u` be a
pairwise commuting family of automorphisms such that `u i` commutes with `D j` whenever `i ≠ j`,
and let `D' i = u i * D i`. Multiplying the coefficient of each index set `J` by `∏_{i ∈ J} u i` is
an isomorphism from the Koszul complex of `D` to that of `D'`. -/
noncomputable def koszulCochainComplexTwistIso
    (huD : Pairwise fun i j ↦ Commute (u i : Module.End R M) (D j))
    (h : ∀ i, D' i = u i * D i) :
    koszulCochainComplex D hD ≅ koszulCochainComplex D' hD' :=
  HomologicalComplex.Hom.isoOfComponents (koszulCochainComplexTwistX u hu hD hD')
    fun i j hij ↦ by
      obtain rfl : D' = fun i ↦ (u i : Module.End R M) * D i := funext h
      ext ω
      refine Subtype.ext ?_
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, val_koszulCochainComplexTwistX_hom,
        koszulCochainComplex_d_apply _ _ hij, koszulCochainComplex_d_apply _ _ hij,
        val_koszulCochainComplexTwistX_hom,
        koszulCochainTwistEquiv_koszulCochainDifferential u hu D huD]

/-- The isomorphism `TauCeti.koszulCochainComplexTwistIso` is the twist in every degree. -/
@[simp]
theorem koszulCochainComplexTwistIso_hom_f_val
    (huD : Pairwise fun i j ↦ Commute (u i : Module.End R M) (D j))
    (h : ∀ i, D' i = u i * D i) (n : ℤ) (ω : (koszulCochainComplex D hD).X n) :
    Subtype.val ((koszulCochainComplexTwistIso u hu hD hD' huD h).hom.f n ω) =
      koszulCochainTwistEquiv u hu (Subtype.val ω) :=
  val_koszulCochainComplexTwistX_hom u hu hD hD' n ω

end Complex

end TauCeti
