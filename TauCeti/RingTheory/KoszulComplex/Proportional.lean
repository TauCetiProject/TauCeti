/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Commuting

/-!
# Koszul cohomology of a proportional family

Let `E` be an endomorphism of a module `M` over a commutative ring `R`, and let `c : ι → R` be
scalars indexed by a linearly ordered type, one of which, `c i`, is a unit. This file computes the
cohomology of the Koszul complex of the proportional family `D j = c j • E`: in degree `q` it is
the product of one copy of `ker E` for each `q`-element index set avoiding `i`, and one copy of
`M ⧸ range E` for each `q`-element index set containing `i`
(`TauCeti.koszulCohomologySMulEquiv`). When `ι` has `m` elements, these are `(m - 1).choose q`
copies of the kernel and, for `q ≥ 1`, `(m - 1).choose (q - 1)` copies of the cokernel.

For scalars `g_j = c_j * g` with `c_i` a unit, acting on `M` by multiplication, take `E` to be
multiplication by `g`. The Koszul cohomology of `g_1, …, g_m` is then a product of copies of the
`g`-torsion `{x ∈ M | g • x = 0}` and of `M ⧸ g M`; in particular it is annihilated by `g`.

The class of a cocycle `ω` is sent to the coefficients of `ι_i (d₀ ω)` on the index sets
avoiding `i`, and to the classes of the coefficients of `ω` on the index sets containing `i`.
Here `d₀` is the Koszul differential of the scalars `c j` and `ι_i` is the Koszul contraction
`TauCeti.koszulCochainContraction`. The Koszul differential of the family is `E ∘ d₀`
(`TauCeti.koszulCochainDifferential_smul_eq_comp`), and Cartan's formula
`d₀ ∘ ι_i + ι_i ∘ d₀ = c i` makes the complex of `d₀` contractible.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*,
  Publ. Math. IHÉS 128 (2018), Lemma 7.10.
-/

public section

open Finset

namespace TauCeti

variable {R ι M : Type*} [AddCommGroup M] [LinearOrder ι]

section CommSemiring

variable [CommSemiring R] [Module R M] (c : ι → R) (E : Module.End R M)

/-- The Koszul differential of the proportional family `c j • E` applies `E` to the coefficients
of the Koszul differential of the scalars `c j`. -/
theorem koszulCochainDifferential_smul_eq_comp (ω : Finset ι → M) :
    koszulCochainDifferential (fun j ↦ c j • E) ω =
      E ∘ koszulCochainDifferential (fun j ↦ c j • (1 : Module.End R M)) ω := by
  have hD : (fun j ↦ c j • E) = fun j ↦ c j • (1 : Module.End R M) * E := by
    simp
  rw [hD, koszulCochainDifferential_mul_right,
    koszulCochainDifferential_comp_of_commute _ fun j ↦ (Commute.one_left E).smul_left (c j)]

end CommSemiring

variable [CommRing R] [Module R M] (c : ι → R) (E : Module.End R M)

/-- The Koszul differential of the scalars `c j`. -/
local notation "d₀" => koszulCochainDifferential (fun j ↦ c j • (1 : Module.End R M))

variable (i : ι)

private theorem comp_d₀ (ω : Finset ι → M) : d₀ (E ∘ ω) = E ∘ d₀ ω :=
  koszulCochainDifferential_comp_of_commute _ (fun j ↦ (Commute.one_left E).smul_left (c j)) ω

private theorem d₀_d₀ (ω : Finset ι → M) : d₀ (d₀ ω) = 0 :=
  koszulCochainDifferential_koszulCochainDifferential _
    (fun j k _ ↦ ((Commute.one_left _).smul_left (c j)).smul_right (c k)) ω

private theorem d₀_contraction_add (ω : Finset ι → M) :
    d₀ (koszulCochainContraction R i ω) + koszulCochainContraction R i (d₀ ω) = c i • ω := by
  rw [koszulCochainDifferential_koszulCochainContraction_add]
  funext J
  simp

/-- The coefficients of `ι_i (d₀ ω)` on the `q`-element index sets avoiding `i`. -/
private noncomputable def toKer (q : ℕ) :
    koszulCocycles (fun j ↦ c j • E) q →ₗ[R]
      ({J : Finset ι // #J = q ∧ i ∉ J} → LinearMap.ker E) :=
  LinearMap.pi fun J ↦ LinearMap.codRestrict (LinearMap.ker E)
    (LinearMap.proj J.val ∘ₗ koszulCochainContraction R i ∘ₗ d₀ ∘ₗ
      (koszulCocycles (fun j ↦ c j • E) q).subtype) fun ω ↦ by
    have hω : koszulCochainDifferential (fun j ↦ c j • E) ω.val = 0 :=
      ((mem_koszulCocycles _).mp ω.property).2
    rw [koszulCochainDifferential_smul_eq_comp] at hω
    have h := congr_fun (koszulCochainContraction_comp i E (d₀ ω.val)) J.val
    rw [hω, map_zero] at h
    exact LinearMap.mem_ker.mpr h.symm

/-- The classes of the coefficients on the `q`-element index sets containing `i`. -/
private noncomputable def toCoker (q : ℕ) :
    koszulCocycles (fun j ↦ c j • E) q →ₗ[R]
      ({J : Finset ι // #J = q ∧ i ∈ J} → M ⧸ LinearMap.range E) :=
  LinearMap.pi fun J ↦ (LinearMap.range E).mkQ ∘ₗ LinearMap.proj J.val ∘ₗ
    (koszulCocycles (fun j ↦ c j • E) q).subtype

private theorem coe_toKer_apply {q : ℕ} (ω : koszulCocycles (fun j ↦ c j • E) q)
    (J : {J : Finset ι // #J = q ∧ i ∉ J}) :
    (toKer c E i q ω J : M) = koszulCochainContraction R i (d₀ ω.val) J.val :=
  (rfl)

private theorem toCoker_apply {q : ℕ} (ω : koszulCocycles (fun j ↦ c j • E) q)
    (J : {J : Finset ι // #J = q ∧ i ∈ J}) :
    toCoker c E i q ω J = Submodule.Quotient.mk (ω.val J.val) :=
  (rfl)

/-- A cocycle whose invariants vanish is a coboundary: the contraction of `ω` has coefficients in
the range of `E` and Cartan's formula gives `c i • ω = d₀ (ι_i ω)`. -/
private theorem mem_koszulCoboundaries_of_toKer_eq_zero (hu : IsUnit (c i)) {q : ℕ}
    (ω : koszulCocycles (fun j ↦ c j • E) q) (h1 : toKer c E i q ω = 0)
    (h2 : toCoker c E i q ω = 0) : ω.val ∈ koszulCoboundaries (fun j ↦ c j • E) q := by
  have hωq := ((mem_koszulCocycles _).mp ω.property).1
  have hK : koszulCochainContraction R i (d₀ ω.val) = 0 := by
    funext J
    by_cases hiJ : i ∈ J
    · exact koszulCochainContraction_apply_of_mem hiJ _
    by_cases hJ : #J = q
    · rw [← coe_toKer_apply c E i ω ⟨J, hJ, hiJ⟩, h1, Pi.zero_apply, ZeroMemClass.coe_zero,
        Pi.zero_apply]
    · exact mem_koszulCochains.mp (koszulCochainContraction_mem_koszulCochains i
        (koszulCochainDifferential_mem_koszulCochains _ hωq)) J hJ
  have hcω : c i • ω.val = d₀ (koszulCochainContraction R i ω.val) := by
    rw [← d₀_contraction_add c i, hK, add_zero]
  have hR (K : Finset ι) : koszulCochainContraction R i ω.val K ∈ LinearMap.range E := by
    rw [koszulCochainContraction_apply]
    split_ifs with hiK
    · exact zero_mem _
    rw [Units.smul_def]
    refine zsmul_mem ?_ _
    by_cases hK : #(insert i K) = q
    · rw [← Submodule.Quotient.mk_eq_zero, ← toCoker_apply c E i ω ⟨insert i K, hK,
        mem_insert_self i K⟩, h2, Pi.zero_apply]
    · rw [mem_koszulCochains.mp hωq _ hK]
      exact zero_mem _
  cases q with
  | zero =>
    rw [koszulCochainContraction_eq_zero_of_mem_koszulCochains_zero i hωq, map_zero,
      hu.smul_eq_zero] at hcω
    rw [hcω]
    exact zero_mem _
  | succ q =>
    choose η hη using hR
    let η' : Finset ι → M := fun K ↦ if #K = q then η K else 0
    have hEη : E ∘ η' = koszulCochainContraction R i ω.val := by
      funext K
      by_cases hK : #K = q
      · simp [η', hK, hη]
      · simp only [Function.comp_apply, η', hK, ite_false, map_zero]
        exact (mem_koszulCochains.mp (koszulCochainContraction_mem_koszulCochains i hωq) K hK).symm
    refine (mem_koszulCoboundaries_succ _).mpr ⟨(↑hu.unit⁻¹ : R) • η',
      Submodule.smul_mem _ _ (mem_koszulCochains.mpr fun K hK ↦ by simp [η', hK]), ?_⟩
    rw [map_smul, koszulCochainDifferential_smul_eq_comp, ← comp_d₀, hEη, ← hcω, smul_smul,
      hu.val_inv_mul, one_smul]

private theorem ker_toKer_prod_toCoker (hu : IsUnit (c i)) (q : ℕ) :
    LinearMap.ker ((toKer c E i q).prod (toCoker c E i q)) =
      (koszulCoboundaries (fun j ↦ c j • E) q).comap
        (koszulCocycles (fun j ↦ c j • E) q).subtype := by
  ext ω
  simp only [LinearMap.mem_ker, LinearMap.prod_apply, Function.prod_apply, Prod.mk_eq_zero,
    Submodule.mem_comap, Submodule.coe_subtype]
  refine ⟨fun h ↦ mem_koszulCoboundaries_of_toKer_eq_zero c E i hu ω h.1 h.2, fun h ↦ ?_⟩
  cases q with
  | zero =>
    rw [koszulCoboundaries_zero] at h
    have hω : ω = 0 := Subtype.ext ((Submodule.mem_bot R).mp h)
    simp [hω]
  | succ q =>
    obtain ⟨η, -, hη⟩ := (mem_koszulCoboundaries_succ _).mp h
    rw [koszulCochainDifferential_smul_eq_comp] at hη
    refine ⟨funext fun J ↦ Subtype.ext ?_, funext fun J ↦ ?_⟩
    · rw [coe_toKer_apply, ← hη, comp_d₀, d₀_d₀]
      simp
    · rw [toCoker_apply, ← hη, Pi.zero_apply, Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range_self _ _

private theorem toKer_prod_toCoker_surjective (hu : IsUnit (c i)) (q : ℕ) :
    Function.Surjective ((toKer c E i q).prod (toCoker c E i q)) := by
  rintro ⟨a, b⟩
  choose b' hb' using fun J ↦ Submodule.Quotient.mk_surjective _ (b J)
  -- `β` carries the kernel coefficients and `γ` lifts the cokernel coefficients.
  let β : Finset ι → M := fun K ↦
    if h : #K = q ∧ i ∉ K then (↑hu.unit⁻¹ : R) • (a ⟨K, h⟩ : M) else 0
  let γ : Finset ι → M := fun K ↦ if h : #K = q ∧ i ∈ K then b' ⟨K, h⟩ else 0
  have hβ : β ∈ koszulCochains R ι M q :=
    mem_koszulCochains.mpr fun K hK ↦ dite_eq_right fun h ↦ hK h.1
  have hγ : γ ∈ koszulCochains R ι M q :=
    mem_koszulCochains.mpr fun K hK ↦ dite_eq_right fun h ↦ hK h.1
  have hιβ : koszulCochainContraction R i β = 0 := by
    funext K
    by_cases hiK : i ∈ K
    · exact koszulCochainContraction_apply_of_mem hiK _
    · simp [β, hiK]
  have hEβ : E ∘ β = 0 := by
    funext K
    by_cases h : #K = q ∧ i ∉ K
    · simp [β, h, map_smul, LinearMap.mem_ker.mp (a ⟨K, h⟩).property]
    · simp [β, h]
  -- `d₀ (ι_i γ) = c i • γ - ι_i (d₀ γ)` has degree `q`.
  have hdιγ : d₀ (koszulCochainContraction R i γ) =
      c i • γ - koszulCochainContraction R i (d₀ γ) := by
    rw [← d₀_contraction_add c i, add_sub_cancel_right]
  let ω : Finset ι → M := β + (↑hu.unit⁻¹ : R) • d₀ (koszulCochainContraction R i γ)
  have hωq : ω ∈ koszulCochains R ι M q := by
    refine add_mem hβ (Submodule.smul_mem _ _ ?_)
    rw [hdιγ]
    exact sub_mem (Submodule.smul_mem _ _ hγ) (koszulCochainContraction_mem_koszulCochains i
      (koszulCochainDifferential_mem_koszulCochains _ hγ))
  have hdω : d₀ ω = d₀ β := by
    simp [ω, map_add, map_smul, d₀_d₀]
  have hω : ω ∈ koszulCocycles (fun j ↦ c j • E) q := by
    refine (mem_koszulCocycles _).mpr ⟨hωq, ?_⟩
    rw [koszulCochainDifferential_smul_eq_comp, hdω, ← comp_d₀, hEβ, map_zero]
  refine ⟨⟨ω, hω⟩, Prod.ext (funext fun J ↦ Subtype.ext ?_) (funext fun J ↦ ?_)⟩
  · have hJ := congr_fun (d₀_contraction_add c i β) J.val
    rw [hιβ, map_zero, zero_add] at hJ
    rw [LinearMap.prod_apply, Function.prod_apply, coe_toKer_apply, hdω, hJ]
    simp [β, J.property, smul_smul, hu.mul_val_inv]
  · have hJ : ω J.val = b' J := by
      simp [ω, β, γ, hdιγ, J.property.1, J.property.2,
        koszulCochainContraction_apply_of_mem J.property.2, smul_smul, hu.val_inv_mul]
    rw [LinearMap.prod_apply, Function.prod_apply]
    dsimp only
    rw [toCoker_apply, ← hb', ← hJ]

/-- **Koszul cohomology of a proportional family.** If `c i` is a unit, the degree-`q` cohomology
of the Koszul complex of the family `c j • E` is the product of one copy of `ker E` for each
`q`-element index set avoiding `i` and one copy of `M ⧸ range E` for each `q`-element index set
containing `i`. -/
noncomputable def koszulCohomologySMulEquiv (hu : IsUnit (c i)) (q : ℕ) :
    (koszulCocycles (fun j ↦ c j • E) q ⧸ (koszulCoboundaries (fun j ↦ c j • E) q).comap
        (koszulCocycles (fun j ↦ c j • E) q).subtype) ≃ₗ[R]
      ({J : Finset ι // #J = q ∧ i ∉ J} → LinearMap.ker E) ×
        ({J : Finset ι // #J = q ∧ i ∈ J} → M ⧸ LinearMap.range E) :=
  (Submodule.quotEquivOfEq _ _ (ker_toKer_prod_toCoker c E i hu q).symm).trans
    (LinearMap.quotKerEquivOfSurjective _ (toKer_prod_toCoker_surjective c E i hu q))

/-- On index sets avoiding `i`, the class of a cocycle `ω` has the coefficients of
`ι_i (d₀ ω)`, where `d₀` is the Koszul differential of the scalars `c j`. -/
@[simp]
theorem coe_koszulCohomologySMulEquiv_mk_fst (hu : IsUnit (c i)) {q : ℕ}
    (ω : koszulCocycles (fun j ↦ c j • E) q) (J : {J : Finset ι // #J = q ∧ i ∉ J}) :
    ((koszulCohomologySMulEquiv c E i hu q (Submodule.Quotient.mk ω)).1 J : M) =
      koszulCochainContraction R i
        (koszulCochainDifferential (fun j ↦ c j • (1 : Module.End R M)) ω) J := by
  simp only [koszulCohomologySMulEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.prod_apply, Function.prod_apply,
    coe_toKer_apply]

/-- On index sets containing `i`, the class of a cocycle `ω` has the classes of the coefficients
of `ω`. -/
@[simp]
theorem koszulCohomologySMulEquiv_mk_snd (hu : IsUnit (c i)) {q : ℕ}
    (ω : koszulCocycles (fun j ↦ c j • E) q) (J : {J : Finset ι // #J = q ∧ i ∈ J}) :
    (koszulCohomologySMulEquiv c E i hu q (Submodule.Quotient.mk ω)).2 J =
      Submodule.Quotient.mk (ω.val J.val) := by
  simp only [koszulCohomologySMulEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.prod_apply, Function.prod_apply,
    toCoker_apply]

end TauCeti
