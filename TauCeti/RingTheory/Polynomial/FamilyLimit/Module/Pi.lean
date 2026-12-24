/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Module.Digits
import TauCeti.Algebra.Polynomial.Module.DegreeLT
import TauCeti.RingTheory.Ideal.Operations

/-!
# Products and direct sums in limits of polynomial module quotients

Let `g : ι → R[X]` be a family of polynomials, let `L = lim_i R[X]/(g i)` be its limit ring
`TauCeti.PolyFamilyLimit g`, and let `M k` be a family of `R`-modules, indexed by any type. If the
family `g` has a monic cofinal chain (`TauCeti.IsMonicCofinalChain`), the functor
`N ↦ lim_i N[q]/(g i)N[q]` commutes with products: the projections of `∏ k, M k` induce an
`L`-linear isomorphism

`TauCeti.PolyFamilyLimitModule.piEquiv :
  lim_i (∏ k, M k)[q]/(g i)(∏ k, M k)[q] ≃ ∏ k, lim_i M k[q]/(g i)M k[q]`.

In terms of the digits along the chain (`TauCeti.PolyFamilyLimitModule.digitsEquiv`) it exchanges
the index of the digit with the index `k` of the factor. The polynomial module `(∏ k, M k)[q]` is in
general smaller than `∏ k, M k[q]`, since the degrees of the members of a family of polynomial
vectors may be unbounded.

The isomorphism is continuous for the product topology on the right. If some member of the chain has
positive degree, its inverse is continuous exactly when only finitely many of the `M k` are nonzero:
a neighborhood of `0` in the product restricts only finitely many of the factors.

For direct sums, the inclusions of the summands induce the `L`-linear comparison map

`TauCeti.PolyFamilyLimitModule.ofDirectSum g M :
  ⨁ k, lim_i M k[q]/(g i)M k[q] → lim_i (⨁ k, M k)[q]/(g i)(⨁ k, M k)[q]`.

It needs no hypothesis on the family `g`. It is injective, and its image consists of the elements
with only finitely many nonzero components, so it is bijective for a finite index type.

For adic completions, Mathlib's `AdicCompletion.pi` and `AdicCompletion.sum` are the corresponding
maps.

## Main definitions

* `TauCeti.PolyFamilyLimitModule.piEquiv hp`: the product comparison.
* `TauCeti.PolyFamilyLimitModule.ofDirectSum g M`: the direct sum comparison.

## Main results

* `TauCeti.PolyFamilyLimitModule.map_proj_piEquiv_symm`,
  `TauCeti.PolyFamilyLimitModule.piEquiv_symm_single`: the inverse of the product comparison.
* `TauCeti.PolyFamilyLimitModule.piEquiv_map`, `TauCeti.PolyFamilyLimitModule.map_ofDirectSum`:
  naturality of the two comparisons.
* `TauCeti.PolyFamilyLimitModule.continuous_piEquiv`,
  `TauCeti.PolyFamilyLimitModule.continuous_piEquiv_symm_iff`: the topology of the product
  comparison.
* `TauCeti.PolyFamilyLimitModule.ext_component`: an element of the limit for a direct sum is
  determined by its components.
* `TauCeti.PolyFamilyLimitModule.ofDirectSum_injective`,
  `TauCeti.PolyFamilyLimitModule.mem_range_ofDirectSum_iff`,
  `TauCeti.PolyFamilyLimitModule.ofDirectSum_bijective`: injectivity, the image, and bijectivity for
  finite families.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §7.3, and the proof of Lemma 3.1 for the monic coefficient blocks.
-/

public section

open Polynomial PolynomialModule
open scoped Topology DirectSum

namespace TauCeti.PolyFamilyLimitModule

variable {R ι κ : Type*} [CommRing R] {g : ι → R[X]} {p : ℕ → R[X]}
  {M : κ → Type*} [∀ k, AddCommGroup (M k)] [∀ k, Module R (M k)]

/-! ### The product comparison -/

section Pi

variable (hp : IsMonicCofinalChain g p)

include hp in
/-- The family of maps induced by the projections of a product is bijective: in digits it exchanges
the index of the digit and the index of the factor. -/
private theorem pi_map_proj_bijective : Function.Bijective
    (LinearMap.pi fun k ↦ map g (mapLinear (LinearMap.proj k : (∀ k, M k) →ₗ[R] M k))) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ (digitsEquiv _ hp).map_eq_zero_iff.1 ?_
    ext n j k
    simpa using congr(digitsEquiv (M k) hp $(congrFun hx k) n j)
  · intro y
    refine ⟨(digitsEquiv _ hp).symm fun n j k ↦ digitsEquiv (M k) hp (y k) n j, funext fun k ↦
      (digitsEquiv (M k) hp).injective ?_⟩
    ext n j
    simp

/-- **The product comparison.** For a family of polynomials with a monic cofinal chain, the
projections of `∏ k, M k` identify the limit for the product with the product of the limits,
linearly over the limit ring. The family of modules may be infinite. -/
noncomputable def piEquiv :
    PolyFamilyLimitModule g (PolynomialModule R (∀ k, M k)) ≃ₗ[PolyFamilyLimit g]
      ∀ k, PolyFamilyLimitModule g (PolynomialModule R (M k)) :=
  .ofBijective _ (pi_map_proj_bijective hp)

/-- The coordinate at `k` of the product comparison is the map induced by the projection to
`M k`. -/
@[simp]
theorem piEquiv_apply (x : PolyFamilyLimitModule g (PolynomialModule R (∀ k, M k))) (k : κ) :
    piEquiv hp x k = map g (mapLinear (LinearMap.proj k)) x := by
  rw [piEquiv, LinearEquiv.ofBijective_apply, LinearMap.pi_apply]

/-- The inverse of the product comparison sends a family `y` to the element with components
`y k`. -/
@[simp]
theorem map_proj_piEquiv_symm (y : ∀ k, PolyFamilyLimitModule g (PolynomialModule R (M k)))
    (k : κ) : map g (mapLinear (LinearMap.proj k)) ((piEquiv hp).symm y) = y k := by
  rw [← piEquiv_apply hp, LinearEquiv.apply_symm_apply]

/-- The product comparison is natural in the modules `M k`. -/
theorem piEquiv_map {M' : κ → Type*} [∀ k, AddCommGroup (M' k)] [∀ k, Module R (M' k)]
    (φ : ∀ k, M k →ₗ[R] M' k) (x : PolyFamilyLimitModule g (PolynomialModule R (∀ k, M k)))
    (k : κ) :
    piEquiv hp (map g (mapLinear (LinearMap.piMap φ)) x) k =
      map g (mapLinear (φ k)) (piEquiv hp x k) := by
  refine (digitsEquiv (M' k) hp).injective ?_
  ext n j
  simp

/-- The inverse of the product comparison sends the family concentrated at `k` with value `z` to the
image of `z` under the map induced by the inclusion of the factor `M k`. -/
@[simp]
theorem piEquiv_symm_single [DecidableEq κ] (k : κ)
    (z : PolyFamilyLimitModule g (PolynomialModule R (M k))) :
    (piEquiv hp).symm (Pi.single k z) = map g (mapLinear (LinearMap.single R M k)) z := by
  refine (LinearEquiv.symm_apply_eq _).2 (funext fun l ↦ (digitsEquiv (M l) hp).injective ?_)
  ext n j
  obtain rfl | hkl := eq_or_ne l k
  · simp
  · simp [hkl]

/-- The product comparison is continuous for the product topology. -/
@[fun_prop]
theorem continuous_piEquiv : Continuous (piEquiv (M := M) hp) :=
  continuous_pi fun k ↦ by
    simpa only [piEquiv_apply] using PolyFamilyLimitModule.continuous_map _

/-- If only finitely many of the modules `M k` are nonzero, the inverse of the product comparison is
continuous. -/
theorem continuous_piEquiv_symm (hM : {k | Nontrivial (M k)}.Finite) :
    Continuous (piEquiv (M := M) hp).symm := by
  classical
  have h (y : ∀ k, PolyFamilyLimitModule g (PolynomialModule R (M k))) : (piEquiv hp).symm y =
      ∑ k ∈ hM.toFinset, map g (mapLinear (LinearMap.single R M k)) (y k) := by
    simp only [← piEquiv_symm_single hp, ← map_sum]
    congr 1
    ext1 k
    rw [Finset.sum_apply, Finset.sum_pi_single, eq_comm, ite_eq_left_iff]
    intro hk
    have : Subsingleton (M k) := by simpa [not_nontrivial_iff_subsingleton] using hk
    exact (digitsEquiv (M k) hp).injective (Subsingleton.elim _ _)
  rw [funext h]
  exact continuous_finsetSum _ fun k _ ↦ (continuous_map _).comp (continuous_apply k)

/-- **Topology of the product comparison.** If some member of the chain has positive degree, the
inverse of the product comparison is continuous for the product topology exactly when only finitely
many of the modules `M k` are nonzero. -/
theorem continuous_piEquiv_symm_iff (hdeg : ∃ n, 0 < (p n).natDegree) :
    Continuous (piEquiv (M := M) hp).symm ↔ {k | Nontrivial (M k)}.Finite := by
  classical
  refine ⟨fun h ↦ ?_, continuous_piEquiv_symm hp⟩
  obtain ⟨n, hn⟩ := hdeg
  obtain ⟨i, hi⟩ := hp.exists_chain_dvd n
  have hU : {y | proj i ((piEquiv (M := M) hp).symm y) = 0} ∈ 𝓝 0 :=
    ((isOpen_ker_proj i).preimage h).mem_nhds (by simp)
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨I, hI, t, ht, hsub⟩ := hU
  refine hI.subset fun k (hk : Nontrivial (M k)) ↦ by_contra fun hkI ↦ ?_
  -- The family concentrated at `k ∉ I` with the constant vector `m ≠ 0` as its value lies in the
  -- neighborhood, so `m` vanishes modulo `p n`, which has positive degree.
  obtain ⟨m, hm⟩ := exists_ne (0 : M k)
  have hmem : Pi.single k (of g _ (single R 0 m)) ∈ I.pi t := fun l hl ↦ by
    rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hl hkI)]
    exact mem_of_mem_nhds (ht l)
  have h0 := hsub hmem
  rw [Set.mem_ofPred_eq, piEquiv_symm_single] at h0
  have h1 := congrArg (proj i) (map_proj_piEquiv_symm hp (Pi.single k (of g _ (single R 0 m))) k)
  rw [piEquiv_symm_single, proj_map, h0, _root_.map_zero, Pi.single_eq_same, proj_of] at h1
  have hmem' := Submodule.ideal_span_singleton_smul_le_of_dvd hi ⊤
    ((Submodule.Quotient.mk_eq_zero _).1 h1.symm)
  have hsingle := Submodule.disjoint_def.1 (isCompl_degreeLT_span_smul_top (hp.monic n)).disjoint _
    (single_mem_degreeLT hn m) ((Submodule.restrictScalars_mem R _ _).2 hmem')
  exact hm (by simpa using congr($(hsingle).coeff 0))

end Pi

/-! ### The comparison for direct sums -/

section DirectSum

variable [DecidableEq κ]

variable (g M) in
/-- **The direct sum comparison** `⨁ k, lim_i M k[q]/(g i)M k[q] → lim_i (⨁ k, M k)[q]/(g i)`,
induced by the inclusions of the summands. It is linear over the limit ring. -/
noncomputable def ofDirectSum :
    (⨁ k, PolyFamilyLimitModule g (PolynomialModule R (M k))) →ₗ[PolyFamilyLimit g]
      PolyFamilyLimitModule g (PolynomialModule R (⨁ k, M k)) :=
  DirectSum.toModule _ _ _ fun k ↦ map g (mapLinear (DirectSum.lof R κ M k))

/-- On the summand at `k`, the direct sum comparison is the map induced by the inclusion of
`M k`. -/
@[simp]
theorem ofDirectSum_lof (k : κ) (x : PolyFamilyLimitModule g (PolynomialModule R (M k))) :
    ofDirectSum g M (DirectSum.lof (PolyFamilyLimit g) κ
      (fun k ↦ PolyFamilyLimitModule g (PolynomialModule R (M k))) k x) =
      map g (mapLinear (DirectSum.lof R κ M k)) x := by
  rw [ofDirectSum, DirectSum.toModule_lof]

/-- The component at `k` of the image of `x` is the component of `x` at `k`. -/
@[simp]
theorem map_component_ofDirectSum
    (x : ⨁ k, PolyFamilyLimitModule g (PolynomialModule R (M k))) (k : κ) :
    map g (mapLinear (DirectSum.component R κ M k)) (ofDirectSum g M x) = x k := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of l z =>
    rw [← DirectSum.lof_eq_of (PolyFamilyLimit g), ofDirectSum_lof, ← LinearMap.comp_apply,
      ← map_comp, ← mapLinear_comp]
    obtain rfl | hkl := eq_or_ne l k
    · rw [DirectSum.component_comp_lof_same, mapLinear_id, map_id, LinearMap.id_apply,
        DirectSum.lof_apply]
    · rw [DirectSum.component_comp_lof, dite_eq_right hkl, mapLinear_zero,
        PolyFamilyLimitModule.map_zero, LinearMap.zero_apply, DirectSum.lof_eq_of,
        DirectSum.of_eq_of_ne _ _ _ hkl.symm]
  | add x y hx hy => simp only [map_add, hx, hy, DirectSum.add_apply]

/-- The direct sum comparison is natural in the modules `M k`. -/
@[simp]
theorem map_ofDirectSum {M' : κ → Type*} [∀ k, AddCommGroup (M' k)] [∀ k, Module R (M' k)]
    (φ : ∀ k, M k →ₗ[R] M' k)
    (x : ⨁ k, PolyFamilyLimitModule g (PolynomialModule R (M k))) :
    map g (mapLinear (DirectSum.lmap φ)) (ofDirectSum g M x) =
      ofDirectSum g M' (DirectSum.lmap (fun k ↦ map g (mapLinear (φ k))) x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of k z =>
    rw [← DirectSum.lof_eq_of (PolyFamilyLimit g), ofDirectSum_lof, DirectSum.lmap_lof,
      ofDirectSum_lof, ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← map_comp, ← map_comp,
      ← mapLinear_comp, ← mapLinear_comp]
    congr 3
    ext
    simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The direct sum comparison is injective. -/
theorem ofDirectSum_injective : Function.Injective (ofDirectSum g M) := fun x y h ↦
  DFinsupp.ext fun k ↦ by rw [← map_component_ofDirectSum, h, map_component_ofDirectSum]

omit [DecidableEq κ] in
/-- An element of the limit for a direct sum is determined by its components, for every family of
polynomials. -/
theorem ext_component {x y : PolyFamilyLimitModule g (PolynomialModule R (⨁ k, M k))}
    (h : ∀ k, map g (mapLinear (DirectSum.component R κ M k)) x =
      map g (mapLinear (DirectSum.component R κ M k)) y) : x = y := by
  classical
  refine ext fun i ↦ ?_
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ (proj i x)
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (proj i y)
  rw [← hv, ← hw, Submodule.Quotient.eq]
  -- Every component of the difference `v - w` of representatives is a multiple of `g i`.
  obtain ⟨s, hs⟩ := exists_sum_map_lof_comp_component_eq (v - w)
  rw [← hs]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [← mapLinear_apply, mapLinear_comp, LinearMap.comp_apply]
  refine Submodule.smul_top_le_comap_smul_top _ _ ?_
  have hk := congrArg (proj i) (h k)
  rwa [proj_map, proj_map, ← hv, ← hw, Submodule.mapQ_apply, Submodule.mapQ_apply,
    Submodule.Quotient.eq, ← _root_.map_sub] at hk

/-- **The image of the direct sum comparison** consists of the elements with only finitely many
nonzero components. -/
theorem mem_range_ofDirectSum_iff
    {y : PolyFamilyLimitModule g (PolynomialModule R (⨁ k, M k))} :
    y ∈ LinearMap.range (ofDirectSum g M) ↔
      {k | map g (mapLinear (DirectSum.component R κ M k)) y ≠ 0}.Finite := by
  constructor
  · rintro ⟨x, rfl⟩
    simpa using DFinsupp.finite_support x
  · intro h
    refine ⟨DirectSum.mk (fun k ↦ PolyFamilyLimitModule g (PolynomialModule R (M k))) h.toFinset
      fun k ↦ map g (mapLinear (DirectSum.component R κ M k)) y, ext_component fun k ↦ ?_⟩
    rw [map_component_ofDirectSum]
    by_cases hk : k ∈ h.toFinset
    · exact DirectSum.mk_apply_of_mem hk
    · rw [DirectSum.mk_apply_of_notMem hk, eq_comm]
      simpa using hk

/-- The direct sum comparison is bijective for a finite family of modules. -/
theorem ofDirectSum_bijective [Finite κ] : Function.Bijective (ofDirectSum g M) :=
  ⟨ofDirectSum_injective, LinearMap.range_eq_top.1 <| Submodule.eq_top_iff'.2 fun _ ↦
    mem_range_ofDirectSum_iff.2 (Set.toFinite _)⟩

end DirectSum

end TauCeti.PolyFamilyLimitModule
