/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import TauCeti.Topology.Algebra.Module.LinearTopology.ShriekTensorCompletion.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# Completed base change of module-valued Laurent series

Let `S` be a commutative algebra over a commutative ring `R` and `V` an `R`-module. Taking the
coefficients in `S ⊗[R] V` gives an `S`-linear map `S ⊗[R] V((t)) → (S ⊗[R] V)((t))`,
`s ⊗ ∑ vₙ tⁿ ↦ ∑ (s ⊗ vₙ) tⁿ`. It need not be bijective, but it is dense and induces the topology of
the source: the preimage of the lattice `U_a(S ⊗[R] V)` of series vanishing below `a` is the image
of `S ⊗[R] U_a(V)`. Hence for discrete `S` it extends to an isomorphism from the completed base
change:

`S ⊗^! V((t)) ≃ (S ⊗[R] V)((t))`.

This is a change of the ring of coefficients. The extension of scalars from coefficients to
Laurent series, `R((t)) ⊗[R] V → V((t))`, is `HahnModule.tensorProductToHahnModule`.

No assumption on `V` is needed. For `V` finite projective, `V((t))` is a Tate module over `R`, and
this describes its base change.

## Main definitions

* `TauCeti.HahnModule.ofTensorProduct R S V`: the map `S ⊗[R] V((t)) → (S ⊗[R] V)((t))`.
* `TauCeti.HahnModule.baseChangeEquiv R S V`: the isomorphism `S ⊗^! V((t)) ≃ (S ⊗[R] V)((t))`.

## Main results

* `TauCeti.HahnModule.comap_ofTensorProduct_lattice`: the preimage of a lattice.
* `TauCeti.HahnModule.baseChangeEquiv_baseChange_hahnModuleMap`: naturality in `V`.
* `TauCeti.HahnModule.baseChangeEquiv_baseChange_smul`: the base change of multiplication by a
  Laurent series `f` over `R` is multiplication by the image of `f` over `S`.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*, §3.
-/

public section

noncomputable section

open Filter Topology TensorProduct UniformSpace HahnSeries _root_.HahnModule
open scoped LaurentSeries

namespace TauCeti.HahnModule

open ShriekTensorCompletion

variable (R S V : Type*) [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup V] [Module R V]

/-- The `S`-linear map `S ⊗[R] V((t)) → (S ⊗[R] V)((t))`, `s ⊗ ∑ vₙ tⁿ ↦ ∑ (s ⊗ vₙ) tⁿ`. -/
def ofTensorProduct : S ⊗[R] HahnModule ℤ R V →ₗ[S] HahnModule ℤ S (S ⊗[R] V) :=
  (ofLinearEquiv S).toLinearMap ∘ₗ ((ofLinearEquiv R).symm.toLinearMap ∘ₗ
    (TensorProduct.mk R S V 1).hahnModuleMap.toLinearMap).liftBaseChange S

variable {R S V}

@[simp]
theorem coeff_ofTensorProduct_tmul (s : S) (x : HahnModule ℤ R V) (n : ℤ) :
    ((of S).symm (ofTensorProduct R S V (s ⊗ₜ[R] x))).coeff n = s ⊗ₜ ((of R).symm x).coeff n := by
  simp [ofTensorProduct, smul_tmul']

@[simp]
theorem ofTensorProduct_tmul_single (s : S) (n : ℤ) (v : V) :
    ofTensorProduct R S V (s ⊗ₜ[R] of R (single n v)) = of S (single n (s ⊗ₜ[R] v)) := by
  ext m
  by_cases h : m = n <;> simp [h]

/-- The map `ofTensorProduct` is semilinear for the actions of Laurent series over `R` and over
`S`. -/
theorem ofTensorProduct_tmul_smul (s : S) (f : R⸨X⸩) (x : HahnModule ℤ R V) :
    ofTensorProduct R S V (s ⊗ₜ[R] (f • x)) =
      mapRingHom (algebraMap R S) f • ofTensorProduct R S V (s ⊗ₜ[R] x) := by
  ext n
  have hf : (mapRingHom (algebraMap R S) f).support ⊆ f.support :=
    fun i hi h ↦ hi (by simp [h])
  have hx : ((of S).symm (ofTensorProduct R S V (s ⊗ₜ[R] x))).support ⊆ ((of R).symm x).support :=
    fun m hm h ↦ hm (by simp [h])
  rw [coeff_ofTensorProduct_tmul, _root_.HahnModule.coeff_smul, _root_.HahnModule.coeff_smul,
    tmul_sum]
  refine ((Finset.sum_subset (fun ij hij ↦ ?_) fun ij hij hij' ↦ ?_).trans
    (Finset.sum_congr rfl fun ij _ ↦ ?_)).symm
  · rw [Finset.mem_vaddAntidiagonal] at hij ⊢
    exact ⟨hf hij.1, hx hij.2.1, hij.2.2⟩
  · contrapose! hij'
    rw [Finset.mem_vaddAntidiagonal] at hij ⊢
    exact ⟨left_ne_zero_of_smul hij', right_ne_zero_of_smul hij', hij.2.2⟩
  · simp [smul_tmul', Algebra.smul_def]

variable (R V) in
/-- The monomial map `v ↦ v tⁿ` as a linear map to `V((t))`. -/
private def monomial (n : ℤ) : V →ₗ[R] HahnModule ℤ R V :=
  (ofLinearEquiv R).toLinearMap ∘ₗ single.linearMap n

private theorem monomial_apply (n : ℤ) (v : V) : monomial R V n v = of R (single n v) := by
  simp only [monomial, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ofLinearEquiv_apply]
  -- The linear map `HahnSeries.single.linearMap n` is by definition given by `HahnSeries.single n`.
  rfl

/-- Modulo the image of `S ⊗ U_a(V)`, an element of `S ⊗ V((t))` is determined by finitely many
coefficients of its image in `(S ⊗ V)((t))`. -/
private theorem exists_forall_sub_sum_mem (a : ℤ) (z : S ⊗[R] HahnModule ℤ R V) :
    ∃ b : ℤ, ∀ c ≤ b, z - ∑ n ∈ Finset.Ico c a, (monomial R V n).lTensor S
        (((of S).symm (ofTensorProduct R S V z)).coeff n) ∈
      LinearMap.ker (TensorProduct.map (⊥ : Submodule R S).mkQ (lattice R V a).mkQ) := by
  induction z with
  | tmul s x =>
    refine ⟨((of R).symm x).order, fun c hc ↦ ?_⟩
    have hx : x - ∑ n ∈ Finset.Ico c a, of R (single n (((of R).symm x).coeff n)) ∈
        lattice R V a := by
      have h := LaurentSeries.sub_sum_single_mem_lattice (R := R)
        (LaurentSeries.mem_lattice_iff.2 fun n hn ↦ coeff_eq_zero_of_lt_order (hn.trans_le hc)) a
      refine (mem_lattice_iff R V).2 fun n hn ↦ ?_
      simpa [← ofLinearEquiv_apply, ← ofLinearEquiv_symm_apply] using
        LaurentSeries.mem_lattice_iff.1 h n hn
    simp only [coeff_ofTensorProduct_tmul, LinearMap.lTensor_tmul, monomial_apply, ← tmul_sum,
      ← tmul_sub]
    rw [LinearMap.mem_ker, map_tmul, Submodule.mkQ_apply (lattice R V a),
      (Submodule.Quotient.mk_eq_zero _).2 hx, tmul_zero]
  | add x y hx hy =>
    obtain ⟨b, hb⟩ := hx
    obtain ⟨b', hb'⟩ := hy
    refine ⟨min b b', fun c hc ↦ ?_⟩
    convert add_mem (hb c (hc.trans (min_le_left _ _))) (hb' c (hc.trans (min_le_right _ _)))
      using 1
    simp only [map_add, of_symm_add, coeff_add, Finset.sum_add_distrib]
    abel

/-- The preimage of the lattice `U_a(S ⊗[R] V)` in `S ⊗[R] V((t))` is the kernel of the map to
`(S / 0) ⊗[R] (V((t)) / U_a(V))`, that is, the image of `S ⊗[R] U_a(V)`. -/
theorem comap_ofTensorProduct_lattice (a : ℤ) :
    ((lattice S (S ⊗[R] V) a).comap (ofTensorProduct R S V)).restrictScalars R =
      LinearMap.ker (TensorProduct.map (⊥ : Submodule R S).mkQ (lattice R V a).mkQ) := by
  refine le_antisymm (fun z hz ↦ ?_) (TensorProduct.ker_map_mkQ_le_iff.2 ⟨?_, fun s x hx ↦ ?_⟩)
  · obtain ⟨b, hb⟩ := exists_forall_sub_sum_mem a z
    have := hb b le_rfl
    rwa [Finset.sum_eq_zero fun n hn ↦ ?_, sub_zero] at this
    rw [(mem_lattice_iff S _).1 hz n (Finset.mem_Ico.1 hn).2, map_zero]
  · rintro _ rfl x
    simp
  · refine (mem_lattice_iff S _).2 fun n hn ↦ ?_
    simp [(mem_lattice_iff R V).1 hx n hn]

/-- The range of `S ⊗[R] V((t)) → (S ⊗[R] V)((t))` is dense. -/
theorem denseRange_ofTensorProduct : DenseRange (ofTensorProduct R S V) := by
  refine (dense_span_single S (S ⊗[R] V)).mono (Submodule.span_le
    (p := LinearMap.range (ofTensorProduct R S V)).2 ?_)
  rintro _ ⟨⟨n, w⟩, rfl⟩
  refine ⟨(monomial R V n).lTensor S w, ?_⟩
  induction w with
  | tmul s v => simp [monomial_apply]
  | add x y hx hy => simp_all

section Topology

open scoped ShriekTensorCompletion

variable [TopologicalSpace S] [DiscreteTopology S]

/-- For discrete `S`, the topology of `S ⊗[R] V((t))` is induced from `(S ⊗[R] V)((t))`. -/
theorem isInducing_ofTensorProduct : IsInducing (ofTensorProduct R S V) := by
  refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.2 ?_
  refine HasBasis.eq_of_same_basis (p := fun _ : ℤ ↦ True)
    (s := fun a ↦ ofTensorProduct R S V ⁻¹' lattice S (S ⊗[R] V) a) ?_ ?_
  · refine (hasBasis_nhds_zero_tensorProduct R S (HahnModule ℤ R V)).to_hasBasis
      (fun ⟨U, T⟩ ⟨_, hT⟩ ↦ ?_) fun a _ ↦ ⟨(⊥, lattice R V a),
        ⟨isOpen_discrete _, isOpen_lattice R V a⟩, (comap_ofTensorProduct_lattice a).ge⟩
    obtain ⟨a, -, ha⟩ := (hasBasis_nhds_zero_lattice R V).mem_iff.1 (hT.mem_nhds T.zero_mem)
    exact ⟨a, trivial, (comap_ofTensorProduct_lattice a).le.trans
      (TensorProduct.ker_map_mkQ_mono bot_le ha)⟩
  · simpa using (hasBasis_nhds_zero_lattice S (S ⊗[R] V)).comap (ofTensorProduct R S V)

variable (R S V) in
/-- For discrete `S`, the completed base change of `V((t))` is `(S ⊗[R] V)((t))`. -/
def baseChangeEquiv :
    ShriekTensorCompletion R S (HahnModule ℤ R V) ≃L[S] HahnModule ℤ S (S ⊗[R] V) :=
  have := IsLinearTopology.continuousConstSMul S (HahnModule ℤ S (S ⊗[R] V))
  baseChangeEquivOfIsDenseInducing (N := HahnModule ℤ S (S ⊗[R] V)) S (ofTensorProduct R S V)
    ⟨isInducing_ofTensorProduct, denseRange_ofTensorProduct⟩

@[simp]
theorem baseChangeEquiv_coe (z : S ⊗[R] HahnModule ℤ R V) :
    baseChangeEquiv R S V z = ofTensorProduct R S V z :=
  have := IsLinearTopology.continuousConstSMul S (HahnModule ℤ S (S ⊗[R] V))
  baseChangeEquivOfIsDenseInducing_coe S _ _ z

@[simp]
theorem baseChangeEquiv_symm_single (n : ℤ) (s : S) (v : V) :
    (baseChangeEquiv R S V).symm (of S (single n (s ⊗ₜ[R] v))) =
      (s ⊗ₜ[R] of R (single n v) : S ⊗[R] HahnModule ℤ R V) := by
  simp [ContinuousLinearEquiv.symm_apply_eq]

/-- The isomorphism `S ⊗^! V((t)) ≃ (S ⊗[R] V)((t))` is natural in `V`. -/
theorem baseChangeEquiv_baseChange_hahnModuleMap {W : Type*} [AddCommGroup W] [Module R W]
    (u : V →ₗ[R] W) (x : ShriekTensorCompletion R S (HahnModule ℤ R V)) :
    baseChangeEquiv R S W (baseChange S u.hahnModuleMap x) =
      (u.baseChange S).hahnModuleMap (baseChangeEquiv R S V x) := by
  have h : (baseChangeEquiv R S W).toContinuousLinearMap ∘L baseChange S u.hahnModuleMap =
      (u.baseChange S).hahnModuleMap ∘L (baseChangeEquiv R S V).toContinuousLinearMap := by
    ext x n
    simp
  exact DFunLike.congr_fun h x

/-- The completed base change of multiplication by a Laurent series `f` over `R` is multiplication
by the image of `f` in the Laurent series over `S`. -/
theorem baseChangeEquiv_baseChange_smul (f : R⸨X⸩)
    (x : ShriekTensorCompletion R S (HahnModule ℤ R V)) :
    baseChangeEquiv R S V (baseChange S (f • .id R (HahnModule ℤ R V)) x) =
      mapRingHom (algebraMap R S) f • baseChangeEquiv R S V x := by
  have h : (baseChangeEquiv R S V).toContinuousLinearMap ∘L
        baseChange S (f • .id R (HahnModule ℤ R V)) =
      (mapRingHom (algebraMap R S) f • .id S _) ∘L
        (baseChangeEquiv R S V).toContinuousLinearMap := by
    ext x n
    simp [ofTensorProduct_tmul_smul]
  exact DFunLike.congr_fun h x

end Topology

end TauCeti.HahnModule
