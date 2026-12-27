/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Valuation.Ramification.Idx
public import TauCeti.RingTheory.Valuation.ValuationIndependent
public import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.Trace.Basic
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.Valuation.Approximation
import TauCeti.RingTheory.Valuation.Center
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import TauCeti.RingTheory.Valuation.Surjective
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Valuation bases under immediate extensions

An extension `F / K` of valued fields is *immediate* when it changes neither the value group nor
the residue field: the ramification index `e = [Γ_F : Γ_K]` is `1` and the residue field map
`k_K → k_F` is surjective. Equivalently, every nonzero `c ∈ F` is approximated by some `a ∈ K`
better than to its own size: `vF (c - a) < vF c`, in additive notation `v(c - a) > v(c)`. Choose
`a₁ ∈ K` with the value of `c`, then `a₂ ∈ K` with the residue of the unit `c / a₁`, and put
`a = a₁ a₂`; conversely, an approximation `a` of `c` has the value of `c`, and of a unit `c` also
its residue.

The approximation property is what valuation independence needs. Let `b` be a family in a common
valued extension `Ω` that is valuation independent over `K`: every combination `∑ aᵢ bᵢ` with
`aᵢ ∈ K` has the largest value of its terms. Then `b` stays valuation independent over `F`
(`Valuation.ValuationIndependent.extendScalars`). In a combination `∑ cᵢ bᵢ` with `cᵢ ∈ F`,
approximate the coefficients of the terms of largest value `M` by elements `aᵢ ∈ K` and drop the
others: the combination `∑ aᵢ bᵢ` has value `M`, and the difference has value less than `M`.

For intermediate fields `F` and `L` of `Ω / K`, a valuation basis `b` of `L / K` therefore remains
linearly independent over `F`, so `F` and `L` are linearly disjoint over `K`. When `L / K` is
algebraic, `b` spans the compositum `F(L)` over `F`, and so is a valuation basis of `F(L) / F`.
These statements are the input of the base change of defectless extensions along immediate
extensions.

The completion of a discretely valued field `K` is an immediate extension, since `K` is dense in it.
So is a finite Galois extension `L / K` of discretely valued fields with trivial decomposition
group: given `c ∈ L`, weak approximation provides an `x ∈ L` close to `c` for the valuation of `L`
and small for its other conjugates, and then the trace of `x` is close to `c`.

## Main results

* `Valuation.HasExtension.ramificationIdx_eq_one_and_surjective_algebraMap_residueField_iff`: an
  extension of valued fields is immediate exactly when every nonzero element is approximated by
  an element of the base, with `Valuation.HasExtension.exists_map_sub_lt` the forward direction.
* `Valuation.exists_isAdicComplete_immediate`: a normalized discrete valuation has an immediate
  extension to a complete field.
* `Valuation.eq_of_isEquiv_comap_of_decompositionGroup_eq_bot`: the conjugates of a valuation with
  trivial decomposition group are pairwise inequivalent.
* `Valuation.HasExtension.ramificationIdx_eq_one_and_surjective_of_decompositionGroup_eq_bot`: a
  finite Galois extension with trivial decomposition group is immediate.
* `Valuation.ValuationIndependent.extendScalars_of_ramificationIdx_eq_one`: valuation independence
  over `K` implies valuation independence over an immediate extension `F` of `K`.
* `Valuation.ValuationIndependent.linearDisjoint`: an intermediate field `F` of `Ω / K` with the
  approximation property is linearly disjoint from every intermediate field `L` with a valuation
  basis.
* `Valuation.ValuationIndependent.exists_basis_adjoin`: for such `F` and algebraic `L`, a
  valuation basis of `L / K` is a valuation basis of the compositum `F(L) / F`.

## References

* I. Kaplansky, *Maximal fields with valuations*, Duke Math. J. 9 (1942), 303–321, for immediate
  extensions and the approximation of their elements by elements of the base.
* F.-V. Kuhlmann, *A classification of Artin–Schreier defect extensions and characterizations of
  defectless fields*, Illinois J. Math. 54 (2010), 397–448, Lemma 2.5 (numbering of
  arXiv:1003.5639v1), for the linear disjointness of immediate and defectless extensions.
-/

public section

open IsLocalRing

namespace Valuation

section HasExtension

variable {K F Γ₀ Γ₁ : Type*} [Field K] [Field F] [Algebra K F]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]
  (vK : Valuation K Γ₀) {vF : Valuation F Γ₁} [vK.HasExtension vF]

local notation "K₀" => vK.valuationSubring
local notation "F₀" => vF.valuationSubring

namespace HasExtension

/-- **Elements of an immediate extension are approximated by the base.** If `vF` extends `vK`
with ramification index `1` and surjective residue field map, then every nonzero `c ∈ F` has an
`a ∈ K` with `vF (c - a) < vF c`; additively, `v(c - a) > v(c)`. -/
theorem exists_map_sub_lt (hram : vF.ramificationIdx K = 1)
    (hres : Function.Surjective (algebraMap (ResidueField K₀) (ResidueField F₀))) {c : F}
    (hc : c ≠ 0) : ∃ a : K, vF (c - algebraMap K F a) < vF c := by
  -- The value of `c` is the value of some `a₁ ∈ K`.
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : K, vF (algebraMap K F a₁) = vF c := by
    have hmem : Units.mk0 (vF c) (vF.ne_zero_iff.2 hc) ∈
        (vF.comap (algebraMap K F)).valueGroup := by
      rw [(ramificationIdx_eq_one_iff vF).1 hram]
      exact MonoidWithZeroHom.mem_valueGroup _ ⟨c, rfl⟩
    obtain ⟨a₁, ha₁⟩ := MonoidWithZeroHom.mem_valueGroup_iff.1 hmem
    exact ⟨a₁, by simpa using ha₁⟩
  have hv0 : vF (algebraMap K F a₁) ≠ 0 := ha₁ ▸ vF.ne_zero_iff.2 hc
  -- The unit `c / a₁` has the residue of some `a₂ ∈ K₀`.
  set u := c * (algebraMap K F a₁)⁻¹ with hu
  have hu1 : vF u = 1 := by rw [hu, map_mul, map_inv₀, ha₁, mul_inv_cancel₀ (vF.ne_zero_iff.2 hc)]
  obtain ⟨r, hr⟩ := hres (residue F₀ ⟨u, (vF.mem_valuationSubring_iff u).2 hu1.le⟩)
  obtain ⟨a₂, rfl⟩ := residue_surjective r
  rw [algebraMap_residue_eq_residue_algebraMap] at hr
  have hlt : vF (u - algebraMap K F a₂) < 1 := by
    simpa [coe_algebraMap_valuationSubring_eq] using
      vF.residue_eq_residue_iff_sub_lt_one.1 hr.symm
  -- Then `a = a₁ a₂` approximates `c`.
  refine ⟨a₁ * a₂, ?_⟩
  have hc' : c - algebraMap K F (a₁ * a₂) = algebraMap K F a₁ * (u - algebraMap K F a₂) := by
    rw [hu, map_mul, mul_sub, mul_left_comm, mul_inv_cancel₀ (vF.ne_zero_iff.1 hv0), mul_one]
  rw [hc', map_mul, ← ha₁]
  exact mul_lt_of_lt_one_right (pos_iff_ne_zero.2 hv0) hlt

/-- **Approximation forces a surjective residue field map.** If every nonzero `c ∈ F` is
approximated by some `a ∈ K` with `vF (c - a) < vF c`, then every residue of `F` is the residue
of an element of the valuation ring of `K`. -/
theorem surjective_algebraMap_residueField_of_forall_exists_map_sub_lt
    (h : ∀ c : F, c ≠ 0 → ∃ a : K, vF (c - algebraMap K F a) < vF c) :
    Function.Surjective (algebraMap (ResidueField K₀) (ResidueField F₀)) := by
  intro r
  obtain ⟨y, rfl⟩ := residue_surjective r
  rcases eq_or_ne (y : F) 0 with hy | hy
  · refine ⟨0, ?_⟩
    rw [map_zero, eq_comm, residue_eq_zero_iff, show y = 0 from Subtype.ext hy]
    exact zero_mem _
  -- An approximation `a` of `y` lies in `K₀` and has the residue of `y`.
  obtain ⟨a, ha⟩ := h y hy
  have hva : vF (algebraMap K F a) = vF y := vF.map_eq_of_sub_lt (by rwa [vF.map_sub_swap])
  have haK : a ∈ K₀ := by
    rw [mem_valuationSubring_iff, ← val_map_le_one_iff vK vF, hva]
    exact y.property
  refine ⟨residue K₀ ⟨a, haK⟩, ?_⟩
  rw [algebraMap_residue_eq_residue_algebraMap, eq_comm, vF.residue_eq_residue_iff_sub_lt_one]
  simpa [coe_algebraMap_valuationSubring_eq] using ha.trans_le y.property

/-- **Immediate extensions are those approximated by the base.** An extension `vF` of `vK` has
ramification index `[Γ_F : Γ_K] = 1` and surjective residue field map `k_K → k_F` exactly when
every nonzero `c ∈ F` has an `a ∈ K` with `vF (c - a) < vF c`; additively, `v(c - a) > v(c)`. -/
theorem ramificationIdx_eq_one_and_surjective_algebraMap_residueField_iff :
    vF.ramificationIdx K = 1 ∧
        Function.Surjective (algebraMap (ResidueField K₀) (ResidueField F₀)) ↔
      ∀ c : F, c ≠ 0 → ∃ a : K, vF (c - algebraMap K F a) < vF c :=
  ⟨fun ⟨hram, hres⟩ _ hc ↦ exists_map_sub_lt vK hram hres hc, fun h ↦
    ⟨ramificationIdx_eq_one_of_forall_exists_map_sub_lt fun c hc ↦ h c (vF.ne_zero_iff.1 hc),
      surjective_algebraMap_residueField_of_forall_exists_map_sub_lt vK h⟩⟩

end HasExtension

/-- **Valuation independence persists under immediate extensions.** Let `vF` extend `vK` with
ramification index `1` and surjective residue field map, and let `w` on a `F`-algebra `Ω` extend
`vF`. Then every family in `Ω` valuation independent over `K` is valuation independent
over `F`. -/
theorem ValuationIndependent.extendScalars_of_ramificationIdx_eq_one {Ω Γ : Type*} [Ring Ω]
    [Algebra F Ω] [Algebra K Ω] [IsScalarTower K F Ω] [LinearOrderedCommMonoidWithZero Γ]
    {w : Valuation Ω Γ} [vF.HasExtension w] {ι : Type*} {b : ι → Ω}
    (h : w.ValuationIndependent K b) (hram : vF.ramificationIdx K = 1)
    (hres : Function.Surjective (algebraMap (ResidueField K₀) (ResidueField F₀))) :
    w.ValuationIndependent F b := by
  refine h.extendScalars fun c hc ↦ ?_
  obtain ⟨a, ha⟩ := HasExtension.exists_map_sub_lt vK hram hres (c := c)
    (by rintro rfl; simp at hc)
  refine ⟨a, ?_⟩
  rw [IsScalarTower.algebraMap_apply K F Ω, ← _root_.map_sub, HasExtension.val_map_lt_iff vF w]
  exact ha

end HasExtension

section IntermediateField

variable {K Ω Γ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommMonoidWithZero Γ]
  {w : Valuation Ω Γ} {F L : IntermediateField K Ω} {ι : Type*}

/-- **A field with the approximation property is linearly disjoint from fields with a valuation
basis.** Let `F` and `L` be intermediate fields of `Ω / K` and `w` a valuation on `Ω`. If every
nonzero `c ∈ F` has an `a ∈ K` with `w (c - a) < w c`, as for `F / K` immediate, and `L` has a
`K`-basis `b` valuation independent for `w`, then `F` and `L` are linearly disjoint over `K`. -/
theorem ValuationIndependent.linearDisjoint (b : Module.Basis ι K L)
    (hb : w.ValuationIndependent K fun i ↦ (b i : Ω))
    (happrox : ∀ c : F, c ≠ 0 → ∃ a : K, w ((c : Ω) - algebraMap K Ω a) < w c) :
    F.LinearDisjoint L := by
  -- The strict inequality for `c = 1` makes `Γ` nontrivial.
  have : Nontrivial Γ := let ⟨_, h⟩ := happrox 1 one_ne_zero; nontrivial_of_lt _ _ h
  refine IntermediateField.LinearDisjoint.of_basis_right b ?_
  refine (hb.extendScalars (F := F) fun c hc ↦ happrox c ?_).linearIndependent fun i ↦ ?_
  · rintro rfl; simp at hc
  · simpa using b.ne_zero i

/-- **A valuation basis stays a valuation basis over an immediate extension.** Let `F` and `L` be
intermediate fields of `Ω / K`, with `L / K` algebraic, and `w` a valuation on `Ω`. If every
nonzero `c ∈ F` has an `a ∈ K` with `w (c - a) < w c`, as for `F / K` immediate, then a `K`-basis
`b` of `L` valuation independent for `w` is also an `F`-basis of the compositum `F(L)`, still
valuation independent for `w`. -/
theorem ValuationIndependent.exists_basis_adjoin [Algebra.IsAlgebraic K L]
    (b : Module.Basis ι K L) (hb : w.ValuationIndependent K fun i ↦ (b i : Ω))
    (happrox : ∀ c : F, c ≠ 0 → ∃ a : K, w ((c : Ω) - algebraMap K Ω a) < w c) :
    ∃ b' : Module.Basis ι F (IntermediateField.adjoin F (L : Set Ω)),
      (∀ i, (b' i : Ω) = b i) ∧ w.ValuationIndependent F fun i ↦ (b' i : Ω) := by
  -- The strict inequality for `c = 1` makes `Γ` nontrivial.
  have : Nontrivial Γ := let ⟨_, h⟩ := happrox 1 one_ne_zero; nontrivial_of_lt _ _ h
  have hF : w.ValuationIndependent F fun i ↦ (b i : Ω) :=
    hb.extendScalars fun c hc ↦ happrox c (by rintro rfl; simp at hc)
  -- As `L / K` is algebraic, `F(L)` is the `F`-algebra generated by `L`, spanned by `b`.
  have hsp : Submodule.span F (Set.range fun i ↦ (b i : Ω)) =
      Subalgebra.toSubmodule (IntermediateField.adjoin F (L : Set Ω)).toSubalgebra := by
    rw [IntermediateField.adjoin_intermediateField_toSubalgebra_of_isAlgebraic_right F L]
    exact (L.toSubalgebra.adjoin_eq_span_basis F b).symm
  have hli := hF.linearIndependent fun i ↦ by simpa using b.ne_zero i
  let b' : Module.Basis ι F (IntermediateField.adjoin F (L : Set Ω)) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hsp)
  have hb' (i : ι) : (b' i : Ω) = b i := Module.Basis.coe_span_apply hli i
  exact ⟨b', hb', by simpa only [hb'] using hF⟩

end IntermediateField

section DecompositionGroup

open scoped Pointwise WithZero

/-- If the valuation ring of `w` has trivial decomposition group, then the conjugates `w ∘ σ` are
pairwise inequivalent. -/
theorem eq_of_isEquiv_comap_of_decompositionGroup_eq_bot {K L Γ₀ : Type*} [Field K] [Field L]
    [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation L Γ₀}
    (h : w.valuationSubring.decompositionGroup Gal(L/K) = ⊥) {σ τ : Gal(L/K)}
    (he : (w.comap (σ : L →+* L)).IsEquiv (w.comap (τ : L →+* L))) : σ = τ := by
  have hmem : τ * σ⁻¹ ∈ w.valuationSubring.decompositionGroup Gal(L/K) :=
    (ValuationSubring.mem_decompositionGroup_iff_forall ..).2 fun y ↦ by
      simpa using (he.le_one_iff_le_one (x := σ⁻¹ y)).symm
  rw [h, Subgroup.mem_bot, mul_inv_eq_one] at hmem
  exact hmem.symm

/-- **A finite Galois extension with trivial decomposition group is immediate.** Let `L / K` be
finite Galois and let `w` be a `ℤᵐ⁰`-valued valuation of `L` whose valuation ring is fixed by no
automorphism of `L / K` other than the identity. Then `e = f = 1`. -/
theorem HasExtension.ramificationIdx_eq_one_and_surjective_of_decompositionGroup_eq_bot
    {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) (w : Valuation L ℤᵐ⁰) [v.HasExtension w] [FiniteDimensional K L]
    [IsGalois K L] (h : w.valuationSubring.decompositionGroup Gal(L/K) = ⊥) :
    w.ramificationIdx K = 1 ∧ Function.Surjective
      (algebraMap (ResidueField v.valuationSubring) (ResidueField w.valuationSubring)) := by
  classical
  refine (ramificationIdx_eq_one_and_surjective_algebraMap_residueField_iff v).2
    fun c hc ↦ ?_
  by_cases hw : w.IsNontrivial
  swap
  · -- If `w` is trivial, then so is the Galois group, and `c ∈ K`.
    have h1 (x : L) (hx : x ≠ 0) : w x = 1 := by
      by_contra hx1
      exact hw ⟨x, w.ne_zero_iff.2 hx, hx1⟩
    obtain ⟨a, ha⟩ := (IsGalois.mem_bot_iff_fixed (F := K) c).2 fun σ ↦ by
      rw [eq_of_isEquiv_comap_of_decompositionGroup_eq_bot h (σ := σ) (τ := 1)
        (.of_eq (Valuation.ext fun y ↦ ?_)), AlgEquiv.one_apply]
      by_cases hy : y = 0 <;> simp [hy, h1]
    exact ⟨a, by simpa [show algebraMap K L a = c from ha] using w.pos_iff.2 hc⟩
  let u (σ : Gal(L/K)) : Valuation L ℤᵐ⁰ := w.comap (σ : L →+* L)
  have hu : Pairwise fun σ τ ↦ ¬ (u σ).IsEquiv (u τ) := fun σ τ hστ he ↦
    hστ (eq_of_isEquiv_comap_of_decompositionGroup_eq_bot h he)
  have hnt (σ : Gal(L/K)) : (u σ).IsNontrivial := by
    obtain ⟨x, hx0, hx1⟩ := IsNontrivial.exists_val_nontrivial (v := w)
    exact ⟨σ.symm x, by simpa [u] using hx0, by simpa [u] using hx1⟩
  -- Let `x` be close to `a_1 = c` for `w` and to `a_σ = 0` for `w ∘ σ` if `σ ≠ 1`.
  obtain ⟨x, hx⟩ := exists_forall_sub_lt u hnt hu (Pi.single 1 c) (fun _ ↦ w c)
    fun _ ↦ w.ne_zero_iff.2 hc
  refine ⟨Algebra.trace K L x, ?_⟩
  -- As `σ a_σ = 0` for `σ ≠ 1`, the difference `c - Tr x` is the sum of the `σ (a_σ - x)`.
  have hsum : c - algebraMap K L (Algebra.trace K L x) =
      ∑ σ : Gal(L/K), σ (Pi.single (M := fun _ ↦ L) 1 c σ - x) := by
    simp [trace_eq_sum_automorphisms, Finset.sum_sub_distrib, Pi.single_apply, apply_ite]
  rw [hsum]
  refine map_sum_lt _ (w.ne_zero_iff.2 hc) fun σ _ ↦ ?_
  rw [_root_.map_sub, Valuation.map_sub_swap, ← _root_.map_sub]
  exact hx σ -- `u σ` is `w ∘ σ` by definition

end DecompositionGroup

section Completion

open IsDedekindDomain

open scoped WithZero

universe u

/-- **The completion is an immediate extension.** For a surjective valuation `v : K → ℤᵐ⁰` there
are an extension `K'` of `K` and a surjective valuation `v' : K' → ℤᵐ⁰` extending `v` such that
`K'` is complete and `K' / K` is immediate: the ramification index is `1` and the residue field map
is surjective. -/
theorem exists_isAdicComplete_immediate {K : Type u} [Field K] (v : Valuation K ℤᵐ⁰)
    (hv : Function.Surjective v) :
    ∃ (K' : Type u) (_ : Field K') (_ : Algebra K K') (v' : Valuation K' ℤᵐ⁰)
      (_ : v.HasExtension v'), Function.Surjective v' ∧
      IsAdicComplete (maximalIdeal v'.valuationSubring) v'.valuationSubring ∧
      v'.ramificationIdx K = 1 ∧ Function.Surjective
        (algebraMap (ResidueField v.valuationSubring) (ResidueField v'.valuationSubring)) := by
  have := valuationSubring_isDiscreteValuationRing_of_surjective v hv
  have := isNontrivial_of_surjective hv
  let P := heightOneSpectrum v.valuationSubring v fun a ↦ a.property
  have hP : P.valuation K = v := valuation_heightOneSpectrum hv _
  have hval (x : K) : Valued.v (algebraMap K (P.adicCompletion K) x) = v x := by
    rw [HeightOneSpectrum.valuedAdicCompletion_algebraMap, hP]
  have : v.HasExtension (Valued.v : Valuation (P.adicCompletion K) ℤᵐ⁰) :=
    ⟨isEquiv_of_val_le_one fun {x} ↦ by rw [comap_apply, hval]⟩
  refine ⟨P.adicCompletion K, inferInstance, inferInstance, Valued.v, this, fun γ ↦ ?_,
    P.isAdicComplete_adicCompletionIntegers, ?_⟩
  · obtain ⟨x, rfl⟩ := hv γ
    exact ⟨_, hval x⟩
  -- By density every nonzero `c` is approximated by an element of `K` better than to its own size.
  refine (HasExtension.ramificationIdx_eq_one_and_surjective_algebraMap_residueField_iff v).2
    fun c hc ↦ ?_
  have hc' : Valued.v c ≠ (0 : ℤᵐ⁰) := (Valuation.ne_zero_iff _).2 hc
  obtain ⟨a, ha⟩ := P.exists_valued_sub_algebraMap_le c (1 - WithZero.log (Valued.v c))
  refine ⟨a, ha.trans_lt ?_⟩
  rw [← WithZero.lt_log_iff_exp_lt hc']
  lia

end Completion

end Valuation
