/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Lattice
public import TauCeti.Topology.Algebra.Module.LinearTopology.Tate.Basic

/-!
# Laurent series as Tate modules

Let `V` be a finitely generated module over a ring `R`, and give `V((t)) = HahnModule ℤ R V` the
topology in which the submodules `U_a(V) = t ^ a V⟦t⟧` form a basis of neighbourhoods of zero. The
submodules `U_a(V)` are lattices in the sense of Tate modules, and every lattice lies between two of
them. If `R` is commutative and `V` is projective, then `V((t))` is an elementary Tate module:
splitting a series into its terms of negative and of nonnegative degree gives

`V((t)) ≃ t⁻¹ V[t⁻¹] × V⟦t⟧`,

where the first factor is discrete and isomorphic to `ℕ →₀ V`, and the second is the dual of the
discrete projective module `ℕ →₀ V*`, a series `∑ vₙ tⁿ` sending `φ` in degree `n` to `φ vₙ`.

## Main definitions

* `TauCeti.HahnModule.elementaryEquiv`: the splitting of `V((t))` above, for `V` finitely generated
  and projective, as a continuous linear equivalence.

## Main results

* `TauCeti.HahnModule.isTateLattice_lattice`: the submodules `t ^ a V⟦t⟧` are lattices.
* `TauCeti.HahnModule.exists_le_lattice_of_isTateLattice`: the poles of the series in a lattice are
  bounded.
* `TauCeti.HahnModule.isElementaryTate`: `V((t))` is an elementary Tate module for `V` finitely
  generated and projective.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*, §3.2.
-/

public section

open HahnModule HahnSeries Filter Topology

namespace TauCeti.HahnModule

section Lattice

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- For `V` finitely generated, the submodules `t ^ a V⟦t⟧` of `V((t))` are lattices. -/
theorem isTateLattice_lattice [Module.Finite R V] (a : ℤ) : (lattice R V a).IsTateLattice := by
  refine Submodule.isTateLattice_iff_finite_quotient.mpr ⟨isOpen_lattice R V a, fun U hU _ ↦ ?_⟩
  obtain ⟨b, -, hb⟩ := (hasBasis_nhds_zero_lattice R V).mem_iff.mp (hU.mem_nhds U.zero_mem)
  exact .of_surjective (Submodule.factor (Submodule.comap_mono hb) :
    latticeQuotient R V a b →ₗ[R] _) (Submodule.factor_surjective _)

/-- The series in a lattice of `V((t))` have bounded poles. -/
theorem exists_le_lattice_of_isTateLattice {L : Submodule R (HahnModule ℤ R V)}
    (hL : L.IsTateLattice) : ∃ a : ℤ, L ≤ lattice R V a := by
  -- A finitely generated submodule of `V((t)) ⧸ V⟦t⟧` has bounded poles.
  have key (N : Submodule R (HahnModule ℤ R V ⧸ lattice R V 0)) (hN : N.FG) :
      ∃ a ≤ 0, N ≤ (lattice R V a).map (lattice R V 0).mkQ := by
    induction N, hN using Submodule.fg_induction with
    | singleton x =>
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
      exact ⟨min 0 ((of R).symm y).order, min_le_left _ _,
        (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.mem_map_of_mem
          (lattice_antitone R V (min_le_right _ _) (mem_lattice_order R V y)))⟩
    | sup N₁ N₂ _ _ h₁ h₂ =>
      obtain ⟨a₁, ha₁, h₁⟩ := h₁
      obtain ⟨a₂, _, h₂⟩ := h₂
      exact ⟨min a₁ a₂, (min_le_left _ _).trans ha₁, sup_le
        (h₁.trans (Submodule.map_mono (lattice_antitone R V (min_le_left _ _))))
        (h₂.trans (Submodule.map_mono (lattice_antitone R V (min_le_right _ _))))⟩
  obtain ⟨a, ha, h⟩ := key _ (hL.fg_map_mkQ (isOpen_lattice R V 0))
  refine ⟨a, fun x hx ↦ ?_⟩
  have hx' := Submodule.map_le_iff_le_comap.mp h hx
  rwa [Submodule.comap_map_mkQ, sup_eq_right.mpr (lattice_antitone R V ha)] at hx'

end Lattice

section Elementary

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V]

/-- The coefficients of negative degree. -/
private noncomputable def negPart : HahnModule ℤ R V →ₗ[R] ℕ →₀ V where
  toFun x := .ofSupportFinite (fun n ↦ ((of R).symm x).coeff (-1 - n)) <| by
    refine (Set.finite_Iio (-((of R).symm x).order).toNat).subset fun n hn ↦ ?_
    by_contra h
    refine hn (coeff_eq_zero_of_lt_order ?_)
    rw [Set.mem_Iio] at h
    omega
  map_add' x y := by ext; simp [Finsupp.ofSupportFinite_coe]
  map_smul' r x := by ext; simp [Finsupp.ofSupportFinite_coe]

private theorem negPart_apply (x : HahnModule ℤ R V) (n : ℕ) :
    negPart R V x n = ((of R).symm x).coeff (-1 - n) := by
  simp [negPart, Finsupp.ofSupportFinite_coe]

private theorem coeff_eq_zero_of_neg {x : HahnModule ℤ R V} (hx : negPart R V x = 0) {n : ℤ}
    (hn : n < 0) : ((of R).symm x).coeff n = 0 := by
  have h := DFunLike.congr_fun hx (-1 - n).toNat
  rwa [negPart_apply, show -1 - ((-1 - n).toNat : ℤ) = n by omega] at h

/-- The functional on `ℕ →₀ V*` given by the coefficients of nonnegative degree. -/
private noncomputable def nonnegPart :
    HahnModule ℤ R V →ₗ[R] DiscreteDual R (ℕ →₀ Module.Dual R V) :=
  (DiscreteDual.linearEquiv R _).symm.toLinearMap ∘ₗ (Finsupp.lsum R).toLinearMap ∘ₗ
    LinearMap.pi fun n : ℕ ↦ Module.Dual.eval R V ∘ₗ coeffLinearMap R V (n : ℤ)

private theorem nonnegPart_single (x : HahnModule ℤ R V) (n : ℕ) (φ : Module.Dual R V) :
    nonnegPart R V x (.single n φ) = φ (((of R).symm x).coeff n) := by
  simp only [nonnegPart, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DiscreteDual.linearEquiv_symm_apply, Finsupp.lsum_single, LinearMap.pi_apply,
    Module.Dual.eval_apply, coeffLinearMap_apply]

private theorem continuous_negPart [TopologicalSpace (ℕ →₀ V)] : Continuous (negPart R V) := by
  refine LinearMap.continuous_of_hahnModule_lattice_le_ker (a := 0) fun x hx ↦ ?_
  ext n
  rw [negPart_apply]
  exact (mem_lattice_iff R V).mp hx _ (by omega)

private theorem continuous_nonnegPart : Continuous (nonnegPart R V) := by
  refine DiscreteDual.continuous_iff.mpr fun q ↦ ?_
  induction q using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero]
    exact .const 0
  | add p q hp hq => simpa only [map_add, Pi.add_def] using hp.add hq
  | single n φ =>
    let _ : TopologicalSpace V := ⊥
    have : DiscreteTopology V := ⟨rfl⟩
    simpa only [nonnegPart_single, coeffLinearMap_apply, Function.comp_def] using
      ((IsLocallyConstant.iff_continuous _).mpr (continuous_coeffLinearMap R V n)).comp φ

variable [Module.Projective R V]

private theorem coeff_eq_zero_of_nonneg {x : HahnModule ℤ R V} {n : ℕ}
    (h : ∀ φ, nonnegPart R V x (.single n φ) = 0) : ((of R).symm x).coeff n = 0 :=
  (Module.forall_dual_apply_eq_zero_iff R _).mp fun φ ↦ nonnegPart_single R V x n φ ▸ h φ

variable [Module.Finite R V]

/-- A series is determined by its two parts, and they can be prescribed. -/
private theorem bijective_prod : Function.Bijective ((negPart R V).prod (nonnegPart R V)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun ⟨p, g⟩ ↦ ?_⟩
  · rw [LinearMap.prod_apply, Function.prod_apply, Prod.mk_eq_zero] at hx
    obtain ⟨h₁, h₂⟩ := hx
    refine (of R).symm.injective (HahnSeries.ext (funext fun n ↦ ?_))
    obtain hn | hn := lt_or_ge n 0
    · exact coeff_eq_zero_of_neg R V h₁ hn
    · lift n to ℕ using hn
      simpa using coeff_eq_zero_of_nonneg R V fun φ ↦ by
        rw [h₂, DiscreteDual.zero_apply]
  · let f (n : ℤ) : V := if n < 0 then p (-1 - n).toNat else
      (Module.evalEquiv R V).symm (DiscreteDual.linearEquiv R _ g ∘ₗ Finsupp.lsingle n.toNat)
    have hf : BddBelow (Function.support f) := by
      refine ⟨-1 - (p.support.sup id : ℕ), fun n hn ↦ ?_⟩
      by_contra h
      obtain ⟨hn₀, hp⟩ : n < 0 ∧ p (-1 - n).toNat ≠ 0 := by
        have : n < 0 := by omega
        exact ⟨this, by simpa [f, this] using hn⟩
      have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hp)
      simp only [id] at this
      omega
    refine ⟨of R (ofSuppBddBelow f hf), Prod.ext ?_ ?_⟩
    · ext n
      simp [negPart_apply, f, show (-1 - (n : ℤ)) < 0 by omega]
    · refine (DiscreteDual.linearEquiv R _).injective (Finsupp.lhom_ext fun n φ ↦ ?_)
      simp [nonnegPart_single, f, show ¬ (n : ℤ) < 0 by omega]

/-- A series depends continuously on its two parts: it lies in `t ^ a V⟦t⟧` when its coefficients of
negative degree vanish and the functional vanishes on `V*` in the degrees less than `a`. -/
private theorem continuous_symm_ofBijective [TopologicalSpace (ℕ →₀ V)]
    [DiscreteTopology (ℕ →₀ V)] :
    Continuous (LinearEquiv.ofBijective _ (bijective_prod R V)).symm := by
  set e := LinearEquiv.ofBijective _ (bijective_prod R V)
  refine continuous_of_continuousAt_zero e.symm ?_
  rw [ContinuousAt, map_zero, (hasBasis_nhds_zero_lattice R V).tendsto_right_iff]
  intro a _
  -- The coefficients of degree `0 ≤ n < a` vanish if the functional vanishes on `P`.
  let P : Submodule R (ℕ →₀ Module.Dual R V) :=
    ⨆ n : Fin a.toNat, LinearMap.range (Finsupp.lsingle (R := R) (n : ℕ))
  have hP : P.FG := Submodule.fg_iSup _ fun n ↦ Submodule.fg_range _
  have hU := DiscreteDual.isOpen_dualAnnihilator (Q := ℕ →₀ Module.Dual R V) hP
  have hmem := prod_mem_nhds ((isOpen_discrete {(0 : ℕ →₀ V)}).mem_nhds (Set.mem_singleton _))
    (hU.mem_nhds (zero_mem _))
  filter_upwards [hmem] with y ⟨hp, hg⟩
  have hy : (negPart R V (e.symm y), nonnegPart R V (e.symm y)) = y := by
    simpa only [LinearMap.prod_apply, Function.prod_apply] using
      LinearEquiv.apply_ofBijective_symm_apply (h := bijective_prod R V) _ y
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp hy
  refine (mem_lattice_iff R V).mpr fun n hn ↦ ?_
  obtain hn₀ | hn₀ := lt_or_ge n 0
  · exact coeff_eq_zero_of_neg R V (h₁.trans hp) hn₀
  · lift n to ℕ using hn₀
    refine coeff_eq_zero_of_nonneg R V fun φ ↦ (DFunLike.congr_fun h₂ _).trans ?_
    exact DiscreteDual.mem_dualAnnihilator.mp hg _ (Submodule.mem_iSup_of_mem
      (⟨n, by omega⟩ : Fin a.toNat) ⟨φ, rfl⟩)

section Equiv

variable [TopologicalSpace (ℕ →₀ V)] [DiscreteTopology (ℕ →₀ V)]

/-- For `V` finitely generated and projective, the splitting of `V((t))` into the discrete module
`ℕ →₀ V` of the coefficients of negative degree and the dual of the discrete module `ℕ →₀ V*`. The
first component of a series `∑ vₙ tⁿ` has the value `v₋₁₋ₙ` at `n`, and the second sends `φ` in
degree `n` to `φ vₙ`. -/
noncomputable def elementaryEquiv :
    HahnModule ℤ R V ≃L[R] (ℕ →₀ V) × DiscreteDual R (ℕ →₀ Module.Dual R V) where
  __ := LinearEquiv.ofBijective _ (bijective_prod R V)
  continuous_toFun := (continuous_negPart R V).prodMk (continuous_nonnegPart R V)
  continuous_invFun := continuous_symm_ofBijective R V

/-- By definition `elementaryEquiv` is given by the two parts of a series. -/
private theorem elementaryEquiv_apply (x : HahnModule ℤ R V) :
    elementaryEquiv R V x = (negPart R V x, nonnegPart R V x) := rfl

/-- The first component of `elementaryEquiv` consists of the coefficients of negative degree. -/
@[simp]
theorem elementaryEquiv_apply_fst (x : HahnModule ℤ R V) (n : ℕ) :
    (elementaryEquiv R V x).1 n = ((of R).symm x).coeff (-1 - n) := by
  rw [elementaryEquiv_apply, negPart_apply]

/-- The second component of `elementaryEquiv` evaluates functionals on the coefficients of
nonnegative degree. -/
@[simp]
theorem elementaryEquiv_apply_snd_single (x : HahnModule ℤ R V) (n : ℕ) (φ : Module.Dual R V) :
    (elementaryEquiv R V x).2 (.single n φ) = φ (((of R).symm x).coeff n) := by
  rw [elementaryEquiv_apply, nonnegPart_single]

/-- The coefficients of negative degree of the series with given components. -/
@[simp]
theorem coeff_elementaryEquiv_symm_neg
    (y : (ℕ →₀ V) × DiscreteDual R (ℕ →₀ Module.Dual R V)) (n : ℕ) :
    ((of R).symm ((elementaryEquiv R V).symm y)).coeff (-1 - n) = y.1 n := by
  rw [← elementaryEquiv_apply_fst, ContinuousLinearEquiv.apply_symm_apply]

/-- The coefficients of nonnegative degree of the series with given components, tested against a
functional. They are determined by these values, since `V` is projective. -/
@[simp]
theorem apply_coeff_elementaryEquiv_symm
    (y : (ℕ →₀ V) × DiscreteDual R (ℕ →₀ Module.Dual R V)) (n : ℕ) (φ : Module.Dual R V) :
    φ (((of R).symm ((elementaryEquiv R V).symm y)).coeff n) = y.2 (.single n φ) := by
  rw [← elementaryEquiv_apply_snd_single, ContinuousLinearEquiv.apply_symm_apply]

end Equiv

/-- For `V` finitely generated and projective, `V((t))` is an elementary Tate module: it is the
product of a discrete module isomorphic to `ℕ →₀ V` and of the dual of the discrete module
`ℕ →₀ V*`, by `TauCeti.HahnModule.elementaryEquiv`. -/
theorem isElementaryTate : IsElementaryTate R (HahnModule ℤ R V) := by
  let _ : TopologicalSpace (ℕ →₀ V) := ⊥
  have : DiscreteTopology (ℕ →₀ V) := ⟨rfl⟩
  exact isElementaryTate_of_equiv_prod (elementaryEquiv R V)

instance : IsTate R (HahnModule ℤ R V) := (isElementaryTate R V).isTate

end Elementary

end TauCeti.HahnModule
