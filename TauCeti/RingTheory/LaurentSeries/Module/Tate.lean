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

/-- The coefficient of `t ^ n`, as a linear map on `V((t))`. -/
private noncomputable def coeffₗ (n : ℤ) : HahnModule ℤ R V →ₗ[R] V :=
  coeff.linearMap n ∘ₗ (ofLinearEquiv R).symm.toLinearMap

private theorem coeffₗ_apply (n : ℤ) (x : HahnModule ℤ R V) :
    coeffₗ R V n x = ((of R).symm x).coeff n := by
  simp [coeffₗ, ofLinearEquiv_symm_apply]

/-- The coefficients of negative degree. -/
private noncomputable def negPart : HahnModule ℤ R V →ₗ[R] ℕ →₀ V where
  toFun x := .ofSupportFinite (fun n ↦ coeffₗ R V (-1 - n) x) <| by
    refine (Set.finite_Iio (-((of R).symm x).order).toNat).subset fun n hn ↦ ?_
    by_contra h
    refine hn ((coeffₗ_apply R V _ x).trans (coeff_eq_zero_of_lt_order ?_))
    rw [Set.mem_Iio] at h
    omega
  map_add' x y := by ext; simp [Finsupp.ofSupportFinite_coe]
  map_smul' r x := by ext; simp [Finsupp.ofSupportFinite_coe]

private theorem negPart_apply (x : HahnModule ℤ R V) (n : ℕ) :
    negPart R V x n = coeffₗ R V (-1 - n) x := rfl

private theorem coeffₗ_eq_zero_of_neg {x : HahnModule ℤ R V} (hx : negPart R V x = 0) {n : ℤ}
    (hn : n < 0) : coeffₗ R V n x = 0 := by
  have h := DFunLike.congr_fun hx (-1 - n).toNat
  rwa [negPart_apply, show -1 - ((-1 - n).toNat : ℤ) = n by omega] at h

/-- The functional on `ℕ →₀ V*` given by the coefficients of nonnegative degree. -/
private noncomputable def nonnegPart :
    HahnModule ℤ R V →ₗ[R] DiscreteDual R (ℕ →₀ Module.Dual R V) :=
  (DiscreteDual.linearEquiv R _).symm.toLinearMap ∘ₗ (Finsupp.lsum R).toLinearMap ∘ₗ
    LinearMap.pi fun n : ℕ ↦ Module.Dual.eval R V ∘ₗ coeffₗ R V n

private theorem nonnegPart_single (x : HahnModule ℤ R V) (n : ℕ) (φ : Module.Dual R V) :
    nonnegPart R V x (.single n φ) = φ (coeffₗ R V n x) := by
  simp only [nonnegPart, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DiscreteDual.linearEquiv_symm_apply, Finsupp.lsum_single]
  rfl

private theorem continuous_negPart [TopologicalSpace (ℕ →₀ V)] [DiscreteTopology (ℕ →₀ V)] :
    Continuous (negPart R V) := by
  refine (LinearMap.continuous_iff_exists_hahnModule_lattice_le_ker _).mpr ⟨0, fun x hx ↦ ?_⟩
  ext n
  rw [negPart_apply, coeffₗ_apply]
  exact (mem_lattice_iff R V).mp hx _ (by omega)

private theorem continuous_nonnegPart : Continuous (nonnegPart R V) := by
  refine DiscreteDual.continuous_iff.mpr fun q ↦ ?_
  induction q using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using! IsLocallyConstant.const (0 : R)
  | add p q hp hq => simpa only [map_add] using! hp.add hq
  | single n φ =>
    let _ : TopologicalSpace V := ⊥
    have : DiscreteTopology V := ⟨rfl⟩
    have h : Continuous (coeffₗ R V n) :=
      (LinearMap.continuous_iff_exists_hahnModule_lattice_le_ker _).mpr ⟨n + 1, fun x hx ↦ by
        rw [LinearMap.mem_ker, coeffₗ_apply]
        exact (mem_lattice_iff R V).mp hx _ (by omega)⟩
    simpa only [nonnegPart_single] using! ((IsLocallyConstant.iff_continuous _).mpr h).comp φ

variable [Module.Projective R V]

private theorem coeffₗ_eq_zero_of_nonneg {x : HahnModule ℤ R V} {n : ℕ}
    (h : ∀ φ, nonnegPart R V x (.single n φ) = 0) : coeffₗ R V n x = 0 :=
  (Module.forall_dual_apply_eq_zero_iff R _).mp fun φ ↦ nonnegPart_single R V x n φ ▸ h φ

variable [Module.Finite R V]

/-- A series is determined by its two parts, and they can be prescribed. -/
private theorem bijective_prod : Function.Bijective ((negPart R V).prod (nonnegPart R V)) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, fun ⟨p, g⟩ ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp hx
    refine (of R).symm.injective (HahnSeries.ext (funext fun n ↦ ?_))
    rw [← coeffₗ_apply]
    obtain hn | hn := lt_or_ge n 0
    · exact coeffₗ_eq_zero_of_neg R V h₁ hn
    · lift n to ℕ using hn
      simpa using coeffₗ_eq_zero_of_nonneg R V fun φ ↦ DFunLike.congr_fun h₂ (.single n φ)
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
    have hx (n : ℤ) : coeffₗ R V n (of R (ofSuppBddBelow f hf)) = f n := by
      simp [coeffₗ_apply]
    refine ⟨of R (ofSuppBddBelow f hf), Prod.ext ?_ ?_⟩
    · ext n
      simp [negPart_apply, hx, f, show (-1 - (n : ℤ)) < 0 by omega]
    · refine (DiscreteDual.linearEquiv R _).injective (Finsupp.lhom_ext fun n φ ↦ ?_)
      simp [nonnegPart_single, hx, f, show ¬ (n : ℤ) < 0 by omega]

/-- For `V` finitely generated and projective, `V((t))` is an elementary Tate module: it is the
product of a discrete module isomorphic to `ℕ →₀ V` and of the dual of the discrete module
`ℕ →₀ V*`. -/
theorem isElementaryTate : IsElementaryTate R (HahnModule ℤ R V) := by
  let _ : TopologicalSpace (ℕ →₀ V) := ⊥
  have : DiscreteTopology (ℕ →₀ V) := ⟨rfl⟩
  let e := LinearEquiv.ofBijective _ (bijective_prod R V)
  have he (x) : e x = (negPart R V x, nonnegPart R V x) := rfl
  refine .of_equiv (P := ℕ →₀ V) (Q := ℕ →₀ Module.Dual R V)
    { e with
      continuous_toFun := (continuous_negPart R V).prodMk (continuous_nonnegPart R V)
      continuous_invFun := ?_ }
  refine continuous_of_continuousAt_zero e.symm ?_
  rw [ContinuousAt, map_zero, (hasBasis_nhds_zero_lattice R V).tendsto_right_iff]
  intro a _
  -- The coefficients of degree `0 ≤ n < a` vanish if the functional vanishes on `P`.
  let P : Submodule R (ℕ →₀ Module.Dual R V) :=
    ⨆ n : Fin a.toNat, LinearMap.range (Finsupp.lsingle (R := R) (n : ℕ))
  have hP : P.FG := Submodule.fg_iSup _ fun n ↦ Submodule.fg_range _
  have hU := DiscreteDual.isOpen_annihilator (Q := ℕ →₀ Module.Dual R V) hP
  have hmem := prod_mem_nhds ((isOpen_discrete {(0 : ℕ →₀ V)}).mem_nhds (Set.mem_singleton _))
    (hU.mem_nhds (zero_mem _))
  filter_upwards [hmem] with ⟨p, g⟩ ⟨hp, hg⟩
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp ((he _).symm.trans (e.apply_symm_apply (p, g)))
  refine (mem_lattice_iff R V).mpr fun n hn ↦ ?_
  rw [← coeffₗ_apply]
  obtain hn₀ | hn₀ := lt_or_ge n 0
  · exact coeffₗ_eq_zero_of_neg R V (h₁.trans hp) hn₀
  · lift n to ℕ using hn₀
    refine coeffₗ_eq_zero_of_nonneg R V fun φ ↦ (DFunLike.congr_fun h₂ _).trans ?_
    exact DiscreteDual.mem_annihilator.mp hg _ (Submodule.mem_iSup_of_mem
      (⟨n, by omega⟩ : Fin a.toNat) ⟨φ, rfl⟩)

instance : IsTateModule R (HahnModule ℤ R V) := (isElementaryTate R V).isTateModule

end Elementary

end TauCeti.HahnModule
