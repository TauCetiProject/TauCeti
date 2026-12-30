/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.Module.StandardTopology
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.TopologicallyNilpotent
public import TauCeti.Topology.Algebra.Module.LinearTopology.Tate.Basic
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.LaurentSeries.Module.Exact
import TauCeti.RingTheory.LaurentSeries.Module.Tate
import TauCeti.RingTheory.LaurentSeries.ModuleTopology
import TauCeti.Topology.Algebra.Module.LinearTopology.TopologicallyNilpotent.Lifting
import TauCeti.Topology.Algebra.Module.LinearTopology.TopologicallyNilpotent.Tate
import TauCeti.Topology.Algebra.OpenMapping.Complete

/-!
# Tate modules over Laurent series are the finite projective modules

Let `R` be a commutative ring. A finite projective `R⸨X⸩`-module with its standard topology is a
Tate `R`-module, and multiplication by `X` is a topologically nilpotent automorphism of it.
Conversely, Drinfeld's theorem says that every Tate `R`-module `M` with a topologically nilpotent
automorphism `T` arises in this way from a unique `R⸨X⸩`-module structure. Both the finiteness and
the projectivity of `M` over `R⸨X⸩`, and the description of its topology, are conclusions. Morphisms
correspond as well: a continuous `R`-linear map which commutes with the automorphisms is
`R⸨X⸩`-linear, and every `R⸨X⸩`-linear map is continuous.

## Main results

* `HahnModule.isLaurentModuleTopology`: for a finitely generated `R`-module `V`, the topology of
  `V((t))` is the standard one.
* `TauCeti.IsLaurentModuleTopology.isTate`: finite projective `R⸨X⸩`-modules are Tate modules.
* `TauCeti.IsTate.finite_projective_laurentSeries`: a Tate module with a continuous action of `R⸨X⸩`
  is a finite projective `R⸨X⸩`-module with the standard topology.
* `TauCeti.isTate_and_continuous_laurentSeries_smul_iff`: the two previous results together.
* `TauCeti.IsTate.isTopologicallyNilpotent_and_isUnit_iff_existsUnique_finite_projective`: the same
  theorem in terms of the automorphism `T`.
* `TauCeti.IsLaurentModuleTopology.linearMapEquiv`: the correspondence on morphisms.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*,
  §3.2, in particular Lemma 3.9 and Theorem 3.10.
-/

public section

open ContinuousLinearMap Filter Topology
open scoped LaurentSeries

section Linear

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⸨X⸩ M]
  [IsScalarTower R R⸨X⸩ M] [TopologicalSpace M] [AddCommGroup N] [Module R N] [Module R⸨X⸩ N]
  [IsScalarTower R R⸨X⸩ N] [TopologicalSpace N] [T2Space N]

/-- A continuous `R`-linear map which commutes with multiplication by `X` is `R⸨X⸩`-linear, if the
actions of `R⸨X⸩` on the two modules are continuous in the Laurent series. -/
theorem ContinuousLinearMap.map_laurentSeries_smul
    (hM : ∀ m : M, Continuous fun f : HahnModule ℤ R R ↦ (HahnModule.of R).symm f • m)
    (hN : ∀ x : N, Continuous fun f : HahnModule ℤ R R ↦ (HahnModule.of R).symm f • x)
    (g : M →L[R] N)
    (hg : ∀ m, g ((HahnSeries.single 1 1 : R⸨X⸩) • m) = (HahnSeries.single 1 1 : R⸨X⸩) • g m)
    (f : R⸨X⸩) (m : M) : g (f • m) = f • g m := by
  -- Both sides are continuous in `f`, so it suffices to treat the monomials.
  let u : R⸨X⸩ˣ := TauCeti.LaurentSeries.unitX
  have hu (m : M) : g (u • m) = u • g m := by simpa [u, Units.smul_def] using hg m
  have huinv (m : M) : g (u⁻¹ • m) = u⁻¹ • g m := by rw [eq_inv_smul_iff, ← hu, smul_inv_smul]
  have hzpow (n : ℤ) (m : M) : g (u ^ n • m) = u ^ n • g m := by
    induction n generalizing m with
    | zero => simp
    | succ n ih => rw [zpow_add_one, mul_smul, ih, hu, mul_smul]
    | pred n ih => rw [zpow_sub_one, mul_smul, ih, huinv, mul_smul]
  let φ : HahnModule ℤ R R →L[R] N :=
    { toLinearMap := g.toLinearMap ∘ₗ (LinearMap.toSpanSingleton R⸨X⸩ M m).restrictScalars R ∘ₗ
        (HahnModule.ofLinearEquiv R).symm.toLinearMap
      cont := (g.continuous.comp (hM m)).congr fun x ↦ by simp }
  let ψ : HahnModule ℤ R R →L[R] N :=
    { toLinearMap := (LinearMap.toSpanSingleton R⸨X⸩ N (g m)).restrictScalars R ∘ₗ
        (HahnModule.ofLinearEquiv R).symm.toLinearMap
      cont := (hN (g m)).congr fun x ↦ by simp }
  suffices φ = ψ by simpa [φ, ψ] using congr($this (HahnModule.of R f))
  refine TauCeti.HahnModule.continuousLinearMap_ext_single fun n a ↦ ?_
  have ha : (HahnSeries.single n a : R⸨X⸩) = a • ((u ^ n : R⸨X⸩ˣ) : R⸨X⸩) := by
    ext k
    simp [u, HahnSeries.coeff_single]
  have := hzpow n m
  simp only [Units.smul_def] at this
  simp [φ, ψ, ha, this]

end Linear

namespace HahnModule

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- For a finite free module `V`, the topology of `V((t))` is the standard one. -/
private theorem isLaurentModuleTopology_of_basis {ι : Type*} [Finite ι] (b : Module.Basis ι R V) :
    TauCeti.IsLaurentModuleTopology R (HahnModule ℤ R V) := by
  let _ := TauCeti.LaurentSeries.latticeTopology R
  have := TauCeti.LaurentSeries.isTopologicalRing_latticeTopology R
  have : ContinuousSMul R⸨X⸩ (HahnModule ℤ R V) :=
    TauCeti.LaurentSeries.continuousSMul_latticeTopology_iff.mpr continuous_of_symm_smul
  have hc : Continuous b.laurentSeriesEquiv := by
    refine continuous_pi fun i ↦ ?_
    refine (TauCeti.LaurentSeries.isHomeomorph_of R).isInducing.continuous_iff.mpr ?_
    refine (b.coord i).hahnModuleMap.continuous.congr fun x ↦ (of R).symm.injective ?_
    ext n
    simp
  exact TauCeti.isLaurentModuleTopology_iff.mpr <| IsModuleTopology.iso (R := R⸨X⸩) (A := ι → R⸨X⸩)
    { toLinearEquiv := b.laurentSeriesEquiv.symm
      continuous_toFun :=
        IsModuleTopology.continuous_of_linearMap b.laurentSeriesEquiv.symm.toLinearMap
      continuous_invFun := hc }

/-- For a finitely generated module `V`, the topology of `V((t))` is the standard one. -/
theorem isLaurentModuleTopology [Module.Finite R V] :
    TauCeti.IsLaurentModuleTopology R (HahnModule ℤ R V) := by
  obtain ⟨n, u, hu⟩ := Module.Finite.exists_fin' R V
  let f : HahnModule ℤ R (Fin n → R) →ₗ[R⸨X⸩] HahnModule ℤ R V :=
    { u.hahnModuleMap.toLinearMap with map_smul' := u.hahnModuleMap_smul }
  exact (isLaurentModuleTopology_of_basis (Pi.basisFun R (Fin n))).of_isQuotientMap (f := f)
    ((LinearMap.isOpenMap_hahnModuleMap hu).isQuotientMap u.hahnModuleMap.continuous
      (LinearMap.hahnModuleMap_surjective hu))

end HahnModule

namespace TauCeti

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⸨X⸩ M]
  [IsScalarTower R R⸨X⸩ M] [TopologicalSpace M]

/-- A finite projective `R⸨X⸩`-module with the standard topology is a Tate module. -/
theorem IsLaurentModuleTopology.isTate [Module.Finite R⸨X⸩ M] [Module.Projective R⸨X⸩ M]
    (h : IsLaurentModuleTopology R M) : IsTate R M := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R⸨X⸩ M
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  let e := (Pi.basisFun R (Fin n)).laurentSeriesEquiv
  have := h.isTopologicalAddGroup
  have hi := h.continuous_of_linearMap HahnModule.continuous_of_symm_smul (e.symm.toLinearMap ∘ₗ s)
  have hr := HahnModule.isLaurentModuleTopology.continuous_of_linearMap h.continuous_smul
    (p ∘ₗ e.toLinearMap)
  refine .of_retract (N := HahnModule ℤ R (Fin n → R))
    ⟨(e.symm.toLinearMap ∘ₗ s).restrictScalars R, hi⟩
    ⟨(p ∘ₗ e.toLinearMap).restrictScalars R, hr⟩ ?_
  ext m
  simpa using LinearMap.congr_fun hs m

omit [IsScalarTower R R⸨X⸩ M] [Module R M] in
/-- Each Laurent series acts continuously if the action is jointly continuous. -/
private theorem continuousConstSMul_of_continuous
    (h : Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2) :
    ContinuousConstSMul R⸨X⸩ M :=
  ⟨fun f ↦ (h.comp (.prodMk_right (HahnModule.of R f))).congr fun _ ↦ by simp⟩

omit [IsScalarTower R R⸨X⸩ M] in
/-- A continuous linear map `p : V((t)) → M` is open and surjective if the closure of `p (V⟦t⟧)`
contains an open submodule. -/
private theorem isOpenMap_and_surjective_of_subset_closure [IsTopologicalAddGroup M] [T2Space M]
    (h : Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2)
    {V : Type*} [AddCommGroup V] [Module R V] {p : HahnModule ℤ R V →ₗ[R⸨X⸩] M} (hp : Continuous p)
    {L : Submodule R M} (hL : IsOpen (L : Set M))
    (hLp : (L : Set M) ⊆ closure (p '' HahnModule.lattice R V 0)) :
    IsOpenMap p ∧ Function.Surjective p := by
  have := continuousConstSMul_of_continuous h
  have hopen : IsOpenMap p := by
    refine isOpenMap_of_closure_image_mem_nhds p hp.continuousAt fun W hW ↦ ?_
    obtain ⟨a, -, ha⟩ := (HahnModule.hasBasis_nhds_zero_lattice R V).mem_iff.mp hW
    -- The open set `Xᵃ L` is contained in the closure of `p (tᵃ V⟦t⟧)`.
    let u : R⸨X⸩ˣ := LaurentSeries.unitX ^ a
    refine mem_of_superset ((isOpenMap_smul u _ hL).mem_nhds ⟨0, L.zero_mem, smul_zero u⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine map_mem_closure (continuous_const_smul u) (hLp hx) ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(HahnSeries.single a 1 : R⸨X⸩) • y, ha ?_, by simp [u, Units.smul_def]⟩
    simpa using (HahnModule.single_smul_mem_lattice_iff a 0 y).mpr hy
  refine ⟨hopen, fun m ↦ ?_⟩
  -- The range of `p` is open, so it contains `Xᵃ m` for some `a`.
  have hm : (fun f : HahnModule ℤ R R ↦ (HahnModule.of R).symm f • m) ⁻¹' Set.range p ∈ 𝓝 0 :=
    (h.comp (.prodMk_left m)).continuousAt (hopen.isOpen_range.mem_nhds ⟨0, by simp⟩)
  obtain ⟨a, -, ha⟩ := (HahnModule.hasBasis_nhds_zero_lattice R R).mem_iff.mp hm
  obtain ⟨y, hy⟩ := ha ((HahnModule.of_mem_lattice_iff R R).mpr
    (LaurentSeries.single_mem_lattice le_rfl (1 : R)))
  simp only [Equiv.symm_apply_apply] at hy
  exact ⟨(HahnSeries.single (-a) 1 : R⸨X⸩) • y, by
    simp [map_smul, hy, smul_smul, HahnSeries.single_mul_single]⟩

/-- A Tate module with a continuous action of `R⸨X⸩` is a quotient of `Rⁿ⸨X⸩` by an open linear
map, for some `n`. -/
private theorem IsTate.exists_isOpenMap_surjective [IsTate R M]
    (h : Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2) :
    ∃ (n : ℕ) (p : HahnModule ℤ R (Fin n → R) →ₗ[R⸨X⸩] M),
      Continuous p ∧ IsOpenMap p ∧ Function.Surjective p := by
  have := IsTate.isTopologicalAddGroup R M
  have := IsTate.t2Space R M
  have := continuousConstSMul_of_continuous h
  let T : M →L[R] M := (HahnSeries.single 1 1 : R⸨X⸩) • .id R M
  have hTX (m : M) : (HahnSeries.single 1 1 : R⸨X⸩) • m = T m := rfl
  have hTo : IsOpenMap T :=
    (isHomeomorph_of_isUnit (isUnit_of_continuousConstSMul_laurentSeries hTX)).isOpenMap
  -- Choose elements `v i` which generate a lattice `L` modulo the open submodule `X L`.
  obtain ⟨L, hL, -⟩ := (IsTate.hasBasis_isTateLattice R M).mem_iff.mp univ_mem
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (hL.fg_map_mkQ (U := L.map T.toLinearMap) (hTo _ hL.isOpen))
  choose v hv using fun i ↦ (L.map T.toLinearMap).mkQ_surjective (s i)
  obtain rfl : (L.map T.toLinearMap).mkQ ∘ v = s := funext hv
  let e := (Pi.basisFun R (Fin n)).laurentSeriesEquiv
  let p : HahnModule ℤ R (Fin n → R) →ₗ[R⸨X⸩] M := Fintype.linearCombination R⸨X⸩ v ∘ₗ e
  have hp : Continuous p := HahnModule.isLaurentModuleTopology.continuous_of_linearMap h p
  -- The image `P` of `Rⁿ⟦X⟧` is stable under `X` and contains all `v i`, so it is dense in `L`.
  let P := (HahnModule.lattice R (Fin n → R) 0).map (p.restrictScalars R)
  have hP : ∀ x ∈ P, T x ∈ P := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨(HahnSeries.single 1 1 : R⸨X⸩) • y, ?_, p.map_smul _ y⟩
    exact HahnModule.lattice_antitone R _ (by simp)
      ((HahnModule.single_smul_mem_lattice_iff 1 0 y).mpr hy)
  have hvP : Submodule.span R (Set.range v) ≤ P := by
    refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ⟨e.symm (Pi.single i 1), ?_, ?_⟩)
    · refine ((Pi.basisFun R (Fin n)).mem_lattice_iff_laurentSeriesEquiv _ _).mpr fun j ↦ ?_
      rw [LinearEquiv.apply_symm_apply, Pi.single_apply]
      split_ifs
      · exact LaurentSeries.single_mem_lattice le_rfl 1
      · exact zero_mem _
    · simp [p]
  have hLP : L ≤ P ⊔ L.map T.toLinearMap := by
    refine le_trans ?_ (sup_le_sup_right hvP _)
    rw [sup_comm, ← Submodule.comap_map_mkQ, Submodule.map_span, ← Set.range_comp, hs]
    exact Submodule.le_comap_map _ _
  exact ⟨n, p, hp, isOpenMap_and_surjective_of_subset_closure h hp hL.isOpen <|
    (h.isTopologicallyNilpotent_laurentSeries_smul hTX).subset_closure_of_le_sup_map
      (fun V hV ↦ hL.fg_map_mkQ hV) hP hLP⟩

/-- A Tate module with a continuous action of `R⸨X⸩` is a finite projective module over `R⸨X⸩`,
and its topology is the standard one. -/
theorem IsTate.finite_projective_laurentSeries [IsTate R M]
    (h : Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2) :
    Module.Finite R⸨X⸩ M ∧ Module.Projective R⸨X⸩ M ∧ IsLaurentModuleTopology R M := by
  obtain ⟨n, p, hp, hpo, hps⟩ := exists_isOpenMap_surjective h
  have := IsTate.t2Space R M
  have := continuousConstSMul_of_continuous h
  let e := (Pi.basisFun R (Fin n)).laurentSeriesEquiv
  have : Module.Finite R⸨X⸩ (HahnModule ℤ R (Fin n → R)) := .equiv e.symm
  have : Module.Projective R⸨X⸩ (HahnModule ℤ R (Fin n → R)) := .of_equiv e.symm
  -- Multiplication by `X` is a topologically nilpotent automorphism of both modules.
  let T : M →L[R] M := (HahnSeries.single 1 1 : R⸨X⸩) • .id R M
  let S : HahnModule ℤ R (Fin n → R) →L[R] HahnModule ℤ R (Fin n → R) :=
    (HahnSeries.single 1 1 : R⸨X⸩) • .id R _
  have hTX (m : M) : (HahnSeries.single 1 1 : R⸨X⸩) • m = T m := rfl
  have hSX (x : HahnModule ℤ R (Fin n → R)) : (HahnSeries.single 1 1 : R⸨X⸩) • x = S x := rfl
  obtain ⟨T', hT'⟩ := (isUnit_of_continuousConstSMul_laurentSeries hTX).exists_left_inv
  let π : HahnModule ℤ R (Fin n → R) →L[R] M := ⟨p.restrictScalars R, hp⟩
  -- So the identity of `M` lifts to a continuous section of `p` which commutes with `X`.
  obtain ⟨g, hg, hgX⟩ := exists_comp_eq_of_semiconj
    (h.isTopologicallyNilpotent_laurentSeries_smul hTX) hT'
    (HahnModule.continuous_of_symm_smul.isTopologicallyNilpotent_laurentSeries_smul hSX)
    (isUnit_of_continuousConstSMul_laurentSeries hSX) (S₀ := T.toLinearMap)
    (Function.LeftInverse.injective fun m ↦ congr($hT' m))
    (π := π) hpo hps (fun x ↦ p.map_smul _ x) (f := .id R M) fun _ ↦ rfl
  let s : M →ₗ[R⸨X⸩] HahnModule ℤ R (Fin n → R) :=
    { toFun := g
      map_add' := map_add g
      map_smul' := g.map_laurentSeries_smul (fun m ↦ h.comp (.prodMk_left m))
        (fun x ↦ HahnModule.continuous_of_symm_smul.comp (.prodMk_left x)) hgX }
  exact ⟨.of_surjective p hps, .of_split s p (LinearMap.ext fun m ↦ congr($hg m)),
    HahnModule.isLaurentModuleTopology.of_isQuotientMap (hpo.isQuotientMap hp hps)⟩

/-- **Drinfeld's theorem.** Let `M` be an `R⸨X⸩`-module with a topology. Then `M` is a Tate
`R`-module on which `R⸨X⸩` acts continuously if and only if `M` is finite and projective over `R⸨X⸩`
and has the standard topology. -/
theorem isTate_and_continuous_laurentSeries_smul_iff :
    (IsTate R M ∧
      Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2) ↔
      Module.Finite R⸨X⸩ M ∧ Module.Projective R⸨X⸩ M ∧ IsLaurentModuleTopology R M :=
  ⟨fun ⟨_, h⟩ ↦ IsTate.finite_projective_laurentSeries h,
    fun ⟨_, _, h⟩ ↦ ⟨h.isTate, h.continuous_smul⟩⟩

omit [Module R⸨X⸩ M] [IsScalarTower R R⸨X⸩ M] in
/-- **Drinfeld's theorem.** A continuous endomorphism `T` of a Tate `R`-module `M` is a
topologically nilpotent automorphism exactly when there is a unique `R⸨X⸩`-module structure on `M`,
extending the `R`-module structure, for which `X` acts by `T`, `M` is finite and projective, and the
topology of `M` is the standard one. -/
theorem IsTate.isTopologicallyNilpotent_and_isUnit_iff_existsUnique_finite_projective [IsTate R M]
    {T : M →L[R] M} :
    T.IsTopologicallyNilpotent ∧ IsUnit T ↔ ∃! _ : Module R⸨X⸩ M,
      IsScalarTower R R⸨X⸩ M ∧
      (Module.Finite R⸨X⸩ M ∧ Module.Projective R⸨X⸩ M ∧ IsLaurentModuleTopology R M) ∧
      ∀ m : M, (HahnSeries.single 1 1 : R⸨X⸩) • m = T m := by
  rw [IsTate.isTopologicallyNilpotent_and_isUnit_iff_existsUnique_module]
  refine existsUnique_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [← isTate_and_continuous_laurentSeries_smul_iff]
  exact (and_iff_right ‹_›).symm

variable {N : Type*} [AddCommGroup N] [Module R N] [Module R⸨X⸩ N] [IsScalarTower R R⸨X⸩ N]
  [TopologicalSpace N] [T2Space N]

/-- Between `R⸨X⸩`-modules with the standard topology, the `R⸨X⸩`-linear maps are the continuous
`R`-linear maps which commute with multiplication by `X`. The target is assumed to be Hausdorff,
which is automatic if it is finite and projective, by `TauCeti.IsLaurentModuleTopology.isTate`. -/
noncomputable def IsLaurentModuleTopology.linearMapEquiv (hM : IsLaurentModuleTopology R M)
    (hN : IsLaurentModuleTopology R N) :
    (M →ₗ[R⸨X⸩] N) ≃ {g : M →L[R] N //
      ∀ m, g ((HahnSeries.single 1 1 : R⸨X⸩) • m) = (HahnSeries.single 1 1 : R⸨X⸩) • g m} where
  toFun f := ⟨⟨f.restrictScalars R, by
    have := hN.isTopologicalAddGroup
    exact hM.continuous_of_linearMap hN.continuous_smul f⟩, fun m ↦ f.map_smul _ m⟩
  invFun g :=
    { toFun := g.val
      map_add' := map_add g.val
      map_smul' := g.val.map_laurentSeries_smul (fun m ↦ hM.continuous_smul.comp (.prodMk_left m))
        (fun x ↦ hN.continuous_smul.comp (.prodMk_left x)) g.property }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem IsLaurentModuleTopology.linearMapEquiv_apply_apply (hM : IsLaurentModuleTopology R M)
    (hN : IsLaurentModuleTopology R N) (f : M →ₗ[R⸨X⸩] N) (m : M) :
    (hM.linearMapEquiv hN f).val m = f m := by
  rfl

@[simp]
theorem IsLaurentModuleTopology.linearMapEquiv_symm_apply (hM : IsLaurentModuleTopology R M)
    (hN : IsLaurentModuleTopology R N) (g : {g : M →L[R] N //
      ∀ m, g ((HahnSeries.single 1 1 : R⸨X⸩) • m) = (HahnSeries.single 1 1 : R⸨X⸩) • g m}) (m : M) :
    (hM.linearMapEquiv hN).symm g m = g.val m := by
  rfl

end TauCeti
