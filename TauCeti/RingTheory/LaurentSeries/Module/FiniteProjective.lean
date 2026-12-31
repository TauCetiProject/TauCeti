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
import TauCeti.RingTheory.LaurentSeries.Module.Tate
import TauCeti.RingTheory.LaurentSeries.Module.TopologicallyNilpotent
import TauCeti.RingTheory.LaurentSeries.ModuleTopology
import TauCeti.Topology.Algebra.Module.LinearTopology.TopologicallyNilpotent.Basic
import TauCeti.Topology.Algebra.Module.LinearTopology.TopologicallyNilpotent.Lifting
import TauCeti.Topology.Algebra.Module.LinearTopology.TopologicallyNilpotent.Tate
import TauCeti.Topology.Algebra.OpenMapping.Complete
import TauCeti.Topology.Algebra.OpenMapping.Converse

/-!
# Tate modules over Laurent series are the finite projective modules

Let `R` be a commutative ring. A finite projective `R⸨X⸩`-module with its standard topology is a
Tate `R`-module, and multiplication by `X` is a topologically nilpotent automorphism of it.
Conversely, Drinfeld's theorem says that every Tate `R`-module `M` with a topologically nilpotent
automorphism `T` arises in this way from a unique `R⸨X⸩`-module structure. Both the finiteness and
the projectivity of `M` over `R⸨X⸩`, and the description of its topology, are conclusions. Morphisms
correspond as well, by `TauCeti.IsLaurentModuleTopology.linearMapEquiv`: a continuous `R`-linear map
between such modules which commutes with the automorphisms is `R⸨X⸩`-linear, and every
`R⸨X⸩`-linear map is continuous.

## Main results

* `TauCeti.IsLaurentModuleTopology.isTate`: finite projective `R⸨X⸩`-modules are Tate modules.
* `TauCeti.IsTate.finite_and_projective_and_isLaurentModuleTopology`: a Tate module with a
  continuous action of `R⸨X⸩` is a finite projective `R⸨X⸩`-module with the standard topology.
* `TauCeti.isTate_and_continuous_laurentSeries_smul_iff`: the two previous results together.
* `TauCeti.IsTate.isTopologicallyNilpotent_and_isUnit_iff_existsUnique_finite_projective`: the same
  theorem in terms of the automorphism `T`.

## References

* V. Drinfeld, *Infinite-dimensional vector bundles in algebraic geometry: an introduction*,
  §3.2, in particular Lemma 3.9 and Theorem 3.10.
-/

public section

open ContinuousLinearMap Filter Topology
open scoped LaurentSeries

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

omit [IsScalarTower R R⸨X⸩ M] in
/-- A continuous linear map `p : V((t)) → M` is open and surjective if the closure of `p (V⟦t⟧)`
contains an open submodule. -/
private theorem isOpenMap_and_surjective_of_subset_closure [IsTopologicalAddGroup M] [T2Space M]
    (h : Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2)
    {V : Type*} [AddCommGroup V] [Module R V] {p : HahnModule ℤ R V →ₗ[R⸨X⸩] M} (hp : Continuous p)
    {L : Submodule R M} (hL : IsOpen (L : Set M))
    (hLp : (L : Set M) ⊆ closure (p '' HahnModule.lattice R V 0)) :
    IsOpenMap p ∧ Function.Surjective p := by
  have := h.continuousConstSMul_laurentSeries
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
  let _ := LaurentSeries.latticeTopology R
  have := LaurentSeries.continuousSMul_latticeTopology_iff.mpr h
  -- The units `Xⁿ` tend to zero, so open linear maps are surjective.
  have : HasZeroSequenceOfUnits R⸨X⸩ := by
    refine ⟨fun n ↦ LaurentSeries.unitX ^ (n : ℤ),
      (LaurentSeries.hasBasis_nhds_zero_latticeTopology R).tendsto_right_iff.mpr fun a _ ↦ ?_⟩
    filter_upwards [eventually_ge_atTop a.toNat] with n hn
    rw [LaurentSeries.val_unitX_zpow]
    exact LaurentSeries.single_mem_lattice (by omega) 1
  exact ⟨hopen, p.surjective_of_isOpenMap hopen⟩

/-- A Tate module with a continuous action of `R⸨X⸩` is a quotient of `Rⁿ⸨X⸩` by an open linear
map, for some `n`. -/
private theorem IsTate.exists_isOpenMap_surjective [IsTate R M]
    (h : Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2) :
    ∃ (n : ℕ) (p : HahnModule ℤ R (Fin n → R) →ₗ[R⸨X⸩] M),
      Continuous p ∧ IsOpenMap p ∧ Function.Surjective p := by
  have := IsTate.isTopologicalAddGroup R M
  have := IsTate.t2Space R M
  have := h.continuousConstSMul_laurentSeries
  let T : M →L[R] M := (HahnSeries.single 1 1 : R⸨X⸩) • .id R M
  have hTX (m : M) : (HahnSeries.single 1 1 : R⸨X⸩) • m = T m := by simp [T]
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
    refine ⟨(HahnSeries.single 1 1 : R⸨X⸩) • y, ?_, (p.map_smul _ y).trans (hTX _)⟩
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

/-- An open surjective linear map from `V((t))` to a Tate module with a continuous action of `R⸨X⸩`
has a linear section. -/
private theorem IsTate.exists_comp_eq_id [IsTate R M]
    (h : Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2)
    {V : Type*} [AddCommGroup V] [Module R V] {p : HahnModule ℤ R V →ₗ[R⸨X⸩] M} (hp : Continuous p)
    (hpo : IsOpenMap p) (hps : Function.Surjective p) :
    ∃ s : M →ₗ[R⸨X⸩] HahnModule ℤ R V, p ∘ₗ s = .id := by
  have := IsTate.t2Space R M
  have := h.continuousConstSMul_laurentSeries
  -- Multiplication by `X` is a topologically nilpotent automorphism of both modules.
  let T : M →L[R] M := (HahnSeries.single 1 1 : R⸨X⸩) • .id R M
  have hTX (m : M) : (HahnSeries.single 1 1 : R⸨X⸩) • m = T m := by simp [T]
  obtain ⟨T', hT'⟩ := (isUnit_of_continuousConstSMul_laurentSeries hTX).exists_left_inv
  have hTT (m : M) : T' (T m) = m := by simpa using congr($hT' m)
  obtain ⟨S', hS'⟩ := (HahnModule.isUnit_smulCLM_single (R := R) (V := V) 1).exists_right_inv
  let π : HahnModule ℤ R V →L[R] M := ⟨p.restrictScalars R, hp⟩
  have hπ (x : HahnModule ℤ R V) : π x = p x := rfl
  -- So the identity of `M` lifts to a continuous section of `p` which commutes with `X`.
  obtain ⟨g, hg, hgX⟩ := exists_comp_eq_of_semiconj
    (h.isTopologicallyNilpotent_laurentSeries_smul hTX) hT'
    HahnModule.isTopologicallyNilpotent_smulCLM_single_one hS' (S₀ := T.toLinearMap)
    (Function.LeftInverse.injective hTT) (π := π) hpo hps (fun x ↦ by simp [hπ, T])
    (f := .id R M) .id_left
  have hgX' (m : M) : g ((HahnSeries.single 1 1 : R⸨X⸩) • m) =
      (HahnSeries.single 1 1 : R⸨X⸩) • g m := by
    rw [hTX, hgX.eq, HahnModule.smulCLM_apply]
  -- Stated separately, since unification is slow when the expected type is known.
  have hV (x : HahnModule ℤ R V) :=
    (HahnModule.continuous_of_symm_smul (R := R) (V := V)).comp (Continuous.prodMk_left x)
  refine ⟨{ toFun := g
            map_add' := map_add g
            map_smul' := g.map_laurentSeries_smul (fun m ↦ h.comp (.prodMk_left m))
              hV hgX' },
    LinearMap.ext fun m ↦ ?_⟩
  simpa [hπ] using congr($hg m)

/-- A Tate module with a continuous action of `R⸨X⸩` is a finite projective module over `R⸨X⸩`,
and its topology is the standard one. -/
theorem IsTate.finite_and_projective_and_isLaurentModuleTopology [IsTate R M]
    (h : Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2) :
    Module.Finite R⸨X⸩ M ∧ Module.Projective R⸨X⸩ M ∧ IsLaurentModuleTopology R M := by
  obtain ⟨n, p, hp, hpo, hps⟩ := exists_isOpenMap_surjective h
  obtain ⟨s, hs⟩ := exists_comp_eq_id h hp hpo hps
  let e := (Pi.basisFun R (Fin n)).laurentSeriesEquiv
  have : Module.Finite R⸨X⸩ (HahnModule ℤ R (Fin n → R)) := .equiv e.symm
  have : Module.Projective R⸨X⸩ (HahnModule ℤ R (Fin n → R)) := .of_equiv e.symm
  exact ⟨.of_surjective p hps, .of_split s p hs,
    HahnModule.isLaurentModuleTopology.of_isQuotientMap (hpo.isQuotientMap hp hps)⟩

/-- **Drinfeld's theorem.** Let `M` be an `R⸨X⸩`-module with a topology. Then `M` is a Tate
`R`-module on which `R⸨X⸩` acts continuously if and only if `M` is finite and projective over `R⸨X⸩`
and has the standard topology. -/
theorem isTate_and_continuous_laurentSeries_smul_iff :
    (IsTate R M ∧
      Continuous fun p : HahnModule ℤ R R × M ↦ (HahnModule.of R).symm p.1 • p.2) ↔
      Module.Finite R⸨X⸩ M ∧ Module.Projective R⸨X⸩ M ∧ IsLaurentModuleTopology R M :=
  ⟨fun ⟨_, h⟩ ↦ IsTate.finite_and_projective_and_isLaurentModuleTopology h,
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

end TauCeti
