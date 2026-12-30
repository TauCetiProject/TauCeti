/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Algebra.Module.Lattice.BaseChange
import TauCeti.NumberTheory.LocalField.Lattice
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Gluing
import TauCeti.Topology.Algebra.Module.DenseBaseChange

/-!
# Lattices at the completions of a Dedekind domain

Let `R` be a Dedekind domain with fraction field `K` and let `V` be a `K`-vector space. The
completion of an `R`-submodule `L` of `V` at a height one prime `v` is the `𝒪_v`-submodule `L_v` of
`K_v ⊗[K] V` spanned by `L` (`Submodule.completionAt`). It is the closure of `L` in the
module topology, and for a full lattice `L` it is a full lattice. Any two full lattices of `V` have
the same completion at almost all `v`.

The coefficient ring here is `𝒪_v = v.adicCompletionIntegers K`. The results on lattices over a
local field `E` are stated for the ring of integers `𝒪[E]` of its valuative relation. For `E = K_v`
the two rings have the same elements, and the two notions of full lattice agree as sets.

## Main declarations

* `Submodule.completionAt`: the completion of a submodule of `V` at `v`.
* `Submodule.isFullLattice_completionAt`: the completion of a full lattice is a full lattice.
* `Submodule.completionAt_span_range`: the completion of the lattice spanned by a basis.
* `Submodule.eventually_completionAt_eq`: two full lattices have the same completion at almost all
  places.
* `Submodule.coe_completionAt_eq_closure`: the completion of a submodule is its closure.
* `Submodule.IsFullLattice.exists_integer_coe_eq`,
  `Submodule.IsFullLattice.exists_adicCompletionIntegers_coe_eq`: full lattices over `𝒪_v` and over
  `𝒪[K_v]` are the same sets.

## References

* A. Weil, *Basic Number Theory*, Chapter V, §2.
-/

public section

open IsDedekindDomain Filter TensorProduct ValuativeRel
open scoped Topology

namespace Submodule

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]

section Integer

variable {v : HeightOneSpectrum R} {W : Type*} [AddCommGroup W] [Module (v.adicCompletion K) W]
  [Module (v.adicCompletionIntegers K) W] [Module 𝒪[v.adicCompletion K] W]
  [IsScalarTower (v.adicCompletionIntegers K) (v.adicCompletion K) W]
  [IsScalarTower 𝒪[v.adicCompletion K] (v.adicCompletion K) W]

/-- A full lattice over `𝒪_v = v.adicCompletionIntegers K` is, as a set, a full lattice over the
ring of integers `𝒪[K_v]` of the valuative relation of `K_v`. This makes the results on lattices
over local fields available for `K_v`. -/
theorem IsFullLattice.exists_integer_coe_eq (Λ : Submodule (v.adicCompletionIntegers K) W)
    [Λ.IsFullLattice (v.adicCompletion K)] :
    ∃ Λ' : Submodule 𝒪[v.adicCompletion K] W,
      Λ'.IsFullLattice (v.adicCompletion K) ∧ (Λ' : Set W) = Λ := by
  let e := v.integerEquivAdicCompletionIntegers (K := K)
  let : Algebra 𝒪[v.adicCompletion K] (v.adicCompletionIntegers K) := e.toRingHom.toAlgebra
  have : IsScalarTower 𝒪[v.adicCompletion K] (v.adicCompletionIntegers K) W :=
    .of_algebraMap_smul fun a x ↦ by
      rw [← algebraMap_smul (v.adicCompletion K) a x,
        ← algebraMap_smul (v.adicCompletion K) (algebraMap _ _ a) x]
      exact congr($(v.coe_integerEquivAdicCompletionIntegers a) • x)
  exact ⟨Λ.restrictScalars _, IsFullLattice.restrictScalars_of_surjective e.surjective Λ, rfl⟩

/-- A full lattice over the ring of integers `𝒪[K_v]` of the valuative relation of `K_v` is, as a
set, a full lattice over `𝒪_v = v.adicCompletionIntegers K`. -/
theorem IsFullLattice.exists_adicCompletionIntegers_coe_eq (Λ : Submodule 𝒪[v.adicCompletion K] W)
    [Λ.IsFullLattice (v.adicCompletion K)] :
    ∃ Λ' : Submodule (v.adicCompletionIntegers K) W,
      Λ'.IsFullLattice (v.adicCompletion K) ∧ (Λ' : Set W) = Λ := by
  let e := (v.integerEquivAdicCompletionIntegers (K := K)).symm
  let : Algebra (v.adicCompletionIntegers K) 𝒪[v.adicCompletion K] := e.toRingHom.toAlgebra
  have : IsScalarTower (v.adicCompletionIntegers K) 𝒪[v.adicCompletion K] W :=
    .of_algebraMap_smul fun a x ↦ by
      rw [← algebraMap_smul (v.adicCompletion K) a x,
        ← algebraMap_smul (v.adicCompletion K) (algebraMap _ _ a) x]
      exact congr($(v.coe_integerEquivAdicCompletionIntegers_symm a) • x)
  exact ⟨Λ.restrictScalars _, IsFullLattice.restrictScalars_of_surjective e.surjective Λ, rfl⟩

end Integer

variable {V : Type*} [AddCommGroup V] [Module K V] [Module R V]

variable (K) in
/-- The completion `L_v` of an `R`-submodule `L` of a `K`-vector space `V` at a height one prime
`v`: the `𝒪_v`-submodule of `K_v ⊗[K] V` spanned by the vectors `1 ⊗ x` with `x ∈ L`. -/
noncomputable def completionAt (L : Submodule R V) (v : HeightOneSpectrum R) :
    Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V) :=
  span (v.adicCompletionIntegers K) (TensorProduct.mk K (v.adicCompletion K) V 1 '' L)

/-- Unfolding lemma for `Submodule.completionAt`. -/
theorem completionAt_def (L : Submodule R V) (v : HeightOneSpectrum R) : L.completionAt K v =
    span (v.adicCompletionIntegers K) (TensorProduct.mk K (v.adicCompletion K) V 1 '' L) :=
  (rfl)

/-- An `𝒪_v`-submodule contains the completion of `L` at `v` exactly when it contains the vectors
`1 ⊗ x` with `x ∈ L`. -/
theorem completionAt_le_iff {L : Submodule R V} {v : HeightOneSpectrum R}
    {N : Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V)} :
    L.completionAt K v ≤ N ↔ ∀ x ∈ L, (1 : v.adicCompletion K) ⊗ₜ[K] x ∈ N := by
  rw [completionAt_def, span_le, Set.image_subset_iff]
  exact Iff.rfl

/-- The vectors `1 ⊗ x` with `x ∈ L` lie in the completion of `L`. -/
theorem one_tmul_mem_completionAt {L : Submodule R V} {x : V} (hx : x ∈ L)
    (v : HeightOneSpectrum R) : (1 : v.adicCompletion K) ⊗ₜ[K] x ∈ L.completionAt K v :=
  completionAt_le_iff.1 le_rfl x hx

/-- Completion at `v` is monotone. -/
@[gcongr]
theorem completionAt_mono {L M : Submodule R V} (h : L ≤ M) (v : HeightOneSpectrum R) :
    L.completionAt K v ≤ M.completionAt K v :=
  completionAt_le_iff.2 fun _ hx ↦ one_tmul_mem_completionAt (h hx) v

variable [IsScalarTower R K V]

/-- An `𝒪_v`-submodule contains the completion at `v` of the `R`-span of `s` exactly when it
contains the vectors `1 ⊗ x` with `x ∈ s`. -/
theorem completionAt_span_le_iff {s : Set V} {v : HeightOneSpectrum R}
    {N : Submodule (v.adicCompletionIntegers K) (v.adicCompletion K ⊗[K] V)} :
    (span R s).completionAt K v ≤ N ↔ ∀ x ∈ s, (1 : v.adicCompletion K) ⊗ₜ[K] x ∈ N :=
  completionAt_le_iff.trans <| span_le (p := (N.restrictScalars R).comap
    ((TensorProduct.mk K (v.adicCompletion K) V 1).restrictScalars R))

/-- The completion of the lattice spanned by a basis `b` of `V` is spanned by the scalar extension
of `b`. -/
theorem completionAt_span_range {ι : Type*} (b : Module.Basis ι K V) (v : HeightOneSpectrum R) :
    (span R (Set.range b)).completionAt K v =
      span (v.adicCompletionIntegers K) (Set.range (b.baseChange (v.adicCompletion K))) := by
  refine le_antisymm (completionAt_span_le_iff.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    exact subset_span (Set.mem_range.2 ⟨i, Module.Basis.baseChange_apply _ b i⟩)
  · rintro _ ⟨i, rfl⟩
    rw [Module.Basis.baseChange_apply]
    exact one_tmul_mem_completionAt (subset_span (Set.mem_range_self i)) v

/-- The completion of a full lattice is a full lattice. -/
instance isFullLattice_completionAt (L : Submodule R V) [L.IsFullLattice K]
    (v : HeightOneSpectrum R) : (L.completionAt K v).IsFullLattice (v.adicCompletion K) :=
  (TensorProduct.isBaseChange K V (v.adicCompletion K)).isFullLattice_span_image L

/-- **Completions of lattices are comparable almost everywhere.** If `L` is finitely generated and
`M` spans `V` over `K`, then `L_v ⊆ M_v` for all but finitely many `v`. -/
theorem eventually_completionAt_le {L M : Submodule R V} (hL : L.FG)
    (hM : span K (M : Set V) = ⊤) :
    ∀ᶠ v : HeightOneSpectrum R in cofinite, L.completionAt K v ≤ M.completionAt K v := by
  filter_upwards [TauCeti.eventually_baseChange_le (K := K) hL hM] with v hv
  -- `L_v` is the image of `𝒪_v ⊗[R] L` in `K_v ⊗[K] V`
  let f : v.adicCompletionIntegers K ⊗[R] V →ₗ[v.adicCompletionIntegers K]
      v.adicCompletion K ⊗[K] V :=
    ((TensorProduct.mk K (v.adicCompletion K) V 1).restrictScalars R).liftBaseChange _
  refine completionAt_le_iff.2 fun x hx ↦ ?_
  have hle : (M.baseChange (v.adicCompletionIntegers K)).map f ≤ M.completionAt K v := by
    rw [map_le_iff_le_comap, baseChange_le_iff_le_comap]
    exact fun y hy ↦ by simpa [f] using one_tmul_mem_completionAt hy v
  simpa [f] using hle (mem_map_of_mem (hv (tmul_mem_baseChange_of_mem 1 hx)))

/-- **Two full lattices of `V` have the same completion at almost all places.** -/
theorem eventually_completionAt_eq (L M : Submodule R V) [L.IsFullLattice K] [M.IsFullLattice K] :
    ∀ᶠ v : HeightOneSpectrum R in cofinite, L.completionAt K v = M.completionAt K v := by
  filter_upwards [eventually_completionAt_le (IsLattice.fg K L)
      (IsFullLattice.span_eq_top (A := K) (M := M)),
    eventually_completionAt_le (IsLattice.fg K M)
      (IsFullLattice.span_eq_top (A := K) (M := L))] with v h₁ h₂
  exact le_antisymm h₁ h₂

/-- **A vector is integral at almost all places**: if `L` spans `V` over `K`, then `1 ⊗ x` lies in
`L_v` for all but finitely many `v`. -/
theorem eventually_one_tmul_mem_completionAt {L : Submodule R V} (hL : span K (L : Set V) = ⊤)
    (x : V) :
    ∀ᶠ v : HeightOneSpectrum R in cofinite,
      (1 : v.adicCompletion K) ⊗ₜ[K] x ∈ L.completionAt K v :=
  (eventually_completionAt_le (fg_span_singleton x) hL).mono fun v hv ↦
    hv (one_tmul_mem_completionAt (mem_span_singleton_self x) v)

/-- **The completion of an `R`-submodule `L` of `V` is the closure of `L`** in `K_v ⊗[K] V`, for the
module topology. Neither `L` nor `V` need be finitely generated. -/
theorem coe_completionAt_eq_closure (L : Submodule R V)
    (v : HeightOneSpectrum R) [TopologicalSpace (v.adicCompletion K ⊗[K] V)]
    [IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] V)] :
    (L.completionAt K v : Set (v.adicCompletion K ⊗[K] V)) =
      closure (TensorProduct.mk K (v.adicCompletion K) V 1 '' L) := by
  have : ContinuousAdd (v.adicCompletion K ⊗[K] V) :=
    IsModuleTopology.toContinuousAdd (v.adicCompletion K) _
  have : ContinuousSMul (v.adicCompletion K) (v.adicCompletion K ⊗[K] V) :=
    IsModuleTopology.toContinuousSMul _ _
  let C := closure (TensorProduct.mk K (v.adicCompletion K) V 1 '' L)
  have hC (r : R) {y : v.adicCompletion K ⊗[K] V} (hy : y ∈ C) :
      algebraMap R (v.adicCompletionIntegers K) r • y ∈ C := by
    refine map_mem_closure (f := fun y ↦ algebraMap R (v.adicCompletionIntegers K) r • y)
      ((continuous_const_smul (algebraMap R (v.adicCompletion K) r)).congr fun y ↦ ?_) hy ?_
    · rw [← algebraMap_smul (v.adicCompletion K) (algebraMap R (v.adicCompletionIntegers K) r) y,
        ← IsScalarTower.algebraMap_apply]
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨r • x, L.smul_mem r hx, by simp⟩
  refine subset_antisymm (fun y hy ↦ ?_) (closure_minimal subset_span ?_)
  · rw [SetLike.mem_coe, completionAt_def] at hy
    induction hy using span_induction with
    | mem y hy => exact subset_closure hy
    | zero => exact subset_closure ⟨0, L.zero_mem, by simp⟩
    | add y z _ _ hy hz =>
      refine map_mem_closure₂ continuous_add hy hz ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
      exact ⟨x + x', L.add_mem hx hx', map_add _ x x'⟩
    | smul a y _ hy =>
      -- `R` is dense in `𝒪_v` and `C` is closed and stable under `R`
      have hcont : Continuous fun a : v.adicCompletionIntegers K ↦ a • y :=
        (continuous_subtypeVal.smul continuous_const).congr fun a ↦
          algebraMap_smul (v.adicCompletion K) a y
      exact v.denseRange_algebraMap_adicCompletionIntegers.induction_on
        (p := fun a ↦ a • y ∈ C) a (isClosed_closure.preimage hcont) fun r ↦ hC r hy
  · -- `L_v` is also a submodule over the ring of integers of the valuative relation of `K_v`
    let N : Submodule 𝒪[v.adicCompletion K] (v.adicCompletion K ⊗[K] V) :=
      { (L.completionAt K v).toAddSubmonoid with
        smul_mem' a x hx := by
          have h := (L.completionAt K v).smul_mem (v.integerEquivAdicCompletionIntegers a) hx
          rw [← algebraMap_smul (v.adicCompletion K)] at h ⊢
          exact (congr($(v.coe_integerEquivAdicCompletionIntegers a) • x) :) ▸ h }
    exact N.isClosed_of_isValuativeTopology

end Submodule
