/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import TauCeti.Topology.Algebra.Module.FGContinuous.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import TauCeti.RepresentationTheory.RestrictScalars
import TauCeti.RingTheory.Filtration.FinitePeriod
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.FiniteModule

/-!
# Smoothness of continuous representations of groups with invertible pro-order

Let `R` be a noetherian `I`-adic ring with `I` contained in the Jacobson radical, for example
`R = ℤ_ℓ` with `I = (ℓ)`. Let `P` be a topological group whose pro-order is invertible in `R`
(`TauCeti.HasUnitProOrder`), for example a compact pro-`p` group with `p ≠ ℓ`. A continuous
representation of `P` over `R` is then smooth: every vector is fixed by an open subgroup of `P`.
Continuity is FG-continuity of the orbit maps (`TauCeti.FGContinuous`), so the module carries no
topology and need not be finitely generated, flat or separated.

This generalizes the classical fact that a continuous image of a pro-`p` group in an `ℓ`-adic
congruence subgroup is trivial, so that its continuous image in `GL_n(ℤ_ℓ)` is finite. The argument
is as follows. An FG-continuous orbit spans a finitely generated `R`-module `V` on which `P` acts
`I`-adically continuously. Let `N` be the kernel of the action on `V / IV`. If `x ∈ N`, then `x`
acts on `V / IⁿV` with finite period, equal to the index of an open normal subgroup, so invertible
in `R`. An endomorphism of `V / IⁿV` of invertible period that is the identity modulo `I` is the
identity (`Module.End.sub_mem_pow_smul_top_of_pow_eq_one`). So `N` acts trivially on `V`, and `N` is
open.

The hypothesis on the pro-order cannot be omitted: `ℤ_ℓ` acts continuously and faithfully on `ℤ_ℓ²`
by unipotent matrices.

## Main results

* `Representation.isSmooth_of_forall_isSmooth_quotientSMulTop`: a representation on a finitely
  generated `I`-adically Hausdorff module is smooth if its reductions modulo the powers of `I` are.
* `Representation.isSmooth_of_forall_fgContinuous`: a representation with FG-continuous orbit maps
  is smooth. For compact `P` the converse holds (`Representation.isSmooth_iff_forall_fgContinuous`).
* `MonoidHom.isOpen_ker_of_fgContinuous`: an FG-continuous homomorphism from `P` to an `R`-algebra
  has open kernel.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

open Topology TauCeti

namespace Representation

section Reduction

variable {R P V : Type*} [CommRing R] [Group P] [AddCommGroup V] [Module R V]
  {I : Ideal R} {ρ : Representation R P V}

/-- Let `ρ` be a representation of `P` on a finitely generated module `V` that is Hausdorff for the
`I`-adic topology, and suppose that the pro-order of `P` is invertible in the coefficient ring. If
the reductions of `ρ` modulo all powers of `I` are smooth, then `ρ` is smooth. In other words, every
`I`-adically continuous action of `P` on `V` is trivial on an open subgroup.

The proof shows that the kernel of `ρ` modulo `I` acts trivially on `V`. -/
theorem isSmooth_of_forall_isSmooth_quotientSMulTop [TopologicalSpace P] [IsHausdorff I V]
    [Module.Finite R V] (hP : HasUnitProOrder R P)
    (hρ : ∀ n : ℕ, IsSmooth (ρ.quotientSMulTop (I ^ n))) : IsSmooth ρ := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · have := Module.subsingleton R V
    infer_instance
  -- `N n` is the kernel of the action on `V / I ^ n V`. It is an open normal subgroup.
  let N (n : ℕ) : Subgroup P := (ρ.quotientSMulTop (I ^ n)).ker
  have hN {n : ℕ} {x : P} : x ∈ N n ↔ ∀ v, ρ x v - v ∈ I ^ n • (⊤ : Submodule R V) := by
    simp [N, MonoidHom.mem_ker, LinearMap.ext_iff, (Submodule.mkQ_surjective _).forall,
      Submodule.Quotient.eq]
  have hu (n : ℕ) : IsUnit ((N n).index : R) :=
    hP.isUnit_index_openNormalSubgroup ⟨⟨N n, (hρ n).isOpen_ker⟩, inferInstance⟩
  -- An element `x` of `N 1` lies in every `N n`: on `V / I ^ n V` it acts by an automorphism of
  -- period invertible in `R` that is the identity modulo `I`.
  have hle (n : ℕ) : N 1 ≤ N n := by
    intro x hx
    refine MonoidHom.mem_ker.2 (LinearMap.ext fun w ↦ sub_eq_zero.1 ?_)
    have h := Module.End.sub_mem_pow_smul_top_of_pow_eq_one I (ρ.quotientSMulTop (I ^ n) x) (hu n)
      (by rw [← map_pow]; exact MonoidHom.mem_ker.1 ((N n).pow_index_mem x))
      ((Submodule.mkQ_surjective _).forall.2 fun v ↦ by
        simpa [Submodule.map_smul''] using Submodule.mem_map_of_mem (f := Submodule.mkQ _)
          (show ρ x v - v ∈ I • (⊤ : Submodule R V) by simpa using hN.1 hx v)) w n
    rw [Ideal.stableFiltration_N, ← Submodule.range_mkQ, LinearMap.range_eq_map,
      ← Submodule.map_smul'', Submodule.mkQ_map_self] at h
    simpa using h
  refine ⟨fun v ↦ ?_⟩
  -- The stabilizer of `v` is the intersection of the open stabilizers `S n` of `v` modulo `I ^ n`.
  -- They contain `N 1`, which has finite index, so there are only finitely many of them.
  let S (n : ℕ) : Subgroup P := (ρ.quotientSMulTop (I ^ n)).stabilizer (Submodule.mkQ _ v)
  have hS {n : ℕ} {x : P} : x ∈ S n ↔ ρ x v - v ∈ I ^ n • (⊤ : Submodule R V) := by
    simp [S, Submodule.Quotient.eq]
  have hstab : (ρ.stabilizer v : Set P) = ⋂₀ Set.range fun n ↦ (S n : Set P) := by
    ext x
    simp only [Set.sInter_range, Set.mem_iInter, SetLike.mem_coe, hS, mem_stabilizer]
    exact ⟨fun h n ↦ by simp [h], fun h ↦
      sub_eq_zero.1 (IsHausdorff.haus ‹_› _ fun n ↦ SModEq.zero.2 (h n))⟩
  have : (N 1).FiniteIndex := ⟨fun h ↦ by simpa [h] using hu 1⟩
  have hfin : (Set.range fun n ↦ (S n : Set P)).Finite := by
    refine (Set.finite_range fun T : Subgroup (P ⧸ N 1) ↦
      (T.comap (QuotientGroup.mk' (N 1)) : Set P)).subset ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨(S n).map (QuotientGroup.mk' (N 1)), ?_⟩
    have h : N 1 ≤ S n := fun x hx ↦ hS.2 (hN.1 (hle n hx) v)
    simp only [Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' (N 1)).trans_le h)]
  rw [hstab]
  refine hfin.isOpen_sInter ?_
  rintro _ ⟨n, rfl⟩
  exact (hρ n).isOpen_stabilizer _

end Reduction

section FGContinuous

variable {R Λ P M : Type*} [CommRing R] [TopologicalSpace R] [Semiring Λ] [Group P]
  [TopologicalSpace P] [AddCommGroup M] [Module R M] [Module Λ M] [LinearMap.CompatibleSMul M M R Λ]
  {ρ : Representation Λ P M} [IsNoetherianRing R] {I : Ideal R}

/-- Let `R` be a noetherian `I`-adic ring with `I` in the Jacobson radical, and suppose that the
pro-order of `P` is invertible in `R`. A representation of `P` is smooth if all its orbit maps
`x ↦ ρ x m` are FG-continuous over `R`. -/
theorem isSmooth_of_forall_fgContinuous (hI : IsAdic I) (hIj : I ≤ Ring.jacobson R)
    (hP : HasUnitProOrder R P) (hρ : ∀ m, FGContinuous R (ρ · m)) : IsSmooth ρ := by
  refine ⟨fun m ↦ ?_⟩
  -- The orbit of `m` spans a finitely generated subrepresentation `V`.
  let V := cyclicSubrepresentation (ρ.restrictScalars R) m
  have : Module.Finite R V.toSubmodule := by
    obtain ⟨N, h, hN, -⟩ := fgContinuous_iff.1 (hρ m)
    have := isNoetherian_of_fg_of_noetherian N hN
    exact .of_fg <| Submodule.FG.of_le hN fun v hv ↦
      mem_of_mem_cyclicSubrepresentation (by simpa using h) hv
  have horb (v : V.toSubmodule) : FGContinuous R (V.toRepresentation · v) :=
    (hI.fgContinuous_comp_iff_of_injective _ V.toSubmodule.injective_subtype).1
      (by simpa [Subrepresentation.toRepresentation] using hρ v)
  have : IsSmooth V.toRepresentation := by
    have : IsHausdorff I V.toSubmodule := .of_le_jacobson _ _ hIj
    refine isSmooth_of_forall_isSmooth_quotientSMulTop (I := I) hP fun n ↦ ⟨fun v ↦ ?_⟩
    -- The orbit map of a class in `V / I ^ n V` is continuous for the discrete topology.
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
    let _ : TopologicalSpace V.toSubmodule := I.adicModuleTopology _
    have : IsModuleTopology R V.toSubmodule := ⟨hI.adicModuleTopology_eq_moduleTopology⟩
    let _ : TopologicalSpace (V.toSubmodule ⧸ I ^ n • (⊤ : Submodule R V.toSubmodule)) := ⊥
    have : DiscreteTopology (V.toSubmodule ⧸ I ^ n • (⊤ : Submodule R V.toSubmodule)) := ⟨rfl⟩
    convert (isOpen_discrete {Submodule.mkQ _ v}).preimage
      ((I.isOpenQuotientMap_mkQ_pow_smul_top n).continuous.comp
        (fgContinuous_iff_continuous.1 (horb v))) using 1
    ext
    simp
  convert IsSmooth.isOpen_stabilizer (ρ := V.toRepresentation)
    ⟨m, mem_cyclicSubrepresentation_self m⟩ using 1
  rw [V.stabilizer_toRepresentation]
  ext
  simp

/-- For a compact group `P` of invertible pro-order, a representation is smooth exactly when all its
orbit maps are FG-continuous. -/
theorem isSmooth_iff_forall_fgContinuous [SeparatelyContinuousMul P] [CompactSpace P]
    (hI : IsAdic I) (hIj : I ≤ Ring.jacobson R) (hP : HasUnitProOrder R P) :
    IsSmooth ρ ↔ ∀ m, FGContinuous R (ρ · m) :=
  ⟨fun _ m ↦ .of_isLocallyConstant (ρ.isLocallyConstant_orbit m),
    isSmooth_of_forall_fgContinuous hI hIj hP⟩

end FGContinuous

end Representation

/-- Let `R` be a noetherian `I`-adic ring with `I` in the Jacobson radical. An FG-continuous
homomorphism from a group `P` to the multiplicative monoid of an `R`-algebra has open kernel if the
pro-order of `P` is invertible in `R`. -/
theorem MonoidHom.isOpen_ker_of_fgContinuous {R P A : Type*} [CommRing R] [TopologicalSpace R]
    [IsNoetherianRing R] [Group P] [TopologicalSpace P] [Ring A] [Algebra R A] {I : Ideal R}
    {φ : P →* A} (hI : IsAdic I) (hIj : I ≤ Ring.jacobson R) (hP : HasUnitProOrder R P)
    (hφ : FGContinuous R φ) : IsOpen (φ.ker : Set P) := by
  -- Let `P` act on `A` by left multiplication. The stabilizer of `1` is the kernel of `φ`.
  let ρ : Representation R P A := (Algebra.lmul R A : A →* Module.End R A).comp φ
  have : ρ.IsSmooth := Representation.isSmooth_of_forall_fgContinuous hI hIj hP fun a ↦ by
    simpa [ρ] using hφ.map (LinearMap.mulRight R a)
  convert Representation.IsSmooth.isOpen_stabilizer (ρ := ρ) 1 using 1
  ext x
  simp [ρ, MonoidHom.mem_ker]
