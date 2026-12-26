/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.Basic
import TauCeti.RingTheory.AdicCompletion.Basic

/-!
# Adic continuity as local constancy modulo the powers of the ideal

The `I`-adic topology on a commutative ring `R` is the initial topology of the quotient maps to
the discrete rings `R ⧸ I ^ (m + 1)` (`Ideal.adicTopology_eq_iInf_induced`). A map from a
topological space to `R` is therefore continuous for the `I`-adic topology exactly when each of
its reductions modulo `I ^ (m + 1)` is locally constant. This turns a continuity statement about a
ring that carries no topology instance into conditions that mention no topology on `R` at all,
which is how continuity is expressed for coefficient rings of deformation problems.

The same holds entrywise for families of invertible matrices: the entries of a family in `GL n R`
are all `I`-adically continuous exactly when its reductions in `GL n (R ⧸ I ^ (m + 1))` are
locally constant.

## Main results

* `Ideal.continuous_adicTopology_iff_forall_isLocallyConstant`: continuity for the `I`-adic
  topology is local constancy modulo every `I ^ (m + 1)`.
* `IsAdic.continuous_iff_forall_isLocallyConstant`: the same for a ring whose topology is
  `I`-adic.
* `IsAdic.exists_locallyConstant_forall_sub_mem`: every continuous function into such a ring is
  congruent modulo `I ^ n` to a locally constant one.
* `IsAdic.exists_continuousMap_forall_sub_mem`: if such a ring is `I`-adically precomplete, a
  sequence of continuous functions whose `m`th consecutive difference has values in `I ^ m` has a
  continuous limit.
* `Matrix.GeneralLinearGroup.isLocallyConstant_domRestrict_mkQ_of_forall_isLocallyConstant_map`:
  locally constant reductions of each matrix of a finite family `u_i : X → GL n R` modulo the
  powers of `p` give locally constant reductions of the family `(u_i(x))_i` modulo every
  `p ^ k ∏_i M_n(R)`.
* `Matrix.GeneralLinearGroup.forall_continuous_adicTopology_apply_iff`: the version for families
  of invertible matrices.
-/

public section

open Matrix
open scoped Topology

variable {X R : Type*} [TopologicalSpace X] [CommRing R]

/-- A map into a commutative ring `R` is continuous for the `I`-adic topology exactly when each of
its reductions modulo `I ^ (m + 1)` is locally constant. -/
theorem Ideal.continuous_adicTopology_iff_forall_isLocallyConstant (I : Ideal R) {f : X → R} :
    Continuous[_, I.adicTopology] f ↔
      ∀ m : ℕ, IsLocallyConstant fun x ↦ Ideal.Quotient.mk (I ^ (m + 1)) (f x) := by
  rw [Ideal.adicTopology_eq_iInf_induced, continuous_iInf_rng]
  refine forall_congr' fun m ↦ ?_
  let _ : TopologicalSpace (R ⧸ I ^ (m + 1)) := ⊥
  have : DiscreteTopology (R ⧸ I ^ (m + 1)) := discreteTopology_bot _
  rw [continuous_induced_rng, IsLocallyConstant.iff_continuous]
  exact Iff.rfl

/-- If the topology of `R` is `I`-adic, a map into `R` is continuous exactly when each of its
reductions modulo `I ^ (m + 1)` is locally constant. -/
theorem IsAdic.continuous_iff_forall_isLocallyConstant [TopologicalSpace R] {I : Ideal R}
    (hI : IsAdic I) {f : X → R} :
    Continuous f ↔ ∀ m : ℕ, IsLocallyConstant fun x ↦ Ideal.Quotient.mk (I ^ (m + 1)) (f x) := by
  rw [← Ideal.continuous_adicTopology_iff_forall_isLocallyConstant I]
  exact hI ▸ Iff.rfl

/-- If the topology of `R` is `I`-adic, every continuous function into `R` is pointwise congruent
modulo `I ^ n` to a locally constant one. -/
theorem IsAdic.exists_locallyConstant_forall_sub_mem [TopologicalSpace R] {I : Ideal R}
    (hI : IsAdic I) (n : ℕ) (f : C(X, R)) :
    ∃ l : LocallyConstant X R, ∀ x, f x - l x ∈ I ^ n := by
  -- Choose representatives which only depend on the class modulo `I ^ (n + 1)`.
  have hf := hI.continuous_iff_forall_isLocallyConstant.1 f.continuous n
  exact ⟨⟨_, hf.comp Quotient.out⟩, fun x ↦
    Ideal.pow_le_pow_right n.le_succ (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out _).symm)⟩

/-- If the topology of `R` is `I`-adic and `R` is `I`-adically precomplete, a sequence of continuous
functions `d m` with `d (m + 1) x - d m x ∈ I ^ m` for all `m` and `x` has a continuous limit `L`,
with `d m x - L x ∈ I ^ m` for all `m` and `x`. -/
theorem IsAdic.exists_continuousMap_forall_sub_mem [TopologicalSpace R] {I : Ideal R}
    [IsPrecomplete I R] (hI : IsAdic I) (d : ℕ → C(X, R))
    (hd : ∀ m x, d (m + 1) x - d m x ∈ I ^ m) :
    ∃ L : C(X, R), ∀ m x, d m x - L x ∈ I ^ m := by
  have hlim (x : X) : ∃ l : R, ∀ m, d m x - l ∈ (I ^ m • ⊤ : Submodule R R) :=
    IsPrecomplete.exists_forall_sub_mem_of_succ_sub_mem fun m ↦ by
      simpa only [smul_eq_mul, Ideal.mul_top] using hd m x
  choose L hL using hlim
  have hsub (m : ℕ) (x : X) : d m x - L x ∈ I ^ m := by
    simpa only [smul_eq_mul, Ideal.mul_top] using hL x m
  refine ⟨⟨L, hI.continuous_iff_forall_isLocallyConstant.2 fun m ↦ ?_⟩, hsub⟩
  have heq : (fun x ↦ Ideal.Quotient.mk (I ^ (m + 1)) (L x)) =
      fun x ↦ Ideal.Quotient.mk (I ^ (m + 1)) (d (m + 1) x) :=
    funext fun x ↦ (Ideal.Quotient.eq.2 (hsub (m + 1) x)).symm
  rw [heq]
  exact hI.continuous_iff_forall_isLocallyConstant.1 (d (m + 1)).continuous m

/-- **Locally constant reductions of a family of invertible matrices.** If the reduction of each
`u_i : X → GL n R` of a finite family to `GL n (R ⧸ p ^ (m + 1))` is locally constant on `D` for
every `m`, then the reduction of the family `(u_i(x))_i` modulo `p ^ k ∏_i M_n(R)` is locally
constant on `D` for every `k`. -/
theorem Matrix.GeneralLinearGroup.isLocallyConstant_domRestrict_mkQ_of_forall_isLocallyConstant_map
    {ι n : Type*} [Finite ι] [Fintype n] [DecidableEq n] {u : ι → X → GL n R} {p : R}
    {D : Set X}
    (hu : ∀ i m, IsLocallyConstant (D.domRestrict fun x ↦
      GeneralLinearGroup.map (Ideal.Quotient.mk (Ideal.span {p} ^ (m + 1))) (u i x))) (k : ℕ) :
    IsLocallyConstant (D.domRestrict fun x ↦ (Ideal.span {p} ^ k • ⊤ :
      Submodule R (ι → Matrix n n R)).mkQ fun i ↦ (u i x : Matrix n n R)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hev := Filter.eventually_all.mpr fun i ↦
    (IsLocallyConstant.iff_eventually_eq _).mp (hu i k) x
  filter_upwards [hev] with y hy
  -- The images of `(u_i(y))_i` and `(u_i(x))_i` agree when their difference is in `p ^ k M`.
  refine (Submodule.Quotient.eq _).mpr ?_
  -- Every entry of `u_i(y) - u_i(x)` is a multiple of `p ^ (k + 1)`.
  have hdvd (i : ι) (a b : n) : ∃ e, e * p ^ (k + 1) = u i y a b - u i x a b := by
    -- the `(a, b)` entries of the two reductions of `u_i` agree
    have hab : Ideal.Quotient.mk (Ideal.span {p} ^ (k + 1)) (u i y a b) =
        Ideal.Quotient.mk _ (u i x a b) := (GeneralLinearGroup.ext_iff _ _).mp (hy i) a b
    rw [Ideal.Quotient.eq, Ideal.span_singleton_pow] at hab
    exact Ideal.mem_span_singleton'.mp hab
  choose e he using hdvd
  have heq : (fun i ↦ (u i y : Matrix n n R)) - (fun i ↦ (u i x : Matrix n n R)) =
      p ^ k • fun i ↦ p • Matrix.of (e i) := by
    funext i
    ext a b
    simp only [Pi.sub_apply, Matrix.sub_apply, Pi.smul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, ← he]
    ring
  rw [heq]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self p) k)
    Submodule.mem_top

/-- The entries of a family of invertible matrices over `R` are all continuous for the `I`-adic
topology exactly when each reduction of the family to `GL n (R ⧸ I ^ (m + 1))` is locally
constant. -/
theorem Matrix.GeneralLinearGroup.forall_continuous_adicTopology_apply_iff {n : Type*} [Fintype n]
    [DecidableEq n] (I : Ideal R) {f : X → GL n R} :
    (∀ i j, Continuous[_, I.adicTopology] fun x ↦ f x i j) ↔
      ∀ m : ℕ, IsLocallyConstant fun x ↦
        GeneralLinearGroup.map (Ideal.Quotient.mk (I ^ (m + 1))) (f x) := by
  simp only [Ideal.continuous_adicTopology_iff_forall_isLocallyConstant I,
    IsLocallyConstant.iff_eventually_eq, GeneralLinearGroup.ext_iff, GeneralLinearGroup.map_apply,
    Filter.eventually_all]
  exact ⟨fun h m x i j ↦ h i j m x, fun h i j m x ↦ h m x i j⟩
