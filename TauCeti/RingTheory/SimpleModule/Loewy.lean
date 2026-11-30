/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.RingTheory.SimpleModule.Socle
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Atoms

/-!
# The socle filtration and functoriality of the socle

The **socle filtration** (ascending Loewy series) `TauCeti.socleFiltration R M` of an `R`-module
`M` is defined inductively by `socleFiltration R M 0 = ⊥` and
`socleFiltration R M (n + 1) = (socle R (M ⧸ socleFiltration R M n)).comap mkQ`.

This file also records functoriality of `TauCeti.socle` and `TauCeti.socleFiltration`: bijective
semilinear maps over a surjective ring homomorphism carry the socle and every filtration step onto
the corresponding submodule; in particular linear equivalences preserve them, and restricting
scalars along a surjective ring homomorphism keeps the underlying subsets unchanged. The filtration
is monotone, its consecutive subquotients are semisimple, the first step reaches `⊤` exactly when
the module is semisimple, every module of finite length reaches `⊤` in finitely many steps, and a
finite-dimensional module over a `k`-algebra reaches `⊤` by step `finrank k M`.

## Main definitions

* `TauCeti.socleFiltration`: the ascending socle filtration of a module.

## Main results

* `LinearMap.map_socle_of_bijective`, `LinearEquiv.map_socle`, `LinearEquiv.comap_socle`:
  bijective semilinear maps over surjective ring homomorphisms and linear equivalences preserve the
  socle.
* `RingHom.mem_socle_iff_of_surjective`: restricting scalars along a surjective ring homomorphism
  preserves membership in the socle.
* `TauCeti.monotone_socleFiltration`: the socle filtration is monotone.
* `TauCeti.isSemisimpleModule_socleFiltration_quotient`: consecutive graded pieces of the socle
  filtration are semisimple.
* `LinearMap.map_socleFiltration_of_bijective`, `LinearEquiv.map_socleFiltration`,
  `LinearEquiv.comap_socleFiltration`: bijective semilinear maps and linear equivalences preserve
  the socle filtration.
* `RingHom.mem_socleFiltration_iff_of_surjective`: restricting scalars along a surjective ring
  homomorphism preserves membership in every step of the socle filtration.
* `TauCeti.socleFiltration_one_eq_top_iff`: the socle filtration has length at most one exactly
  for semisimple modules.
* `TauCeti.exists_socleFiltration_eq_top`: the socle filtration of a module of finite length
  reaches `⊤`.
* `TauCeti.socleFiltration_finrank_eq_top`: the socle filtration of a finite-dimensional module
  over a `k`-algebra reaches `⊤` by step `Module.finrank k M`.
-/

public section

namespace TauCeti

section SocleFunctoriality

variable {R S M N : Type*} [Ring R] [Ring S] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N]

/-- A bijective semilinear map over a surjective ring homomorphism carries the socle of its
domain onto the socle of its codomain. -/
theorem _root_.LinearMap.map_socle_of_bijective {σ : R →+* S} [RingHomSurjective σ]
    (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    (socle R M).map f = socle S N := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap]
    refine socle_le fun m hm ↦ ?_
    rw [← Submodule.map_le_iff_le_comap]
    refine le_socle ?_
    let fm : ↥m →ₛₗ[σ] ↥(m.map f) :=
      (f.comp m.subtype).codRestrict (m.map f) fun x ↦ Submodule.mem_map_of_mem x.property
    have hfm_bij : Function.Bijective fm := by
      refine ⟨fun a b h ↦ Subtype.ext (hf.1 (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ ?_⟩
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨⟨x, hx⟩, rfl⟩
    exact (LinearMap.isSimpleModule_iff_of_bijective (R := R) (S := S) (σ := σ)
      fm hfm_bij).mp hm
  · refine socle_le fun n hn ↦ ?_
    let fn : ↥(n.comap f) →ₛₗ[σ] ↥n := f.restrict fun _ hx ↦ hx
    have hfn_bij : Function.Bijective fn := by
      refine ⟨fun a b h ↦ Subtype.ext (hf.1 (congrArg Subtype.val h)), fun ⟨y, hy⟩ ↦ ?_⟩
      obtain ⟨x, rfl⟩ := hf.2 y
      exact ⟨⟨x, hy⟩, rfl⟩
    have hm : n.comap f ≤ socle R M :=
      le_socle ((LinearMap.isSimpleModule_iff_of_bijective fn hfn_bij).mpr hn)
    have hmap := Submodule.map_mono (f := f) hm
    rwa [Submodule.map_comap_eq_of_surjective hf.2] at hmap

/-- The preimage of the socle under a bijective semilinear map over a surjective ring homomorphism
is the socle of the domain. -/
theorem _root_.LinearMap.comap_socle_of_bijective {σ : R →+* S} [RingHomSurjective σ]
    (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    (socle S N).comap f = socle R M := by
  rw [← LinearMap.map_socle_of_bijective f hf, Submodule.comap_map_eq_of_injective hf.1]

/-- A linear equivalence carries the socle of its domain onto the socle of its codomain. -/
@[simp]
theorem _root_.LinearEquiv.map_socle {N : Type*} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    (socle R M).map (e : M →ₗ[R] N) = socle R N :=
  LinearMap.map_socle_of_bijective (e : M →ₗ[R] N) e.bijective

/-- The preimage of the socle under a linear equivalence is the socle of the domain. -/
@[simp]
theorem _root_.LinearEquiv.comap_socle {N : Type*} [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    (socle R N).comap (e : M →ₗ[R] N) = socle R M :=
  LinearMap.comap_socle_of_bijective (e : M →ₗ[R] N) e.bijective

/-- Pulling back an `S`-module structure along a surjective ring homomorphism preserves the socle:
a vector lies in the `R`-socle if and only if it lies in the `S`-socle. -/
theorem _root_.RingHom.mem_socle_iff_of_surjective [Module S M]
    (σ : R →+* S) (hσ : Function.Surjective σ) (h : ∀ (r : R) (m : M), σ r • m = r • m)
    (x : M) : x ∈ socle R M ↔ x ∈ socle S M := by
  have : RingHomSurjective σ := ⟨hσ⟩
  let f : M →ₛₗ[σ] M := ⟨⟨id, fun _ _ ↦ rfl⟩, fun r m ↦ (h r m).symm⟩
  have hf := LinearMap.comap_socle_of_bijective f Function.bijective_id
  simpa [f] using SetLike.ext_iff.mp hf.symm x

end SocleFunctoriality

/-! ### The socle filtration -/

section SocleFiltration

variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- **The ascending socle filtration** (Loewy series) of a module: `socleFiltration R M 0 = ⊥`,
and `socleFiltration R M (n + 1)` is the preimage of `socle R (M ⧸ socleFiltration R M n)` under
the quotient map. -/
@[expose] def socleFiltration : ℕ → Submodule R M
  | 0 => ⊥
  | n + 1 => (socle R (M ⧸ socleFiltration n)).comap (socleFiltration n).mkQ

@[simp]
theorem socleFiltration_zero : socleFiltration R M 0 = ⊥ := rfl

theorem socleFiltration_succ (n : ℕ) :
    socleFiltration R M (n + 1) =
      (socle R (M ⧸ socleFiltration R M n)).comap (socleFiltration R M n).mkQ := rfl

/-- The first step of the socle filtration is the socle itself. -/
@[simp]
theorem socleFiltration_one : socleFiltration R M 1 = socle R M := by
  rw [socleFiltration_succ, socleFiltration_zero,
    ← Submodule.coe_quotEquivOfEqBot_symm (⊥ : Submodule R M) rfl]
  exact ((Submodule.quotEquivOfEqBot (R := R) (M := M) ⊥ rfl).symm).comap_socle

/-- Each step of the socle filtration is contained in the next. -/
theorem socleFiltration_mono_succ (n : ℕ) :
    socleFiltration R M n ≤ socleFiltration R M (n + 1) := by
  rw [socleFiltration_succ]
  simpa [Submodule.ker_mkQ] using Submodule.comap_mono (f := (socleFiltration R M n).mkQ) bot_le

/-- **The socle filtration is monotone.** -/
theorem monotone_socleFiltration : Monotone (socleFiltration R M) :=
  monotone_nat_of_le_succ (socleFiltration_mono_succ R M)

variable {R M}

/-- The image of step `n + 1` in the quotient by step `n` is the socle of that quotient. -/
@[simp]
theorem map_socleFiltration_mkQ (n : ℕ) :
    (socleFiltration R M (n + 1)).map (socleFiltration R M n).mkQ =
      socle R (M ⧸ socleFiltration R M n) :=
  Submodule.map_comap_eq_of_surjective (socleFiltration R M n).mkQ_surjective _

/-- The `n`-th graded piece, viewed as the image of `socleFiltration R M (n + 1)` in
`M ⧸ socleFiltration R M n`, is semisimple. -/
instance isSemisimpleModule_map_socleFiltration_mkQ (n : ℕ) :
    IsSemisimpleModule R ((socleFiltration R M (n + 1)).map (socleFiltration R M n).mkQ) := by
  rw [map_socleFiltration_mkQ]
  exact isSemisimpleModule_socle

/-- **Every consecutive quotient of the socle filtration is semisimple.** -/
instance isSemisimpleModule_socleFiltration_quotient (n : ℕ) :
    IsSemisimpleModule R (↥(socleFiltration R M (n + 1)) ⧸
      Submodule.comap (socleFiltration R M (n + 1)).subtype (socleFiltration R M n)) := by
  let q : ↥(socleFiltration R M (n + 1)) →ₗ[R]
      ↥(socle R (M ⧸ socleFiltration R M n)) :=
    ((socleFiltration R M n).mkQ.comp (socleFiltration R M (n + 1)).subtype).codRestrict
      (socle R (M ⧸ socleFiltration R M n)) fun x ↦ by
        let y : M := x.val
        have hy : y ∈ socleFiltration R M (n + 1) := x.property
        rw [socleFiltration_succ] at hy
        exact hy
  have hq_surj : Function.Surjective q := fun y ↦ by
    obtain ⟨m, hm⟩ := (socleFiltration R M n).mkQ_surjective (y : M ⧸ socleFiltration R M n)
    exact ⟨⟨m, by simp [socleFiltration_succ, hm]⟩, Subtype.ext hm⟩
  have hker : LinearMap.ker q =
      Submodule.comap (socleFiltration R M (n + 1)).subtype (socleFiltration R M n) := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_comap, Subtype.ext_iff]
    change (socleFiltration R M n).mkQ (x : M) = 0 ↔ (x : M) ∈ socleFiltration R M n
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  have heqv : (↥(socleFiltration R M (n + 1)) ⧸
      Submodule.comap (socleFiltration R M (n + 1)).subtype (socleFiltration R M n)) ≃ₗ[R]
      ↥(socle R (M ⧸ socleFiltration R M n)) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (q.quotKerEquivOfSurjective hq_surj)
  exact IsSemisimpleModule.congr heqv

/-- A bijective semilinear map over a surjective ring homomorphism carries every step of the socle
filtration onto the corresponding step. -/
theorem _root_.LinearMap.map_socleFiltration_of_bijective {S N : Type*} [Ring S] [AddCommGroup N]
    [Module S N] {σ : R →+* S} [RingHomSurjective σ] (f : M →ₛₗ[σ] N)
    (hf : Function.Bijective f) (n : ℕ) :
    (socleFiltration R M n).map f = socleFiltration S N n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let fq : (M ⧸ socleFiltration R M n) →ₛₗ[σ] (N ⧸ socleFiltration S N n) :=
      (socleFiltration R M n).mapQ (socleFiltration S N n) f
        (Submodule.map_le_iff_le_comap.mp ih.le)
    have hfq_bij : Function.Bijective fq := by
      refine ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨x₀, rfl⟩ := (socleFiltration R M n).mkQ_surjective x
        obtain ⟨y₀, rfl⟩ := (socleFiltration R M n).mkQ_surjective y
        have h' : (socleFiltration S N n).mkQ (f x₀) = (socleFiltration S N n).mkQ (f y₀) := h
        simp only [Submodule.mkQ_apply, Submodule.Quotient.eq] at h' ⊢
        rw [← map_sub, ← ih] at h'
        obtain ⟨d, hd, hfd⟩ := Submodule.mem_map.mp h'
        exact hf.1 hfd ▸ hd
      · obtain ⟨y₀, rfl⟩ := (socleFiltration S N n).mkQ_surjective y
        obtain ⟨x₀, rfl⟩ := hf.2 y₀
        exact ⟨(socleFiltration R M n).mkQ x₀, rfl⟩
    ext y
    obtain ⟨x, rfl⟩ := hf.2 y
    have hmem : f x ∈ (socleFiltration R M (n + 1)).map f ↔ x ∈ socleFiltration R M (n + 1) := by
      rw [← Submodule.mem_comap, Submodule.comap_map_eq_of_injective hf.1]
    rw [hmem, socleFiltration_succ, socleFiltration_succ, Submodule.mem_comap,
      Submodule.mem_comap, ← LinearMap.comap_socle_of_bijective fq hfq_bij, Submodule.mem_comap]
    rfl

/-- The preimage of every step of the socle filtration under a bijective semilinear map over a
surjective ring homomorphism is the corresponding step of the domain's filtration. -/
theorem _root_.LinearMap.comap_socleFiltration_of_bijective {S N : Type*} [Ring S] [AddCommGroup N]
    [Module S N] {σ : R →+* S} [RingHomSurjective σ] (f : M →ₛₗ[σ] N)
    (hf : Function.Bijective f) (n : ℕ) :
    (socleFiltration S N n).comap f = socleFiltration R M n := by
  rw [← LinearMap.map_socleFiltration_of_bijective f hf n, Submodule.comap_map_eq_of_injective hf.1]

/-- A linear equivalence carries every step of the socle filtration onto the corresponding step. -/
@[simp]
theorem _root_.LinearEquiv.map_socleFiltration {N : Type*} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (n : ℕ) :
    (socleFiltration R M n).map (e : M →ₗ[R] N) = socleFiltration R N n :=
  LinearMap.map_socleFiltration_of_bijective (e : M →ₗ[R] N) e.bijective n

/-- The preimage of every step of the socle filtration under a linear equivalence is the
corresponding step of the domain's filtration. -/
@[simp]
theorem _root_.LinearEquiv.comap_socleFiltration {N : Type*} [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (n : ℕ) :
    (socleFiltration R N n).comap (e : M →ₗ[R] N) = socleFiltration R M n :=
  LinearMap.comap_socleFiltration_of_bijective (e : M →ₗ[R] N) e.bijective n

/-- Pulling back a module structure along a surjective ring homomorphism preserves every step of
the socle filtration. -/
theorem _root_.RingHom.mem_socleFiltration_iff_of_surjective {S : Type*} [Ring S] [Module S M]
    (σ : R →+* S) (hσ : Function.Surjective σ) (h : ∀ (r : R) (m : M), σ r • m = r • m)
    (n : ℕ) (x : M) : x ∈ socleFiltration R M n ↔ x ∈ socleFiltration S M n := by
  have : RingHomSurjective σ := ⟨hσ⟩
  let f : M →ₛₗ[σ] M := ⟨⟨id, fun _ _ ↦ rfl⟩, fun r m ↦ (h r m).symm⟩
  have hf := LinearMap.comap_socleFiltration_of_bijective f Function.bijective_id n
  simpa [f] using SetLike.ext_iff.mp hf.symm x

/-- For a semisimple module, every positive step of the socle filtration is `⊤`. -/
theorem socleFiltration_eq_top_of_isSemisimpleModule [IsSemisimpleModule R M] {n : ℕ}
    (hn : 1 ≤ n) : socleFiltration R M n = ⊤ :=
  top_unique <| (socleFiltration_one R M ▸ socle_eq_top (R := R) (M := M)).ge.trans
    (monotone_socleFiltration R M hn)

/-- The first step of the socle filtration is `⊤` if and only if the module is semisimple. -/
theorem socleFiltration_one_eq_top_iff :
    socleFiltration R M 1 = ⊤ ↔ IsSemisimpleModule R M := by
  rw [socleFiltration_one, socle_eq_top_iff]

/-- Every step of the socle filtration strictly below `⊤` is strictly smaller than the next,
provided the ambient module is Artinian. -/
theorem socleFiltration_lt_succ_of_lt_top [IsArtinian R M] {n : ℕ}
    (h : socleFiltration R M n < ⊤) :
    socleFiltration R M n < socleFiltration R M (n + 1) := by
  have : Nontrivial (M ⧸ socleFiltration R M n) :=
    Submodule.Quotient.nontrivial_iff.mpr h.ne
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule R (M ⧸ socleFiltration R M n))
  have hS_simple : IsSimpleModule R S := isSimpleModule_iff_isAtom.mpr hS
  have hsoc_ne : socle R (M ⧸ socleFiltration R M n) ≠ ⊥ :=
    ne_bot_of_gt (lt_of_lt_of_le hS.bot_lt (le_socle hS_simple))
  refine lt_of_le_of_ne (socleFiltration_mono_succ R M n) fun heq ↦ hsoc_ne ?_
  rw [← map_socleFiltration_mkQ n, ← heq]
  simp

/-- **The socle filtration of a module of finite length reaches `⊤`.** -/
theorem exists_socleFiltration_eq_top [IsNoetherian R M] [IsArtinian R M] :
    ∃ n, socleFiltration R M n = ⊤ := by
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance
    ⟨socleFiltration R M, monotone_socleFiltration R M⟩
  refine ⟨n, ?_⟩
  by_contra hne
  exact (socleFiltration_lt_succ_of_lt_top (lt_top_iff_ne_top.mpr hne)).ne
    (hn (n + 1) (Nat.le_succ n))

/-- Over a field `k` with `Algebra k R`, a finite-dimensional module reaches `⊤` in at most
`Module.finrank k M` steps of the socle filtration. -/
theorem socleFiltration_finrank_eq_top (k : Type*) [Field k] [Algebra k R]
    [Module k M] [IsScalarTower k R M] [FiniteDimensional k M] :
    socleFiltration R M (Module.finrank k M) = ⊤ := by
  have : IsArtinian R M := isArtinian_of_tower k inferInstance
  suffices h : ∀ n, socleFiltration R M n = ⊤ ∨
      n ≤ Module.finrank k ((socleFiltration R M n).restrictScalars k) by
    rcases h (Module.finrank k M) with htop | hle
    · exact htop
    · have htop : (socleFiltration R M (Module.finrank k M)).restrictScalars k = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (le_antisymm (Submodule.finrank_le
            ((socleFiltration R M (Module.finrank k M)).restrictScalars k)) hle)
      exact Submodule.eq_top_iff'.mpr fun x ↦ by
        change x ∈ (socleFiltration R M (Module.finrank k M)).restrictScalars k
        rw [htop]
        trivial
  intro n
  induction n with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ n ih =>
    rcases ih with htop | hle
    · exact Or.inl (top_unique (htop.ge.trans (monotone_socleFiltration R M (Nat.le_succ n))))
    · by_cases htop : socleFiltration R M n = ⊤
      · exact Or.inl (top_unique (htop.ge.trans (monotone_socleFiltration R M (Nat.le_succ n))))
      · refine Or.inr ?_
        have hlt : socleFiltration R M n < socleFiltration R M (n + 1) :=
          socleFiltration_lt_succ_of_lt_top (lt_top_iff_ne_top.mpr htop)
        have hlt' : (socleFiltration R M n).restrictScalars k <
            (socleFiltration R M (n + 1)).restrictScalars k :=
          (Submodule.restrictScalarsEmbedding k R M).strictMono hlt
        have hfin := Submodule.finrank_lt_finrank_of_lt hlt'
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hle hfin)

end SocleFiltration

end TauCeti
