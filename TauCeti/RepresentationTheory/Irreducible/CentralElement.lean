/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Jacobson.Ring
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Irreducible

/-!
# Central elements of irreducible representations finitely generated over their powers

Over an algebraically closed field `k`, Schur's lemma makes every central element `z` of a group
`G` act by a scalar on a finite-dimensional irreducible representation
(`Representation.IsIrreducible.exists_forall_apply_eq_smul_of_mem_center`). This file replaces
finite dimension by a finiteness condition relative to `z`: it suffices that `V` is spanned by the
vectors `ρ (z ^ n) x` for `n ∈ ℤ` and `x` in a finite set, that is, that `V` is a finitely
generated module over the Laurent polynomials `k[z, z⁻¹]`. No cardinality assumption on `k` is
needed, so the statement applies over an algebraic closure of a finite field, where the countable
version of Schur's lemma is not available.

This is how one shows that the noncompact central subgroup of a group which is compact modulo its
centre up to finite index acts by a character on an irreducible representation: for the normaliser
of the Iwahori subgroup of `GL₂(ℚ_ℓ)`, the central element `w_ℓ² = -ℓ` and the two vectors `v` and
`w_ℓ v` for an Iwahori eigenvector `v` satisfy the hypothesis.

The proof: if `ρ z - c` is nonzero for every `c`, it is bijective for every `c` by Schur's lemma,
so `ρ z` has empty spectrum and every nonzero polynomial in `ρ z` is injective, by the spectral
mapping theorem over the algebraically closed field `k`. Let `M` be the
`k[X]`-module spanned by the finite set, with `X` acting by `ρ z`. Every vector of `V` is moved into
`M` by a power of `ρ z`, and `ρ z - 1` is surjective, so `M = (X - 1) M`. Nakayama's lemma then
gives a polynomial `r` with `r(1) = 1` killing `M`, which contradicts the injectivity of `r(ρ z)`.

Over an arbitrary field there need not be a scalar. Still, if `V` is finitely generated over the
group algebra of the central elements, some maximal ideal of that algebra kills it: the annihilator
of a simple quotient of `V`, since its elements act by equivariant maps that are not surjective.

## Main results

* `Representation.IsIrreducible.exists_forall_apply_eq_smul_of_mem_center_of_span_zpow`: a central
  element acts by a scalar on an irreducible representation spanned by the `ρ (z ^ n) x` with `x`
  in a finite set.
* `Representation.IsIrreducible.exists_isMaximal_forall_asAlgebraHom_eq_zero`: over any field `k`,
  if the operators of a commutative monoid `C` commute with an irreducible representation on the
  same space, which is finitely generated over `k[C]`, then a maximal ideal of `k[C]` kills that
  space.
* `Representation.IsIrreducible.finiteDimensional_of_forall_commute`: if `C` is moreover a finitely
  generated monoid, then the space is finite-dimensional over `k`.
-/

public section

open Polynomial
open scoped MonoidAlgebra

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- If the vectors `ρ (z ^ n) x`, for `n ∈ ℤ` and `x ∈ s`, span `V`, then every vector of `V` is
moved by a power of `ρ z` into the `k[X]`-span of `s`, with `X` acting by `ρ z`. -/
private theorem exists_pow_apply_mem_span (ρ : Representation k G V) (z : G) {s : Set V}
    (hspan : Submodule.span k (⋃ n : ℤ, ρ (z ^ n) '' s) = ⊤) (y : V) :
    ∃ N : ℕ, Module.AEval'.of (ρ z) ((ρ z ^ N) y) ∈
      Submodule.span k[X] (Module.AEval'.of (ρ z) '' s) := by
  set M := Submodule.span k[X] (Module.AEval'.of (ρ z) '' s)
  have hX (N : ℕ) {y : V} (hy : Module.AEval'.of (ρ z) y ∈ M) :
      Module.AEval'.of (ρ z) ((ρ z ^ N) y) ∈ M := by
    rw [← Module.End.smul_def, ← Module.AEval'.X_pow_smul_of]
    exact M.smul_mem _ hy
  induction hspan.ge (Submodule.mem_top (x := y)) using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, x, hx, rfl⟩ := by simpa only [Set.mem_iUnion, Set.mem_image] using hy
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (n.natAbs : ℤ) + n = m := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
    refine ⟨n.natAbs, ?_⟩
    have hpow : (ρ z ^ n.natAbs) (ρ (z ^ n) x) = (ρ z ^ m) x := by
      simp only [← map_pow, ← mul_apply_eq_comp, ← map_mul, ← zpow_natCast, ← zpow_add, hm]
    rw [hpow]
    exact hX _ (Submodule.subset_span ⟨x, hx, rfl⟩)
  | zero => exact ⟨0, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨N₁, hN₁⟩ := h₁
    obtain ⟨N₂, hN₂⟩ := h₂
    refine ⟨N₂ + N₁, ?_⟩
    have h₁' := hX N₂ hN₁
    have h₂' := hX N₁ hN₂
    rw [← mul_apply_eq_comp, ← pow_add] at h₁' h₂'
    rw [map_add, map_add]
    exact M.add_mem h₁' (by rwa [add_comm])
  | smul c y _ h =>
    obtain ⟨N, hN⟩ := h
    exact ⟨N, by simpa using M.smul_of_tower_mem c hN⟩

/-- **The Nakayama step.** Let `T` be an endomorphism such that `T - 1` is surjective and every
nonzero polynomial in `T` is injective. If every vector is moved by a power of `T` into the
`k[X]`-span `M` of a finite set `s`, with `X` acting by `T`, then `s` consists of zero vectors:
`M = (X - 1) M`, so some `r` with `r(1) = 1` kills `M`. -/
private theorem eq_zero_of_mem_of_surjective_sub_one {T : Module.End k V} {s : Set V}
    (hs : s.Finite) (hinj : ∀ p : k[X], p ≠ 0 → Function.Injective (aeval T p))
    (hsurj : Function.Surjective (T - 1 : Module.End k V))
    (hpow : ∀ y, ∃ N : ℕ, Module.AEval'.of T ((T ^ N) y) ∈
      Submodule.span k[X] (Module.AEval'.of T '' s)) {x : V} (hx : x ∈ s) : x = 0 := by
  let of := Module.AEval'.of T
  set M : Submodule k[X] (Module.AEval' T) := Submodule.span k[X] (of '' s)
  set I : Ideal k[X] := Ideal.span {X - 1}
  have hI (m : Module.AEval' T) (hm : m ∈ M) : (X - 1 : k[X]) • m ∈ I • M :=
    Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hm
  have hle : M ≤ I • M := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    have hxM : of x ∈ M := Submodule.subset_span ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨N, hN⟩ := hpow y
    -- `of x = (X - 1) • of (T ^ N y) - (X ^ N - 1) • of x`, and `X ^ N - 1` is a multiple of
    -- `X - 1`.
    have hgeom : ((X : k[X]) ^ N - 1) • of ((T - 1) y) =
        (X - 1 : k[X]) • ((∑ i ∈ Finset.range N, (X : k[X]) ^ i) • of ((T - 1) y)) := by
      rw [smul_smul, mul_geom_sum]
    have hcomm : of ((T ^ N) ((T - 1) y)) = (X - 1 : k[X]) • of ((T ^ N) y) := by
      rw [sub_smul, one_smul, Module.AEval'.X_smul_of, ← map_sub]
      exact congr_arg of <| LinearMap.congr_fun
        (((Commute.refl T).sub_right (Commute.one_right T)).pow_left N).eq y
    have key : of ((T - 1) y) =
        (X - 1 : k[X]) • of ((T ^ N) y) - ((X : k[X]) ^ N - 1) • of ((T - 1) y) := by
      rw [← hcomm, sub_smul, one_smul, Module.AEval'.X_pow_smul_of, Module.End.smul_def,
        sub_sub_cancel]
    rw [key, hgeom]
    exact (I • M).sub_mem (hI _ hN) (hI _ (M.smul_mem _ hxM))
  -- Nakayama's lemma gives `r` with `r ≡ 1` modulo `X - 1` killing `M`.
  obtain ⟨r, hr1, hr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I M
    (Submodule.fg_span (hs.image _)) hle
  have hr0 : r ≠ 0 := by
    rintro rfl
    have h := Ideal.mem_span_singleton.mp hr1
    rw [← map_one C, dvd_iff_isRoot] at h
    simp at h
  have h := hr (of x) (Submodule.subset_span ⟨x, hx, rfl⟩)
  rw [← Module.AEval.of_aeval_smul, LinearEquiv.map_eq_zero_iff] at h
  exact hinj r hr0 (by simpa using h)

/-- **A central element acts by a scalar on an irreducible representation that is finitely
generated over its powers.** Over an algebraically closed field `k`, let `z` be a central element
of `G` and `s` a finite set of vectors such that the vectors `ρ (z ^ n) x`, for `n ∈ ℤ` and
`x ∈ s`, span the irreducible representation `V`. Then `z` acts on `V` by a scalar. Neither finite
dimension of `V` nor uncountability of `k` is assumed. -/
theorem IsIrreducible.exists_forall_apply_eq_smul_of_mem_center_of_span_zpow [IsAlgClosed k]
    {ρ : Representation k G V} (hρ : ρ.IsIrreducible) {z : G} (hz : z ∈ Submonoid.center G)
    {s : Set V} (hs : s.Finite) (hspan : Submodule.span k (⋃ n : ℤ, ρ (z ^ n) '' s) = ⊤) :
    ∃ c : k, ∀ v, ρ z v = c • v := by
  by_contra! hne
  have := hρ.nontrivial
  -- By Schur's lemma, every `ρ z - c` is bijective.
  have hbij (c : k) : Function.Bijective (ρ z - algebraMap k (Module.End k V) c) := by
    let f := IntertwiningMap.centralMul ρ z hz - algebraMap k (IntertwiningMap ρ ρ) c
    have hf : ⇑f = ⇑(ρ z - algebraMap k (Module.End k V) c) := funext fun v ↦ by
      simp [f, Module.algebraMap_end_apply]
    rcases IsIrreducible.bijective_or_eq_zero f with h | h
    · rwa [← hf]
    · obtain ⟨v, hv⟩ := hne c
      refine absurd ?_ hv
      simpa [hf, sub_eq_zero, Module.algebraMap_end_apply] using DFunLike.congr_fun h v
  -- So `ρ z` has empty spectrum, and every nonzero polynomial in `ρ z` is bijective by the
  -- spectral mapping theorem.
  have hσ : spectrum k (ρ z) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun c ↦
    spectrum.notMem_iff.mpr <| by
      simpa using ((Module.End.isUnit_iff _).mpr (hbij c)).neg
  have hinj (p : k[X]) (hp : p ≠ 0) : Function.Injective (aeval (ρ z) p) := by
    refine ((Module.End.isUnit_iff _).mp ?_).injective
    rcases le_or_gt p.degree 0 with hdeg | hdeg
    · rw [eq_C_of_degree_le_zero hdeg, aeval_C]
      refine (IsUnit.mk0 _ fun h ↦ hp ?_).map _
      rw [eq_C_of_degree_le_zero hdeg, h, map_zero]
    · refine (spectrum.zero_notMem_iff k).mp ?_
      simp [spectrum.map_polynomial_aeval_of_degree_pos (ρ z) p hdeg, hσ]
  have h0 {x : V} (hx : x ∈ s) : x = 0 := eq_zero_of_mem_of_surjective_sub_one hs hinj
    (by simpa using (hbij 1).2) (exists_pow_apply_mem_span ρ z hspan) hx
  -- But some vector of `s` is nonzero, since `s` spans the nonzero space `V` over `k[z, z⁻¹]`.
  have : Submodule.span k (⋃ n : ℤ, ρ (z ^ n) '' s) = ⊥ := by
    refine Submodule.span_eq_bot.mpr ?_
    simp only [Set.mem_iUnion, Set.mem_image]
    rintro _ ⟨n, x, hx, rfl⟩
    rw [h0 hx, map_zero]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (by simpa [this] using hspan.ge (Submodule.mem_top (x := v)))

/-- **A commutative monoid acting by endomorphisms of an irreducible representation is killed by a
maximal ideal.** Let `ρ` be an irreducible representation, and `ζ` a representation of a
commutative monoid `C` on the same space whose operators commute with those of `ρ`. If `ζ` is
finitely generated over `k[C]`, then some maximal ideal of `k[C]` acts on it by zero. No
finiteness over `k` is assumed. -/
theorem IsIrreducible.exists_isMaximal_forall_asAlgebraHom_eq_zero {k G C V : Type*} [Field k]
    [Monoid G] [CommMonoid C] [AddCommGroup V] [Module k V] {ρ : Representation k G V}
    [ρ.IsIrreducible] (ζ : Representation k C V) [Module.Finite k[C] ζ.asModule]
    (h : ∀ g z, Commute (ρ g) (ζ z)) :
    ∃ m : Ideal k[C], m.IsMaximal ∧ ∀ r ∈ m, ζ.asAlgebraHom r = 0 := by
  have := ‹ρ.IsIrreducible›.nontrivial
  have : Nontrivial ζ.asModule := ζ.asModuleEquiv.symm.injective.nontrivial
  -- Take the annihilator of a simple quotient `ζ.asModule ⧸ N`.
  obtain ⟨N, hN⟩ := IsCoatomic.exists_coatom (Submodule k[C] ζ.asModule)
  have := isSimpleModule_iff_isCoatom.2 hN
  refine ⟨Module.annihilator k[C] (ζ.asModule ⧸ N), IsSimpleModule.annihilator_isMaximal,
    fun r hr ↦ ?_⟩
  -- Its elements act by equivariant maps for `ρ` which are not surjective, hence zero.
  let Φ : ρ.IntertwiningMap ρ := (ζ.asAlgebraHom r).intertwiningMap_of_isIntertwiningMap ρ ρ
    fun g x ↦ (LinearMap.congr_fun (ζ.commute_asAlgebraHom_of_forall_commute (h g) r) x).symm
  refine (IsIrreducible.surjective_or_eq_zero Φ).elim (fun hΦ ↦ (hN.1 ?_).elim) fun hΦ ↦
    LinearMap.ext fun w ↦ by simpa [Φ] using DFunLike.congr_fun hΦ w
  refine Submodule.eq_top_iff'.2 fun x ↦ ?_
  obtain ⟨w, hw⟩ := hΦ (ζ.asModuleEquiv x)
  have hx : x = r • ζ.asModuleEquiv.symm w := ζ.asModuleEquiv.injective (by
    rw [asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, ← hw, LinearMap.toIntertwiningMap])
  rw [hx, ← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
  exact Module.mem_annihilator.1 hr _

/-- **An irreducible representation that is finitely generated over commuting operators is
finite-dimensional.** Let `ρ` be an irreducible representation over any field `k`, and `ζ` a
representation of a finitely generated commutative monoid `C` on the same space whose operators
commute with those of `ρ`. If `ζ` is finitely generated over `k[C]`, then the space is
finite-dimensional: it is killed by a maximal ideal of `k[C]`, whose residue field is finite over
`k` by Zariski's lemma. -/
theorem IsIrreducible.finiteDimensional_of_forall_commute {k G C V : Type*} [Field k] [Monoid G]
    [CommMonoid C] [Monoid.FG C] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    [ρ.IsIrreducible] (ζ : Representation k C V) [Module.Finite k[C] ζ.asModule]
    (h : ∀ g z, Commute (ρ g) (ζ z)) : FiniteDimensional k V := by
  obtain ⟨m, hm, h0⟩ := IsIrreducible.exists_isMaximal_forall_asAlgebraHom_eq_zero ζ h
  let _ : Field (k[C] ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (k[C] ⧸ m) := finite_of_finite_type_of_isJacobsonRing k _
  -- So `V` is a finitely generated vector space over the residue field `k[C] ⧸ m`.
  have htors : Module.IsTorsionBySet k[C] ζ.asModule m := fun x r ↦ ζ.asModuleEquiv.injective <| by
    rw [asModuleEquiv_map_smul, h0 r r.property, LinearMap.zero_apply, map_zero]
  let _ : Module (k[C] ⧸ m) ζ.asModule := htors.module
  have : IsScalarTower k[C] (k[C] ⧸ m) ζ.asModule := htors.isScalarTower
  have : IsScalarTower k (k[C] ⧸ m) ζ.asModule := htors.isScalarTower
  have : Module.Finite (k[C] ⧸ m) ζ.asModule := .of_restrictScalars_finite k[C] _ _
  have : Module.Finite k ζ.asModule := .trans (k[C] ⧸ m) _
  exact .equiv ζ.asModuleEquiv

end Representation
