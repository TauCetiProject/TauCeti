/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Module.LinearMap.Finite
import TauCeti.LinearAlgebra.Multilinear.Span
import TauCeti.LinearAlgebra.Pi.Range

/-!
# Linear maps into Noetherian modules

Let `A` be a semiring and `R` a ring acting on an `A`-module `M` through `A`-linear maps. If `P`
is finitely generated over `A` and `M` is Noetherian over `R`, then the `R`-module `Hom_A(P, M)`
is Noetherian, hence finitely generated: a surjection `A ^ n → P` embeds it in `M ^ n`
(`TauCeti.isNoetherian_linearMap_of_finite`). In particular, this applies when `R` is a
Noetherian ring and `M` is finitely generated over `R`. For example, for a finite group `G` the
`ℤ_p`-module of `ℤ_p[G]`-linear maps between finitely generated `ℤ_p[G]`-modules is finitely
generated. No freeness or projectivity is assumed, unlike Mathlib's `Module.Finite.linearMap`,
and `A` need not be commutative, unlike Mathlib's `isNoetherian_linearMap`. The same holds for
`A`-multilinear maps from finitely many finitely generated modules
(`TauCeti.isNoetherian_multilinearMap_of_finite`).

For any indexed family `v : ι → M` in a Noetherian `R`-module `M`, finitely many indices already
generate the full `R`-linear span of the family (`TauCeti.exists_finset_span_image_eq`).
A product of nontrivial modules which embeds into a Noetherian module has only finitely many
factors (`LinearMap.finite_of_injective_pi`).

When `R` is a commutative ring, `N` is a finitely generated `R`-module, and `M` is a Noetherian
`R`-module, `N →ₗ[R] M` is itself Noetherian (`isNoetherian_linearMap`). Applying finite-index
span stabilization to a family `φ : ι → N →ₗ[R] M` shows that the joint kernel of the whole family
already equals the joint kernel of finitely many of its members
(`TauCeti.exists_finset_iInf_ker_eq`). In particular, if the family separates points of `N`, a
finite subfamily already separates points of `N`
(`TauCeti.exists_finset_eq_zero_of_forall_apply_eq_zero`), and on any finitely generated submodule
`P` of a product `ι → M` into a Noetherian module, vanishing at a fixed finite set of coordinates
forces vanishing everywhere (`Submodule.exists_finset_eq_zero_of_apply_eq_zero`). Commutativity of
`R` is essential: over the first Weyl algebra `A₁(k)` in characteristic zero, `k[t]` is a simple
(hence Noetherian) left module while the evaluation maps `P ↦ P(tⁿ)` on the cyclic module `A₁(k)`
have trivial common kernel with every finite subintersection nonzero.

On a Noetherian `R`-submodule `F ⊆ D`, `ϖ`-torsion modulo an `A`-submodule `N ⊆ D` stabilizes at
a uniform power: there exists `k : ℕ` such that `ϖ ^ (k + 1) • z ∈ N` implies `ϖ ^ k • z ∈ N` for
every `z ∈ F` (`Submodule.exists_pow_smul_mem_of_pow_succ_smul_mem`), used for idempotent lifting
in `TauCeti/RingTheory/IntegralClosure/AbsolutelyIntegrallyClosed/LineCharts.lean`.

## References

* K. Buzzard, *Eigenvarieties*, in *L-functions and Galois representations*, London Math. Soc.
  Lecture Note Ser. 320 (2007), Lemma 2.2.

## Provenance

`Submodule.exists_pow_smul_mem_of_pow_succ_smul_mem` is adapted from
`src/Lib/Cohomology/ProperBaseChange/LineCharts.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti

/-- In a Noetherian module, the span of the range of an indexed family equals the span of its
image on some finite set of indices. -/
theorem exists_finset_span_image_eq (R : Type*) {M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [IsNoetherian R M] (v : ι → M) :
    ∃ S : Finset ι, Submodule.span R (v '' (S : Set ι)) = Submodule.span R (Set.range v) := by
  classical
  obtain ⟨T, hT, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (Set.range v)).1
      (IsNoetherian.noetherian _)
  rw [← Set.image_univ] at hT
  obtain ⟨S, -, hST⟩ := Finset.subset_set_image_iff.1 hT
  refine ⟨S, ?_⟩
  simpa only [← hST, Finset.coe_image] using hspan.symm

/-- A product of nontrivial modules which embeds into a Noetherian module has only finitely many
factors. -/
theorem _root_.LinearMap.finite_of_injective_pi {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [IsNoetherian R M] {T : ι → Type*} [∀ i, AddCommMonoid (T i)]
    [∀ i, Module R (T i)] [∀ i, Nontrivial (T i)] (e : (∀ i, T i) →ₗ[R] M)
    (he : Function.Injective e) : Finite ι := by
  classical
  refine WellFoundedGT.finite_of_iSupIndep (e.iSupIndep_range_comp_single he) fun i h ↦ ?_
  have := (e.equivRangeCompSingle he i).symm.toEquiv.nontrivial
  exact Submodule.nontrivial_iff_ne_bot.1 this h

section LinearMap

variable {R A P M : Type*} [Ring R] [Semiring A]
  [AddCommMonoid P] [Module A P] [AddCommGroup M] [Module A M] [Module R M] [SMulCommClass A R M]

/-- For `P` finitely generated over a semiring `A` and `M` Noetherian over a ring `R` whose
action commutes with `A`, the `R`-module of `A`-linear maps `P → M` is Noetherian. -/
instance isNoetherian_linearMap_of_finite [Module.Finite A P] [IsNoetherian R M] :
    IsNoetherian R (P →ₗ[A] M) := by
  obtain ⟨n, f, hf⟩ := exists_injective_linearMap_pi_of_finite R A P M
  exact isNoetherian_of_injective f hf

/-- For finitely many modules `Q i` finitely generated over a semiring `A` and `M` Noetherian over
a ring `R` whose action commutes with `A`, the `R`-module of `A`-multilinear maps from the `Q i` to
`M` is Noetherian. -/
instance isNoetherian_multilinearMap_of_finite {ι : Type*} [Finite ι] {Q : ι → Type*}
    [∀ i, AddCommMonoid (Q i)] [∀ i, Module A (Q i)] [∀ i, Module.Finite A (Q i)]
    [IsNoetherian R M] : IsNoetherian R ((Π i, Q i) →ₘₗ[A] M) := by
  choose k g hg using fun i ↦ Module.Finite.exists_fin (R := A) (M := Q i)
  -- A multilinear map is determined by its values on the generators `g i`.
  let Φ : ((Π i, Q i) →ₘₗ[A] M) →ₗ[R] ((∀ i, Fin (k i)) → M) :=
    { toFun T j := T fun i ↦ g i (j i)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine isNoetherian_of_injective Φ <| (injective_iff_map_eq_zero Φ).2 fun T hT ↦ ?_
  ext x
  refine (Submodule.mem_bot A).1 <| Submodule.span_le.2 ?_ <|
    T.map_mem_span_image_pi (fun i ↦ Set.range (g i)) fun i ↦ hg i ▸ Submodule.mem_top
  rintro _ ⟨y, hy, rfl⟩
  choose j hj using fun i ↦ hy i trivial
  simpa [Φ, hj] using congrFun hT j

end LinearMap

section CommRing

variable {R N M ι : Type*} [CommRing R] [AddCommGroup N] [AddCommGroup M]
  [Module R N] [Module R M] [Module.Finite R N] [IsNoetherian R M]

/-- **Joint-kernel stabilization**: for an indexed family of linear maps out of a finitely
generated module into a Noetherian module over a commutative ring, the intersection of all kernels
equals the intersection over a finite subset of indices (Buzzard, *Eigenvarieties*, Lemma 2.2). -/
theorem exists_finset_iInf_ker_eq (φ : ι → N →ₗ[R] M) :
    ∃ S : Finset ι, (⨅ i ∈ S, LinearMap.ker (φ i)) = ⨅ i, LinearMap.ker (φ i) := by
  obtain ⟨S, hS⟩ := exists_finset_span_image_eq R φ
  refine ⟨S, le_antisymm (fun x hx ↦ ?_) (iInf_mono fun i ↦ le_iInf fun _ ↦ le_rfl)⟩
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
  have hle : Submodule.span R (φ '' (S : Set ι)) ≤ LinearMap.ker (LinearMap.applyₗ x) := by
    rw [Submodule.span_le, Set.image_subset_iff]
    exact hx
  rw [hS] at hle
  intro i
  exact hle (Submodule.subset_span ⟨i, rfl⟩)

/-- If a family of linear maps out of a finitely generated module into a Noetherian module over a
commutative ring separates points, some finite subfamily already separates points. -/
theorem exists_finset_eq_zero_of_forall_apply_eq_zero (φ : ι → N →ₗ[R] M)
    (hsep : ∀ x, (∀ i, φ i x = 0) → x = 0) :
    ∃ S : Finset ι, ∀ x, (∀ i ∈ S, φ i x = 0) → x = 0 := by
  obtain ⟨S, hS⟩ := exists_finset_iInf_ker_eq φ
  refine ⟨S, fun x hx ↦ hsep x fun i ↦ ?_⟩
  have hx' : x ∈ ⨅ j, LinearMap.ker (φ j) := by
    rw [← hS]
    simpa only [Submodule.mem_iInf, LinearMap.mem_ker] using hx
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx'
  exact hx' i

end CommRing

end TauCeti

/-- **Finite-coordinate detection** (Buzzard, *Eigenvarieties*, Lemma 2.2): on a finitely
generated submodule of a product of copies of a Noetherian module over a commutative ring, some
finite set of coordinates detects zero. -/
theorem Submodule.exists_finset_eq_zero_of_apply_eq_zero {R M ι : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [IsNoetherian R M] (P : Submodule R (ι → M))
    [Module.Finite R P] :
    ∃ S : Finset ι, ∀ f ∈ P, (∀ i ∈ S, f i = 0) → f = 0 := by
  obtain ⟨S, hS⟩ := TauCeti.exists_finset_eq_zero_of_forall_apply_eq_zero
    (fun i : ι ↦ (LinearMap.proj i).comp P.subtype)
    (fun p hp ↦ Subtype.ext (funext hp))
  exact ⟨S, fun f hf hfS ↦ congrArg Subtype.val (hS ⟨f, hf⟩ hfS)⟩

/-- Stabilization of `ϖ`-torsion modulo an `A`-submodule `N ⊆ D` on a Noetherian `R`-submodule
`F ⊆ D`: there exists `k : ℕ` such that for every `z ∈ F`, `ϖ ^ (k + 1) • z ∈ N` implies
`ϖ ^ k • z ∈ N`. -/
theorem Submodule.exists_pow_smul_mem_of_pow_succ_smul_mem {R A D : Type*} [CommRing R]
    [CommRing A] [AddCommGroup D] [Algebra R A] [Module A D] [Module R D] [IsScalarTower R A D]
    (F : Submodule R D) [IsNoetherian R F] (N : Submodule A D) (ϖ : A) :
    ∃ k : ℕ, ∀ z : F, ϖ ^ (k + 1) • z.val ∈ N.restrictScalars R →
      ϖ ^ k • z.val ∈ N.restrictScalars R := by
  let chain (m : ℕ) : Submodule R F :=
    (N.restrictScalars R).comap (ϖ ^ m • F.subtype)
  obtain ⟨k, h_not_lt⟩ : ∃ k : ℕ, ¬chain (k + 1) > chain k := WellFounded.not_rel_apply_succ chain
  have h_mono : chain k ≤ chain (k + 1) := fun z hz ↦ by
    have h1 : ϖ • (ϖ ^ k • z.val) ∈ N := N.smul_mem ϖ hz
    simpa only [chain, Submodule.mem_comap, LinearMap.smul_apply, Submodule.coe_subtype,
      Submodule.restrictScalars_mem, pow_succ', mul_smul] using h1
  exact ⟨k, not_lt_iff_le_imp_ge.mp h_not_lt h_mono⟩
