/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Indecomposable
public import TauCeti.RingTheory.Serial.Basic
public import TauCeti.RingTheory.Uniserial.Radical
import TauCeti.Algebra.Module.ProjectiveCover.Semiperfect
import TauCeti.LinearAlgebra.Dual.Opposite.Factorization
import TauCeti.LinearAlgebra.Dual.Opposite.Indecomposable
import TauCeti.LinearAlgebra.Pi.Section
import TauCeti.RingTheory.KrullSchmidt.Projection
import TauCeti.RingTheory.Uniserial.ProjectiveCover
import Mathlib.Data.Finset.Max

/-!
# Indecomposables over serial rings

Over a semiprimary Nakayama ring every finitely generated indecomposable left module is a
quotient of an indecomposable projective by a radical power. The proof works with a finite
projective cover and uses the opposite dual only on finitely generated projectives.

Write the cover as a map from a finite product of indecomposable projectives `P i`, with
kernel `K`. Choose a projection of `K` of maximal length. Cover its image by an indecomposable
projective `T` and lift to `K`. By right seriality, all components of the lift factor through
a single component. The length comparison forces this component to fill the corresponding
projection of `K`. Its factor maps give a section preserving the kernel. The resulting
quotient splits off and so is the entire indecomposable module.

## References

* D. Eisenbud and P. Griffith, *Serial Rings*, J. Algebra **17** (1971), Theorem 1.2.
* W. Crawley-Boevey, *Representations of Algebras* (2025), §1.11, p. 52.
-/

public section

namespace TauCeti

open CategoryTheory LinearMap

universe u v

variable {R : Type u} [Ring R]

section Projections

variable {ι : Type v} {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]

/-- If one component fills a projected submodule of maximal finite length, a component
through which all others factor also fills its projection. Its section preserves `K`. -/
private theorem exists_section_of_max_length
    {T : Type*} [AddCommGroup T] [Module R T]
    (K : Submodule R (∀ i, P i)) (f : T →ₗ[R] K) (i j : ι)
    (hj : ∀ k, ∃ a : P j →ₗ[R] P k,
      a ∘ₗ (proj j ∘ₗ (K.subtype ∘ₗ f)) = proj k ∘ₗ (K.subtype ∘ₗ f))
    (hi : Module.length R (K.map (proj j)) ≤ Module.length R (K.map (proj i)))
    (hfin : Module.length R (K.map (proj i)) ≠ ⊤)
    (hsurj : range (proj i ∘ₗ (K.subtype ∘ₗ f)) = K.map (proj i)) :
    ∃ s : P j →ₗ[R] ∀ k, P k, proj j ∘ₗ s = LinearMap.id ∧ (K.map (proj j)).map s ≤ K := by
  set g := K.subtype ∘ₗ f
  obtain ⟨a, ha⟩ := hj i
  obtain ⟨s, hs, hsg⟩ := g.exists_proj_comp_eq_id_of_forall_factor j hj
  have hg : range g ≤ K :=
    (LinearMap.range_comp_le_range f K.subtype).trans (Submodule.range_subtype _).le
  have hsub : range (proj j ∘ₗ g) ≤ K.map (proj j) := by
    rw [range_comp]
    exact Submodule.map_mono hg
  have hlen := Submodule.length_mono hsub
  have heq : range (proj j ∘ₗ g) = K.map (proj j) := by
    refine Submodule.eq_of_le_of_length_eq hsub (ne_top_of_le_ne_top hfin (hlen.trans hi))
      (le_antisymm hlen ?_)
    apply hi.trans
    rw [← hsurj, ← ha, LinearMap.range_comp]
    exact Module.length_le_of_surjective _ (a.submoduleMap_surjective _)
  refine ⟨s, hs, ?_⟩
  rw [← heq, ← LinearMap.range_comp, hsg]
  exact hg

variable [IsSemiprimaryRing R]

/-- A submodule of a nonempty finite product of uniserial projectives is preserved
by a projection onto a copy of one of the factors. -/
private theorem exists_section_preserving {n : ℕ} [Nonempty (Fin n)]
    {P : Fin n → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Projective R (P i)] (hR : IsLeftSerial Rᵐᵒᵖ)
    [∀ i, Std.Total (α := Submodule R (P i)) (· ≤ ·)] (K : Submodule R (∀ i, P i)) :
    ∃ (j : Fin n) (s : P j →ₗ[R] ∀ k, P k),
      proj j ∘ₗ s = LinearMap.id ∧ (K.map (proj j)).map s ≤ K := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ Module.length R (K.map (proj i))) Finset.univ_nonempty
  let q : K →ₗ[R] P i := proj i ∘ₗ K.subtype
  have hq : range q = K.map (proj i) := by
    unfold q
    rw [range_comp, Submodule.range_subtype]
  by_cases hz : range q = ⊥
  · refine ⟨i, LinearMap.single R P i, ?_, ?_⟩
    · exact LinearMap.proj_comp_single_same R P i
    · rw [← hq, hz, Submodule.map_bot]
      exact bot_le
  have := Submodule.nontrivial_iff_ne_bot.mpr hz
  have hlen := isFiniteLength_of_isSemiprimaryRing_of_total R (range q)
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hlen
  obtain ⟨T, _, _, p, hp, hT⟩ := exists_indecomposable_projectiveCover_of_total (R := R) (range q)
  have := hp.finite
  have := hp.projective
  obtain ⟨f, hf⟩ := Module.projective_lifting_property q.rangeRestrict p q.surjective_rangeRestrict
  have := hR.total (isIndecomposableModule_opDual_iff.mpr hT)
  obtain ⟨j, hj⟩ := exists_factor_through_of_total_opDual (P := P)
    (fun k ↦ proj k ∘ₗ (K.subtype ∘ₗ f))
  refine ⟨j, exists_section_of_max_length K f i j hj (hi j (Finset.mem_univ j)) ?_ ?_⟩
  · rw [← hq]
    exact Module.length_ne_top_iff.mpr hlen
  · have he : proj i ∘ₗ (K.subtype ∘ₗ f) = (range q).subtype ∘ₗ p := by
      rw [← hf, ← LinearMap.comp_assoc f q.rangeRestrict, subtype_comp_rangeRestrict]
      exact (LinearMap.comp_assoc f K.subtype (proj i)).symm
    rw [he, range_comp, range_eq_top.mpr hp.surjective, Submodule.map_subtype_top, hq]

end Projections

variable [IsSemiprimaryRing R]

/-- Over a semiprimary Nakayama ring, an indecomposable finitely generated module is
a quotient of a single indecomposable projective. The quotient may be the whole projective. -/
theorem IsNakayama.exists_indecomposable_projective_quotient (hR : IsNakayama R)
    (M : Type v) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : IsIndecomposableModule R M) :
    ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P) (U : Submodule R P),
      Module.Finite R P ∧ Module.Projective R P ∧ IsIndecomposableModule R P ∧
        Nonempty (M ≃ₗ[R] (P ⧸ U)) := by
  obtain ⟨n, P, _, _, N, p, f, hN, hp, -, hf⟩ :=
    exists_isProjectiveCover_pi_of_forall_isCoatom_exists_isProjectiveCover.{u, v, u}
      fun (N : Submodule R M) hN ↦ have := isSimpleModule_iff_isCoatom.2 hN
        exists_isProjectiveCover_of_isSimpleModule_of_isSemiperfectRing (M ⧸ N)
  have := hM.nontrivial
  have : Nonempty (Fin n) := by
    by_contra! he
    exact not_subsingleton M hf.surjective.subsingleton
  have (i : Fin n) := isSimpleModule_iff_isCoatom.mpr (hN i)
  have (i : Fin n) := (hp i).finite
  have (i : Fin n) := (hp i).projective
  have hP (i : Fin n) := (hp i).isIndecomposableModule
  have (i : Fin n) := hR.isLeftSerial.total (hP i)
  obtain ⟨j, s, hs, hk⟩ := exists_section_preserving hR.isLeftSerial_op (ker f)
  have := (hP j).nontrivial
  exact ⟨P j, _, _, (ker f).map (proj j), (hp j).finite, (hp j).projective, hP j,
    hM.nonempty_linearEquiv_quotient_of_section hf.surjective (proj j) s hs hk
      (hf.isSuperfluous_ker.map (proj j)).ne_top⟩

/-- **Radical quotient form of Nakayama's theorem.** Every finitely generated
indecomposable module over a semiprimary Nakayama ring is obtained by dividing an
indecomposable projective by a positive radical power, bounded by the projective length. -/
theorem IsNakayama.exists_projective_radical_quotient (hR : IsNakayama R)
    (M : ModuleCat.{u} R) [Module.Finite R M] (hM : Indecomposable M) :
    ∃ (P : ModuleCat.{u} R) (n : ℕ), Module.Finite R P ∧ Module.Projective R P ∧
      Indecomposable P ∧ 0 < n ∧ (n : ℕ∞) ≤ Module.length R P ∧
      Nonempty (M ≅ ModuleCat.of R (P ⧸ radicalPower R P n)) := by
  have h := (indecomposable_iff_isIndecomposableModule M).mp hM
  obtain ⟨P, _, _, U, hf, hp, hi, ⟨e⟩⟩ := hR.exists_indecomposable_projective_quotient M h
  have := hR.isLeftSerial.total hi
  have := h.nontrivial
  have : Nontrivial (P ⧸ U) := e.symm.toEquiv.nontrivial
  have hlen := isFiniteLength_of_isSemiprimaryRing_of_total R (P ⧸ U)
  let n := (Module.length R (P ⧸ U)).toNat
  have hn : (n : ℕ∞) = Module.length R (P ⧸ U) :=
    ENat.natCast_toNat (Module.length_ne_top_iff.mpr hlen)
  refine ⟨ModuleCat.of R P, n, hf, hp, (indecomposable_iff_isIndecomposableModule _).mpr hi,
    ?_, ?_, ?_⟩
  · exact ENat.natCast_lt_natCast.mp (by rw [hn]; exact Module.length_pos)
  · rw [hn]
    exact Module.length_le_of_surjective U.mkQ U.mkQ_surjective
  · -- The underlying module of `ModuleCat.of R P` is definitionally `P`.
    change Nonempty (M ≅ ModuleCat.of R (P ⧸ radicalPower R P n))
    have hU : radicalPower R P n = U := radicalPower_length_quotient R P U hlen
    rw [hU]
    exact ⟨e.toModuleIso⟩

end TauCeti
