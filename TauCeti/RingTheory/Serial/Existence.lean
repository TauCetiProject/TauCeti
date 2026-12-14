/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Indecomposable
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RingTheory.Jacobson.Semiperfect
public import TauCeti.RingTheory.Serial.Basic
import TauCeti.Algebra.Module.ProjectiveCover.Semiperfect
import TauCeti.LinearAlgebra.Dual.Opposite.Factorization
import TauCeti.LinearAlgebra.Dual.Opposite.Indecomposable
import TauCeti.RingTheory.KrullSchmidt.Projection
import TauCeti.RingTheory.Length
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

/-- A nonzero finitely generated uniserial module admits an indecomposable projective cover.
Indeed a projective cover also covers its simple top. -/
theorem exists_indecomposable_projectiveCover_of_total [IsSemiperfectRing R]
    (U : Type*) [AddCommGroup U] [Module R U] [Nontrivial U] [Module.Finite R U]
    [Std.Total (α := Submodule R U) (· ≤ ·)] :
    ∃ (T : Type u) (_ : AddCommGroup T) (_ : Module R T) (p : T →ₗ[R] U),
      IsProjectiveCover p ∧ IsIndecomposableModule R T := by
  obtain ⟨T, _, _, p, hp⟩ := exists_isProjectiveCover_of_isSemiperfectRing (R := R) U
  have := isSimpleModule_quotient_jacobson_of_total R U
  have h := hp.comp (Module.jacobson R U).mkQ_surjective (by
    rw [Submodule.ker_mkQ]
    exact isSuperfluous_jacobson)
  exact ⟨T, _, _, p, hp, h.isIndecomposableModule⟩

/-- If a component of a map to a product generates all components by postcomposition,
its projection admits a section carrying that component back to the given map. -/
private theorem exists_section_of_factorization {A : Type*} [Semiring A]
    {ι : Type*} {P : ι → Type*} [∀ i, AddCommMonoid (P i)] [∀ i, Module A (P i)]
    {T : Type*} [AddCommMonoid T] [Module A T] (f : T →ₗ[A] ∀ i, P i) (j : ι)
    (h : ∀ i, ∃ a : P j →ₗ[A] P i, a ∘ₗ (proj j ∘ₗ f) = proj i ∘ₗ f) :
    ∃ s : P j →ₗ[A] ∀ i, P i, proj j ∘ₗ s = LinearMap.id ∧ s ∘ₗ (proj j ∘ₗ f) = f := by
  classical
  choose a ha using h
  refine ⟨LinearMap.pi (Function.update a j LinearMap.id), ?_, ?_⟩
  · ext x
    exact LinearMap.congr_fun (Function.update_self j LinearMap.id a) x
  · ext x i
    change Function.update a j LinearMap.id i (f x j) = f x i
    by_cases hij : i = j
    · subst i
      rw [Function.update_self]
      rfl
    · rw [Function.update_of_ne hij]
      exact LinearMap.congr_fun (ha i) x

section Projections

variable {ι : Type v} [Finite ι] {P : ι → Type*} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
  [∀ i, Module.Projective R (P i)]

/-- Right seriality makes the components comparable after dualizing. If a component
already fills a projected submodule of maximal length, the component through which all
others factor also fills its projection. -/
private theorem exists_section_of_max_length
    {T : Type*} [AddCommGroup T] [Module R T] [Module.Finite R T]
    [Std.Total (α := Submodule Rᵐᵒᵖ (Module.Dual R T)) (· ≤ ·)]
    (K : Submodule R (∀ i, P i)) (f : T →ₗ[R] K) (i : ι)
    (hi : ∀ k, Module.length R (K.map (proj k)) ≤ Module.length R (K.map (proj i)))
    (hfin : Module.length R (K.map (proj i)) ≠ ⊤)
    (hsurj : range (proj i ∘ₗ (K.subtype ∘ₗ f)) = K.map (proj i)) :
    ∃ (j : ι) (s : P j →ₗ[R] ∀ k, P k),
      proj j ∘ₗ s = LinearMap.id ∧ (K.map (proj j)).map s ≤ K := by
  have : Nonempty ι := ⟨i⟩
  let g := K.subtype ∘ₗ f
  change range (proj i ∘ₗ g) = _ at hsurj
  obtain ⟨j, hj⟩ := exists_factor_through_of_total_opDual (P := P) (fun k ↦ proj k ∘ₗ g)
  obtain ⟨a, ha⟩ := hj i
  obtain ⟨s, hs, hsg⟩ := exists_section_of_factorization g j hj
  have hg : range g ≤ K :=
    (LinearMap.range_comp_le_range f K.subtype).trans (Submodule.range_subtype _).le
  have hsub : range (proj j ∘ₗ g) ≤ K.map (proj j) := by
    rw [range_comp]
    exact Submodule.map_mono hg
  have hlen := Submodule.length_mono hsub
  have heq : range (proj j ∘ₗ g) = K.map (proj j) := by
    refine Submodule.eq_of_le_of_length_eq hsub (ne_top_of_le_ne_top hfin (hlen.trans (hi j)))
      (le_antisymm hlen ?_)
    apply (hi j).trans
    rw [← hsurj, ← ha, LinearMap.range_comp]
    exact Module.length_le_of_surjective _ (a.submoduleMap_surjective _)
  refine ⟨j, s, hs, ?_⟩
  rw [← heq, ← LinearMap.range_comp, hsg]
  exact hg

variable [IsSemiprimaryRing R]

/-- A submodule of a nonempty finite product of uniserial projectives is preserved
by a projection onto a copy of one of the factors. -/
private theorem exists_section_preserving [Nonempty ι] (hR : IsLeftSerial Rᵐᵒᵖ)
    [∀ i, Std.Total (α := Submodule R (P i)) (· ≤ ·)] (K : Submodule R (∀ i, P i)) :
    ∃ (j : ι) (s : P j →ₗ[R] ∀ k, P k),
      proj j ∘ₗ s = LinearMap.id ∧ (K.map (proj j)).map s ≤ K := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ Module.length R (K.map (proj i))) Finset.univ_nonempty
  let q : K →ₗ[R] P i := proj i ∘ₗ K.subtype
  have hq : range q = K.map (proj i) := by
    unfold q
    rw [range_comp, Submodule.range_subtype]
  by_cases hz : range q = ⊥
  · refine ⟨i, LinearMap.single R P i, ?_, ?_⟩
    · ext x
      simp
    · rw [← hq, hz, Submodule.map_bot]
      exact bot_le
  have := Submodule.nontrivial_iff_ne_bot.mpr hz
  have hlen := isFiniteLength_of_isSemiprimaryRing_of_total R (range q)
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hlen
  obtain ⟨T, _, _, p, hp, hT⟩ := exists_indecomposable_projectiveCover_of_total (R := R) (range q)
  have := hp.finite
  have := hp.projective
  obtain ⟨f, hf⟩ := Module.projective_lifting_property q.rangeRestrict p q.surjective_rangeRestrict
  have := hR (Module.Dual R T) (isIndecomposableModule_opDual_iff.mpr hT)
  refine exists_section_of_max_length K f i (fun k ↦ hi k (Finset.mem_univ k)) ?_ ?_
  · rw [← hq]
    exact Module.length_ne_top_iff.mpr hlen
  · have he : proj i ∘ₗ (K.subtype ∘ₗ f) = (range q).subtype ∘ₗ p := by
      rw [← hf]
      rfl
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
  have (i : Fin n) := hR.1 (P i) (hP i)
  obtain ⟨j, s, hs, hk⟩ := exists_section_preserving hR.2 (ker f)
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
  have := hR.1 P hi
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
  · change Nonempty (M ≅ ModuleCat.of R (P ⧸ radicalPower R P n))
    rw [show radicalPower R P n = U from radicalPower_length_quotient R P U hlen]
    exact ⟨e.toModuleIso⟩

end TauCeti
