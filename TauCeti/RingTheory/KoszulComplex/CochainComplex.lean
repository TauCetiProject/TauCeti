/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.RingTheory.KoszulComplex.Commuting

import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The Koszul complex of a commuting family as a cochain complex

Let `D : ι → Module.End R M` be a pairwise commuting family of endomorphisms of a module `M`,
indexed by a linearly ordered type `ι`. The Koszul cochains `Finset ι → M` and the Koszul
differential `d = ∑ⱼ e_j ∧ D j` of `TauCeti.RingTheory.KoszulComplex.Commuting` assemble into a
`ℤ`-indexed cochain complex of `R`-modules `K_M(D)` (`TauCeti.koszulCochainComplex`). Its term
in degree `n` is the module of cochains supported on index sets of cardinality `n`
(`TauCeti.koszulCochainsInt`), which is zero for `n < 0`; it does not depend on `D`. For
`ι = Fin d` this is the complex in degrees `0, …, d` with `K^q = M ⊗ ⋀^q(R^d)`, written in the
basis of exterior monomials `e_J`.

Indexing by all integers lets the Koszul complex be fed to constructions on `ℤ`-indexed cochain
complexes, such as the principal décalage `CochainComplex.principalDecalage`.

By Cartan's formula `d ∘ ι_i + ι_i ∘ d = D i`, the Koszul contraction `ι_i` is a null-homotopy of
`D i` acting on the coefficients. Consequently, if `E * D i = f • 1` for an endomorphism `E`
commuting with every `D j`, then `f` annihilates the cohomology of `K_M(D)`
(`TauCeti.smul_homology_koszulCochainComplex_eq_zero`); for scalars `D j = g j • 1` this says
that every `g i` annihilates Koszul cohomology, and so does every multiple of `g i`.

## Main definitions

* `TauCeti.koszulCochainsInt R ι M n`: the Koszul cochains of integer degree `n`.
* `TauCeti.koszulCochainComplex D hD`: the Koszul complex `K_M(D)` of a commuting family.

## Main results

* `TauCeti.koszulCochainComplex_d_apply`: the differential of `K_M(D)` is the Koszul
  differential.
* `TauCeti.isSMulRegular_koszulCochainComplex_X`: if `f` is a nonzerodivisor on `M`, it is one on
  every term of `K_M(D)`.
* `TauCeti.smul_homology_koszulCochainComplex_eq_zero`: if `E * D i = f • 1` with `E` commuting
  with the family, then `f` annihilates the cohomology of `K_M(D)`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128
  (2018), arXiv:1602.03148, Definitions 7.1–7.2 and Lemma 7.5.
-/

public section

open CategoryTheory Finset

universe u v w

namespace TauCeti

section Cochains

variable (R ι M : Type*) [Semiring R] [AddCommGroup M] [Module R M]

/-- The **Koszul cochains of integer degree `n`**: the families `ω : Finset ι → M` supported on
index sets of cardinality `n`. For `n < 0` there are no nonzero ones. -/
def koszulCochainsInt (n : ℤ) : Submodule R (Finset ι → M) where
  carrier := {ω | ∀ J : Finset ι, (#J : ℤ) ≠ n → ω J = 0}
  add_mem' hω hω' J hJ := by simp [hω J hJ, hω' J hJ]
  zero_mem' _ _ := rfl
  smul_mem' r ω hω J hJ := by simp [hω J hJ]

variable {R ι M}

@[simp]
theorem mem_koszulCochainsInt {n : ℤ} {ω : Finset ι → M} :
    ω ∈ koszulCochainsInt R ι M n ↔ ∀ J : Finset ι, (#J : ℤ) ≠ n → ω J = 0 :=
  Iff.rfl

/-- In a natural number degree, the integer-degree Koszul cochains are the Koszul cochains. -/
@[simp]
theorem koszulCochainsInt_natCast (q : ℕ) :
    koszulCochainsInt R ι M q = koszulCochains R ι M q := by
  ext ω
  simp

/-- In negative degrees there are no nonzero Koszul cochains. -/
theorem koszulCochainsInt_eq_bot {n : ℤ} (hn : n < 0) : koszulCochainsInt R ι M n = ⊥ :=
  eq_bot_iff.2 fun ω hω ↦ (Submodule.mem_bot R).2 <| funext fun J ↦
    hω J (by omega)

/-- Applying a zero-preserving map to the coefficients preserves the degree of a Koszul
cochain. -/
theorem comp_mem_koszulCochainsInt {N F : Type*} [AddCommGroup N] [Module R N] [FunLike F M N]
    [ZeroHomClass F M N] (E : F) {n : ℤ} {ω : Finset ι → M} (hω : ω ∈ koszulCochainsInt R ι M n) :
    E ∘ ω ∈ koszulCochainsInt R ι N n := fun J hJ ↦ by
  simp [hω J hJ]

variable [LinearOrder ι]

/-- The Koszul differential raises the integer degree of a cochain by one. -/
theorem koszulCochainDifferential_mem_koszulCochainsInt (D : ι → Module.End R M) {n : ℤ}
    {ω : Finset ι → M} (hω : ω ∈ koszulCochainsInt R ι M n) :
    koszulCochainDifferential D ω ∈ koszulCochainsInt R ι M (n + 1) := by
  intro J hJ
  rw [koszulCochainDifferential_apply]
  refine sum_eq_zero fun j hj ↦ ?_
  have := card_pos.2 ⟨j, hj⟩
  rw [hω (J.erase j) (by rw [card_erase_of_mem hj]; omega), map_zero, smul_zero]

/-- The Koszul contraction lowers the integer degree of a cochain by one. -/
theorem koszulCochainContraction_mem_koszulCochainsInt (i : ι) {n : ℤ} {ω : Finset ι → M}
    (hω : ω ∈ koszulCochainsInt R ι M n) :
    koszulCochainContraction R i ω ∈ koszulCochainsInt R ι M (n - 1) := by
  intro J hJ
  rw [koszulCochainContraction_apply]
  split_ifs with hi
  · rfl
  · rw [hω _ (by rw [card_insert_of_notMem hi]; omega), smul_zero]

end Cochains

section Complex

variable {R : Type u} [Ring R] {ι : Type w} [LinearOrder ι] {M : Type v} [AddCommGroup M]
  [Module R M] (D : ι → Module.End R M) (hD : Pairwise fun i j ↦ Commute (D i) (D j))

/-- The **Koszul complex `K_M(D)` of a commuting family of endomorphisms**, as a `ℤ`-indexed
cochain complex of `R`-modules: in degree `n` the Koszul cochains supported on index sets of
cardinality `n`, with the Koszul differential `d = ∑ⱼ e_j ∧ D j`.

The body is exposed so that the term of degree `n` is, definitionally, the submodule
`koszulCochainsInt R ι M n`: consumers build and read cochains as its elements
(`TauCeti.koszulCochainComplex_X`). -/
@[expose] noncomputable def koszulCochainComplex : CochainComplex (ModuleCat.{max w v} R) ℤ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (koszulCochainsInt R ι M n))
    (fun _ ↦ ModuleCat.ofHom ((koszulCochainDifferential D).restrict fun _ ↦
      koszulCochainDifferential_mem_koszulCochainsInt D))
    (fun _ ↦ by
      ext ω : 2
      exact Subtype.ext (koszulCochainDifferential_koszulCochainDifferential D hD ω.val))

/-- The terms of `K_M(D)` are the integer-degree Koszul cochains; they do not depend on `D`. -/
theorem koszulCochainComplex_X (n : ℤ) :
    (koszulCochainComplex D hD).X n = ModuleCat.of R (koszulCochainsInt R ι M n) :=
  (rfl)

/-- The differential of `K_M(D)` is the Koszul differential. -/
@[simp]
theorem koszulCochainComplex_d_apply {i j : ℤ} (hij : i + 1 = j)
    (ω : (koszulCochainComplex D hD).X i) :
    Subtype.val ((koszulCochainComplex D hD).d i j ω) =
      koszulCochainDifferential D (Subtype.val ω) := by
  subst hij
  simp only [koszulCochainComplex, CochainComplex.of_d, ModuleCat.hom_ofHom]
  rfl

/-- If `f` is a nonzerodivisor on `M`, it is a nonzerodivisor on every term of `K_M(D)`. -/
theorem isSMulRegular_koszulCochainComplex_X {f : R} (hM : IsSMulRegular M f) (n : ℤ) :
    IsSMulRegular ((koszulCochainComplex D hD).X n) f := fun _ _ h ↦
  Subtype.ext <| funext fun J ↦ hM congr($(congrArg Subtype.val h) J)

end Complex

section Annihilator

variable {R : Type u} [CommRing R] {ι : Type w} [LinearOrder ι] {M : Type v} [AddCommGroup M]
  [Module R M] (D : ι → Module.End R M) (hD : Pairwise fun i j ↦ Commute (D i) (D j))

/-- **Koszul cohomology is annihilated by the factors of the family.** If `E * D i = f • 1` for
an endomorphism `E` commuting with every `D j`, then `f` annihilates the cohomology of `K_M(D)`:
the Koszul contraction `ι_i`, followed by `E` on the coefficients, is a null-homotopy of
multiplication by `f`. -/
theorem smul_homology_koszulCochainComplex_eq_zero {f : R} (i : ι) (E : Module.End R M)
    (hE : ∀ j, Commute (D j) E) (hEf : E * D i = f • 1) {n : ℤ}
    (x : (koszulCochainComplex D hD).homology n) : f • x = 0 := by
  obtain ⟨z, rfl⟩ := (koszulCochainComplex D hD).moduleCat_homologyπ_surjective n x
  have hω := ((koszulCochainComplex D hD).iCycles n z).property
  set ω : Finset ι → M := Subtype.val ((koszulCochainComplex D hD).iCycles n z)
  have hdω : koszulCochainDifferential D ω = 0 :=
    (koszulCochainComplex_d_apply D hD rfl _).symm.trans
      (congrArg Subtype.val ((koszulCochainComplex D hD).moduleCat_d_iCycles_apply n (n + 1) z))
  rw [← map_smul, (koszulCochainComplex D hD).moduleCat_homologyπ_eq_zero_iff_exists_d_eq
    (CochainComplex.prev ℤ n)]
  refine ⟨⟨E ∘ koszulCochainContraction R i ω, comp_mem_koszulCochainsInt E
    (koszulCochainContraction_mem_koszulCochainsInt i hω)⟩,
    Subtype.ext ((koszulCochainComplex_d_apply D hD (sub_add_cancel n 1) _).trans ?_)⟩
  rw [map_smul]
  -- The term `(koszulCochainComplex D hD).X n` is the submodule `koszulCochainsInt R ι M n`, so
  -- the underlying cochain of `f • z` is `f • ω`; `Submodule.coe_smul` cannot be rewritten
  -- because the scalar multiplication is stated on the term of the complex.
  change koszulCochainDifferential D (E ∘ koszulCochainContraction R i ω) = f • ω
  rw [koszulCochainDifferential_comp_of_commute D hE, ← add_zero (koszulCochainDifferential D _),
    ← map_zero (koszulCochainContraction R i), ← hdω,
    koszulCochainDifferential_koszulCochainContraction_add]
  funext J
  simpa using congr($hEf (ω J))

end Annihilator

end TauCeti
