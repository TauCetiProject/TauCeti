/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.Algebra.Homology.HomologicalComplex.SMulDifferential
public import TauCeti.RingTheory.KoszulComplex.Commuting

import Mathlib.RingTheory.Regular.IsSMulRegular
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
* `TauCeti.koszulCochainComplexMap f hf`: the chain map `K_M(D) ⟶ K_N(D')` of a linear map
  `f : M → N` that intertwines the families `D` and `D'`.
* `TauCeti.koszulCochainComplexSMulDifferentialIso`: multiplying the differential of `K_M(D)` by a
  scalar `h` gives `K_M(h D)`.

## Main results

* `TauCeti.koszulCochainComplex_d_apply`: the differential of `K_M(D)` is the Koszul
  differential.
* `TauCeti.isSMulRegular_koszulCochainComplex_X`: if `f` is a nonzerodivisor on `M`, it is one on
  every term of `K_M(D)`.
* `TauCeti.isStrictlySupported_koszulCochainComplex`,
  `TauCeti.isStrictlyGE_koszulCochainComplex`: `K_M(D)` is concentrated in nonnegative
  degrees.
* `TauCeti.exists_koszulCochainsInt_apply_eq` and `TauCeti.exists_smul_eq_koszulCochainsInt_iff`:
  the coefficients of a cochain can be prescribed, and it is a multiple of a scalar exactly when all
  its coefficients are.
* `TauCeti.koszulCochainComplexMap_id` and `TauCeti.koszulCochainComplexMap_comp`: the chain map
  `K_M(D) ⟶ K_N(D')` is functorial in the linear map.
* `TauCeti.koszulCochainComplexMap_f_surjective` and
  `TauCeti.koszulCochainComplexMap_f_apply_eq_zero_iff`: if `f` is surjective, or has kernel `r M`,
  then so does the chain map in every degree.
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

/-- The **Koszul cochains of integer degree `n`**: in a natural number degree `q` these are the
Koszul cochains `koszulCochains R ι M q`, and in negative degrees there are none. -/
def koszulCochainsInt : ℤ → Submodule R (Finset ι → M)
  | (q : ℕ) => koszulCochains R ι M q
  | Int.negSucc _ => ⊥

variable {R ι M}

/-- In a natural number degree, the integer-degree Koszul cochains are the Koszul cochains. -/
@[simp]
theorem koszulCochainsInt_natCast (q : ℕ) :
    koszulCochainsInt R ι M q = koszulCochains R ι M q :=
  (rfl)

/-- In negative degrees there are no nonzero Koszul cochains. -/
theorem koszulCochainsInt_eq_bot {n : ℤ} (hn : n < 0) : koszulCochainsInt R ι M n = ⊥ := by
  obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hn.le
  cases k with
  | zero => omega
  | succ k => rfl

@[simp]
theorem mem_koszulCochainsInt {n : ℤ} {ω : Finset ι → M} :
    ω ∈ koszulCochainsInt R ι M n ↔ ∀ J : Finset ι, (#J : ℤ) ≠ n → ω J = 0 := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [koszulCochainsInt_eq_bot hn, Submodule.mem_bot, funext_iff]
    exact forall_congr' fun J ↦ ⟨fun h _ ↦ h, fun h ↦ h (by omega)⟩
  · lift n to ℕ using hn
    simp

/-- Applying a zero-preserving map to the coefficients preserves the degree of a Koszul
cochain. -/
theorem comp_mem_koszulCochainsInt {N F : Type*} [AddCommGroup N] [Module R N] [FunLike F M N]
    [ZeroHomClass F M N] (E : F) {n : ℤ} {ω : Finset ι → M} (hω : ω ∈ koszulCochainsInt R ι M n) :
    E ∘ ω ∈ koszulCochainsInt R ι N n := by
  rw [mem_koszulCochainsInt] at hω ⊢
  exact fun J hJ ↦ by simp [hω J hJ]

/-- Two Koszul cochains of integer degree `n` are equal if they have the same coefficients on the
index sets of cardinality `n`. -/
theorem koszulCochainsInt_ext {n : ℤ} {ω ω' : koszulCochainsInt R ι M n}
    (h : ∀ J : Finset ι, (#J : ℤ) = n → ω.val J = ω'.val J) : ω = ω' :=
  Subtype.ext <| funext fun J ↦ by
    by_cases hJ : (#J : ℤ) = n
    · exact h J hJ
    · rw [mem_koszulCochainsInt.mp ω.property J hJ, mem_koszulCochainsInt.mp ω'.property J hJ]

/-- The coefficients of a Koszul cochain of integer degree `n` on the index sets of cardinality `n`
can be prescribed. -/
theorem exists_koszulCochainsInt_apply_eq (n : ℤ) (m : Finset ι → M) :
    ∃ ω : koszulCochainsInt R ι M n, ∀ J : Finset ι, (#J : ℤ) = n → ω.val J = m J := by
  classical
  exact ⟨⟨fun J ↦ if (#J : ℤ) = n then m J else 0,
    mem_koszulCochainsInt.2 fun _ hJ ↦ ite_eq_right hJ⟩, fun _ hJ ↦ ite_eq_left hJ⟩

/-- A Koszul cochain is a multiple of a scalar `r` exactly when all its coefficients are. -/
theorem exists_smul_eq_koszulCochainsInt_iff {r : R} {n : ℤ} {ω : koszulCochainsInt R ι M n} :
    (∃ ν, r • ν = ω) ↔ ∀ J, ∃ m, r • m = ω.val J := by
  refine ⟨?_, fun H ↦ ?_⟩
  · rintro ⟨ν, rfl⟩ J
    exact ⟨ν.val J, by rw [Submodule.coe_smul, Pi.smul_apply]⟩
  · choose m hm using H
    obtain ⟨ν, hν⟩ := exists_koszulCochainsInt_apply_eq (R := R) n m
    exact ⟨ν, koszulCochainsInt_ext fun J hJ ↦ by
      rw [Submodule.coe_smul, Pi.smul_apply, hν J hJ, hm]⟩

variable [LinearOrder ι]

/-- The Koszul differential raises the integer degree of a cochain by one. -/
theorem koszulCochainDifferential_mem_koszulCochainsInt (D : ι → Module.End R M) {n : ℤ}
    {ω : Finset ι → M} (hω : ω ∈ koszulCochainsInt R ι M n) :
    koszulCochainDifferential D ω ∈ koszulCochainsInt R ι M (n + 1) := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [koszulCochainsInt_eq_bot hn, Submodule.mem_bot] at hω
    rw [hω, map_zero]
    exact zero_mem _
  · lift n to ℕ using hn
    rw [koszulCochainsInt_natCast] at hω
    rw [← Nat.cast_succ, koszulCochainsInt_natCast]
    exact koszulCochainDifferential_mem_koszulCochains D hω

/-- The Koszul contraction lowers the integer degree of a cochain by one. -/
theorem koszulCochainContraction_mem_koszulCochainsInt (i : ι) {n : ℤ} {ω : Finset ι → M}
    (hω : ω ∈ koszulCochainsInt R ι M n) :
    koszulCochainContraction R i ω ∈ koszulCochainsInt R ι M (n - 1) := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [koszulCochainsInt_eq_bot hn, Submodule.mem_bot] at hω
    rw [hω, map_zero]
    exact zero_mem _
  · lift n to ℕ using hn
    rw [koszulCochainsInt_natCast] at hω
    cases n with
    | zero =>
      rw [koszulCochainContraction_eq_zero_of_mem_koszulCochains_zero i hω]
      exact zero_mem _
    | succ q =>
      rw [Nat.cast_succ, add_sub_cancel_right, koszulCochainsInt_natCast]
      exact koszulCochainContraction_mem_koszulCochains i hω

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
  exact LinearMap.coe_restrict_apply _ _

/-- The scalar action on a term of `K_M(D)` is the scalar action on the underlying cochains. -/
@[simp]
theorem koszulCochainComplex_X_smul_val (r : R) {n : ℤ} (ω : (koszulCochainComplex D hD).X n) :
    Subtype.val (r • ω) = r • Subtype.val ω :=
  rfl

/-- The zero cochain of a term of `K_M(D)` has zero coefficients. -/
@[simp]
theorem koszulCochainComplex_X_zero_val {n : ℤ} :
    Subtype.val (0 : (koszulCochainComplex D hD).X n) = 0 :=
  rfl

/-- If `f` is a nonzerodivisor on `M`, it is a nonzerodivisor on every term of `K_M(D)`. -/
theorem isSMulRegular_koszulCochainComplex_X {f : R} (hM : IsSMulRegular M f) (n : ℤ) :
    IsSMulRegular ((koszulCochainComplex D hD).X n) f :=
  IsSMulRegular.submodule _ f (IsSMulRegular.pi fun _ ↦ hM)

/-- The complex `K_M(D)` is concentrated in nonnegative degrees. -/
instance isStrictlySupported_koszulCochainComplex :
    (koszulCochainComplex D hD).IsStrictlySupported ComplexShape.embeddingUpNat where
  isZero i hi := by
    rw [← ComplexShape.embeddingUpIntGE_zero, ComplexShape.notMem_range_embeddingUpIntGE_iff] at hi
    have : Subsingleton (koszulCochainsInt R ι M i) := by
      rw [koszulCochainsInt_eq_bot hi]
      infer_instance
    rw [koszulCochainComplex_X]
    exact ModuleCat.isZero_of_subsingleton _

/-- The complex `K_M(D)` is concentrated in degrees at least `0`. -/
instance isStrictlyGE_koszulCochainComplex :
    CochainComplex.IsStrictlyGE (koszulCochainComplex D hD) 0 :=
  (CochainComplex.isStrictlySupported_embeddingUpNat_iff_isStrictlyGE_zero _).1 inferInstance

section Map

variable {D hD} {N P : Type v} [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  {D' : ι → Module.End R N} {hD' : Pairwise fun i j ↦ Commute (D' i) (D' j)}
  {D'' : ι → Module.End R P} {hD'' : Pairwise fun i j ↦ Commute (D'' i) (D'' j)}

/-- **Functoriality of the Koszul complex in the coefficients**: a linear map `f : M → N` that
intertwines the commuting families `D` and `D'` induces a chain map `K_M(D) ⟶ K_N(D')`, which
applies `f` to every coefficient. -/
noncomputable def koszulCochainComplexMap (f : M →ₗ[R] N) (hf : ∀ i, f ∘ₗ D i = D' i ∘ₗ f) :
    koszulCochainComplex D hD ⟶ koszulCochainComplex D' hD' where
  f n := ModuleCat.ofHom <| (f.compLeft (Finset ι)).restrict fun _ hω ↦
    comp_mem_koszulCochainsInt f hω
  comm' i j hij := by
    ext ω : 2
    exact Subtype.ext <| (koszulCochainComplex_d_apply D' hD' hij _).trans <|
      (koszulCochainDifferential_comp f hf ω.val).trans <|
        congrArg (f ∘ ·) (koszulCochainComplex_d_apply D hD hij ω).symm

/-- The chain map `koszulCochainComplexMap f hf` applies `f` to every coefficient. -/
@[simp]
theorem koszulCochainComplexMap_f_apply_val (f : M →ₗ[R] N) (hf : ∀ i, f ∘ₗ D i = D' i ∘ₗ f)
    (n : ℤ) (ω : (koszulCochainComplex D hD).X n) :
    Subtype.val ((koszulCochainComplexMap (hD' := hD') f hf).f n ω) = f ∘ Subtype.val ω :=
  (rfl)

/-- The identity map of the coefficients induces the identity of the Koszul complex. -/
@[simp]
theorem koszulCochainComplexMap_id :
    koszulCochainComplexMap (hD := hD) (hD' := hD) LinearMap.id (fun _ ↦ rfl) = 𝟙 _ := by
  ext n ω : 3
  exact Subtype.ext (koszulCochainComplexMap_f_apply_val _ _ n ω)

/-- The chain map of a composite of linear maps is the composite of the chain maps. -/
@[reassoc (attr := simp)]
theorem koszulCochainComplexMap_comp (f : M →ₗ[R] N) (hf : ∀ i, f ∘ₗ D i = D' i ∘ₗ f)
    (g : N →ₗ[R] P) (hg : ∀ i, g ∘ₗ D' i = D'' i ∘ₗ g) :
    koszulCochainComplexMap (hD := hD) (hD' := hD') f hf ≫
        koszulCochainComplexMap (hD' := hD'') g hg =
      koszulCochainComplexMap (g ∘ₗ f) fun i ↦ by
        rw [LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc, hg, LinearMap.comp_assoc] := by
  ext n ω : 3
  exact Subtype.ext rfl

/-- A surjective linear map of coefficients induces surjections on the terms of the Koszul
complexes. -/
theorem koszulCochainComplexMap_f_surjective (f : M →ₗ[R] N) (hf : ∀ i, f ∘ₗ D i = D' i ∘ₗ f)
    (hsurj : Function.Surjective f) (n : ℤ) :
    Function.Surjective ((koszulCochainComplexMap (hD := hD) (hD' := hD') f hf).f n) := by
  intro ω
  choose m hm using fun J ↦ hsurj (Subtype.val ω J)
  obtain ⟨ν, hν⟩ := exists_koszulCochainsInt_apply_eq (R := R) n m
  refine ⟨ν, koszulCochainsInt_ext fun J hJ ↦ ?_⟩
  refine (congrFun (koszulCochainComplexMap_f_apply_val f hf n ν) J).trans ?_
  rw [Function.comp_apply, hν J hJ, hm]

/-- If the kernel of a linear map `f` of coefficients is `r M`, then the kernel of the induced map
on a term of the Koszul complexes consists of the multiples of `r`. -/
theorem koszulCochainComplexMap_f_apply_eq_zero_iff {r : R} {f : M →ₗ[R] N}
    {hf : ∀ i, f ∘ₗ D i = D' i ∘ₗ f} (hker : ∀ m, f m = 0 ↔ ∃ m', r • m' = m) {n : ℤ}
    {ω : (koszulCochainComplex D hD).X n} :
    (koszulCochainComplexMap (hD' := hD') f hf).f n ω = 0 ↔ ∃ ν, r • ν = ω := by
  refine Iff.trans ?_ exists_smul_eq_koszulCochainsInt_iff.symm
  refine Subtype.ext_iff.trans ?_
  simp [funext_iff, hker]

end Map

end Complex

section SMulDifferential

variable {R : Type u} [CommRing R] {ι : Type w} [LinearOrder ι] {M : Type v} [AddCommGroup M]
  [Module R M] {D D' : ι → Module.End R M} (hD : Pairwise fun i j ↦ Commute (D i) (D j))
  (hD' : Pairwise fun i j ↦ Commute (D' i) (D' j)) {h : R}

/-- Multiplying the differential of the Koszul complex of `D` by `h` gives the Koszul complex of
the family `h D`. -/
noncomputable def koszulCochainComplexSMulDifferentialIso (hDD' : ∀ i, D' i = h • D i) :
    (koszulCochainComplex D hD).smulDifferential h ≅ koszulCochainComplex D' hD' :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ Iso.refl ((koszulCochainComplex D hD).X n)) (by
    rintro n _ rfl
    obtain rfl : D' = h • D := funext hDD'
    ext ω : 2
    -- The components are identities, so the two composites are the differentials by definition.
    refine Subtype.ext ((koszulCochainComplex_d_apply _ hD' rfl ω).trans ?_)
    rw [koszulCochainDifferential_smul, LinearMap.smul_apply,
      ← koszulCochainComplex_d_apply D hD rfl ω, ← koszulCochainComplex_X_smul_val]
    exact congrArg Subtype.val (HomologicalComplex.smulDifferential_d_apply
      (K := koszulCochainComplex D hD) h ω).symm)

/-- The isomorphism does not change the underlying cochain. -/
@[simp]
theorem koszulCochainComplexSMulDifferentialIso_hom_f_apply_val (hDD' : ∀ i, D' i = h • D i)
    {n : ℤ} (ω : (koszulCochainComplex D hD).X n) :
    Subtype.val ((koszulCochainComplexSMulDifferentialIso hD hD' hDD').hom.f n ω) =
      Subtype.val ω :=
  (rfl)

/-- The inverse of the isomorphism does not change the underlying cochain. -/
@[simp]
theorem koszulCochainComplexSMulDifferentialIso_inv_f_apply_val (hDD' : ∀ i, D' i = h • D i)
    {n : ℤ} (ω : (koszulCochainComplex D' hD').X n) :
    Subtype.val ((koszulCochainComplexSMulDifferentialIso hD hD' hDD').inv.f n ω) =
      Subtype.val ω :=
  (rfl)

end SMulDifferential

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
  rw [map_smul, koszulCochainComplex_X_smul_val, koszulCochainDifferential_comp_of_commute D hE,
    koszulCochainDifferential_koszulCochainContraction_of_eq_zero D i hdω]
  funext J
  simpa using congr($hEf (ω J))

end Annihilator

end TauCeti
