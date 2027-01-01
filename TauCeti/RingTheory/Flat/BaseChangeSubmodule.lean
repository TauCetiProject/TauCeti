/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import TauCeti.LinearAlgebra.TensorProduct.Range
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.LinearAlgebra.TensorProduct.Torsion
import TauCeti.RingTheory.Support.BaseChange
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Submodules are determined by a jointly faithful family of flat scalar extensions

Let `R` be a commutative ring and `M` an `R`-module. Mathlib shows that a single faithfully flat
`R`-algebra `A` reflects the order of submodules of `M` through `Submodule.baseChange A`. Here the
single algebra is replaced by a family `A i` of flat `R`-algebras that is jointly faithful: every
proper ideal `I` of `R` has a proper extension `I A i` for some `i`. No member needs to be
faithfully flat over `R`. The result is used to compare two submodules, or two subalgebras, by
comparing their scalar extensions locally. For the completions of a Dedekind domain this gives
`TauCeti.le_iff_forall_baseChange_adicCompletionIntegers_le`.

The submodules `I • M` of a flat module `M` are detected by a single algebra under a weaker
hypothesis, which only concerns `I`: it suffices that `I` is contracted from `S`, that is, that
`R ⧸ I → S ⧸ I S` is injective. Here `S` need not be flat over `R`.

A flat module `M` is also a submodule of its localization `K ⊗[R] M`, when `K` inverts
nonzerodivisors of `R`. Membership in it is detected by a single faithfully flat algebra `S`: an
element of `K ⊗[R] M` comes from `M` as soon as it comes from `S ⊗[R] M` in a common extension `L`
of `S` and `K`. This descends integral structures along extensions of discrete valuation rings.

## Main results

* `Submodule.mem_of_forall_one_tmul_mem_baseChange`: an element `x` lies in a submodule `p` as soon
  as `1 ⊗ x` lies in `p.baseChange (A i)` for every `i`.
* `Submodule.le_of_forall_baseChange_le`: containment of submodules is detected by the family.
* `Submodule.eq_of_forall_baseChange_eq`: equality of submodules is detected by the family.
* `Subalgebra.eq_of_forall_baseChange_eq`: equality of subalgebras is detected by the family.
* `Module.Flat.mem_smul_top_of_one_tmul_mem`: for a flat module `M` and an ideal `I` contracted
  from `S`, an element `x` lies in `I • M` as soon as `1 ⊗ x` lies in `I S • (S ⊗[R] M)`.
* `Module.Flat.tmul_mem_smul_top_iff`: for flat modules `M` and `N` and a prime ideal `I`, a tensor
  `a ⊗ b` lies in `I • (M ⊗[R] N)` exactly when `a` lies in `I • M` or `b` lies in `I • N`.
* `Module.FaithfullyFlat.exists_one_tmul_eq_of_rTensor_eq`: for a flat module `M`, an element of
  `K ⊗[R] M` comes from `M` as soon as it comes from `S ⊗[R] M`, for `S` faithfully flat over `R`.
* `Module.FaithfullyFlat.algebraMap_mem_range_algebraMap_iff`: the case `M = R`, for
  elements of `K`.

## References

* N. Bourbaki, *Commutative Algebra, Chapters 1-7*, 1989, Chapter I, §2 and §3 (flat and
  faithfully flat modules).
-/

public section

open TensorProduct

namespace Submodule

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] (A : ι → Type*)
  [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [∀ i, Module.Flat R (A i)]

/-- An element `x` of an `R`-module lies in a submodule `p` if `1 ⊗ x` lies in the scalar extension
of `p` to `A i` for every `i`, where the flat `R`-algebras `A i` are such that every proper ideal
of `R` has a proper extension to some `A i`. -/
theorem mem_of_forall_one_tmul_mem_baseChange
    (hA : ∀ I : Ideal R, I ≠ ⊤ → ∃ i, I.map (algebraMap R (A i)) ≠ ⊤)
    {p : Submodule R M} {x : M} (h : ∀ i, (1 : A i) ⊗ₜ[R] x ∈ p.baseChange (A i)) : x ∈ p := by
  -- The scalars `r` with `r • x ∈ p` form the colon ideal of the cyclic submodule `R ∙ x`.
  by_contra hx
  obtain ⟨i, hi⟩ := hA (p.colon (Submodule.span R {x} : Set M)) fun htop ↦ hx <| by
    simpa using mem_colon.1 ((Ideal.eq_top_iff_one _).1 htop) x (mem_span_singleton_self x)
  refine hi ((baseChange_le_iff_map_colon_eq_top (fg_span_singleton x)).1 ?_)
  rw [baseChange_span, span_le, Set.image_singleton, Set.singleton_subset_iff]
  exact h i

/-- Containment of submodules is detected by a jointly faithful family of flat scalar extensions. -/
theorem le_of_forall_baseChange_le
    (hA : ∀ I : Ideal R, I ≠ ⊤ → ∃ i, I.map (algebraMap R (A i)) ≠ ⊤) {p q : Submodule R M}
    (h : ∀ i, p.baseChange (A i) ≤ q.baseChange (A i)) : p ≤ q :=
  fun _ hx ↦ mem_of_forall_one_tmul_mem_baseChange A hA fun i ↦
    h i (tmul_mem_baseChange_of_mem 1 hx)

/-- Equality of submodules is detected by a jointly faithful family of flat scalar extensions. -/
theorem eq_of_forall_baseChange_eq
    (hA : ∀ I : Ideal R, I ≠ ⊤ → ∃ i, I.map (algebraMap R (A i)) ≠ ⊤) {p q : Submodule R M}
    (h : ∀ i, p.baseChange (A i) = q.baseChange (A i)) : p = q :=
  le_antisymm (le_of_forall_baseChange_le A hA fun i ↦ (h i).le)
    (le_of_forall_baseChange_le A hA fun i ↦ (h i).ge)

end Submodule

namespace Subalgebra

variable {R S ι : Type*} [CommRing R] [Ring S] [Algebra R S] (A : ι → Type*)
  [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [∀ i, Module.Flat R (A i)]

/-- Equality of `R`-subalgebras of `S` is detected by a jointly faithful family of flat scalar
extensions. -/
theorem eq_of_forall_baseChange_eq
    (hA : ∀ I : Ideal R, I ≠ ⊤ → ∃ i, I.map (algebraMap R (A i)) ≠ ⊤) {U V : Subalgebra R S}
    (h : ∀ i, U.baseChange (A i) = V.baseChange (A i)) : U = V :=
  Subalgebra.toSubmodule_injective <| Submodule.eq_of_forall_baseChange_eq A hA fun i ↦ by
    rw [← toSubmodule_baseChange, ← toSubmodule_baseChange, h i]

end Subalgebra

/-- Let `I` be an ideal of `R` contracted from an `R`-algebra `S`, so that `R ⧸ I → S ⧸ I S` is
injective. For a flat `R`-module `M`, an element `x` lies in `I • M` if `1 ⊗ x` lies in
`I S • (S ⊗[R] M)`. -/
theorem Module.Flat.mem_smul_top_of_one_tmul_mem {R S M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup M] [Module R M] [Module.Flat R M] {I : Ideal R}
    (hI : (I.map (algebraMap R S)).comap (algebraMap R S) ≤ I) {x : M}
    (hx : (1 : S) ⊗ₜ[R] x ∈ I.map (algebraMap R S) • (⊤ : Submodule S (S ⊗[R] M))) :
    x ∈ I • (⊤ : Submodule R M) := by
  let J := I.map (algebraMap R S)
  let φ : (R ⧸ I) →ₗ[R] S ⧸ J :=
    (Ideal.quotientMapₐ J (Algebra.ofId R S) Ideal.le_comap_map).toLinearMap
  have hφ : Function.Injective φ :=
    Ideal.quotientMap_injective' (f := algebraMap R S) (H := Ideal.le_comap_map) hI
  let π : S ⊗[R] M →ₗ[S] (S ⧸ J) ⊗[R] M :=
    AlgebraTensorModule.rTensor R M (Algebra.linearMap S (S ⧸ J))
  -- `J` kills `(S ⧸ J) ⊗ M`, so `1 ⊗ x` vanishes there.
  have hπ : π (1 ⊗ₜ x) = 0 := by
    have hle : J • (⊤ : Submodule S (S ⊗[R] M)) ≤ LinearMap.ker π :=
      Submodule.smul_le.mpr fun a ha t _ ↦ by
        have ha' : Module.IsTorsionBy S (S ⧸ J) a := fun s ↦ by
          rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
            Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_mul]
        rw [LinearMap.mem_ker, map_smul]
        exact TauCeti.isTorsionBy_tensorProduct_left (R := R) (N := M) ha' (x := π t)
    exact hle hx
  -- By flatness `(R ⧸ I) ⊗ M → (S ⧸ J) ⊗ M` is injective, so `1 ⊗ x` vanishes in the source.
  have h : (1 : R ⧸ I) ⊗ₜ[R] x = 0 :=
    Module.Flat.rTensor_preserves_injective_linearMap φ hφ <| by simpa [φ, π] using hπ
  rwa [← quotTensorEquivQuotSMul_symm_mk, LinearEquiv.map_eq_zero_iff,
    Submodule.Quotient.mk_eq_zero] at h

/-- If `I` is a prime ideal of `R` and the modules `M` and `N` are flat, then `a ⊗ b` lies in
`I • (M ⊗[R] N)` exactly when `a` lies in `I • M` or `b` lies in `I • N`. -/
theorem Module.Flat.tmul_mem_smul_top_iff {R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module.Flat R M] [AddCommGroup N] [Module R N] [Module.Flat R N] {I : Ideal R}
    [I.IsPrime] {a : M} {b : N} :
    a ⊗ₜ[R] b ∈ I • (⊤ : Submodule R (M ⊗[R] N)) ↔
      a ∈ I • (⊤ : Submodule R M) ∨ b ∈ I • (⊤ : Submodule R N) := by
  refine ⟨fun h ↦ ?_, Or.rec
    (fun ha ↦ Submodule.smul_top_le_comap_smul_top I ((TensorProduct.mk R M N).flip b) ha)
    (fun hb ↦ Submodule.smul_top_le_comap_smul_top I (TensorProduct.mk R M N a) hb)⟩
  -- Both alternatives, and the hypothesis, can be tested over the residue field `F` of `I`.
  let F := I.ResidueField
  have hmap : I.map (algebraMap R F) = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.ker_algebraMap_residueField]
  have hcomap : (I.map (algebraMap R F)).comap (algebraMap R F) ≤ I := by
    rw [hmap, ← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]
  have h0 : ((1 : F) ⊗ₜ[R] a) ⊗ₜ[F] ((1 : F) ⊗ₜ[R] b) = 0 := by
    have hle : I • (⊤ : Submodule R (M ⊗[R] N)) ≤ (TensorProduct.mk R F (M ⊗[R] N) 1).ker :=
      Submodule.smul_le.2 fun r hr t _ ↦ by
        rw [LinearMap.mem_ker, map_smul, ← algebraMap_smul F,
          Ideal.algebraMap_residueField_eq_zero.2 hr, zero_smul]
    rw [← TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
      ← TensorProduct.mk_apply (R := R) (1 : F), LinearMap.mem_ker.1 (hle h), map_zero]
  by_contra! hab
  exact TauCeti.tmul_ne_zero
    (fun ha ↦ hab.1 <| mem_smul_top_of_one_tmul_mem hcomap (by rw [ha]; exact zero_mem _))
    (fun hb ↦ hab.2 <| mem_smul_top_of_one_tmul_mem hcomap (by rw [hb]; exact zero_mem _)) h0

/-- **Integrality descends along faithfully flat extensions.** Let `K` be a localization of `R` and
`S` a faithfully flat `R`-algebra, both mapping to an algebra `L` with `S → L` injective, and let
`M` be a flat `R`-module. An element `x` of `K ⊗[R] M` whose image in `L ⊗[R] M` comes from
`S ⊗[R] M` comes from `M`. -/
theorem Module.FaithfullyFlat.exists_one_tmul_eq_of_rTensor_eq {R S K L M : Type*} [CommRing R]
    (T : Submonoid R) [CommRing S] [CommRing K] [CommRing L] [Algebra R S] [Algebra R K]
    [Algebra R L] [Algebra S L] [Algebra K L] [IsScalarTower R S L] [IsScalarTower R K L]
    [IsLocalization T K] [FaithfulSMul S L] [Module.FaithfullyFlat R S] [AddCommGroup M]
    [Module R M] [Module.Flat R M] {x : K ⊗[R] M} {y : S ⊗[R] M}
    (h : (IsScalarTower.toAlgHom R S L).toLinearMap.rTensor M y =
      (IsScalarTower.toAlgHom R K L).toLinearMap.rTensor M x) :
    ∃ m : M, 1 ⊗ₜ[R] m = x := by
  obtain ⟨⟨m, d⟩, hdm⟩ := IsLocalizedModule.surj T (TensorProduct.mk R K M 1) x
  replace hdm : d.val • x = 1 ⊗ₜ[R] m := by
    simpa only [Submonoid.smul_def, TensorProduct.mk_apply] using hdm
  have hinj : Function.Injective ((IsScalarTower.toAlgHom R S L).toLinearMap.rTensor M) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (FaithfulSMul.algebraMap_injective S L)
  -- Clearing denominators, `m` becomes divisible by `d` over `S`, hence over `R`.
  have hy : d.val • y = 1 ⊗ₜ[R] m := hinj <| by simp [h, ← map_smul, hdm]
  have hrange : (LinearMap.lsmul R M d).baseChange S y = d.val • y := by
    have : LinearMap.lsmul R M d.val = d.val • LinearMap.id := by ext; simp
    rw [this, LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply,
      LinearMap.id_apply]
  obtain ⟨n, rfl⟩ : m ∈ (LinearMap.lsmul R M d).range := by
    rw [← LinearMap.one_tmul_mem_range_baseChange_iff (A := S), ← hy, ← hrange]
    exact LinearMap.mem_range_self _ y
  refine ⟨n, IsLocalizedModule.smul_injective (TensorProduct.mk R K M 1) d ?_⟩
  simpa [Submonoid.smul_def] using hdm.symm

/-- **Integrality of a fraction can be tested after a faithfully flat extension.** Let `K` be a
localization of `R` and `S` a faithfully flat `R`-algebra, both mapping to an algebra `L` with
`S → L` injective. An element of `K` comes from `R` exactly when its image in `L` comes from `S`. -/
theorem Module.FaithfullyFlat.algebraMap_mem_range_algebraMap_iff {R S K L : Type*} [CommRing R]
    (T : Submonoid R) [CommRing S] [CommRing K] [CommRing L] [Algebra R S] [Algebra R K]
    [Algebra R L] [Algebra S L] [Algebra K L] [IsScalarTower R S L] [IsScalarTower R K L]
    [IsLocalization T K] [FaithfulSMul S L] [Module.FaithfullyFlat R S] {x : K} :
    algebraMap K L x ∈ (algebraMap S L).range ↔ x ∈ (algebraMap R K).range := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨r, hr⟩ := exists_one_tmul_eq_of_rTensor_eq T (M := R) (x := x ⊗ₜ 1) (y := y ⊗ₜ 1)
      (L := L) (by simp [hy])
    exact ⟨r, by simpa [Algebra.smul_def] using congr(TensorProduct.rid R K $hr)⟩
  · rintro ⟨r, rfl⟩
    exact ⟨algebraMap R S r, by simp [← IsScalarTower.algebraMap_apply]⟩
