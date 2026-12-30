/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Finiteness
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.Flat.Localization
import TauCeti.RingTheory.Flat.Locus
import TauCeti.RingTheory.Flat.Fiber.Regular
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.RingTheory.TensorProduct.FiniteStage
import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Localization.Module.TensorProduct

/-!
# Flatness over finitely generated coefficient subalgebras

When `A ⊗[R₀] S₀` is flat over `A`, an element killed by tensoring the inclusion of an
ideal can be killed over a model obtained by adjoining finitely many coefficients.
For a finite-type algebra over a Noetherian ring, one can choose a finitely generated
model whose localization at the contracted prime is flat over the model.

If the scalar extension of a finite `S`-module to `B ⊗[R] S` is flat over `B`,
the inverse image of the flat locus at a finitely generated coefficient stage covers
`Spec(B ⊗[R] S)`. The complement of the flat locus then disappears at a larger stage by
descending a unit relation.

The coefficient descent for finite modules is adapted from the Jacobian formalization
by Axel Delaval, Jie Xu, and Shitan Xu.

## Main results

* `Ideal.map_comap_le_jacobson_bot_localization_tensor`: the Jacobson bound for the extended ideal.
* `Ideal.flat_localizedModule_tensor_of_ker_le`: local flatness criterion for finite modules.
* `Ideal.exists_fg_flat_localizedModule_tensor`: flatness at a contracted prime.
* `Module.Flat.exists_fg_forall_flat_baseChange`: flatness at every larger coefficient stage.
* `Ideal.exists_fg_flat_localization_tensor`: flat localization after coefficient descent.
* `Ideal.exists_notMem_forall_pow_mul_mem_map_of_tensor`: uniform denominator for a fibre
  kernel bound from a Noetherian coefficient model.

## References

* [Stacks Project, Tag 04AI](https://stacks.math.columbia.edu/tag/04AI)
-/

public noncomputable section

universe u

open TensorProduct

open LinearMap
open scoped Pointwise

namespace Ideal

variable {R₀ R₁ S₀ : Type u} [CommRing R₀] [CommRing R₁] [CommRing S₀]
  [Algebra R₀ R₁] [Algebra R₀ S₀]

/-- Contracting a prime of a tensor product to the base and extending it to the
localized tensor product gives an ideal in the Jacobson radical. -/
theorem map_comap_le_jacobson_bot_localization_tensor
    (q : Ideal (R₁ ⊗[R₀] S₀)) [q.IsPrime] :
    (((q.comap Algebra.TensorProduct.includeRight.toRingHom).comap (algebraMap R₀ S₀)).map
      (algebraMap R₀ R₁)).map (algebraMap R₁ (Localization.AtPrime q)) ≤ Ideal.jacobson ⊥ := by
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.map_le_iff_le_comap,
    Ideal.map_le_iff_le_comap]
  intro r hr
  rw [Ideal.mem_comap, Ideal.mem_comap,
    IsScalarTower.algebraMap_apply R₁ (R₁ ⊗[R₀] S₀) (Localization.AtPrime q),
    IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q,
    ← IsScalarTower.algebraMap_apply R₀ R₁ (R₁ ⊗[R₀] S₀),
    ← (Algebra.TensorProduct.includeRight : S₀ →ₐ[R₀] R₁ ⊗[R₀] S₀).commutes r]
  exact hr

end Ideal

section ModuleDescent

attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace Module.Flat

variable {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

section AtPrime

variable {B : Type u} [CommRing B] [Algebra R B]

/-- A containment of tensor kernels over the contracted prime implies flatness of the
localized base change of a finite module. -/
theorem _root_.Ideal.flat_localizedModule_tensor_of_ker_le [IsNoetherianRing B]
    [Algebra.FiniteType R S] [Module.Finite S M] (q : Ideal (B ⊗[R] S)) [q.IsPrime]
    (h : ker (AlgebraTensorModule.lTensor S M
        ((q.comap Algebra.TensorProduct.includeRight.toRingHom).comap (algebraMap R S)).subtype) ≤
      ker (AlgebraTensorModule.lTensor S M (Algebra.idealMap B
        ((q.comap Algebra.TensorProduct.includeRight.toRingHom).comap (algebraMap R S))))) :
    Flat B (LocalizedModule q.primeCompl ((B ⊗[R] S) ⊗[S] M)) := by
  let q₀ := q.comap (Algebra.TensorProduct.includeRight.toRingHom : S →+* B ⊗[R] S)
  let p := q₀.comap (algebraMap R S)
  let I := p.map (algebraMap R B)
  let Mq := LocalizedModule q₀.primeCompl M
  have : IsNoetherianRing (B ⊗[R] S) := Algebra.FiniteType.isNoetherianRing B _
  have hbij : ∀ r ∉ p, Function.Bijective (fun m : Mq ↦ r • m) := by
    intro r hr
    have hUnit := IsLocalizedModule.map_units (LocalizedModule.mkLinearMap q₀.primeCompl M)
      (⟨algebraMap R S r, hr⟩ : q₀.primeCompl)
    rw [Module.End.isUnit_iff] at hUnit
    have hfun : (fun m : Mq ↦ r • m) =
        algebraMap S (Module.End S Mq) (algebraMap R S r) :=
      funext fun m ↦ by rw [Module.algebraMap_end_apply, algebraMap_smul]
    rwa [hfun]
  have hloc := IsLocalizedModule.ker_lTensor_le_of_ker_le q₀.primeCompl
    (LocalizedModule.mkLinearMap q₀.primeCompl M) p.subtype (Algebra.idealMap B p) h
  have hI := p.map_subtype_lTensor_injective (R₁ := B) hbij fun z hz ↦ by
    have hz' : z ∈ ker (AlgebraTensorModule.lTensor S (LocalizedModule q₀.primeCompl M)
        p.subtype) := by
      rw [mem_ker, AlgebraTensorModule.coe_lTensor]
      exact (TensorProduct.rid R Mq).map_eq_zero_iff.mp hz
    simpa only [mem_ker, AlgebraTensorModule.coe_lTensor] using hloc hz'
  have hQ (N : Type u) [AddCommGroup N] [Module B N]
      (hN : ∀ r ∈ I, ∀ n : N, r • n = 0) (N' : Submodule B N) :
      Function.Injective (N'.subtype.lTensor
        (LocalizedModule q.primeCompl ((B ⊗[R] S) ⊗[S] M))) := by
    let : Module R N := Module.compHom N (algebraMap R B)
    let : IsScalarTower R B N := IsScalarTower.of_compHom R B N
    apply q.lTensor_injective_localizedModule_tensor N'.subtype
    exact Ideal.lTensor_subtype_injective_of_bijective_smul p hbij
      (fun r hr n ↦ hN _ (Ideal.mem_map_of_mem _ hr) n) (N'.restrictScalars R)
  let T := B ⊗[R] S
  let L := Localization.AtPrime q
  let P := T ⊗[S] M
  let P' := LocalizedModule q.primeCompl P
  let : Module L P' := inferInstanceAs
    (Module (Localization q.primeCompl) (LocalizedModule q.primeCompl P))
  let : IsScalarTower B L P' := IsScalarTower.to₁₃₄ B T L P'
  let : Module.Finite L P' := inferInstanceAs
    (Module.Finite (Localization q.primeCompl) (LocalizedModule q.primeCompl P))
  exact Module.Flat.of_lTensor_injective (S := L) (M := P') I
    (by simpa only [Ideal.jacobson_bot] using q.map_comap_le_jacobson_bot_localization_tensor)
    hQ (q.lTensor_injective_localizedModule_tensor I.subtype hI)

/-- If the scalar extension of a finite module over a finite-type algebra over a Noetherian
ring is flat over the coefficient ring, then at each prime its localization descends to a
flat localization over a finitely generated coefficient subalgebra. -/
theorem _root_.Ideal.exists_fg_flat_localizedModule_tensor [IsNoetherianRing R]
    [Algebra.FiniteType R S] [Module.Finite S M] [Flat B ((B ⊗[R] S) ⊗[S] M)]
    (q : Ideal (B ⊗[R] S)) [q.IsPrime] :
    ∃ A : Subalgebra R B, A.FG ∧
      Flat A (LocalizedModule
        (q.comap (Algebra.TensorProduct.map A.val (AlgHom.id R S)).toRingHom).primeCompl
        ((A ⊗[R] S) ⊗[S] M)) := by
  classical
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  let q₀ : Ideal S := q.comap Algebra.TensorProduct.includeRight.toRingHom
  let p := q₀.comap (algebraMap R S)
  let f := AlgebraTensorModule.lTensor S M p.subtype
  have : Module.Finite R p := inferInstance
  have : Module.Finite S (M ⊗[R] p) :=
    Module.Finite.equiv (AlgebraTensorModule.cancelBaseChange R S S M p)
  obtain ⟨G, hG⟩ : (ker f).FG := IsNoetherian.noetherian _
  have : Flat B (B ⊗[R] M) := Flat.of_linearEquiv (TensorProduct.cancelBaseChangeRight R S B M).symm
  have hG' : ∀ x ∈ G, ∃ s : Finset B, ∀ A : Subalgebra R B, (↑s : Set B) ⊆ A →
      (Algebra.idealMap A p).lTensor M x = 0 := by
    intro x hx
    have hx' : x ∈ ker f := hG ▸ Submodule.subset_span hx
    rw [mem_ker, AlgebraTensorModule.coe_lTensor] at hx'
    let j := (p.map (algebraMap R B)).subtype
    exact p.exists_finset_lTensor_idealMap_eq_zero_of_injective
      ((LinearMap.injective_lTensor_iff_injective_lTensor_restrictScalars M j).mp
        (Flat.lTensor_preserves_injective_linearMap j Subtype.val_injective))
      hx'
  choose! s hs using hG'
  let A := Algebra.adjoin R (↑(G.biUnion s) : Set B)
  have hA : A.FG := Subalgebra.fg_adjoin_finset _
  have : IsNoetherianRing A := isNoetherianRing_of_fg hA
  let q₁ := q.comap (Algebra.TensorProduct.map A.val (AlgHom.id R S)).toRingHom
  have hq : q₁.comap Algebra.TensorProduct.includeRight.toRingHom = q₀ := by
    ext x
    simp [q₁, q₀, Ideal.mem_comap]
  refine ⟨A, hA, q₁.flat_localizedModule_tensor_of_ker_le ?_⟩
  rw [hq, ← hG, Submodule.span_le]
  intro y hy
  rw [SetLike.mem_coe, mem_ker, AlgebraTensorModule.coe_lTensor]
  exact hs y hy A (subset_trans (Finset.subset_biUnion_of_mem s hy) Algebra.subset_adjoin)

end AtPrime

section Global

variable {B : Type u} [CommRing B] [Algebra R B]

private def coefficientFlatLocus (A : Subalgebra R B) : Set (PrimeSpectrum (A ⊗[R] S)) :=
  {q | Flat A (LocalizedModule q.asIdeal.primeCompl ((A ⊗[R] S) ⊗[S] M))}

omit [Module R M] [IsScalarTower R S M] in
@[simp]
private theorem mem_coefficientFlatLocus {A : Subalgebra R B} (q : PrimeSpectrum (A ⊗[R] S)) :
    q ∈ coefficientFlatLocus (M := M) A ↔
      Flat A (LocalizedModule q.asIdeal.primeCompl ((A ⊗[R] S) ⊗[S] M)) := Iff.rfl

omit [Module R M] [IsScalarTower R S M] in
private theorem isOpen_coefficientFlatLocus (A : Subalgebra R B) [IsNoetherianRing A]
    [Algebra.FiniteType R S] [Module.Finite S M] :
    IsOpen (coefficientFlatLocus (S := S) (M := M) A) :=
  Module.isOpen_setOf_flat_localizedModule (R := A) (S := A ⊗[R] S) (M := (A ⊗[R] S) ⊗[S] M)

omit [Module R M] [IsScalarTower R S M] in
private theorem isOpen_preimage_coefficientFlatLocus (A : Subalgebra R B) [IsNoetherianRing A]
    [Algebra.FiniteType R S] [Module.Finite S M] :
    IsOpen (PrimeSpectrum.comap (Algebra.TensorProduct.rTensor S A.val).toRingHom ⁻¹'
      coefficientFlatLocus (M := M) A) :=
  (isOpen_coefficientFlatLocus A).preimage (PrimeSpectrum.continuous_comap _)

omit [Module R M] [IsScalarTower R S M] in
private theorem flatLocus_mono {A C : Subalgebra R B} (hAC : A ≤ C)
    (q : PrimeSpectrum (B ⊗[R] S))
    (hq : PrimeSpectrum.comap (Algebra.TensorProduct.rTensor S A.val).toRingHom q ∈
      coefficientFlatLocus (M := M) A) :
    PrimeSpectrum.comap (Algebra.TensorProduct.rTensor S C.val).toRingHom q ∈
      coefficientFlatLocus (M := M) C := by
  rw [mem_coefficientFlatLocus]
  refine baseChange_localizedModule_of_flat_comap (Subalgebra.inclusion hAC) _ ?_
  let g := Algebra.TensorProduct.map (Subalgebra.inclusion hAC) (AlgHom.id R S)
  let f := Algebra.TensorProduct.map C.val (AlgHom.id R S)
  have hsub : (PrimeSpectrum.comap f.toRingHom q).asIdeal.primeCompl.comap g.toRingHom =
      (PrimeSpectrum.comap g.toRingHom (PrimeSpectrum.comap f.toRingHom q)).asIdeal.primeCompl := by
    ext x
    simp [Submonoid.mem_comap, Ideal.mem_primeCompl_iff, PrimeSpectrum.comap_asIdeal,
      Ideal.mem_comap]
  refine hsub ▸ (mem_coefficientFlatLocus (M := M) (PrimeSpectrum.comap g.toRingHom
    (PrimeSpectrum.comap f.toRingHom q))).mp ?_
  have hfg : f.toRingHom.comp g.toRingHom =
      (Algebra.TensorProduct.rTensor S A.val).toRingHom := by
    simp only [AlgHom.toRingHom_eq_coe]
    rw [← AlgHom.comp_toRingHom, Subalgebra.rTensor_val_comp_rTensor_inclusion]
  rw [← PrimeSpectrum.comap_comp_apply, hfg]
  exact hq

private theorem exists_fg_cover_flatLocus [IsNoetherianRing R] [Algebra.FiniteType R S]
    [Module.Finite S M] [Flat B ((B ⊗[R] S) ⊗[S] M)] :
    ∃ A : Subalgebra R B, A.FG ∧ ∀ q : PrimeSpectrum (B ⊗[R] S),
      PrimeSpectrum.comap (Algebra.TensorProduct.rTensor S A.val).toRingHom q ∈
        coefficientFlatLocus (M := M) A := by
  let F (A : Subalgebra R B) :=
    PrimeSpectrum.comap (Algebra.TensorProduct.rTensor S A.val).toRingHom ⁻¹'
      coefficientFlatLocus (M := M) A
  have hmono {A C : Subalgebra R B} (hAC : A ≤ C) : F A ⊆ F C :=
    fun q hq ↦ flatLocus_mono hAC q hq
  have : Nonempty {A : Subalgebra R B // A.FG} := ⟨⟨⊥, Subalgebra.fg_bot⟩⟩
  obtain ⟨⟨A, hA⟩, h⟩ := isCompact_univ.elim_directed_cover
    (fun A : {A : Subalgebra R B // A.FG} ↦ F A.val)
    (fun A ↦ by
      have : IsNoetherianRing A.val := isNoetherianRing_of_fg A.property
      exact isOpen_preimage_coefficientFlatLocus A.val)
    (fun q _ ↦ by
      obtain ⟨A, hA, hq⟩ := q.asIdeal.exists_fg_flat_localizedModule_tensor (M := M)
      exact Set.mem_iUnion.mpr ⟨⟨A, hA⟩, hq⟩)
    (fun A C ↦ ⟨⟨A.val ⊔ C.val, A.property.sup C.property⟩, hmono le_sup_left, hmono le_sup_right⟩)
  exact ⟨A, hA, fun q ↦ h (Set.mem_univ q)⟩

omit [Module R M] [IsScalarTower R S M] in
private theorem flat_of_map_nonflat_eq_top {A C : Subalgebra R B} (hAC : A ≤ C)
    (J : Ideal (A ⊗[R] S))
    (hZ : PrimeSpectrum.zeroLocus (J : Set (A ⊗[R] S)) =
      (coefficientFlatLocus (S := S) (M := M) A)ᶜ)
    (hJ : J.map (Algebra.TensorProduct.map (Subalgebra.inclusion hAC)
      (AlgHom.id R S)).toRingHom = ⊤) : Flat C ((C ⊗[R] S) ⊗[S] M) := by
  let T := C ⊗[R] S
  let P := T ⊗[S] M
  refine Module.flat_of_isLocalized_maximal T P
    (fun p _ ↦ LocalizedModule p.primeCompl P)
    (fun p _ ↦ LocalizedModule.mkLinearMap p.primeCompl P) fun p hp ↦ ?_
  refine baseChange_localizedModule_of_flat_comap (Subalgebra.inclusion hAC) p.primeCompl ?_
  by_contra hn
  let g := Algebra.TensorProduct.map (Subalgebra.inclusion hAC) (AlgHom.id R S)
  have hsub : p.primeCompl.comap g.toRingHom =
      (PrimeSpectrum.comap g.toRingHom ⟨p, inferInstance⟩).asIdeal.primeCompl := by
    ext x
    simp [Submonoid.mem_comap, Ideal.mem_primeCompl_iff, PrimeSpectrum.comap_asIdeal,
      Ideal.mem_comap]
  have hle : J ≤ p.comap g.toRingHom := by
    have hm : PrimeSpectrum.comap g.toRingHom ⟨p, inferInstance⟩ ∈
        PrimeSpectrum.zeroLocus (J : Set _) := by
      rw [hZ, Set.mem_compl_iff, mem_coefficientFlatLocus]
      exact hsub ▸ hn
    simpa only [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe,
      PrimeSpectrum.comap_asIdeal] using hm
  exact hp.ne_top (top_le_iff.mp (hJ ▸ Ideal.map_le_iff_le_comap.mpr hle))

/-- For a finite module over a finite-type algebra over a Noetherian base, flatness of a
scalar extension descends to every intermediate subalgebra containing a suitable finitely
generated coefficient subalgebra. Taking `M = S` gives the Noetherian affine base case of
[Stacks Project, Tag 04AI](https://stacks.math.columbia.edu/tag/04AI). -/
theorem exists_fg_forall_flat_baseChange [IsNoetherianRing R] [Algebra.FiniteType R S]
    [Module.Finite S M] [Flat B ((B ⊗[R] S) ⊗[S] M)] :
    ∃ A : Subalgebra R B, A.FG ∧ ∀ C : Subalgebra R B, A ≤ C → Flat C ((C ⊗[R] S) ⊗[S] M) := by
  obtain ⟨A, hA, hF⟩ := exists_fg_cover_flatLocus (R := R) (S := S) (M := M) (B := B)
  have : IsNoetherianRing A := isNoetherianRing_of_fg hA
  let F := coefficientFlatLocus (S := S) (M := M) A
  let J := PrimeSpectrum.vanishingIdeal Fᶜ
  have hclosed : IsClosed Fᶜ :=
    (isOpen_coefficientFlatLocus A).isClosed_compl
  have hZ : PrimeSpectrum.zeroLocus (J : Set _) = Fᶜ := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hclosed.closure_eq]
  let f := Algebra.TensorProduct.map A.val (AlgHom.id R S)
  have hJ : J.map f.toRingHom = ⊤ := by
    by_contra hne
    obtain ⟨q, hp, hq⟩ := Ideal.exists_le_maximal _ hne
    have hm : PrimeSpectrum.comap f.toRingHom ⟨q, hp.isPrime⟩ ∈ Fᶜ := by
      rw [← hZ, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
      exact Ideal.map_le_iff_le_comap.mp hq
    exact hm (hF ⟨q, hp.isPrime⟩)
  obtain ⟨D, hAD, hD, hJD⟩ := J.exists_fg_map_eq_top_tensorProduct hA hJ
  refine ⟨D, hD, fun C hDC ↦ ?_⟩
  apply flat_of_map_nonflat_eq_top (hAD.trans hDC) J hZ
  rw [← Ideal.map_rTensor_inclusion_map_rTensor_inclusion hAD hDC J, hJD, Ideal.map_top]

end Global

section Algebra

variable {R₀ S₀ : Type u} [CommRing R₀] [CommRing S₀] [Algebra R₀ S₀]

/-- Over a Noetherian ring `R₀`, let `S₀` be an algebra of finite type and assume
`A ⊗[R₀] S₀` is flat over `A`. There is a finitely generated coefficient model whose
localization at the contraction of the given prime is flat over that model. -/
theorem _root_.Ideal.exists_fg_flat_localization_tensor {A : Type u} [CommRing
    A] [Algebra R₀ A]
    [IsNoetherianRing R₀] [Algebra.FiniteType R₀ S₀] [Flat A (A ⊗[R₀] S₀)]
    (prime : Ideal (A ⊗[R₀] S₀)) [prime.IsPrime] :
    ∃ R₁ : Subalgebra R₀ A, R₁.FG ∧ IsNoetherianRing R₁ ∧
      Flat R₁ (Localization.AtPrime
        (prime.comap (Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀)).toRingHom)) := by
  let e := (AlgebraTensorModule.rid S₀ (A ⊗[R₀] S₀) (A ⊗[R₀] S₀)).restrictScalars A
  have : Flat A ((A ⊗[R₀] S₀) ⊗[S₀] S₀) := Flat.of_linearEquiv e
  obtain ⟨R₁, hR₁, hflat⟩ := prime.exists_fg_flat_localizedModule_tensor (M := S₀)
  let q := prime.comap (Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀)).toRingHom
  let d := (LocalizedModule.ridEquiv (S := S₀) q.primeCompl).restrictScalars R₁
  exact ⟨R₁, hR₁, isNoetherianRing_of_fg hR₁, Flat.of_linearEquiv d.symm⟩

end Algebra

end Module.Flat

end ModuleDescent

namespace Ideal

/-- Given a finite-type algebra over a Noetherian coefficient ring, a fibre-kernel bound
gives a single principal neighbourhood on which powers of its denominator kill the corresponding
kernels modulo every extended ideal. -/
theorem exists_notMem_forall_pow_mul_mem_map_of_tensor {R₀ A S₀ : Type u}
    [CommRing R₀] [CommRing A] [CommRing S₀] [Algebra R₀ A] [Algebra R₀ S₀]
    [IsNoetherianRing R₀] [Algebra.FiniteType R₀ S₀] [Module.Flat A (A ⊗[R₀] S₀)]
    (prime : Ideal (A ⊗[R₀] S₀)) [prime.IsPrime] (f t : S₀)
    (ht : (1 ⊗ₜ t : A ⊗[R₀] S₀) ∉ prime) {K : Type*} [CommRing K] [Algebra A K]
    (hK : RingHom.ker (algebraMap A K) = prime.comap (algebraMap A (A ⊗[R₀] S₀)))
    (hfib : ∀ x : (A ⊗[R₀] S₀) ⊗[A] K,
      (1 ⊗ₜ f : A ⊗[R₀] S₀) • x = 0 → (1 ⊗ₜ t : A ⊗[R₀] S₀) • x = 0) :
    ∃ g ∉ prime, ∀ (I : Ideal A) (x : A ⊗[R₀] S₀),
      (1 ⊗ₜ f) * x ∈ I.map (algebraMap A _) → ∃ n : ℕ, g ^ n * x ∈ I.map (algebraMap A _) := by
  classical
  obtain ⟨R₁, -, hR₁, hflat⟩ := prime.exists_fg_flat_localization_tensor (S₀ := S₀)
  set B := A ⊗[R₀] S₀
  set S₁ := R₁ ⊗[R₀] S₀
  let ι : S₁ →ₐ[R₀] B :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ R₁ A) (AlgHom.id R₀ S₀)
  have hval : R₁.val = IsScalarTower.toAlgHom R₀ R₁ A := by
    ext x
    simp [IsScalarTower.toAlgHom_apply]
  have hι : Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ S₀) = ι :=
    congrArg (Algebra.TensorProduct.map · (AlgHom.id R₀ S₀)) hval
  rw [hι] at hflat
  set q₁ := prime.comap ι.toRingHom
  set f₁ : S₁ := 1 ⊗ₜ f
  set t₁ : S₁ := 1 ⊗ₜ t
  have hιf : ι f₁ = 1 ⊗ₜ f := by
    simpa only [map_one, AlgHom.id_apply] using
      Algebra.TensorProduct.map_tmul (IsScalarTower.toAlgHom R₀ R₁ A) (AlgHom.id R₀ S₀) 1 f
  have hιt : ι t₁ = 1 ⊗ₜ t := by
    simpa only [map_one, AlgHom.id_apply] using
      Algebra.TensorProduct.map_tmul (IsScalarTower.toAlgHom R₀ R₁ A) (AlgHom.id R₀ S₀) 1 t
  have ht₁ : t₁ ∉ q₁ := by
    rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hιt]
    exact ht
  let : Algebra R₀ K := ((algebraMap A K).comp (algebraMap R₀ A)).toAlgebra
  have : IsScalarTower R₀ A K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R₀ R₁ K := IsScalarTower.subalgebra' R₀ A K R₁
  have H₁ := Algebra.TensorProduct.smul_eq_zero_imp_of_baseChange
    (A := A) K f₁ t₁ (by
      -- The tensor base-change map is the local abbreviation `ι`.
      change ∀ x : B ⊗[A] K,
        ι f₁ • x = 0 → ι t₁ • x = 0
      simpa only [hιf, hιt] using hfib)
  set p₁ := q₁.comap (algebraMap R₁ S₁)
  have hker : ∀ r : R₁, algebraMap R₁ K r = 0 ↔ r ∈ p₁ := by
    intro r
    rw [← RingHom.mem_ker, R₁.ker_algebraMap_eq_comap_comap_tensorProductMap_val prime hK, hι]
  have hfib₁ := q₁.mem_map_of_mul_mem_map_of_tensor hflat hker f₁ t₁ ht₁ H₁
  obtain ⟨g, hg, hP⟩ := Ideal.exists_notMem_forall_pow_smul_eq_zero q₁ f₁ hfib₁
  refine ⟨ι g, hg, fun I x hx ↦ ?_⟩
  exact Algebra.TensorProduct.exists_pow_map_mul_mem_map_of_universal_kernel f₁ g hP I x
    (by rwa [hιf])

end Ideal
