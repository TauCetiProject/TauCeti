/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.RingTheory.Support
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Ideal.IsAugmentation
import TauCeti.RingTheory.Ideal.Operations

/-!
# Faithfulness, surjectivity and bijectivity on fibres

For a prime `p` of a commutative ring `R`, the fibre of an `R`-module `M` at `p` is
`κ(p) ⊗[R] M`, with `κ(p)` the residue field. A linear map with finite cokernel is surjective iff
it is surjective on every fibre: the cokernel has zero fibres, so it vanishes by Nakayama's
lemma (`Module.subsingleton_iff_forall_subsingleton_residueField_tensorProduct`,
`LinearMap.surjective_iff_forall_surjective_lTensor_residueField`). More generally, the residue
fields can be replaced by any family of modules `P i` such that every maximal ideal `m` satisfies
`m • P i ≠ P i` for some `i` (`Module.subsingleton_iff_forall_subsingleton_tensorProduct`,
`LinearMap.surjective_iff_forall_surjective_lTensor`). Finiteness is only needed over an algebra:
a finite module over an `R`-algebra `A` is zero if its fibres over `Spec R` are zero
(`Module.subsingleton_of_forall_subsingleton_residueField_tensorProduct`).

For bijectivity, more hypotheses are needed: a linear map from a finite module to a finite
projective module is bijective iff it is bijective on every fibre
(`LinearMap.bijective_iff_forall_bijective_lTensor_residueField`). Indeed, a surjection onto a
projective module splits, so its kernel is a finite direct summand of the source whose fibres are
the kernels of the fibre maps. Thus a map between finite projective modules, for instance a bilinear
pairing read as a map into the dual, is an isomorphism exactly when it is one at every point of
`Spec R`. In particular a surjection from a finite module onto a projective module is bijective
when each fibre of its source has dimension at most the corresponding fibre of its target
(`LinearMap.bijective_of_surjective_of_forall_finrank_residueField_le`).

Faithfulness is also fibrewise: a finite flat module is faithful exactly when its fibre at every
prime is nonzero (`Module.faithfulSMul_iff_forall_finrank_residueField_pos`). One direction holds
for every finite module: the support of a finite module is the zero locus of its annihilator, so a
faithful module has full support, and by Nakayama's lemma its fibres are nonzero. Conversely, at a
maximal ideal `m` the localization `M_m` of a finite flat module is free over the local ring `R_m`,
and nonzero when the fibre at `m` is, so `R_m` acts faithfully on it; an element of `R` killing `M`
therefore vanishes in every `R_m`, hence is zero.

For an algebra `B` over `R` with an augmentation `ε : B → R` whose kernel is a finitely generated
ideal, the kernel vanishes as soon as its generators vanish in the fibres of `B` over the primes of
`R` (`AlgHom.ker_eq_bot_of_forall_one_tmul_eq_zero`), although `B` need not be finite over `R`.
Likewise a surjection from an algebra of finite type onto a flat algebra of finite presentation is
injective if it is injective on every fibre
(`AlgHom.injective_of_surjective_of_forall_injective_lTensor_residueField`).

## References

* The Stacks Project, Lemma 10.20.1 (00DV), Nakayama's lemma.
-/

public section

open scoped TensorProduct

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Nakayama's lemma for a family of tensor products.** Let `P i` be `R`-modules such that every
maximal ideal `m` of `R` satisfies `m • P i ≠ P i` for some `i`. Then a finite module `M` is zero
iff `P i ⊗[R] M` is zero for all `i`. -/
theorem subsingleton_iff_forall_subsingleton_tensorProduct {ι : Type*} {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [Module.Finite R M]
    (hP : ∀ m : Ideal R, m.IsMaximal → ∃ i, m • (⊤ : Submodule R (P i)) ≠ ⊤) :
    Subsingleton M ↔ ∀ i, Subsingleton (P i ⊗[R] M) := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ?_⟩
  by_contra hM
  rw [not_subsingleton_iff_nontrivial] at hM
  -- A nonzero finite module has a quotient `R ⧸ m` with `m` maximal.
  obtain ⟨N, hN, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R M)).resolve_left bot_ne_top
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isCoatom.mpr hN)
  obtain ⟨i, hi⟩ := hP m hm
  have := h i
  have : Subsingleton (P i ⊗[R] (R ⧸ m)) :=
    (LinearMap.lTensor_surjective (P i) (g := e.toLinearMap ∘ₗ N.mkQ)
      (e.surjective.comp N.mkQ_surjective)).subsingleton
  exact hi <| Submodule.Quotient.subsingleton_iff.mp
    (TensorProduct.tensorQuotEquivQuotSMul (P i) m).symm.injective.subsingleton

/-- A finite module is zero iff its fibres at all primes vanish. -/
theorem subsingleton_iff_forall_subsingleton_residueField_tensorProduct [Module.Finite R M] :
    Subsingleton M ↔ ∀ p : PrimeSpectrum R, Subsingleton (p.asIdeal.ResidueField ⊗[R] M) :=
  subsingleton_iff_forall_subsingleton_tensorProduct fun m hm ↦
    ⟨⟨m, hm.isPrime⟩,
      Ideal.smul_top_ne_top_of_le_ker_algebraMap m.ker_algebraMap_residueField.ge⟩

/-- **Nakayama's lemma on fibres over a base.** Let `A` be an `R`-algebra. A finite `A`-module `M`
is zero if its fibres `κ(p) ⊗[R] M` at the primes `p` of `R` are zero. The module `M` need not be
finite over `R`. -/
theorem subsingleton_of_forall_subsingleton_residueField_tensorProduct {A : Type*} [CommRing A]
    [Algebra R A] [Module A M] [IsScalarTower R A M] [Module.Finite A M]
    (h : ∀ p : PrimeSpectrum R, Subsingleton (p.asIdeal.ResidueField ⊗[R] M)) :
    Subsingleton M := by
  rw [subsingleton_iff_forall_subsingleton_residueField_tensorProduct (R := A)]
  intro q
  -- The fibre at `q` is a quotient of a base change of the fibre at the prime `p` below `q`.
  let p := q.asIdeal.comap (algebraMap R A)
  have : Subsingleton (p.ResidueField ⊗[R] M) := h ⟨p, inferInstance⟩
  let f := Ideal.ResidueField.mapₐ p q.asIdeal (Algebra.ofId R A) rfl
  let : Algebra p.ResidueField q.asIdeal.ResidueField := f.toAlgebra
  have : IsScalarTower R p.ResidueField q.asIdeal.ResidueField :=
    .of_algebraMap_eq' f.comp_algebraMap.symm
  have : Subsingleton (q.asIdeal.ResidueField ⊗[R] M) :=
    (TensorProduct.AlgebraTensorModule.cancelBaseChange R p.ResidueField q.asIdeal.ResidueField
      q.asIdeal.ResidueField M).symm.toEquiv.subsingleton
  exact (TensorProduct.mapOfCompatibleSMul_surjective A R R q.asIdeal.ResidueField M).subsingleton

/-- A faithful finite module has nonzero fibre `κ(p) ⊗[R] M` at every prime `p`. -/
theorem finrank_residueField_pos_of_faithfulSMul [Module.Finite R M] [FaithfulSMul R M]
    (p : PrimeSpectrum R) :
    0 < finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) := by
  have hp : p ∈ support R M := mem_support_iff_of_finite.2 <| by
    rw [annihilator_eq_bot.2 inferInstance]
    exact bot_le
  have := (mem_support_iff_nontrivial_residueField_tensorProduct p).1 hp
  exact finrank_pos

/-- A finite flat module whose fibres at all primes are nonzero is faithful. -/
theorem faithfulSMul_of_forall_finrank_residueField_pos [Module.Finite R M] [Module.Flat R M]
    (h : ∀ p : PrimeSpectrum R,
      0 < finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M)) :
    FaithfulSMul R M := by
  refine annihilator_eq_bot.1 (eq_bot_iff.2 fun r hr ↦ ?_)
  rw [mem_annihilator] at hr
  -- `r` vanishes in the localization at every maximal ideal `J`, where `M` is free and nonzero.
  refine (Submodule.mem_bot R).2 (eq_zero_of_localization r fun J hJ ↦ ?_)
  let p : PrimeSpectrum R := ⟨J, hJ.isPrime⟩
  have : Nontrivial (LocalizedModule J.primeCompl M) :=
    mem_support_iff.1 ((mem_support_iff_nontrivial_residueField_tensorProduct p).2
      (nontrivial_of_finrank_pos (h p)))
  have : Free (Localization.AtPrime J) (LocalizedModule J.primeCompl M) :=
    free_of_flat_of_isLocalRing
  refine smul_left_injective' (M := Localization.AtPrime J) (α := LocalizedModule J.primeCompl M)
    (funext fun x ↦ ?_)
  induction x using LocalizedModule.induction_on with
  | h m s =>
    simp [LocalizedModule.smul'_mk, hr]

/-- **Faithfulness is fibrewise.** A finite flat module over a commutative ring is faithful iff
its fibre `κ(p) ⊗[R] M` at every prime `p` is nonzero. -/
theorem faithfulSMul_iff_forall_finrank_residueField_pos [Module.Finite R M] [Module.Flat R M] :
    FaithfulSMul R M ↔ ∀ p : PrimeSpectrum R,
      0 < finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) :=
  ⟨fun _ ↦ finrank_residueField_pos_of_faithfulSMul,
    faithfulSMul_of_forall_finrank_residueField_pos⟩

end Module

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Surjectivity is detected by a family of tensor products.** Let `P i` be `R`-modules such that
every maximal ideal `m` of `R` satisfies `m • P i ≠ P i` for some `i`. Then a linear map `f` with
finite cokernel is surjective iff `P i ⊗ f` is surjective for all `i`. -/
theorem surjective_iff_forall_surjective_lTensor {ι : Type*} {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    (hP : ∀ m : Ideal R, m.IsMaximal → ∃ i, m • (⊤ : Submodule R (P i)) ≠ ⊤) (f : M →ₗ[R] N)
    [Module.Finite R (N ⧸ range f)] :
    Function.Surjective f ↔ ∀ i, Function.Surjective (f.lTensor (P i)) := by
  rw [← range_eq_top, ← Submodule.Quotient.subsingleton_iff,
    Module.subsingleton_iff_forall_subsingleton_tensorProduct hP]
  refine forall_congr' fun i ↦ ?_
  rw [← range_eq_top, ← Submodule.Quotient.subsingleton_iff]
  exact (lTensor.equiv (P i) f.exact_map_mkQ_range (range f).mkQ_surjective).symm.subsingleton_congr

/-- A linear map with finite cokernel is surjective iff it is surjective on the fibre at every
prime. -/
theorem surjective_iff_forall_surjective_lTensor_residueField (f : M →ₗ[R] N)
    [Module.Finite R (N ⧸ range f)] :
    Function.Surjective f ↔
      ∀ p : PrimeSpectrum R, Function.Surjective (f.lTensor p.asIdeal.ResidueField) :=
  surjective_iff_forall_surjective_lTensor (fun m hm ↦
    ⟨⟨m, hm.isPrime⟩,
      Ideal.smul_top_ne_top_of_le_ker_algebraMap m.ker_algebraMap_residueField.ge⟩) f

/-- A linear map from a finite module to a finite projective module is bijective iff it is
bijective on the fibre at every prime. -/
theorem bijective_iff_forall_bijective_lTensor_residueField [Module.Finite R M] [Module.Finite R N]
    [Module.Projective R N] (f : M →ₗ[R] N) :
    Function.Bijective f ↔
      ∀ p : PrimeSpectrum R, Function.Bijective (f.lTensor p.asIdeal.ResidueField) := by
  refine ⟨fun hf p ↦ ((LinearEquiv.ofBijective f hf).lTensor p.asIdeal.ResidueField).bijective,
    fun h ↦ ?_⟩
  have hsurj : Function.Surjective f :=
    (surjective_iff_forall_surjective_lTensor_residueField f).mpr fun p ↦ (h p).2
  refine ⟨?_, hsurj⟩
  -- `N` is flat and finitely presented, so the kernel of `f` is finite, and its fibres vanish
  -- because the fibres of `f` are injective.
  have : Module.FinitePresentation R N := Module.finitePresentation_of_projective R N
  have : Module.Finite R (ker f) :=
    Module.Finite.iff_fg.mpr (Module.FinitePresentation.fg_ker f hsurj)
  rw [← ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  refine (Module.subsingleton_iff_forall_subsingleton_residueField_tensorProduct (R := R)).mpr
    fun p ↦ subsingleton_tensorProduct_ker hsurj ?_
  rw [baseChange_eq_lTensor]
  exact (h p).1

/-- A surjection from a finite module onto a projective module is bijective as soon as, at every
prime, the fibre of the source has dimension at most the fibre of the target. -/
theorem bijective_of_surjective_of_forall_finrank_residueField_le [Module.Finite R M]
    [Module.Projective R N] (f : M →ₗ[R] N) (hf : Function.Surjective f)
    (h : ∀ p : PrimeSpectrum R,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) ≤
        Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] N)) :
    Function.Bijective f := by
  have : Module.Finite R N := Module.Finite.of_surjective f hf
  refine (bijective_iff_forall_bijective_lTensor_residueField f).mpr fun p ↦ ?_
  -- The fibre map is a surjection between spaces of the same finite dimension.
  rw [← baseChange_eq_lTensor]
  have hsurj : Function.Surjective (f.baseChange p.asIdeal.ResidueField) := by
    rw [baseChange_eq_lTensor]
    exact lTensor_surjective _ hf
  have heq := le_antisymm (h p) (finrank_le_finrank_of_surjective hsurj)
  exact ⟨(injective_iff_surjective_of_finrank_eq_finrank heq).mpr hsurj, hsurj⟩

end LinearMap

/-- **Fibrewise vanishing of an augmentation ideal.** Let `ε : B → R` be an augmentation of a
commutative `R`-algebra whose kernel is a finitely generated ideal of `B`, and let `S` be a set of
generators of this ideal, finite or not. If the elements of `S` vanish in the fibres `κ(p) ⊗[R] B`
at all primes `p` of `R`, then `ker ε = 0`. The algebra `B` need not be finite over `R`. -/
theorem AlgHom.ker_eq_bot_of_forall_one_tmul_eq_zero {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (ε : B →ₐ[R] R) (hfg : (RingHom.ker (ε : B →+* R)).FG) {S : Set B}
    (hker : RingHom.ker (ε : B →+* R) = Ideal.span S)
    (h : ∀ p : PrimeSpectrum R, ∀ s ∈ S, (1 : p.asIdeal.ResidueField) ⊗ₜ[R] s = 0) :
    RingHom.ker (ε : B →+* R) = ⊥ := by
  have : Module.Finite B (RingHom.ker (ε : B →+* R)) := Module.Finite.iff_fg.mpr hfg
  rw [← Submodule.subsingleton_iff_eq_bot,
    Module.subsingleton_iff_forall_subsingleton_residueField_tensorProduct (R := B)]
  intro q
  let K := q.asIdeal.ResidueField
  let p : PrimeSpectrum R := ⟨q.asIdeal.comap (algebraMap R B), inferInstance⟩
  -- The classes `1 ⊗ s` vanish in `κ(q) ⊗[R] B`, since `R → κ(q)` factors through `κ(p)`.
  have hK (s : B) (hs : s ∈ S) : (1 : K) ⊗ₜ[R] s = 0 := by
    let f : p.asIdeal.ResidueField →ₐ[R] K :=
      Ideal.ResidueField.mapₐ p.asIdeal q.asIdeal (Algebra.ofId R B) rfl
    simpa using congrArg (f.toLinearMap.rTensor B) (h p s hs)
  -- Project them to the direct summand `ker ε`.
  have hq (s : RingHom.ker (ε : B →+* R)) (hs : (s : B) ∈ S) : (1 : K) ⊗ₜ[B] s = 0 := by
    simpa [ε.augmentationProjection_of_mem_ker s.property] using congrArg
      (TensorProduct.mapOfCompatibleSMul B R R K _ ∘ₗ ε.augmentationProjection.lTensor K)
      (hK s hs)
  have hspan : Submodule.span B (Subtype.val ⁻¹' S : Set (RingHom.ker (ε : B →+* R))) = ⊤ := by
    rw [hker]
    exact Submodule.span_span_coe_preimage
  have hzero : TensorProduct.mk B K (RingHom.ker (ε : B →+* R)) 1 = 0 :=
    LinearMap.ext_on hspan fun s hs ↦ hq s hs
  have hid : (LinearMap.id : K ⊗[B] RingHom.ker (ε : B →+* R) →ₗ[K] _) = 0 :=
    LinearMap.ext_one_tmul fun m ↦ LinearMap.congr_fun hzero m
  exact subsingleton_of_forall_eq 0 fun z ↦ LinearMap.congr_fun hid z

/-- **Injectivity on fibres for surjections of algebras.** Let `f : A → B` be a surjection of
`R`-algebras, where `A` is of finite type and `B` is flat and of finite presentation over `R`. If
`f` is injective on the fibres at all primes of `R`, then it is injective. The algebras need not be
finite over `R`. -/
theorem AlgHom.injective_of_surjective_of_forall_injective_lTensor_residueField {R A B : Type*}
    [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] [Algebra.FiniteType R A]
    [Algebra.FinitePresentation R B] [Module.Flat R B] (f : A →ₐ[R] B)
    (hf : Function.Surjective f)
    (h : ∀ p : PrimeSpectrum R,
      Function.Injective (f.toLinearMap.lTensor p.asIdeal.ResidueField)) :
    Function.Injective f := by
  let K : Ideal A := RingHom.ker (f : A →+* B)
  have hK : K.restrictScalars R = LinearMap.ker f.toLinearMap := by
    ext x
    simp [K]
  -- The kernel is a finitely generated ideal, and it commutes with base change, as `B` is flat.
  have : Module.Finite A K := by
    algebraize [(f : A →+* B)]
    have : IsScalarTower R A B := .of_algHom f
    have := Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R A B
    exact Module.Finite.iff_fg.mpr
      (Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId A B) hf)
  rw [← f.coe_toRingHom, RingHom.injective_iff_ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  refine Module.subsingleton_of_forall_subsingleton_residueField_tensorProduct (R := R) (A := A)
    fun p ↦ ?_
  have hp : Function.Injective (f.toLinearMap.baseChange p.asIdeal.ResidueField) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact h p
  have := LinearMap.subsingleton_tensorProduct_ker (f := f.toLinearMap) hf hp
  rw [← hK] at this
  exact (((K.restrictScalarsEquiv R A).restrictScalars R).lTensor
    p.asIdeal.ResidueField).symm.toEquiv.subsingleton
