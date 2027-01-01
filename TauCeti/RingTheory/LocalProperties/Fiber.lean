/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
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
`LinearMap.surjective_iff_forall_surjective_lTensor`).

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

A finite module `M` over an `R`-algebra `A` can also be tested in tensor products over `R` instead
of `A`: it vanishes as soon as `κ(q) ⊗[R] M = 0` for all primes `q` of `A`
(`Module.subsingleton_of_forall_subsingleton_residueField_tensorProduct`, and
`Ideal.eq_bot_of_forall_subsingleton_residueField_tensorProduct` for finitely generated ideals). So
a flat closed subscheme `V(I)` of `Spec A`, with `I` finitely generated, is all of `Spec A` if it
contains every fibre of `Spec A` over `Spec R` (`Ideal.eq_bot_of_forall_map_includeRight_eq_bot`).
For `I` not finitely generated this can fail: let `R` be a discrete valuation ring with fraction
field `K`, and take the ideal `K ⧸ R` of square zero in `R ⊕ K ⧸ R`.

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

variable (R) in
/-- **Nakayama's lemma for modules over an algebra.** Let `A` be an `R`-algebra. A finite `A`-module
`M` is zero if `κ(q) ⊗[R] M` is zero for every prime `q` of `A`. The tensor product is over `R`, and
`M` need not be finite over `R`. -/
theorem subsingleton_of_forall_subsingleton_residueField_tensorProduct {A : Type*} [CommRing A]
    [Algebra R A] [Module A M] [IsScalarTower R A M] [Module.Finite A M]
    (h : ∀ q : PrimeSpectrum A, Subsingleton (q.asIdeal.ResidueField ⊗[R] M)) : Subsingleton M :=
  subsingleton_iff_forall_subsingleton_residueField_tensorProduct.mpr fun q ↦
    have := h q
    (TensorProduct.mapOfCompatibleSMul_surjective A R R q.asIdeal.ResidueField M).subsingleton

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

namespace Ideal

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {I : Ideal A}

/-- A finitely generated ideal `I` of an `R`-algebra `A` is zero if `κ(q) ⊗[R] I` is zero for every
prime `q` of `A`. The tensor product is over `R`, and `I` need not be finite over `R`. -/
theorem eq_bot_of_forall_subsingleton_residueField_tensorProduct (hI : I.FG)
    (h : ∀ q : PrimeSpectrum A,
      Subsingleton (q.asIdeal.ResidueField ⊗[R] I.restrictScalars R)) : I = ⊥ := by
  have : Module.Finite A I := Module.Finite.iff_fg.mpr hI
  refine Submodule.subsingleton_iff_eq_bot.mp
    (Module.subsingleton_of_forall_subsingleton_residueField_tensorProduct R (A := A) fun q ↦ ?_)
  exact (((I.restrictScalarsEquiv R A).restrictScalars R).lTensor
    q.asIdeal.ResidueField).toEquiv.subsingleton_congr.mp (h q)

/-- **A flat quotient algebra is the whole algebra if its fibres are.** Let `I` be a finitely
generated ideal of an `R`-algebra `A` such that `A ⧸ I` is flat over `R`. If the extension of `I` to
the fibre `κ(p) ⊗[R] A` is zero for every prime `p` of `R`, then `I = 0`. -/
theorem eq_bot_of_forall_map_includeRight_eq_bot (hI : I.FG) [Module.Flat R (A ⧸ I)]
    (h : ∀ p : PrimeSpectrum R,
      (I.map (Algebra.TensorProduct.includeRight : A →ₐ[R] p.asIdeal.ResidueField ⊗[R] A) :
        Ideal (p.asIdeal.ResidueField ⊗[R] A)) = ⊥) :
    I = ⊥ := by
  refine eq_bot_of_forall_subsingleton_residueField_tensorProduct (R := R) hI fun q ↦ ?_
  let p : PrimeSpectrum R := ⟨q.asIdeal.comap (algebraMap R A), inferInstance⟩
  let κ := q.asIdeal.ResidueField
  let := (ResidueField.mapₐ p.asIdeal q.asIdeal (Algebra.ofId R A) rfl).toAlgebra
  have : IsScalarTower R p.asIdeal.ResidueField κ := .of_algHom _
  have hker : LinearMap.ker (Quotient.mkₐ R I).toLinearMap = I.restrictScalars R := by
    ext x
    simp [Quotient.eq_zero_iff_mem]
  have hex : Function.Exact (I.restrictScalars R).subtype (Quotient.mkₐ R I).toLinearMap := by
    rw [LinearMap.exact_iff, hker, Submodule.range_subtype]
  -- The fibre of `I` at `p` vanishes, because `A ⧸ I` is flat.
  have : Subsingleton (p.asIdeal.ResidueField ⊗[R] I.restrictScalars R) := by
    rw [← hker]
    refine LinearMap.subsingleton_tensorProduct_ker (Quotient.mkₐ_surjective R _)
      ((injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_)
    rw [LinearMap.baseChange_eq_lTensor] at hz
    have hz' : z ∈ (I.map (Algebra.TensorProduct.includeRight :
        A →ₐ[R] p.asIdeal.ResidueField ⊗[R] A)).restrictScalars R :=
      (map_includeRight_eq I).ge ((lTensor_exact _ hex (Quotient.mkₐ_surjective R I) z).mp hz)
    rwa [h p, Submodule.restrictScalars_mem, mem_bot] at hz'
  exact (TensorProduct.AlgebraTensorModule.cancelBaseChange R p.asIdeal.ResidueField κ κ
    (I.restrictScalars R)).symm.toEquiv.subsingleton

end Ideal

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
