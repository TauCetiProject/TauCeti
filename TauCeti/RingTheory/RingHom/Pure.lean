/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.Algebra.Algebra.Tower
public import TauCeti.RingTheory.Pure.Basic

/-!
# Pure ring homomorphisms

A ring homomorphism `f : R →+* S` of commutative rings is *pure* if it is pure as a map of
`R`-modules (`LinearMap.IsPure`): for every `R`-module `P`, the map `P → P ⊗[R] S` is injective.
Pure ring maps are injective, every faithfully flat ring map is pure, and a ring map is faithfully
flat exactly when it is flat and pure. Purity is what makes contracted ideals and, more generally,
injectivity survive base change; it is the condition in the direct summand theorem.

## Main definitions

* `RingHom.IsPure`: `f : R →+* S` is pure if `R → S` is a pure map of `R`-modules.

## Main results

* `RingHom.IsPure.injective_tensorProduct_mk`, `RingHom.isPure_algebraMap_iff_forall_injective`:
  `R → S` is pure iff `P → S ⊗[R] P` is injective for every `R`-module `P`.
* `RingHom.isPure_algebraMap_iff_forall_injective_algebraMap`: `R → S` is pure iff
  `R' → R' ⊗[R] S` is injective for every commutative `R`-algebra `R'`.
* `RingHom.IsPure.injective`, `RingHom.IsPure.id`, `RingHom.IsPure.comp`,
  `RingHom.IsPure.of_comp`: pure ring maps are injective, contain the identities, are closed
  under composition, and if `g ∘ f` is pure then so is `f`.
* `RingHom.IsPure.algebraMap_tensorProduct`, `RingHom.IsPure.includeRight_tensorProduct`: purity is
  stable under base change.
* `RingHom.IsPure.comap_map_eq_self`: along a pure map, every ideal is contracted from its
  extension.
* `RingHom.IsPure.isNoetherianRing`: a ring with a pure map to a Noetherian ring is Noetherian.
* `RingHom.IsPure.comap_le_iInf_pow_of_isIdempotentElem`: along a pure map, an idempotent ideal
  contained in the extension of `J` contracts into every power of `J`.
* `RingHom.IsPure.exists_isPrime_le_of_not_isUnit`: for a pure map `f` out of a domain and a
  nonzero nonunit `t`, some prime of the target not containing `f t` specializes to one containing
  it.
* `RingHom.IsPure.of_bijective`, `RingHom.IsPure.containsIdentities`,
  `RingHom.IsPure.stableUnderComposition`, `RingHom.IsPure.respectsIso`,
  `RingHom.IsPure.isStableUnderBaseChange`: the same laws as properties of ring homomorphisms.
* `RingHom.FaithfullyFlat.isPure`, `RingHom.faithfullyFlat_iff_flat_and_isPure`: a ring map is
  faithfully flat iff it is flat and pure.
* `Subalgebra.isPure_val_of_faithfullyFlat`: over the base ring, the inclusion of a subalgebra `D`
  of `B` is pure if `B` is faithfully flat over `D`.
* `Module.Flat.of_isPure_algebraMap_of_flat`, `RingHom.Flat.of_comp_of_isPure`: if `R → T` is
  flat and factors through `R → S` with `S → T` pure, then `R → S` is flat. This is the ring
  form of `LinearMap.IsPure.flat_of_flat`.
* `Subalgebra.flat_quotient_of_isPure_algebraMap`: if `B` is a subalgebra of a flat `R`-algebra `S`
  and `B → S` is pure, for instance faithfully flat, then `S ⧸ B` is flat over `R`.
* `RingHom.FaithfullyFlat.of_comp_of_isPure`: if `g ∘ f` is faithfully flat and `g` is pure, then
  `f` is faithfully flat.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), Annexe A,
  Lemme A.2.1.
* The Stacks Project, Section *Universally injective module maps*.
-/

public section

open TensorProduct

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} {T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- A ring homomorphism `f : R →+* S` is *pure* if it is pure as a map of `R`-modules: the map
`P ⊗[R] R → P ⊗[R] S` is injective for every `R`-module `P` (`LinearMap.IsPure`). -/
def IsPure (f : R →+* S) : Prop :=
  letI := f.toAlgebra
  (Algebra.linearMap R S).IsPure

/-- The structure map of an algebra is pure iff it is pure as a map of `R`-modules. -/
theorem isPure_algebraMap_iff [Algebra R S] :
    (algebraMap R S).IsPure ↔ (Algebra.linearMap R S).IsPure := by
  rw [IsPure, toAlgebra_algebraMap]

section Algebra

variable [Algebra R S]

/-- If `R → S` is pure, then `P → S ⊗[R] P`, `p ↦ 1 ⊗ p`, is injective for every `R`-module `P`,
in any universe. -/
theorem IsPure.injective_tensorProduct_mk (h : (algebraMap R S).IsPure) (P : Type*)
    [AddCommGroup P] [Module R P] : Function.Injective (TensorProduct.mk R S P 1) := by
  rw [injective_mk_one_iff]
  exact (isPure_algebraMap_iff.mp h).rTensor_injective P

/-- `R → S` is pure if and only if `P → S ⊗[R] P`, `p ↦ 1 ⊗ p`, is injective for every
`R`-module `P`. -/
theorem isPure_algebraMap_iff_forall_injective :
    (algebraMap R S).IsPure ↔ ∀ (P : Type u) [AddCommGroup P] [Module R P],
      Function.Injective (TensorProduct.mk R S P 1) := by
  refine ⟨fun h P _ _ ↦ h.injective_tensorProduct_mk P, fun H ↦ ?_⟩
  rw [isPure_algebraMap_iff, LinearMap.isPure_iff]
  intro P _ _
  exact (LinearMap.lTensor_inj_iff_rTensor_inj P _).mpr ((injective_mk_one_iff P S).mp (H P))

/-- If `R → S` is pure, then `R' → R' ⊗[R] S` is injective for every commutative `R`-algebra `R'`,
in any universe. -/
theorem IsPure.injective_algebraMap_tensorProduct (h : (algebraMap R S).IsPure) (R' : Type*)
    [CommRing R'] [Algebra R R'] : Function.Injective (algebraMap R' (R' ⊗[R] S)) := by
  have := (isPure_algebraMap_iff.mp h).lTensor_injective R'
  rw [← Algebra.TensorProduct.linearMap_comp_rid, LinearMap.coe_comp] at this
  exact this.of_comp_right (Algebra.TensorProduct.rid R R R').surjective

/-- `R → S` is pure if and only if `R' → R' ⊗[R] S` is injective for every commutative
`R`-algebra `R'`. For the converse, an `R`-module `P` is a direct summand of the trivial
square-zero extension `R ⊕ P`. -/
theorem isPure_algebraMap_iff_forall_injective_algebraMap :
    (algebraMap R S).IsPure ↔ ∀ (R' : Type u) [CommRing R'] [Algebra R R'],
      Function.Injective (algebraMap R' (R' ⊗[R] S)) := by
  refine ⟨fun h R' _ _ ↦ h.injective_algebraMap_tensorProduct R', fun H ↦ ?_⟩
  rw [isPure_algebraMap_iff, LinearMap.isPure_iff]
  intro P _ _
  let _ : Module Rᵐᵒᵖ P := Module.compHom P ((RingHom.id R).fromOpposite fun _ _ ↦ .all _ _)
  have : IsCentralScalar R P := ⟨fun _ _ ↦ rfl⟩
  have h := (H (TrivSqZeroExt R P)).comp (TrivSqZeroExt.inr_injective (R := R) (M := P))
  -- `inr p ⊗ 1` is the image of `p ⊗ 1` under `inr ⊗ S`.
  rw [← EquivLike.injective_comp (TensorProduct.rid R P).symm]
  refine Function.Injective.of_comp (f := (TrivSqZeroExt.inrHom R P).rTensor S) ?_
  convert h using 1
  ext p
  simp [Algebra.TensorProduct.algebraMap_apply]

/-- If `R → S` is pure, then so is its base change `R' → R' ⊗[R] S`. -/
theorem IsPure.algebraMap_tensorProduct (h : (algebraMap R S).IsPure) (R' : Type*)
    [CommRing R'] [Algebra R R'] : (algebraMap R' (R' ⊗[R] S)).IsPure := by
  rw [isPure_algebraMap_iff]
  have : Algebra.linearMap R' (R' ⊗[R] S) =
      (Algebra.linearMap R S).baseChange R' ∘ₗ
        (AlgebraTensorModule.rid R R' R').symm.toLinearMap := by
    ext
    simp [Algebra.TensorProduct.algebraMap_apply]
  rw [this]
  exact ((isPure_algebraMap_iff.mp h).baseChange R').comp (LinearEquiv.isPure _)

end Algebra

namespace IsPure

/-- A pure ring homomorphism is injective. -/
theorem injective {f : R →+* S} (hf : f.IsPure) : Function.Injective f := by
  algebraize [f]
  rw [← algebraMap_toAlgebra f, isPure_algebraMap_iff] at hf
  exact hf.injective

variable (R) in
/-- The identity ring homomorphism is pure. -/
theorem id : (RingHom.id R).IsPure := by
  rw [← Algebra.algebraMap_self, isPure_algebraMap_iff]
  exact LinearMap.isPure_of_comp_eq_id (g := LinearMap.id) (by ext; simp)

/-- The composite of pure ring homomorphisms is pure. -/
theorem comp {f : R →+* S} {g : S →+* T} (hf : f.IsPure) (hg : g.IsPure) : (g.comp f).IsPure := by
  algebraize [f, g, g.comp f]
  rw [← algebraMap_toAlgebra (g.comp f), isPure_algebraMap_iff,
    IsScalarTower.linearMap_eq_restrictScalars_comp R S T]
  exact (LinearMap.IsPure.restrictScalars hg).comp hf

/-- If `g ∘ f` is pure, then `f` is pure. -/
theorem of_comp {f : R →+* S} {g : S →+* T} (h : (g.comp f).IsPure) : f.IsPure := by
  algebraize [f, g, g.comp f]
  rw [← algebraMap_toAlgebra (g.comp f), isPure_algebraMap_iff,
    IsScalarTower.linearMap_eq_restrictScalars_comp R S T] at h
  exact h.of_comp

/-- A bijective ring homomorphism is pure. -/
theorem of_bijective {f : R →+* S} (hf : Function.Bijective f) : f.IsPure := by
  algebraize [f]
  rw [← algebraMap_toAlgebra f, isPure_algebraMap_iff]
  exact (LinearEquiv.ofBijective (Algebra.linearMap R S) hf).isPure

/-- If `R → S` is pure, then so is its base change `R' → S ⊗[R] R'`, with `R'` on the right. This is
`RingHom.IsPure.algebraMap_tensorProduct` up to the symmetry of the tensor product. -/
theorem includeRight_tensorProduct [Algebra R S] (h : (algebraMap R S).IsPure) (R' : Type*)
    [CommRing R'] [Algebra R R'] :
    ((Algebra.TensorProduct.includeRight : R' →ₐ[R] S ⊗[R] R') : R' →+* S ⊗[R] R').IsPure := by
  have hcomp : ((Algebra.TensorProduct.includeRight : R' →ₐ[R] S ⊗[R] R') : R' →+* S ⊗[R] R') =
      (Algebra.TensorProduct.comm R R' S : R' ⊗[R] S →+* S ⊗[R] R').comp
        (algebraMap R' (R' ⊗[R] S)) := by
    ext x
    simp [Algebra.TensorProduct.algebraMap_apply]
  rw [hcomp]
  exact (h.algebraMap_tensorProduct R').comp
    (of_bijective (Algebra.TensorProduct.comm R R' S).bijective)

/-- Identities are pure. -/
theorem containsIdentities : ContainsIdentities IsPure := RingHom.IsPure.id

/-- Pure ring homomorphisms are closed under composition. -/
theorem stableUnderComposition : StableUnderComposition IsPure := by
  introv R hf hg
  exact hf.comp hg

/-- Purity is invariant under composing with ring isomorphisms. -/
theorem respectsIso : RespectsIso IsPure :=
  stableUnderComposition.respectsIso fun e ↦ of_bijective e.bijective

/-- Purity is stable under base change. -/
theorem isStableUnderBaseChange : IsStableUnderBaseChange IsPure :=
  .mk respectsIso fun _ _ _ _ _ _ _ _ h ↦ h.algebraMap_tensorProduct _

open Algebra.TensorProduct in
/-- Along a pure ring homomorphism, the extension of an ideal contracts to the ideal itself.
This generalizes `Ideal.comap_map_eq_self_of_faithfullyFlat`. -/
theorem comap_map_eq_self {f : R →+* S} (hf : f.IsPure) (I : Ideal R) : (I.map f).comap f = I := by
  algebraize [f]
  rw [← algebraMap_toAlgebra f] at hf ⊢
  refine le_antisymm (fun x hx ↦ ?_) Ideal.le_comap_map
  rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem] at hx
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  -- `1 ⊗ x` is the image of the class of `x` in `S ⧸ I S ≃ S ⊗[R] (R ⧸ I)`, which is zero.
  apply hf.injective_tensorProduct_mk (R ⧸ I)
  rw [map_zero, ← (quotIdealMapEquivTensorQuot S I).symm.map_eq_zero_iff]
  simp [← Algebra.algebraMap_eq_smul_one, hx]

/-- A ring admitting a pure homomorphism to a Noetherian ring is Noetherian: extension of ideals
along a pure map is an order embedding, by `RingHom.IsPure.comap_map_eq_self`. -/
theorem isNoetherianRing {f : R →+* S} (hf : f.IsPure) [IsNoetherianRing S] :
    IsNoetherianRing R := by
  rw [isNoetherianRing_iff, isNoetherian_iff]
  exact (OrderEmbedding.ofMapLEIff (Ideal.map f) fun I J ↦
    ⟨fun h ↦ by simpa only [hf.comap_map_eq_self] using Ideal.comap_mono (f := f) h,
      Ideal.map_mono⟩).wellFoundedGT

/-- Let `f : R →+* S` be a pure ring homomorphism and `K` an idempotent ideal of `S` contained in
the extension of an ideal `J` of `R`. Then the contraction of `K` lies in every power of `J`. -/
theorem comap_le_iInf_pow_of_isIdempotentElem {f : R →+* S} (hf : f.IsPure) {J : Ideal R}
    {K : Ideal S} (hK : IsIdempotentElem K) (hKJ : K ≤ J.map f) :
    K.comap f ≤ ⨅ n : ℕ, J ^ n := by
  refine le_iInf fun n ↦ ?_
  calc K.comap f ≤ (K ^ (n + 1)).comap f := by rw [hK.pow_succ_eq]
    _ ≤ ((J ^ (n + 1)).map f).comap f := by
      rw [Ideal.map_pow]
      exact Ideal.comap_mono (Ideal.pow_right_mono hKJ _)
    _ = J ^ (n + 1) := hf.comap_map_eq_self _
    _ ≤ J ^ n := Ideal.pow_le_pow_right n.le_succ

/-- Let `f : R →+* S` be pure, with `R` a domain, and let `t` be a nonzero nonunit of `R`. Then
some prime of `S` not containing `f t` is contained in a prime containing `f t`. On spectra: the
open set `D(f t)` of `Spec S` has a point specializing into the closed set `V(f t)`. -/
theorem exists_isPrime_le_of_not_isUnit [IsDomain R] {f : R →+* S} (hf : f.IsPure) {t : R}
    (ht : ¬IsUnit t) (ht0 : t ≠ 0) :
    ∃ P Q : Ideal S, P.IsPrime ∧ Q.IsPrime ∧ P ≤ Q ∧ f t ∉ P ∧ f t ∈ Q := by
  -- `I` consists of the elements of `S` killed by a power of `f t`.
  let I := RingHom.ker (algebraMap S (Localization.Away (f t)))
  have hI (s : S) : s ∈ I ↔ ∃ n : ℕ, f t ^ n * s = 0 := by
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff (Submonoid.powers (f t))]
    simp [Submonoid.mem_powers_iff]
  -- First, `I` and `f t` do not generate `S`: from `1 = i + c * f t` with `f t ^ n * i = 0` we
  -- would get `f (t ^ n) ∈ (t ^ (n + 1)) S`, so `t ^ (n + 1) ∣ t ^ n` by purity.
  have hIt : I ⊔ Ideal.span {f t} ≠ ⊤ := by
    intro htop
    obtain ⟨i, hi, y, hy, hiy⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top (x := (1 : S)))
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    obtain ⟨n, hn⟩ := (hI i).mp hi
    have hmem : t ^ n ∈ ((Ideal.span {t ^ (n + 1)}).map f).comap f := by
      simp only [Ideal.mem_comap, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton',
        map_pow]
      refine ⟨c, ?_⟩
      calc c * f t ^ (n + 1) = f t ^ n * (i + c * f t) := by rw [mul_add, hn, zero_add]; ring
        _ = f t ^ n := by rw [hiy, mul_one]
    rw [hf.comap_map_eq_self, Ideal.mem_span_singleton, pow_dvd_pow_iff ht0 ht] at hmem
    omega
  obtain ⟨Q, hQ, hIQ⟩ := Ideal.exists_le_maximal _ hIt
  -- A prime `P` avoiding both `S \ Q` and the powers of `f t` lies in `Q` and misses `f t`.
  let M := Q.primeCompl ⊔ Submonoid.powers (f t)
  have hM : Disjoint ((⊥ : Ideal S) : Set S) M := by
    refine Set.disjoint_left.mpr fun z hz hzM ↦ ?_
    obtain ⟨y, hy, _, ⟨n, rfl⟩, hyz⟩ := Submonoid.mem_sup.mp hzM
    exact hy (hIQ (Ideal.mem_sup_left ((hI y).mpr ⟨n, by rw [mul_comm, hyz]; exact hz⟩)))
  obtain ⟨P, hP, -, hPM⟩ := Ideal.exists_le_prime_disjoint _ M hM
  refine ⟨P, Q, hP, hQ.isPrime, fun x hxP ↦ ?_, fun htP ↦ ?_,
    hIQ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))⟩
  · by_contra hxQ
    exact Set.disjoint_left.mp hPM hxP (Submonoid.mem_sup_left (Ideal.mem_primeCompl_iff.mpr hxQ))
  · exact Set.disjoint_left.mp hPM htP (Submonoid.mem_sup_right (Submonoid.mem_powers _))

end IsPure

/-- A faithfully flat ring homomorphism is pure. -/
theorem FaithfullyFlat.isPure {f : R →+* S} (hf : f.FaithfullyFlat) : f.IsPure := by
  algebraize [f]
  rw [← algebraMap_toAlgebra f, isPure_algebraMap_iff_forall_injective]
  rw [← algebraMap_toAlgebra f, faithfullyFlat_algebraMap_iff] at hf
  exact fun P _ _ ↦ Module.FaithfullyFlat.tensorProduct_mk_injective P

/-- A ring homomorphism is faithfully flat if and only if it is flat and pure. -/
theorem faithfullyFlat_iff_flat_and_isPure {f : R →+* S} :
    f.FaithfullyFlat ↔ f.Flat ∧ f.IsPure := by
  refine ⟨fun hf ↦ ⟨hf.flat, hf.isPure⟩, fun ⟨hflat, hpure⟩ ↦ ?_⟩
  algebraize [f]
  rw [← algebraMap_toAlgebra f, faithfullyFlat_algebraMap_iff,
    Module.FaithfullyFlat.iff_flat_and_lTensor_reflects_triviality]
  rw [← algebraMap_toAlgebra f] at hflat hpure
  refine ⟨flat_algebraMap_iff.mp hflat, fun N _ _ _ ↦ ?_⟩
  exact (hpure.injective_tensorProduct_mk N).subsingleton

end RingHom

namespace Module.Flat

variable (R S T : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T]

/-- **Flatness descends along pure maps.** If `T` is flat over `R` and `S → T` is pure, then `S`
is flat over `R`. -/
theorem of_isPure_algebraMap_of_flat (h : (algebraMap S T).IsPure) [Flat R T] : Flat R S :=
  ((RingHom.isPure_algebraMap_iff.mp h).restrictScalars (R := R)).flat_of_flat

end Module.Flat

/-- If the inclusion `B → S` of a subalgebra of a flat `R`-algebra `S` is pure as a ring
homomorphism, for instance faithfully flat, then the `R`-module `S ⧸ B` is flat. -/
theorem Subalgebra.flat_quotient_of_isPure_algebraMap {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (B : Subalgebra R S) (h : (algebraMap B S).IsPure) :
    Module.Flat R (S ⧸ Subalgebra.toSubmodule B) := by
  have hval : (Algebra.linearMap B S).restrictScalars R = (B.val : B →ₗ[R] S) := by
    ext
    simp
  rw [← Submodule.isPure_subtype_iff_flat, Subalgebra.toSubmodule_subtype, ← hval]
  exact (RingHom.isPure_algebraMap_iff.mp h).restrictScalars

/-- **Flatness descends along pure maps.** If `g ∘ f` is flat and `g` is pure, then `f` is
flat. -/
theorem RingHom.Flat.of_comp_of_isPure {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} {g : S →+* T} (hgf : (g.comp f).Flat) (hg : g.IsPure) : f.Flat := by
  algebraize [f, g, g.comp f]
  rw [← algebraMap_toAlgebra (g.comp f), flat_algebraMap_iff] at hgf
  rw [← algebraMap_toAlgebra f, flat_algebraMap_iff]
  exact Module.Flat.of_isPure_algebraMap_of_flat R S T hg

/-- **Faithful flatness descends along pure maps.** If `g ∘ f` is faithfully flat and `g` is pure,
for instance faithfully flat, then `f` is faithfully flat. -/
theorem RingHom.FaithfullyFlat.of_comp_of_isPure {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] {f : R →+* S} {g : S →+* T} (hgf : (g.comp f).FaithfullyFlat) (hg : g.IsPure) :
    f.FaithfullyFlat :=
  faithfullyFlat_iff_flat_and_isPure.2 ⟨hgf.flat.of_comp_of_isPure hg, hgf.isPure.of_comp⟩

/-- Let `D` be a subalgebra of a commutative `R`-algebra `B`. If `B` is faithfully flat over `D`,
then the inclusion of `D` into `B` is pure as a map of `R`-modules. -/
theorem Subalgebra.isPure_val_of_faithfullyFlat {R B : Type*} [CommRing R] [CommRing B]
    [Algebra R B] (D : Subalgebra R B) [Module.FaithfullyFlat D B] : D.val.toLinearMap.IsPure := by
  have h : (Algebra.linearMap D B).restrictScalars R = D.val.toLinearMap := by
    ext x
    simp
  rw [← h]
  exact (RingHom.isPure_algebraMap_iff.mp
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance).isPure).restrictScalars
