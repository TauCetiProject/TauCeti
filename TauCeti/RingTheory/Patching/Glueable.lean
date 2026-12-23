/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.Data
public import TauCeti.RingTheory.Patching.GlueingPair
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Glueable modules

Let `R → R'` be a map of commutative rings and `f ∈ R`. Write `M[f^∞]` for the `f`-power torsion
of an `R`-module `M`, `R_f` for a localization of `R` away from `f` and `R'_f` for a localization
of `R'` away from the image `f'` of `f`. Following the Stacks project, `M` is *glueable* for
`(R → R', f)` when `m ↦ 1 ⊗ m` is injective on `M[f^∞]` (`TauCeti.IsGlueable`).

Since the kernel of `M → R_f ⊗[R] M` is `M[f^∞]`, glueability says exactly that the diagonal
`M → (R' ⊗[R] M) × (R_f ⊗[R] M)` is injective. When `(R → R', f)` is a glueing pair, the
square `R → R'`, `R_f → R'_f` is exact, and over an exact square the patching sequence
`M → (R' ⊗[R] M) × (R_f ⊗[R] M) → R'_f ⊗[R] M → 0` of every module is exact. So for a glueing
pair, `M` is glueable exactly when the sequence

`0 → M → (R' ⊗[R] M) × (R_f ⊗[R] M) → R'_f ⊗[R] M → 0`

is exact, and exactly when `M` is recovered as the module of sections of its canonical patching
datum `Can M = (R' ⊗[R] M, R_f ⊗[R] M, can)`. Glueable modules are the source category of the
Beauville–Laszlo theorem, which identifies them with patching data over the square.

Exactness in the middle also makes `M[f^∞] → (R' ⊗[R] M)[f^∞]` surjective, so for a glueing pair
`M` is glueable exactly when this map of torsion submodules is bijective (Stacks, Lemma 15.92.10).
Flat modules are glueable (Stacks, Remark 15.92.11), and so is every module without `f`-power
torsion, for instance every module on which `f` acts injectively or every module over `R` when
`f` is a unit.

## Main definitions

* `TauCeti.IsGlueable R' f M`: `M` is glueable for `(R → R', f)`.

## Main results

* `TauCeti.isGlueable_iff_injective_patchingDiagonal`: `M` is glueable if and only if the diagonal
  `M → (R' ⊗[R] M) × (R_f ⊗[R] M)` is injective.
* `TauCeti.GlueingPair.isGlueable_iff_bijOn`: for a glueing pair, `M` is glueable if and only if
  `M[f^∞] → (R' ⊗[R] M)[f^∞]` is bijective (Stacks, Lemma 15.92.10).
* `TauCeti.ExactSquare.isGlueable_iff_bijective_canUnit`: over an exact square with one side
  `R_f`, `M` is glueable if and only if it is recovered from its canonical patching datum.
* `TauCeti.GlueingPair.isGlueable_of_flat`: flat modules are glueable (Stacks, Remark 15.92.11).
* `TauCeti.isGlueable_of_isSMulRegular`: a module on which `f` acts injectively is glueable.
* `TauCeti.GlueingPair.flat_iff_of_isGlueable`: for a glueing pair, a glueable module `M` is flat
  if and only if `R' ⊗[R] M` is flat over `R'` and `M_f` is flat over `R_f`.

## References

* [The Stacks Project, Section 15.92](https://stacks.math.columbia.edu/tag/0BNI), glueable
  modules: Lemma 15.92.10 (Tag 0BNW) and Remark 15.92.11 (Tag 0BNX).
* A. Beauville and Y. Laszlo, *Un lemme de descente*, C. R. Acad. Sci. Paris Sér. I Math. 320
  (1995), 335–340: descent of flatness.
-/

public section

open TensorProduct

namespace TauCeti

universe u v w

section Definition

variable {R : Type*} (R' : Type*) [CommRing R] [CommRing R'] [Algebra R R'] (f : R)
  (M : Type*) [AddCommGroup M] [Module R M]

/-- An `R`-module `M` is *glueable* for the pair `(R → R', f)` when the map `m ↦ 1 ⊗ m` from `M`
to `R' ⊗[R] M` is injective on the `f`-power torsion of `M`. Equivalently, the diagonal
`M → (R' ⊗[R] M) × M_f` is injective (`TauCeti.isGlueable_iff_injective_patchingDiagonal`); for a
glueing pair, whose square is exact, this says that `0 → M → (R' ⊗[R] M) × M_f → R'_f ⊗[R] M → 0`
is exact. -/
def IsGlueable : Prop :=
  Set.InjOn (TensorProduct.mk R R' M 1) (Submodule.torsion' R M (Submonoid.powers f))

variable {R' f M}

/-- `M` is glueable for `(R → R', f)` exactly when no nonzero `f`-power torsion element `m` of `M`
has `1 ⊗ m = 0` in `R' ⊗[R] M`. -/
theorem isGlueable_iff :
    IsGlueable R' f M ↔ ∀ m ∈ Submodule.torsion' R M (Submonoid.powers f),
      (1 : R') ⊗ₜ[R] m = 0 → m = 0 := by
  rw [IsGlueable, ← LinearMap.disjoint_ker_iff_injOn, LinearMap.disjoint_ker]
  simp only [TensorProduct.mk_apply]

/-- A module without `f`-power torsion is glueable for every `R → R'`; this covers every module
when `f` is a unit. -/
theorem isGlueable_of_isSMulRegular (hf : IsSMulRegular M f) : IsGlueable R' f M :=
  isGlueable_iff.mpr fun m hm _ ↦ by rwa [hf.torsion'_powers_eq_bot, Submodule.mem_bot] at hm

end Definition

section Localization

variable {R R' R₂ : Type*} [CommRing R] [CommRing R'] [CommRing R₂] [Algebra R R'] [Algebra R R₂]
  {f : R} [IsLocalization.Away f R₂] {M : Type*} [AddCommGroup M] [Module R M]

variable (R₂) in
/-- `M` is glueable for `(R → R', f)` if and only if the diagonal
`M → (R' ⊗[R] M) × (R_f ⊗[R] M)`, `m ↦ (1 ⊗ m, 1 ⊗ m)`, is injective: its kernel consists of the
`f`-power torsion elements `m` with `1 ⊗ m = 0` in `R' ⊗[R] M`. -/
theorem isGlueable_iff_injective_patchingDiagonal :
    IsGlueable R' f M ↔ Function.Injective (patchingDiagonal R R' R₂ M) := by
  rw [isGlueable_iff, injective_iff_map_eq_zero,
    ← IsLocalizedModule.ker_eq_torsion' (Submonoid.powers f) (TensorProduct.mk R R₂ M 1)]
  simp only [LinearMap.mem_ker, TensorProduct.mk_apply, patchingDiagonal_apply, Prod.mk_eq_zero]
  exact ⟨fun h m hm ↦ h m hm.2 hm.1, fun h m hm hm' ↦ h m ⟨hm', hm⟩⟩

end Localization

section GlueingPair

variable {R : Type u} {R' : Type v} [CommRing R] [CommRing R'] [Algebra R R'] {f : R}
  {M : Type*} [AddCommGroup M] [Module R M]

/-- A glueing pair has an exact square of localizations `R → R'`, `R_f → R'_f`. This lets the
statements below avoid choosing the two localizations. -/
private theorem GlueingPair.exists_exactSquare (h : GlueingPair R' f) :
    ∃ (R₂ : Type u) (L : Type v) (_ : CommRing R₂) (_ : CommRing L) (_ : Algebra R R₂)
      (_ : Algebra R L) (_ : Algebra R' L) (_ : Algebra R₂ L) (_ : IsScalarTower R R' L)
      (_ : IsScalarTower R R₂ L) (_ : IsLocalization.Away f R₂)
      (_ : IsLocalization.Away (algebraMap R R' f) L), ExactSquare R R' R₂ L := by
  let : Algebra (Localization.Away f) (Localization.Away (algebraMap R R' f)) :=
    (IsLocalization.Away.map (Localization.Away f) (Localization.Away (algebraMap R R' f))
      (algebraMap R R') f).toAlgebra
  have : IsScalarTower R (Localization.Away f) (Localization.Away (algebraMap R R' f)) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      rw [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, IsLocalization.map_eq,
        IsScalarTower.algebraMap_apply R R' (Localization.Away (algebraMap R R' f))]
  exact ⟨Localization.Away f, Localization.Away (algebraMap R R' f), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, h.exactSquare _ _⟩

/-- **The torsion criterion for glueable modules** (Stacks, Lemma 15.92.10). For a glueing pair
`(R → R', f)`, an `R`-module `M` is glueable if and only if `m ↦ 1 ⊗ m` restricts to a bijection
from the `f`-power torsion of `M` onto the `f`-power torsion of `R' ⊗[R] M`. Surjectivity holds for
every module (`TauCeti.ExactSquare.surjOn_torsion'`). -/
theorem GlueingPair.isGlueable_iff_bijOn (h : GlueingPair R' f) :
    IsGlueable R' f M ↔ Set.BijOn (TensorProduct.mk R R' M 1)
      (Submodule.torsion' R M (Submonoid.powers f))
      (Submodule.torsion' R (R' ⊗[R] M) (Submonoid.powers f)) := by
  obtain ⟨R₂, L, _, _, _, _, _, _, _, _, _, _, hsq⟩ := h.exists_exactSquare
  refine ⟨fun hM ↦ ⟨fun m ⟨s, hs⟩ ↦ ⟨s, ?_⟩, hM, hsq.surjOn_torsion' M⟩, fun hb ↦ hb.injOn⟩
  rw [Submonoid.smul_def] at hs ⊢
  rw [← LinearMap.map_smul, hs, map_zero]

/-- For a glueing pair `(R → R', f)`, every flat `R`-module is glueable
(Stacks, Remark 15.92.11). -/
theorem GlueingPair.isGlueable_of_flat (h : GlueingPair R' f) [Module.Flat R M] :
    IsGlueable R' f M := by
  obtain ⟨R₂, L, _, _, _, _, _, _, _, _, _, _, hsq⟩ := h.exists_exactSquare
  exact (isGlueable_iff_injective_patchingDiagonal R₂).mpr (hsq.injective_patchingDiagonal M)

end GlueingPair

section Recovery

variable {R R' : Type u} (R₂ L : Type u) [CommRing R] [CommRing R'] [CommRing R₂] [CommRing L]
  [Algebra R R'] [Algebra R R₂] [Algebra R L] [Algebra R' L] [Algebra R₂ L]
  [IsScalarTower R R' L] [IsScalarTower R R₂ L] {f : R} [IsLocalization.Away f R₂]
  (M : Type u) [AddCommGroup M] [Module R M]

/-- Over an exact square `R → R'`, `R_f → L`, an `R`-module `M` is glueable if and only if it
is recovered from its canonical patching datum `Can M = (R' ⊗[R] M, R_f ⊗[R] M, can)`: the unit
`M → sections (Can M)`, `m ↦ (1 ⊗ m, 1 ⊗ m)`, is bijective. -/
theorem ExactSquare.isGlueable_iff_bijective_canUnit (h : ExactSquare R R' R₂ L) :
    IsGlueable R' f M ↔ Function.Bijective (PatchingData.canUnit R R' R₂ L M) := by
  rw [isGlueable_iff_injective_patchingDiagonal R₂]
  refine ⟨h.bijective_canUnit M, fun hb m n hmn ↦ hb.1 (Subtype.ext ?_)⟩
  rw [PatchingData.coe_canUnit_apply, PatchingData.coe_canUnit_apply]
  simpa only [patchingDiagonal_apply] using hmn

end Recovery

section Flat

/-- Let `g : A → B` and `p : B → C` be exact with `p` surjective and `C` flat. If `P ⊗ ker g`
vanishes, then `P ⊗ A → P ⊗ B` is injective. -/
private theorem lTensor_injective_of_forall_tensor_ker_eq_zero {S : Type*} [CommRing S]
    {A : Type*} [AddCommGroup A] [Module S A] {B : Type*} [AddCommGroup B] [Module S B]
    {C : Type*} [AddCommGroup C] [Module S C] [Module.Flat S C] {g : A →ₗ[S] B} {p : B →ₗ[S] C}
    (hex : Function.Exact g p) (hp : Function.Surjective p) (P : Type*) [AddCommGroup P]
    [Module S P] (hT : ∀ y : P ⊗[S] LinearMap.ker g, y = 0) :
    Function.Injective (g.lTensor P) := by
  have hexT : Function.Exact (LinearMap.ker g).subtype g.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  have hrange : Function.Injective ((LinearMap.range g).subtype.lTensor P) := by
    refine LinearMap.lTensor_injective_of_exact_of_flat p hp _ (Submodule.injective_subtype _) ?_ P
    rw [LinearMap.exact_iff, Submodule.range_subtype]
    exact hex.linearMap_ker_eq
  have hr : Function.Injective (g.rangeRestrict.lTensor P) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨z, rfl⟩ := (lTensor_exact P hexT g.surjective_rangeRestrict y).mp hy
    rw [hT z, map_zero]
  have := hrange.comp hr
  rwa [← LinearMap.coe_comp, ← LinearMap.lTensor_comp, LinearMap.subtype_comp_codRestrict] at this

/-- Let `0 → K → F → M → 0` be exact with `F` flat, and let `J` be a submodule of `A`. If
`K ⊗ A ⧸ J → F ⊗ A ⧸ J` is injective, then `M ⊗ J → M ⊗ A` is injective. -/
private theorem lTensor_subtype_injective_of_rTensor_injective {S : Type*} [CommRing S]
    {K : Type*} [AddCommGroup K] [Module S K] {F : Type*} [AddCommGroup F] [Module S F]
    [Module.Flat S F] {M : Type*} [AddCommGroup M] [Module S M] {A : Type*} [AddCommGroup A]
    [Module S A] {i : K →ₗ[S] F} {π : F →ₗ[S] M} (hex : Function.Exact i π)
    (hπ : Function.Surjective π) (J : Submodule S A)
    (hiC : Function.Injective (i.rTensor (A ⧸ J))) : Function.Injective (J.subtype.lTensor M) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨a, rfl⟩ := LinearMap.rTensor_surjective J hπ y
  obtain ⟨b, hb⟩ := (rTensor_exact A hex hπ (J.subtype.lTensor _ a)).mp (by
    rw [← hy]
    simp only [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor])
  have hb0 : J.mkQ.lTensor K b = 0 := by
    refine (injective_iff_map_eq_zero _).mp hiC _ ?_
    have hcomm : i.rTensor (A ⧸ J) (J.mkQ.lTensor _ b) = J.mkQ.lTensor _ (i.rTensor A b) := by
      simp only [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
        LinearMap.lTensor_comp_rTensor]
    rw [hcomm, hb, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      (LinearMap.exact_subtype_mkQ J).linearMap_comp_eq_zero, LinearMap.lTensor_zero,
      LinearMap.zero_apply]
  obtain ⟨c, rfl⟩ :=
    (lTensor_exact K (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective b).mp hb0
  have ha : i.rTensor J c = a := by
    refine Module.Flat.lTensor_preserves_injective_linearMap _ J.injective_subtype ?_
    rw [← hb]
    simp only [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  rw [← ha, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hex.linearMap_comp_eq_zero,
    LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- Every module `M` has a presentation `0 → K → F → M → 0` with `F` flat. -/
private theorem exists_flat_presentation (S : Type u) [CommRing S] (M : Type w) [AddCommGroup M]
    [Module S M] :
    ∃ (K F : Type (max u w)) (_ : AddCommGroup K) (_ : Module S K) (_ : AddCommGroup F)
      (_ : Module S F) (_ : Module.Flat S F) (i : K →ₗ[S] F) (π : F →ₗ[S] M),
      Function.Injective i ∧ Function.Exact i π ∧ Function.Surjective π := by
  let π : (M →₀ S) →ₗ[S] M := Finsupp.linearCombination S id
  exact ⟨LinearMap.ker π, M →₀ S, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, (LinearMap.ker π).subtype, π, Submodule.injective_subtype _,
    LinearMap.exact_subtype_ker_map π, Finsupp.linearCombination_id_surjective S M⟩

variable {R : Type u} {R' : Type v} [CommRing R] [CommRing R'] [Algebra R R'] {f : R}

/-- For a glueing pair, an `R`-module killed by a power of `f` is its own base change to `R'`:
`m ↦ 1 ⊗ m` has an `R`-linear retraction and is surjective. -/
private theorem GlueingPair.exists_retraction (h : GlueingPair R' f) {N : Type*} [AddCommGroup N]
    [Module R N] {n : ℕ} (hN : ∀ x : N, f ^ n • x = 0) :
    ∃ e : R' ⊗[R] N →ₗ[R] N, (∀ x : N, e (1 ⊗ₜ[R] x) = x) ∧
      Function.Surjective (TensorProduct.mk R R' N 1) := by
  have hsurj : Function.Surjective (TensorProduct.mk R R' N 1) := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul r x =>
      obtain ⟨a, ha⟩ := h.quotient_surjective n r
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp ha
      refine ⟨a • x, ?_⟩
      have hr : r = algebraMap R R' a + f ^ n • s := by
        rw [Algebra.smul_def, map_pow, mul_comm, hs, add_sub_cancel]
      rw [hr, add_tmul, smul_tmul, hN, tmul_zero, add_zero, Algebra.algebraMap_eq_smul_one,
        smul_tmul, TensorProduct.mk_apply]
    | add y z hy hz =>
      obtain ⟨a, ha⟩ := hy
      obtain ⟨b, hb⟩ := hz
      exact ⟨a + b, by rw [map_add, ha, hb]⟩
  let ψ := RingEquiv.ofBijective _ (h.quotientMap_bijective n)
  let g : R' →ₗ[R] R ⧸ Ideal.span {f ^ n} :=
    { toFun := fun r ↦ ψ.symm (Ideal.Quotient.mk _ r)
      map_add' := fun a b ↦ by rw [map_add, map_add]
      map_smul' := fun a r ↦ by
        have ha : ψ.symm (Ideal.Quotient.mk _ (algebraMap R R' a)) = Ideal.Quotient.mk _ a :=
          ψ.symm_apply_eq.mpr (Ideal.quotientMap_mk (J := Ideal.span {f ^ n})
            (I := (Ideal.span {f ^ n}).map (algebraMap R R')) (f := algebraMap R R')
            (H := Ideal.le_comap_map)).symm
        rw [Algebra.smul_def, map_mul, map_mul, ha, RingHom.id_apply, Algebra.smul_def,
          Ideal.Quotient.algebraMap_eq] }
  let μ : R ⧸ Ideal.span {f ^ n} →ₗ[R] N →ₗ[R] N :=
    Submodule.liftQ (Ideal.span {f ^ n}) (LinearMap.lsmul R N) <| by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact LinearMap.ext hN
  have he (x : N) : TensorProduct.lift (μ ∘ₗ g) (1 ⊗ₜ[R] x) = x := by
    have h1 : g 1 = 1 := by
      change ψ.symm (Ideal.Quotient.mk _ 1) = 1
      rw [map_one, map_one]
    rw [lift.tmul, LinearMap.comp_apply, h1]
    exact one_smul R x
  exact ⟨_, he, hsurj⟩

variable {M : Type*} [AddCommGroup M] [Module R M] [Module.Flat R' (R' ⊗[R] M)]
  {K F : Type*} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F] [Module.Flat R F]
  {i : K →ₗ[R] F} {π : F →ₗ[R] M}

omit [Module.Flat R' (R' ⊗[R] M)] in
/-- Let `0 → K → F → M → 0` be exact with `F` flat and `M` glueable. Then every element of the
kernel of `R' ⊗[R] K → R' ⊗[R] F` is `f` times another element of this kernel. -/
private theorem GlueingPair.exists_smul_eq_of_baseChange_eq_zero (h : GlueingPair R' f)
    (hM : IsGlueable R' f M) (hi : Function.Injective i) (hex : Function.Exact i π)
    {t : R' ⊗[R] K} (ht : i.baseChange R' t = 0) :
    ∃ u, i.baseChange R' u = 0 ∧ f • u = t := by
  obtain ⟨R₂, L, _, _, _, _, _, _, _, _, _, _, hsq⟩ := h.exists_exactSquare
  have : Module.Flat R R₂ := IsLocalization.flat R₂ (Submonoid.powers f)
  let φ (X : Type _) [AddCommGroup X] [Module R X] : R' ⊗[R] X →ₗ[R] L ⊗[R] X :=
    (IsScalarTower.toAlgHom R R' L).toLinearMap.rTensor X
  obtain ⟨c, hc⟩ : ∃ c : L, algebraMap R L f * c = 1 := by
    have := IsLocalization.Away.algebraMap_isUnit (S := L) (algebraMap R R' f)
    rw [← IsScalarTower.algebraMap_apply] at this
    exact this.exists_right_inv
  obtain ⟨⟨a, b⟩, hab⟩ := hsq.surjective_patchingDifference K (c • φ K t)
  -- the images of `a` and `b` in `F` agree over the overlap, so they come from `x : F`
  have hF : patchingDifference R R' R₂ L F (i.baseChange R' a, i.baseChange R₂ b) = 0 := by
    have key := congr(i.baseChange L $hab)
    have hφ : i.baseChange L (φ K t) = 0 := by
      rw [← LinearMap.rTensor_baseChange, ht, map_zero]
    rw [map_smul, hφ, smul_zero, patchingDifference_apply, map_sub] at key
    rw [patchingDifference_apply]
    dsimp only
    simp only [LinearMap.rTensor_baseChange]
    exact key
  obtain ⟨x, hx⟩ := (hsq.exact_patchingDiagonal_patchingDifference F _).mp hF
  rw [patchingDiagonal_apply, Prod.mk.injEq] at hx
  have hπ : π x = 0 := by
    refine (isGlueable_iff_injective_patchingDiagonal R₂).mp hM ?_
    have hπi : π ∘ₗ i = 0 := hex.linearMap_comp_eq_zero
    rw [map_zero, patchingDiagonal_apply, Prod.mk_eq_zero]
    constructor
    · rw [← LinearMap.baseChange_tmul, hx.1, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
        hπi, LinearMap.baseChange_zero, LinearMap.zero_apply]
    · rw [← LinearMap.baseChange_tmul, hx.2, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
        hπi, LinearMap.baseChange_zero, LinearMap.zero_apply]
  obtain ⟨k, rfl⟩ := (hex x).mp hπ
  have hb : b = 1 ⊗ₜ k := by
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := R₂) i hi ?_
    exact hx.2.symm
  have hau : i.baseChange R' (a - 1 ⊗ₜ k) = 0 := by
    rw [map_sub, LinearMap.baseChange_tmul, hx.1, sub_self]
  refine ⟨a - 1 ⊗ₜ k, hau, ?_⟩
  have hz : i.baseChange R' (f • (a - 1 ⊗ₜ k) - t) = 0 := by
    rw [map_sub, LinearMap.map_smul_of_tower, hau, ht, smul_zero, sub_zero]
  have hφz : φ K (f • (a - 1 ⊗ₜ k) - t) = 0 := by
    have hu : φ K (a - 1 ⊗ₜ k) = c • φ K t := by
      rw [← hab, hb, patchingDifference_apply, map_sub]
      simp [φ]
    rw [map_sub, map_smul, hu, ← algebraMap_smul L f, smul_smul, hc, one_smul, sub_self]
  -- so `f • u - t` comes from an element of `K` which vanishes in both pieces
  obtain ⟨k₀, hk₀⟩ := (hsq.exact_patchingDiagonal_patchingDifference K
    (f • (a - 1 ⊗ₜ k) - t, 0)).mp (by
      rw [patchingDifference_apply, map_zero, sub_zero]
      exact hφz)
  rw [patchingDiagonal_apply, Prod.mk.injEq] at hk₀
  have hik : i k₀ = 0 := by
    refine hsq.injective_patchingDiagonal F ?_
    rw [map_zero, patchingDiagonal_apply, ← LinearMap.baseChange_tmul,
      ← LinearMap.baseChange_tmul, hk₀.1, hk₀.2, hz, map_zero, Prod.mk_zero_zero]
  rw [(injective_iff_map_eq_zero i).mp hi k₀ hik, tmul_zero] at hk₀
  exact sub_eq_zero.mp hk₀.1.symm

/-- Let `0 → K → F → M → 0` be exact with `F` flat, `M` glueable and `R' ⊗[R] M` flat over `R'`.
Then `N ⊗[R] K → N ⊗[R] F` is injective for every `N` killed by a power of `f`. -/
private theorem GlueingPair.lTensor_injective_of_pow_smul_eq_zero (h : GlueingPair R' f)
    (hM : IsGlueable R' f M) (hi : Function.Injective i) (hex : Function.Exact i π)
    (hπ : Function.Surjective π) {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ}
    (hN : ∀ x : N, f ^ n • x = 0) : Function.Injective (i.lTensor N) := by
  -- first for a module `P` over `R'`
  have key (P : Type (max v _)) [AddCommGroup P] [Module R P] [Module R' P]
      [IsScalarTower R R' P] (hP : ∀ p : P, f ^ n • p = 0) : Function.Injective (i.lTensor P) := by
    let i' := i.baseChange R'
    have hdiv (m : ℕ) (t : R' ⊗[R] K) (ht : i' t = 0) : ∃ u, i' u = 0 ∧ f ^ m • u = t := by
      induction m generalizing t with
      | zero => exact ⟨t, ht, by rw [pow_zero, one_smul]⟩
      | succ m ih =>
        obtain ⟨u, hu, rfl⟩ := h.exists_smul_eq_of_baseChange_eq_zero hM hi hex ht
        obtain ⟨w, hw, rfl⟩ := ih u hu
        exact ⟨w, hw, by rw [pow_succ', mul_smul]⟩
    have hT (y : P ⊗[R'] LinearMap.ker i') : y = 0 := by
      induction y using TensorProduct.inductionOn with
      | tmul p t =>
        obtain ⟨u, hu, htu⟩ := hdiv n t.val t.property
        have : t = (algebraMap R R' (f ^ n)) • (⟨u, hu⟩ : LinearMap.ker i') :=
          Subtype.ext (by rw [Submodule.coe_smul, algebraMap_smul]; exact htu.symm)
        rw [this, ← smul_tmul, algebraMap_smul, hP, zero_tmul]
      | add y z hy hz => rw [hy, hz, add_zero]
    have hexπ : Function.Exact i' (π.baseChange R') := lTensor_exact R' hex hπ
    have hπ' : Function.Surjective (π.baseChange R') := LinearMap.lTensor_surjective R' hπ
    have hinj : Function.Injective (i'.lTensor P) :=
      lTensor_injective_of_forall_tensor_ker_eq_zero hexπ hπ' P hT
    have hnat : (i'.lTensor P) ∘ (AlgebraTensorModule.cancelBaseChange R R' R' P K).symm =
        (AlgebraTensorModule.cancelBaseChange R R' R' P F).symm ∘ (i.lTensor P) := by
      funext y
      induction y using TensorProduct.inductionOn with
      | tmul p k => simp [i']
      | add y z hy hz => simp_all
    have := hinj.comp (AlgebraTensorModule.cancelBaseChange R R' R' P K).symm.injective
    rw [hnat] at this
    exact this.of_comp
  obtain ⟨e, he, -⟩ := h.exists_retraction hN
  have hP : Function.Injective (i.lTensor (R' ⊗[R] N)) :=
    key _ fun p ↦ by
      induction p using TensorProduct.inductionOn with
      | tmul r x => rw [← tmul_smul, hN, tmul_zero]
      | add y z hy hz => rw [smul_add, hy, hz, add_zero]
  let s : N →ₗ[R] R' ⊗[R] N := TensorProduct.mk R R' N 1
  have hs : Function.Injective (s.rTensor K) := by
    refine Function.LeftInverse.injective (g := e.rTensor K) fun y ↦ ?_
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, show e ∘ₗ s = LinearMap.id from
      LinearMap.ext he, LinearMap.rTensor_id, LinearMap.id_apply]
  have := hP.comp hs
  rw [← LinearMap.coe_comp, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.coe_comp] at this
  exact this.of_comp

/-- Let `M` be a glueable module over a glueing pair with `R' ⊗[R] M` flat over `R'`. If a power
of `f` maps `A` into the submodule `J`, then `M ⊗[R] J → M ⊗[R] A` is injective. -/
private theorem GlueingPair.lTensor_subtype_injective_of_pow_smul_mem (h : GlueingPair R' f)
    (hM : IsGlueable R' f M) {A : Type*} [AddCommGroup A] [Module R A] (J : Submodule R A) {n : ℕ}
    (hJ : ∀ x : A, f ^ n • x ∈ J) : Function.Injective (J.subtype.lTensor M) := by
  obtain ⟨K, F, _, _, _, _, _, i, π, hi, hex, hπ⟩ := exists_flat_presentation R M
  have hC (x : A ⧸ J) : f ^ n • x = 0 := by
    obtain ⟨y, rfl⟩ := J.mkQ_surjective x
    rw [← map_smul]
    exact (Submodule.Quotient.mk_eq_zero J).mpr (hJ y)
  exact lTensor_subtype_injective_of_rTensor_injective hex hπ J
    ((LinearMap.lTensor_inj_iff_rTensor_inj _ i).mp
      (h.lTensor_injective_of_pow_smul_eq_zero hM hi hex hπ hC))

/-- For a glueing pair with `R' ⊗[R] M` flat over `R'`, an injective linear map `c : N → R` from a
module killed by a power of `f` stays injective after tensoring with `M`. -/
private theorem GlueingPair.rTensor_injective_of_pow_smul_eq_zero (h : GlueingPair R' f)
    {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ} (hN : ∀ x : N, f ^ n • x = 0)
    {c : N →ₗ[R] R} (hc : Function.Injective c) : Function.Injective (c.rTensor M) := by
  obtain ⟨e, he, hsurj⟩ := h.exists_retraction hN
  let g : R' ⊗[R] N →ₗ[R'] R' :=
    (AlgebraTensorModule.rid R R' R').toLinearMap ∘ₗ c.baseChange R'
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨x, rfl⟩ := hsurj w
    have hx : algebraMap R R' (c x) = 0 := by
      simpa [g, Algebra.algebraMap_eq_smul_one] using hw
    have htor : c x ∈ Submodule.torsion' R R (Submonoid.powers f) :=
      ⟨⟨_, n, rfl⟩, by
        rw [Submonoid.smul_def, ← map_smul]
        exact (congrArg c (hN x)).trans c.map_zero⟩
    have hc0 : c x = 0 :=
      h.torsion_bijOn.injOn htor (zero_mem _) (by rw [hx, map_zero])
    have : x = 0 := hc (hc0.trans c.map_zero.symm)
    rw [this, map_zero]
  let s : N →ₗ[R] R' ⊗[R] N := TensorProduct.mk R R' _ 1
  have hs : Function.Injective (s.rTensor M) := by
    refine Function.LeftInverse.injective (g := e.rTensor M) fun w ↦ ?_
    rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, show e ∘ₗ s = LinearMap.id from
      LinearMap.ext he, LinearMap.rTensor_id, LinearMap.id_apply]
  let E := (AlgebraTensorModule.cancelBaseChange R R' R' (R' ⊗[R] N) M).symm
  have hG := (Module.Flat.rTensor_preserves_injective_linearMap (M := R' ⊗[R] M) g hg).comp
    (E.injective.comp hs)
  let θ : R ⊗[R] M → R' ⊗[R'] (R' ⊗[R] M) := fun w ↦
    (TensorProduct.lid R' _).symm (1 ⊗ₜ[R] TensorProduct.lid R M w)
  have hθ : g.rTensor (R' ⊗[R] M) ∘ E ∘ s.rTensor M = θ ∘ c.rTensor M := by
    funext w
    induction w using TensorProduct.inductionOn with
    | tmul x m =>
      have key : algebraMap R R' (c x) ⊗ₜ[R'] ((1 : R') ⊗ₜ[R] m) =
          (1 : R') ⊗ₜ[R'] (algebraMap R R' (c x) ⊗ₜ[R] m) := by
        have := smul_tmul (R := R') (algebraMap R R' (c x)) (1 : R') ((1 : R') ⊗ₜ[R] m)
        rwa [smul_eq_mul, mul_one, smul_tmul', smul_eq_mul, mul_one] at this
      simpa [θ, E, s, g, ← Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul'] using key
    | add v w hv hw =>
      simp only [Function.comp_apply, map_add, θ, tmul_add] at hv hw ⊢
      rw [hv, hw]
  rw [hθ] at hG
  exact hG.of_comp

variable (R₂ : Type*) [CommRing R₂] [Algebra R R₂] [IsLocalization.Away f R₂]

omit [Module.Flat R' (R' ⊗[R] M)] in
/-- **Flatness is detected on the two pieces of a glueing pair** (Beauville–Laszlo). For a
glueing pair `(R → R', f)` and a glueable `R`-module `M`, the module `M` is flat over `R` if and
only if `R' ⊗[R] M` is flat over `R'` and `R_f ⊗[R] M` is flat over `R_f`. -/
theorem GlueingPair.flat_iff_of_isGlueable (h : GlueingPair R' f) (hM : IsGlueable R' f M) :
    Module.Flat R M ↔ Module.Flat R' (R' ⊗[R] M) ∧ Module.Flat R₂ (R₂ ⊗[R] M) := by
  refine ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩, fun ⟨_, _⟩ ↦ ?_⟩
  have : Module.Flat R R₂ := IsLocalization.flat R₂ (Submonoid.powers f)
  have : Module.Flat R (R₂ ⊗[R] M) := Module.Flat.trans R R₂ _
  refine Module.Flat.iff_lTensor_injective'.mpr fun I ↦ ?_
  rw [injective_iff_map_eq_zero]
  intro y hy
  -- over `R_f` the module is flat, so a power of `f` kills `y`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, f ^ n • y = 0 := by
    have h0 : (TensorProduct.mk R R₂ M 1).rTensor I y = 0 := by
      refine (injective_iff_map_eq_zero _).mp
        (Module.Flat.lTensor_preserves_injective_linearMap (M := R₂ ⊗[R] M) _
          I.injective_subtype) _ ?_
      rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hy, map_zero]
    have := (IsLocalizedModule.eq_zero_iff (Submonoid.powers f)
      (AlgebraTensorModule.rTensor R I (TensorProduct.mk R R₂ M 1))).mp h0
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := this
    exact ⟨n, hn⟩
  let μ : I →ₗ[R] I := f ^ n • LinearMap.id
  have hμ : μ.rangeRestrict.lTensor M y = 0 := by
    refine h.lTensor_subtype_injective_of_pow_smul_mem hM (LinearMap.range μ) (n := n)
      (fun x ↦ ⟨x, rfl⟩) ?_
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      LinearMap.subtype_comp_codRestrict, LinearMap.lTensor_smul, LinearMap.lTensor_id]
    exact hn
  have hexμ : Function.Exact (LinearMap.ker μ).subtype μ.rangeRestrict := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype]
  obtain ⟨z, rfl⟩ := (lTensor_exact M hexμ μ.surjective_rangeRestrict y).mp hμ
  -- `z` lives on the `f ^ n`-torsion `P` of `I`, where `R'` computes the tensor product
  suffices z = 0 by rw [this, map_zero]
  have hP (x : LinearMap.ker μ) : f ^ n • x = 0 := Subtype.ext x.property
  let c : LinearMap.ker μ →ₗ[R] R := I.subtype ∘ₗ (LinearMap.ker μ).subtype
  have hc : Function.Injective c := I.injective_subtype.comp (Submodule.injective_subtype _)
  have hcM : Function.Injective (c.rTensor M) := h.rTensor_injective_of_pow_smul_eq_zero hP hc
  have hz : c.lTensor M z = 0 := by
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply, hy]
  refine (injective_iff_map_eq_zero _).mp ((LinearMap.lTensor_inj_iff_rTensor_inj M c).mpr hcM) z hz

end Flat

end TauCeti
