/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IsTensorProduct
public import TauCeti.LinearAlgebra.TensorProduct.Torsion
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.Torsion.Ideal.Power
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.RingTheory.AdicCompletion.Surjective
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.IsTensorProduct.Basic

/-!
# Ideal-power torsion modules under formal glueing base change

Let `R → S` be a flat ring map and `I` an ideal of `R` such that `R ⧸ I → S ⧸ IS` is bijective.
The typical example is the `I`-adic completion of a Noetherian ring. `I`-power torsion modules
do not change under base change to `S`: such a module `M` is identified with `S ⊗[R] M` by
`m ↦ 1 ⊗ m`. This is the first input of formal glueing (Stacks, Section 15.91):
modules over `R` are determined by their base change to `S` together with their restrictions to
the open complement of `V(I)`, and the comparison of the two descriptions only involves
`I`-power torsion modules.

Write `Γ_I(M)` for the `I`-primary component `Ideal.primaryComponent M I`, the submodule of
elements killed by a power of `I`, and `IS` for the extended ideal `I.map (algebraMap R S)`.

## Main results

* `TauCeti.tensorProduct_mk_bijective_of_primaryComponent_eq_top`: if `M` is `I`-power torsion,
  then `M → S ⊗[R] M`, `m ↦ 1 ⊗ m`, is bijective.
* `TauCeti.tensorProduct_mk_surjective_of_primaryComponent_eq_top`: this map is surjective as soon
  as `R ⧸ I → S ⧸ IS` is, without flatness.
* `TauCeti.tensorProduct_mk_bijective_of_isTorsionBySet`: for modules killed by `I` itself, the map
  is bijective without `S` being flat over `R`.
* `TauCeti.tensorProduct_mk_bijective_of_forall_quotientMap_pow_bijective`: for `I`-power torsion
  modules, it is bijective without flatness if `R ⧸ Iⁿ → S ⧸ IⁿS` is bijective for every `n`.
* `TauCeti.tensorProduct_mk_bijective_of_isTorsion'`: the same for `f`-power torsion modules, if
  `R ⧸ (fⁿ) → S ⧸ (fⁿS)` is bijective for every `n`.
* `TauCeti.primaryComponentEquivTensorProduct`: for finitely generated `I`, the map `m ↦ 1 ⊗ m`
  identifies `Γ_I(M)` with `Γ_{IS}(S ⊗[R] M)` for every `R`-module `M`.
* `TauCeti.tensorProduct_mk_bijOn_torsion'`: for `I = (f)`, the same map restricts to a bijection
  from the `f`-power torsion of `M` onto the `f`-power torsion of `S ⊗[R] M`.
* `TauCeti.baseChangeHom_bijective_of_primaryComponent_eq_top_right` and
  `TauCeti.baseChangeHom_bijective_of_primaryComponent_eq_top_left`: base change
  `Hom_R(M, N) → Hom_S(S ⊗ M, S ⊗ N)` is bijective if `N`, or (for finitely generated `I`) `M`,
  is `I`-power torsion.
* `TauCeti.isBaseChange_of_primaryComponent_eq_top`: an `IS`-power torsion `S`-module is the base
  change of its underlying `R`-module. This only needs `R ⧸ I → S ⧸ IS` to be surjective.

Together with `TauCeti.primaryComponent_map_tensorProduct_eq_top`, base change of an `I`-power
torsion module is `IS`-power torsion, these say that base change is an equivalence from
`I`-power torsion `R`-modules to `IS`-power torsion `S`-modules.

Along the way, `TauCeti.primaryComponent_map_tensorProduct_eq_bot` shows that flat base change
of a module without `I`-power torsion has no `IS`-power torsion, for finitely generated `I`.

## References

* [Stacks Project, Lemma 15.91.2](https://stacks.math.columbia.edu/tag/05E9), the implication
  (2) ⇒ (1).
* [Stacks Project, Lemma 15.91.3](https://stacks.math.columbia.edu/tag/05EC).
-/

public section

open TensorProduct Submodule Function

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {I : Ideal R}
  {M : Type*} [AddCommGroup M] [Module R M]

/-- If `R ⧸ I → S ⧸ IS` is surjective, then for every `I`-power torsion `R`-module `M` the map
`M → S ⊗[R] M`, `m ↦ 1 ⊗ m`, is surjective. -/
theorem tensorProduct_mk_surjective_of_primaryComponent_eq_top
    (hI : Surjective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    (hM : I.primaryComponent M = ⊤) : Surjective (TensorProduct.mk R S M 1) := by
  refine LinearMap.range_eq_top.mp (eq_top_iff.mpr fun y _ ↦ ?_)
  induction y using TensorProduct.inductionOn with
  | tmul s m =>
    obtain ⟨n, hn⟩ := (Ideal.primaryComponent_mem _ _ _).mp (hM ▸ mem_top : m ∈ _)
    -- `s` is congruent to some `r ∈ R` modulo `(IS) ^ n`, which kills `1 ⊗ m`
    obtain ⟨r, hr⟩ := Ideal.exists_sub_mem_of_surjective_quotient_mk_comp
      (Ideal.mk_map_pow_comp_surjective (hI.comp Ideal.Quotient.mk_surjective) n) s
    rw [← Ideal.map_pow] at hr
    have h := (Ideal.mem_torsionOf_iff _ _).mp (map_le_torsionOf_one_tmul (S := S) hn hr)
    rw [smul_tmul', smul_eq_mul, mul_one, sub_tmul, sub_eq_zero] at h
    exact ⟨r • m, by rw [mk_apply, ← smul_tmul, Algebra.smul_def, mul_one, h]⟩
  | add x y hx hy => exact add_mem (hx mem_top) (hy mem_top)

/-- An `S`-module that is `IS`-power torsion is the base change of its underlying `R`-module:
the multiplication map `S ⊗[R] N → N` is bijective. This only needs `R ⧸ I → S ⧸ IS` to be
surjective. -/
@[stacks 05EC "(3), essential surjectivity"]
theorem isBaseChange_of_primaryComponent_eq_top
    (hI : Surjective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    {N : Type*} [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    (hN : (I.map (algebraMap R S)).primaryComponent N = ⊤) :
    IsBaseChange S ((LinearMap.id : N →ₗ[S] N).restrictScalars R) :=
  -- as an `R`-module, `N` is `I`-power torsion
  isBaseChange_restrictScalars_id_of_tensorProduct_mk_surjective <|
    tensorProduct_mk_surjective_of_primaryComponent_eq_top hI <| eq_top_iff'.mpr fun _ ↦
      (Ideal.mem_primaryComponent_map_iff (S := S) I).mp (hN ▸ mem_top)

variable [Module.Flat R S]
  (hI : Bijective (Ideal.quotientMap (I.map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
include hI

omit [Module.Flat R S] in
/-- If `R ⧸ I → S ⧸ IS` is bijective, then an `R`-module `M` killed by `I` is identified with its
base change to `S` by `m ↦ 1 ⊗ m`: the inverse sends `s ⊗ m` to `r • m` for any `r` congruent to `s`
modulo `IS`. -/
theorem tensorProduct_mk_bijective_of_isTorsionBySet
    (hM : Module.IsTorsionBySet R M I) : Bijective (TensorProduct.mk R S M 1) := by
  let := hM.module
  let e := RingEquiv.ofBijective _ hI
  let φ : S →+* R ⧸ I := e.symm.toRingHom.comp (Ideal.Quotient.mk _)
  have hφ (r : R) : φ (algebraMap R S r) = Ideal.Quotient.mk I r :=
    e.symm_apply_eq.mpr (by simp [e])
  have hsmul (r : R) (m : M) : Ideal.Quotient.mk I r • m = r • m :=
    Module.IsTorsionBySet.mk_smul hM r m
  let β : S →ₗ[R] M →ₗ[R] M := LinearMap.mk₂ R (fun s m ↦ φ s • m)
    (fun _ _ _ ↦ by rw [map_add, add_smul])
    (fun r s m ↦ by rw [Algebra.smul_def, map_mul, hφ, mul_smul, hsmul])
    (fun _ _ _ ↦ smul_add _ _ _)
    (fun r s m ↦ by rw [← hsmul, ← hsmul r, smul_smul, smul_smul, mul_comm])
  exact ⟨LeftInverse.injective (g := TensorProduct.lift β) fun m ↦ by simp [β],
    tensorProduct_mk_surjective_of_primaryComponent_eq_top hI.2 <|
      I.primaryComponent_eq_top_of_le_annihilator (n := 1) <| (pow_one I).trans_le <|
        (Module.isTorsionBySet_iff_subset_annihilator _ _).mp hM⟩

/-- If `R → S` is flat and `R ⧸ I → S ⧸ IS` is bijective, then for every `R`-module `M` killed
by `I ^ n` the map `M → S ⊗[R] M`, `m ↦ 1 ⊗ m`, is injective. -/
private theorem tensorProduct_mk_injective_of_isTorsionBySet_pow {n : ℕ}
    (hM : Module.IsTorsionBySet R M ↑(I ^ n)) : Injective (TensorProduct.mk R S M 1) := by
  -- The property is stable under extensions `0 → N → M → M ⧸ N → 0`.
  refine hM.induction_pow (motive := fun M _ _ ↦ Injective (TensorProduct.mk R S M 1))
    (fun M _ _ hM ↦ (tensorProduct_mk_bijective_of_isTorsionBySet hI hM).1) fun M _ _ N hN hQ ↦ ?_
  refine (injective_iff_map_eq_zero _).mpr fun m hm ↦ ?_
  have hmN : m ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero]
    refine (injective_iff_map_eq_zero _).mp hQ _ ?_
    simpa using congr(N.mkQ.lTensor S $hm)
  have : (1 : S) ⊗ₜ[R] (⟨m, hmN⟩ : N) = 0 :=
    Module.Flat.lTensor_preserves_injective_linearMap N.subtype N.injective_subtype
      (by simpa using hm)
  simpa using congr(Subtype.val $((injective_iff_map_eq_zero _).mp hN _ this))

omit [Module.Flat R S] hI in
/-- If `m ↦ 1 ⊗ m` is injective on every submodule of `M` killed by a power of `I`, and `M` is
`I`-power torsion, then it is injective on `M`: a relation `1 ⊗ m = 0` already holds over a finitely
generated submodule, which is killed by a power of `I`. -/
private theorem tensorProduct_mk_injective_of_forall_isTorsionBySet_pow
    (h : ∀ (n : ℕ) (N : Submodule R M), Module.IsTorsionBySet R N ↑(I ^ n) →
      Injective (TensorProduct.mk R S N 1))
    (hM : I.primaryComponent M = ⊤) : Injective (TensorProduct.mk R S M 1) := by
  refine (injective_iff_map_eq_zero _).mpr fun m hm ↦ ?_
  -- Mathlib's lemma on relations over finitely generated submodules is about `M ⊗[R] S`
  obtain ⟨N, hmN, hN, h0⟩ := TensorProduct.eq_zero_of_fg_of_subtype_eq_zero (fg_span_singleton m)
    (t := (⟨m, mem_span_singleton_self m⟩ : span R {m}) ⊗ₜ[R] (1 : S))
    ((TensorProduct.comm R S M).map_eq_zero_iff.mpr hm)
  obtain ⟨n, hn⟩ := I.exists_le_torsionBySet_pow_of_le_primaryComponent hN (hM ▸ le_top)
  have h1 : (1 : S) ⊗ₜ[R] (⟨m, hmN (mem_span_singleton_self m)⟩ : N) = 0 :=
    (TensorProduct.comm R N S).map_eq_zero_iff.mpr h0
  exact congr(Subtype.val $((injective_iff_map_eq_zero _).mp
    (h n N fun x a ↦ Subtype.ext ((mem_torsionBySet_iff _ _).mp (hn x.property) a)) _ h1))

omit [Module.Flat R S] hI in
/-- If `R ⧸ Iⁿ → S ⧸ IⁿS` is bijective for every `n`, then for every `I`-power torsion `R`-module
`M` the map `M → S ⊗[R] M`, `m ↦ 1 ⊗ m`, is bijective. For `S` flat over `R` the case `n = 1`
suffices, see `TauCeti.tensorProduct_mk_bijective_of_primaryComponent_eq_top`. -/
theorem tensorProduct_mk_bijective_of_forall_quotientMap_pow_bijective
    (hI : ∀ n : ℕ, Bijective (Ideal.quotientMap ((I ^ n).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map))
    (hM : I.primaryComponent M = ⊤) : Bijective (TensorProduct.mk R S M 1) :=
  ⟨tensorProduct_mk_injective_of_forall_isTorsionBySet_pow (fun n _ hN ↦
      (tensorProduct_mk_bijective_of_isTorsionBySet (hI n) hN).1) hM,
    tensorProduct_mk_surjective_of_primaryComponent_eq_top (pow_one I ▸ hI 1).2 hM⟩

omit [Module.Flat R S] hI in
/-- If `R → S` induces isomorphisms `R ⧸ (fⁿ) ≃ S ⧸ (fⁿS)` for every `n`, for instance for a
glueing pair, then extension of scalars to `S` does not change an `f`-power torsion module:
`m ↦ 1 ⊗ m` is a bijection `M → S ⊗[R] M`. No flatness of `S` is needed. This is
`TauCeti.tensorProduct_mk_bijective_of_forall_quotientMap_pow_bijective` for `I = (f)`. -/
theorem tensorProduct_mk_bijective_of_isTorsion' {f : R}
    (hq : ∀ n : ℕ, Bijective (Ideal.quotientMap ((Ideal.span {f ^ n}).map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map))
    (hM : Module.IsTorsion' M (Submonoid.powers f)) : Bijective (TensorProduct.mk R S M 1) :=
  tensorProduct_mk_bijective_of_forall_quotientMap_pow_bijective (I := Ideal.span {f})
    (fun n ↦ Ideal.span_singleton_pow f n ▸ hq n) <| eq_top_iff'.mpr fun m ↦
      (Ideal.mem_primaryComponent_span_singleton_iff f).mpr ((isTorsion'_powers_iff f).mp hM m)

/-- **`I`-power torsion modules are unchanged by base change.** If `R → S` is flat and
`R ⧸ I → S ⧸ IS` is bijective, then for every `I`-power torsion `R`-module `M` the map
`M → S ⊗[R] M`, `m ↦ 1 ⊗ m`, is bijective. -/
@[stacks 05E9 "(2) ⇒ (1)"]
theorem tensorProduct_mk_bijective_of_primaryComponent_eq_top
    (hM : I.primaryComponent M = ⊤) : Bijective (TensorProduct.mk R S M 1) :=
  ⟨tensorProduct_mk_injective_of_forall_isTorsionBySet_pow
      (fun _ _ ↦ tensorProduct_mk_injective_of_isTorsionBySet_pow hI) hM,
    tensorProduct_mk_surjective_of_primaryComponent_eq_top hI.2 hM⟩

omit hI in
/-- The restriction of `m ↦ 1 ⊗ m` to `I`-power torsion elements, as a map into the
`IS`-power torsion of `S ⊗[R] M`. -/
private noncomputable def primaryComponentMap :
    I.primaryComponent M →ₗ[R]
      ((I.map (algebraMap R S)).primaryComponent (S ⊗[R] M)).restrictScalars R :=
  ((TensorProduct.mk R S M 1).domRestrict _).codRestrict _ fun m ↦
    one_tmul_mem_primaryComponent_map m.property

omit [Module.Flat R S] hI in
private theorem coe_primaryComponentMap_apply (m : I.primaryComponent M) :
    (primaryComponentMap (S := S) m : S ⊗[R] M) = 1 ⊗ₜ (m : M) :=
  rfl

private theorem primaryComponentMap_bijective (hIfg : I.FG) :
    Bijective (primaryComponentMap (S := S) (I := I) (M := M)) := by
  let P := I.primaryComponent M
  have hP := tensorProduct_mk_bijective_of_primaryComponent_eq_top (M := P) hI
    (Ideal.primaryComponent_primaryComponent_eq_top I)
  refine ⟨(injective_iff_map_eq_zero _).mpr fun m hm ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · refine (injective_iff_map_eq_zero _).mp hP.1 _
      (Module.Flat.lTensor_preserves_injective_linearMap P.subtype P.injective_subtype ?_)
    simpa [coe_primaryComponentMap_apply] using congr(Subtype.val $hm)
  · -- The image of `y` in `S ⊗ (M ⧸ P)` is `IS`-power torsion, hence zero.
    have hQ := primaryComponent_map_tensorProduct_eq_bot (S := S)
      (M := M ⧸ P) hIfg (Ideal.primaryComponent_quotient_primaryComponent hIfg)
    have hy' : P.mkQ.lTensor S y = 0 := by
      have := Ideal.primaryComponent_map_mem _ (P.mkQ.baseChange S) ⟨y, hy⟩
      rwa [hQ, mem_bot] at this
    obtain ⟨z, rfl⟩ := (lTensor_exact S (LinearMap.exact_subtype_mkQ P) P.mkQ_surjective y).mp hy'
    obtain ⟨p, rfl⟩ := hP.2 z
    exact ⟨p, Subtype.ext (by simp [coe_primaryComponentMap_apply])⟩

/-- For finitely generated `I`, the map `m ↦ 1 ⊗ m` identifies the `I`-power torsion of an
`R`-module `M` with the `IS`-power torsion of `S ⊗[R] M`. -/
@[stacks 05EC "(1)"]
noncomputable def primaryComponentEquivTensorProduct (hIfg : I.FG) :
    I.primaryComponent M ≃ₗ[R]
      ((I.map (algebraMap R S)).primaryComponent (S ⊗[R] M)).restrictScalars R :=
  .ofBijective primaryComponentMap (primaryComponentMap_bijective hI hIfg)

/-- `primaryComponentEquivTensorProduct` is `m ↦ 1 ⊗ m`. -/
@[simp]
theorem coe_primaryComponentEquivTensorProduct_apply (hIfg : I.FG) (m : I.primaryComponent M) :
    (primaryComponentEquivTensorProduct hI hIfg m : S ⊗[R] M) = 1 ⊗ₜ (m : M) := by
  rw [primaryComponentEquivTensorProduct, LinearEquiv.ofBijective_apply,
    coe_primaryComponentMap_apply]

omit hI in
/-- If `R → S` is flat and `R ⧸ (f) → S ⧸ (f)S` is bijective, then for every `R`-module `M` the map
`m ↦ 1 ⊗ m` restricts to a bijection from the `f`-power torsion of `M` onto the `f`-power torsion of
`S ⊗[R] M`. This is `TauCeti.primaryComponentEquivTensorProduct` for `I = (f)`, in terms of
`Submodule.torsion'`. -/
theorem tensorProduct_mk_bijOn_torsion' {f : R}
    (hq : Bijective (Ideal.quotientMap ((Ideal.span {f}).map (algebraMap R S)) (algebraMap R S)
      Ideal.le_comap_map)) :
    Set.BijOn (TensorProduct.mk R S M 1) (torsion' R M (Submonoid.powers f))
      (torsion' R (S ⊗[R] M) (Submonoid.powers f)) := by
  have hM (m : M) : m ∈ torsion' R M (Submonoid.powers f) ↔
      m ∈ (Ideal.span {f}).primaryComponent M := by
    simp
  have hT (x : S ⊗[R] M) : x ∈ torsion' R (S ⊗[R] M) (Submonoid.powers f) ↔
      x ∈ ((Ideal.span {f}).map (algebraMap R S)).primaryComponent (S ⊗[R] M) := by
    simp [Ideal.map_span, ← map_pow]
  let e := primaryComponentEquivTensorProduct (M := M) hq (fg_span_singleton f)
  have he (m) : (e m : S ⊗[R] M) = 1 ⊗ₜ (m : M) := coe_primaryComponentEquivTensorProduct_apply ..
  refine ⟨fun m hm ↦ (hT _).mpr ?_, fun m hm n hn h ↦ ?_, fun x hx ↦ ?_⟩
  · have := (e ⟨m, (hM m).mp hm⟩).property
    rwa [restrictScalars_mem, he] at this
  · have := e.injective (a₁ := ⟨m, (hM m).mp hm⟩) (a₂ := ⟨n, (hM n).mp hn⟩)
      (Subtype.ext (by rw [he, he]; simpa using h))
    exact congr(Subtype.val $this)
  · obtain ⟨⟨m, hm⟩, h⟩ := e.surjective ⟨x, (hT x).mp hx⟩
    exact ⟨m, (hM m).mpr hm, (he _).symm.trans congr(Subtype.val $h)⟩

/-- Base change `Hom_R(M, N) → Hom_S(S ⊗ M, S ⊗ N)` is bijective when `N` is `I`-power
torsion. -/
@[stacks 05EC "(2), for `N` torsion"]
theorem baseChangeHom_bijective_of_primaryComponent_eq_top_right {N : Type*} [AddCommGroup N]
    [Module R N] (hN : I.primaryComponent N = ⊤) :
    Bijective (LinearMap.baseChangeHom R S M N) := by
  have hb := tensorProduct_mk_bijective_of_primaryComponent_eq_top hI (S := S) hN
  refine ⟨(injective_iff_map_eq_zero _).mpr fun f hf ↦ LinearMap.ext fun m ↦ ?_, fun g ↦ ?_⟩
  · refine (injective_iff_map_eq_zero _).mp hb.1 _ ?_
    simpa using LinearMap.congr_fun hf (1 ⊗ₜ m)
  · let e := LinearEquiv.ofBijective _ hb
    refine ⟨e.symm.toLinearMap ∘ₗ g.restrictScalars R ∘ₗ TensorProduct.mk R S M 1, ?_⟩
    ext m
    have h := e.apply_symm_apply (g (1 ⊗ₜ m))
    rw [LinearEquiv.ofBijective_apply, mk_apply] at h
    simpa using h

/-- Base change `Hom_R(M, N) → Hom_S(S ⊗ M, S ⊗ N)` is bijective when `M` is `I`-power
torsion and `I` is finitely generated. -/
@[stacks 05EC "(2), for `M` torsion"]
theorem baseChangeHom_bijective_of_primaryComponent_eq_top_left (hIfg : I.FG) {N : Type*}
    [AddCommGroup N] [Module R N] (hM : I.primaryComponent M = ⊤) :
    Bijective (LinearMap.baseChangeHom R S M N) := by
  let e := primaryComponentEquivTensorProduct (S := S) (M := N) hI hIfg
  have hf (f : M →ₗ[R] N) (m : M) : f m ∈ I.primaryComponent N :=
    Ideal.primaryComponent_map_mem _ f ⟨m, hM ▸ mem_top⟩
  have hg (g : S ⊗[R] M →ₗ[S] S ⊗[R] N) (m : M) :
      g (1 ⊗ₜ m) ∈ (I.map (algebraMap R S)).primaryComponent (S ⊗[R] N) :=
    Ideal.primaryComponent_map_mem _ g ⟨_, one_tmul_mem_primaryComponent_map (hM ▸ mem_top)⟩
  refine ⟨(injective_iff_map_eq_zero _).mpr fun f hf' ↦ LinearMap.ext fun m ↦ ?_, fun g ↦ ?_⟩
  · have : e ⟨f m, hf f m⟩ = 0 := Subtype.ext <| by
      rw [coe_primaryComponentEquivTensorProduct_apply]
      simpa using LinearMap.congr_fun hf' (1 ⊗ₜ m)
    simpa using this
  · refine ⟨(I.primaryComponent N).subtype ∘ₗ e.symm.toLinearMap ∘ₗ
      (g.restrictScalars R ∘ₗ TensorProduct.mk R S M 1).codRestrict _ (hg g), ?_⟩
    ext m
    have h := congr(Subtype.val $(e.apply_symm_apply ⟨g (1 ⊗ₜ m), hg g m⟩))
    rw [coe_primaryComponentEquivTensorProduct_apply] at h
    -- The goal is `h` with the codomain restriction applied to `m` unfolded.
    exact h

/-- Postcomposition with `n ↦ 1 ⊗ n` detects linear maps from an `I`-power torsion module
when the flat algebra preserves the quotient by `I`. -/
theorem tensorProduct_mk_comp_injective_of_primaryComponent_eq_top
    {N : Type*} [AddCommGroup N] [Module R N] (hM : I.primaryComponent M = ⊤) :
    Injective (fun f : M →ₗ[R] N ↦ (TensorProduct.mk R S N 1).comp f) := by
  intro f g hfg
  -- The values of `f` and `g` lie in the `I`-power torsion `P` of `N`, where `n ↦ 1 ⊗ n` is
  -- injective, and `S` is flat so `S ⊗ P → S ⊗ N` is injective.
  have hmem (f : M →ₗ[R] N) (m : M) : f m ∈ I.primaryComponent N :=
    Ideal.primaryComponent_map_mem _ f ⟨m, hM ▸ mem_top⟩
  have hP := tensorProduct_mk_bijective_of_primaryComponent_eq_top
    (M := I.primaryComponent N) hI (Ideal.primaryComponent_primaryComponent_eq_top I)
  refine LinearMap.ext fun m ↦ ?_
  have h : (1 : S) ⊗ₜ[R] f m = 1 ⊗ₜ[R] g m := LinearMap.congr_fun hfg m
  have h' : (1 : S) ⊗ₜ[R] (⟨f m, hmem f m⟩ : I.primaryComponent N) = 1 ⊗ₜ ⟨g m, hmem g m⟩ :=
    Module.Flat.lTensor_preserves_injective_linearMap (I.primaryComponent N).subtype
      (I.primaryComponent N).injective_subtype (by simpa using h)
  exact congr(Subtype.val $(hP.1 h'))

end TauCeti

namespace Ideal

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]

/-- A flat map inducing an isomorphism modulo `I` induces an isomorphism modulo any ideal `J`
whose quotient is `I`-power torsion. In particular this applies to every power of `I`. -/
theorem quotientMap_bijective_of_primaryComponent_eq_top (I J : Ideal R)
    (hI : Function.Bijective
      (quotientMap (I.map (algebraMap R S)) (algebraMap R S) le_comap_map))
    (hJ : I.primaryComponent (R ⧸ J) = ⊤) :
    Function.Bijective
      (quotientMap (J.map (algebraMap R S)) (algebraMap R S) le_comap_map) := by
  let e := Algebra.TensorProduct.quotIdealMapEquivTensorQuot S J
  have h := e.symm.bijective.comp
    (TauCeti.tensorProduct_mk_bijective_of_primaryComponent_eq_top (S := S) hI hJ)
  convert h using 1
  funext q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  simp only [quotientMap_mk, Function.comp_apply, TensorProduct.mk_apply, e,
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul, Algebra.smul_def, mul_one]
  exact (IsScalarTower.algebraMap_apply R S (S ⧸ J.map (algebraMap R S)) r).symm

end Ideal
