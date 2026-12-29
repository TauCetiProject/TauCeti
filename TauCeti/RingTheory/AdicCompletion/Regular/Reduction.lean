/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Regular.SMul
public import TauCeti.RingTheory.AdicCompletion.Algebra

import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Exactness
import TauCeti.RingTheory.AdicCompletion.Map
import TauCeti.RingTheory.AdicCompletion.Multiplicity
import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import TauCeti.RingTheory.QuotSMulTop

/-!
# Isomorphisms modulo a regular element and principal-adic completion

Let `r` be an element of a commutative ring `R` and `M` an `R`-module on which `r` is regular.
A linear map `f : N → M` which is bijective modulo `r` is then bijective modulo every power `rⁿ`
(`IsSMulRegular.bijective_quotSMulTop_map_pow`, in `TauCeti.RingTheory.QuotSMulTop`), so it
induces an isomorphism of
`(r)`-adic completions (`IsSMulRegular.bijective_adicCompletion_map`). The typical `f` is the map
`Rᵗ → M` given by lifts of a basis of `M ⧸ r M` over `R ⧸ r`: then each `M ⧸ rⁿ M` is isomorphic
to `(R ⧸ rⁿ)ᵗ`, and the completion of `M` to the `t`-th power of the completion of `R`.

The completion of `M` only sees `M` modulo `D = ⋂ₙ rⁿ M`, the kernel of `M → M̂`
(`AdicCompletion.ker_of`). Regularity of `r` makes `D` divisible by `r`
(`IsSMulRegular.smul_iInf_pow_smul_top`). If `N` is `(r)`-adically Hausdorff, then `f` is
injective and its range `P` meets `D` trivially; multiplication by `r` is bijective on
`M ⧸ (P + D)` (`IsSMulRegular.bijective_smul_quotient_range_sup_iInf`, in
`TauCeti.RingTheory.QuotSMulTop`) and on the cokernel of `M → M̂`
(`IsSMulRegular.bijective_smul_quotient_range_adicCompletionOf`). These two quotients record what
a lattice of lifts and the completion fail to see; neither inclusion `P → M` nor `M → M̂` need
split.

When `R` is a `ℤ_(p)`-algebra and `r = p`, the intersection `D` is the maximal divisible subgroup
of `M` and every quotient on which `p` acts bijectively is uniquely divisible
(`TauCeti.GroupTheory.Divisible.LocalizationAtPrime`). For a torsion-free `ℤ_(p)`-module `T` with
`T ⧸ p T` of finite dimension `t`, these results give `T ⧸ pⁿ T ≃ (ℤ_(p) ⧸ pⁿ)ᵗ`, a completion
free of rank `t`, completion kernel `Div(T)`, a lattice `P ≃ ℤ_(p)ᵗ` of lifts with
`P ∩ Div(T) = 0`, and uniquely divisible quotients `T ⧸ (P + Div(T))` and `T̂ ⧸ T`.

## Main results

* `TauCeti.IsSMulReductionMod.comp_adicCompletionOf`: a reduction modulo `r` of the `(r)`-adic
  completion of `M` restricts to a reduction modulo `r` of `M`.
* `AddMonoidHom.liftAdicCompletion`: an additive map on `M` that kills the multiples of `r` extends
  to the `(r)`-adic completion, and `TauCeti.IsSMulReductionMod.liftAdicCompletion`: the extension
  of a reduction modulo `r` is a reduction modulo `r`.
* `AddMonoidHom.liftAdicCompletion_smul`: the extension kills the multiples of `r`.
* `AddMonoidHom.eq_liftAdicCompletion`, `AddMonoidHom.liftAdicCompletion_map`: the extension is the
  only one that kills the multiples of `r`, and it is natural.
* `IsSMulRegular.bijective_adicCompletion_map`: a map bijective modulo `r` is bijective on
  completions.
* `IsSMulRegular.bijective_iff_bijective_lTensor_quotient`: for a complete source and separated
  target, reduction detects isomorphisms.
* `IsSMulRegular.injective_of_injective_quotSMulTop_map`,
  `IsSMulRegular.range_inf_iInf_pow_smul_top_eq_bot`: with a Hausdorff source, the lattice of
  lifts is a copy of the source meeting `⋂ₙ rⁿ M` trivially.
* `IsSMulRegular.bijective_smul_quotient_range_adicCompletionOf`: `r` is bijective on `M̂ ⧸ M`.
* `RingHom.bijective_of_bijective_mod_regular`: a ring homomorphism `f : A →+* B` which is bijective
  modulo `a : A` is bijective, if `A` is `(a)`-adically complete, `B` is `(f a)`-adically separated
  and `f a` is a nonzerodivisor.
* `AdicCompletion.liftOfComplete_bijective_of_bijective_mod_regular`: if instead `A` is arbitrary
  and `B` is `(f a)`-adically complete, then `f` identifies the `(a)`-adic completion of `A` with
  `B`.

## References

* C. Weibel, *The K-book: an introduction to algebraic K-theory*, proof of Proposition VI.7.3 and
  Warning VI.7.5.
* C. Weibel, *Algebraic K-theory of rings of integers in local and global fields*, Handbook of
  K-theory, Corollary 63.
* `AddMonoidHom.liftAdicCompletion` and `TauCeti.IsSMulReductionMod.liftAdicCompletion` are adapted
  from `New.Variety.exists_isReductionMod_moduleCompletion` in
  `src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
  `leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
  `lsernau/grh-lean`).
-/

public section

open Function Submodule Pointwise

variable {R : Type*} [CommRing R]
variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Modulo `r`, a module and its `(r)`-adic completion agree: a reduction modulo `r` of the
completion of `M` restricts to a reduction modulo `r` of `M`. -/
theorem TauCeti.IsSMulReductionMod.comp_adicCompletionOf {r : R} {Y : Type*} [AddGroup Y]
    {f : AdicCompletion (Ideal.span {r}) M →+ Y} (hf : IsSMulReductionMod r f) :
    IsSMulReductionMod r (f ∘ AdicCompletion.of (Ideal.span {r}) M) := by
  obtain ⟨hsurj, hexact⟩ := (isSMulReductionMod_iff r f).1 hf
  have hfg : (Ideal.span {r}).FG := fg_span_singleton r
  refine (isSMulReductionMod_iff _ _).2 ⟨fun y ↦ ?_, fun m ↦ (hexact _).trans ⟨?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := hsurj y
    obtain ⟨_, ⟨m, rfl⟩, _, hw, rfl⟩ := mem_sup.1
      ((AdicCompletion.range_of_sup_smul_top_eq_top hfg M).ge (mem_top (x := z)))
    rw [ideal_span_singleton_smul] at hw
    obtain ⟨w, -, rfl⟩ := hw
    exact ⟨m, by simpa using (hexact (r • w)).2 ⟨w, rfl⟩⟩
  · rintro ⟨z, hz⟩
    have hm : m ∈ Ideal.span {r} • (⊤ : Submodule R M) :=
      AdicCompletion.comap_of_smul_top_le hfg M <| by
        rw [mem_comap, ideal_span_singleton_smul, ← hz]
        exact smul_mem_pointwise_smul z r ⊤ mem_top
    rw [ideal_span_singleton_smul] at hm
    obtain ⟨n, -, hn⟩ := hm
    exact ⟨n, hn⟩
  · rintro ⟨n, rfl⟩
    exact ⟨AdicCompletion.of _ _ n, (map_smul _ r n).symm⟩

section Lift

variable {r : R} {G : Type*} [AddCommGroup G]

/-- An additive map that kills the multiples of `r` kills the submodule `(r) ^ 1 M`. -/
private theorem toAddSubgroup_le_ker (f : M →+ G) (hf : ∀ x, f (r • x) = 0) :
    (Ideal.span {r} ^ 1 • (⊤ : Submodule R M)).toAddSubgroup ≤ f.ker := by
  rw [pow_one, ideal_span_singleton_smul]
  rintro _ ⟨y, -, rfl⟩
  exact hf y

/-- An additive map that kills the multiples of `r` extends to the `(r)`-adic completion, through
the quotient modulo `r`. -/
noncomputable def AddMonoidHom.liftAdicCompletion (f : M →+ G) (hf : ∀ x, f (r • x) = 0) :
    AdicCompletion (Ideal.span {r}) M →+ G :=
  (QuotientAddGroup.lift _ f (toAddSubgroup_le_ker f hf)).comp
    (AdicCompletion.eval (Ideal.span {r}) M 1).toAddMonoidHom

/-- The extension to the completion takes the value of `f` at any representative modulo `r`. -/
theorem AddMonoidHom.liftAdicCompletion_apply (f : M →+ G) (hf : ∀ x, f (r • x) = 0)
    {x : AdicCompletion (Ideal.span {r}) M} {m : M}
    (hm : AdicCompletion.eval (Ideal.span {r}) M 1 x = Submodule.Quotient.mk m) :
    f.liftAdicCompletion hf x = f m :=
  congrArg (QuotientAddGroup.lift _ f (toAddSubgroup_le_ker f hf)) hm

/-- The extension to the completion restricts to `f` on `M`. -/
@[simp]
theorem AddMonoidHom.liftAdicCompletion_of (f : M →+ G) (hf : ∀ x, f (r • x) = 0) (m : M) :
    f.liftAdicCompletion hf (AdicCompletion.of (Ideal.span {r}) M m) = f m :=
  f.liftAdicCompletion_apply hf (AdicCompletion.eval_of _ _ 1 m)

/-- The extension to the completion kills the multiples of `r`. -/
theorem AddMonoidHom.liftAdicCompletion_smul (f : M →+ G) (hf : ∀ x, f (r • x) = 0)
    (x : AdicCompletion (Ideal.span {r}) M) : f.liftAdicCompletion hf (r • x) = 0 := by
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (Ideal.span {r}) M 1 x)
  rw [f.liftAdicCompletion_apply hf (m := r • m)
    (by rw [map_smul, ← hm, Submodule.Quotient.mk_smul]), hf]

/-- The extension to the completion is unique: an additive map on the completion that kills the
multiples of `r` and restricts to `f` on `M` is `f.liftAdicCompletion hf`. -/
theorem AddMonoidHom.eq_liftAdicCompletion (f : M →+ G) (hf : ∀ x, f (r • x) = 0)
    {g : AdicCompletion (Ideal.span {r}) M →+ G} (hg : ∀ x, g (r • x) = 0)
    (h : ∀ m, g (AdicCompletion.of (Ideal.span {r}) M m) = f m) : g = f.liftAdicCompletion hf := by
  ext x
  obtain ⟨_, ⟨m, rfl⟩, _, hw, rfl⟩ := mem_sup.1
    ((AdicCompletion.range_of_sup_smul_top_eq_top (fg_span_singleton r) M).ge (mem_top (x := x)))
  rw [ideal_span_singleton_smul] at hw
  obtain ⟨w, -, rfl⟩ := hw
  simpa [h, hg] using f.liftAdicCompletion_smul hf w

/-- The extension to the completion is natural: a commutative square of additive maps extends to the
completions. -/
theorem AddMonoidHom.liftAdicCompletion_map {G' : Type*} [AddCommGroup G'] {f : M →+ G}
    {g : N →+ G'} (hf : ∀ x, f (r • x) = 0) (hg : ∀ x, g (r • x) = 0) (u : M →ₗ[R] N) (k : G →+ G')
    (h : ∀ m, g (u m) = k (f m)) (x : AdicCompletion (Ideal.span {r}) M) :
    g.liftAdicCompletion hg (AdicCompletion.map (Ideal.span {r}) u x) =
      k (f.liftAdicCompletion hf x) := by
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval (Ideal.span {r}) M 1 x)
  rw [g.liftAdicCompletion_apply hg (AdicCompletion.eval_map_of_eval_eq_mk u hm.symm), h,
    f.liftAdicCompletion_apply hf hm.symm]

/-- The extension of a reduction modulo `r` to the `(r)`-adic completion is a reduction
modulo `r`. -/
theorem TauCeti.IsSMulReductionMod.liftAdicCompletion {f : M →+ G} (h : IsSMulReductionMod r f)
    (hf : ∀ x, f (r • x) = 0) : IsSMulReductionMod r (f.liftAdicCompletion hf) := by
  obtain ⟨hsurj, hexact⟩ := (isSMulReductionMod_iff _ _).1 h
  refine (isSMulReductionMod_iff _ _).2 ⟨fun y ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hsurj y
    exact ⟨AdicCompletion.of _ _ m, (f.liftAdicCompletion_of hf m).trans hm⟩
  · obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective _
      (AdicCompletion.eval (Ideal.span {r}) M 1 x)
    -- `x` is a multiple of `r` exactly when its representative `m` is.
    have hx := Submodule.ext_iff.1 (AdicCompletion.pow_smul_top_eq_ker_eval (n := 1) (M := M)
      (fg_span_singleton r)) x
    rw [LinearMap.mem_ker, ← hm, Submodule.Quotient.mk_eq_zero, pow_one,
      ideal_span_singleton_smul, ideal_span_singleton_smul,
      mem_smul_pointwise_iff_exists, mem_smul_pointwise_iff_exists] at hx
    simp only [mem_top, true_and] at hx
    rw [f.liftAdicCompletion_apply hf hm.symm]
    exact (hexact m).trans hx.symm

end Lift

namespace IsSMulRegular

variable {r : R} (hM : IsSMulRegular M r) {f : N →ₗ[R] M}
include hM

/-- **Completion of a map bijective modulo a regular element.** If `r` is regular on `M` and `f`
is bijective modulo `r`, then `f` induces an isomorphism of `(r)`-adic completions. -/
theorem bijective_adicCompletion_map (hf : Bijective (QuotSMulTop.map r f)) :
    Bijective (AdicCompletion.map (Ideal.span {r}) f) := by
  refine ⟨AdicCompletion.map_injective_of_comap_pow_smul_top_le (k := 0) fun n ↦ ?_,
    AdicCompletion.map_surjective_of_mkQ_comp_surjective ?_⟩
  · simpa only [Nat.add_zero, Ideal.span_singleton_pow, ideal_span_singleton_smul] using
      hM.comap_pow_smul_top_le (QuotSMulTop.map_injective_iff_comap_smul_top_le.mp hf.1) n
  · rw [← LinearMap.range_eq_top, LinearMap.range_comp, map_mkQ_eq_top, sup_comm,
      ideal_span_singleton_smul]
    exact QuotSMulTop.map_surjective_iff_range_sup_smul_top_eq_top.mp hf.2

/-- If the source is `(r)`-adically complete and the target is `(r)`-adically separated
with `r` regular on it, a linear map is bijective exactly when its base change to `R ⧸ (r)`
is bijective. In particular, no finiteness hypothesis on either module is needed. -/
theorem bijective_iff_bijective_lTensor_quotient [IsAdicComplete (Ideal.span {r}) N]
    [IsHausdorff (Ideal.span {r}) M] :
    Bijective f ↔ Bijective (f.lTensor (R ⧸ Ideal.span {r})) := by
  refine ⟨fun hf ↦ ((LinearEquiv.ofBijective f hf).lTensor _).bijective, fun hf ↦ ?_⟩
  have hq := (QuotSMulTop.map_bijective_iff_lTensor r f).mpr hf
  apply Bijective.of_comp_left _ (AdicCompletion.of_injective (Ideal.span {r}) M)
  have h : AdicCompletion.of (Ideal.span {r}) M ∘ f =
      AdicCompletion.map (Ideal.span {r}) f ∘ AdicCompletion.of (Ideal.span {r}) N :=
    funext fun x ↦ (AdicCompletion.map_of _ f x).symm
  rw [h]
  exact (hM.bijective_adicCompletion_map hq).comp (AdicCompletion.of_bijective _ _)

/-- **The lattice of lifts.** If `r` is regular on `M`, `f` is injective modulo `r`, and `N` is
`(r)`-adically Hausdorff, then `f` is injective. -/
theorem injective_of_injective_quotSMulTop_map [IsHausdorff (Ideal.span {r}) N]
    (hf : Injective (QuotSMulTop.map r f)) : Injective f := by
  refine (injective_iff_map_eq_zero f).mpr fun x hx ↦ ?_
  have hx' : x ∈ ⨅ n : ℕ, (r ^ n • ⊤ : Submodule R N) :=
    hM.comap_iInf_pow_smul_top_le hf (by simp [hx])
  simpa [IsHausdorff.iInf_pow_smul_top_eq_bot_of_span_singleton ‹_›] using hx'

/-- **The lattice of lifts meets `⋂ₙ rⁿ M` trivially.** If `r` is regular on `M`, `f` is
injective modulo `r`, and `N` is `(r)`-adically Hausdorff, then the range of `f` meets
`⋂ₙ rⁿ M` only in `0`. -/
theorem range_inf_iInf_pow_smul_top_eq_bot [IsHausdorff (Ideal.span {r}) N]
    (hf : Injective (QuotSMulTop.map r f)) :
    LinearMap.range f ⊓ ⨅ n : ℕ, (r ^ n • ⊤ : Submodule R M) = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rintro _ ⟨⟨x, rfl⟩, hx⟩
  have hx' : x ∈ ⨅ n : ℕ, (r ^ n • ⊤ : Submodule R N) := hM.comap_iInf_pow_smul_top_le hf hx
  rw [IsHausdorff.iInf_pow_smul_top_eq_bot_of_span_singleton ‹_›, mem_bot] at hx'
  simp [hx']

/-- **What the completion misses.** If `r` is regular on `M`, then multiplication by `r` is
bijective on the cokernel `M̂ ⧸ M` of the map to the `(r)`-adic completion. -/
theorem bijective_smul_quotient_range_adicCompletionOf :
    Bijective fun x : AdicCompletion (Ideal.span {r}) M ⧸
        LinearMap.range (AdicCompletion.of (Ideal.span {r}) M) ↦ r • x := by
  set I := Ideal.span {r}
  have hsup :=
    AdicCompletion.range_of_sup_smul_top_eq_top (I := I) (Submodule.fg_span_singleton r) M
  rw [ideal_span_singleton_smul] at hsup
  refine ⟨TauCeti.isSMulRegular_quotient_range_of_injective_quotSMulTop_map hM.adicCompletion ?_,
    surjective_smul_quotient_of_sup_smul_top_eq_top hsup le_rfl⟩
  · -- `of m ∈ r M̂` forces `m ∈ r M`.
    refine QuotSMulTop.map_injective_iff_comap_smul_top_le.mpr ?_
    simpa only [I, ideal_span_singleton_smul] using
      AdicCompletion.comap_of_smul_top_le (Submodule.fg_span_singleton r) M

end IsSMulRegular

/-- **Bijectivity may be checked modulo a regular element.** Let `f : A →+* B` be a ring
homomorphism and `a : A` such that `A` is `(a)`-adically complete, `B` is `(f a)`-adically separated
and `f a` is a nonzerodivisor. If the map `A ⧸ (a) → B ⧸ (f a)` induced by `f` is injective (if
`f a ∣ f x` then `a ∣ x`) and surjective, then `f` is bijective. -/
theorem RingHom.bijective_of_bijective_mod_regular {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) {a : A} [IsAdicComplete (Ideal.span {a}) A] [IsHausdorff (Ideal.span {f a}) B]
    (ha : IsRegular (f a)) (hinj : ∀ x, f a ∣ f x → a ∣ x)
    (hsurj : Function.Surjective ((Ideal.Quotient.mk (Ideal.span {f a})).comp f)) :
    Function.Bijective f := by
  have hmap : (Ideal.span {a}).map f = Ideal.span {f a} := by
    rw [Ideal.map_span, Set.image_singleton]
  constructor
  · refine f.injective_of_ker_le_span_singleton (ϖ := a) ha.left.isSMulRegular fun x hx ↦ ?_
    exact Ideal.mem_span_singleton.2 <| hinj x <| by simp [RingHom.mem_ker.1 hx]
  · have : IsHausdorff ((Ideal.span {a}).map f) B := by rwa [hmap]
    refine surjective_of_mk_map_comp_surjective (I := Ideal.span {a}) f ?_
    rwa [hmap]

/-- **Completion at an element which becomes regular.** Let `f : A →+* B` be a ring homomorphism,
`a : A`, and let `B` be adically complete for the ideal `J` generated by the nonzerodivisor `f a`.
If the map `A ⧸ (a) → B ⧸ (f a)` induced by `f` is injective (if `f a ∣ f x` then `a ∣ x`) and
surjective, then the extension of `f` to the `(a)`-adic completion of `A` is bijective. -/
theorem AdicCompletion.liftOfComplete_bijective_of_bijective_mod_regular {A B : Type*} [CommRing A]
    [CommRing B] (f : A →+* B) {a : A} {J : Ideal B} [IsAdicComplete J B]
    (hJ : (Ideal.span {a}).map f = J) (ha : IsRegular (f a)) (hinj : ∀ x, f a ∣ f x → a ∣ x)
    (hsurj : Surjective ((Ideal.Quotient.mk J).comp f)) :
    Bijective (AdicCompletion.liftOfComplete f hJ.le) := by
  set F := AdicCompletion.liftOfComplete f hJ.le
  have hF (x : A) : F (algebraMap _ _ x) = f x := AdicCompletion.liftOfComplete_algebraMap f _ x
  have hJ' : J = Ideal.span {F (algebraMap _ _ a)} := by
    rw [hF, ← hJ, Ideal.map_span, Set.image_singleton]
  have : IsHausdorff (Ideal.span {F (algebraMap _ _ a)}) B := hJ' ▸ inferInstance
  rw [hJ'] at hsurj
  refine F.bijective_of_bijective_mod_regular (by rwa [hF]) (fun x hx ↦ ?_) fun y ↦ ?_
  · -- Replace `x` by an element of `A` modulo `a`.
    obtain ⟨z, hz⟩ := AdicCompletion.exists_algebraMap_pow_dvd_sub x 1
    rw [pow_one] at hz
    have h : f a ∣ f z := by simpa [hF] using dvd_sub hx (map_dvd F hz)
    exact (dvd_sub_left (map_dvd (algebraMap _ _) (hinj z h))).1 hz
  · obtain ⟨x, hx⟩ := hsurj y
    exact ⟨algebraMap _ _ x, (congrArg _ (hF x)).trans hx⟩
