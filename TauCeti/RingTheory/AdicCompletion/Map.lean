/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-!
# Adic completions of endomorphisms and of maps divisible by the ideal

Let `I` be an ideal of a commutative ring `R`. Mathlib's `AdicCompletion.map I` sends a linear map
`f : M →ₗ[R] N` to its `I`-adic completion, linearly in `f` and compatibly with composition and
identities. On endomorphisms it is therefore a ring homomorphism `AdicCompletion.mapEnd I M` from
`Module.End R M` to `Module.End (AdicCompletion I R) (AdicCompletion I M)`. This is what lets
inverses of endomorphisms, such as `Ring.inverse (1 + T)`, pass to completions
(`IsUnit.map_ringInverse`).

A linear map whose values lie in `I • ⊤` keeps this property after completion, when `I` is finitely
generated (`AdicCompletion.map_apply_mem_smul_top`): the submodule `I • ⊤` of
`AdicCompletion I N` is the kernel of the reduction modulo `I`, by Mathlib's
`AdicCompletion.pow_smul_top_eq_ker_eval`.

Finally, any `I`-adically continuous linear map `g : F →ₗ[S] C` into an `I`-adically complete
module extends along an `I`-adically dense linear map `β : F →ₗ[S] M`
(`Ideal.exists_linearMap_comp_eq_of_comap_le`), which supplies coordinate functionals in
`TauCeti/RingTheory/AdicCompletion/TopologicalBasis.lean`.

## Main definitions

* `AdicCompletion.mapEnd`: `AdicCompletion.map` as a ring homomorphism on endomorphisms.

## Main results

* `AdicCompletion.map_add_comp_map_add`: completion preserves perturbations `g` of `f`, those
  with `(f + g)² = f²`.
* `AdicCompletion.map_comp_map_eq_zero`: completion preserves composites equal to zero, so it
  carries complexes to complexes.
* `AdicCompletion.map_comp_map_eq_smul_id`: completion preserves scalar inverses, maps with
  `g ∘ f = r • id`.
* `AdicCompletion.map_lsmul_apply`: the completion of multiplication by `r` is multiplication
  by `r`.
* `AdicCompletion.map_comp_eq_comp_map`: completion preserves commutative squares, so it carries
  chain maps to chain maps.
* `AdicCompletion.map_bijective`: completion preserves bijective maps.
* `AdicCompletion.eval_map_of_eval_eq_mk`: if `m` represents `x` modulo `I ^ n`, then `f m`
  represents the image of `x` under the completion of `f`.
* `AdicCompletion.map_apply_mem_smul_top`: completion preserves maps with values in `I • ⊤`, for
  finitely generated `I`.
* `Ideal.exists_linearMap_comp_eq_of_comap_le`: extension of an `I`-adically continuous linear
  map into an `I`-adically complete module along an `I`-adically dense linear map (`G ∘ₗ β = g`).

## Provenance

`Ideal.exists_linearMap_comp_eq_of_comap_le` is adapted from `New.exists_adic_extension` in
`src/Lib/General/Algebra/AdicCompletion.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
`AdicCompletion.map_comp_map_eq_smul_id` is adapted from
https://github.com/TauCetiProject/TauCeti/pull/53252 (weiwensangsang), after
`New.Variety.nonempty_completion_wittOfMaxIdeal_iso` in
`grh/src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of the same grh-lean commit.
-/

public section

namespace AdicCompletion

variable {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- The `I`-adic completion of endomorphisms, `AdicCompletion.map I`, as a ring homomorphism. -/
noncomputable def mapEnd :
    Module.End R M →+* Module.End (AdicCompletion I R) (AdicCompletion I M) where
  toFun := map I
  map_one' := map_id I M
  map_mul' f g := (map_comp I g f).symm
  map_zero' := map_zero I
  map_add' := _root_.map_add (map I)

@[simp]
theorem mapEnd_apply (f : Module.End R M) : mapEnd I M f = map I f := (rfl)

variable {M} in
/-- If `g` is a perturbation of `f`, in the sense that `(f + g)² = f²`, then the completion of `g`
is a perturbation of the completion of `f`. -/
theorem map_add_comp_map_add {f g : Module.End R M} (h : (f + g) ∘ₗ (f + g) = f ∘ₗ f) :
    (map I f + map I g) ∘ₗ (map I f + map I g) = map I f ∘ₗ map I f := by
  rw [← _root_.map_add, map_comp, h, map_comp]

variable {M} in
/-- Completion preserves vanishing composites: if `g ∘ f = 0`, then the completions of `g` and `f`
compose to zero. In particular the completion of a square-zero endomorphism squares to zero. -/
theorem map_comp_map_eq_zero {P : Type*} [AddCommGroup P] [Module R P] {f : M →ₗ[R] N}
    {g : N →ₗ[R] P} (h : g ∘ₗ f = 0) : map I g ∘ₗ map I f = 0 := by
  rw [map_comp, h, map_zero]

variable {M} in
/-- Completion preserves scalar inverses: if `g ∘ f = r • id`, then the completions of `g` and `f`
compose to `r • id`. -/
theorem map_comp_map_eq_smul_id {f : M →ₗ[R] N} {g : N →ₗ[R] M} {r : R}
    (h : g ∘ₗ f = r • LinearMap.id) :
    (map I g).restrictScalars R ∘ₗ (map I f).restrictScalars R = r • LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  have hcomp : map I g ∘ₗ map I f = map I (r • LinearMap.id) := by rw [map_comp, h]
  simpa [_root_.map_smul, map_id] using LinearMap.congr_fun hcomp x

variable {M} in
/-- The completion of multiplication by `r` is multiplication by `r`. -/
@[simp]
theorem map_lsmul_apply (r : R) (x : AdicCompletion I M) :
    map I (LinearMap.lsmul R M r) x = r • x := by
  have h : LinearMap.lsmul R M r = r • LinearMap.id := LinearMap.ext fun _ ↦ rfl
  rw [h, _root_.map_smul, LinearMap.smul_apply, map_id, LinearMap.id_apply]

variable {M} in
/-- Completion preserves commutative squares: if `f' ∘ g = g' ∘ f`, then the same holds for the
completed maps. In particular the completion of a chain map is a chain map of the completions. -/
theorem map_comp_eq_comp_map {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q]
    [Module R Q] {f : M →ₗ[R] N} {f' : P →ₗ[R] Q} {g : M →ₗ[R] P} {g' : N →ₗ[R] Q}
    (h : f' ∘ₗ g = g' ∘ₗ f) : map I f' ∘ₗ map I g = map I g' ∘ₗ map I f := by
  rw [map_comp, map_comp, h]

variable {M} in
/-- Completion preserves bijective maps. -/
theorem map_bijective {f : M →ₗ[R] N} (hf : Function.Bijective f) :
    Function.Bijective (map I f) :=
  (congr I (LinearEquiv.ofBijective f hf)).bijective

variable {I M}

/-- If `m` represents `x` modulo `I ^ n`, then `f m` represents the image of `x` under the
completion of `f`. -/
theorem eval_map_of_eval_eq_mk (f : M →ₗ[R] N) {n : ℕ} {x : AdicCompletion I M} {m : M}
    (hm : eval I M n x = Submodule.Quotient.mk m) :
    eval I N n (map I f x) = Submodule.Quotient.mk (f m) := by
  rw [eval_apply, map_val_apply, ← eval_apply, hm]
  exact LinearMap.reduceModIdeal_apply _ f m

/-- **Completion preserves divisibility by `I`.** If `I` is finitely generated and `f` takes its
values in `I • ⊤`, then so does its completion `AdicCompletion.map I f`. -/
theorem map_apply_mem_smul_top (hI : I.FG) {f : M →ₗ[R] N}
    (hf : ∀ x, f x ∈ I • (⊤ : Submodule R N)) (y : AdicCompletion I M) :
    map I f y ∈ I • (⊤ : Submodule R (AdicCompletion I N)) := by
  have h1 : (I • ⊤ : Submodule R (AdicCompletion I N)) = I ^ 1 • ⊤ := by rw [pow_one]
  rw [h1, pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker, eval_apply, map_val_apply]
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (y.val 1)
  rw [← hx, LinearMap.reduceModIdeal_apply, Submodule.Quotient.mk_eq_zero, pow_one]
  exact hf x

end AdicCompletion

namespace Ideal

open AdicCompletion Submodule

/-- **Extension of an `I`-adically continuous linear map.** Let `C` be an `I`-adically complete
`S`-module, let `β : F →ₗ[S] M` have `I`-adically dense image (surjective modulo `I • ⊤`), and
let `g : F →ₗ[S] C` satisfy `∀ n, ∃ k, comap β (I ^ k • ⊤) ≤ comap g (I ^ n • ⊤)`. Then there
exists an `S`-linear map `G : M →ₗ[S] C` with `G ∘ₗ β = g`. -/
theorem exists_linearMap_comp_eq_of_comap_le {S F M C : Type*} [CommRing S]
    [AddCommGroup F] [Module S F] [AddCommGroup M] [Module S M] [AddCommGroup C] [Module S C]
    (I : Ideal S) [IsAdicComplete I C] (β : F →ₗ[S] M) (g : F →ₗ[S] C)
    (hdense : Function.Surjective (mkQ (I • ⊤) ∘ₗ β))
    (hcont : ∀ n : ℕ, ∃ k : ℕ, Submodule.comap β (I ^ k • ⊤) ≤ Submodule.comap g (I ^ n • ⊤)) :
    ∃ G : M →ₗ[S] C, G ∘ₗ β = g := by
  have hsurj : Function.Surjective (AdicCompletion.map I β) :=
    map_surjective_of_mkQ_comp_surjective hdense
  have hker : LinearMap.ker (AdicCompletion.map I β) ≤ LinearMap.ker (AdicCompletion.map I g) := by
    refine (mk_surjective I F).forall.2 fun a ha ↦ AdicCompletion.ext fun n ↦ ?_
    obtain ⟨k, hk⟩ := hcont n
    let m : ℕ := max n k
    have hβm : β (a m) ∈ I ^ m • (⊤ : Submodule S M) :=
      (Submodule.Quotient.mk_eq_zero _).1 (congrArg (fun z : AdicCompletion I M ↦ z.val m) ha)
    have hβk : β (a m) ∈ I ^ k • (⊤ : Submodule S M) :=
      smul_mono_left (Ideal.pow_le_pow_right (le_max_right n k)) hβm
    exact calc
      g (a n) ≡ g (a m) [SMOD I ^ n • ⊤] := (a.map I g).property (le_max_left n k)
      _ ≡ 0 [SMOD I ^ n • ⊤] := SModEq.zero.2 (Submodule.mem_comap.1 (hk hβk))
  let G : AdicCompletion I M →ₗ[AdicCompletion I S] AdicCompletion I C :=
    (AdicCompletion.map I β).liftOfSurjective hsurj ⟨AdicCompletion.map I g, hker⟩
  refine ⟨(ofLinearEquiv I C).symm.toLinearMap ∘ₗ G.restrictScalars S ∘ₗ of I M, ?_⟩
  ext f
  simp [G, ← map_of, LinearEquiv.symm_apply_eq]

end Ideal
