/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Algebra.Module.LocalizedModule.Away

/-!
# Regular sequences on `M[1/r] / M`

Let `r` be a regular element on an `R`-module `M`. The module `M[1/r] / M` is `r`-divisible, every
element of it is killed by a power of `r`, and the elements killed by `r` form a copy of `M / rM`.
This file shows that these properties let weakly regular sequences pass from `M / rM` to
`M[1/r] / M`. So a weakly regular sequence `r, r₁, …, rₙ` on `M` gives the weakly regular sequence
`r₁, …, rₙ` on `M[1/r] / M`.

## Main results

* `IsSMulRegular.of_injective_of_torsionBy_le_range`: let every element of `X` be killed by a
  power of `r`, and let `f : K → X` be injective, with the elements killed by `r` in its image.
  Then elements regular on `K` are regular on `X`.
* `RingTheory.Sequence.IsWeaklyRegular.of_injective_of_range_eq_torsionBy`: let `r` act
  surjectively on `X`, with every element of `X` killed by a power of `r`, and let `f : K → X` be
  injective with image the elements killed by `r`. Then weakly regular sequences on `K` are weakly
  regular on `X`.
* `RingTheory.Sequence.IsWeaklyRegular.quotient_range_of_cons_of_isLocalizedModule_away`: if
  `r :: rs` is weakly regular on `M` and `g : M → M'` is a localization away from `r`, then `rs` is
  weakly regular on `M' ⧸ range g`.

## References

* These lemmas are the step of an induction along a regular sequence by which Hodge cohomology of
  functors vanishes below the depth: the statement adapted from
  `New.Variety.DepthVanishing.subsingleton_of_isWeaklyRegular` in
  `src/Lib/Cohomology/Hodge/DepthVanishing.lean` of `leanprover-community/riemann-hypothesis` at
  commit `bc0e48a9c6`. The source proves that statement by another route, through flat algebras;
  these lemmas are not in it.
-/

public section

open Function RingTheory.Sequence

variable {R : Type*} [CommRing R]

/-- Let every element of `X` be killed by a power of `r`, and let `f : K → X` be injective, with
the elements killed by `r` in its image. Then an element regular on `K` is regular on `X`. -/
theorem IsSMulRegular.of_injective_of_torsionBy_le_range {K X : Type*} [AddCommGroup K]
    [Module R K] [AddCommGroup X] [Module R X] {a : R} (ha : IsSMulRegular K a) {r : R}
    (f : K →ₗ[R] X) (hf : Injective f) (hr : Submodule.torsionBy R X r ≤ LinearMap.range f)
    (htors : ∀ x : X, ∃ n : ℕ, r ^ n • x = 0) : IsSMulRegular X a := by
  -- An element killed by `a` and by `r ^ n` is zero: induction on `n`, through `r • x`, which
  -- comes from `K`, where `a` is regular.
  have key (n : ℕ) (x : X) (hn : r ^ n • x = 0) (hx : a • x = 0) : x = 0 := by
    induction n generalizing x with
    | zero => simpa using hn
    | succ n ihn =>
      obtain ⟨z, rfl⟩ := hr <| (Submodule.mem_torsionBy_iff r x).2 <|
        ihn (r • x) (by rwa [← mul_smul, ← pow_succ]) (by rw [smul_comm, hx, smul_zero])
      rw [← map_smul, map_eq_zero_iff f hf] at hx
      rw [ha.right_eq_zero_of_smul hx, map_zero]
  exact isSMulRegular_iff_right_eq_zero_of_smul.2 fun x hx ↦
    (htors x).elim fun n hn ↦ key n x hn hx

namespace RingTheory.Sequence.IsWeaklyRegular

/-- Let `X` be a module on which `r` acts surjectively and every element is killed by a power of
`r`, and let `f : K → X` be injective with image the elements killed by `r`. Then a weakly regular
sequence on `K` is weakly regular on `X`. -/
theorem of_injective_of_range_eq_torsionBy {rs : List R} {K X : Type*} [AddCommGroup K]
    [Module R K] [AddCommGroup X] [Module R X] (h : IsWeaklyRegular K rs) {r : R}
    (f : K →ₗ[R] X) (hf : Injective f) (hr : LinearMap.range f = Submodule.torsionBy R X r)
    (hsurj : ∀ x : X, ∃ y : X, r • y = x) (htors : ∀ x : X, ∃ n : ℕ, r ^ n • x = 0) :
    IsWeaklyRegular X rs := by
  induction rs generalizing K X with
  | nil => exact .nil R X
  | cons a rs ih =>
    obtain ⟨ha, hrs⟩ := (isWeaklyRegular_cons_iff K a rs).1 h
    have haX : IsSMulRegular X a := ha.of_injective_of_torsionBy_le_range f hf hr.ge htors
    have hr' (x : X) : r • x = 0 ↔ ∃ z, f z = x := by
      rw [← Submodule.mem_torsionBy_iff, ← hr, LinearMap.mem_range]
    refine (isWeaklyRegular_cons_iff X a rs).2
      ⟨haX, ih hrs (QuotSMulTop.map a f) ?_ (Submodule.ext fun x ↦ ?_) ?_ ?_⟩
    · -- If `f z = a • x`, then `a • r • x = 0`, so `r • x = 0` and `x = f w` with `z = a • w`.
      refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
      rw [Submodule.mkQ_apply, QuotSMulTop.map_apply_mk, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_smul_pointwise_iff_exists] at hz
      obtain ⟨x, -, hx⟩ := hz
      obtain ⟨w, rfl⟩ := (hr' x).1 <| haX.right_eq_zero_of_smul <| by
        rw [smul_comm, hx]
        exact (hr' _).2 ⟨z, rfl⟩
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).2
        ⟨w, trivial, hf (by rw [map_smul, hx])⟩
    · -- If `r • x = a • r • y`, then `x - a • y` is killed by `r`, so it is some `f z`.
      rw [LinearMap.mem_range, Submodule.mem_torsionBy_iff, iff_comm]
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      refine ⟨fun hx ↦ ?_, ?_⟩
      · rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
          Submodule.mem_smul_pointwise_iff_exists] at hx
        obtain ⟨y, -, hy⟩ := hx
        obtain ⟨y, rfl⟩ := hsurj y
        obtain ⟨z, hz⟩ := (hr' (x - a • y)).1 (by rw [smul_sub, smul_comm r a y, hy, sub_self])
        refine ⟨Submodule.mkQ _ z, ?_⟩
        rw [Submodule.mkQ_apply, QuotSMulTop.map_apply_mk, hz, Submodule.mkQ_apply,
          Submodule.Quotient.mk_sub, sub_eq_self, Submodule.Quotient.mk_eq_zero]
        exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
      · rintro ⟨z, hz⟩
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
        rw [← hz, Submodule.mkQ_apply, QuotSMulTop.map_apply_mk, ← Submodule.Quotient.mk_smul,
          (hr' _).2 ⟨z, rfl⟩, Submodule.Quotient.mk_zero]
    · intro x
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨y, rfl⟩ := hsurj x
      exact ⟨Submodule.mkQ _ y, (map_smul _ _ _).symm⟩
    · intro x
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨n, hn⟩ := htors x
      exact ⟨n, by rw [← map_smul, hn, map_zero]⟩

/-- Let `g : M → M'` be a localization away from `r`. If `r :: rs` is weakly regular on `M`, then
`rs` is weakly regular on `M' ⧸ range g`, the module `M[1/r] / M`. -/
theorem quotient_range_of_cons_of_isLocalizedModule_away {M M' : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'] {r : R} {rs : List R}
    (h : IsWeaklyRegular M (r :: rs)) (g : M →ₗ[R] M') [IsLocalizedModule.Away r g] :
    IsWeaklyRegular (M' ⧸ LinearMap.range g) rs := by
  obtain ⟨hr, hrs⟩ := (isWeaklyRegular_cons_iff M r rs).1 h
  -- `r` acts bijectively on `M'`; write `e` for this action.
  let e : M' ≃ₗ[R] M' := LinearEquiv.ofBijective _
    ((Module.End.isUnit_iff _).1 (IsLocalizedModule.Away.isUnit_algebraMap g r))
  have he (y : M') : r • e.symm y = y := e.apply_symm_apply y
  have he' (y : M') : e.symm (r • y) = y := e.symm_apply_apply y
  let q := (LinearMap.range g).mkQ
  -- `M / rM → M' ⧸ M` sends the class of `m` to that of `g m / r`.
  let f : QuotSMulTop r M →ₗ[R] M' ⧸ LinearMap.range g :=
    Submodule.liftQ _ (q ∘ₗ e.symm.toLinearMap ∘ₗ g) fun m hm ↦ by
      obtain ⟨m, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hm
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, map_smul, he']
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨m, rfl⟩
  have hf (m : M) : f (Submodule.Quotient.mk m) = q (e.symm (g m)) := rfl
  refine hrs.of_injective_of_range_eq_torsionBy (r := r) f ?_ (Submodule.ext fun x ↦ ?_)
    (fun x ↦ ?_) (fun x ↦ ?_)
  · refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [hf, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨m', hm'⟩ := hz
    -- `g m = g (r • m')`, so `r ^ n • m = r ^ n • r • m'` and `m = r • m'` as `r` is regular.
    obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq r (f := g) (x := m) (y := r • m') <| by
      rw [map_smul, hm', he]
    rw [Submodule.Quotient.mk_eq_zero, (hr.pow n) hn]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  · rw [LinearMap.mem_range, Submodule.mem_torsionBy_iff, iff_comm]
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨Submodule.Quotient.mk m, ?_⟩
      rw [hf, hm, he']
      rfl
    · rintro ⟨z, hz⟩
      obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [hf, Submodule.mkQ_apply, Submodule.Quotient.eq] at hz
      obtain ⟨m', hm'⟩ := hz
      refine ⟨m - r • m', ?_⟩
      rw [map_sub, map_smul, hm', smul_sub, he, sub_sub_cancel]
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk (e.symm y), by rw [← Submodule.Quotient.mk_smul, he]⟩
  · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨n, m, hm⟩ := IsLocalizedModule.Away.surj g r y
    exact ⟨n, by
      rw [← Submodule.Quotient.mk_smul, hm, Submodule.Quotient.mk_eq_zero]; exact ⟨m, rfl⟩⟩

end RingTheory.Sequence.IsWeaklyRegular
